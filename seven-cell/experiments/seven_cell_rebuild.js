'use strict';

// Warm in-memory rebuild of the seven-column, three-parity Blaum–Roth code.
// A byte represents all seven rows, one per bit, with even parity. Four
// surviving bytes determine three seven-bit missing columns, packed into one
// Uint32 on output. Run with: node seven_cell_rebuild.js [results.json]
const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const { performance } = require('node:perf_hooks');

const SEED = 0x9e37a14d;
const STRIPES = 32768;
const ROUNDS = 15;
const BATCHES = 4;
let state = SEED;
function next() {
  state ^= state << 13;
  state ^= state >>> 17;
  state ^= state << 5;
  return state >>> 0;
}
const even = Array.from({length: 64}, (_, n) => {
  let parity = 0;
  for (let v = n; v; v &= v - 1) parity ^= 1;
  return n | (parity << 6);
});
function rot(value, shift) {
  const n = (shift % 7 + 7) % 7;
  return ((value << n) | (value >>> (7 - n))) & 127;
}

// Conventional binary Gaussian elimination independent of the shtuka:
// make an inverse of the 18-by-18 binary system describing a failure mask.
function matrixOracle(missing) {
  const pivots = new Array(18);
  function syndrome(indices, values) {
    let packed = 0;
    for (let r = 0; r < 3; r++) {
      let sum = 0;
      for (let i = 0; i < indices.length; i++) sum ^= rot(values[i], r * indices[i]);
      packed |= (sum & 63) << (6 * r);
    }
    return packed;
  }
  for (let j = 0; j < 18; j++) {
    let x = 1 << j;
    const data = [even[x & 63], even[(x >> 6) & 63], even[x >> 12]];
    let y = syndrome(missing, data);
    while (y) {
      const bit = 31 - Math.clz32(y);
      if (!pivots[bit]) { pivots[bit] = [y, x]; break; }
      y ^= pivots[bit][0];
      x ^= pivots[bit][1];
    }
    assert.ok(y, 'non-invertible erasure pattern');
  }
  return (indices, values) => {
    let y = syndrome(indices, values), x = 0;
    while (y) {
      const [mask, coeff] = pivots[31 - Math.clz32(y)];
      y ^= mask;
      x ^= coeff;
    }
    return even[x & 63] | (even[(x >>> 6) & 63] << 7) | (even[x >>> 12] << 14);
  };
}

// Generate a straight-line arithmetic loop for each mask. Both possible
// derivations of the binary filter are compiled by the very same code.
function shiftExpr(variable, shift) {
  const n = (shift % 7 + 7) % 7;
  return n === 0 ? variable : '((' + variable + ' << ' + n + ' | ' +
    variable + ' >>> ' + (7 - n) + ') & 127)';
}
function ringTaps(a, b, c) {
  let shift = 2 * a, power = 0;
  for (const j of [b, c]) {
    const d = (j - a + 7) % 7;
    const q = [1, 2, 4].find(k => k === d || 7 - k === d);
    if (d !== q) shift += d;
    power += q;
  }
  // (1+z)^7 = identity on even lanes. Our choice of c guarantees a
  // single binomial at each of the other two missing columns.
  const exponent = 7 - power % 7;
  assert.ok([1, 2, 4].includes(exponent));
  const inverseShift = (7 - shift % 7) % 7;
  return [inverseShift, (inverseShift + exponent) % 7].sort((x, y) => x - y);
}
function ordinaryTaps(a, b, c) {
  // Independently reduce the conventional cyclic denominator. Its impulse
  // response on the even ideal determines the filter. Try every binomial.
  function denominator(x) {
    const temp = rot(x, a) ^ rot(x, b);
    return rot(temp, a) ^ rot(temp, c);
  }
  for (let i = 0; i < 7; i++)
    for (let j = i + 1; j < 7; j++)
      if (even.every(x => (rot(denominator(x), i) ^ rot(denominator(x), j)) === x))
        return [i, j];
  throw new Error('No one-binomial inverse');
}
function straightLine(missing, survivors) {
  const middle = missing.find(k => {
    const rest = missing.filter(j => j !== k);
    return (rest[0] + rest[1] - 2 * k) % 7 === 0;
  });
  const c = middle ?? missing[2];
  const [a, b] = missing.filter(j => j !== c);
  const code = ['const [col0,col1,col2,col3] = columns;', 'for(let i=0;i<out.length;i++){'];
  for (let j = 0; j < 4; j++) code.push('const v' + j + '=col' + j + '[i];');
  for (let r = 0; r < 3; r++)
    code.push('const s' + r + '=' + survivors.map((p, j) => shiftExpr('v' + j, r * p)).join(' ^ ') + ';');
  code.push('const g=s1 ^ ' + shiftExpr('s0', c) + ';', 'const h=s2 ^ ' + shiftExpr('s1', c) + ';');
  for (const [index, other] of [[a, b], [b, a]]) {
    const taps = ringTaps(index, other, c);
    assert.deepEqual(taps, ordinaryTaps(index, other, c));
    const tmp = 'q' + index;
    code.push('const ' + tmp + '=h ^ ' + shiftExpr('g', other) + ';',
      'const x' + index + '=' + taps.map(j => shiftExpr(tmp, j)).join(' ^ ') + ';');
  }
  code.push('const x' + c + '=s0 ^ x' + a + ' ^ x' + b + ';',
    'out[i]=' + missing.map((j, i) => '(x' + j + ' << ' + 7 * i + ')').join(' | ') + ';', '}');
  // All interpolated fields are internal register names and bounded integers.
  return new Function('columns', 'out', code.join('\n'));
}

function plansFor(missing) {
  const survivors = [0,1,2,3,4,5,6].filter(k => !missing.includes(k));
  const solve = matrixOracle(missing);
  const tables = survivors.map(i => Uint32Array.from(even, x => solve([i], [x])));
  const [t0,t1,t2,t3] = tables;
  const compiled = straightLine(missing, survivors);
  // Tabulation of a binary linear map: one table per survivor, one XOR
  // sum reconstructs the three columns simultaneously. Each table index
  // uses only the six independent bits. Table generation is outside timing.
  function tabulated([a,b,c,d], out) {
    for (let i = 0; i < out.length; i++)
      out[i] = t0[a[i] & 63] ^ t1[b[i] & 63] ^ t2[c[i] & 63] ^ t3[d[i] & 63];
  }
  return {missing, survivors, compiled, tabulated};
}

const allIndices = [0,1,2,3,4,5,6];
const plans = [];
for (let i = 0; i < 5; i++)
  for (let j = i + 1; j < 6; j++)
    for (let k = j + 1; k < 7; k++) plans.push(plansFor([i,j,k]));
// Independent systematic encoder defines 4 random data columns and solves
// the three parity columns once. All decoders receive the same surviving bytes.
const cols = allIndices.map(() => new Uint8Array(STRIPES));
const parity = matrixOracle([4,5,6]);
for (let i = 0; i < STRIPES; i++) {
  const data = [];
  for (let j = 0; j < 4; j++) { cols[j][i] = even[next() & 63]; data.push(cols[j][i]); }
  const wanted = parity([0,1,2,3], data);
  for (let j = 0; j < 3; j++) cols[4 + j][i] = (wanted >>> (7 * j)) & 127;
  for (let r = 0; r < 3; r++) assert.equal(
    cols.reduce((sum, col, k) => sum ^ rot(col[i], r * k), 0), 0);
}
const out = new Uint32Array(STRIPES);
for (const plan of plans) {
  plan.inputs = plan.survivors.map(k => cols[k]);
  for (const method of ['compiled','tabulated']) {
    plan[method](plan.inputs, out);
    for (let i = 0; i < STRIPES; i++) {
      const [a,b,c] = plan.missing;
      assert.equal(out[i], cols[a][i] | (cols[b][i] << 7) | (cols[c][i] << 14));
    }
  }
}
let sink = 0;
const samples = {compiled: [], tabulated: []};
function run(name, batches, start, reverse) {
  const t0 = performance.now();
  for (let j = 0; j < batches; j++)
    for (let k = 0; k < plans.length; k++) {
      const p = plans[(start + (reverse ? 35 - k : k)) % 35];
      p[name](p.inputs, out);
      sink = (Math.imul(sink, 33) + out[(start + j * 97 + k * 151) % STRIPES] + 1) >>> 0;
    }
  return (performance.now() - t0) * 1e6 / (plans.length * STRIPES * batches);
}
for (const name of Object.keys(samples)) run(name, 3, 0, false);
for (let r = 0; r < ROUNDS; r++) {
  const order = r % 2 ? ['tabulated','compiled'] : ['compiled','tabulated'];
  for (const name of order) samples[name].push(run(name, BATCHES, (7*r)%35, r%2 === 1));
}
const median = x => x.slice().sort((a,b) => a-b)[x.length >> 1];
const report = {
  node: process.version, cpu: os.cpus()[0].model, os: os.platform() + ' ' + os.release(),
  seed: SEED, stripes_per_pattern: STRIPES, erasure_patterns: plans.length,
  verified_rebuilds_per_method: STRIPES * plans.length,
  units: 'nanoseconds per repair of three seven-bit columns from four survivors in RAM',
  scope: 'one expanded seven-lane column per input byte, three results packed per Uint32; all patterns, warm data and offline plan creation; excludes storage I/O',
  arithmetic: 'the seven-cell simplification and independently reduced conventional binomials emit the same arithmetic loop',
  direct_table_bytes_per_pattern: 4 * 64 * 4,
  rounds: ROUNDS, batches_per_round: BATCHES, samples,
  median: Object.fromEntries(Object.entries(samples).map(([k,v])=>[k,median(v)])),
  checksum: sink
};
console.log(JSON.stringify(report, null, 2));
if (process.argv[2]) fs.writeFileSync(process.argv[2], JSON.stringify(report, null, 2) + '\n');

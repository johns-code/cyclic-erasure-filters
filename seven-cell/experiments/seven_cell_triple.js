'use strict';

// Run: node seven_cell_triple.js
// Count two-input word XORs in three-erasure repair for the binary [7,4]
// Blaum–Roth code, using the cyclic even-parity representation. Rotations,
// fanout and reindexing are free wiring in this cost model.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');

const P = 7;
const LANES = [0, 1, 2, 3, 4, 5, 6];
const mod = i => ((i % P) + P) % P;
const rotate = (v, r) => LANES.map(i => v[mod(i - r)]);
const zipXor = (a, b) => a.map((v, i) => (v ^ b[i]) >>> 0);
const wordXor = (a, b) => (a ^ b) >>> 0;
const sum = values => values.reduce(wordXor, 0);
const zero = () => Array(7).fill(0);
const triplets = [];
for (let a = 0; a < 5; a++)
  for (let b = a + 1; b < 6; b++)
    for (let c = b + 1; c < 7; c++) triplets.push([a, b, c]);

// Two coefficient masks differing by 1111111 implement the same cyclic
// filter on the even-parity subspace.
function bits(mask) { return LANES.filter(i => mask & (1 << i)); }
function canonical(mask) { return Math.min(mask, mask ^ 127); }
function sparse(mask) { return bits(mask).length <= 3 ? mask : mask ^ 127; }
function shiftMask(mask, r) {
  const s = mod(r);
  return ((mask << s) | (mask >>> (7 - s))) & 127;
}
function product(a, b) {
  return bits(b).reduce((result, i) => result ^ shiftMask(a, i), 0);
}
const binomial = (a, b) => (1 << a) ^ (1 << b);
function inverseBySearch(mask) {
  for (let x = 1; x < 64; x++)
    if (canonical(product(mask, x)) === 1) return sparse(x);
  throw new Error('Noninvertible circulant');
}

// Factor each z^j + z^k as z^s D^h, D = T² = 1+z, h in {1,2,4}.
// D^7 is the identity on seven-lane even-parity vectors.
function binomialFactors(j, k) {
  const d = mod(k - j);
  return [1, 2, 4].includes(d) ? [j, d] : [k, 7 - d];
}
function orbitInverse(j, k, l) {
  const [s, h] = binomialFactors(j, k), [t, g] = binomialFactors(j, l);
  const shift = mod(-s - t), power = mod(-h - g);
  let mask = 1;
  for (let i = 0; i < power; i++) mask = product(mask, 3);
  return {shift, power, mask: sparse(shiftMask(mask, shift))};
}

// Build straight-line programs; each gate is one two-input word XOR.
class Program {
  constructor() { this.gates = []; this.depth = Array(21).fill(0); }
  xor(a, b) {
    const id = this.depth.length;
    this.gates.push([a, b]);
    this.depth.push(1 + Math.max(this.depth[a], this.depth[b]));
    return id;
  }
  add(a, b) { return a.map((v, i) => this.xor(v, b[i])); }
  run(syndromes) {
    const values = syndromes.flat();
    for (const [a, b] of this.gates) values.push(wordXor(values[a], values[b]));
    return this.outputs.map(row => row.map(id => values[id]));
  }
  cost() {
    return {gates: this.gates.length,
            depth: Math.max(...this.outputs.flat().map(id => this.depth[id]))};
  }
}

// Cost-optimal 8-XOR division by 1+z^d with even input and output. Seven
// outputs have weight 3 (or 4, by the parity relation); the first gate can't
// itself be any output. The independent word lanes can be processed in parallel.
function divideD(prog, v, d) {
  const y = LANES.map(i => v[mod(i * d)]), x = [];
  const h = prog.xor(y[0], y[2]);
  x[3] = prog.xor(y[5], h);
  x[5] = prog.xor(y[4], h);
  x[2] = prog.xor(y[3], x[3]);
  x[4] = prog.xor(y[5], x[5]);
  x[6] = prog.xor(y[6], x[5]);
  x[0] = prog.xor(y[0], x[6]);
  x[1] = prog.xor(y[2], x[2]);
  const out = [];
  LANES.forEach(i => { out[mod(i * d)] = x[i]; });
  return out;
}
function divideDifference(prog, v, j, k) {
  return divideD(prog, rotate(v, -j), mod(k - j));
}
function applyInverse(prog, v, mask) {
  const positions = bits(mask);
  if (positions.length === 2)
    return prog.add(rotate(v, positions[0]), rotate(v, positions[1]));
  // The exceptional middle position of an arithmetic progression reduces to
  // a shifted single inverse. Recognize it directly from the conventional
  // coefficient mask so both implementations use the same optimal circuit.
  for (let d = 1; d < 7; d++) {
    const res = sparse(product(mask, 1 | (1 << d)));
    if (bits(res).length === 1) return rotate(divideD(prog, v, d), bits(res)[0]);
  }
  throw new Error('Unexpected inverse mask');
}
const inputs = () => [0, 1, 2].map(level => LANES.map(i => 7 * level + i));

function repairProgram(erased, mode) {
  const prog = new Program(), [s0, s1, s2] = inputs();
  let [a, b, c] = erased;
  if (mode === 'orbit' || mode === 'conventional') {
    // Seven permits choosing the omitted column so both inverses have two
    // taps. Conventional selection enumerates all three choices by mask cost.
    const all = erased.map(j => {
      const [k, l] = erased.filter(i => i !== j);
      return {j, inv: mode === 'orbit' ? orbitInverse(j, k, l).mask :
        inverseBySearch(product(binomial(j, k), binomial(j, l)))};
    });
    const omit = all.find(x => bits(x.inv).length === 3);
    c = omit ? omit.j : erased[2];
    [a, b] = erased.filter(i => i !== c);
    const g = prog.add(s1, rotate(s0, c));
    const h = prog.add(s2, rotate(s1, c));
    const word = {};
    word[a] = applyInverse(prog, prog.add(h, rotate(g, b)), all.find(x => x.j === a).inv);
    word[b] = applyInverse(prog, prog.add(h, rotate(g, a)), all.find(x => x.j === b).inv);
    word[c] = prog.add(prog.add(s0, word[a]), word[b]);
    prog.outputs = erased.map(j => word[j]);
  } else if (mode === 'elimination') {
    // Vandermonde divided differences. Share the intermediate product before
    // the second and third divisions, rather than paying for six divisions.
    const g = prog.add(s1, rotate(s0, a));
    const h = prog.add(s2, rotate(s1, a));
    const u = divideDifference(prog, prog.add(h, rotate(g, b)), c, b);
    const y = divideDifference(prog, prog.add(g, u), b, a);
    const z = divideDifference(prog, u, c, a);
    prog.outputs = [prog.add(prog.add(s0, y), z), y, z];
  } else throw new Error('Unknown repair program');
  return prog;
}

function syndromes(word, columns) {
  return [0, 1, 2].map(k => columns.reduce(
    (s, j) => zipXor(s, rotate(word[j], k * j)), zero()));
}
function evenColumn(six) { return [...six, sum(six)]; }

// Independent conventional binary matrix inverse. Six coordinates per column
// are independent. Invert 18 x 18 rows once per erasure pattern via Gauss-Jordan.
function binaryInverse(erased) {
  const n = 18, left = Array(n).fill(0);
  for (let i = 0; i < n; i++) {
    const word = LANES.map(zero);
    word[erased[Math.floor(i / 6)]][i % 6] = 1;
    word[erased[Math.floor(i / 6)]][6] = 1;
    const synd = syndromes(word, erased).flatMap(v => v.slice(0, 6));
    for (let j = 0; j < n; j++) left[j] |= synd[j] << i;
  }
  const inv = Array.from({length: n}, (_, i) => 1 << i);
  for (let i = 0; i < n; i++) {
    const p = left.findIndex((row, j) => j >= i && (row & (1 << i)));
    assert(p >= 0);
    [left[i], left[p]] = [left[p], left[i]];
    [inv[i], inv[p]] = [inv[p], inv[i]];
    for (let j = 0; j < n; j++) if (j !== i && (left[j] & (1 << i))) {
      left[j] ^= left[i]; inv[j] ^= inv[i];
    }
  }
  return inv;
}
function applyBinaryInverse(inv, synd) {
  const coords = synd.flatMap(v => v.slice(0, 6));
  const out = inv.map(row => coords.reduce((acc, v, i) =>
    (row & (1 << i)) ? wordXor(acc, v) : acc, 0));
  return [0, 1, 2].map(i => evenColumn(out.slice(6 * i, 6 * i + 6)));
}

// Three syndrome columns can be chosen independently. For each, complementing
// all seven coefficients is the only parity relation. Selecting its sparser
// representative therefore gives the exact minimum number of input taps.
function matrixExpressions(inv) {
  const coords = [];
  for (let j = 0; j < 3; j++) {
    const six = inv.slice(6 * j, 6 * j + 6);
    coords.push(...six, sum(six));
  }
  return coords.map(mask => {
    const row = [];
    for (let k = 0; k < 3; k++)
      row.push(...bits(sparse((mask >>> (6 * k)) & 63)).map(i => 7 * k + i));
    return row;
  });
}

// Balance each output separately, sharing identical already-built subtrees.
// A two-input network at depth d can depend on at most 2^d raw inputs.
function directBalanced(expr) {
  const prog = new Program(), cache = new Map();
  const outs = expr.map(inputs => {
    let vals = inputs;
    while (vals.length > 1) {
      const next = [];
      for (let i = 0; i < vals.length; i += 2) {
        if (i + 1 === vals.length) { next.push(vals[i]); continue; }
        const a = Math.min(vals[i], vals[i+1]), b = Math.max(vals[i], vals[i+1]);
        const key = 1024 * a+b;
        if (!cache.has(key)) cache.set(key, prog.xor(a,b));
        next.push(cache.get(key));
      }
      vals = next;
    }
    return vals[0];
  });
  prog.outputs = [0,1,2].map(i => outs.slice(7*i,7*i+7));
  const lowerBound = Math.ceil(Math.log2(Math.max(...expr.map(x => x.length))));
  assert.equal(prog.cost().depth,lowerBound);
  return prog;
}

// Independent straight-line baseline: share the most frequent pairs across
// all output words. Gate-count optimization here is a heuristic.
function directCSE(expressions) {
  const prog = new Program(), expr = expressions.map(x => [...x]);
  for (;;) {
    const counts = new Map();
    for (const arr of expr) {
      for (let i = 0; i < arr.length; i++) for (let j = i + 1; j < arr.length; j++) {
        const key = 1024 * arr[i] + arr[j];
        counts.set(key, (counts.get(key) || 0) + 1);
      }
    }
    let best = null, freq = 1;
    for (const [key, count] of counts)
      if (count > freq) { best = key; freq = count; }
    if (best === null) break;
    const a = best >>> 10, b = best % 1024, tmp = prog.xor(a, b);
    for (const arr of expr) {
      if (!arr.includes(a) || !arr.includes(b)) continue;
      arr.splice(arr.indexOf(a), 1); arr.splice(arr.indexOf(b), 1); arr.push(tmp);
    }
  }
  const outs = expr.map(arr => {
    while (arr.length > 1) {
      arr.sort((i,j) => prog.depth[i]-prog.depth[j]);
      const [a,b] = arr.splice(0, 2);
      arr.push(prog.xor(a,b));
    }
    return arr[0];
  });
  prog.outputs = [0, 1, 2].map(i => outs.slice(7 * i, 7 * i + 7));
  return prog;
}

// Use actual physical 4-bit cells for an independent check of the literal T
// and both powers added by collapsing the two denominator factors.
const timesAlpha = [0,2,3,1], timesAlpha2 = [0,3,1,2], square = [0,1,3,2];
function tick(v) {
  return v.map((val, i) => {
    const prev = v[mod(i-1)], x = square[prev & 3], y = square[prev >> 2];
    return (square[val & 3] ^ timesAlpha[x] ^ y) |
      ((square[val >> 2] ^ x ^ timesAlpha2[y]) << 2);
  });
}
function verifyLiteral(j,k,l,model) {
  for (let i = 0; i < 24; i++) {
    const six = Array(6).fill(0);
    six[i >> 2] = 1 << (i % 4);
    const input = evenColumn(six);
    let v = input;
    for (let t = 0; t < 2 * model.power; t++) v = tick(v);
    v = rotate(v, model.shift);
    v = zipXor(rotate(v,j), rotate(v,k));
    v = zipXor(rotate(v,j), rotate(v,l));
    assert.deepEqual(v, input);
  }
}
let state = 0xbc197ea5;
function randomWord() {
  state ^= state << 13; state ^= state >>> 17; state ^= state << 5;
  return state >>> 0;
}

function run() {
  const parity = [4,5,6], gen = binaryInverse(parity);
  const fixtures = [];
  // All 24 payload basis cases exhaustively verify these binary-linear maps;
  // 32 extra random stripes carry 32 bit slices in parallel per lane.
  for (let trial = 0; trial < 56; trial++) {
    const word = LANES.map(zero);
    for (let c = 0; c < 4; c++) {
      const six = Array.from({length:6}, (_,i) =>
        trial < 24 ? Number(6*c+i === trial) : randomWord());
      word[c] = evenColumn(six);
    }
    const parityWords = applyBinaryInverse(gen, syndromes(word, [0,1,2,3]));
    parity.forEach((c, i) => { word[c] = parityWords[i]; });
    assert.deepEqual(syndromes(word, LANES), [zero(),zero(),zero()]);
    fixtures.push(word);
  }
  let twoTap = 0, threeTap = 0;
  const patterns = triplets.map(erased => {
    const surviving = LANES.filter(j => !erased.includes(j));
    for (const j of erased) {
      const [k,l] = erased.filter(x => x !== j);
      const o = orbitInverse(j,k,l);
      assert.equal(o.mask, inverseBySearch(product(binomial(j,k),binomial(j,l))));
      verifyLiteral(j,k,l,o);
      if (bits(o.mask).length === 2) twoTap++; else threeTap++;
    }
    const expr = matrixExpressions(binaryInverse(erased));
    const programs = {
      elimination: repairProgram(erased,'elimination'),
      orbit: repairProgram(erased,'orbit'),
      conventional: repairProgram(erased,'conventional'),
      binaryMatrixCSE: directCSE(expr),
      depthOptimalBalanced: directBalanced(expr),
    };
    assert.deepEqual(programs.orbit.gates,programs.conventional.gates);
    assert.deepEqual(programs.orbit.outputs,programs.conventional.outputs);
    for (const word of fixtures) {
      const synd = syndromes(word, surviving), expected = erased.map(j => word[j]);
      for (const prog of Object.values(programs)) assert.deepEqual(prog.run(synd),expected);
    }
    return {erased, minimumTapsPerLane:[...new Set(expr.map(e => e.length))],
      circuits:Object.fromEntries(Object.entries(programs).map(
      ([name,prog]) => [name,prog.cost()]))};
  });
  assert.equal(twoTap,84); assert.equal(threeTap,21);
  const costs = {};
  for (const variant of Object.keys(patterns[0].circuits)) {
    const vals = patterns.map(p => p.circuits[variant]);
    const summarize = metric => { const a=vals.map(x => x[metric]); return {
      min:Math.min(...a), max:Math.max(...a), total:a.reduce((s,x)=>s+x,0)}; };
    costs[variant] = {gates:summarize('gates'), depth:summarize('depth')};
  }
  return {
    measured:'two-input word XOR gate count and dependency depth from three syndromes to three reconstructed columns; no hardware timing',
    sharedSyndromeConstruction:'For each of 3 syndrome columns, XOR the four surviving columns after fixed rotations. A straightforward shared front-end uses 63 word XORs and can have depth two.',
    code:'Seven columns, four data plus three parity. Each column has six free lanes and a seventh parity lane. Checks sum_j z^(kj) Cj=0 for k=0,1,2.',
    reference:'https://www.mdpi.com/1099-4300/24/10/1499',
    seed:'0xbc197ea5', payloadBasisCases:24, random32BitParallelStripes:32,
    testedMissingTriples:patterns.length, fullRepairChecksPerMethod:patterns.length*fixtures.length,
    literalPhysicalFourBitBasisChecks:24*105, twoTap, threeTap,
    denominatorOnlyAll105:{twoUnfusedDivisionsEach:105*16,
      twoUnfusedExcept21DuplicatePowersMerged:84*16+21*8,
      fused:twoTap*7+threeTap*8},
    conventionalOrbitSchedulesIdenticalForAllPatterns:true, costs, patterns
  };
}
const report = run();
fs.writeFileSync(path.join(__dirname,'seven_cell_triple_results.json'),JSON.stringify(report,null,2)+'\n');
console.log(JSON.stringify({costs:report.costs,twoTap:report.twoTap,threeTap:report.threeTap}));

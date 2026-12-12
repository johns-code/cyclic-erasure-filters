"""Verify seven-lane array-code repair, including a literal seven-cell shtuka.

Run: python seven_cell_raid.py --output seven_cell_raid_results.json
No dependencies. All circuits solve x[i] XOR x[i-d] = y[i] with even-parity
input and output, for nonzero d modulo seven. Timing is deliberately excluded:
the hardware metric is two-input lane XORs and their logic depth.
"""

import argparse
import itertools
import json
import random
from functools import reduce
from operator import xor
from pathlib import Path


N = 7
SOURCE = "https://www.mdpi.com/1099-4300/24/10/1499"


def parity(words):
    return reduce(xor, words, 0)


def rotate(words, distance):
    return [words[(i - distance) % N] for i in range(N)]


def combine(left, right):
    return [a ^ b for a, b in zip(left, right)]


def forward(words, distance):
    return combine(words, rotate(words, distance))


def recurrence(y, d):
    """Published Lemma 2 applied as written, giving the even representative."""
    x = [0] * N
    x[0] = y[2*d % N] ^ y[4*d % N] ^ y[6*d % N]
    for j in range(1, N):
        i = j * d % N
        x[i] = x[(i-d) % N] ^ y[i]
    return x


# GF(4) is represented by 0,1,alpha,alpha+1; alpha^2=alpha+1.
# One nibble stores the two physical symbols [low pair, high pair].
def square_cell(v):
    square = (0, 1, 3, 2)
    return square[v & 3] | (square[v >> 2] << 2)


def project(v):
    x, y = v & 3, v >> 2
    alpha_x = (0, 2, 3, 1)[x]
    alpha2_y = (0, 3, 1, 2)[y]
    return (alpha_x ^ y) | ((x ^ alpha2_y) << 2)


def tick(cells, d):
    squared = [square_cell(v) for v in cells]
    return [v ^ project(squared[(i-d) % N]) for i, v in enumerate(squared)]


def literal_inverse(words, d):
    """Apply T^12 in the original four-bit physical basis, one nibble at a time."""
    out = [0] * N
    for shift in range(0, max(4, max(words).bit_length()), 4):
        cells = [(v >> shift) & 15 for v in words]
        for _ in range(12):
            cells = tick(cells, d)
        for i, value in enumerate(cells):
            out[i] |= value << shift
    return out


# Input XOR masks differing by 0b1111111 are equal on the even-parity domain.
def canonical(mask):
    return min(mask, mask ^ 127)


INPUTS = tuple(canonical(1 << i) for i in range(N))
TARGETS = tuple(canonical(sum(1 << ((i-j) % N) for j in (1, 3, 5)))
                for i in range(N))
PAIRS = tuple(itertools.combinations(range(N), 2))


def plan(seeds, depth):
    """Create all target outputs reachable with these first-level extra gates.

    Each gate tuple is (output, left, right, depth). Names reference lane
    words; all indices are in unit-stride coordinates.
    """
    names = {mask: f"y{i}" for i, mask in enumerate(INPUTS)}
    gates = []
    for i, j in seeds:
        mask = canonical(INPUTS[i] ^ INPUTS[j])
        name = f"u{i}{j}"
        gates.append((name, names[INPUTS[i]], names[INPUTS[j]], 1))
        names[mask] = name
    for level in range(2, depth+1):
        available = list(names)
        for a, b in itertools.combinations(available, 2):
            mask = canonical(a ^ b)
            if mask in TARGETS and mask not in names:
                name = f"x{TARGETS.index(mask)}"
                gates.append((name, names[a], names[b], level))
                names[mask] = name
    return gates if all(m in names for m in TARGETS) else None


def synthesize():
    # Lower bound: seven outputs have minimum support 3 (their alternative
    # representations are complementary quadruples). They are distinct; the
    # first XOR of two inputs is necessarily an eighth, intermediate signal.
    assert len(set(TARGETS)) == 7
    assert all(min(v.bit_count(), 7-v.bit_count()) == 3 for v in TARGETS)
    frontier = {}
    for gates, depth in ((8, 4), (9, 3), (11, 2)):
        for seeds in itertools.combinations(PAIRS, gates-7):
            found = plan(seeds, depth)
            if found:
                assert len(found) == gates
                frontier[f"{gates}_xor_depth_{depth}"] = found
                break
        else:
            raise AssertionError((gates, depth))
    # In an eight-gate circuit only the first gate can be an intermediate;
    # subsequent gates must be the seven targets. At depth two every
    # non-output that feeds an output must be a first-level input pair.
    rejected = {}
    for label, (budget, depth) in {
            "depth_3_with_8_gates": (1, 3),
            "depth_2_with_10_or_fewer_gates": (3, 2)}.items():
        count = 0
        for k in range(budget+1):
            for seeds in itertools.combinations(PAIRS, k):
                assert plan(seeds, depth) is None
                count += 1
        rejected[label] = count
    return frontier, rejected


def solve_plan(gates, y, d):
    wires = {f"y{i}": y[i*d % N] for i in range(N)}
    for name, a, b, _ in gates:
        wires[name] = wires[a] ^ wires[b]
    x = [0] * N
    for i in range(N):
        x[i*d % N] = wires[f"x{i}"]
    return x


def make_stripe(data):
    # A concrete row/diagonal array with seven even-parity data columns
    # and two parity columns. Column j contributes z^j c_j to Q.
    p, q = [0]*N, [0]*N
    for j, col in enumerate(data):
        p = combine(p, col)
        q = combine(q, rotate(col, j))
    return data + [p, q]


def repair(received, solver):
    cols = list(received)
    missing = [j for j in range(N) if cols[j] is None]
    p, q = cols[N:]
    for j, col in enumerate(cols[:N]):
        if col is not None:
            if p is not None:
                p = combine(p, col)
            if q is not None:
                q = combine(q, rotate(col, j))
    if len(missing) == 2:
        j, k = missing
        y = combine(p, rotate(q, -j))
        cols[k] = solver(y, k-j)
        cols[j] = combine(p, cols[k])
    elif len(missing) == 1:
        j = missing[0]
        cols[j] = p if p is not None else rotate(q, -j)
    return make_stripe(cols[:N])


def tests(stripe_count, seed):
    frontier, rejected = synthesize()
    solvers = {"literal_T12": literal_inverse, "published_Lemma_2": recurrence}
    for label, gates in frontier.items():
        solvers[label] = lambda y, d, g=gates: solve_plan(g, y, d)
    for d in range(1, N):
        # Complete six-dimensional scalar domain. Apply per-plane, also
        # exercising all 24 generators of the physical GF(4)^2 parity code.
        for mask in range(128):
            if mask.bit_count() % 2:
                continue
            for plane in range(4):
                x = [((mask >> i) & 1) << plane for i in range(N)]
                y = forward(x, d)
                assert tick(tick(x, d), d) == y
                for solver in solvers.values():
                    assert solver(y, d) == x

    rng = random.Random(seed)
    for _ in range(stripe_count):
        data = []
        for _ in range(N):
            col = [rng.getrandbits(32) for _ in range(N-1)]
            data.append(col + [parity(col)])
        stripe = make_stripe(data)
        for a, b in itertools.combinations(range(N+2), 2):
            received = stripe.copy()
            received[a] = received[b] = None
            for solver in solvers.values():
                assert repair(received, solver) == stripe
    return {
        "primitive": "even x satisfying x_i XOR x_(i-d) = y_i on seven lanes",
        "distances": list(range(1, 7)),
        "published_division": {"source": SOURCE, "section": "2.2, Lemma 2",
                               "two_input_lane_xors": 8, "serial_depth_as_written": 8},
        "metric": "two-input XOR of full lanes, free fixed wiring/fanout, all seven even-parity inputs available and all seven even-parity outputs required",
        "minimum_gates_proof": "Seven distinct desired forms have minimum support three on the parity subspace. Thus the first XOR of two input lanes is an intermediate, in addition to seven output gates.",
        "depth_certificate": "With eight gates the sole intermediate is a first-level pair. With depth two all useful intermediates are first-level pairs. Exhaustively try those subsets, closing on all target gates up to the tested depth. Depth one is impossible by target support.",
        "rejected_auxiliary_pair_subsets": rejected,
        "pareto_circuits_in_unit_stride_coordinates": frontier,
        "literal_T12": "Each tick squares both GF(4) components then adds B times the previous squared cell, B=[[alpha,1],[1,alpha^2]]. Twelve ticks implement the inverse; no scalar XOR-count inference for these raw ticks.",
        "correctness": {"solvers": list(solvers), "even_scalar_words": 64,
                        "physical_bit_planes": 4, "all_strides_plane_tests_per_solver": 64*4*6,
                        "seed": seed, "random_stripes": stripe_count,
                        "word_bits_per_lane": 32, "data_columns": 7, "parity_columns": 2,
                        "two_data_erasure_patterns_per_stripe": 21,
                        "all_two_column_patterns_per_stripe": 36,
                        "full_stripe_recoveries_per_solver": 36*stripe_count},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stripes", type=int, default=32)
    parser.add_argument("--seed", type=int, default=20261212)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.stripes < 1:
        parser.error("at least one stripe is required")
    result = json.dumps(tests(args.stripes, args.seed), indent=2) + "\n"
    if args.output:
        args.output.write_text(result, encoding="utf-8")
    print(result)

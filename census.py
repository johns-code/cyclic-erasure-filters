"""Reproduce the direct inverse-weight census with Python 3.10 or later."""

import argparse
import json
from collections import Counter
from math import comb, gcd, isqrt
from pathlib import Path


def multiply(a, b):
    """Multiply polynomials in F_2[z], stored as integer coefficient masks."""
    result = 0
    while b:
        bit = b & -b
        result ^= a << (bit.bit_length() - 1)
        b ^= bit
    return result


def divide(a, b):
    """Return polynomial quotient and remainder over F_2."""
    if not b:
        raise ZeroDivisionError("polynomial divisor is zero")
    quotient = 0
    while a.bit_length() >= b.bit_length():
        shift = a.bit_length() - b.bit_length()
        quotient ^= 1 << shift
        a ^= b << shift
    return quotient, a


def inverse(a, modulus):
    """Use extended polynomial Euclid. Return None for nonunits."""
    old_r, r = modulus, a
    old_s, s = 0, 1
    while r:
        q, remainder = divide(old_r, r)
        old_r, r = r, remainder
        old_s, s = s, old_s ^ multiply(q, s)
    if old_r != 1:
        return None
    return divide(old_s, modulus)[1]


def rotate(word, stride, n):
    return ((word << stride) | (word >> (n - stride))) & ((1 << n) - 1)


def verify_filter(n, b, word):
    """Apply both physical differences in F_2[z]/(z^n-1)."""
    first = word ^ rotate(word, b, n)
    actual = first ^ rotate(first, 1, n)
    if actual != (1 << n) - 2:
        raise ValueError(f"physical filter failed at n={n}, b={b}")


def collect_weights(n):
    """Measure inverse weights for (1+z)(1+z^b), before checking the theorem."""
    all_ones = (1 << n) - 1
    weights = {}
    for b in range(1, n):
        denominator = multiply(0b11, 1 | (1 << b))
        candidate = inverse(denominator, all_ones)
        if (candidate is None) != (gcd(b, n) != 1):
            raise ValueError(f"unexpected invertibility at n={n}, b={b}")
        if candidate is not None:
            verify_filter(n, b, candidate)
            verify_filter(n, b, candidate ^ all_ones)
            weights[b] = min(candidate.bit_count(), n - candidate.bit_count())
    return weights


def is_prime(n):
    return all(n % d != 0 for d in range(2, isqrt(n) + 1))


def prime_census(p, k, weights):
    # Each normalized triple (0, 1, t) stands for p(p-1) ordered triples.
    # Each unordered triple has 3! orderings, all with the same number of minima.
    classes = Counter()
    for t in range(2, p):
        sites = (0, 1, t)
        optimal = set()
        midpoints = set()
        for i, target in enumerate(sites):
            left = sites[(i + 1) % 3]
            right = sites[(i + 2) % 3]
            ratio = (right - target) * pow(left - target, -1, p) % p
            w = weights[ratio]
            if w == k:
                optimal.add(target)
            if (2 * target - left - right) % p == 0:
                midpoints.add(target)
                if w != (p - 1) // 2:
                    raise ValueError(f"wrong midpoint cost at p={p}, t={t}")
        if p >= 11:
            if len(optimal) == 3 or (len(optimal) == 2) != bool(midpoints):
                raise ValueError(f"progression characterization failed at p={p}, t={t}")
            if midpoints and optimal != set(sites) - midpoints:
                raise ValueError(f"optimal-site identities failed at p={p}, t={t}")
        classes[len(optimal)] += 1

    totals = [classes[j] * p * (p - 1) for j in range(4)]
    if any(total % 6 for total in totals):
        raise ValueError(f"affine counts do not divide by six at p={p}")
    counts = [total // 6 for total in totals]
    triples = comb(p, 3)
    if sum(counts) != triples:
        raise ValueError(f"wrong triple total at p={p}")
    divisors = sum(k % d == 0 for d in range(1, k + 1))
    marked = sum(j * count for j, count in enumerate(counts))
    if marked != p * (p - 1) * divisors:
        raise ValueError(f"target census failed at p={p}")
    if p >= 11:
        pairs = p * (p - 1) // 2
        singles = p * (p - 1) * (divisors - 1)
        if counts != [triples - pairs - singles, singles, pairs, 0]:
            raise ValueError(f"triple census failed at p={p}")
    return {
        "prime": p,
        "minimum_taps": k,
        "unordered_triples": triples,
        "triples_by_number_of_optimal_targets_0_to_3": counts,
        "optimal_target_choices": marked,
        "total_target_choices": 3 * triples,
    }


def census():
    ratios = units = matched = 0
    rows = []
    for n in range(5, 256, 2):
        weights = collect_weights(n)
        ratios += n - 1
        units += len(weights)
        k = (n + 1) // 4
        for b, weight in weights.items():
            t = b * pow(2, -1, n) % n
            q = min(t, n - t)
            if weight < k or (weight == k) != (k % q == 0):
                raise ValueError(f"divisor criterion failed at n={n}, b={b}")
            matched += weight == k
        if n <= 127 and is_prime(n):
            rows.append(prime_census(n, k, weights))

    return {
        "oracle": "Extended Euclid in F_2[z] modulo Q_n=1+z+...+z^(n-1). Both length-n inverse representatives were checked by physical cyclic convolution against Q_n+1.",
        "normalization": "The first gap is the unit 1. The second gap b runs from 1 through n-1, including repeated gap 1 as an operator check. Nonunit b has no inverse. Actual three-site erasures exclude b=1.",
        "lengths": {"first_odd_n": 5, "last_odd_n": 255, "count": 126},
        "operator_checks": {
            "normalized_ratios": ratios,
            "unit_ratios": units,
            "nonunit_ratios_rejected": ratios - units,
            "unit_ratios_attaining_support_bound": matched,
            "physical_products_checked": 2 * units,
        },
        "prime_census_method": "Each affine class (0,1,t) is tested at all three targets with the Euclidean weights. Counts are expanded by p(p-1)/6 to represent unordered triples.",
        "prime_rows": rows,
        "unordered_prime_triples_represented": sum(row["unordered_triples"] for row in rows),
        "primes_with_at_least_one_optimal_target_in_every_triple": [
            row["prime"] for row in rows if row["triples_by_number_of_optimal_targets_0_to_3"][0] == 0
        ],
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--output", type=Path, help="Write the computed report to this JSON file.")
    mode.add_argument("--check", type=Path, help="Compare all computed fields with this JSON file.")
    args = parser.parse_args()
    report = census()
    if args.check:
        frozen = json.loads(args.check.read_text(encoding="utf-8"))
        if report != frozen:
            raise SystemExit("Computed report differs from the supplied JSON.")
        checks = report["operator_checks"]
        print(f"PASS. {checks['normalized_ratios']:,} ratios checked; "
              f"{report['unordered_prime_triples_represented']:,} prime-length triples represented.")
    else:
        rendered = json.dumps(report, indent=2) + "\n"
        if args.output:
            args.output.write_bytes(rendered.encode("utf-8"))
        else:
            print(rendered, end="")

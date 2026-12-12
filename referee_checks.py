"""Independent physical-lane tests for the sparse inverse classification (Python 3.10+).

The exhaustive oracle acts directly on bits. It uses neither polynomial inversion
nor the proposed divisor criterion when constructing the minimum-weight answers.
"""

from collections import Counter
from itertools import combinations
from math import gcd


def rotate(word, shift, n):
    shift %= n
    return ((word << shift) | (word >> (n - shift))) & ((1 << n) - 1)


def differences(word, gaps, n):
    for gap in gaps:
        word ^= rotate(word, gap, n)
    return word


def apply_mask(mask, word, n):
    output = 0
    for j in range(n):
        if mask & (1 << j):
            output ^= rotate(word, j, n)
    return output


def check_physical_basis(mask, gaps, n):
    # These n-1 independent words span every physical even-parity column.
    for i in range(1, n):
        word = 1 | (1 << i)
        if apply_mask(mask, differences(word, gaps, n), n) != word:
            raise AssertionError((n, gaps, mask, word))


def exhaustive_inverses(n, gaps, gray_flips):
    # Adjacent-pair rotations span the even columns. A cyclic filter fixes all of
    # them iff it fixes this one generator. Verify every survivor on a second basis.
    generator = 3
    image = differences(generator, gaps, n)
    shifted = [rotate(image, j, n) for j in range(n)]
    output = 0
    candidates = []
    for index, changed_lane in enumerate(gray_flips, start=1):
        output ^= shifted[changed_lane]
        if output == generator:
            mask = index ^ (index >> 1)
            check_physical_basis(mask, gaps, n)
            candidates.append(mask)
    # The skipped zero mask maps the nonzero generator to zero.
    if len(candidates) != 2 or (candidates[0] ^ candidates[1]) != (1 << n) - 1:
        raise AssertionError((n, gaps, candidates))
    return min(mask.bit_count() for mask in candidates)


def check_triple_incidence(n, minimum_weights, k, divisors, prime):
    """Use the measured individual inverse weights to count complete erasure triples."""
    counts = Counter()
    for triple in combinations(range(n), 3):
        sharp_targets = 0
        progression = False
        for target in triple:
            a, b = sorted((other - target) % n for other in triple if other != target)
            if minimum_weights.get((a, b)) == k:
                sharp_targets += 1
            if (a + b) % n == 0 and gcd(a, n) == 1:
                progression = True
        if (sharp_targets >= 2) != progression or sharp_targets > 2:
            raise AssertionError((n, triple, sharp_targets, progression))
        counts[sharp_targets] += 1
    if prime and (counts[2] != n * (n - 1) // 2 or
                  counts[1] != n * (n - 1) * (divisors - 1)):
        raise AssertionError((n, counts))
    print(f"      complete triples by count of sharp targets: {dict(sorted(counts.items()))}")


def check_three_erasure_targets():
    pair_count = mask_count = sharp_count = 0
    for n in range(5, 18, 2):
        k = (n + 1) // 4
        units = [a for a in range(1, n) if gcd(a, n) == 1]
        gray_flips = [(i & -i).bit_length() - 1 for i in range(1, 1 << n)]
        histogram = Counter()
        minimum_weights = {}
        for a, b in combinations(units, 2):
            weight = exhaustive_inverses(n, (a, b), gray_flips)
            t = b * pow(2 * a, -1, n) % n
            q = min(t, n - t)
            if weight < k or ((weight == k) != (k % q == 0)):
                raise AssertionError((n, a, b, weight, k, q))
            histogram[weight] += 1
            minimum_weights[a, b] = weight
        # At a fixed target, count unordered pairs of distinct unit gaps. For a
        # composite n, the two other columns can have a nonunit mutual gap.
        divisors = sum(k % d == 0 for d in range(1, k + 1))
        if histogram[k] != len(units) * divisors:
            raise AssertionError((n, units, histogram))
        pairs = sum(histogram.values())
        print(f"n={n:2d}  sharp={histogram[k]:3d}/{pairs:<3d}  weights={dict(sorted(histogram.items()))}")
        if n >= 11:
            check_triple_incidence(n, minimum_weights, k, divisors, len(units) == n - 1)
        pair_count += pairs
        sharp_count += histogram[k]
        mask_count += pairs * (1 << n)
    print(f"{pair_count} target-normalized gap pairs; {sharp_count} sharp; "
          f"{mask_count:,} pair-and-mask combinations, including the zero filter.")


def check_mersenne_targets():
    # Denominator-only test. In a composite-length ring, other targets of the
    # same erasure pattern can fail to be invertible.
    total = 0
    for m in range(3, 8):
        n = (1 << m) - 1
        gaps = [1 << j for j in range(m - 1)]
        mask = 1 | (1 << (1 << (m - 1)))
        check_physical_basis(mask, gaps, n)
        total += n - 1
    print(f"Mersenne lengths 7, 15, 31, 63, 127: two-shift inverse passed "
          f"on all {total} physical basis cases.")


if __name__ == "__main__":
    check_three_erasure_targets()
    check_mersenne_targets()

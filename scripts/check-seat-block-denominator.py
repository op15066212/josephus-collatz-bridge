"""Finite cross-check of cyclic seat-block denominators, not a cycle proof.

Run: python -B scripts/check-seat-block-denominator.py [--max-length 14]
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from itertools import product


Bits = tuple[int, ...]


def coefficients(word: Bits) -> tuple[int, int]:
    """Return signed gap D and the affine numerator C by coefficient folding."""
    defect = 0
    rises = 0
    for i, bit in enumerate(word):
        if bit:
            rises += 1
            defect = 3 * defect + (1 << i)
    return (1 << len(word)) - 3**rises, defect


def direct_defect(word: Bits) -> int:
    """Compute C by summing contributions, independently of folding."""
    return sum((1 << i) * 3 ** sum(word[i + 1 :]) for i, bit in enumerate(word) if bit)


def verify(max_length: int) -> tuple[int, int, int]:
    words = positive_gap = rotations = 0
    for k in range(1, max_length + 1):
        for word in product((0, 1), repeat=k):
            gap, c = coefficients(word)
            expected_gap = (1 << k) - 3 ** sum(word)
            if c != direct_defect(word) or gap != expected_gap:
                raise AssertionError(("coefficient", word, gap, c))
            next_gap, next_c = coefficients(word[1:] + word[:1])
            expected = 3 * c + gap if word[0] else c
            if next_gap != gap or 2 * next_c != expected:
                raise AssertionError(("signed balance", word, gap, c, next_gap, next_c))
            words += 1
            if gap <= 0:
                continue
            positive_gap += 1
            denominator = Fraction(c, gap).denominator
            for j in range(k):
                shifted = word[j:] + word[:j]
                shifted_gap = (1 << k) - 3 ** sum(shifted)
                shifted_denominator = Fraction(direct_defect(shifted), shifted_gap).denominator
                if shifted_denominator != denominator:
                    raise AssertionError(("reduced denominator", word, shifted, denominator, shifted_denominator))
                rotations += 1
    return words, positive_gap, rotations


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-length", type=int, default=14, choices=range(1, 17))
    args = parser.parse_args()
    words, positive_gap, rotations = verify(args.max_length)
    print(f"{words} signed balances; {positive_gap} positive gaps; {rotations} denominator comparisons")


if __name__ == "__main__":
    main()

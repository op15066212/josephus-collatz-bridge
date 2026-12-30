"""Exact arithmetic for docs/ShortExitCycle.md (Python standard library only).

The real logarithm identities and the use of Matveev are in the proof, not
certified by this script. Run normally, without Python's -O flag.
"""

from fractions import Fraction


def log_bounds(value: int, terms: int) -> tuple[Fraction, Fraction]:
    t = Fraction(value - 1, value + 1)
    partial = 2 * sum(t ** (2 * i + 1) / (2 * i + 1) for i in range(terms))
    tail = 2 * t ** (2 * terms + 1) / (2 * terms + 1) / (1 - t * t)
    return partial, partial + tail


def main() -> None:
    n_upper = 10**12
    finite_start = 32

    # Rational leaves in the comparison following Matveev's theorem.
    assert Fraction(14, 10) * 30**5 * 24 * 4 < 4 * 10**9
    assert 2**9 < 24**2  # 2^(4.5) < 24
    assert 16 * n_upper < 2**50
    assert Fraction(3, 2) * n_upper - 1 > 4 * 10**9 * 51

    lo2, hi2 = log_bounds(2, 85)
    lo3, hi3 = log_bounds(3, 85)
    low_ratio, high_ratio = lo3 / hi2, hi3 / lo2
    left = Fraction(1193652440098, 753110839881)
    right = Fraction(8573543875303, 5409303924479)
    assert left < low_ratio < high_ratio < right - Fraction(1, 10**27)
    assert right.numerator * left.denominator - left.numerator * right.denominator == 1
    assert left.denominator + right.denominator > 2 * n_upper
    assert Fraction(7, 2 ** (3 * finite_start)) < Fraction(1, 10**27)

    # n=0 is handled directly in the paper; include it as a control.
    hits = []
    cases = 0
    for n in range(finite_start):
        for b in range(2, n + 3):
            cases += 1
            gap = 2 ** (3 * n + b) - 3 ** (2 * n + 1)
            numerator = 7 * 2 ** (b - 2) - 5
            if gap > 0 and numerator % gap == 0:
                hits.append((n, b, numerator // gap))
    assert hits == [(0, 2, 2)]
    print(f"Rational interval and determinant: OK; {cases} pairs; only (n,b,q)=(0,2,2).")


if __name__ == "__main__":
    main()

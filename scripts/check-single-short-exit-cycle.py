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
    assert left.denominator + right.denominator > 2 * n_upper + 4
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

    # Two direct exits, rotated so the first short run is the longer one.
    assert Fraction(n_upper, 2) - 2 > 4 * 10**9 * 51
    assert Fraction(16, 2**100) < Fraction(1, 10**27)
    two_exit_hits = []
    clock_pairs = 0
    splits = 0
    for s in range(100):
        gain = 3 ** (2 * s + 2)
        for total_halvings in range(4, s + 5):
            den = 2 ** (3 * s + total_halvings)
            gap = den - gain
            if gap <= 0 or gap * 2**s >= 4 * den:
                continue
            clock_pairs += 1
            for n in range((s + 1) // 2, s + 1):
                m = s - n
                for b in range(2, total_halvings - 1):
                    splits += 1
                    c = total_halvings - b
                    numerator = (
                        8**n * (7 * 2**b - 20) * 3 * 9**m
                        + 8**s * 2**b * (7 * 2**c - 20)
                    )
                    u, rem = divmod(numerator, gap)
                    if rem or u < 8 or u % (4 * 8**n):
                        continue
                    v = Fraction(3 * 9**n * u, 8**n * 2**b) + 7 - Fraction(20, 2**b)
                    if v.denominator == 1 and v >= 8 and not v.numerator % (4 * 8**m):
                        two_exit_hits.append((n, m, b, c, u - 7, v.numerator - 7))
    assert two_exit_hits == [(0, 0, 2, 2, 1, 1)]
    print(f"Two exits: {clock_pairs} clock pairs, {splits} splits, only the trivial cycle.")

def parts(total: int, size: int, lower: int):
    if size == 1:
        if total >= lower:
            yield (total,)
        return
    for head in range(lower, total - (size - 1) * lower + 1):
        for tail in parts(total - head, size - 1, lower):
            yield (head, *tail)


def compose_and_check(counts: tuple[int, ...], drops: tuple[int, ...]) -> int | None:
    """Return the only possible seed, if it passes every exact entrance test."""
    gain, offset, den = 1, 0, 1
    edges = []
    for n, b in zip(counts, drops, strict=True):
        edge_gain = 3 * 9**n
        edge_den = 8**n * 2**b
        edge_offset = 8**n * (7 * 2**b - 20)
        edges.append((n, edge_gain, edge_den, edge_offset))
        gain, offset, den = edge_gain * gain, edge_gain * offset + edge_offset * den, edge_den * den
    assert den > gain
    u, rem = divmod(offset, den - gain)
    if rem:
        return None
    first = u
    for n, edge_gain, edge_den, edge_offset in edges:
        if u < 8 or u % (4 * 8**n):
            return None
        u, rem = divmod(edge_gain * u + edge_offset, edge_den)
        if rem:
            return None
    return first - 7 if u == first else None


def check_more_exits() -> None:
    assert 9**16 < 8**17
    assert Fraction(9, 8)**12 * Fraction(385, 512)**5 < 1
    for exits, numerator, denominator, finite_bound in [(3, 5, 6, 128), (4, 3, 5, 180)]:
        eta = Fraction(3, exits) * Fraction(16, 17)**(exits - 1)
        assert eta > Fraction(numerator, denominator)
        assert eta * 10**12 / 2 - 4 > 4 * 10**9 * 51
        assert Fraction(28 * exits, 2**(numerator * finite_bound // denominator)) < Fraction(1, 10**27)
        clock_pairs, splits, hits = 0, 0, []
        for s in range(finite_bound):
            gain = 3 ** (2 * s + exits)
            for halves in range(2 * exits, s + 2 * exits + 1):
                den = 2 ** (3 * s + halves)
                gap = den - gain
                if gap <= 0 or gap**denominator * 2**(numerator*s) >= (7*exits*den)**denominator:
                    continue
                clock_pairs += 1
                for counts in parts(s, exits, 0):
                    if counts[0] != max(counts):
                        continue
                    for drops in parts(halves, exits, 2):
                        splits += 1
                        hit = compose_and_check(counts, drops)
                        if hit is not None:
                            hits.append((counts, drops, hit))
        assert hits == [((0,) * exits, (2,) * exits, 1)]
        print(f"{exits} exits: {clock_pairs} clock pairs, {splits} splits, only the trivial cycle.")


if __name__ == "__main__":
    main()
    check_more_exits()

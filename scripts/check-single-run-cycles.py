"""Replay a bounded grid of single-run cycle words with exact integers."""

from math import gcd


def even_boundary_step(n: int, k: int) -> int | None:
    """One even state, then exactly k odd states in the shortened clock."""
    if n <= 0 or n % 2:
        return None
    n //= 2
    for _ in range(k):
        if n % 2 != 1:
            return None
        n = (3 * n + 1) // 2
    return n if n % 2 == 0 else None


def check(k: int, z: int) -> tuple[int, int, bool]:
    clock = k + 1 + z
    d = 2**clock - 3**k
    reduced = d > 0 and (2 ** (z + 1) - 1) % d == 0

    # Compute the raw affine data independently, by composing edges.
    den, gain, off = 1, 1, 0
    for count in (k,) + (0,) * z:
        edge_den, edge_gain = 2 ** (count + 1), 3**count
        off = edge_gain * off + den * edge_den
        den *= edge_den
        gain *= edge_gain
    gap = den - gain
    assert gap == d
    accepted = False
    root = 0
    if gap > 0:
        quotient, residue = divmod(off, gap)
        root = quotient - 2
        if residue == 0 and root > 0 and root % 2 == 0:
            point = even_boundary_step(root, k)
            for _ in range(z):
                if point is None:
                    break
                point = even_boundary_step(point, 0)
            accepted = point == root
    assert reduced == accepted
    if accepted:
        assert gcd(k, clock) == 1
    return clock, root, accepted


def main() -> None:
    counts, pruned = 0, 0
    found = []
    # A triangular finite search. The proof is not based on this bound.
    for k in range(1, 97):
        ticks = []
        for z in range(k + 4):
            clock, root, ok = check(k, z)
            counts += 1
            if gcd(k, clock) > 1:
                pruned += 1
                assert not ok
            if ok:
                ticks.append(clock)
                found.append((k, z, root))
        assert len(ticks) <= 1
    assert found == [(1, 0, 2)]
    print(f"bounded single-run words: {counts}; common-divisor controls: {pruned}")
    print(f"exact positive returns in this grid: {found}")


if __name__ == "__main__":
    main()
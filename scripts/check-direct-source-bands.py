"""Replay concrete direct-source words using only standard Collatz steps."""


def iterate(x: int, steps: int) -> int:
    for _ in range(steps):
        x = 3 * x + 1 if x % 2 else x // 2
    return x


def main() -> None:
    for w, t, m in ((27, 5, 31), (71, 10, 91), (1327, 15, 1891)):
        assert 0 < w < m and iterate(w, t) == m

    for j in range(1, 7):
        # q is chosen by a small residue search, not by the Lean proof.
        d = 3**j
        factor = 4**j
        matching = [q for q in range(d) if (2 + factor * q) % d == 0]
        assert len(matching) == 1
        for k in (0, 1, 2, 7):
            q = matching[0] + d * k
            target = 1 + d * q
            mid = 1 + factor * q
            source = 2**j * ((mid + 1) // d) - 1
            assert 0 < source < target and source % 2 == 1
            assert iterate(source, 2 * j) == mid
            assert iterate(mid, 3 * j) == target
            assert (2 + factor * (q + 1)) % d != 0
    print("24 diagonal paths, 24 adjacent phase exclusions, 3 named examples: PASS")

    for j in range(1, 7):
        mod = 3**j
        for q in range(1, 49):
            mid = 1 + 4**j * q
            target = 1 + mod * q
            remainder, depth = mid + 1, 0
            while remainder % 3 == 0:
                remainder //= 3
                depth += 1
            assert (depth > 0) == (q % 3 == 1)
            if not depth:
                continue
            candidates = [
                2**s * ((mid + 1) // 3**s) - 1 for s in range(1, depth + 1)
            ]
            assert min(candidates) == 2**depth * remainder - 1
            for s, source in enumerate(candidates, 1):
                assert iterate(source, 2 * s + 3 * j) == target

    # Same expansion, unequal depth succeeds but diagonal is not integral.
    assert 14850 % 27 == 0 and 14850 % 81 != 0
    assert iterate(4399, 6) == 14849 and iterate(14849, 12) == 4699
    print("96 maximal-depth comparisons, 4699 unequal-depth contrast: PASS")

    for k in range(10_000):
        m = 4647 + 46656 * k
        w = 3263 + 32768 * k
        assert m % 3 == 0 and m % 4 == 3
        assert m % 16 != 3 and m % 32 != 23 and m % 64 != 15
        assert 0 < w < m and iterate(w, 13) == 4 * m + 1
        assert iterate(w, 16) == iterate(m, 1)
    assert iterate(2175, 18) == iterate(4647, 1) == 13942
    seed = 34_110_183
    assert iterate(23_956_671, 16) == iterate(seed, 1)
    assert all(iterate(seed, t) >= seed for t in range(246))
    assert iterate(seed, 246) < seed
    print("10000 lifted meetings and the depth-six alternative: PASS")


if __name__ == "__main__":
    main()

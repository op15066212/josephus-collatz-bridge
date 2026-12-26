"""Exact independent replay for arbitrary folded cores and zero tails."""
from itertools import product


def raw_core(u):
    den, gain, extra = 1, 1, 0
    for k in u:
        g, d = 3**k, 2 ** (k + 1)
        extra = g * extra + den * (2 * g - d)
        den *= d
        gain *= g
    return den, gain, extra


def folded_path(x, word):
    for k in word:
        if x <= 0 or x % 2:
            return None
        x //= 2
        for _ in range(k):
            if x % 2 != 1:
                return None
            x = (3 * x + 1) // 2
    return x if x % 2 == 0 else None


def candidate_from_shifted_word(word):
    den, gain, offset = 1, 1, 0
    for k in reversed(word):
        d, g = 2 ** (k + 1), 3**k
        offset = d * (gain + offset)
        den *= d
        gain *= g
    gap = den - gain
    if gap <= 0:
        return None
    q, rem = divmod(offset, gap)
    x = q - 2
    return x if not rem and x > 0 and x % 2 == 0 and folded_path(x, word) == x else None


def main():
    total = valid = small_core = 0
    for n in range(1, 6):
        for u in product(range(6), repeat=n):
            D, G, E = raw_core(u)
            assert E >= 0
            small_core += int(any(k != 1 for k in u) and E < 2097152)
            for z in range(13):
                total += 1
                gap = (D << z) - G
                actual = candidate_from_shifted_word(u + (0,) * z)
                root = E // gap if gap > 0 and E > 0 and E % gap == 0 else None
                assert root == actual, (u, z, gap, E, root, actual)
                if root is not None:
                    valid += 1
                    assert D << z <= G + E // 2
                    assert z == 0 and all(k == 1 for k in u) and root == 2
    # If the strict positivity check is dropped, zero-only words pass divisibility.
    D, G, E = raw_core((0,))
    assert E == 0 and E % (D - G) == 0 and candidate_from_shifted_word((0,)) is None
    assert candidate_from_shifted_word((1,)) == 2
    print(f"bounded core/zero tails checked: {total}; positive returns in grid: {valid}")
    print(f"distinct nontrivial cores in grid with extra below 2,097,152: {small_core}")
    print("negative control: the all-zero fixed point is rejected by positivity")


if __name__ == "__main__":
    main()
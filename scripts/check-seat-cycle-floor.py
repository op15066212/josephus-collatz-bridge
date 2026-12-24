"""Independently replay the finite inputs of ForwardSeatCycleBound.lean.

Run from the public repository: python -B scripts/check-seat-cycle-floor.py
These checks do not test whether a cycle exists at the arithmetic boundary.
"""

def step(x):
    return (3 * x + 1) // 2 if x % 2 else x // 2


def slowest_to_one(starts, fuel):
    slowest = (0, 0)
    for start in starts:
        x = start
        for depth in range(fuel + 1):
            if x == 1:
                slowest = max(slowest, (depth, start))
                break
            x = step(x)
        else:
            raise AssertionError(("failed to reach 1", start, fuel))
    return slowest


def first_not_excluded(floor, depth_limit):
    q = 0
    for depth in range(1, depth_limit + 1):
        # Increasing q weakens the floor inequality at fixed depth.
        while 3 ** (q + 1) < 2**depth:
            q += 1
        if (3 * floor + 1) ** q >= 2**depth * floor**q:
            return depth, q
    return None


def lowest_mask8():
    kept = []
    for r in range(256):
        x = r
        q = 0
        for j in range(1, 9):
            q += x % 2
            x = step(x)
            if x <= r and 3**q < 2**j:
                break
        else:
            kept.append(r)
    return kept


def main():
    slowest = slowest_to_one(range(1, 4096), 150)
    first = first_not_excluded(4096, 233)
    if first != (233, 147) or slowest != (150, 3711):
        raise AssertionError((first, slowest))
    mask = lowest_mask8()
    candidates = [256 * t + r for t in range(16, 128) for r in mask]
    slowest2 = slowest_to_one(candidates, 200)
    first2 = first_not_excluded(32768, 485)
    if (len(mask), len(candidates), slowest2, first2) != (19, 2128, (194, 26623), (485, 306)):
        raise AssertionError((mask, len(candidates), slowest2, first2))
    # For excluded classes, direct replay on this interval must see a strict drop.
    for start in range(4096, 32768):
        if start % 256 in mask:
            continue
        x = start
        for _ in range(8):
            x = step(x)
            if x < start:
                break
        else:
            raise AssertionError(("excluded class failed to drop", start))
    print(f"4095 starts hit 1; longest prefix {slowest[0]} at start {slowest[1]}")
    print(f"first depth not excluded by the two inequalities at floor 4096: K={first[0]}, q={first[1]}")
    print(f"8-step mask keeps {len(mask)}/256 residues; {len(candidates)} starts replayed to 1")
    print(f"first depth not excluded by the two inequalities at floor 32768: K={first2[0]}, q={first2[1]}")


if __name__ == "__main__":
    main()

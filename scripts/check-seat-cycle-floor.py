"""Independently replay the finite inputs of ForwardSeatCycleBound.lean.

Run from the public repository: python -B scripts/check-seat-cycle-floor.py
These checks do not test whether a cycle exists at the arithmetic boundary.
"""

FLOOR = 4096
FUEL = 150
BOUNDARY_DEPTH = 233


def main():
    slowest = (0, 0)
    for start in range(1, FLOOR):
        x = start
        for depth in range(FUEL + 1):
            if x == 1:
                slowest = max(slowest, (depth, start))
                break
            x = (3 * x + 1) // 2 if x % 2 else x // 2
        else:
            raise AssertionError(("failed to reach 1", start, FUEL))
    first = None
    q = 0
    for depth in range(1, BOUNDARY_DEPTH + 1):
        # Largest q allowed by the strict gain gap; increasing q weakens
        # the floor inequality at fixed depth.
        while 3 ** (q + 1) < 2**depth:
            q += 1
        if (3 * FLOOR + 1) ** q >= 2**depth * FLOOR**q:
            first = (depth, q)
            break
    if first != (233, 147) or slowest != (150, 3711):
        raise AssertionError((first, slowest))
    print(f"{FLOOR - 1} starts hit 1; longest prefix {slowest[0]} at start {slowest[1]}")
    print(f"first depth not excluded by these two inequalities: K={first[0]}, q={first[1]}")


if __name__ == "__main__":
    main()

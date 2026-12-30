"""Compute the first hit of the union of all strictly smaller forward orbits.

A repeated state outside that union is a failure. No partner-clock cutoff
or precomputed stopping-time table is used.
"""


def step(x: int) -> int:
    return x // 2 if x % 2 == 0 else 3 * x + 1


def meetings(limit: int):
    closed = {1, 2, 4}
    for seed in range(2, limit + 1):
        x = seed
        fresh = set()
        while x not in closed:
            if x in fresh:
                raise ValueError(f"disjoint cycle for {seed}, repeated {x}")
            fresh.add(x)
            x = step(x)
        yield seed, len(fresh), x, len(closed)
        closed.update(fresh)


def main() -> None:
    records = []
    best = -1
    for seed, clock, hit, size in meetings(10000):
        if clock > best:
            best = clock
            records.append((seed, clock))
        if seed in (7, 27):
            partner, expected = {7: (3, 10), 27: (15, 95)}[seed]
            assert clock == expected and hit == step(partner)
            # Independently generate every smaller orbit up to first repetition.
            union = set()
            for w in range(1, seed):
                orbit = set()
                y = w
                while y not in orbit:
                    orbit.add(y)
                    y = step(y)
                union.update(orbit)
            assert len(union) == size and all(step(y) in union for y in union)
            y = seed
            for _ in range(expected):
                assert y not in union
                y = step(y)
            assert y == hit and hit in union
            print(seed, clock, hit, size)
    print("strict clock records through 10000:", records)


if __name__ == "__main__":
    main()

"""Independently replay the finite standard Collatz convergence theorem.

Memoize only inputs within its range and only after attaching their path
to a suffix already known to reach 1. This is not the Lean certificate.
"""

LIMIT = 330752
FUEL = 1000


def standard_step(n: int) -> int:
    return 3 * n + 1 if n % 2 else n // 2


def main() -> None:
    stopping = {1: 0}
    peak = 1
    for seed in range(1, LIMIT):
        x = seed
        prefix = []
        while x not in stopping:
            if len(prefix) >= FUEL:
                raise ValueError(f"no known suffix within {FUEL} steps: {seed=}, {x=}")
            prefix.append(x)
            x = standard_step(x)
            peak = max(peak, x)
        distance = stopping[x]
        for state in reversed(prefix):
            distance += 1
            if state < LIMIT:
                stopping[state] = distance
    longest = max((clock, seed) for seed, clock in stopping.items())
    if (len(stopping), longest, peak) != (330751, (442, 230631), 24648077896):
        raise ValueError(f"standard convergence fixture changed: {len(stopping)=}, {longest=}, {peak=}")
    print(f"Standard finite convergence: {len(stopping)} seeds; longest {longest}; peak {peak}")


def check_sparse_convergence() -> None:
    frontier = 583424
    def run(n: int, clock: int) -> int:
        for _ in range(clock):
            n = standard_step(n)
        return n

    fixtures = (
        (287, 486, 273, 14, 1, 1199),
        (411, 288, 231, 14, 8, 2024),
        (487, 432, 411, 14, 6, 1349),
    )
    first = set()
    for residue, slope, offset, a, b, bound in fixtures:
        for q in range(bound + 1):
            large, small = 512 * q + residue, slope * q + offset
            if not (0 < small < frontier and small < large and run(large, a) == run(small, b)):
                raise ValueError(f"first sparse meeting failed: {residue=}, {q=}")
            if large >= frontier:
                first.add(large)

    second = set()
    for u in range(150):
        large, small = 512 * (16 * u + 8) + 411, 512 * (9 * u + 4) + 487
        if not (small == 288 * (16 * u + 8) + 231 and 9 * u + 4 <= 1349
                and 0 < small < large and run(large, 14) == run(small, 8)):
            raise ValueError(f"411-to-487 meeting failed: {u=}")
        if large >= frontier:
            second.add(large)
    for u in range(75):
        large, small = 512 * (32 * u) + 487, 512 * (27 * u) + 411
        if not (small == 432 * (32 * u) + 411 and 27 * u <= 2024
                and 0 < small < large and run(large, 14) == run(small, 6)):
            raise ValueError(f"487-to-411 meeting failed: {u=}")
        if large >= frontier:
            second.add(large)

    union = first | second
    counts = len(first), len(second - first), len(union), max(union)
    if counts != (1158, 55, 1213, 1225115):
        raise ValueError(f"sparse coverage fixture changed: {counts=}")
    for seed in union:
        x = seed
        for _ in range(FUEL):
            if x == 1:
                break
            x = standard_step(x)
        if x != 1:
            raise ValueError(f"sparse convergence did not replay: {seed=}, {x=}")
    print(f"Sparse convergence beyond {frontier - 1}: {len(union)} seeds "
          f"({len(second - first)} via two meetings); largest {max(union)}")


if __name__ == "__main__":
    main()
    check_sparse_convergence()

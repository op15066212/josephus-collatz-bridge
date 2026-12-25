"""Exact inverse replay for the uniform-clock obstruction (finite regression)."""

from __future__ import annotations

from itertools import product


def standard_step(n: int) -> int:
    return 3 * n + 1 if n % 2 else n // 2


def predecessors(n: int) -> tuple[int, ...]:
    if n % 6 == 4:  # (n - 1) / 3 is a positive odd integer.
        return 2 * n, (n - 1) // 3
    return (2 * n,)


def obstruction_progression(left: int, right: int) -> tuple[int, int]:
    # An odd shortcut charges two standard steps; a meeting can cost one
    # extra standard step to align the endpoints at shortcut boundaries.
    two = 2 ** ((left + 1) // 2 + 1)
    three = 3 ** ((right + 1) // 2)
    period = two * three
    residue = three * ((-pow(three, -1, two)) % two)
    if not (0 < residue < period and residue % 2 and (residue + 1) % two == 0):
        raise ValueError("invalid CRT progression")
    return residue, period


def obstruction_seed(left: int, right: int) -> int:
    residue, period = obstruction_progression(left, right)
    return residue + period


def first_reduction(n: int, left: int, right: int) -> tuple[int, int, int] | None:
    endpoint = n
    for a in range(left + 1):
        layer = {endpoint}
        for b in range(right + 1):
            if (m := min(layer)) < n:
                return a, b, m
            if b < right:
                layer = {child for state in layer for child in predecessors(state)}
        endpoint = standard_step(endpoint)
    return None


def forward_reduction_exists(n: int, left: int, right: int) -> bool:
    """Independent forward oracle for small seeds."""
    reached = set()
    for m in range(1, n):
        x = m
        for _ in range(right + 1):
            reached.add(x)
            x = standard_step(x)
    x = n
    for _ in range(left + 1):
        if x in reached:
            return True
        x = standard_step(x)
    return False


def main() -> None:
    for n, a, b in product(range(1, 32), range(6), range(5)):
        if (first_reduction(n, a, b) is not None) != forward_reduction_exists(n, a, b):
            raise ValueError(f"inverse/forward mismatch: {n=}, {a=}, {b=}")
    if first_reduction(3, 5, 1) != (5, 1, 1):
        raise ValueError("known unequal-clock meeting failed")
    budgets = [*product(range(21), repeat=2), (24, 1), (1, 24), (24, 24), (32, 32), (64, 16)]
    checked = 0
    for left, right in budgets:
        residue, period = obstruction_progression(left, right)
        seed = obstruction_seed(left, right)
        if not 1 < seed < 2 * period:
            raise ValueError(f"out of range: {seed=}, {period=}")
        # Check several members independently, not only the first witness.
        for q in (0, 1, 3):
            n = residue + period * q
            if n <= 1:
                continue
            if (meeting := first_reduction(n, left, right)) is not None:
                raise ValueError(f"unexpected reduction: {n=}, {left=}, {right=}, {meeting=}")
            checked += 1
    print(f"Clock barrier: {checked} exact progression probes across {len(budgets)} budgets")


if __name__ == "__main__":
    main()

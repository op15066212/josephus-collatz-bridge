"""Exact inverse replay for the uniform-clock obstruction (finite regression)."""

from __future__ import annotations

from itertools import product


def standard_step(n: int) -> int:
    return 3 * n + 1 if n % 2 else n // 2


def predecessors(n: int) -> tuple[int, ...]:
    if n % 6 == 4:  # (n - 1) / 3 is a positive odd integer.
        return 2 * n, (n - 1) // 3
    return (2 * n,)


def obstruction_seed(left: int, right: int) -> int:
    # Standard endpoints either coincide at shortcut boundaries or can be
    # advanced once to boundaries. Use the shortcut bounds left+1, right+1.
    two, three = 2 ** (left + 2), 3 ** (right + 1)
    q = (-pow(three, -1, two)) % two
    n = three * (q + 2 * two)
    if not (n > 1 and n % 2 and (n + 1) % two == 0 and n % three == 0):
        raise ValueError("invalid CRT witness")
    return n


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
    budgets = [*product(range(9), repeat=2), (24, 1), (1, 24), (24, 24), (32, 32)]
    for left, right in budgets:
        n = obstruction_seed(left, right)
        if (meeting := first_reduction(n, left, right)) is not None:
            raise ValueError(f"unexpected reduction: {n=}, {left=}, {right=}, {meeting=}")
    print(f"Clock barrier: {len(budgets)} exact CRT witnesses (up to 32/32 clocks)")


if __name__ == "__main__":
    main()

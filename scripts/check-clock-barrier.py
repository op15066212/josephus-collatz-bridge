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


def shortcut_step(n: int) -> int:
    return (3 * n + 1) // 2 if n % 2 else n // 2


def valuation_two(n: int) -> int:
    result = 0
    while n % 2 == 0:
        n //= 2
        result += 1
    return result


def check_terminal_even_blocks(limit: int = 3000, clock: int = 22) -> int:
    # Build all lower-start exact witnesses before each source seed. Each row
    # retains its whole parity trace so the structural lemma gets an
    # independent, step-by-step check.
    paths: dict[int, list[tuple[int, int, int, tuple[int, ...]]]] = {}
    checked = 0
    sharp_fixture = False
    for n in range(1, limit + 1):
        if n % 3 == 0:
            x = n
            for a in range(valuation_two(n + 1) + 1):
                for m, b, odd_count, bits in paths.get(x, []):
                    if m >= n:
                        continue
                    if sum(bits) != odd_count or len(bits) != b:
                        raise ValueError(f"clock/parity mismatch: {n=}, {m=}, {b=}")
                    evens = [i for i, bit in enumerate(bits) if bit == 0]
                    odds = [i for i, bit in enumerate(bits) if bit == 1]
                    if not evens or not odds:
                        raise ValueError(f"missing terminal block: {n=}, {m=}, {bits=}")
                    last_even = evens[-1]
                    prior_odds = [i for i in odds if i < last_even]
                    if not prior_odds:
                        raise ValueError(f"missing preceding odd step: {n=}, {m=}, {bits=}")
                    last_odd = prior_odds[-1]
                    block_length = last_even - last_odd
                    trailing_odds = b - last_even - 1
                    if block_length <= 0 or block_length % 2 or trailing_odds >= a:
                        raise ValueError(
                            f"bad terminal even block: {n=}, {m=}, {a=}, {b=}, {bits=}"
                        )
                    # Replay standard time independently, including the odd
                    # step that a shortcut folds into its following halving.
                    t = last_odd + sum(bits[:last_odd])
                    T = b + odd_count
                    standard = [m]
                    for _ in range(T):
                        standard.append(standard_step(standard[-1]))
                    entry = n
                    for _ in range(a - trailing_odds):
                        entry = shortcut_step(entry)
                    first_even = t + 2
                    end_even = first_even + block_length
                    if not (
                        0 <= t < t + 1 < T and end_even <= T
                        and standard[-1] == x
                        and standard[end_even] == entry
                        and standard[first_even] == (1 << block_length) * entry
                        and standard[first_even] >= 6 * n + 2
                        and standard[t] % 2 == 1 and standard[t] >= 4 * n + 1
                        and standard[t + 1] >= 12 * n + 4
                    ):
                        raise ValueError(f"cancelled entry or standard spike mismatch: {n=}, {m=}, {a=}, {b=}")
                    capacity = max(v + (v - 1) // 2 for v in standard if v % 2)
                    if capacity < 8 * n + 1:
                        raise ValueError(f"capacity below sharp bound: {n=}, {m=}, {a=}, {b=}, {capacity=}")
                    if (n, m, a, b) == (111, 47, 1, 22):
                        if (x, T, capacity) != (167, 37, 889):
                            raise ValueError("sharp capacity fixture did not replay")
                        sharp_fixture = True
                    checked += 1
                x = shortcut_step(x)
        x, odd_count, bits = n, 0, []
        for b in range(clock + 1):
            paths.setdefault(x, []).append((n, b, odd_count, tuple(bits)))
            bits.append(x % 2)
            odd_count += x % 2
            x = shortcut_step(x)
    if limit >= 111 and clock >= 22 and not sharp_fixture:
        raise ValueError("sharp capacity fixture was not enumerated")
    return checked


def check_sharp_capacity_family() -> None:
    for q in (0, 1, 2, 1000, 1 << 64):
        n = 9565938 * q + 111
        m = 4194304 * q + 47
        if not 0 < m < n or n % 6 != 3:
            raise ValueError(f"invalid affine starts: {q=}, {n=}, {m=}")
        path = [m]
        for _ in range(37):
            path.append(standard_step(path[-1]))
        capacity = max(v + (v - 1) // 2 for v in path if v % 2)
        if standard_step(standard_step(n)) != path[-1] or capacity != 8 * n + 1:
            raise ValueError(f"affine sharp capacity fixture failed: {q=}, {capacity=}")


def check_standard_capacity_window(limit: int = 3000, clock: int = 37) -> int:
    paths: dict[int, list[tuple[int, int, int, bool]]] = {}
    cases: set[tuple[int, bool]] = set()
    checked = 0
    for n in range(1, limit + 1):
        if n % 3 == 0:
            x = n
            for t in range(2 * valuation_two(n + 1) + 1):
                for m, b, peak, interior in paths.get(x, []):
                    cases.add((t % 2, interior))
                    capacity = peak + (peak - 1) // 2 if peak else 0
                    if m >= n or capacity < 8 * n + 1:
                        raise ValueError(f"standard capacity bound failed: {n=}, {t=}, {m=}, {b=}, {capacity=}")
                    checked += 1
                x = standard_step(x)
        x, peak, interior = n, 0, False
        for b in range(clock + 1):
            if x % 2:
                peak = max(peak, x)
            paths.setdefault(x, []).append((n, b, peak, interior))
            interior = bool(x % 2)
            x = standard_step(x)
    if limit >= 3000 and clock >= 37 and not {(0, False), (1, False), (1, True)} <= cases:
        raise ValueError(f"standard clock branch coverage regressed: {cases=}")
    return checked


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
    check_sharp_capacity_family()
    standard_meetings = check_standard_capacity_window()
    print(f"Standard capacity window: {standard_meetings} exact meetings through 3000")
    blocks = check_terminal_even_blocks()
    print(f"Terminal even blocks: {blocks} exact meetings checked below 3000")
    print(f"Clock barrier: {checked} exact progression probes across {len(budgets)} budgets")


if __name__ == "__main__":
    main()

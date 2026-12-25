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
        if bound != (frontier - 1 - offset) // slope:
            raise ValueError(f"sparse child bound is not exact: {residue=}, {bound=}")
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

    # Invert each affine child on the residue family.  Every outside
    # predecessor of the base is in first (bounded exactly by the child).
    # The empty fourth frontier exhausts this fixed catalogue, not all
    # standard-orbit reductions.
    def parents(m: int):
        for residue, slope, offset, a, b, _ in fixtures:
            q, rem = divmod(m - offset, slope)
            if q >= 0 and rem == 0:
                n = 512 * q + residue
                if not (n > m and run(n, a) == run(m, b)):
                    raise ValueError(f"invalid inverse sparse edge: {n=}, {m=}")
                yield n

    def forward_depth(n: int, fuel: int) -> bool:
        if n < frontier:
            return n > 0
        return fuel > 0 and any(
            n >= r and (n - r) % 512 == 0
            and forward_depth(s * ((n - r) // 512) + o, fuel - 1)
            for r, s, o, _, _, _ in fixtures
        )

    current = first
    seen = set()
    counts_by_depth = []
    for depth in range(1, 5):
        counts_by_depth.append(len(current))
        for n in current:
            if not forward_depth(n, depth) or forward_depth(n, depth - 1):
                raise ValueError(f"incorrect minimum sparse depth: {n=}, {depth=}")
            if n not in union and not any(run(n, t) == 1 for t in (FUEL, FUEL + 1, FUEL + 2)):
                raise ValueError(f"additional sparse convergence did not replay: {n=}")
        seen.update(current)
        current = {n for m in current for n in parents(m) if n >= frontier and n not in seen}
    if counts_by_depth != [1158, 59, 5, 0] or max(seen) != 2068891:
        raise ValueError(f"fixed-catalogue depth fixture changed: {counts_by_depth=}")
    if seen - union != {
        642847, 773919, 904991, 1036063, 1282459, 1442279, 1544603, 1806747, 2068891
    }:
        raise ValueError("fixed-catalogue extra-seed fixture changed")
    print(f"Three-family closure: {len(seen)} outside seeds, "
          f"depth counts {counts_by_depth}; largest {max(seen)}")

    frontier = 1 << 20
    current = {n for m in range(1, frontier) for n in parents(m) if n >= frontier}
    seen = set()
    counts_by_depth = []
    for depth in range(1, 6):
        counts_by_depth.append(len(current))
        for n in current:
            if not forward_depth(n, depth) or forward_depth(n, depth - 1):
                raise ValueError(f"incorrect million-base depth: {n=}, {depth=}")
            x = n
            for _ in range(FUEL):
                if x == 1:
                    break
                x = standard_step(x)
            if x != 1:
                raise ValueError(f"million-base convergence failed: {n=}, {x=}")
        if not current.isdisjoint(seen):
            raise ValueError("overlapping million-base levels")
        seen.update(current)
        current = {n for m in current for n in parents(m)} - seen
    if counts_by_depth != [2082, 111, 10, 1, 0] or max(seen) != 4428187:
        raise ValueError(f"million-base closure changed: {counts_by_depth=}")
    print(f"Million-base closure: {len(seen)} outside seeds, "
          f"depth counts {counts_by_depth}; largest {max(seen)}")


def check_screened_million() -> None:
    """Recheck the new interval using actual standard iterates, not the Lean mask."""
    limit = 1 << 20
    hits = bytearray(limit)
    hits[1] = 1
    peak = 1
    for n in range(2, limit):
        x = n
        path = []
        for _ in range(FUEL):
            if x < limit and hits[x]:
                break
            path.append(x)
            peak = max(peak, x)
            x = standard_step(x)
        else:
            raise ValueError(f"million-range convergence did not replay: {n=}, {x=}")
        for x in path:
            if x < limit:
                hits[x] = 1
    if sum(hits) != limit - 1 or peak != 90239155648:
        raise ValueError(f"million-range replay fixture changed: {sum(hits)=}, {peak=}")

    # Independent exact integer pass: for each odd count, the least possible
    # shortcut clock above 3**q is the bit length of 3**q.
    for odd in range(1, 2967):
        clock = (3**odd).bit_length()
        passes = (limit**odd << clock) <= (3*limit+1)**odd
        if passes != (odd == 2966):
            raise ValueError(f"million-range arithmetic boundary changed: {odd=}, {clock=}")
    if clock + odd != 7667:
        raise ValueError(f"unexpected first arithmetic clock: {odd=}, {clock=}")
    print(f"Standard-only million-range replay: {sum(hits)} positive seeds; peak {peak}")
    print(f"Exact cycle-growth boundary at {limit}: odd {odd}, shortcut {clock}, standard {odd+clock}")


def check_paired_million() -> None:
    """Check local odd-to-odd gains and the improved arithmetic cutoff."""
    floor = 1 << 20
    high_floor = 4 * floor // 3
    base = floor * high_floor
    top = (3 * floor + 1) * (3 * high_floor + 1)
    branches = [0, 0]
    for n in range(floor + 1, 4 * floor + 1, 133):
        if not n & 1:
            continue
        z = 3 * n + 1
        halvings = (z & -z).bit_length() - 1
        m = z >> halvings
        # Independently replay using the standard rule.
        replay = standard_step(n)
        for _ in range(halvings):
            if replay & 1:
                raise ValueError(f"non-even interior: {n=}, {halvings=}")
            replay = standard_step(replay)
        if replay != m or not m & 1:
            raise ValueError(f"wrong odd endpoint: {n=}, {m=}")
        if m < floor:
            continue
        branches[halvings > 1] += 1
        if max(n, m) < high_floor or base * (3*n+1) * (3*m+1) > top * n * m:
            raise ValueError(f"paired gain failed: {n=}, {m=}, {halvings=}")
    if not all(branches):
        raise ValueError("paired check must cover both a single halving and longer runs")

    for odd in range(1, 3632):
        clock = (3**odd).bit_length()
        feasible = (base**odd << (2*clock)) <= top**odd
        if feasible != (odd == 3631):
            raise ValueError(f"wrong paired growth threshold: {odd=}, {clock=}")
    if clock + odd != 9386:
        raise ValueError(f"wrong paired clock threshold: {odd=}, {clock=}")
    print(f"Paired odd-gain replay: {sum(branches)} pairs, by halving branch {branches}; "
          f"first arithmetic clock {clock+odd}")


if __name__ == "__main__":
    main()
    check_sparse_convergence()
    check_screened_million()
    check_paired_million()

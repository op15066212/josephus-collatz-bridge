"""Find the first height at which a given Collatz seed can meet a smaller seed.

The height cap bounds both walks, not their clocks. No answer below the
supplied limit is a bounded negative result, not a Collatz counterexample.
"""

import argparse
from collections.abc import Iterator
from typing import NamedTuple


class Witness(NamedTuple):
    height: int
    smaller: int
    common: int
    given_steps: int
    smaller_steps: int


def step(n: int) -> int:
    return 3 * n + 1 if n % 2 else n // 2


def bounded_walk(n: int, height: int) -> dict[int, int]:
    clock: dict[int, int] = {}
    while 0 < n <= height and n not in clock:
        clock[n] = len(clock)
        n = step(n)
    return clock


def component_floor_by_height(seed: int, limit: int) -> Iterator[tuple[int, int]]:
    """Add each edge exactly when its larger endpoint enters the graph."""
    parent = list(range(limit + 1))
    size = [1] * (limit + 1)
    floor = parent[:]

    def root(v: int) -> int:
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    def merge(a: int, b: int) -> None:
        a, b = root(a), root(b)
        if a == b:
            return
        if size[a] < size[b]:
            a, b = b, a
        parent[b] = a
        size[a] += size[b]
        floor[a] = min(floor[a], floor[b])

    for h in range(1, limit + 1):
        if h % 2 == 0:
            merge(h, h // 2)
        if h % 6 == 4:
            merge(h, (h - 1) // 3)
        if h >= seed:
            yield h, floor[root(seed)]


def first_peak(seed: int, limit: int) -> Witness | None:
    if not 1 <= seed <= limit:
        raise ValueError("expected 1 <= seed <= limit")
    for height, smaller in component_floor_by_height(seed, limit):
        if smaller < seed:
            left = bounded_walk(seed, height)
            right = bounded_walk(smaller, height)
            u = next(v for v in left if v in right)
            return Witness(height, smaller, u, left[u], right[u])
    return None


def odd_core(v: int) -> int:
    while v % 2 == 0:
        v //= 2
    return v


def admitted_rank_edges(limit: int) -> Iterator[tuple[int, int, int]]:
    """Yield (height, odd departure, odd seat representative)."""
    rank = 0
    for seat in range(1, limit // 2 + 1):
        if seat % 3 == 0:
            continue
        rank += 1
        if rank % 2 == 0:
            yield 2 * seat, rank - 1, odd_core(seat)


def rank_sweep(seed: int, limit: int) -> Iterator[tuple[int, int, int | None, int | None]]:
    """Independent compressed scan from the original seats of actual survivors."""
    parent = {v: v for v in range(1, limit + 1, 2)}

    def root(v: int) -> int:
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    edges = iter(admitted_rank_edges(limit))
    pending = next(edges, None)
    start = odd_core(seed)
    for h in range(1, limit + 1):
        closed = None
        cleared = None
        if pending is not None and pending[0] == h:
            _, left, right = pending
            a, b = sorted((root(left), root(right)))
            if a == b:
                closed = left
            else:
                cleared = b
                parent[b] = a
            pending = next(edges, None)
        if h >= seed:
            yield h, root(start), closed, cleared


def rank_component_floor_by_height(seed: int, limit: int) -> Iterator[tuple[int, int]]:
    for height, floor, _, _ in rank_sweep(seed, limit):
        yield height, floor


def rank_closures(limit: int) -> list[tuple[int, int]]:
    """Return (peak, odd departure) for each closure, including the 1-loop."""
    return [(h, x) for h, _, x, _ in rank_sweep(1, limit) if x is not None]


def rank_clearance_heights(limit: int) -> dict[int, int]:
    """Map each newly covered odd seed to its exact first height."""
    return {seed: h for h, _, _, seed in rank_sweep(1, limit) if seed is not None}


def find_rank_outlet(seed: int, height: int) -> tuple[int, int] | None:
    """Return (odd outlet, first out-of-bounds value) or None if trapped."""
    if not 1 <= seed <= height:
        raise ValueError("expected 1 <= seed <= height")
    links: dict[int, list[int]] = {}
    for _, a, b in admitted_rank_edges(height):
        links.setdefault(a, []).append(b)
        links.setdefault(b, []).append(a)
    start = odd_core(seed)
    visited = {start}
    pending = [start]
    result = None
    while pending:
        v = pending.pop()
        if 3 * v + 1 > height:
            assert result is None, (seed, height, result, v)
            result = (v, 3 * v + 1)
        for w in links.get(v, ()):
            if w not in visited:
                visited.add(w)
                pending.append(w)
    return result


def rank_jump_caps(seed: int, initial: int, limit: int) -> tuple[list[int], int | None]:
    """Return visited caps and the next peak if the supplied budget stops the scan."""
    if not 1 <= seed <= initial <= limit:
        raise ValueError("expected 1 <= seed <= initial <= limit")
    caps = [initial]
    while (exit := find_rank_outlet(seed, caps[-1])) is not None:
        _, peak = exit
        if peak > limit:
            return caps, peak
        caps.append(peak)
    return caps, None


def rank_trunk_labels(height: int) -> dict[int, tuple[int, int]]:
    """Retained component minimum and minimum with its attached leaf labels."""
    parent = {v: v for v in range(1, height + 1, 2) if v % 3}

    def root(v: int) -> int:
        while v != parent[v]:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    leaves: dict[int, int] = {}
    for _, left, right in admitted_rank_edges(height):
        if left % 3 == 0:
            assert left not in leaves
            leaves[left] = right
        else:
            a, b = sorted((root(left), root(right)))
            parent[b] = a
    labels = {v: v for v, p in parent.items() if v == p}
    for leaf, neighbour in leaves.items():
        r = root(neighbour)
        labels[r] = min(labels[r], leaf)
    return {v: (r, labels[r]) for v in parent for r in (root(v),)}


def oracle_floor(seed: int, height: int) -> int:
    """Independent small-case check: forward walks only, no graph unions."""
    left = bounded_walk(seed, height)
    return next(w for w in range(1, seed + 1)
                if any(v in left for v in bounded_walk(w, height)))


def verify_witness(seed: int, result: Witness) -> None:
    walks = []
    for start, n in ((seed, result.given_steps), (result.smaller, result.smaller_steps)):
        walk = [start]
        for _ in range(n):
            z = walk[-1]
            walk.append(3 * z + 1 if z & 1 else z >> 1)
        walks.append(walk)
    assert 0 < result.smaller < seed
    assert walks[0][-1] == walks[1][-1] == result.common
    assert max(max(walk) for walk in walks) == result.height


def self_test() -> None:
    cases = 0
    for x in range(1, 66):
        ordinary = component_floor_by_height(x, 130)
        rank = rank_component_floor_by_height(x, 130)
        for (height, floor), compressed in zip(ordinary, rank, strict=True):
            assert (height, floor) == compressed, (x, height, floor, compressed)
            assert floor == oracle_floor(x, height), (x, height, floor)
            cases += 1
    for x, height in ((1, 90), (11, 21), (927, 15855)):
        assert first_peak(x, height) is None
        assert oracle_floor(x, height) == x
        assert dict(rank_component_floor_by_height(x, height))[height] == x
    for x, expected in (
        (11, Witness(22, 7, 11, 0, 2)),
        (39, Witness(304, 1, 4, 32, 1)),
        (927, Witness(15856, 1, 4, 114, 1)),
        (7847, Witness(15694, 3099, 7847, 0, 9)),
    ):
        hit = first_peak(x, expected.height)
        assert hit == expected, (x, hit, expected)
        assert oracle_floor(x, expected.height - 1) == x
        assert oracle_floor(x, expected.height) == expected.smaller
        rank_floors = dict(rank_component_floor_by_height(x, expected.height))
        assert rank_floors[expected.height - 1] == x
        assert rank_floors[expected.height] == expected.smaller
        verify_witness(x, expected)
    print(f"{cases} bounded component floors and 7 boundary cases agree across both graphs and forward walks")


def self_test_rank_thresholds() -> None:
    cases = 0
    for q in range(24):
        x = 12 * q + 7
        h = 48 * q + 28
        later = 54 * q + 34
        floors = dict(rank_component_floor_by_height(x, later))
        expected = [(h - 1, False), (h, q % 3 == 2)]
        if q % 3 != 2:
            expected.append((later - 1, False))
            if q % 4 == 1:
                expected.append((later, True))
        for cap, has_smaller in expected:
            assert (floors[cap] < x) == has_smaller, (q, cap)
            assert floors[cap] == oracle_floor(x, cap), (q, cap)
            cases += 1
        sharp = h if q % 3 == 2 else later if q % 4 == 1 else None
        if sharp is not None:
            result = first_peak(x, sharp)
            assert result is not None and result.height == sharp, (q, result)
            verify_witness(x, result)
    print(f"{cases} further rank threshold checks agree with forward walks")


def self_test_rank_closures() -> None:
    def returns_under_cap(start: int, cap: int) -> bool:
        seen = {start}
        next_value = step(start)
        while next_value <= cap and next_value not in seen:
            seen.add(next_value)
            next_value = step(next_value)
        return next_value == start

    for limit in (1, 3, 4, 5, 22, 100, 3100):
        closures = rank_closures(limit)
        oracle = [(3 * x + 1, x) for x in range(1, (limit - 1) // 3 + 1, 2)
                  if returns_under_cap(x, 3 * x + 1)]
        assert closures == oracle
        assert closures == ([(4, 1)] if limit >= 4 else []), (limit, closures)
    print("7 cycle sweep limits agree with independent forward return tests")


def self_test_rank_outlets() -> None:
    cases = 0
    for h in range(1, 131):
        for x in range(1, min(65, h) + 1):
            walk = bounded_walk(x, h)
            last = next(reversed(walk))
            nxt = step(last)
            expected = (last, nxt) if nxt > h else None
            outlet = find_rank_outlet(x, h)
            assert outlet == expected, (x, h, outlet, expected)
            if outlet is not None and 2 * x <= h:
                source, peak = outlet
                assert h < peak <= 3 * (h // 2) + 1
                assert source % 2 == 1 and 2 * source <= h
            cases += 1
    assert find_rank_outlet(7, 22) == find_rank_outlet(7, 33) == (11, 34)
    assert find_rank_outlet(7, 34) == (17, 52)
    assert find_rank_outlet(7, 52) is None
    assert rank_jump_caps(7, 22, 51) == ([22, 34], 52)
    assert rank_jump_caps(7, 22, 52) == ([22, 34, 52], None)
    caps, pending = rank_jump_caps(27, 27, 9232)
    assert caps[-1] == max(bounded_walk(27, 9232)) == 9232 and pending is None
    print(f"{cases} rank outlets agree with independent forward walks")


def self_test_rank_clearances() -> None:
    limit = 130
    all_first = rank_clearance_heights(limit)
    closed = set(rank_closures(limit))
    oracle_first = {}
    for h in range(1, limit + 1):
        for x in range(1, h + 1, 2):
            if x not in oracle_first and oracle_floor(x, h) < x:
                oracle_first[x] = h
    assert all_first == oracle_first
    assert all_first[5] == 10 and all_first[11] == 22
    assert (4, 1) in closed and 4 not in all_first.values()
    heights = list(all_first.values())
    edge_heights = {h for h, _, _ in admitted_rank_edges(limit)}
    assert len(set(heights)) == len(heights)
    assert set(heights) | {h for h, _ in closed} == edge_heights
    assert not set(heights) & {h for h, _ in closed}
    print(f"{len(all_first)} first odd clearance heights agree with independent forward walks")


def explicit_rank_clearance(k: int) -> int | None:
    """Closed-form prediction on the proved classes; None supplies no prediction."""
    if k % 2:
        return 3 * k + 2
    if k > 0 and k % 3 != 2:
        return 2 * k + 1
    if k % 18 == 2:
        m = k // 18
        return 27 * m + 4 if m % 4 == 1 else 24 * m + 3
    if k % 24 == 20:
        return 9 * (k // 6) + 4
    return None


def self_test_explicit_rank_clearances() -> None:
    limit = 6 * 216 + 4
    by_height = {height: seed for seed, height in rank_clearance_heights(limit).items()}
    cases = 0
    for k in range(1, 217):
        seed = explicit_rank_clearance(k)
        if seed is None:
            continue
        height = 6 * k + 4
        assert by_height[height] == seed
        assert oracle_floor(seed, height - 1) == seed
        assert oracle_floor(seed, height) < seed
        cases += 1
    assert cases == 198
    # Absence of a formula is neither absence of a clearance nor a closure.
    assert explicit_rank_clearance(8) is None and by_height[52] == 7
    assert explicit_rank_clearance(0) is None and 4 not in by_height
    assert by_height[124] == 31   # both new formulas apply
    assert by_height[268] == 67   # only the second new formula applies
    assert by_height[340] == 75   # the first formula, with m = 3
    print(f"{cases} explicit rank clearances agree at both boundaries with forward walks")


def self_test_rank_trunk() -> None:
    cases = 0
    for h in range(1, 131):
        labels = rank_trunk_labels(h)
        walks = {x: set(bounded_walk(x, h)) for x in range(1, h + 1, 2)}
        for x, (retained, full) in labels.items():
            match = [w for w, walk in walks.items() if walk & walks[x]]
            assert retained == min(w for w in match if w % 3), (h, x, retained)
            assert full == min(match), (h, x, full)
            cases += 1
    assert rank_trunk_labels(9)[5] == (5, 5)
    assert rank_trunk_labels(10)[5] == (5, 3)
    print(f"{cases} pruned component minima and attached labels agree with forward walks")


def self_test_fixed_trunk_seeds() -> None:
    cases = 0
    for q in range(27):
        x = 12 * q + 7
        h = 4 * x
        retained, full = rank_trunk_labels(h)[x]
        walk = set(bounded_walk(x, h))
        sources = [w for w in range(1, x + 1, 2) if walk.intersection(bounded_walk(w, h))]
        assert (retained, full) == (min(w for w in sources if w % 3), min(sources))
        assert (retained < x) == (q % 3 == 2 and q % 9 != 2), (q, x)
        assert (full < x) == (q % 3 == 2), (q, x)
        cases += 1
    assert rank_trunk_labels(124)[31] == (31, 27)
    assert rank_trunk_labels(268)[67][0] < 67

    for m in range(7):
        x = 64 * m + 43
        assert list(bounded_walk(x, 100000))[:9][-1] == 54 * m + 37 < x
        for x, w, clock in ((32*m+23, 18*m+13, 7), (64*m+15, 54*m+13, 9)):
            if x % 3 == 0:
                continue
            path = list(bounded_walk(x, 100000))
            assert 0 < w < x and w % 2 and w % 3 and path[clock] == step(w)
        cases += 1
    print(f"{cases} fixed-seed residue groups agree with independent standard walks")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seed", nargs="?", type=int)
    parser.add_argument("limit", nargs="?", type=int)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--outlet", action="store_true", help="inspect the seed at the given height")
    parser.add_argument("--trunk", action="store_true", help="compare a retained odd seed with and without leaf labels")
    parser.add_argument("--cycles", metavar="HEIGHT", type=int)
    args = parser.parse_args()
    if args.cycles is not None:
        if args.seed is not None or args.limit is not None or args.self_test or args.outlet or args.trunk or args.cycles < 1:
            parser.error("--cycles requires a positive HEIGHT and no other arguments")
        for height, source in rank_closures(args.cycles):
            print(f"closing rank {source + 1}: odd departure {source}, peak {height}")
        return
    if args.self_test and not args.outlet and not args.trunk and args.seed is None and args.limit is None:
        self_test()
        self_test_rank_thresholds()
        self_test_rank_closures()
        self_test_rank_outlets()
        self_test_rank_clearances()
        self_test_explicit_rank_clearances()
        self_test_rank_trunk()
        self_test_fixed_trunk_seeds()
        return
    if args.self_test or args.seed is None or args.limit is None:
        parser.error("give SEED LIMIT, --cycles HEIGHT, or --self-test")
    if not 1 <= args.seed <= args.limit:
        parser.error("expected 1 <= SEED <= LIMIT")
    if args.trunk:
        if args.outlet or args.seed % 2 == 0 or args.seed % 3 == 0:
            parser.error("--trunk requires an odd seed not divisible by 3 and no --outlet")
        retained, full = rank_trunk_labels(args.limit)[args.seed]
        print(f"retained minimum {retained}, minimum with leaf labels {full}")
        return
    if args.outlet:
        outlet = find_rank_outlet(args.seed, args.limit)
        if outlet is None:
            print(f"seed {args.seed} stays at height <= {args.limit}")
        else:
            print(f"odd outlet {outlet[0]}, first overflow {outlet[1]}")
        return
    result = first_peak(args.seed, args.limit)
    if result is None:
        print(f"no smaller source with both walks at height <= {args.limit}")
    else:
        verify_witness(args.seed, result)
        print(result)


if __name__ == "__main__":
    main()

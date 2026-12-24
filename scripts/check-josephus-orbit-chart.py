#!/usr/bin/env python3
"""Independently replay the integer chart, ledger, and wrap boundary."""
from bisect import bisect_right
from collections import defaultdict, deque
from itertools import product
from typing import NamedTuple


def tc(x: int) -> int:
    if x % 2:
        return (3 * x + 1) // 2
    return x // 2


def require(ok: bool, *case: object) -> None:
    if not ok:
        raise AssertionError(case)


def inverse_odd_slice(end: int, odds: int, evens: int) -> list[int]:
    if not odds and not evens:
        return [end]
    starts = inverse_odd_slice(2 * end, odds, evens - 1) if evens else []
    if odds and end % 3 == 2:
        starts.extend(inverse_odd_slice((2 * end - 1) // 3, odds - 1, evens))
    return sorted(starts)


def check_layer_translations() -> int:
    cases = 0
    for depth in range(8):
        forward: dict[tuple[int, int], list[int]] = defaultdict(list)
        for start in range(1, 32 * 2**depth + 1):
            end, odds = follow(start, depth)
            if end <= 32:
                forward[end, odds].append(start)

        for y in range(1, 33):
            for o in range(depth + 1):
                s = depth - o
                base = forward[y, o]
                require(inverse_odd_slice(y, o, s) == base, depth, y, o)
                for k in (1, 2, 5):
                    shifted = inverse_odd_slice(y + 3**o * k, o, s)
                    require(shifted == [x + 2**depth * k for x in base], depth, y, o, k)
                    cases += 1
    # Modulo three alone cannot distinguish layers with two odd steps.
    require(inverse_odd_slice(5, 2, 0) == [] and inverse_odd_slice(8, 2, 0) == [3],
            "two-odd counterexample")
    return cases


def check_all_odd_periods() -> tuple[int, int]:
    targets = rejected = 0
    for q in range(1, 9):
        period = 3**q
        for y in range(1, 2 * period + 1):
            layer = inverse_odd_slice(y, q, 0)
            v, r = divmod(y + 1, period)
            require(layer == ([] if r else [2**q * v - 1]), q, y, layer)
            targets += 1

        witness = period - 1
        require(inverse_odd_slice(witness, q, 0) == [2**q - 1], q)
        for smaller in range(1, period):
            require(not inverse_odd_slice(witness + smaller, q, 0), q, smaller)
            rejected += 1
    return targets, rejected


def follow(start: int, depth: int) -> tuple[int, int]:
    end, odds = start, 0
    for _ in range(depth):
        odds += end % 2
        end = tc(end)
    return end, odds


def check_radix_decompositions() -> int:
    cases = 0
    for depth in range(14):
        width = 2**depth
        for x in range(4096):
            y, odds = follow(x, depth)
            start_block, start_rem = divmod(x, width)
            end_block, end_rem = divmod(y, 3**odds)
            require(start_block == end_block, depth, x, y, odds)
            require(follow(start_rem, depth) == (end_rem, odds), depth, x, y, odds)
            require((y < x) == (end_rem - start_rem < (width - 3**odds) * start_block), depth, x, y)
            cases += 1
    # Positive walks need not have a positive representative.
    require(follow(2, 1) == (1, 0) and follow(0, 1) == (0, 0), "zero representative")
    return cases


class RadixRep(NamedTuple):
    depth: int
    odds: int
    start: int
    end: int


def radix_rep(start: int, depth: int) -> RadixRep:
    end, odds = follow(start, depth)
    return RadixRep(depth, odds, start, end)


def glue_reps(first: RadixRep, second: RadixRep) -> tuple[RadixRep, int, int]:
    w1, w2 = 2**first.depth, 2**second.depth
    factor = 3**first.odds
    matches = [t for t in range(w2) if (first.end + factor * t) % w2 == second.start]
    require(len(matches) == 1, first, second, matches)
    (t,) = matches
    mid = first.end + factor * t
    start, end = first.start + w1 * t, second.end + 3**second.odds * (mid // w2)
    depth, odds = first.depth + second.depth, first.odds + second.odds
    require(start < w1 * w2 and end < 3**odds, first, second)
    return RadixRep(depth, odds, start, end), t, mid


def check_radix_gluing() -> int:
    reps = [radix_rep(x, n) for n in range(6) for x in range(2**n)]
    for first in reps:
        for second in reps:
            result, _, mid = glue_reps(first, second)
            require(follow(result.start, first.depth) == (mid, first.odds), first, second)
            require(radix_rep(result.start, result.depth) == result, first, second)
    return len(reps) ** 2


def check_radix_grouping() -> int:
    reps = [radix_rep(x, n) for n in range(5) for x in range(2**n)]
    for a in reps:
        for b in reps:
            ab, t_ab, _ = glue_reps(a, b)
            for c in reps:
                bc, _, _ = glue_reps(b, c)
                left, t_left, _ = glue_reps(ab, c)
                right, t_right, _ = glue_reps(a, bc)
                require(t_right == t_ab + 2**b.depth * t_left, a, b, c)
                require(left == right == radix_rep(left.start, left.depth), a, b, c)
    return len(reps) ** 3


def check_radix_returns() -> int:
    tested = 0
    for depth in range(1, 13):
        width = 2**depth
        returns = set()
        for a in range(width):
            b, odds = follow(a, depth)
            ternary = 3**odds
            require(ternary * a <= width * b, depth, a, b, odds)
            require(not odds or ternary * a < width * b, depth, a, b, odds)
            gap = width - ternary
            if gap > 0 and b > 0 and b >= a and (b - a) % gap == 0:
                x = a + width * ((b - a) // gap)
                require(follow(x, depth) == (x, odds), depth, a, b, x)
                returns.add(x)
            tested += 1

        # Cross-check absence as well as existence on a range
        # independent of the finite representative scan.
        brute = {x for x in range(1, 4097) if follow(x, depth)[0] == x}
        require(returns.intersection(range(1, 4097)) == brute, depth, returns, brute)
        require(returns == ({1, 2} if depth % 2 == 0 else set()), depth, returns)
    return tested


def replay_circle(q: int, fuel: int, starting: tuple[int, ...]) -> tuple[tuple[int, ...], tuple[int, ...]]:
    circle = deque(starting)
    deleted = []
    for _ in range(fuel):
        if len(circle) < 2:
            break
        circle.rotate(-max(0, q - 1))
        deleted.append(circle.popleft())
    return tuple(deleted), tuple(circle)


def rewind_circle(q: int, deleted: tuple[int, ...], live: tuple[int, ...]) -> tuple[int, ...]:
    for victim in reversed(deleted):
        cut = len(live) - max(0, q - 1) % (len(live) + 1)
        live = live[cut:] + (victim,) + live[:cut]
    return live


def check_circle_recovery() -> tuple[int, int]:
    runs = traces = 0
    for length in range(7):
        for word in product(range(3), repeat=length):
            for q in range(9):
                for fuel in range(length + 2):
                    emitted, live = replay_circle(q, fuel, word)
                    require(rewind_circle(q, emitted, live) == word, q, fuel, word)
                    runs += 1
                for cut in range(length):
                    emitted, live = word[:cut], word[cut:]
                    source = rewind_circle(q, emitted, live)
                    require(replay_circle(q, cut, source) == (emitted, live), q, word, cut)
                    traces += 1
    return runs, traces


def decode_sweep_size(q: int, count: int, victim: int | None) -> int:
    return count + count // (q - 1) - int(q <= count and victim == 1)


def encode_sweep_observation(q: int, size: int) -> tuple[int, int | None]:
    full, r = divmod(size, q)
    c = (q - 1) * full
    count = c + r
    if count < 2:
        return count, None
    i = (q - 1) % count
    rank = c + 1 + i if i < r else 1 + i - r
    return count, rank + (rank - 1) // (q - 1)


def check_sweep_observation_fibres() -> tuple[int, int]:
    cases = 0
    probes = 0
    for q in range(2, 33):
        by_summary: dict[tuple[int, int], list[int]] = defaultdict(list)
        by_next_victim: dict[tuple[int, int | None], list[int]] = defaultdict(list)
        by_replay: list[dict[tuple[tuple[int, ...], tuple[int, ...]], list[int]]] = [
            defaultdict(list) for _ in range(3)
        ]
        for count in range(161):
            _, live = replay_circle(q, count // q, tuple(range(1, count + 1)))
            by_summary[len(live), live[0] if live else 0].append(count)
            first, _ = replay_circle(q, 1, live)
            summary = len(live), first[0] if first else None
            require(encode_sweep_observation(q, count) == summary, q, count, live)
            by_next_victim[summary].append(count)
            decoded = decode_sweep_size(q, *summary)
            require(decoded == (q if count == q - 1 else count), q, count, summary, decoded)
            _, decoded_live = replay_circle(q, decoded // q, tuple(range(1, decoded + 1)))
            require(decoded_live == live, q, count, decoded, live)
            if q <= len(live):
                rank = q - count % q
                seat = rank + (rank - 1) // (q - 1)
                require(first == (seat,), q, count, live)
            for table, fuel in zip(by_replay, (0, 1, 6)):
                table[replay_circle(q, fuel, live)].append(count)
            cases += 1

        for summary, sizes in by_next_victim.items():
            decoded = decode_sweep_size(q, *summary)
            require(sizes == ([q - 1, q] if decoded == q else [decoded]), q, summary, sizes)
        expected = [[q - 1, q]]
        for table in (by_summary, by_next_victim, *by_replay):
            require([bag for bag in table.values() if len(bag) > 1] == expected, q, table)
        # For count <= 70, any actual size is <= 2 * count <= 140,
        # already covered by the independent replay table above.
        for count in range(71):
            for victim in (None, *range(81)):
                summary = (count, victim)
                decoded = decode_sweep_size(q, *summary)
                require((encode_sweep_observation(q, decoded) == summary) ==
                        (summary in by_next_victim), q, summary, decoded)
                probes += 1
    return cases, probes


def check_orbit_sweep_capacity() -> int:
    seeds = (0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 19, 27, 31)
    for seed in seeds:
        seen: set[int] = set()
        rank = seed
        odd_steps: list[tuple[int, int]] = []
        for _ in range(1000):
            if rank in seen:
                break
            seen.add(rank)
            step = 3 * rank + 1 if rank % 2 else rank // 2
            if rank % 2:
                odd_steps.append((rank, step))
            rank = step
        else:
            raise AssertionError(f"orbit of {seed} did not repeat within the test bound")
        largest_odd = max((rank for rank, _ in odd_steps), default=0)
        minimum_size = largest_odd + (largest_odd - 1) // 2 if largest_odd else 0
        for size in range(max(0, minimum_size - 1), minimum_size + 2):
            _, live = replay_circle(3, size // 3, tuple(range(1, size + 1)))
            seats = sorted(live)
            supported = all(
                rank <= len(seats)
                and step == 2 * (seats[rank - 1] + 1)
                and step // 2 == seats[rank - 1] + 1
                for rank, step in odd_steps
            )
            require(supported == (size >= minimum_size), seed, size, largest_odd)
    return len(seeds)


def check_circle_odd_seat_edges() -> tuple[int, int]:
    cases = 0
    walk_probes = 0
    for size in range(97):
        _, live = replay_circle(3, size // 3, tuple(range(1, size + 1)))
        seats = sorted(live)
        observed: set[tuple[int, int, int]] = set()
        for rank, source in enumerate(seats, 1):
            if rank % 2 == 0:
                continue
            successor = 3 * rank + 1
            time = 1
            while successor % 2 == 0:
                successor //= 2
                time += 1
            if successor <= len(seats):
                observed.add((source, seats[successor - 1], time - 2))
        predicted: set[tuple[int, int, int]] = set()
        for rank, target in enumerate(seats, 1):
            if target % 3 != 1:
                require(rank % 2 == 0, size, rank, target)
                continue
            product = rank
            e = 0
            while product <= size + 1:
                if (rank % 3, e % 2) in ((1, 1), (2, 0)):
                    predicted.add((product - 1, target, e))
                product *= 2
                e += 1
        require(observed == predicted, size, observed - predicted, predicted - observed)
        cases += len(observed)

        outgoing = {source: (target, e + 2) for source, target, e in predicted}
        require(len(outgoing) == len(predicted), size, predicted)
        horizon = 32
        for start in range(1, len(seats) + 1, 2):
            source = seats[start - 1]
            at_time = 0
            from_graph = [(0, source)]
            while source in outgoing:
                source, elapsed = outgoing[source]
                at_time += elapsed
                if at_time > horizon:
                    break
                from_graph.append((at_time, source))

            rank = start
            from_orbit: list[tuple[int, int]] = []
            for at_time in range(horizon + 1):
                if rank % 2:
                    if rank > len(seats):
                        break
                    from_orbit.append((at_time, seats[rank - 1]))
                    rank = 3 * rank + 1
                else:
                    rank //= 2
            require(from_graph == from_orbit, size, start, from_graph, from_orbit)
            walk_probes += 1
    return cases, walk_probes


def check_circle_peak_residue_classes() -> set[int]:
    def step(state: int) -> int:
        return 3 * state + 1 if state % 2 else state // 2

    rejected: set[int] = set()
    for k in range(256):
        base = 12 * k + 5
        slope, intercept = 3072, base
        predicted = None
        for time in range(16):
            if slope % 2:
                break
            if intercept % 2 and slope >= 3072 and intercept > base:
                predicted = time
                break
            if intercept % 2:
                slope, intercept = 3 * slope, 3 * intercept + 1
            else:
                slope, intercept = slope // 2, intercept // 2
        observed = None
        low, upper = base, base + 3072
        for time in range(16):
            if low % 2 != upper % 2:
                break
            if low % 2 and low > base and upper - low >= 3072:
                observed = time
                break
            low, upper = step(low), step(upper)
        require(predicted == observed, k, predicted, observed)
        if predicted is not None:
            rejected.add(k)
            for member in (base, base + 3072, base + 2 * 3072, base + 17 * 3072):
                state = member
                for _ in range(predicted):
                    state = step(state)
                require(state % 2 and state > member, k, member, predicted, state)
    require(len(rejected) == 87 and 3 in rejected and 0 not in rejected, rejected)
    return rejected


def check_circle_odd_cycles(rejected: set[int]) -> tuple[int, int, int]:
    circles = 0
    candidates = 0
    skipped = 0
    for size in (*range(257), 4614, 4615):
        _, live = replay_circle(3, size // 3, tuple(range(1, size + 1)))
        seats = sorted(live)
        limit = len(seats)
        edges: dict[int, int] = {}
        for rank in range(1, limit + 1, 2):
            out = 3 * rank + 1
            while not out % 2:
                out //= 2
            edges[rank] = out
        observed_peaks: set[int] = set()
        seen: set[int] = set()
        for rank in edges:
            order: list[int] = []
            active: dict[int, int] = {}
            out = rank
            while out in edges and out not in seen and out not in active:
                active[out] = len(order)
                order.append(out)
                out = edges[out]
            if out in active:
                cycle = order[active[out]:]
                peak = max(cycle)
                if peak > 1:
                    observed_peaks.add(peak)
                    prior = cycle[cycle.index(peak) - 1]
                    require(3 * prior + 1 == 2 * peak, size, cycle, peak, prior)
            seen.update(order)
        predicted_peaks: set[int] = set()
        for k in range((size + 11) // 18):
            rank = 12 * k + 5
            seat = 18 * k + 7
            require(seats[rank - 1] == seat, size, rank, seat)
            candidates += 1
            if k % 256 in rejected:
                skipped += 1
                continue
            local_limit = seat - seat // 3
            fuel = 2 * ((local_limit + 1) // 2) + (local_limit + 3) // 4
            state = 3 * rank + 1
            for _ in range(fuel):
                if state % 2 and state > rank:
                    break
                if state == rank:
                    predicted_peaks.add(rank)
                    break
                state = 3 * state + 1 if state % 2 else state // 2
        require(observed_peaks == predicted_peaks, size, observed_peaks, predicted_peaks)
        circles += 1
    return circles, candidates, skipped


def check_circle_repeat_certificates() -> tuple[int, int, int]:
    certificates = probes = rounds = 0
    for seed in range(1, 258, 2):
        trace: list[int] = []
        seen: dict[int, int] = {}
        state = seed
        for time in range(20_000):
            if state in seen:
                break
            seen[state] = time
            trace.append(state)
            state = 3 * state + 1 if state % 2 else state // 2
        else:
            raise AssertionError(f"no repeat in oracle window for seed {seed}")

        opening = seen[state]
        closing = time
        period = closing - opening
        ranks = [rank for rank in trace if rank % 2]
        minimum = max(rank + (rank - 1) // 2 for rank in ranks)
        fitted = minimum - minimum // 3
        horizon = 2 * ((fitted + 1) // 2) + (fitted + 3) // 4
        require(closing <= horizon and trace.count(state) == 1, seed, closing, horizon)
        extended = trace.copy()
        for _ in range(3 * period):
            extended.append(state)
            state = 3 * state + 1 if state % 2 else state // 2
        require(set(extended) == set(trace) and extended[opening:] == trace[opening:] * 4,
                seed, opening, closing)
        require((1 in extended) == (1 in trace), seed)
        for size in (minimum - 1, minimum, minimum + 1):
            _, live = replay_circle(3, size // 3, tuple(range(1, size + 1)))
            require(all(rank <= len(live) for rank in ranks) == (minimum <= size), seed, size)
            probes += 1
        initial = seed + (seed - 1) // 2
        require(minimum == initial or minimum % 18 == 7, seed, minimum)
        for size in range(max(initial, minimum - 18), minimum + 19):
            rounded = max(initial, 18 * ((size - 7) // 18) + 7 if size >= 7 else 0)
            require(0 <= size - rounded <= 17, seed, size, rounded)
            odd_max = max(ranks)
            require((odd_max <= size - size // 3) == (odd_max <= rounded - rounded // 3),
                    seed, size, rounded, odd_max)
            rounds += 1
        certificates += 1
    return certificates, probes, rounds


def check_circle_prefix_gluing() -> tuple[int, int]:
    def run(seed: int, length: int) -> list[int]:
        path = []
        for _ in range(length):
            path.append(seed)
            seed = 3 * seed + 1 if seed % 2 else seed // 2
        return path

    def budget(path: list[int]) -> int:
        return max((rank + (rank - 1) // 2 for rank in path if rank % 2), default=0)

    def first_exit(path: list[int], limit: int) -> int | None:
        return next((t for t, rank in enumerate(path) if rank % 2 and rank > limit), None)

    splits = meetings = 0
    indexed: dict[int, tuple[int, int, list[int]]] = {}
    for seed in range(1, 52, 2):
        trace = run(seed, 70)
        for cut in range(24):
            state = trace[cut]
            prefix = budget(trace[:cut])
            suffix = run(state, 20)
            for length in (0, 1, 5, 19):
                require(budget(trace[:cut + length]) == max(prefix, budget(suffix[:length])),
                        seed, cut, length)
                splits += 1
            other = indexed.setdefault(state, (seed, cut, trace))
            if seed == other[0]:
                continue
            _, clock, trajectory = other
            threshold = max(prefix, budget(trajectory[:clock]))
            for size in (threshold, threshold + 1, threshold + 31):
                limit = size - size // 3
                left = first_exit(trace[:cut + 20], limit)
                right = first_exit(trajectory[:clock + 20], limit)
                tail = first_exit(suffix, limit)
                require(left == (None if tail is None else cut + tail) and
                        right == (None if tail is None else clock + tail),
                        seed, cut, other[0], clock, size, left, right, tail)
                meetings += 1
    require(first_exit(run(3, 10), 4) == 2 and first_exit(run(1, 10), 4) is None,
            "meeting does not repair earlier escape")
    return splits, meetings


def check_circle_first_exit_intervals() -> tuple[int, int]:
    sizes = (*range(129), 4614, 4615)
    live_counts = {
        size: len(replay_circle(3, size // 3, tuple(range(1, size + 1)))[1])
        for size in sizes
    }
    pairs = bands = 0
    for seed in range(1, 130, 2):
        trace: list[int] = []
        seen: set[int] = set()
        state = seed
        for _ in range(20_000):
            if state in seen:
                break
            seen.add(state)
            trace.append(state)
            state = 3 * state + 1 if state % 2 else state // 2
        else:
            raise AssertionError(f"oracle did not repeat for seed {seed}")
        records: list[tuple[int, int, int]] = []
        capacity = 0
        for time, rank in enumerate(trace):
            if rank % 2 == 0:
                continue
            seat = rank + (rank - 1) // 2
            if capacity < seat:
                if time:
                    require(time >= 2 and seat % 9 == 7, seed, time, rank, seat)
                    prior = trace[time - 2]
                    source = prior + (prior - 1) // 2
                    require(prior % 2 and rank == source + 1 and source % 6 == 4,
                            seed, time, prior, rank)
                    require(seat - 1 - (seat - 1) // 3 == source, seed, time, source, seat)
                records.append((capacity, seat, time))
                capacity = seat
        for size, limit in live_counts.items():
            actual = next((t for t, rank in enumerate(trace) if rank % 2 and rank > limit), None)
            matches = [t for low, high, t in records if low <= size < high]
            require(matches == ([] if actual is None else [actual]), seed, size, matches, actual)
            pairs += 1
        bands += len(records) - 1
    return pairs, bands


def check_circle_odd_exit_window() -> tuple[int, int, int, int]:
    escapes = 0
    repeats = 0
    gates = 0
    clock_states = 0
    for size in (*range(97), 4614, 4615):
        _, live = replay_circle(3, size // 3, tuple(range(1, size + 1)))
        seats = sorted(live)
        observed_gates: set[int] = set()
        envelope: set[int] = set()
        for rank in range(1, len(seats) + 1, 2):
            envelope.add(rank)
            successor = 3 * rank + 1
            time = 1
            while successor % 2 == 0:
                envelope.add(successor)
                successor //= 2
                time += 1
            if successor > len(seats):
                require(time == 2, size, rank, successor, time)
                observed_gates.add(seats[rank - 1])
        predicted_gates = {seat for seat in range(len(seats), size + 1) if seat % 6 == 4}
        require(observed_gates == predicted_gates, size, observed_gates, predicted_gates)
        require(len(predicted_gates) == (size + 2) // 6 - (len(seats) + 1) // 6,
                size, predicted_gates)
        gates += len(observed_gates)
        limit = len(seats)
        predicted_envelope = {
            state
            for state in range(1, 3 * limit + 2)
            if (state % 2 == 1 and state <= limit)
            or (state % 6 == 4 and state <= 3 * limit + 1)
            or (state % 6 == 2 and 2 * state <= 3 * limit + 1)
        }
        horizon = 2 * ((limit + 1) // 2) + (limit + 3) // 4
        require(predicted_envelope == envelope and len(envelope) == horizon,
                size, sorted(envelope ^ predicted_envelope), horizon, len(envelope))
        require(5 * size <= 6 * horizon <= 5 * size + 13, size, horizon)
        clock_states += len(envelope)
        starts = range(1, 99, 2) if size < 97 else (27,)
        for seed in starts:
            seen: set[int] = set()
            trace: list[int] = []
            state = seed
            for time in range(20_000):
                escaped = state % 2 == 1 and state > len(live)
                if escaped or state in seen:
                    break
                require(state in envelope, size, seed, time, state)
                seen.add(state)
                trace.append(state)
                state = 3 * state + 1 if state % 2 else state // 2
            else:
                raise AssertionError(f"oracle did not classify size {size}, seed {seed}")
            require(time <= horizon, size, seed, time, horizon)
            if escaped and seed <= len(seats):
                require(time >= 2 and trace[-2] % 2 == 1 and
                        seats[trace[-2] - 1] in predicted_gates, size, seed, time)
            if escaped:
                escapes += 1
            else:
                repeats += 1

            state = seed
            for _ in range(horizon + 1):
                if state % 2 and state + (state - 1) // 2 > size:
                    finite_escape = True
                    break
                state = 3 * state + 1 if state % 2 else state // 2
            else:
                finite_escape = False
            require(finite_escape == escaped, size, seed, escaped, finite_escape)
    return escapes, repeats, gates, clock_states


def main() -> None:
    walls = [1]

    def index(x: int) -> int:
        while walls[-1] <= 2 * x:
            walls.append((3 * walls[-1] + 1) // 2)
        return bisect_right(walls, 2 * x)

    def chart(x: int) -> tuple[int, int]:
        band = index(x) - 1
        return band, 2 * x - walls[band]


    images: dict[int, set[int]] = defaultdict(set)
    for x in range(1, 4097):
        n = 2 * x
        band, offset = chart(x)
        require(walls[band] + offset == n < walls[band + 1], x)
        y = tc(x)
        update = n // 2 if n % 4 == 0 else (3 * n + 2) // 2
        require(update == 2 * y, x, y, update)
        images[y].add(x)
        odd = half = resets = 0
        y = x
        for _ in range(12):
            new = tc(y)
            if y % 2:
                odd += 1
            else:
                half += 1
                resets += int(index(y) - index(new) == 1)
            y = new
            require(index(y) + 2 * half == index(x) + odd + resets, x, y)

    for y in range(1, 2049):
        before = {2 * y}
        if y % 3 == 2:
            before.add((2 * y - 1) // 3)
        require(images[y] == before, y, images[y], before)

    layers = 0
    for depth in range(9):
        groups: dict[int, list[int]] = defaultdict(list)
        for start in range(1, 96 * 2**depth + 1):
            end = start
            for _ in range(depth):
                end = tc(end)
            if end <= 96:
                groups[end].append(start)
        for end in range(1, 97):
            layer = groups[end]
            top = end * 2**depth
            require(layer[-1] == top, depth, end, layer)
            require(len(layer) < 2 or 3 * layer[-2] < top, depth, end, layer)
            if end % 3 == 0:
                require(layer == [top], depth, end, layer)
            elif depth >= 2:
                require(len(layer) >= 2 and layer[-2] == top // 3, depth, end, layer)
            layers += 1

    require(index(4) == index(5) and index(tc(4)) != index(tc(5)), "index collision")
    require(chart(tc(tc(14))) == chart(tc(22)) == chart(11), "accelerated meeting")

    def sweep_and_resume(n: int) -> None:
        original = list(range(1, n + 1))
        remaining = original[:]
        for _ in range(n // 3):
            remaining = remaining[3:] + remaining[:2]
        groups, remainder = divmod(n, 3)
        cut = 2 * groups
        ranks = list(range(cut + 1, cut + remainder + 1)) + list(range(1, cut + 1))
        require(remaining == [r + (r - 1) // 2 for r in ranks], n)

    for n in range(1, 65):
        sweep_and_resume(n)

    translations = check_layer_translations()
    odd_targets, odd_shifts = check_all_odd_periods()
    radix_cases = check_radix_decompositions()
    gluing_cases = check_radix_gluing()
    grouping_cases = check_radix_grouping()
    return_cases = check_radix_returns()
    rewind_runs, rewind_traces = check_circle_recovery()
    sweep_fibres, sweep_probes = check_sweep_observation_fibres()
    orbit_capacity = check_orbit_sweep_capacity()
    odd_seat_edges, odd_walk_probes = check_circle_odd_seat_edges()
    window_escapes, window_repeats, exit_gates, clock_states = check_circle_odd_exit_window()
    exit_pairs, record_bands = check_circle_first_exit_intervals()
    capacity_cuts, exit_meetings = check_circle_prefix_gluing()
    repeat_certs, repeat_size_checks, rounded_size_checks = check_circle_repeat_certificates()
    peak_classes = check_circle_peak_residue_classes()
    cycle_circles, cycle_candidates, skipped_peaks = check_circle_odd_cycles(peak_classes)
    print(
        f"4096 chart paths, 2048 inverse fibres, {layers} inverse layers, "
        f"{translations} translated layers, {odd_targets} all-odd targets, "
        f"{odd_shifts} rejected shifts, {radix_cases} radix decompositions, "
        f"{gluing_cases} glued representatives, {grouping_cases} grouped triples, "
        f"{return_cases} return representatives, {rewind_runs} rewound runs, "
        f"{rewind_traces} replayed transcripts, {sweep_fibres} sweep states, "
        f"{sweep_probes} observation probes, "
        f"{orbit_capacity} orbit capacity boundaries, "
        f"{odd_seat_edges} odd-seat edges, "
        f"{odd_walk_probes} clocked walk probes, "
        f"{window_escapes} finite-window escapes, {window_repeats} finite-window repeats, "
        f"{exit_gates} exit gates, "
        f"{clock_states} exact envelope states, "
        f"{exit_pairs} first-exit probes, {record_bands} positive-time record bands, "
        f"{capacity_cuts} capacity splits, {exit_meetings} shifted first-exit probes, "
        f"{repeat_certs} first collision certificates, {repeat_size_checks} minimum size probes, "
        f"{rounded_size_checks} rounded size probes, "
        f"{cycle_circles} finite cycle graphs, {cycle_candidates} peak candidates, "
        f"{len(peak_classes)} rejected residue classes, {skipped_peaks} skipped peak scans, "
        "64 wrap states; all checks passed"
    )


if __name__ == "__main__":
    main()

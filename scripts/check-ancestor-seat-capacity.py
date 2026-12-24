"""Cross-check the reverse-cone capacity against physical count-by-three scans.

This finite check is independent of the Lean proof. Run with Python >= 3.10:
python -B scripts/check-ancestor-seat-capacity.py
"""
from collections import deque


def histories(target: int, depth: int) -> set[int]:
    """All starts that reach target in exactly depth accelerated steps."""
    starts = {target}
    for _ in range(depth):
        incoming = {2 * y for y in starts}
        incoming.update((2 * y - 1) // 3 for y in starts if y % 3 == 2)
        starts = incoming
    return starts


def lanes(tail: int, depth: int, bulk: int) -> list[list[int]]:
    """Keep original seat labels, in the order in which counting resumes."""
    horizon = depth + 1
    living = deque(range(1, 3**horizon * bulk + tail + 1))
    eligible = []
    for _ in range(horizon):
        for _ in range(len(living) // 3):
            living.rotate(-2)
            living.popleft()
        tail -= tail // 3
        eligible.append(list(living)[3 * tail + 1 :])
    return eligible


def read(start: int, eligible: list[list[int]]) -> list[int]:
    """Replay one history, stopping at the first missing physical seat."""
    seats = []
    for sweep in eligible:
        if start >= len(sweep):
            break
        seats.append(sweep[start])
        start = (3 * start + 1) // 2 if start % 2 else start // 2
    return seats


def predicted_bulk(target: int, tail: int, depth: int) -> int:
    """Compute the exact ceiling requirements along the all-halving history."""
    horizon = depth + 1
    least = 0
    for k in range(1, horizon + 1):
        tail -= tail // 3
        largest = 2 ** (horizon - k) * target
        scale = 2**k * 3 ** (horizon - k)
        least = max(least, (largest + 2 * tail + 2 + scale - 1) // scale)
    return least


def endpoint_bulk(target: int, tail: int, depth: int) -> int:
    """Same threshold with just the first and last capacity constraints."""
    first_tail = tail - tail // 3
    last_tail = first_tail
    for _ in range(depth):
        last_tail -= last_tail // 3
    first_scale, last_scale = 2 * 3**depth, 2 ** (depth + 1)
    first = (2**depth * target + 2 * first_tail + 1) // first_scale + 1
    last = (target + 2 * last_tail + 1) // last_scale + 1
    return max(first, last)


def main() -> None:
    groups = paths = 0
    for target in range(25):
        for tail in range(7):
            for depth in range(5):
                bulk = predicted_bulk(target, tail, depth)
                if bulk != endpoint_bulk(target, tail, depth):
                    raise AssertionError(("endpoint formula differs", target, tail, depth))
                if endpoint_bulk(target, tail, depth + 1) > bulk:
                    raise AssertionError(("deeper cone needs more bulk", target, tail, depth))
                enough = lanes(tail, depth, bulk)
                small = lanes(tail, depth, bulk - 1)
                if len(read(2**depth * target, small)) == depth + 1:
                    raise AssertionError(("ceiling not minimal", target, tail, depth, bulk))
                maximum = 2**depth * target
                starts = histories(target, depth)
                alternatives = starts - {maximum}
                branch = (depth == 1 and target % 3 == 2) or (
                    depth >= 2 and target % 3 != 0
                )
                if bool(alternatives) != branch or maximum not in starts:
                    raise AssertionError(("branch criterion differs", target, tail, depth, starts))
                cutoff = (maximum - 1) // 3
                if branch and max(alternatives) != cutoff:
                    raise AssertionError(("second start differs", target, tail, depth))
                seat_cutoff = (3 * cutoff + 1) // 2 + 3 * tail + 2
                end_seats = set()
                other_first_seats = []
                one_odd: set[int] = set()
                one_odd_seats: list[int] = []
                many_odd_seats: list[int] = []
                expected_one_odd = {
                    2**i * ((2 ** (depth - i) * target - 1) // 3)
                    for i in range(depth) if (2 ** (depth - i) * target) % 3 == 1
                }
                for start in starts:
                    route = read(start, enough)
                    if len(route) != depth + 1:
                        raise AssertionError(("missing history", target, tail, depth, bulk, start))
                    if start != maximum:
                        if 3 * start >= maximum:
                            raise AssertionError(("unexpected ancestor in gap", target, depth, start))
                        other_first_seats.append(route[0])
                    if target > 0 and (route[0] > seat_cutoff) != (start == maximum):
                        raise AssertionError(("raw seat gap differs", target, tail, depth, start))
                    # Decode each simulated source seat, excluding the endpoint.
                    odd_steps = sum(
                        (2**k * (seat - 3 * tail - 2) // 3**k) % 2
                        for k, seat in enumerate(route[:-1], start=1)
                    )
                    if odd_steps == 1:
                        one_odd.add(start)
                        one_odd_seats.append(route[0])
                    elif odd_steps >= 2:
                        many_odd_seats.append(route[0])
                    end_seats.add(route[-1])
                    paths += 1
                if one_odd != expected_one_odd:
                    raise AssertionError(("one-odd starts differ", target, tail, depth))
                if one_odd_seats and many_odd_seats and min(one_odd_seats) <= max(many_odd_seats):
                    raise AssertionError(("odd layers overlap in seat order", target, tail, depth))
                if branch and max(other_first_seats) != seat_cutoff:
                    raise AssertionError(("second seat differs", target, tail, depth))
                if len(end_seats) != 1:
                    raise AssertionError(("histories did not meet", target, tail, depth, bulk))
                groups += 1
    small, enough = lanes(1, 1, 3), lanes(1, 1, 4)
    routes = read(5, small), read(16, small), read(5, enough), read(16, enough)
    if routes != ([13, 23], [], [13, 23], [29, 23]):
        raise AssertionError(("28/37-seat boundary changed", routes))
    deep = lanes(1, 5, 1)
    if any(len(read(start, deep)) != 6 for start in histories(8, 5)):
        raise AssertionError("730-seat circle lost a depth-five history of 8")
    print(f"PASS: {groups} reverse cones, {paths} routes; 28/37-seat boundary reproduced")


if __name__ == "__main__":
    main()

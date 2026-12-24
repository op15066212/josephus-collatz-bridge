"""Compare generalized cursor decoding with actual count-by-three sweeps.

Run from the repository root: python -B scripts/check-scaled-josephus-read.py
This is finite evidence; the uniform horizon bound is proved in Lean.
"""
from report_three import report_three_sweeps


def replay(
    parameter: int, initial: int, horizon: int, *, bulk: int | None = None
) -> tuple[list[int], list[int]]:
    if parameter <= 0 or parameter % 2 == 0 or initial < 0 or horizon < 1:
        raise ValueError("parameter must be positive and odd; initial and horizon must be valid")
    cursor = initial
    heights: list[int] = []
    seats: list[int] = []
    minimum_bulk = initial + parameter + 2
    if bulk is not None and bulk < 0:
        raise ValueError("bulk must be nonnegative")
    size = 3**horizon * (minimum_bulk if bulk is None else bulk)
    for j, living in enumerate(report_three_sweeps(size, horizon)):
        heights.append(cursor)
        if cursor + 1 >= len(living):
            raise IndexError(f"sweep {j + 1}: rank {cursor + 1} absent among {len(living)} survivors")
        seats.append(living[cursor + 1])
        token = seats[-1] - 2
        for _ in range(j):
            token = 2 * token // 3
        cursor = token // 3 if token % 3 == 0 else token + (parameter - 1) // 2
    return heights, seats


def target(parameter: int, initial: int, horizon: int) -> list[int]:
    heights = []
    x = initial
    for _ in range(horizon):
        heights.append(x)
        x = (3 * x + parameter) // 2 if x % 2 else x // 2
    return heights


def min_bulk(heights: list[int]) -> int:
    """Exact aligned bulk of the fixed read policy."""
    k = len(heights)
    return max(
        ((height + 1) // (2**(j + 1) * 3**(k - j - 1)) + 1 for j, height in enumerate(heights)),
        default=0,
    )


def main() -> None:
    cases = 0
    for d in (1, 3, 5, 7, 15):
        for x in (0, 1, 2, 3, 37, 111):
            for k in (1, 2, 4, 6):
                heights, seats = replay(d, x, k)
                expected = target(d, x, k)
                if heights != expected:
                    raise AssertionError((d, x, k, heights, expected))
                rises = [a < b for a, b in zip(seats, seats[1:])]
                if rises != [h % 2 == 1 for h in heights[:-1]]:
                    raise AssertionError((d, x, k, heights, seats))
                bulk = min_bulk(expected)
                if replay(d, x, k, bulk=bulk) != (heights, seats):
                    raise AssertionError(("minimum failed", d, x, k, bulk))
                try:
                    replay(d, x, k, bulk=bulk - 1)
                except IndexError:
                    pass
                else:
                    raise AssertionError(("smaller bulk unexpectedly fitted", d, x, k, bulk))
                cases += 1
    h, s = replay(5, 37, 6)
    expected = ([37, 58, 29, 46, 23, 37], [58, 133, 101, 236, 182, 428])
    if (h, s) != expected:
        raise AssertionError((h, s, expected))
    print(f"{cases} physical circle cases; d=5, size=32076, heights={h}, seats={s}")
    pair = [replay(d, 8, 5, bulk=1)[1] for d in (1, 5)]
    if pair != [[14, 11, 10, 10, 20], [14, 11, 10, 10, 34]]:
        raise AssertionError(("same circle, first differing read", pair))
    recovered = []
    for trace in pair:
        a, b = trace[3] - 2, trace[4] - 2
        for _ in range(4):
            a = 2 * a // 3
            b = 2 * b // 3
        b = 2 * b // 3
        recovered.append(2 * b - 3 * a)
    if recovered != [1, 5]:
        raise AssertionError(("recovered parameters", recovered))
    print(f"same 243-seat circle: labels={pair}, recovered parameters={recovered}")
    if replay(5, 37, 3, bulk=5)[1] != [58, 133, 101]:
        raise AssertionError("135-seat circle has the wrong reads")
    try:
        replay(5, 37, 3, bulk=4)
    except IndexError as exc:
        if str(exc) != "sweep 2: rank 59 absent among 48 survivors":
            raise
    else:
        raise AssertionError("108-seat circle should lose the second read")
    print(f"{cases} exact aligned boundaries; 108 fails at sweep 2, 135 succeeds")


if __name__ == "__main__":
    main()

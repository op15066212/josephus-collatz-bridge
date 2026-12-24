"""Shared finite count-by-three scan that retains original labels."""
from collections import deque
from collections.abc import Iterator


def report_three_sweeps(size: int, horizon: int) -> Iterator[list[int]]:
    """Yield one survivor array per sweep, starting where counting resumes."""
    if size < 0 or horizon < 0:
        raise ValueError("size and horizon must be nonnegative")
    living = deque(range(1, size + 1))
    for _ in range(horizon):
        for _ in range(len(living) // 3):
            living.rotate(-2)
            living.popleft()
        yield list(living)

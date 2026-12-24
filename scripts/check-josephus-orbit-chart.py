#!/usr/bin/env python3
"""Independently replay the integer chart, ledger, and wrap boundary."""
from bisect import bisect_right
from collections import defaultdict


def tc(x: int) -> int:
    if x % 2:
        return (3 * x + 1) // 2
    return x // 2


def main() -> None:
    walls = [1]

    def index(x: int) -> int:
        while walls[-1] <= 2 * x:
            walls.append((3 * walls[-1] + 1) // 2)
        return bisect_right(walls, 2 * x)

    def chart(x: int) -> tuple[int, int]:
        band = index(x) - 1
        return band, 2 * x - walls[band]

    def require(ok: bool, *case: object) -> None:
        if not ok:
            raise AssertionError(case)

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

    print(f"4096 chart paths, 2048 inverse fibres, {layers} inverse layers, 64 wrap states; all checks passed")


if __name__ == "__main__":
    main()

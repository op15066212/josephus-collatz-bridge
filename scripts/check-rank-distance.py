"""Cross-check exact rank distances by constructing finite first sweeps.

The first two examples use the least CRT residue instead of the proof's
larger representative. The shortest paths are found by undirected BFS.
"""
from collections import defaultdict, deque


def first_sweep(height):
    edges = defaultdict(set)
    rank = 0
    for label in range(1, height//2 + 1):
        if label % 3 == 0:
            continue
        rank += 1
        if rank % 2 == 0:
            x, y = rank - 1, label
            while y % 2 == 0:
                y //= 2
            edges[x].add(y)
            edges[y].add(x)
    return edges


def distance(graph, x):
    todo = deque([(x, 0)])
    seen = {x}
    while todo:
        y, d = todo.popleft()
        if y < x:
            return d
        for z in graph[y] - seen:
            todo.append((z, d+1))
            seen.add(z)
    return None


def sample(k):
    d = 2**(k+2)
    f = 3**(3*(k+1)+1)
    q = pow(d, -1, f)
    q += f * ((pow(3**(k+2), -1, d) - q) * pow(f, -1, d) % d)
    x = d*q - 1
    paired = 3**(k+2)*q - 1
    assert x % f == paired % d == 0
    peak = 2*paired  # The last odd step peaks before its paired halving.
    y = x
    for i in range(k+2):
        assert y >= x and y % 2
        y = 3*y + 1
        if i == k+1:
            assert y == peak
        while y % 2 == 0:
            y //= 2
    assert 0 < y < x
    return x, peak


def main():
    assert distance(first_sweep(36), 3) == 2
    for k in range(2):
        x, peak = sample(k)
        for height in (x, peak-1, peak, peak+30):
            shortest = distance(first_sweep(height), x)
            assert shortest is None or shortest >= k+2
            if height >= peak:
                assert shortest == k+2
            print("seed, height, distance:", x, height, shortest)
    for k in range(2, 32):
        sample(k)
    print("32 forward paths, 8 finite graph comparisons: PASS")


if __name__ == "__main__":
    main()

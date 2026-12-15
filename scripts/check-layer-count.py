"""Exact Josephus-layer persistence counts. Python 3.8+, integer arithmetic."""

from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("assertions required")


def layer(i):
    d = 1
    for _ in range(i - 1):
        d = (3 * d + 1) // 2
    return (d + 1) // 2 + 1, ((3 * d + 1) // 2 + 1) // 2


def ceildiv(a, b):
    return -(-a // b)


def rows(i, k):
    lo, hi = layer(i)
    # z_j=(a*x+c)/m; the last integrality test implies all earlier ones.
    stack = [(0, lo, hi, 1, 0, 1)]
    while stack:
        j, l, u, a, c, m = stack.pop()
        if j == k:
            r = (-c * pow(a, -1, m)) % m if m > 1 else 0
            x = l + (r - l) % m
            yield l, u, m, (u - x) // m + 1
            continue
        for h in (1, 2):
            b, d = 3**h, 2**h
            A, C, M = b * a, b * c + d * m, 2 * d * m
            L = max(l, ceildiv(M * lo - C, A))
            U = min(u, (M * hi - C) // A)
            if L <= U:
                stack.append((j + 1, L, U, A, C, M))


def check(i, k):
    lo, hi = layer(i)
    pieces = sorted(rows(i, k))
    assert all(a[1] < b[0] for a, b in zip(pieces, pieces[1:]))
    x = 2**k
    h = 0
    while 3 ** (h + 1) <= x * 2 ** (h + 1):
        h += 1
    split = F(2 ** (k + h), 3**h)
    density = 2 * ((split - 1) / 2 ** (k + h + 1) + (F(3, 2) - split) / 2 ** (k + h))
    total = sum(n for _, _, _, n in pieces)
    assert len(pieces) <= k + 1
    assert abs(total - (hi - lo + 1) * density) <= k + 5
    return total, density, len(pieces)


def brute(i, k):
    lo, hi = layer(i)
    count = 0
    for x in range(lo, hi + 1):
        y = x - 1
        for _ in range(k):
            while y % 2:
                y = (3 * y + 1) // 2
            y //= 2
            if not lo <= y + 1 <= hi:
                break
        else:
            count += 1
    return count


# Compare the reset bit against the independent zero-based Josephus recurrence.
winners = [0, 0]
for size in range(2, layer(28)[1] + 1):
    winners.append((winners[-1] + 3) % size)
edges = 0
for i in range(4, 29):
    lo, hi = layer(i)
    for x in range(lo, hi + 1):
        y, rounds = x - 1, 0
        while y % 2:
            y = (3 * y + 1) // 2
            rounds += 1
        y //= 2
        if lo <= y + 1 <= hi:
            assert (rounds == 1) == (3 * winners[y] < y)
            edges += 1
assert edges == 11522

assert check(30, 1)[1] == F(1, 6)
assert check(30, 2)[1] == F(11, 432)
# Check both layer boundaries against the defining inequalities.
d = 1
for i in range(1, 28):
    prev = d
    d = (3*d+1)//2
    if i >= 4:
        lo, hi = layer(i)
        assert 2*(lo-2) < prev <= 2*(lo-1)
        assert 2*(hi-1) < d <= 2*hi
        assert 2 <= 3*lo - 2*hi <= 4
for i in range(4, 28):
    for k in range(10):
        assert check(i, k)[0] == brute(i, k), (i, k)
for i in (5, 15, 31, 60, 100, 200):
    for k in range(55):
        check(i, k)
for i, k in [(30, 1), (30, 2), (30, 4), (60, 8), (100, 12), (200, 30), (500, 80)]:
    lo, hi = layer(i)
    n, p, r = check(i, k)
    print(i, k, n, p, r, n - (hi - lo + 1) * p)

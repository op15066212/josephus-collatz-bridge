"""Finite coin counts and direct Josephus replay for MultiExit.md (Python 3.8+)."""

from fractions import Fraction as F
from math import comb
from bisect import bisect_left

if not __debug__:
    raise RuntimeError("assertions required")


def certificate(n):
    # Number of length-6n strings which miss the sufficient conditions.
    bits = 6 * n
    short = sum(comb(bits, j) for j in range(2 * n))
    assert F(short, 2**bits) <= F(729, 1024) ** n
    # Last bit of a completed run is zero. Sum over first boundary hits only.
    ways = [1] + [0] * bits
    hits = 0
    for t in range(1, 2 * n + 1):
        acc = 0
        for a in range(bits + 1 - t):
            acc += ways[a]
            if t >= n and 2 * a > 3 * t:
                hits += acc * 2 ** (bits - a - t)
                ways[a] = 0
            else:
                ways[a] = acc
    assert F(hits, 2**bits) <= F(3125, 3456) ** (n // 2)
    stays = sum(3**j * 5 ** (2 * n - j) * comb(2 * n, j) for j in range(n, 2 * n + 1))
    assert F(stays, 8 ** (2 * n)) <= F(15, 16) ** n
    bound = F(3125, 3456) ** (n // 2) + F(15, 16) ** n + F(729, 1024) ** n + F(1, 2**n)
    print(n, "upper ppm", -(-bound.numerator * 10**6 // bound.denominator))
    return bound


for n, ppm in [(12, 1024730), (24, 511519), (60, 69596), (120, 2814)]:
    bound = certificate(n)
    assert ppm - 1 < 10**6 * bound <= ppm


def parity_word(x, length):
    bits = 0
    for _ in range(length):
        bits = 2 * bits + x % 2
        x = (3*x + 1)//2 if x % 2 else x//2
    return bits


for step in (1, 3, 9, 10):
    words = {parity_word(100000 + step*j, 12) for j in range(4096)}
    assert len(words) == (2048 if step == 10 else 4096)

D = [1]
for _ in range(1400):
    D.append((3 * D[-1] + 1) // 2)


def replay(y, n):
    i = bisect_left(D, 2 * y + 1)
    prev = i
    a = stays = exits = 0
    cross = False
    bad = False
    for t in range(1, 2 * n + 1):
        while y % 2:
            y = (3 * y + 1) // 2
            a += 1
        y //= 2
        j = bisect_left(D, 2 * y + 1)
        assert j < len(D)
        exits += int(j != prev)
        prev = j
        if t >= n:
            cross |= 2 * a > 3 * t
            bad |= j > i - n // 6
    return bad or exits < n, cross or exits < n or a > 4 * n


for n in [12, 24, 60]:
    lo = 2 ** (7 * n)
    # Fixed sparse test, not a random sample or a density estimate.
    checked = 0
    for j in range(1024):
        y = lo + ((j * 3 ** (4 * n + 1)) % lo)
        bad, flag = replay(y, n)
        assert not bad or flag
        checked += int(not flag)
    print(n, "certified sample", checked)

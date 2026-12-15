"""Exact spectrum for shifted records, Python 3.8+. See SpanSpectrum.md."""

import runpy
from pathlib import Path
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("assertions required")

B = F(3, 2)


def lifts(n):
    xs = []
    x = F(1)
    for j in range(n):
        xs.append(x)
        x /= 2
        while x < 1:
            x *= B
    for cut in xs:
        v = [x if x >= cut else x * B for x in xs]
        yield [x / v[0] for x in v]


def data(n):
    vs = list(lifts(n))
    gap = min(y / x for x, y in zip(sorted(vs[0]), sorted(vs[0])[1:]))
    # include wraparound
    gap = min(gap, B / max(vs[0]))
    z = 2
    while F(2 * z, 2 * z - 1) ** (n - 1) >= gap:
        z *= 2
    return vs, z


def start(v, z):
    r, m = 0, 1
    for x, y in reversed(list(zip(v, v[1:]))):
        a = {F(3, 4): 1, F(9, 8): 2}[y / x]
        r = 2**a * ((2 * r - 1) * pow(3**a, -1, 2 * m) % (2 * m))
        m *= 2 ** (a + 1)
    return z + (r - z) % m, m


def records(x, n):
    out = [x]
    for _ in range(n - 1):
        while x % 2 == 0:
            x = 3 * x // 2
        x = (x + 1) // 2
        out.append(x)
    return out


def solve(n):
    assert n >= 2
    vs, z = data(n)
    h = min(max(v) / min(v) for v in vs)
    # Empty hits means an infimum not yet witnessed.
    best = h
    hits = []
    first = []

    def consider(x, w):
        nonlocal best, hits
        ratio = F(max(w), min(w))
        if ratio < best:
            best, hits = ratio, []
        if ratio == best:
            hits.append(x)
        if min(w) > 2 and ratio <= B:
            first.append((min(w), x))

    for x in range(3, 2 * z):
        consider(x, records(x, n))
    for v in vs:
        x, m = start(v, 2 * z)
        w = records(x, n)
        assert min(w) >= z and 2 * max(w) < 3 * min(w)
        assert sorted(range(n), key=v.__getitem__) == sorted(
            range(n), key=w.__getitem__
        )
        assert records(x + m, n) == [a + m * r for a, r in zip(w, v)]
        consider(x, w)
    return z, h, best, hits, min(first)


def verify():
    for n in range(2, 35):
        z, h, best, hits, first = solve(n)
        if 10 <= n <= 30:
            assert not hits and h == best
        if n == 7:
            assert best == F(6397, 4555) and hits == [10108]
        if n == 33:
            assert first == (10465504662285643123940348, 14502653298188225735413754)
        if n == 34:
            assert first == (68043468068856789492194300, 99336172397304363473668602)
        if n in (4, 6, 7, 10, 30, 31, 33, 34):
            print(n, best, hits, first)
    # Recheck the 34-term threshold by inverse congruences, without cuts.
    z, _, _, _, first = solve(34)
    ref = runpy.run_path(str(Path(__file__).with_name("check-strip-sharp.py")))
    inverse = ref["backward"]
    inverse.__globals__.update(LOW=z, HIGH=first[0])
    pairs = inverse(33, B)
    assert pairs == [(first[1], 83990094913058235865807271)]
    for x in list(range(3, 2 * z)) + [first[1]]:
        actual = [y + 1 for y in ref["records"](x - 1, 34)]
        assert actual == records(x, 34)
        if x == first[1]:
            assert min(actual) == first[0] and actual[-1] == pairs[0][1]
        else:
            assert min(actual) == 2 or 2 * max(actual) > 3 * min(actual)


if __name__ == "__main__":
    verify()

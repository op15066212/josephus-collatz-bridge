"""Rational certificates for LogBand.md, Python 3.8+."""

from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("assertions required")
B = F(3, 2)


def phases(n):
    x = F(1)
    out = []
    for _ in range(n):
        out.append(x)
        x /= 2
        while x < 1:
            x *= B
    return out


def table(e):
    z = 2**e
    q = F(2 * z, 2 * z - 1)
    l = 1
    while B ** (e - l) >= 2**l:
        l += 1
    pts = phases(l + 1)
    eps = q**l
    assert eps < B and B ** (e - l) * eps < 2**l
    s = sorted(pts)
    gap = min(y / x for x, y in zip(s, s[1:] + [B]))
    assert eps < gap
    count = len(pts)
    for k in range(l, 0, -1):
        xs = phases(k + 1)
        s = sorted(xs)
        _, cut = max((y / x, y if y < B else F(1)) for x, y in zip(s, s[1:] + [B]))
        v = [x if x >= cut else x * B for x in xs]
        m, r = 1, 0
        for x, y in reversed(list(zip(v, v[1:]))):
            a = {F(3, 4): 1, F(9, 8): 2}[y / x]
            r = 2**a * ((2 * r - 1) * pow(3**a, -1, 2 * m) % (2 * m))
            m *= 2 ** (a + 1)
        low = z * v[0] / min(v)
        high = B * z * v[0] / max(v) / eps
        if high - low < m:
            continue
        ceil = -(-low.numerator // low.denominator)
        start = ceil + (r - ceil) % m
        assert low <= start <= high
        y = start - 1
        seen = []
        while len(seen) <= k:
            seen.append(y + 1)
            while y % 2:
                y = (3 * y + 1) // 2
            y //= 2
        assert min(seen) >= z and max(seen) <= B * z and len(set(seen)) == k + 1
        return k + 1, l + count, start
    raise AssertionError(e)


for e in (20, 40, 85, 128, 256, 512, 1024):
    lo, hi, start = table(e)
    print(e, lo, hi, start if e <= 85 else start.bit_length())

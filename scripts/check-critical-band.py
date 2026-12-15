"""Exact checks for CriticalBand.md. Python 3, no third-party dependencies."""
from fractions import Fraction as F
from itertools import product

B = F(3, 2)


def cuts(n):
    pts = []
    x = F(1)
    for j in range(n):
        pts.append((x, j))
        x /= 2
        while x < 1:
            x *= B
    pts.sort()
    return [(B*x/y, i, j) for (x,i),(y,j) in zip(pts, pts[1:]+[(B,0)])]


def words(n):
    # Lifts of span < B can only use one or two paired odd steps.
    for word in product((1,2), repeat=n-1):
        v = [F(1)]
        for a in word:
            v.append(v[-1]*B**a/2)
        if max(v) < B*min(v):
            yield (max(v)/min(v), v.index(max(v)), v.index(min(v)))


def direct(z):
    y = z-1
    while y % 2:
        y = (3*y+1)//2
    return y//2+1


def replay(z, n):
    out = [z]
    for _ in range(n-1):
        out.append(direct(out[-1]))
    return out


def fits(v):
    return 3*max(v) <= 4*min(v)


for n in range(2, 13):
    c = sorted(cuts(n))
    assert c == sorted(words(n))
    h = c[0][0]
    print(n, h, any(i < j for r,i,j in c if r == h))

assert min(cuts(7))[0] == F(1024,729)
assert F(4,3)*F(116,115)**6 < F(1024,729)
small = [x for x in range(2, 4*57//3+1) if fits(replay(x,7))]
assert small == [2]
for k in (0,1,2,10**40):
    z = 10108 + (1 << 14)*k
    v = replay(z,7)
    assert fits(v[:6]) and not fits(v)
    assert [((x & -x).bit_length()-1) for x in v[:5]] == [2,2,1,2,2]
print('small:', small, 'six:', replay(10108,6))

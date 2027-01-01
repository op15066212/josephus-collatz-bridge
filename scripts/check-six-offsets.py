"""Finite parts of the six-offset construction. Run without -O."""
from bisect import bisect_right
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product

OFFSETS = (0, 12, 14, 20, 46, 64)
WINDOW = (F(146751, 100000), F(147056, 100000))
PEAK = F(3**15, 2**17)
ROOT = ((0, 0),)


def witness():
    # A residue modulo 2**483, sufficient for 304 odd transitions.
    y = 6226067395920409121987691703898425484357207457523631586690862089929133768865982252663559884946816437884532132360465852604372248915271338557906011
    exponents = []
    for _ in range(304):
        y = 3*y+1
        p = (y & -y).bit_length()-1
        exponents.append(p)
        y >>= p
    assert min(exponents) >= 1 and sum(exponents) == 482
    return exponents[::-1]


@cache
def transition(rows, p, lower, upper):
    new = []
    for b, c in rows:
        for j in range(max(lower, b+1-p), upper+1):
            q = j+p-b
            v, r = divmod((c << q)+(128 << j if j >= 0 else 128 >> -j)-128, 3)
            if not r:
                new.append((j, v))
    return tuple(sorted(new))


@cache
def limits(interval, i, total):
    l, h = interval
    a, b = l.numerator << total, h.numerator << total
    m, n = l.denominator*3**i, h.denominator*3**i
    assert m <= a and (b << 17) <= n*3**15
    good = []
    for j in range(-7, 8):
        up, down = 1 << max(j, 0), 1 << max(-j, 0)
        full = a*up >= m*down and (b*up << 17) <= n*down*3**15
        possible = b*up > n*down and (a*up << 17) < m*down*3**15
        assert full == possible
        if full:
            good.append(j)
    return min(good), max(good)


def follow(rows, word, interval):
    total = 0
    for i, p in enumerate(word, 1):
        total += p
        lower, upper = limits(interval, i, total)
        rows = transition(rows, p, lower, upper)
        assert (0, 0) in rows
    return rows


def guide(l, h, size):
    steps = []
    for _ in range(size):
        assert h <= F(3, 2) or l >= F(3, 2)
        p = 1 if l >= F(3, 2) else 3
        steps.append(p)
        l *= F(2**p, 3)
        h *= F(2**p, 3)
    return steps


def check_resets():
    count = 0
    for word in product((1, 3), repeat=9):
        l, h = F(1), F(4)
        side = ROOT
        for i, p in enumerate(word):
            if p == 1:
                l = max(l, F(3, 2))
            else:
                h = min(h, F(3, 2))
            if l >= h:
                break
            l *= F(2**p, 3)
            h *= F(2**p, 3)
            pool = [j for j in range(-7, 8) if h*F(2)**j > 1 and l*F(2)**j < PEAK]
            side = transition(side, p, min(pool), max(pool))
            if not i:
                side = tuple(row for row in side if row != (0, 0))
        else:
            assert not side
            count += 1
    assert count == 10
    l, h = WINDOW
    for _ in range(312):
        assert h <= F(8, 3) or l >= F(8, 3)
        p = 1 if h <= F(8, 3) else 3
        l *= F(3, 2**p)
        h *= F(3, 2**p)
    word = guide(l, h, 312)
    assert sum(word[8:]) == 482
    face = follow(ROOT, word[:8]+witness(), (l, h))
    assert len(face) == 113
    assert [v for j, v in face if j == 0] == [128*x for x in OFFSETS]
    steps = guide(*WINDOW, 80)
    assert steps[0] == 3
    ratio = F(2**sum(steps[:72]), 3**72)
    expected = follow(ROOT, steps[72:], tuple(x*ratio for x in WINDOW))
    for e in (0, 14, 46):
        shifted = tuple((j, v-(e << (7+j))) for j, v in face)
        assert follow(shifted, steps, WINDOW) == expected
    return face


def parts(total):
    for cuts in combinations(range(1, total), 3):
        if all(3**i < 2**a and 4*2**a < PEAK*3**i
               for i, a in enumerate((*cuts, total), 1)):
            yield [b-a for a, b in zip((0, *cuts), (*cuts, total))]


def intercept(word):
    v = 0
    for i, p in enumerate(word):
        v = v*2**p+3**i
    return v


def cover(values, k):
    n = 512*3**k
    b = (797*n-1)//3000-(max(values)-min(values)+1)//2
    assert F(2*b+max(values)-min(values), 2*n) < F(797, 3000)

    def reaches(t):
        points = sorted({v*t % n for v in values})
        doubled = points+[v+n for v in points]
        for x in points:
            y = x
            for _ in range(7-k):
                y = doubled[bisect_right(doubled, y+b)-1]
                if y+b >= x+n:
                    return True
        return False

    for offset in range(512):
        assert any(reaches(offset+512*r) for r in range(3**k))
    return b


def check_words():
    cuts = {F(1), F(4)}
    for j in range(101):
        for threshold in (1, F(3, 2), PEAK):
            x = F(threshold)*3**j
            x *= F(2)**(x.denominator.bit_length()-x.numerator.bit_length())
            if x < 1:
                x *= 2
            cuts.update([x, 2*x])
    cuts = sorted(cuts)
    assert len(cuts) == 233
    for k, total, size in [(2, 9, 30), (3, 8, 16), (4, 8, 16)]:
        pos = 24-k
        options = list(parts(total))
        assert len(options) == size
        for l, h in zip(cuts, cuts[1:]):
            standard = guide(l, h, 100)
            expected = follow(ROOT, standard, (l, h))
            word = standard.copy()
            extra = total-sum(word[pos:pos+4])
            assert extra >= 0
            for j in range(pos+4, 100):
                dec = min(extra, word[j]-1)
                word[j] -= dec
                extra -= dec
            assert extra == 0
            common = set()
            for option in options:
                word[pos:pos+4] = option
                assert follow(ROOT, word, (l, h)) == expected
                common.add(intercept(word)-3**pos*(intercept(option) << sum(word[pos+4:])))
            assert len(common) == 1
        print(k, size, cover(list(map(intercept, options)), k))


def check_lower():
    def ok(z, n):
        for e in OFFSETS:
            y, v = z+e, 1
            for j in range(n):
                if y % 2:
                    if (146751*v << 17) >= 100000*3**15*2**j:
                        return False
                    y = 3*y+1
                    v *= 3
                y //= 2
                if 147056*v <= 100000*2**(j+1):
                    return False
        return True

    candidates = [1]
    for i in range(2, 49):
        candidates = [t for z in candidates for t in (z, z+2**(i-1)) if ok(t, i)]
    assert len(candidates) == 1618 and {x % 4096 for x in candidates} == {3163}
    for k, limit in [(1, 3), (2, 5), (3, 4)]:
        n = 3**k
        width = ((520+k)*WINDOW[1]/9+F(64, 3))/4096
        for flag in (False, True):
            grid = [i for i in range(n) if bool(i % 3) == flag]
            for row in combinations(grid, min(len(grid), limit)):
                gap = max(b-a for a, b in zip(row, (*row[1:], row[0]+n)))
                assert F(gap, n)-width > F(4, 15)


def real_tree(u):
    t = 8+3**26*u
    start = 285880856066139+(t << 59)
    cap = 93889110186159640+((3**16*t) << 42)
    current = [(127677341234254434927+(u << 105), 0)]
    for _ in range(1833):
        children = []
        for x, total in current:
            if x % 3 == 0:
                continue
            p = 3-x % 3
            value = x << p
            while value <= cap:
                if value > 3*start:
                    children.append((value//3, total+p))
                p += 2
                value *= 4
        current = children
    face = sorted(x for x, total in current if total == 2901)
    assert tuple(x-face[0] for x in face) == OFFSETS
    assert all(total >= 2901 for _, total in current)
    hits = [(2*x-1)//3 for x in face if x % 3 == 2 and 2*x <= cap and 2*x <= 3*start]
    assert len(hits) == 2
    return face[0], hits[1]-hits[0]


def first_clock():
    word = []
    a, b = 2**46, 3**26
    for _ in range(1833):
        p = 1 if 2*a > 3*b else 3
        word.append(p)
        a <<= p
        b *= 3
    word[17:19] = word[17:19][::-1]
    word[-304:] = witness()
    modulus = 3**1833
    origin = 127677341234254434927
    minima = []
    orders = set()
    for prefix in ([1, 1, 3], [1, 2, 2], [2, 1, 2]):
        word[:9] = prefix+[1]*6
        assert sum(word) == 2901
        c = intercept(word)
        u = ((c-(origin << 2901))*pow(2, -3006, modulus)) % modulus
        z, rem = divmod(((origin+(u << 105)) << 2901)-c, modulus)
        assert rem == 0
        row = []
        for r in range(3):
            y, distance = real_tree(u+r*modulus)
            assert y == z+(r << 3006)
            row.append(distance)
        assert sorted(row) == [4, 8, 12]
        orders.add(tuple(row))
        minima.append(z)
    assert len(orders) == 3
    assert (minima[1]-minima[2]) % 2**2900 == 2**2899
    print('Nine integer trees and three orders OK')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    check_resets()
    check_words()
    check_lower()
    first_clock()
    print('Six offsets, resets, common rotations and short-tail obstructions OK')

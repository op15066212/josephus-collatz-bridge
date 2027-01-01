"""Exact certificates for ten-step preimages and equal-count collisions."""
from fractions import Fraction


def orbit(x, steps):
    path = [x]
    for _ in range(steps):
        x = 3*x+1 if x % 2 else x//2
        path.append(x)
    return path


def direct():
    # All inverse branches with target 23 + 54s.
    level = {(23, 54)}
    for _ in range(10):
        parents = set()
        for a, b in level:
            assert b % 6 == 0
            parents.add((2*a, 2*b))
            if a % 6 == 4:
                parents.add(((a-1)//3, b//3))
        level = parents
    assert (648, 1536) in level
    assert all(a >= 648 and b >= 1536 for a, b in level)
    for s in [0, 1, 38, 326, 10007]:
        assert orbit(648+1536*s, 10)[-1] == 23+54*s
    for n, m, first in [(2075, 1639, 6), (3007, 2375, 0)]:
        a, b = orbit(n, 6), orbit(m, 16)
        assert next(i for i in range(7) if a[i] == b[10+i]) == first
    assert orbit(1639, 16)[10::6] == [12454, 7006]


def short_pairs(k):
    # A multiple of 3**k clears all rational denominators.
    bound = Fraction(0)
    caps = []
    for i in range(k):
        limit = 3**i*(Fraction(3, 2)+max(Fraction(0), bound-Fraction(13, 2))/13)
        exponent = ((limit.numerator-1)//limit.denominator).bit_length()-1
        caps.append(exponent)
        bound += Fraction(2**exponent, 3**(i+1))
    assert bound < 12
    top = [0]*(k+1)
    for i in reversed(range(k)):
        top[i] = top[i+1]+2**caps[i]*3**(k-1-i)
    todo = [(0, 0, 0)]
    survivors = 0
    while todo:
        i, lower, total = todo.pop()
        if total+top[i] < 7*3**k-2**k:
            continue
        if i < k:
            for b in range(lower, caps[i]+1):
                todo.append((i+1, b+1, total+2**b*3**(k-1-i)))
            continue
        survivors += 1
        remainder = total-6*3**k
        last = -1
        for j in range(k):
            if remainder <= 0:
                break
            b = (remainder & -remainder).bit_length()-1
            if b <= last:
                break
            remainder -= 2**b*3**(k-1-j)
            last = b
        else:
            assert remainder != 0
    return survivors


def collision():
    n = 285880856066139
    m = 271363468844027
    main = orbit(n, 69)
    assert max(main) == 93889110186159640 and min(main) == n
    odd = [x for x in main if x % 2]
    for x, i, j, a, b in [(m, 21, 27, 55, 68), (m+4, 10, 16, 22, 35)]:
        path = orbit(x, a+1)
        assert min(path[1:]) >= n > x
        assert max(path) <= max(main)
        assert path[1] % 2 == 0 and path[2] % 6 == 5
        assert path[a] == main[b] and set(path[:a]).isdisjoint(main)
        assert path[-1] == odd[j]
        assert len([y for y in path[2:-1] if y % 2]) == i
        assert (j-i, a+1-2-i-(b+1-j)) == (6, -9)
    # Directly align both corrected sources to the later common odd point.
    for x in (m, m+4):
        path = orbit((3*x+1)//2, 54)
        assert min(path) >= n and path[-1] == main[69]
        assert sum(v % 2 for v in path[:-1]) == 21


def affine_step(pair):
    a, b = pair
    assert b % 2 == 0
    return (3*a+1, 3*b) if a % 2 else (a//2, b//2)


def balanced_sample():
    for v in range(2, 5001, 2):
        labels = []
        x = v
        while len(labels) < 2*(v.bit_length()+(labels or [0])[0]+2)+1:
            x //= 2
            count = 0
            while x % 2:
                x = (3*x+1)//2
                count += 1
            labels.append(count)
        sums = [0]
        for count in labels:
            sums.append(sums[-1]+count)
        for n in range(1, len(sums)):
            totals = [b-a for a, b in zip(sums, sums[n:])]
            if max(totals)-min(totals) >= 2:
                assert v > 4
                break
        else:
            assert v <= 4


def windows():
    matches = []
    for a in range(1, 257):
        x, y = (a, 256), (6*a+1, 1536)
        for i in range(1, 9):
            x, y = affine_step(x), affine_step(y)
            if x == y:
                matches.append((a, i))
            elif x[1] != y[1]:
                q, rem = divmod(y[0]-x[0], x[1]-y[1])
                assert rem or q < 0
    assert matches == [(a, 8) for a in (46, 110, 174, 238)]
    for k in range(2, 32):
        n = 2**(k+1)-1
        assert orbit(n, 2*k+1)[-1] == 6*3**k-2
        assert max(orbit(n, 2*k)) <= 5*3**k-2


def possible(i):
    b, a = 6*i+5, 1536
    for _ in range(32):
        assert a % 3 == 0
        if b > 10**6 or (768 <= a < 1536 and b % 3 == 1 and (a | b) & 1):
            return True
        if a < 1024:
            return False
        if a % 2:
            return True
        b, a = affine_step((b, a))
    return True


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    direct()
    windows()
    balanced_sample()
    assert sum(map(possible, range(256))) == 124
    assert 3073*3**400 <= 2**650 and 2*3**250 <= 2**400
    assert [short_pairs(k) for k in range(1, 21)] == [0]*19+[12]
    collision()
    print('Ten-step inverse family OK. Excluded k=1..20. Equality k=21.')

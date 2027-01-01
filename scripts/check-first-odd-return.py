"""Count first low odd returns, with a separate allowance for unfinished paths."""
from fractions import Fraction
from math import comb, gcd

D = 3145728
LOW = 3*D//16
RESIDUES = {7, 187, 223, 295, 331, 367, 475, 511}
T = 2**400


def seed(x):
    return (x % 36 == 7 and x % 16 != 3 and x % 32 != 23
            and x % 64 not in (15, 43) and x % 108 not in (67, 103))


def inverse_count(depth, scale):
    # z = 6q+5. Node q = 2**p * u + i, current value a*u+b.
    pending = [(0, 0, 6, 5, (2**19)*scale)]
    stop = 3*2**18*scale
    hits = unknown = error = nodes = 0
    while pending:
        p, i, a, b, left = pending.pop()
        while left < stop:
            nodes += 1
            if a & 1:
                if p == depth:
                    unknown += 576*(stop-left)
                    error += 1
                    break
                pending.append((p+1, i+(1 << p), 2*a, b+a, left))
                p += 1
                a *= 2
            if b & 1:
                assert 0 < ((b << p)-a*i)*scale <= T
                g = gcd(a, 576)
                count = sum((r-b) % g == 0 for r in RESIDUES)
                if count:
                    lower = max(left, ((LOW*scale << p)-1)//a)
                    upper = min(stop, (D*scale << p)//a+1)
                    hits += max(0, upper-lower)*g*count*(1 << (depth-p))
                    error += count
                left = max(left, ((D*scale << p)-1)//a)
                a, b = 3*a, 3*b+1
            else:
                a //= 2
                b //= 2
    print('nodes',nodes,'hit units',hits,'open units',unknown,'roundings',error)
    assert (hits, unknown, error) == (491056418871357321600, 2280136848930348810048, 1675905)
    return Fraction(hits+unknown, 576*scale*2**depth)+Fraction(error+8,T)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    assert {v for v in range(1728) if seed(v)} == {r+576*i for i in range(3) for r in RESIDUES}
    assert [s for s in range(1, 19) if (23*2**s+1) % 27 == 0] == [16]
    assert all(3**j < 6*2**j for j in range(4))
    assert 2*3**250 < T and LOW % 576 == 0
    tail = Fraction((D+1)*sum(comb(400, j) for j in range(250, 401)), T)
    assert tail < Fraction(1028, 1000)
    assert Fraction(D, 2*3**15)+Fraction(1, 1000) < Fraction(111, 1000)
    assert 422000 < T and D < 2**22
    upper = inverse_count(24, 2**24)
    lower = Fraction(8*(D-LOW), 576)-upper-tail-Fraction(111, 1000)
    assert upper < Fraction(17092459, 1000)
    assert lower > 18405
    print('upper',float(upper),'lower',float(lower))

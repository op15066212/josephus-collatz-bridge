"""用有理数夹逼重置率，检查纪录行列式。不是闭路存在性检查。"""
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError('请勿使用 -O')

def bounds(x):
    z = (x-1)/(x+1)
    a = 2*sum(z**j/j for j in range(1, 51, 2))
    return a, a + 2*z**51/(51*(1-z*z))

lo, hi = bounds(F(2))
d, D = bounds(F(3, 2))
scale = 10**20
left = int((2-hi/d)*scale)
right = int((2-lo/D)*scale)+1
records = []
best = 0
floor = [0]
for n in range(1, 111458):
    a, r = divmod(n*left, scale)
    assert a == n*right//scale and r > 0
    floor.append(a)
    if r > best:
        assert r > best + 111457*(right-left)
        records.append(n)
        best = r
    else:
        assert r + 111457*(right-left) < best

zero = nonzero = converse = 0
for u, s in zip(records, records[1:]):
    A = floor[u]+1
    assert s*A-u*(floor[s]+1) == 1
    for n in range(u, s):
        for J in (floor[n]+1, floor[n]+2):
            k = u*J-n*A
            assert k >= 0 and (k != 0 or n%u == 0)
            if k:
                assert s*u*(J*scale-right*n) > (s+n)*scale
                nonzero += 1
                converse += n%u == 0
            else:
                zero += 1
assert zero and nonzero and converse
print('records, zero, positive, converse failures:',len(records),zero,nonzero,converse)

"""用有理数核对越带密度证书，并对短窗直接枚举整数提升。"""
from fractions import Fraction as F
from math import comb
from itertools import product


def log_bounds(x):
    assert x >= 1
    while x >= 2:
        lo, hi = log_bounds(x / 2)
        a, b = log_unit(F(2))
        return lo + a, hi + b
    return log_unit(x)


def log_unit(x):
    t = (x - 1) / (x + 1)
    v = 2 * sum(t ** j / j for j in range(1, 42, 2))
    return v, v + 2 * t ** 43 / (43 * (1 - t*t))


def margin(H, p, delta):
    assert 0 < p < F(1, 2) and 1 - 2*delta - delta/p > 0
    a, b = log_bounds(F(2))
    c, d = log_bounds(F(3, 2))
    cost = p * log_bounds(1/p)[1] + (1-p)*log_bounds(1/(1-p))[1]
    cost += p*log_bounds(F(27, 4))[1] + b/c*log_bounds(2*H/3)[1]
    return (1+a/d)*a/15 - cost


for h, p0, d0 in [(150,18000,17300),(155,9000,8800),(160,1590,1580),(161,390,389)]:
    H, p, delta = F(h,100), F(p0,10**6), F(d0,10**6)
    gap = margin(H,p,delta)
    assert gap > F(1,10**6)
    print(H, delta, 'margin >', int(10**9*gap), '/ 1e9')
assert margin(F(8,5), F(16,10000), F(15,10000)) < 0
for k in range(100):
    assert 27*(k+1)*(2*k+4)*(2*k+5)-4*(3*k+4)*(3*k+5)*(3*k+6) == 54*k*k+138*k+60
    assert comb(3*k+3,k) <= F(27,4)**k

# 两端固定、内部 k 个未指定位。直接枚举每步的非负奇数轮数，
# 与在 k 个棒和 A 个星中选棒的公式比较；也检查超过界时的反例。
for k in range(1,4):
    for total in range(2*k+5):
        n = sum(sum(t)==total for t in product(range(total+1),repeat=k+1))
        assert n == comb(total+k,k)
        if total <= 2*k+3:
            assert n <= F(27,4)**k
assert comb(7,1) > F(27,4)
print('short gaps and negative controls OK')

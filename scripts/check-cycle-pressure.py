"""有理数上界：旋转相位、转移权重与最终常数。运行时不要加 -O。"""
from fractions import Fraction as F
from math import factorial


def log_bounds(x):
    t = (x - 1) / (x + 1)
    assert 0 < t < 1
    lo = 2 * sum(t**i / i for i in range(1, 30, 2))
    return lo, lo + 2*t**31 / (31*(1-t*t))


def exp_neg_upper(x: F) -> F:
    assert x >= 0
    # exp(x) 的正项截断是下界；倒数上舍入到十亿分之一。
    v = F(1) / sum((x**i / factorial(i) for i in range(26)), F(0))
    return F(-((-v.numerator * 10**9) // v.denominator), 10**9)


R = F(101, 100)
D, U = log_bounds(F(3, 2))
log2 = log_bounds(F(2))[0]
assert R**3 * exp_neg_upper(F(14*2*19, 3*27)) < R-1
# 第 j 格上 b^(-x) >= exp(-U*j/256)，用三次交错截断取下界。
P = F(0)
for j in range(1, 257):
    y = U*j/256
    lower = 1-y+y*y/2-y**3/6
    assert lower > 0
    low = lower * 100000 // 1
    P += sum(R**h * exp_neg_upper(14*F(low, 100000)*(1-F(2,3)**h)) for h in (1,2))
P /= 256
g = F(7,1000)
assert P < F(27,1000)
assert 14*g + F(27,1000) < (1+log2/U)*log2/15
c = F(2,3)-F(2,3)**6
B = 1/(3*D)-g/(1+2*g/c)
assert B < F(8153,10000) < F(2011,1000)*D
print('P <', float(P)+1e-10, 'mean <',float(B)+1e-10,'ratio <',float(B/D)+1e-10)
# 反向层转移的有限测试，含故意放宽两级上限的反例。
for m in range(40):
    w = [R**h * exp_neg_upper(14*F(2,3)*(1-F(2,3)**h)) for h in range(m+4)]
    assert sum(w[:m+3]) <= R**m * sum(w[:3])
    if m == 0:
        assert sum(w[:m+4]) > R**m * sum(w[:3])

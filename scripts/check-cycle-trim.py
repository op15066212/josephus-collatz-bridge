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


if not __debug__:
    raise RuntimeError('禁止 -O：证书依赖 assert')

R = F(503,500)
D,U = log_bounds(F(3,2))
l2,u2 = log_bounds(F(2))
assert 1 < l2/U and u2/D < 2
for k in (1,2):
    assert R**(k+1)*exp_neg_upper(14*F(2,3)*(1-F(2,3)**(k+1))) < R-1
P = F(0)
for j in range(1,513):
    y = U*j/512
    lower = 1-y+y*y/2-y**3/6
    v = F(lower*1000000//1,1000000)
    k = 2 if F(j-1,512)<u2/D-1 else 1
    s = sum(R**h*exp_neg_upper(14*v*(1-F(2,3)**h)) for h in range(1,k+1))
    P += s-s*s/2+s**3/3
P /= 512
g = F(718,100000)
B = 1/(3*D)-g
assert P < F(246,10000)
assert 14*g + F(246,10000) < (1+l2/U)*l2/15
assert B < F(814922,10**6) < F(20099,10000)*D
c = F(2,3)-F(2,3)**6
assert c > F(1,2) > g
assert R**3*exp_neg_upper(14*c-1) < R-1
# 分支的边界和反例：一层上限时若误纳入第二层，m=0 已失败。
for k in (1,2):
    w = [R**i*exp_neg_upper(14*F(2,3)*(1-F(2,3)**i)) for i in range(45)]
    for m in range(40):
        assert sum(w[:m+k+1]) <= R**m * sum(w[:k+1])
    assert sum(w[:k+2]) > sum(w[:k+1])
print('P < 0.0246; limsup < 0.814922; cycle coefficient < 2.0099')
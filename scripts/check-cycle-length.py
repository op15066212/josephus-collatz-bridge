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

R = F(507,500)
D,U = log_bounds(F(3,2))
l2,u2 = log_bounds(F(2))
assert 1 < l2/U and u2/D < 2
for k in (1,2):
    assert R**(k+1)*exp_neg_upper(12*F(2,3)*(1-F(2,3)**(k+1))) < R-1
P = F(0)
for j in range(1,513):
    y = U*j/512
    lower = 1-y+y*y/2-y**3/6
    v = F(lower*1000000//1,1000000)
    k = 2 if F(j-1,512)<u2/D-1 else 1
    s = sum(R**h*exp_neg_upper(12*v*(1-F(2,3)**h)) for h in range(1,k+1))
    P += s-s*s/2+s**3/3
P /= 512
assert P < F(425,10000)
c = F(2,3)-F(2,3)**6
assert c > F(1,2)
assert R**3*exp_neg_upper(12*c-1) < R-1
# 斜率、代价、平均上界、周期系数。全部断言用分数，打印值仅供阅读。
A = (1+l2/U)*l2
for beta,g,mean,ratio in [
    (F(95,1000), F(112,10000), F(81091,100000), F(2)),
    (F(1000,8616), F(145,10000), F(80761,100000), F(1992,1000)),
]:
    assert 12*g + F(425,10000) < min(A*beta,1)
    assert F(2,3)**6 < 1/(3*U)-g
    assert (1+F(2,3)**6)/2 < 1/(3*U)-g
    assert 1/(3*D)-g < mean < ratio*D
    print('beta:',beta,'mean <',mean,'ratio <',ratio)
# 旧的 1/15 长度前提不能通过这个参数组推出系数 2。
assert 12*(1/(3*U)-2*U) > (1+u2/D)*u2/15

"""有理数上界：旋转相位、转移权重与最终常数。运行时不要加 -O。"""
from fractions import Fraction as F

if __package__:
    from .rational_bounds import exp_neg_upper, log_bounds
else:
    from rational_bounds import exp_neg_upper, log_bounds

if not __debug__:
    raise RuntimeError('禁止 -O：证书依赖 assert')

D,U = log_bounds(F(3,2))
l2,u2 = log_bounds(F(2))
assert 1 < l2/U and u2/D < 2
C = F(2,3)-F(2,3)**6
assert C > F(1,2)
A = (1+l2/U)*l2


def pressure(rate: int, radius: F) -> F:
    """核对两种相位分支和高尾延伸，返回积分上界。"""
    for k in (1,2):
        assert radius**(k+1)*exp_neg_upper(rate*F(2,3)*(1-F(2,3)**(k+1))) < radius-1
    assert radius**3*exp_neg_upper(rate*C-1) < radius-1
    total = F(0)
    for j in range(1,513):
        y = U*j/512
        lower = 1-y+y*y/2-y**3/6
        v = F(lower*1000000//1,1000000)
        k = 2 if F(j-1,512)<u2/D-1 else 1
        s = sum(radius**h*exp_neg_upper(rate*v*(1-F(2,3)**h)) for h in range(1,k+1))
        total += s-s*s/2+s**3/3
    return F(total/512)


# 只核验参数，不以有限计算替代对数线性形式下界。
for rate, radius, cap, rows in [
    (12, F(507,500), F(425,10000), [
        (F(95,1000), F(112,10000), F(81091,100000), F(2)),
        (F(1000,8616), F(145,10000), F(80761,100000), F(1992,1000)),
    ]),
    (7, F(109,100), F(1776,10000), [
        (F(36,125), F(518,10000), F(77031,100000), F(19,10)),
        (F(333,1000), F(6395,100000), F(75816,100000), F(187,100)),
    ]),
]:
    assert pressure(rate, radius) < cap
    for beta,g,mean,ratio in rows:
        assert rate*g+cap < min(A*beta,1)
        assert (1+F(2,3)**6)/2 < 1/(3*U)-g
        assert 1/(3*D)-g < mean < ratio*D
        print('beta:',beta,'mean <',mean,'ratio <',ratio)
assert 1/F(36,125)-1 == F(89,36)
assert 1/(3+F(1,1000)) > F(333,1000)
assert 7*F(6395,100000)+F(1776,10000) > (1+u2/D)*u2*F(125,1077)
# 旧的 1/15 长度前提不能通过这个参数组推出系数 2。
assert 12*(1/(3*U)-2*U) > (1+u2/D)*u2/15

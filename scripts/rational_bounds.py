"""有理数对数区间和负指数上界；原闭路证书默认保留 15 项。"""
from fractions import Fraction as F
from math import factorial


def log_bounds(x: F, terms: int = 15):
    if x <= 1 or terms < 1:
        raise ValueError('expected x > 1 and terms >= 1')
    x = F(x)
    t = (x - 1) / (x + 1)
    end = 2*terms+1
    lo = 2 * sum(t**i / i for i in range(1, end, 2))
    return lo, lo + 2*t**end / (end*(1-t*t))


def exp_neg_upper(x: F) -> F:
    if x < 0:
        raise ValueError('expected x >= 0')
    x = F(x)
    # exp(x) 的正项截断是下界；倒数上舍入到十亿分之一。
    v = F(1) / sum((x**i / factorial(i) for i in range(26)), F(0))
    return F(-((-v.numerator * 10**9) // v.denominator), 10**9)

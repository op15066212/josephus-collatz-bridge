"""报三旋转的精确相位、倒数包络与平窗计数界。仅用标准库。"""
from fractions import Fraction as F
from functools import lru_cache

B = F(3, 2)


def phases(n):
    """将 2^(-j) 按 B 的幂归入 [1,B)，保持时间次序。"""
    if n <= 0:
        raise ValueError('positive length required')
    points = []
    x = F(1)
    for _ in range(n):
        points.append(x)
        x /= 2
        while x < 1:
            x *= B
    return points


@lru_cache(maxsize=128)
def envelope(n):
    """把每个相位依次移到 1；过切点时只有该项的倒数权重改变。"""
    points = phases(n)
    total = sum(1 / y for y in points)
    peak = F(0)
    for x in sorted(points):
        peak = max(peak, x * total / n)
        total -= 1 / (3 * x)
    return peak


def tail_factor(bound):
    """max_{h>=0} min((3/2)^h, bound/2^h)，含交点在 0 左边的情况。"""
    if bound <= 0:
        raise ValueError('positive bound required')
    if bound <= 1:
        return F(bound)
    h = 0
    while 3**(h+1) <= bound:
        h += 1
    return max(B**h, F(bound, 2**(h+1)))


def joint_cost(u, minimum):
    """返回（每个非平窗及其前缀的代价上界，截断参数）。见 JointEnvelope.md。"""
    if not 1 <= u <= minimum:
        raise ValueError('expected minimum >= u >= 1')
    c = 2*minimum+1
    q = F(c+1, c)
    v = tail_factor(F((c+1)*u, 2*(c-u)))
    limit = (u-1).bit_length()
    best = (F(limit+3), None)  # 原始平窗界兜底
    for k in range(limit+1):
        cost = (k+1)*envelope(k+1)*q**k + v*(q/2)**k/(1-q/2)
        if cost < best[0]:
            best = cost, k
    return best

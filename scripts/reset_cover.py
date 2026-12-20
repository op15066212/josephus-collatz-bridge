"""按相位构造折半前缀，或正走轨道核算所有补法。见 ResetCover.md、SplitProfile.md。"""
from fractions import Fraction as F
from math import gcd

from scripts.rational_bounds import log_bounds
from scripts.record_pressure import LOG2, LOGB, record_ranges
from scripts.winner_windows import advance, thresholds


def split_profile(x: int, m: int) -> list[int]:
    """按真实轨道长度 n=1…m，列出补 m−n 次折半后的有符号越界量。"""
    from bisect import bisect_right
    if x < 1 or m < 1:
        raise ValueError('positive start and length required')
    j = m*LOG2[0]//LOGB[1]
    if j != m*LOG2[1]//LOGB[0]:
        raise ArithmeticError('insufficient precision for slope')
    ds = thresholds(x << (m-1))
    y, odd = x, 0
    result = []
    for r in reversed(range(m)):
        y, b = advance(y)
        odd += b
        while ds[-1] <= 2*y:
            ds.append((3*ds[-1]+1)//2)
        result.append(bisect_right(ds, 2*y) + j - odd
                      - bisect_right(ds, x << (r+1)))
    return result


def grid(m: int) -> tuple[int, F, int]:
    """返回 a=ceil(mρ)、δ=a−mρ 的上界、保证覆盖的奇数起点上限。"""
    if m < 2:
        raise ValueError('length must be at least two')
    j = m*LOG2[0]//LOGB[1]
    if j != m*LOG2[1]//LOGB[0]:
        raise ArithmeticError('insufficient precision for slope')
    a = 2*m-j
    if gcd(m, a) != 1:
        raise ValueError('grid is not reduced')
    gap = m*LOG2[1]-j*LOGB[0]
    delta = gap/LOGB[0]
    # 乘上 L 后，仅需 1/(3x+1) ≥ L/m + 2Lδ。
    cap = max(0, (1/(LOGB[1]/m+2*gap)-1)//3)
    return a, delta, cap


def prefix(x: int, m: int) -> int:
    """构造 0≤r<m；从 2^r x 取样 m 次，重置数至少为 ceil(mρ)+1。"""
    a, delta, cap = grid(m)
    if not 1 <= x <= cap or x % 2 == 0:
        raise ValueError('odd input outside certified range')
    ratio = F(3*x, thresholds(x)[-1])
    upper = log_bounds(ratio, 64)[1]/LOGB[0] if ratio > 1 else F(0)
    lower = log_bounds(ratio, 64)[0]/LOGB[1] if ratio > 1 else F(0)
    j = (m*(upper+delta))//1+1
    if F(j, m)-lower >= F(1, 3*x+1)/LOGB[1]-delta:
        raise ArithmeticError('insufficient precision for grid cell')
    return j*pow(a, -1, m) % m


if __name__ == '__main__':
    for m, _, _ in record_ranges(4*10**9):
        if m in (24, 179, 9126, 27767, 111457, 232565518, 3853041921):
            a, _, cap = grid(m)
            x = cap if cap % 2 else cap-1
            print('长度', m, '旋转上限', a, '覆盖到', cap, '末个奇数', x, '前缀', prefix(x, m))

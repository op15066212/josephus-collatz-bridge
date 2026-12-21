"""按单独折半取样，整数核验相位误差；浮点仅供展示。"""
from bisect import bisect_right
from fractions import Fraction
from itertools import pairwise
from math import gcd, log


def advance(x: int) -> tuple[int, int]:
    """从 x 走完连续奇轮和下一次单独折半，返回 (下一样本, 奇轮数)。"""
    if x < 1:
        raise ValueError('positive state required')
    u = x+1
    a = (u & -u).bit_length()-1
    return ((u >> a)*3**a-1)//2, a


def sample(start: int, length: int) -> list[int]:
    if start < 1 or length < 1:
        raise ValueError('positive start and length required')
    states = [start]
    for _ in range(length-1):
        states.append(advance(states[-1])[0])
    return states


def thresholds(maximum: int) -> list[int]:
    values = [1]
    while values[-1] <= 2*maximum:
        values.append((3*values[-1]+1)//2)
    return values


def certificate(x: int, ds: list[int]) -> tuple[int, int, int]:
    """返回 (重置位, exp(相位误差)的分子, 分母)，要求 ds 覆盖前后样本。"""
    y, a = advance(x)
    i, j = bisect_right(ds, 2*x), bisect_right(ds, 2*y)
    if max(i, j) >= len(ds):
        raise ValueError('insufficient thresholds')
    bit = j-i+2-a
    if bit not in (0, 1) or bit != (3*(3*y-ds[j]) < y):
        raise ArithmeticError(('reset', x, y))
    top = 2*y*ds[i]*2**(2-bit)
    bottom = x*ds[j]*3**(2-bit)
    if not 0 <= (top-bottom)*x <= bottom:
        raise ArithmeticError(('error', x, y, top, bottom))
    return bit, top, bottom


def grid_ok(a: int, q: int) -> bool:
    """整数核对 |ρ-a/q|<1/q²，0≤a<q，分数最简。"""
    if not 0 <= a < q or gcd(a, q) != 1:
        return False
    u, v = q*(2*q-a), q*(3*q-a)
    return 2*3**(u-1) < 2**v and 2**(v+1) < 3**(u+1)


def _check_window(states: list[int]) -> None:
    if not states or min(states) < 1:
        raise ValueError('positive samples required')
    if any(advance(x)[0] != y for x, y in pairwise(states)):
        raise ValueError('not consecutive samples')


def grid_bound(states: list[int], a: int, q: int) -> Fraction:
    """有理数保守界：输入必须是连续的样本，允许重复。"""
    _check_window(states)
    if not grid_ok(a, q):
        raise ValueError('invalid rational grid')
    n = len(states)
    mass = sum((Fraction(1, x) for x in states), Fraction())
    return min(Fraction(1), Fraction(2, q)+Fraction(n % q, n)+Fraction(5*q, 2*n)*mass)


def cut_bound(states: list[int], floor: int, grids: list[tuple[int, int]]) -> Fraction:
    """低点单列，高段按可用分母由大到小切块。分母不合格则拒绝。"""
    _check_window(states)
    if floor < 1 or not grids or any(not grid_ok(a, q) for a, q in grids):
        raise ValueError('invalid floor or rational grids')
    sizes = sorted({q for _, q in grids}, reverse=True)
    cost = Fraction()
    start = 0
    for end in range(len(states) + 1):
        if end < len(states) and states[end] >= floor:
            continue
        for q in sizes:
            while start + q <= end:
                # q 个相位只有 q-1 次内部转移。最后一个输入不向组内传播误差。
                mass = sum((Fraction(1, x) for x in states[start:start+q-1]), Fraction())
                cost += min(q, 2 + Fraction(5*q, 2)*mass)
                start += q
        cost += end - start + int(end < len(states))
        start = end + 1
    return min(Fraction(1), cost / len(states))


def half_window(n: int) -> tuple[int, int, int]:
    """前半区间：纯旋转计数上下限、足以保住整字的样本下界。"""
    if n < 1:
        raise ValueError('positive length required')
    base, step, cut = Fraction(3, 2), Fraction(9, 8), Fraction(6, 5)
    events = {}
    u = Fraction(1)
    count = 0
    gap = base
    for j in range(n):
        if j:
            # 只需考虑编号较晚的切点从右边赶上较早者。
            for ratio in (1/u, cut/u, 1/(cut*u)):
                while ratio <= 1:
                    ratio *= base
                gap = min(gap, ratio)
        count += u < cut
        for boundary, change in ((1, 1), (cut, -1)):
            point = boundary / u
            if point < 1:
                point *= base
            events[point] = events.get(point, 0) + change
        u *= step
        if u >= base:
            u /= base
    points = sorted(events)
    low = high = count  # 截距 0 已含左端，不能再加一次事件。
    for point in points[1:]:
        count += events[point]
        low, high = min(low, count), max(high, count)

    def safe(m):
        return (m+1)**(n-1)*gap.denominator < m**(n-1)*gap.numerator

    a, b = 0, 1
    while not safe(b):
        a, b = b, 2*b
    while a+1 < b:
        mid = (a+b)//2
        if safe(mid):
            b = mid
        else:
            a = mid
    return low, high, b


def measured(states: list[int]) -> float:
    """近似计算经验分布与理论分布的最大绝对差，不用于严格判定。"""
    ds = thresholds(max(states))
    coords = sorted(log(3*x/ds[bisect_right(ds, 2*x)])/log(1.5) for x in states)
    n = len(states)
    return max(max(abs(i/n-u), abs((i+1)/n-u)) for i, u in enumerate(coords))


if __name__ == '__main__':
    ds = thresholds(max(advance(x)[0] for x in range(1, 200001)))
    zero = sum(u == v for _, u, v in (certificate(x, ds) for x in range(1, 200001)))
    print('zero errors:', zero)
    for a, q in [(2, 7), (7, 24), (9, 31), (52, 179), (113, 389)]:
        states = sample(2**(q+22), q)
        print(q, f'observed={measured(states):.9f}',
              f'bound={float(grid_bound(states, a, q)):.9f}')

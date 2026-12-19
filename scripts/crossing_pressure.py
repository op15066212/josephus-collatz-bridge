"""固定全段的旋转相位，用末层加权筛选首次倍率失配。见 docs/CrossingPressure.md。"""
from fractions import Fraction as F
from functools import lru_cache

from scripts.crossing_cone import CAP, EXTERNAL, P, candidates, gap
from scripts.rational_bounds import exp_neg_upper, log_bounds
from scripts.rotation_envelope import B, envelope, phases

LENGTH = 23
LAST = 7
SCALE = 10**9
HEIGHT = 158*10**18
DRIFT = F(1, 10**8)
DIVERSITY = 2940*10**6
BOUND = F(743, 1000)


def arcs(length: int):
    """返回各初相弧的左端相位列、右端相对宽度与零层步数。"""
    points = phases(length+1)
    for cut in points:
        p = [x/cut if x >= cut else B*x/cut for x in points]
        steps = [1 if 2*y == B*x else 2 for x, y in zip(p, p[1:])]
        if any(2*y != x*B**k for x, y, k in zip(p, p[1:], steps)):
            raise ArithmeticError('rotation')
        yield p, B/max(p), steps


@lru_cache(maxsize=8192)
def weight(right: F, h: int, terminal: bool) -> int:
    """单点指数权向上舍入，以十亿分之一为单位。"""
    cost = (1-B**(-h))/right
    return int(SCALE*exp_neg_upper((20 if terminal else 5)*cost))


def arc_sum(p: list[F], width: F, steps: list[int], end: int, *,
            height: int = HEIGHT, drift: F = DRIFT) -> F:
    """一弧及一个末层的加权字数上界；逐项乘整数，最后再消去尺度。"""
    row = [0]*end+[weight(p[-1]*width, end, True)]
    for i in reversed(range(len(steps))):
        # 前一层 h 允许的后继层是从 max(0,h-steps[i]) 起的整个后缀。
        for j in range(len(row)-2, -1, -1):
            row[j] += row[j+1]
        row = [row[max(0, h-steps[i])]*weight(p[i]*width, h, False)
               for h in range(len(row)+steps[i])]
    span = height*p[0]*(width-1/(1+drift)) / 2**(len(steps)+sum(steps)+end)
    total = sum(ways*(1+span*3**h//1) for h, ways in enumerate(row))
    return F(total, SCALE**len(p))


def window_mean(length: int, height: int, drift: F, diversity: int, n_min: int) -> tuple[F, F]:
    """校正倍数 ≤1+drift，Z≤height，每个值至多出现 n/diversity 次。"""
    if not 0 < length < n_min or height < 1 or drift < 0 or diversity < 1:
        raise ValueError('invalid window bounds')
    mass = sum((arc_sum(p, width, steps, end, height=height, drift=drift)
                for p, width, steps in arcs(length) for end in range(LAST+1)), F(0))
    tail = exp_neg_upper(20*(1-B**(-LAST-1))/B)
    return mass, (mass/diversity+tail)/(1-F(length, n_min))


@lru_cache(maxsize=1)
def pressure_certificate() -> tuple[F, F, F]:
    pairs = candidates()
    n0 = P[0]-P[1]
    for pair in pairs:
        n = pair[0]-pair[1]
        if n < n0 or (1+(n-1)//n0)*DIVERSITY > n:
            raise ArithmeticError('multiplicity')
        if CAP*n >= 2*gap(pair)[0]*(HEIGHT-1) or F(n, 2*EXTERNAL+2) > DRIFT/(1+DRIFT):
            raise ArithmeticError('normalization')
    mass, mean = window_mean(LENGTH, HEIGHT, DRIFT, DIVERSITY, n0)
    base = F(197, 100)
    if mean*base**16 >= 1 or 16*log_bounds(base)[0] <= F(54, 5):
        raise ArithmeticError('window pressure')
    loss = F(54, 5)/(5*(LENGTH+4))*(1-F(LENGTH, n0))
    upper = (1+DRIFT)*(envelope(389)+F(388, n0)-loss)
    if upper >= BOUND:
        raise ArithmeticError('mean bound')
    return mass, mean, upper


def excluded() -> list[tuple[int, int]]:
    pressure_certificate()
    return [(k, j) for k, j in candidates() if 2*EXTERNAL*gap((k, j))[0] > BOUND*(k-j)]


if __name__ == '__main__':
    for name, value in zip(('字权和', '平均指数权', '倒数均值'), pressure_certificate()):
        print(name, '<=', F(-(-value*SCALE//1), SCALE))
    print('排除：', excluded())

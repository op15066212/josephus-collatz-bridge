"""逆取样树的整数下界证书。定义、证明和两种时钟见 docs/InverseCover.md。"""
from fractions import Fraction as F

from scripts.rational_bounds import log_bounds
from scripts.record_pressure import LOG2, LOGB
from scripts.winner_windows import thresholds


def transfer(weights: list[int], *, odd_only: bool = False) -> list[int]:
    """模 3^b，各个合法分支分别对未知高位取最小值。"""
    size = len(weights)
    if size < 3 or min(weights) < 0:
        raise ValueError('nonnegative weights on a power of three >= 3 required')
    result = [0]*size if odd_only else [weights[2*y % size] for y in range(size)]
    width, power, factor = size, 1, 1
    low = weights
    while width != 3:
        if width % 3:
            raise ValueError('modulus must be a power of three')
        width //= 3
        power *= 3
        factor *= 2
        low = [min(low[i], low[i+width], low[i+2*width]) for i in range(width)]
        for y in range((power-1)//2, size, power):
            residue = (factor*((2*y+1)//power)-1) % width
            result[y] += low[residue]
    return result


def units(digits: int) -> list[int]:
    if digits < 1:
        raise ValueError('positive precision required')
    return [int(y % 3 != 0) for y in range(3**digits)]


def certify() -> tuple[int, int, int]:
    """返回单位类的最小权、最大权和逐类增长不等式的最小整数余量。"""
    odd = transfer(units(4), odd_only=True)
    for _ in range(8):
        odd = transfer(odd)
    if any(v < 1 for i, v in enumerate(odd) if i % 3):
        raise ArithmeticError('missing odd ancestor')
    w = units(11)
    for _ in range(64):
        w = transfer(w)
    image = transfer(w)
    lower = min(v for i, v in enumerate(w) if i % 3)
    upper = max(w)
    margin = min(10000*image[i]-14903*v for i, v in enumerate(w) if i % 3)
    if 11*lower < upper or lower <= 0 or margin <= 0 or any(w[::3]):
        raise ArithmeticError('insufficient expansion')
    return lower, upper, margin


def suffix_gap(x: int, n: int) -> tuple[F, F]:
    """用初始相位核验固定后缀长度 n，不需要实际走 n 次取样。"""
    if x < 1 or not x % 2 or n < 1:
        raise ValueError('odd positive root and positive length required')
    ratio = F(3*x, thresholds(x)[-1])
    lo, hi = log_bounds(ratio, 64) if ratio > 1 else (F(0), F(0))
    # L(θ+nρ)=ln(ratio)+2nL−n ln 2；向外舍入。
    left = (lo+2*n*LOGB[0]-n*LOG2[1])/LOGB[1]
    right = (hi+2*n*LOGB[1]-n*LOG2[0])/LOGB[0]
    a = left//1+1
    if not 0 < a-right <= a-left < 1/((3*x+1)*LOGB[1]):
        raise ArithmeticError('suffix not certified')
    return a-right, a-left


if __name__ == '__main__':
    print('最小权、最大权、最小余量：', certify())
    for root, length in [(7, 2), (55, 2), (23, 30)]:
        left, right = suffix_gap(root, length)
        print(root, length, '缺口（百万分之一）：', left*10**6//1, right*10**6//1+1)

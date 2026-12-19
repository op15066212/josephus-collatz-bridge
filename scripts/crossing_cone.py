"""首次倍率下穿的必要条件。仅作有理数判定，不扫描或假定存在长反例。"""
from fractions import Fraction as F
from functools import lru_cache

from scripts.rational_bounds import log_bounds
from scripts.rotation_envelope import envelope
from scripts.valley_density import penalized

Pair = tuple[int, int]  # (加速轮数, 奇轮数)
LOCAL = 206178386
EXTERNAL = 28*10**18
P = (10439860591, 6586818670)
R = (630138897, 397573379)
CAP = F(828325, 10**6)
LOCAL_ROWS = (
    ((125743, 79335), (176251, 111202)),
    ((301994, 190537), (16785921, 10590737)),
    ((17087915, 10781274), (85137581, 53715833)),
)
LONG_ROWS = (
    (P, (103768467013, 65470613321)),
    ((217976794617, 137528045312), (1193652440098, 753110839881)),
    ((8573543875303, 5409303924479), (9767196315401, 6162414764360)),
    ((18340740190704, 11571718688839), (83130157078217, 52449289519716)),
    ((683381996816440, 431166034846567), (766512153894657, 483615324366283)),
    ((9115015689657667, 5750934602875680), (9881527843552324, 6234549927241963)),
)


@lru_cache(maxsize=2)
def _logs():
    return log_bounds(F(2), 55), log_bounds(F(3, 2), 55)


def gap(pair: Pair) -> tuple[F, F]:
    """严格夹逼 k ln 2 − j ln 3。"""
    k, j = pair
    if not k >= j >= 1:
        raise ValueError('expected k >= j >= 1')
    (l, h), (d, u) = _logs()
    return (k-j)*l-j*u, (k-j)*h-j*d


def run_gate(upper: Pair, lower: Pair, threshold: int) -> tuple[int, int]:
    """若 x>threshold，返回（含端点的轮数上限，排除失配的奇段数上限）。"""
    p, q = upper
    r, s = lower
    lo, hi = gap(upper)
    if threshold < 1 or p*s-q*r != 1 or lo <= 0 or gap(lower)[1] >= 0:
        raise ValueError('not a certified adjacent pair or invalid threshold')
    runs = int((threshold+1)*lo)
    if runs != int((threshold+1)*hi):
        raise ArithmeticError('insufficient log precision')
    return p+r-1, runs


def combine(a: int, b: int) -> Pair:
    return a*P[0]+b*R[0], a*P[1]+b*R[1]


def candidates() -> list[Pair]:
    """前提 x>EXTERNAL，k<11P₀−R₀；返回外包集合，不判定可实现性。"""
    if R[0]*P[1]-R[1]*P[0] != 1 or not (0 < gap(P)[0] and gap(R)[0] > 10*gap(P)[1]):
        raise ArithmeticError('basis')
    n = P[0]-P[1]
    if not (0 < R[0]-R[1] < n and 11*P[0]-R[0] == LONG_ROWS[0][1][0]+P[0]):
        raise ArithmeticError('range')
    # a<=0 的正轮数点，比 R 的单位偶轮缺口还大；先用粗界排除。
    if 2*EXTERNAL*gap(R)[0] <= R[0]-R[1]:
        raise ArithmeticError('left edge')
    q = F(2*EXTERNAL+2, 2*EXTERNAL+1)
    if q**30*envelope(31)+F(30, n) >= CAP:
        raise ArithmeticError('open window')
    k2, j2 = combine(2, 1)
    if 2*EXTERNAL*gap((k2, j2))[0] <= CAP*(k2-j2):
        raise ArithmeticError('right edge')
    return [combine(a, b) for a in range(1, 11) for b in range((a+1)//2)]


@lru_cache(maxsize=4)
def _score(price: F) -> F:
    return penalized(389, price)[0]


def constraints(pair: Pair) -> tuple[int, int, int]:
    """只对上述候选返回（起点上限，粗奇段下限，合并奇段下限）。"""
    k, j = pair
    n = k-j
    g = gap(pair)[0]
    if n < P[0]-P[1] or g <= 0 or pair not in candidates():
        raise ValueError('outside cone')
    blocks, tail = divmod(n, 389)
    required = 2*EXTERNAL*g*(1-F(388, 2*EXTERNAL+2))
    rough = int((EXTERNAL+1)*g)+1
    best = rough
    for p in (F(23, 100), F(1, 2), F(59, 100)):
        best = max(best, (required-blocks*(_score(p)+p)-tail)//p+1)
    return int(CAP*n/(2*g)), rough, best


if __name__ == '__main__':
    for threshold, rows in ((LOCAL, LOCAL_ROWS), (EXTERNAL, LONG_ROWS)):
        for up, low in rows:
            print('x >', threshold, 'k,r <=', run_gate(up, low, threshold))
    pairs = candidates()
    print('long cone size:', len(pairs))
    for pair in pairs:
        print(pair, constraints(pair))

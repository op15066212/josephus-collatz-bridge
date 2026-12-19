"""首次倍率下穿的有限高度带证书，见 docs/CrossingBands.md。"""
from collections import Counter
from fractions import Fraction as F

from scripts.crossing_cone import CAP, EXTERNAL, P, candidates, gap
from scripts.rotation_envelope import B, envelope, phases


def layer_counts(length: int, cutoff: int) -> list[int]:
    """首末层为零，反向每步最多上升两层。按正内部层数计数，含切点因子。"""
    if length < 1 or cutoff < 1:
        raise ValueError('positive length and cutoff required')
    states = Counter({(0, 0): 1})
    for _ in range(length-1):
        new = Counter()
        for (after, count), ways in states.items():
            for level in range(after+3):
                used = count+(level > 0)
                if used < cutoff:
                    new[level, used] += ways
        states = new
    totals = [0]*cutoff
    for (_, count), ways in states.items():
        totals[count] += ways*(length+1)
    return totals


def band_certificate() -> tuple[F, F]:
    """返回高点比例下界和归一化倒数平均的上界。"""
    pairs = candidates()
    n0 = P[0]-P[1]
    q = F(2*EXTERNAL+2, 2*EXTERNAL+1)
    length, cutoff = 25, 7
    ceiling = max(int(CAP*(k-j)/(2*gap((k, j))[0]))+1 for k, j in pairs)
    if min(k-j for k, j in pairs) < n0 or ceiling >= 2**68:
        raise ArithmeticError('start bound')
    # 对所有 26 项窗，校正后的最低层切点唯一；低点不能落入正层。
    points = sorted(phases(length+1))
    if min(y/x for x, y in zip(points, points[1:]+[B])) <= q**length:
        raise ArithmeticError('phase separation')
    if B**41 * B*q**length >= 2**length:
        raise ArithmeticError('not enough odd steps')
    counts = layer_counts(length, cutoff)
    loss = sum((cutoff-h)*count for h, count in enumerate(counts))
    fraction = F(cutoff*(n0-length)-2*loss, (2*cutoff+length-1)*n0)
    tail = F(388, n0)
    upper = (envelope(389)-F(2, 9)*(fraction-tail))*q**388+tail
    return fraction, upper


def excluded() -> list[tuple[int, int]]:
    _, bound = band_certificate()
    return [(k, j) for k, j in candidates() if 2*EXTERNAL*gap((k, j))[0] > bound*(k-j)]


if __name__ == '__main__':
    high, cap = band_certificate()
    print('counts:', layer_counts(25, 7))
    print('high >=', high, 'mean <', F(1+cap*10**8//1, 10**8))
    print('excluded:', excluded())

"""按局部极小值切段的旋转上界。所有判定均用整数或分数。"""
from fractions import Fraction as F
from math import lcm

from scripts.rotation_envelope import B, phases


def penalized(k: int, price: F) -> tuple[F, int]:
    """k 个记录中，倒数权重减去每段代价的最大松弛值及切点。"""
    if k < 1 or not 0 < price <= F(5, 8):
        raise ValueError('expected k >= 1 and 0 < price <= 5/8')
    pts = phases(k)
    # 把第 j 点平移到 1 后，第 i 个倒数只依赖 i-j。
    ratios = [pts[d] if d >= 0 else B/pts[-d] for d in range(1-k, k)]
    scale = lcm(price.denominator, *(r.numerator for r in ratios))
    weights = [scale//r.numerator*r.denominator for r in ratios]
    fee = 4*scale*price.numerator//price.denominator
    best, cut = 0, 0
    for j in range(k):
        values = [0]
        for i in range(k):
            v = weights[k-1+i-j]
            score = values[i]+4*v
            if i >= 1:
                score = max(score, values[i-1]+6*v)
            if i >= 2:
                score = max(score, values[i-2]+7*v)
            values.append(score-fee)
        if values[-1] > best:
            best, cut = values[-1], j
    return F(best, 4*scale), cut


def lower_ratio(k: int, price: F, height_ratio: F, minimum: int = 100000) -> F:
    """条件：(2M+1)/(su) ≥ height_ratio，M ≥ minimum；返回谷数/取样数的严格下界。"""
    if k < 2 or minimum < 1 or k-1 >= 4*minimum+4 or height_ratio <= 0:
        raise ValueError('invalid window, minimum or height ratio')
    drift = 1-F(k-1, 4*minimum+4)
    log_lower = 2*sum(F(1, j*5**j) for j in range(1, 10, 2))
    score, _ = penalized(k, price)
    return (k*drift*height_ratio*log_lower-score-price)/((k-1)*price)


if __name__ == '__main__':
    for ratio, fee in [(F(3, 2), 59), (F(7, 4), 50), (F(19, 10), 23), (F(2), 23)]:
        lo = lower_ratio(389, F(fee, 100), ratio)
        print(f'height >= {ratio}, fee={fee}/100: valleys/n > {int(lo*1000000)}/1000000')

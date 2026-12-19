"""报三最小禁块的必经小样本证书；不枚举前驱。见 docs/ResetHorizon.md。"""
from fractions import Fraction as F

from scripts.crossing_pressure import window_mean
from scripts.record_pressure import LOG2, LOGB, neg_log_lower, record_ranges
from scripts.rotation_envelope import envelope

LOCAL = 196000000
LENGTH = 9126
STOP = 27767
EXTERNAL = 28*10**18
EXTERNAL_STOP = 3853041921


def simple_bound(stop: int) -> tuple[int, int]:
    """所有长度 < stop 的最小禁块中，单步误差法给出的最大门槛及对应字长。"""
    if stop <= 2:
        raise ValueError('no obstruction length')
    bounds = []
    for k, a, _ in record_ranges(stop):
        if k < 2:
            continue
        lo = k*LOG2[0]-(2*k-a)*LOGB[1]
        hi = k*LOG2[1]-(2*k-a)*LOGB[0]
        if lo <= 0 or k//lo != k//hi:
            raise ArithmeticError(('gap', k))
        bounds.append((k//lo, k))
    return max(bounds)


def certify() -> tuple[F, F]:
    # 排除更短的重复段：正缺口除以长度的最小值取在上纪录。
    if simple_bound(LENGTH)[0] > LOCAL or (LOG2[0]-LOGB[1])*2*LOCAL <= 1:
        raise ArithmeticError('short window')
    k, a, stop = list(record_ranges(LENGTH+1))[-1]
    if (k, a, stop) != (LENGTH, 2651, STOP):
        raise ArithmeticError('record endpoints')
    gap = k*LOG2[0]-(2*k-a)*LOGB[1]
    height, drift, length = 260000000, F(1, 40000), 10
    if 2*height*gap <= k+2 or (1+drift)*(1-F(k, 2*LOCAL)) < 1:
        raise ArithmeticError('normalization')
    _, mean = window_mean(length, height, drift, k, k)
    loss = neg_log_lower(mean)*(1-F(length, k))/(5*(length+4))
    cap = envelope(389)
    upper = (1+drift)*(cap+F(388, k)*(1-cap)-loss)
    required = (2*LOCAL*gap-2)/k
    if not upper < F(779, 1000) < F(781, 1000) < required:
        raise ArithmeticError('overlapping bounds')
    return upper, required


def tail_certificate() -> tuple[int, F]:
    """结合 sample_delay.cpp 核验的界，检查 24 位分类之后的全部候选长度。"""
    gaps = []
    for k, a, _ in record_ranges(STOP):
        if k <= 24:
            continue
        if k < 55:
            raise ArithmeticError('unexpected record')
        gap = k*LOG2[0]-(2*k-a)*LOGB[1]
        h, fee = (28, 229) if k < 7570 else ((35, 98) if k < 8737 else (52, 11))
        cost = F(k+2, 2*800000000) + F(246-h, 2*70000000) + F(fee, 10**6)
        if k < 246-h:
            cost += F(1, 35655)
        if cost >= gap:
            raise ArithmeticError(('tail', k))
        gaps.append((k, gap-cost))
    return min(gaps, key=lambda pair: pair[1])


if __name__ == '__main__':
    print('短窗：', simple_bound(LENGTH))
    upper, required = certify()
    print('倒数平均（百万分之一）：上界', 1+upper*10**6//1, '下界', required*10**6//1)
    print('外部范围所需门槛：', simple_bound(EXTERNAL_STOP))
    k, margin = tail_certificate()
    print('后缀证书：最紧字长', k, '余量下界（万亿分之一）', margin*10**12//1)

"""首降类的终点模数与报三反查容量。推导见 docs/EndpointScarcity.md。"""
from collections import deque
from math import comb

from scripts.local_global_bridge import count_classes, offset_envelopes, target
from scripts.survival_profile import counts


def multiplicity(n: int) -> int:
    """同一个模 3^s 终点对应的倍率类数上界（不声称能达到）。"""
    s, _, _ = target(n)
    power, low, high = deque(offset_envelopes(s, paired=True), maxlen=1).pop()
    span = (high-low)//(64*power)
    k = span.bit_length()
    # 宽度为 span 的整数区间可放进一个 2^k 长的块；前六轮后的高度非零。
    # 前置 111100 后是长 k+6 的存活词，另有平凡界 span+1。
    _, live = counts(k+6)
    return min(span+1, live[k+6])


def capacity(n: int, depth: int | None = None) -> int:
    """有可能命中 D 的类数上界，包含早期项，未截断到实际总类数。"""
    s, _, _ = target(n)
    d = s if depth is None else depth
    if not 1 <= d <= s:
        raise ValueError('depth must be between 1 and s')
    return multiplicity(n) * (2**(d-1)*3**(s-d) + d)


def rotation_floor(n: int) -> int:
    """用旋转下界计算总类数下限，不生成余类表。"""
    _, h, _ = target(n)
    length = h-7
    return (comb(length, n)+length-1)//length


if __name__ == '__main__':
    for n in (8, 10, 20, 21, 23, 24, 28, 60, 96):
        total = count_classes(n)
        cap = capacity(n)
        print(f'N={n} total={total} excluded_at_least={max(0, total-cap)}')

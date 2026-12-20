"""无重复加速轨道的分层倒数和证书。只用整数与有理数，见 docs/SyncClass.md。"""
from fractions import Fraction as Q
from math import comb

from scripts.rational_bounds import log_bounds


# 首列为高度的二进制指数。末两列为奇输入倒数和、同钟起点比的严格上界。
TARGETS = ((27, Q(3097, 1000), Q(281, 100)),
           (29, Q(2826, 1000), Q(257, 100)),
           (64, Q(642, 1000), Q(124, 100)),
           (71, Q(485, 1000), Q(118, 100)),
           (96, Q(183, 1000), Q(107, 100)),
           (128, Q(56, 1000), Q(102, 100)))


def interval_caps(top: int) -> tuple[list[int], list[int]]:
    """长 2^k 的任意整数区间内，去掉 3 的倍数后，全体与奇数的上界。"""
    if top < 2:
        raise ValueError('top must be at least two')
    total, odd = [1, 2, 4], [1, 1, 2]
    image_caps: dict[int, int] = {}
    for k in range(3, top+1):
        # 使用 k-2 轮：同一奇偶词有四个代表，其中至少一个为 3 的倍数。
        n = k-2
        a = b = 0
        for j in range(n+1):
            if j in image_caps:
                limit = image_caps[j]
            else:
                power = 3**j
                limit = 4*power + (power >> j)
                if limit < 1 << k:
                    # 只引用严格较小的块；以后同一 j 可复用。
                    limit = sum(total[r] for r in range(limit.bit_length())
                                if limit >> r & 1)
                    image_caps[j] = limit
            a += min(3*comb(n, j), limit)
            if j:
                b += min(3*comb(n-1, j-1), limit)
        total.append(min(a, 2*total[-1]))
        odd.append(min(b, total[-1], 2*odd[-1]))
    return total, odd


def certify() -> dict[int, Q]:
    """返回各高度上的上界，验证无限余项和指数比较；未作浮点取整。"""
    stop = 510
    q = Q(489, 500)
    if not (3**61 < (2*q)**100 and (Q(5, 4)/q)**100 < Q(3, 2)**61):
        raise ArithmeticError('geometric tail rate failed')
    _, odd = interval_caps(stop-1)
    weight = sum(Q(1, j) for j in range(8, 16))
    tail = 4*q**stop/(1-q)
    bounds = {}
    for s, budget, ratio in TARGETS:
        small = sum(Q(odd[k], 1 << k) for k in range(s-3, stop))
        bounds[s] = weight*small + tail + Q(2, 1 << s)
        if not bounds[s] < budget < 3*log_bounds(ratio, 24)[0]:
            raise ArithmeticError(('bad bound', s))
    return bounds


def shared_caps() -> dict[int, Q]:
    """按奇轮数而非高度分配终点；仅奇起点可跨尺度共用额度。"""
    stop = 510
    total, _ = interval_caps(stop-1)
    # n >= stop 时输入至少 15*2^stop，覆盖于从 2^(stop+3) 开始的整层。
    q = Q(489, 500)
    tail = 4*q**(stop+3)/(1-q)
    weight = sum(Q(1, 3*i) for i in range(5, 10))
    numerators = {29: 0, 64: 0}
    for j in range(1, stop):
        power = 3**j
        width = 3*power + (power >> j)
        capacity = (sum(total[b] for b in range(width.bit_length()) if width >> b & 1)
                    if width.bit_length() <= len(total) else width)
        for s in numerators:
            remaining = capacity
            for n in range(max(j, s-4), stop):
                take = min(remaining, 2*comb(n-1, j-1))
                numerators[s] += take << (stop-n)
                remaining -= take
                if not remaining:
                    break
    return {s: Q(1, 1 << s) + tail + weight*Q(v, 1 << stop)
            for s, v in numerators.items()}


def inverse_costs(depth: int) -> dict[int, int]:
    """模 3^(depth+1) 的单位类，反向取 depth 个奇前驱的最短轮数。"""
    if depth < 0:
        raise ValueError('depth must be nonnegative')
    costs = {1: 0, 2: 0}
    for j in range(1, depth+1):
        modulus = 3**(j+1)
        current = {}
        for y in range(1, modulus):
            if not y % 3:
                continue
            # 2^ell*y 模 9 在前四次中必到 4 或 7；每个块至多需四轮。
            best = 4*j
            z = y
            for ell in range(1, 4*j):
                if ell >= best:
                    break
                z = 2*z % modulus
                if z % 9 in (4, 7):
                    best = min(best, ell + costs[(z-1)//3])
            current[y] = best
        costs = current
    return costs


def residue_rows(stop: int):
    """逐层给出 j>=8 时，各时限 n 以内的可达终点余类数上界。"""
    row = [0]*stop
    for cost in inverse_costs(8).values():
        if cost < stop:
            row[cost] += 1
    for n in range(1, stop):
        row[n] += row[n-1]
    for j in range(8, stop):
        yield j, row
        next_row = [0]
        ceiling = 2*3**(j+1)
        for v in row[:-1]:
            next_row.append(min(ceiling, next_row[-1]+v))
        row = next_row


def residue_caps() -> dict[int, Q]:
    """共用终点后，再按模 3^(j+1) 筛去在时限内不可能到达的余类。"""
    stop = 510
    total, _ = interval_caps(stop-1)
    q = Q(489, 500)
    weight = sum(Q(1, 3*i) for i in range(5, 10))
    numerators = {29: 0, 64: 0}
    for j, row in residue_rows(stop):
        power = 3**j
        extra = power >> j
        width = 3*power + extra
        capacity = (sum(total[b] for b in range(width.bit_length()) if width >> b & 1)
                    if width.bit_length() <= len(total) else width)
        for s in numerators:
            if 30*power + extra <= 1 << s:
                continue
            previous = 0
            for n in range(max(j, s-4), stop):
                prefix = min(capacity, row[n]+extra)
                numerators[s] += (prefix-previous) << (stop-n)
                previous = prefix
                if prefix == capacity:
                    break
    return {s: Q(1, 1 << s) + 4*q**(stop+3)/(1-q) + weight*Q(v, 1 << stop)
            for s, v in numerators.items()}


if __name__ == '__main__':
    for s, bound in residue_caps().items():
        print('余类筛', s, '倒数和上界乘十亿后向下取整', int(bound*10**9))
    for s, bound in shared_caps().items():
        print('共用终点', s, '倒数和上界乘百万后向下取整', (bound*10**6)//1)
    results = certify()
    for s, budget, ratio in TARGETS:
        print('高度指数', s, '倒数和 <', budget, '起点比 <', ratio,
              '倒数和上界乘百万后向下取整', (results[s]*10**6)//1)

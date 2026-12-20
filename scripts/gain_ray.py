"""反查所有不超过给定轮数的竞争来路，见 docs/GainRay.md。"""
from typing import NamedTuple


class Hit(NamedTuple):
    endpoint: int
    rounds: int
    odds: int
    source: int
    rival_rounds: int
    rival_odds: int


def rival(y: int, n: int, j: int, limit: int) -> Hit | None:
    """原路到 y 共 n 轮、j 个奇输入；给出任一严格胜出的来路。"""
    if y < 1 or not 0 <= j <= n or limit < 0:
        raise ValueError('invalid endpoint, counts or horizon')
    target = 3**j
    stack = [(y, 0, 0)]
    while stack:
        v, m, r = stack.pop()
        if (3**r << n) > (target << m):
            return Hit(y, n, j, v, m, r)
        # 余下的每轮增加倍率至多 3/2，包括提前停止的情况。
        if m == limit or (3**(r+limit-m) << n) <= (target << limit):
            continue
        stack.append((2*v, m+1, r))
        if v % 3 == 2:
            stack.append(((2*v-1)//3, m+1, r+1))
    return None


def first_loss(x: int, horizon: int) -> Hit | None:
    """逐时刻检查 1≤n≤horizon、0≤m≤2n；返回最早失败的 n。"""
    if x < 1 or horizon < 0:
        raise ValueError('positive start and nonnegative horizon required')
    y, j = x, 0
    for n in range(1, horizon+1):
        if y % 2:
            j += 1
            y = (3*y+1)//2
        else:
            y //= 2
        hit = rival(y, n, j, 2*n)
        if hit is not None:
            return hit
    return None


def survivors(bound: int, n: int) -> tuple[int, list[int]]:
    """批量核对 1…bound；返回仅按倍率存活的数量与双倍时限通过者。"""
    if bound < 1 or n < 1:
        raise ValueError('positive bound and rounds required')
    # 所有倍率乘同一个 2^(2n)，用整数精确比较。只为目标终点保存最大值。
    candidates: list[tuple[int, int, int]] = []
    for x in range(1, bound+1):
        y, factor = x, 1
        for i in range(1, n+1):
            if y % 2:
                factor *= 3
                y = 3*y+1
            y //= 2
            if factor < (1 << i):
                break
        else:
            candidates.append((x, y, factor << n))
    if not candidates:
        return 0, []
    best = {y: 0 for _, y, _ in candidates}
    for w in range(1, bound+n//3+1):
        v, value = w, 1 << (2*n)
        for i in range(2*n+1):
            if v in best:
                best[v] = max(best[v], value)
            if i == 2*n:
                break
            if v % 2:
                value *= 3
                v = 3*v+1
            v //= 2
            value //= 2
    return len(candidates), [x for x, y, q in candidates if q == best[y]]


if __name__ == '__main__':
    for start in (1, 3, 7, 15, 27, 31, 111, 159):
        print(start, first_loss(start, 12) or '前 12 轮未检出')
    for length in (4, 8, 12, 16, 24, 32, 40):
        before, after = survivors(4096, length)
        print(length, before, len(after), after if length == 40 else '')

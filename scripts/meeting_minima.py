"""从辅助奇数及负整数回程求全局最早相遇，两个时钟分别保留全部并列项。"""
from dataclasses import dataclass

from .meeting_time import minimum_ascent


@dataclass(frozen=True)
class Route:
    seed: int
    length: int
    ascent: int
    target: int

    @property
    def rounds(self) -> int:
        return self.length + self.ascent + self.target

    def steps(self, e: int) -> int:
        return self.rounds + e + self.ascent + self.target

    @property
    def residue(self) -> int:
        mod = 3**self.ascent
        return (-(self.seed+1)*pow(2, -self.length, mod)) % mod

    def source(self, x: int, e: int) -> int | None:
        """只用于已验收路线。小整数还要检查 s<x，不能只核余数。"""
        if e < 1 or x <= 0:
            raise ValueError('需要正指数、正起点')
        u, rem = divmod(x, 3**e)
        if rem or (x+1) % (1 << self.target):
            return None
        base, rem = divmod(self.seed+1+(u << self.length), 3**self.ascent)
        s = (base << self.ascent)-1
        return s if not rem and 0 < s < x else None


def return_time(root: int, halves: int, limit: int) -> int | None:
    """检查负整数首次到 −1 的时间和纯折半次数；不假设负轨道收敛。"""
    if halves < 1 or not 0 < root < 3**halves:
        return None
    y = root-3**halves
    for j in range(1, limit+1):
        if y == -1:
            return None  # 含起点的提前返回
        if y % 2:
            y = (3*y+1)//2
        else:
            y //= 2
            halves -= 1
        if y == -1:
            return j if halves == 0 else None
        if halves <= 0:
            return None
    return None


def minima(e: int, m: int | None = None, *, exact: bool = False) -> tuple[list[Route], list[Route]]:
    """给定整除指数，跨所有 x 取最小。m=None 允许任意正长度上升段。"""
    if e < 1 or (m is not None and m < 1):
        raise ValueError('指数与上升段长度必须为正')
    power = 3**e
    last = 2*e+2  # v=1 绕 e+1 圈的可行见证
    bounds = [(n, minimum_ascent(n, e)) for n in range(power.bit_length(), last+1)]
    first = Route(1, last, bounds[-1][1], 1)
    best_rounds, best_steps = first.rounds, first.steps(e)
    by_rounds: list[Route] = []
    by_steps: list[Route] = []
    for n, b in bounds:
        limit = max(best_rounds-n-b, (best_steps-n-e-2*b)//2)
        if limit < 1:
            break
        if m is not None:
            limit = min(limit, m)
        # 恰好整除时，v≡2 (mod 3) 迫使增长段末尾再折半一次。
        for v in range(1, ((1 << n)-1)//power+1, 1 if exact else 2):
            if exact and ((v+1) % 3 == 0 or (v%2 == 0 and v%12 != 10)):
                continue
            y, odd = v, 0
            for _ in range(n):
                if y % 2:
                    odd += 1
                    y = 3*y+1
                y //= 2
            if not 1 <= odd-e <= limit:
                continue
            j = return_time(y, odd-e, limit)
            if j is None:
                continue
            route = Route(v, n, b, j)
            if route.rounds <= best_rounds:
                if route.rounds < best_rounds:
                    by_rounds.clear()
                best_rounds = route.rounds
                by_rounds.append(route)
            if route.steps(e) <= best_steps:
                if route.steps(e) < best_steps:
                    by_steps.clear()
                best_steps = route.steps(e)
                by_steps.append(route)
    if not by_rounds or not by_steps:
        raise ArithmeticError('未找到保证存在的路线')
    return by_rounds, by_steps


if __name__ == '__main__':
    for e in (19, 20, 53, 67, 70, 100):
        for exact in (False, True):
            r, s = minima(e, exact=exact)
            print(e, '恰好' if exact else '至少', r[0].rounds, s[0].steps(e),
                  [x.seed for x in r], [x.seed for x in s])

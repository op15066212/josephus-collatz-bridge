"""闭路重置字的单列分类。只检查组合约束，不断言整数闭路存在。"""
from collections.abc import Iterator
from itertools import product
from math import comb, gcd


def validate(u: int, a: int, t: int) -> None:
    if not (t >= 1 and 0 < a < u and gcd(a, u) == 1):
        raise ValueError('expected t >= 1 and a reduced slope in (0,1)')


def count_by_excess(u: int, a: int, t: int) -> dict[int, int]:
    """固定起点，按长 u 超额窗数分类。不对旋转取商。"""
    validate(u, a, t)
    return {0: u, **{h: 2*u*comb(t, 2*h) for h in range(1, t//2+1)}}


def candidates(u: int, a: int, t: int) -> Iterator[tuple[int, ...]]:
    """枚举全部允许字。输出个数指数增长；求数量应直接用 count_by_excess。"""
    validate(u, a, t)
    n = u*t
    for p in range(u):
        # 将最低层归零，首项模 u 的余数是 p。全选上端会丢失最低层。
        base = [(p-i*a) % u for i in range(n)]
        first = base.index(0)
        for choices in product((0, 1), repeat=t):
            if all(choices):
                continue
            base[first::u] = [b*u for b in choices]
            yield tuple((a+base[(i+1) % n]-base[i])//u for i in range(n))


def _levels(word: tuple[int, ...], u: int, a: int) -> list[int]:
    if u < 2 or len(word) % u or any(b not in (0, 1) for b in word):
        raise ValueError('expected full binary blocks')
    validate(u, a, len(word)//u)
    levels = [0]
    for bit in word:
        levels.append(levels[-1]+u*bit-a)
    if levels.pop() != 0:
        raise ValueError('wrong weight')
    return levels


def model_phases(word: tuple[int, ...], u: int, a: int) -> tuple[list[int], int]:
    """返回抽象相位的分子列和公分母。偏离均匀漂移至多 1/(u*2**(3*u+2))。"""
    levels = _levels(word, u, a)
    if max(levels)-min(levels) > u:
        raise ValueError('not a permitted word')
    peak = max(levels)
    scale = 1 << (3*u+2)
    # 只把正好落到 1 的相位向内挪一格。
    return [min((peak-z)*scale, u*scale-1) for z in levels], u*scale


def split_positions(word: tuple[int, ...], u: int, a: int) -> tuple[int, ...] | None:
    """返回所有超额 u 窗的起点。输入不满足全窗下界时返回 None。"""
    levels = _levels(word, u, a)
    if max(levels)-min(levels) > u:
        return None
    return tuple(i for i, z in enumerate(levels) if levels[(i+u) % len(word)] > z)


def shift_bound(u: int, odd: int, t: int, minimum: int) -> tuple[int, int]:
    """假设最小周期有 tu 次取样和 t*odd 个奇轮，返回非均值窗数及涉及的列数下界。"""
    if u < 1 or odd < 1 or t < 2 or minimum < u:
        raise ValueError('expected u, odd >= 1, t >= 2 and minimum >= u')
    top, bottom = 2**(u+odd), 3**odd
    if top <= bottom:
        raise ValueError('noncontracting multiplier')
    cost = (u-1).bit_length()+3
    numerator = (2*minimum+1)*t*2*(top-bottom)
    denominator = cost*(top+bottom)
    bad = max(2, numerator//denominator+1)
    return bad, (bad+t-1)//t


if __name__ == '__main__':
    for u, a, t in [(3, 1, 2), (3, 1, 3), (24, 7, 2), (179, 52, 3), (46408, 13481, 2)]:
        hist = count_by_excess(u, a, t)
        print(f'{u=} {a=} {t=} n={u*t} count={sum(hist.values())} excess={hist}')
    for u, a, s, t in [(24, 7, 55, 2), (179, 52, 568, 3),
                       (9126, 2651, 27767, 3), (46408, 13481, 111457, 2)]:
        minimum = (3*u*s+3)//4
        bad, cols = shift_bound(u, 2*u-a, t, minimum)
        print(f'{u=} {t=} {minimum=} {bad=} {cols=} index_columns>={cols-1}')

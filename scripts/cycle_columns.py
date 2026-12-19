"""闭路重置字的单列分类。检查组合及高度约束，不断言整数闭路存在。"""
from collections.abc import Iterator
from fractions import Fraction
from itertools import product
from math import comb, gcd

if __package__:
    from .rotation_envelope import envelope, joint_cost
else:
    from rotation_envelope import envelope, joint_cost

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


def _mean_mass(u: int, odd: int, minimum: int) -> Fraction:
    """归一化整圈平均权重的严格下界。"""
    if u < 1 or odd < 1 or minimum < u:
        raise ValueError('expected u, odd >= 1 and minimum >= u')
    top, bottom = 2**(u+odd), 3**odd
    if top <= bottom:
        raise ValueError('noncontracting multiplier')
    return Fraction((2*minimum+1)*2*(top-bottom), u*(top+bottom))


def shift_bound(u: int, odd: int, t: int, minimum: int, *, joint: bool = False) -> tuple[int, int]:
    """返回非均值窗数及列数下界。joint=True 合并整除、末点高度和旋转包络。"""
    if t < 2:
        raise ValueError('expected t >= 2')
    mass = _mean_mass(u, odd, minimum)*u*t
    cost = joint_cost(u, minimum)[0] if joint else (u-1).bit_length()+3
    bad = max(2, mass//cost+1)
    return bad, (bad+t-1)//t


def excluded_by_envelope(u: int, odd: int, minimum: int, length: int = 31) -> bool:
    """整圈旋转包络能否排除此参数？False 不保证存在。整圈倍数在平均中约掉。"""
    mean = _mean_mass(u, odd, minimum)
    q = Fraction(2*minimum+2, 2*minimum+1)
    return mean >= envelope(length)*q**(length-1)


if __name__ == '__main__':
    for u, a, t in [(3, 1, 2), (3, 1, 3), (24, 7, 2), (179, 52, 3), (46408, 13481, 2)]:
        hist = count_by_excess(u, a, t)
        print(f'{u=} {a=} {t=} n={u*t} count={sum(hist.values())} excess={hist}')
    for u, a, s, t in [(24, 7, 55, 2), (179, 52, 568, 3),
                       (9126, 2651, 27767, 3), (46408, 13481, 111457, 2)]:
        for minimum in ((3*u*s+3)//4, u*s//2):
            odd = 2*u-a
            old, _ = shift_bound(u, odd, t, minimum)
            bad, cols = shift_bound(u, odd, t, minimum, joint=True)
            excluded = excluded_by_envelope(u, odd, minimum)
            print(f'{u=} {t=} {minimum=} {excluded=} {old=} {bad=} index_columns>={cols-1}')

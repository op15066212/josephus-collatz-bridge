"""按固定斜率统计重置字，反查最小禁块的全部正整数起点。"""
from bisect import bisect_right
from collections import Counter
from collections.abc import Iterator

from scripts.winner_windows import advance, thresholds


def floors(k: int) -> list[int]:
    """精确计算 floor(jρ)，不使用浮点对数。"""
    if k < 0:
        raise ValueError('negative length')
    values = [0]
    for j in range(1, k+1):
        a = values[-1]+1
        values.append(a if 3**(2*j-a) > 2**(3*j-a) else a-1)
    return values


def block_counts(bits: list[int], k: int) -> tuple[list[int], list[int], list[int], int]:
    """返回切点下标、各区间真次数、带符号次数、非旋转窗数；所有窗口可重叠。"""
    if not 1 <= k <= len(bits) or any(b not in (0, 1) for b in bits):
        raise ValueError('expected a binary word and a valid block length')
    f = floors(k)
    order = [0]
    for i in range(1, k+1):
        # j<i 时，{jρ}>{iρ} 当且仅当 j 与 i-j 相加发生进位。
        rank = sum(f[j]+f[i-j] < f[i] for j in range(1, i))
        order.insert(1+rank, i)
    prefix = [0]
    for b in bits:
        prefix.append(prefix[-1]+b)
    actual, signed = [0]*(k+1), [0]*(k+1)
    bad = 0
    for i in range(len(bits)-k+1):
        levels = [1]+[prefix[i+j]-prefix[i]-f[j] for j in order[1:]]+[0]
        jumps = [a-b for a, b in zip(levels, levels[1:])]
        if min(jumps) < 0:
            bad += 1
        else:
            actual[jumps.index(1)] += 1
        for j, value in enumerate(jumps):
            signed[j] += value
    return order, actual, signed, bad


def obstruction(k: int) -> tuple[tuple[int, ...], int] | None:
    """若 k 是上纪录且至少为 2，返回唯一候选字和必经上限。"""
    f = floors(k)
    if k < 2 or any(f[j]+f[k-j] != f[k] for j in range(1, k)):
        return None
    word = (1,) + tuple(f[j]-f[j-1] for j in range(2, k)) + (1,)
    a = f[k]+1
    n, d = 2**(3*k-a), 3**(2*k-a)
    return word, (k*n-1)//(n-d)


def predecessors(y: int) -> Iterator[int]:
    """一次取样的全部正前驱，含零个奇轮。"""
    if y <= 0:
        raise ValueError('positive sample required')
    z = 2*y+1
    yield z-1
    while z % 3 == 0:
        z = z//3*2
        yield z-1


def witnesses(k: int) -> Iterator[tuple[int, int]]:
    """逐个给出（起点，k 步终点）。只按首次进入小区间的位置分组。"""
    case = obstruction(k)
    if case is None:
        return
    word, cap = case
    ds = thresholds(cap*2**(k-1))

    def bit(y: int) -> int:
        while ds[-1] <= 2*y:
            ds.append((3*ds[-1]+1)//2)
        return int(8*y < 3*ds[bisect_right(ds, 2*y)])

    for z in range(1, cap+1):
        # 前驱至多 2z；若 2z ≤ cap，就只能首次出现在位置 0。
        for j in range(1 if 2*z <= cap else k):
            if j and bit(z) != word[j-1]:
                continue
            y = z
            for b in word[j:]:
                y, _ = advance(y)
                if bit(y) != b:
                    break
            else:
                stack = [(z, j)]
                while stack:
                    v, pos = stack.pop()
                    if pos == 0:
                        yield v, y
                    elif bit(v) == word[pos-1]:
                        stack.extend((x, pos-1) for x in predecessors(v) if x > cap)


if __name__ == '__main__':
    for length in range(2, 25):
        case = obstruction(length)
        if case is None:
            continue
        pairs = list(witnesses(length))
        starts = {x for x, _ in pairs}
        if len(starts) != len(pairs):
            raise ArithmeticError('duplicate start')
        print(length, 'cap', case[1], 'starts', len(starts), 'max', max(starts, default=0),
              'ends', sorted(Counter(y for _, y in pairs).items()))

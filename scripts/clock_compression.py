"""变动门槛的同步压缩：只用整数检查首穿分组、时钟和小区间标签。"""
from dataclasses import dataclass


def clock(k: int) -> int:
    """宽 2^k 的完整区间使用 k*ceil(log2(k+1)) 个加速步。"""
    if k < 0:
        raise ValueError('negative scale')
    return k*k.bit_length()


def barrier(k: int, level: int) -> int:
    """从归纳第 level 层向第 level+1 层移动时的整数门槛。"""
    if k < 0 or level < 0:
        raise ValueError('negative scale or level')
    den = 12 << level
    return 16 + (k+den-1)//den


def child_scale(k: int, j: int, height: int) -> int:
    if not 1 <= j <= k:
        raise ValueError('time outside window')
    t = min(j, k-j)+1
    return k-height-((t*t).bit_length()-1)+2


@dataclass(frozen=True)
class Partition:
    survivors: int
    hits: dict[tuple[int, int], int]


def partition(k: int, height: int) -> Partition:
    """键是首穿时钟与奇轮数，值为完整块中起点数，含全部后缀。"""
    if k < 0 or height < 1:
        raise ValueError('invalid window')
    live = [1]
    hits = {}
    power = 1
    minimum = 0
    for j in range(1, k+1):
        t = min(j, k-j)+1
        threshold = (t*t) << height
        # 上一步的最小存活权重以下不可能再有活词，门槛回落也不能复活。
        first = minimum
        while power*threshold <= (1 << j):
            power *= 3
            minimum += 1
        row = [x+y for x, y in zip([0]+live, live+[0])]
        for odd in range(first, minimum):
            if row[odd]:
                hits[j, odd] = row[odd] << (k-j)
            row[odd] = 0
        if minimum-first > 2:
            raise ArithmeticError(('too many weights', j))
        live = row
    survivors = sum(live)
    if survivors + sum(hits.values()) != 1 << k:
        raise ArithmeticError('partition failed')
    return Partition(survivors, hits)


def labels(start: int, size: int, steps: int) -> dict[tuple[int, int], int]:
    """同一 (终点, 奇轮数) 保留最小起点；只在可枚举的区间使用。"""
    if start < 1 or size < 1 or steps < 0:
        raise ValueError('invalid interval or time')
    leaders = {}
    for x in range(start, start+size):
        y, odd = x, 0
        for _ in range(steps):
            if y % 2:
                odd += 1
                y = 3*y+1
            y //= 2
        leaders.setdefault((y, odd), x)
    return leaders


if __name__ == '__main__':
    for k in (128, 256, 512, 1024):
        for level in (0, k.bit_length()-1):
            height = barrier(k, level)
            cut = partition(k, height)
            print(k, level, height, len(cut.hits), cut.survivors.bit_length(), clock(k))
    for k in (6, 8, 10, 12):
        print('labels', k, len(labels(1 << k, 1 << k, clock(k))))

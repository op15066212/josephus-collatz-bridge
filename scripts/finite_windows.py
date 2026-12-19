"""报三奇偶窗与近似平方的同余窗。定义及适用范围见 docs/FiniteWindows.md。"""
from math import comb


def feasible(word: str) -> bool:
    """是否存在一段实轨道，其两倍小数部分全在 [0,1)，取整奇偶为 word。"""
    if any(bit not in '01' for bit in word):
        raise ValueError('not a binary word')
    num, den = 0, 1
    for bit in reversed(word):
        num = 2*(num + int(bit)*den)
        den *= 3
        if num >= den:
            return False
    return True


def extremal(n: int) -> tuple[int, int]:
    """长度 n 的可行词中最多的 1 数目，以及取得该值的词数。"""
    if n < 0:
        raise ValueError('negative length')
    if n < 3:
        return int(n > 0), max(1, n)
    m, r = divmod(n, 3)
    return m+1, (1, m+2, m+2+comb(m+2, 2)+max(0, m-4))[r]


def extreme_seed(m: int) -> int:
    """长度 3m 唯一极值词的报三递推起点，取模 8^m 最小非负代表。"""
    if m < 1:
        raise ValueError('positive m required')
    modulus = 8**m
    return (28*(modulus//8)-9)*pow(19, -1, modulus) % modulus


def first_integer(numerator: int, denominator: int, limit: int) -> int | None:
    """近似平方 x↦x⌈x⌉，到 limit 步为止首次成为整数的时间。"""
    if denominator < 2 or numerator <= denominator or limit < 0:
        raise ValueError('require N>d>=2 and a nonnegative limit')
    modulus = denominator**(limit+1)
    residue = numerator % modulus
    for step in range(limit+1):
        if not residue % denominator:
            return step
        if step < limit:
            ceiling = (residue+denominator-1)//denominator
            modulus //= denominator
            residue = residue*ceiling % modulus
    return None


def record(d: int, upper: int, limit: int) -> tuple[int, int]:
    """完整核对 d<N≤upper，返回最长等待与最小见证；未决时拒报。"""
    if upper <= d:
        raise ValueError('empty range')
    best = -1
    witness = 0
    for n in range(d+1, upper+1):
        steps = first_integer(n, d, limit)
        if steps is None:
            raise ArithmeticError(('unresolved', n, d, limit))
        if steps > best:
            best, witness = steps, n
    return best, witness


if __name__ == '__main__':
    for n in (3, 6, 9, 12, 15, 17, 20, 30):
        print(f'length={n} max,count={extremal(n)}')
    for d in (3, 5, 7, 11):
        print(f'd={d} max,witness={record(d, 100000, 192)}')

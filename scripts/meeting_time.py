"""三指数 e=100：核验最早相遇的三个有界辅助表。"""
from typing import NamedTuple

POWER = 3**100
MODULUS = 3**27
RESIDUE = 2525060843767
WITNESS = 13255


class Row(NamedTuple):
    seed: int
    odds: int
    end: int


def table(n: int) -> list[Row]:
    if n not in (172, 173, 174):
        raise ValueError('只对证书声明的三个深度枚举')
    rows = []
    for seed in range(1, ((1 << n)-1)//POWER+1, 2):
        v = seed
        odds = 0
        for _ in range(n):
            if v % 2:
                odds += 1
                v = 3*v+1
            v //= 2
        rows.append(Row(seed, odds, v))
    return rows


def minimum_ascent(n: int, e: int = 100) -> int:
    if n < 0 or e < 1:
        raise ValueError('轮数非负，指数为正')
    b = 0
    while 3**(e+b) <= 1 << (n+b):
        b += 1
    return b


def earliest_source(x: int) -> int | None:
    """返回在第 202 轮命中的较小来源；None 不排除更晚命中。"""
    if x <= 0 or x % 2 == 0 or x % POWER:
        raise ValueError('需为 3^100 的正奇倍数')
    u = x//POWER
    if u % MODULUS != RESIDUE:
        return None
    return (((WITNESS+1+(u << 174))//MODULUS) << 27)-1


def certify() -> None:
    for n, size in ((172, 5808), (173, 11615), (174, 23231)):
        rows = table(n)
        if len(rows) != size:
            raise ArithmeticError(('范围', n, len(rows)))
        if n == 172:
            result = max(row.odds for row in rows)
            expected = 100
        elif n == 173:
            result = [row for row in rows if row.odds >= 101]
            expected = [(13255, 101, 2), (17647, 102, 8), (17673, 102, 8)]
        else:
            result = [row.seed for row in rows if (row.odds, row.end) == (101, 1)]
            expected = [WITNESS]
        if result != expected:
            raise ArithmeticError((n, result))
        print(n, size, result)
    if (minimum_ascent(173), minimum_ascent(174)) != (25, 27):
        raise ArithmeticError('增长门槛不符')
    if (WITNESS+1+(RESIDUE << 174)) % MODULUS or 3**127-2**201 <= (WITNESS+1)*2**27:
        raise ArithmeticError('取等构造不符')


if __name__ == '__main__':
    certify()

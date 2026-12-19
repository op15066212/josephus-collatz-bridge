"""谷底密度交叉检查：从末尾起算，不用三项截断或共享的相位生成器。"""
from fractions import Fraction as F
from math import lcm

from scripts.valley_density import penalized


def full_scores(k: int, prices: tuple[int, ...]) -> list[F]:
    weights = []
    for d in range(1-k, k):
        y = F(2)**d
        while y > 1:
            y *= F(2, 3)
        while y <= F(2, 3):
            y *= F(3, 2)
        weights.append(y)
    scale = lcm(100, *(p.denominator for p in weights))
    nums = [int(x*scale) for x in weights]
    # 长 h 块权重为 2−2^(1−h)；以 scale*2^k 为公共分母。
    factors = [2**(k+1)-2**(k+1-h) for h in range(1, k+1)]
    fees = [(p*scale//100) << k for p in prices]
    peaks = [0]*len(prices)
    for cut in range(k):
        start = k-1-cut
        tables = [[0]*(k+1) for _ in prices]
        for i in range(k-1, -1, -1):
            rewards = [nums[start+j]*factors[j-i] for j in range(i, k)]
            for table, fee in zip(tables, fees):
                table[i] = max(a+b for a, b in zip(rewards, table[i+1:]))-fee
        peaks = [max(top, row[0]) for top, row in zip(peaks, tables)]
    return [F(p, scale << k) for p in peaks]


if __name__ == '__main__':
    prices = (59, 50, 23)
    for p, value in zip(prices, full_scores(389, prices)):
        if value != penalized(389, F(p, 100))[0]:
            raise ArithmeticError(f'price={p}/100')
        print(f'price={p}/100 OK')

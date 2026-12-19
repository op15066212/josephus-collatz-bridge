"""从终点计数预测完整二进制块的分裂树规模。证明见 docs/SurvivalProfile.md。"""
from math import comb, exp, log, pi, sqrt


def counts(depth: int, multiplier: int = 3) -> tuple[list[int], list[int]]:
    """稀少方向的倍率词数：3 取不下穿；奇数 a≥5 取不上穿。"""
    if depth < 0 or multiplier < 3 or multiplier % 2 == 0:
        raise ValueError('expected nonnegative depth and odd multiplier >= 3')
    terminal, live = [1], [1]
    threshold, power, upper = 0, 1, 1
    for n in range(1, depth+1):
        raised = power < 1 << n
        if raised:
            threshold += 1
            power *= multiplier
        # 先算上尾，再根据漂移方向选取稀少的一侧。非空词的倍率不会等于 1。
        edge = comb(n-1, threshold-1)
        upper = 2*upper + (-edge if raised else edge)
        terminal.append(upper if multiplier == 3 else (1 << n) - upper)
        value = sum(terminal[k]*live[n-k] for k in range(1, n+1))
        quotient, remainder = divmod(value, n)
        if remainder:
            raise ArithmeticError(('nonintegral', n, remainder))
        live.append(quotient)
    return terminal, live


def tree_size(depth: int) -> tuple[int, int]:
    """2^depth 个起点：返回提前终止叶数和需要单独续走的叶数。"""
    _, live = counts(depth)
    return 1 + sum(live[:-1]) - live[-1], live[-1]


def profile(live: list[int], n: int, terms: int, multiplier: int = 3) -> tuple[float, float]:
    """归一化量和相位截断；浮点只作图示，live 应取自同一 multiplier。"""
    if not 0 < terms <= n < len(live) or multiplier < 3 or multiplier % 2 == 0:
        raise ValueError('invalid observation, truncation or multiplier')
    p = log(2)/log(multiplier)
    if multiplier > 3:
        p = 1-p
    log_growth = -p*log(p) - (1-p)*log(1-p)
    rho = (1-p)/p
    c = 1/((1-rho)*sqrt(2*pi*p*(1-p)))
    value = n**1.5 * exp(log(live[n]) - n*log_growth)
    partial = sum(exp(log(live[m]) - m*log_growth) * c * rho**(1-((n-m)*p % 1))
                  for m in range(terms))
    return value, partial


if __name__ == '__main__':
    _, table = counts(1054)
    for k in (4, 8, 16, 20, 27, 28):
        grouped, single = tree_size(k)
        print(f'k={k}: grouped={grouped} singleton={single} leaves={grouped+single}')
    for k in (84, 317, 1054):
        value, partial = profile(table, k, k)
        print(f'k={k}: scaled={value:.6f} partial={partial:.6f}')

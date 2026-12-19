"""从终点计数预测完整二进制块的分裂树规模。证明见 docs/SurvivalProfile.md。"""
from math import comb, exp, log, pi, sqrt


def counts(depth: int) -> tuple[list[int], list[int]]:
    """返回只看终点与检查所有非空前缀的正高度词数，0 层均记 1。"""
    if depth < 0:
        raise ValueError('negative depth')
    terminal, live = [1], [1]
    threshold, power = 0, 1
    for n in range(1, depth+1):
        raised = power < 1 << n
        if raised:
            threshold += 1
            power *= 3
        # 末位为 0 或 1，各是一行缩短一位的二项尾和，只差一个边界项。
        edge = comb(n-1, threshold-1)
        terminal.append(2*terminal[-1] + (-edge if raised else edge))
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


def profile(live: list[int], n: int, terms: int) -> tuple[float, float]:
    """返回归一化量和相位函数截断值；浮点只作图示，不用于证书。"""
    if not 0 < terms <= n < len(live):
        raise ValueError('invalid observation or truncation')
    p = log(2)/log(3)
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

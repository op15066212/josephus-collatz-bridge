"""较小前驱的自然密度：短逆词取并，余词按首次倍率越界计上界。"""
from fractions import Fraction


def sieve(depth: int) -> tuple[bytearray, list[int]]:
    """返回模 3^r 的命中指示表，以及仍可能新增命中的各奇数步数词数。"""
    if not 1 <= depth <= 22:
        raise ValueError('枚举深度须在 1…22')
    powers = [1]
    while powers[-1] < 1 << depth:
        powers.append(3*powers[-1])
    size = powers[-1]
    hit = bytearray(size)

    def mark(n: int, b: int, d: int) -> None:
        # 逆向当前值为 (2^n x - b)/d。b 必须保留高位。
        if d > 1 << n:
            residue = b*pow(2, -n, d) % d
            hit[residue::d] = bytes([1])*(size//d)
        elif d*3**(depth-n) > 1 << depth:
            mark(n+1, 2*b, d)
            mark(n+1, 2*b+d, 3*d)

    mark(0, 0, 1)
    # 至少存在一个高位补全未命中，才保留这个低位类。
    free = [bytearray(1-v for v in hit)]
    for width in reversed(powers[:-1]):
        row = free[-1]
        free.append(bytearray(a|b|c for a, b, c in
                              zip(row[:width], row[width:2*width], row[2*width:])))
    free.reverse()
    front = [0]*len(powers)

    def visit(n: int, b: int, r: int) -> None:
        d = powers[r]
        if d > 1 << n or not free[r][b*pow(2, -n, d) % d]:
            return
        if n == depth:
            front[r] += 1
        else:
            visit(n+1, 2*b, r)
            visit(n+1, 2*b+d, r+1)

    visit(0, 0, 0)
    return hit, front


def bounds(depth: int = 22, horizon: int = 260) -> tuple[Fraction, Fraction]:
    """上下界均为有理数；horizon 之后的无限尾项也计入上界。"""
    if horizon < depth:
        raise ValueError('尾界时钟不得早于枚举深度')
    hit, front = sieve(depth)
    lower = Fraction(sum(hit), len(hit))
    upper = lower
    for n in range(depth+1, horizon+1):
        new = front.copy() + [0]  # 偶前驱
        for r, count in enumerate(front):
            if not count:
                continue
            d = 3**(r+1)
            if d > 1 << n:
                upper += Fraction(count, d)
            else:
                new[r+1] += count
        front = new
    upper += Fraction(sum(c*3**r for r, c in enumerate(front)), 4**horizon)
    return lower, upper


if __name__ == '__main__':
    lo, hi = bounds()
    print('22 层并集：', lo)
    print('自然密度上下界（十亿分之一，向外取整）：', lo*10**9//1, -(-hi*10**9//1))

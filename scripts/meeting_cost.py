"""核验首遇奇轮上升段时的辅助根；按路径计数，不假设考拉兹猜想。"""
from collections.abc import Iterator
from typing import NamedTuple


class Certificate(NamedTuple):
    paths: int
    checked: int
    longest: int
    peak: int


def roots(j: int) -> Iterator[int]:
    """首次相遇排除首个奇逆步，其余合法分支全部保留。"""
    if not 1 <= j <= 40:
        raise ValueError('证书只枚举 1…40')
    denominator = 1 << j
    layer = [2*(3**j-denominator)]
    for _ in range(1, j):
        following = []
        for b in layer:
            following.append(2*b)
            odd, rem = divmod(2*b-denominator, 3)
            if rem == 0:
                following.append(odd)
        layer = following
    for b in layer:
        a, rem = divmod(b, denominator)
        if a < 1 or rem:
            raise ArithmeticError((j, b))
        yield a


def certify(depth: int = 40, budget: int = 600) -> Certificate:
    if not 1 <= depth <= 40 or budget < 0:
        raise ValueError('无效的深度或轮数')
    paths = checked = longest = peak = 0
    for j in range(1, depth+1):
        for a in roots(j):
            paths += 1
            if a % 3 == 0:
                continue  # 该真实节点也被 3 整除，只能再加倍
            checked += 1
            v = a
            for n in range(budget+1):
                if v > peak:
                    peak = v
                if v == 1:
                    longest = max(longest, n)
                    break
                if n != budget:
                    v = (3*v+1)//2 if v%2 else v//2
            else:
                raise ArithmeticError(('未在预算内到 1', j, a, budget))
    return Certificate(paths, checked, longest, peak)


if __name__ == '__main__':
    print(certify())

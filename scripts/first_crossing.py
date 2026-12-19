"""按起点余类分组核查首次倍率下穿，见 docs/CrossingTree.md。"""
from dataclasses import dataclass

from scripts.local_global_bridge import sharp_bound


@dataclass(frozen=True)
class Report:
    covered: int
    longest: int
    witness: int
    grouped_leaves: int
    singleton_scans: int


def scan(limit: int, horizon: int) -> Report:
    """检查 [2, limit]；拒绝未决叶子，不把超时当作下降。"""
    if limit < 2 or horizon < 1:
        raise ValueError('invalid scan range')
    # (x + d*t, y + p*t) 分别是该类的起点与当前值；d=2^i, p=3^j。
    stack = [(2, 2, 1, 1)]
    covered = top = witness = leaves = single = 0
    while stack:
        x, y, p, d = stack.pop()
        if x + d > limit:
            # 在查验区间仅余一个代表。继续累积实际倍率，不能把时钟清零。
            single += 1
            while p >= d:
                if d.bit_length() > horizon:
                    raise ArithmeticError(('unresolved', x, horizon))
                if y % 2:
                    y = 3*y + 1
                    p *= 3
                y //= 2
                d *= 2
            if y >= x:
                raise ArithmeticError(('mismatch', x, y, d.bit_length()-1))
            covered += 1
            if d > top:
                top, witness = d, x
            continue
        if d.bit_length() > horizon:
            raise ArithmeticError(('unresolved', x, horizon))
        for r, z in ((x, y), (x+d, y+p)):
            u = p
            if z % 2:
                u *= 3
                z = 3*z + 1
            z //= 2
            if u < 2*d:
                if z >= r:
                    raise ArithmeticError(('mismatch', r, z, d.bit_length()))
                covered += (limit-r)//(2*d) + 1
                leaves += 1
                if 2*d > top:
                    top, witness = 2*d, r
            else:
                stack.append((r, z, u, 2*d))
    if covered != limit-1:
        raise ArithmeticError(('coverage', covered, limit))
    return Report(covered, top.bit_length()-1, witness, leaves, single)


def certify(s: int) -> tuple[int, int, Report]:
    """s 为奇轮上限；到 h(s+1)-1 轮不会出现更多奇轮的首次下穿。"""
    if s < 3:
        raise ValueError('use s >= 3')
    limit = sharp_bound(s)
    horizon = (3**(s+1)).bit_length()-1
    return horizon, limit, scan(limit, horizon)


if __name__ == '__main__':
    print(certify(47467))

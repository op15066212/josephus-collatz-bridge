"""独立复算：固定 16 位分组，轮末从奇轮计数恢复倍率，不调用图册或分裂树。"""


def verify(s: int, width: int) -> tuple[int, int, int, int, int]:
    if s < 3 or width < 1:
        raise ValueError('invalid range')
    # 用 2 的幂逐项夹住 3 的幂。以 2^i 为单位追踪加法项上包络。
    cap = 0
    two = three = 1
    offset = 0
    for j in range(1, s+1):
        offset = 3*offset + two
        three *= 3
        while 2*two < three:
            two *= 2
        cap = max(cap, offset // (2*two-three))
    while 2*two < 3*three:
        two *= 2
    horizon = two.bit_length()-1
    if width > horizon:
        raise ValueError('width exceeds horizon')
    period = 2**width
    checked = longest = tails = 0
    powers = [3**j for j in range(512)]
    for r in range(2, min(cap+1, period+2)):
        y = r
        odds = 0
        for i in range(1, width+1):
            if y % 2:
                odds += 1
                y = 3*y+1
            y //= 2
            if 3**odds < 2**i:
                if y >= r:
                    raise ArithmeticError((r, i))
                longest = max(longest, i)
                checked += (cap-r)//period + 1
                break
        else:
            # 未提前下降的每个成员重新独立走后缀。
            for t, x in enumerate(range(r, cap+1, period)):
                z, count = y + (3**odds)*t, odds
                tails += 1
                for i in range(width+1, horizon+1):
                    if z % 2:
                        count += 1
                        z = 3*z+1
                    z //= 2
                    while count >= len(powers):
                        powers.append(powers[-1]*3)
                    if powers[count].bit_length() <= i:
                        if z >= x:
                            raise ArithmeticError((x, i))
                        longest = max(longest, i)
                        checked += 1
                        break
                else:
                    raise ArithmeticError(('unresolved', x, horizon))
    if checked != cap-1:
        raise ArithmeticError(('coverage', checked, cap))
    return horizon, cap, checked, longest, tails


if __name__ == '__main__':
    print(verify(47467, 16))

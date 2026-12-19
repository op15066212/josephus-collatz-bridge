"""在同一奇偶词上比较倍率与真实轨道；不把密度结论当作逐点结论。"""
from scripts.survival_profile import counts, profile


def compare(start: int, depth: int, multiplier: int) -> tuple[bool, bool]:
    """返回 (倍率存活, 实际存活)，3 看未降，5 及以上奇数看未升。"""
    if start < 1 or depth < 0 or multiplier < 3 or multiplier % 2 == 0:
        raise ValueError('invalid start, depth or multiplier')
    y, power = start, 1
    word = actual = True
    for i in range(1, depth+1):
        if y % 2:
            y = multiplier*y+1
            power *= multiplier
        y //= 2
        if multiplier == 3:
            word &= power > 1 << i
            actual &= y >= start
        else:
            word &= power < 1 << i
            actual &= y <= start
        if not (word or actual):
            break
    return word, actual


def block(depth: int, multiplier: int, first: int = 2, stride: int = 1) -> tuple[int, list[int]]:
    """实走一个完整块。只适合小深度；同时检查误差方向。"""
    if first < 1 or stride < 1 or stride % 2 == 0:
        raise ValueError('expected positive first and positive odd stride')
    predicted = counts(depth, multiplier)[1][-1]
    total = 0
    exceptions = []
    for i in range(1 << depth):
        x = first + i*stride
        word, actual = compare(x, depth, multiplier)
        if word != actual:
            if word == (multiplier == 3):
                raise ArithmeticError((x, word, actual))
            exceptions.append(x)
        total += word
    if total != predicted:
        raise ArithmeticError((total, predicted))
    return total, exceptions


if __name__ == '__main__':
    for a in (3, 5, 7, 9):
        for k in (7, 8, 10, 15):
            total, errors = block(k, a)
            print(f'a={a} n={k} words={total} differences={errors}')
        _, live = counts(512, a)
        print(f'a={a} scaled, partial at 512: {profile(live, 512, 512, a)}')

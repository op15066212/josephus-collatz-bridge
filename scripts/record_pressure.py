"""按报三相邻纪录覆盖最小周期的长度区间。见 docs/RecordPressure.md。"""
from fractions import Fraction as F
from functools import lru_cache

from scripts.crossing_pressure import window_mean
from scripts.rational_bounds import log_bounds
from scripts.rotation_envelope import B, envelope

LIMIT = 4645751367002721454388
RATIO = F(19, 10)
LOG2 = log_bounds(F(2), 64)
LOGB = log_bounds(B, 64)


def record_ranges(limit: int):
    """初始上、下整点夹住 ρ，未越过上纪录时仅更新下侧。"""
    u, a, v, b = 1, 1, 1, 0
    while u < limit:
        if a*v-b*u != 1:
            raise ArithmeticError('determinant')
        s, c = u+v, a+b
        low = s*LOG2[0]-(2*s-c)*LOGB[1]
        high = s*LOG2[1]-(2*s-c)*LOGB[0]
        if low > 0:
            yield u, a, s
            u, a = s, c
        elif high < 0:
            v, b = s, c
        else:
            raise ArithmeticError('insufficient log precision')


def neg_log_lower(q: F) -> F:
    """将 1/q 向下取到 2 的幂乘千分数，避免对巨大分母直接展开。"""
    if not 0 < q < 1:
        raise ValueError('expected 0 < q < 1')
    power = (1//q).bit_length()-1
    base = F(1000//(q*2**power), 1000)
    return F(power*LOG2[0]+(log_bounds(base)[0] if base > 1 else F(0)))


@lru_cache(maxsize=1)
def certify():
    cap = envelope(389)*F(200002, 200001)**388
    if cap >= F(82415, 10**5) or cap >= F(2033, 1000)*LOGB[0]:
        raise ArithmeticError('coarse bound')
    checked = 0
    details = []
    for u, a, s in record_ranges(LIMIT):
        checked += 1
        gap = u*LOG2[0]-(2*u-a)*LOGB[1]
        required = max(F(200001), RATIO*u*s)*gap/u
        if required >= cap:
            continue
        # 反设 2M+1 ≥ 1.9us。整圈可在任一处切开，校正损失 ≤1/u。
        drift = F(1, u)
        if (1+drift)*(1-1/(RATIO*u)) < 1:
            raise ArithmeticError('drift')
        height = (102*u*s+99)//100
        if 2*height-1 < F(2033, 1000)*u*s:
            raise ArithmeticError('height')
        length = (u*s).bit_length()*10//27-1
        if u == 111457:
            length = 14
        mass, mean = window_mean(length, height, drift, u, u)
        loss = neg_log_lower(mean)*(1-F(length, u))/(5*(length+4))
        # 余段每项按 1，仅需补足与完整包络的差。
        c = envelope(389)
        upper = (1+drift)*(c+F(388, u)*(1-c)-loss)
        if upper >= required:
            raise ArithmeticError((u, s, length, float(required), float(upper)))
        details.append((u, s, length, mass, upper, required))
    return checked, tuple(details)


if __name__ == '__main__':
    count, rows = certify()
    print('纪录区间', count, '加权区间', len(rows))
    for u, s, length, mass, upper, required in rows:
        print(u, s, length, 1+mass//1, 1+upper*10**6//1, required*10**6//1)

"""纯折半前缀的整段重置越界；避免构造数千万位的起点。"""
from fractions import Fraction as F

from scripts.record_pressure import LOG2, LOGB, record_ranges
from scripts.winner_windows import advance, thresholds
from scripts.rational_bounds import log_bounds


def pure_excess(y: int, k: int) -> bool:
    """从 2^k y 折半 k 次，整段重置数是否大于 ceil(kρ)？"""
    if y <= 0 or k <= 0:
        raise ValueError('positive endpoint and prefix length required')
    d = thresholds(y)[-1]
    if d != 3*y:
        return False
    # j=floor(k log_B 2)，使上限 ceil(kρ)=2k-j。
    low = k*LOG2[0]//LOGB[1]
    high = k*LOG2[1]//LOGB[0]
    if low != high:
        raise ArithmeticError('insufficient floor precision')
    j = low
    gap_lo = k*LOG2[0]-j*LOGB[1]
    gap_hi = k*LOG2[1]-j*LOGB[0]
    t = d
    for r in range(min(128, j-1)+1):
        if r == j-1:
            return t > (2*y << k)
        scale = F(2, 3)**r/d
        # ln z ≥ 1−1/z，ln z ≤ z−1。若两边尚未分离，继续收窄。
        if 1-1/(t*scale) > gap_hi:
            return True
        if (t+1)*scale-1 <= gap_lo:
            return False
        if r == 128:
            if t*scale > 1 and log_bounds(t*scale)[0] > gap_hi:
                return True
            if log_bounds((t+1)*scale)[1] <= gap_lo:
                return False
        t = (3*t+1)//2
    raise ArithmeticError('insufficient prefix precision')


def first_excess(y: int, limit: int) -> int | None:
    """仅在 1…limit 中查最短整段越界，不查内部子窗。"""
    if y < 1 or limit < 1:
        raise ValueError('positive endpoint and limit required')
    if thresholds(y)[-1] != 3*y:
        return None
    # 先查短段。纪录间还须控制后续取整增长，不能只检验每个区间的左端。
    for k in range(1, min(limit, 80)+1):
        if pure_excess(y, k):
            return k
    if limit <= 80:
        return None
    t = 3*y
    for _ in range(128):
        t = (3*t+1)//2
    upper = (t+1)*F(2, 3)**128/(3*y)-1
    for u, a, s in record_ranges(limit+1):
        if s <= 81:
            continue
        if u >= 81 and pure_excess(y, u):
            return u
        if u*LOG2[0]-(2*u-a)*LOGB[1] <= upper:
            raise ArithmeticError('record interval not excluded')
    return None


if __name__ == '__main__':
    for endpoint in (31, 1798, 9103, 69127, 20180232, 13059835455001, 753095921662471,
                     5718822155124390):
        state = endpoint
        for delay in range(251):
            if state == 1:
                break
            state = advance(state)[0]
        else:
            raise ArithmeticError('delay above test range')
        print(endpoint, first_excess(endpoint, 10**18), delay)

"""同链上升的最小记录间隔，界的证明见 docs/ResetRotation.md。"""


def start_cap(q: int) -> int:
    """链 3 的整数截断，包含右端点。"""
    if q < 1:
        raise ValueError('positive gap required')
    p = 0
    while 3**(p+1) < 2**(q+p+1):
        p += 1
    u = 2**(q+p)
    return ((2**(q+1)-2)*u-1)//(u-3**p)


def scan(q: int, *, limit: int | None = None) -> tuple[int, int, int]:
    """返回首对 (x,y) 及查过的上升对数。无命中用 (0,0)；limit 只用于短测。"""
    cap = start_cap(q)
    if limit is not None:
        if limit < 0:
            raise ValueError('negative limit')
        cap = min(cap, limit)
    rises = 0
    for x in range(2, cap+1, 2):
        y = x
        for _ in range(q):
            y //= 2
            while y % 2:
                y = (3*y+1)//2
            if y == 2:
                break
        if y <= x:
            continue
        rises += 1
        v = x
        while v < y:
            v = (3*v+1)//2
        if v == y:
            return x, y, rises
    return 0, 0, rises


def main() -> None:
    print('gap cap rises_checked first_x first_y')
    for q in range(1, 21):
        x, y, count = scan(q)
        print(q, start_cap(q), count, x, y)
        if x:
            if (q, x, y) != (20, 54, 122):
                raise SystemExit('unexpected first return')
            return
    raise SystemExit('witness not found')


if __name__ == '__main__':
    main()

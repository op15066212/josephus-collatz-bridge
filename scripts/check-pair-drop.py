"""独立逐步模拟两个递推，找第一次端点不同，不用整除规则决定停止。"""
from collections import Counter

if not __debug__:
    raise RuntimeError("请保留断言")


def walk(x):
    j, n, first = x, x, None
    for k in range(x.bit_length()+1):
        before = n
        j = (3*j + 1)//2
        for i in (1, 2):
            n = 3*n + 1 if n % 2 else n//2
            if first is None and n < x:
                first = 2*k+i
        if j != n:
            return k, first, before, n
    raise AssertionError(x)


def predicted(x, k):
    if k <= 1 and x > 1:
        return 2*k+1
    if (k == 2 and x%16 == 3) or (k == 3 and x%32 == 23):
        return 2*k+2
    return None


def check(x):
    k, first, before, last = walk(x)
    assert (x+1) % (1 << (k+1)) == 1 << k
    assert first == predicted(x, k), (x, k, first)
    assert (first is None) == (x == 1 or x % 32 in (7, 11, 15, 27, 31))
    if k >= 4:
        assert before > 4*x
    if k == 3:
        t, r = divmod(x, 32)
        assert last == (27*t+20 if r == 23 else 162*t+40)
    return first


if __name__ == "__main__":
    counts = Counter(check(x) for x in range(1, 32001))
    assert counts == {1: 16000, 3: 7999, 6: 2000, 8: 1000, None: 5001}
    assert [check(x) for x in (1, 2, 5, 3, 23, 7, 11, 15, 27, 31)] == [
        None, 1, 3, 6, 8, None, None, None, None, None]
    for k in (16, 31, 64, 127, 256, 512):
        for q in (1, 3, 5, 12345):
            assert check((q << k)-1) is None
    print("32000 consecutive inputs:", counts, "plus 24 long prefixes")

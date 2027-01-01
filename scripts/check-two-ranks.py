"""Finite height tests for the two residue classes in topic 49."""
from functools import cache


def step(x):
    return 3*x+1 if x % 2 else x//2


def core(x):
    return x//(x & -x)


def seat(x):
    # Recover a seat at even survivor rank x+1 by complete pairs of survivors.
    return 3*((x+1)//2)-1


@cache
def closes(x):
    # At height 3x the odd vertex x is a sink. Trace the other endpoint.
    y = core(seat(x))
    seen = set()
    while y < x and y not in seen:
        seen.add(y)
        y = core(seat(y))
    return y == x


def components(limit):
    parent = list(range(limit+1))

    def find(x):
        while x != parent[x]:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for x in range(1, limit//3+1, 2):
        a, b = find(x), find(core((3*x+1)//2))
        assert (a == b) == closes(x)
        parent[a] = b


def deadline(cap):
    k = cap.bit_length()
    u = (cap-1)//3
    evens = cap//2-cap//6
    odds = (u+1)//2-(u+3)//6
    return evens+odds+3*k+1


def test_record(n, cap):
    assert cap >= max(4, n)
    x, seen, odds = n, set(), 0
    for _ in range(deadline(cap)+1):
        if x in seen:
            return True
        seen.add(x)
        if x % 2:
            odds += 1
            if odds <= 2 and 2*seat(x) > cap:
                return False
            if x % 36 in (17, 29) and (2*seat(x) > cap or closes(x)):
                return False
        x = step(x)
    return True


def actual(n):
    x, peak, seen = n, max(4, n), set()
    while x != 1 and x not in seen:
        seen.add(x)
        x = step(x)
        peak = max(x, peak)
    return peak, x == 1


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    assert closes(1) and not closes(3)
    assert not test_record(3, 15) and test_record(3, 16)
    assert not test_record(27, 9231) and test_record(27, 9232)
    components(300000)
    checks = 0
    for n in [*range(1, 4097), 6171, 8191, 14495]:
        peak, hits_one = actual(n)
        for cap in {max(4, n), max(n, 4, peak-1), peak, peak+1}:
            assert test_record(n, cap) == (hits_one and peak <= cap)
            checks += 1
    print('rank components OK, height comparisons', checks)

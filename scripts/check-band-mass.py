"""Check inverse weights by direct standard steps, then compare band thresholds."""
from math import isqrt
from pathlib import Path
from runpy import run_path

WEIGHT = [0, 225, 305, 0, 172, 147, 0, 100, 215]
PART = [0, 99, 85, 57, 39, 26, 18, 12, 8, 5, 3]


def branches(n):
    for e in range(1, 11):
        y, rem = divmod(n*2**e-1, 3)
        if rem or y % 3 == 0:
            continue
        assert y % 2 and 3*y+1 == n*2**e
        yield e, y


def margin(n):
    return sum(PART[e]*WEIGHT[y % 9] for e, y in branches(n))-100*WEIGHT[n % 9]


def check_tree(n, t):
    bound = n**5*t**9
    seen = set()
    todo = [(n, t)]
    leaves = 0
    while todo:
        z, u = todo.pop()
        assert z not in seen and z**5*u**9 <= bound
        seen.add(z)
        if u < 5600:
            leaves += 1
            continue
        children = [(y, PART[e]*u//100) for e, y in branches(z)]
        assert sum(WEIGHT[y % 9]*v for y, v in children) >= WEIGHT[z % 9]*u
        assert all(0 < v < u for _, v in children)
        todo.extend(children)
    assert 1708000*leaves >= WEIGHT[n % 9]*t
    return len(seen)


def main():
    assert min(margin(n) for n in range(1, 27) if n % 3) == 55
    assert 55*5600 >= 10*305*99
    assert all(2**(5*e)*part**9 <= 3**5*100**9 for e, part in enumerate(PART))
    for n in range(1, 2700):
        if n % 3:
            assert margin(n) == margin(n % 27)
    # A cycle root would be repeated. At 1 the branch e=2 returns to 1.
    assert (2, 1) in set(branches(1))
    counts = [check_tree(n, 120000) for n in (5, 7, 11, 13, 17, 25)]
    print("weighted tree sizes", counts)
    tools = run_path(str(Path(__file__).with_name("check-thin-band.py")))
    exceptions = tools["exceptions"]
    for base, p in [(81, 3), (256, 4), (1024, 10), (4096, 100), (4096, 10)]:
        if exceptions(base, p, 0) <= isqrt(base):
            assert (base, p) == (4096, 100)
            print("vacuous", base, p, exceptions(base, p, 0))
            continue
        lo, hi = 0, tools["first_height"](base, p)[0]
        assert exceptions(base, p, hi) <= isqrt(base)
        while hi-lo > 1:
            mid = (lo+hi)//2
            if exceptions(base, p, mid) <= isqrt(base):
                hi = mid
            else:
                lo = mid
        a, b = exceptions(base, p, lo), exceptions(base, p, hi)
        assert b*b <= base < a*a
        expected = {(81, 3): 808, (256, 4): 9232, (1024, 10): 9232, (4096, 10): 42928}
        assert hi == expected[base, p]
        print(base, p, hi, a, b)


if __name__ == "__main__":
    main()

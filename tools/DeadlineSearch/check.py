"""在有限上界内查找首个超期起点。Python 3.10+，禁用 -O。"""
from bisect import bisect_right
from fractions import Fraction

B = 10000
if not __debug__:
    raise RuntimeError("请保留断言")


def scan(x, deadline):
    n, odd = x, 0
    for t in range(1, deadline+1):
        if n & 1:
            n = 3*n+1
            odd += 1
        else:
            n //= 2
        if pow(3, odd) < 1 << (t-odd):
            return t
    return None


def direct(f, bound):
    return next((x for x in range(1, bound+1) if scan(x, f(x)) is None), None)


# 单独用每步精确分数生成纪录，若超出已知步数则报错，不默认收敛。
times, starts, steps = [], [], 0
for x in range(1, B+1):
    gain, n = Fraction(1), x
    for t in range(1, 4*x+1):
        if n%2 == 0:
            n //= 2
            gain /= 2
        else:
            n = 3*n+1
            gain *= 3
        if gain < 1:
            break
    else:
        raise AssertionError(x)
    steps += t
    if not times or t > times[-1]:
        times.append(t)
        starts.append(x)


def jump(f, bound):
    x, path = 1, [1]
    while x <= bound:
        k = bisect_right(times, f(x))
        if k == len(starts) or starts[k] > bound:
            return None, path + [None]
        y = starts[k]
        assert x <= y
        path.append(y)
        if y == x:
            return x, path
        x = y
    return None, path

# 独立路线：维护仿射变换 (a*x+c)/b，逐次检查 a<b。
def affine(x):
    a, b, c = 1, 1, 0
    for t in range(1, 4*x+1):
        q, r = divmod(a*x+c, b)
        assert r == 0
        if q & 1:
            a, c = 3*a, 3*c+b
        else:
            b *= 2
        assert a != b
        if a < b:
            return t
    raise AssertionError(("检查上限内未下降", x))


def record_query(f, bound):
    return next((x for x, t in zip(starts, times)
                 if x <= bound and t > f(x)), None)


def cost(f):
    work = 0
    for x, t in enumerate(table, 1):
        work += min(t, f(x))
        if t > f(x):
            break
    return work


table = [affine(x) for x in range(1, B+1)]
assert sum(table) == steps == 51841
assert all(scan(x, t) == t for x, t in enumerate(table, 1))
assert list(zip(starts, times)) == [(1, 3), (3, 6), (7, 11), (27, 96), (703, 132)]
assert [table[i-1] for i in starts] == times
assert table[:4] == [3, 1, 6, 1]
assert jump(lambda x: 3*x, B) == (27, [1, 3, 7, 27, 27])
assert jump(lambda x: 4*x, B) == (None, [1, 3, 27, 703, None])
for c in (3, 4):
    f = lambda x: c*x
    print("deadline", c, "direct steps", cost(f), "jump queries", len(jump(f, B)[1])-1)

# 穷举长度为 4、取值 0..5 的非减期限，用无关的寿命序列检验纪录准则。
from itertools import combinations_with_replacement, product

cases = 0
for life in product(range(1, 5), repeat=4):
    records = [(i, t) for i, t in enumerate(life) if t > max(life[:i], default=0)]
    for deadlines in combinations_with_replacement(range(6), 4):
        full = next((i for i in range(4) if life[i] > deadlines[i]), None)
        sparse = next((i for i, t in records if t > deadlines[i]), None)
        assert full == sparse
        cases += 1
assert cases == 32256
print("synthetic", cases)

checks = 0
for f in [lambda x: 0, lambda x: 3, lambda x: 3*x, lambda x: 4*x,
          lambda x: x*x, lambda x: 32*x//9, lambda x: (32*x-1)//9]:
    for bound in [*range(132), 702, 703, B]:
        want = next((x for x in range(1, bound+1) if table[x-1] > f(x)), None)
        assert direct(f, bound) == jump(f, bound)[0] == record_query(f, bound) == want
        checks += 1
print('comparisons', checks)
# 即使每个期限都为正，去掉单调性也会漏掉 3。
bad = lambda x: 1 if x == 3 else 6
assert direct(bad, 3) == 3 and jump(bad, 3)[0] is None

# 常数期限给出首例；两档期限隔离单个纪录。每次删掉一项，检查漏判。
for x, d in zip(starts, [0] + times[:-1]):
    assert direct(lambda _: d, B) == x
    isolated = [y for y, t in enumerate(table, 1) if t > (d if y <= x else max(times))]
    assert isolated == [x]
    assert not any(y in isolated for y in starts if y != x)
    print('unique', x, 'deadlines', d, max(times))

# 对每个有限范围，枚举所有候选子集和不减期限。
# 寿命 0 表示连零期限也通不过。无限寿命通过所有有限期限。
# 有限寿命至多为 4，故把更大的期限截到 5 不改变任何查询。
infinity = float("inf")
subsets = original = 0
for size in range(5):
    deadlines = list(combinations_with_replacement(range(6), size))
    for life in product((0, 1, 2, 3, 4, infinity), repeat=size):
        required = {i for i in range(size) if life[i] > max(life[:i], default=0)}
        permanent = {i for i in range(size) if life[i] == infinity}
        winners = [{i for i in range(size) if life[i] > ds[i]} for ds in deadlines]
        firsts = {min(w) for w in winners if w}
        assert firsts == required
        for mask in range(1 << size):
            keep = {i for i in range(size) if mask & (1 << i)}
            answers_ok = all(not w or w & keep for w in winners)
            predicted = bool(permanent & keep) if permanent else required <= keep
            assert answers_ok == predicted, (life, keep)
            assert answers_ok == (required <= keep or bool(permanent & keep))
            if size == 4 and all(1 <= t <= 4 for t in life):
                original += 1
            subsets += 1
assert original == 4096 and subsets == 22621
print("subset tests", subsets, "including original", original)

# 直接按所有允许的不减期限求答案，不借用无上限版本的判断。
cap_tests = 0
for size in range(5):
    for cap in range(6):
        queries = list(combinations_with_replacement(range(cap + 1), size))
        for life in product((0, 1, 2, 3, 4, infinity), repeat=size):
            hits = {i for i, t in enumerate(life) if t > cap}
            records = {i for i, t in enumerate(life) if t > max(life[:i], default=0)}
            witnesses = [{i for i, d in enumerate(q) if life[i] > d} for q in queries]
            for mask in range(1 << size):
                keep = {i for i in range(size) if mask & (1 << i)}
                ok = all(not w or w & keep for w in witnesses)
                predicted = bool(hits & keep) if hits else records <= keep
                assert ok == predicted, (life, cap, keep)
                cap_tests += 1
assert cap_tests == 135726
print('capped subset tests', cap_tests)

for cap, expected in [(131, [703, 1407]), (132, [])]:
    hits = [x for x in range(1, B+1) if scan(x, cap) is None]
    assert hits == expected
    assert hits == [x for x, t in enumerate(table, 1) if t > cap]
    print('cap', cap, 'hits', hits, 'minimum kept', 1 if hits else len(starts))
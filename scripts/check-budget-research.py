"""用受信任的本地 math-toolbox 工作树复算三个同预算研究专题。

用法见 docs/BudgetMergers.md。只需标准库。不会下载依赖或写入工具箱。
"""
from pathlib import Path
import sys
import unittest


def check_partial_reset():
    """核对提升目标的分布、命中接缝及条件成本。"""
    from fractions import Fraction

    for d in range(2, 6):
        m = 3**d
        states = range(2, m, 3)
        for t in range(d):
            n, q = 3**(t+1), 3**(d-t-1)
            for r in states:
                targets = [r]
                for _ in range(t):
                    following = []
                    for z in targets:
                        for y in (z, z+m, z+2*m):
                            v = (2*y-1)//3
                            if v % 3 == 0:
                                v = (8*y-1)//3
                            following.append((v if v % 3 == 2 else 2*v) % m)
                    targets = following
                lifted = sorted(z+i*m for z in targets for i in range(3))
                assert lifted == list(range(lifted[0] % (3*q), 3*m, 3*q))
                assert len(lifted) == n

    for d, t, k in ((3, 0, 1), (4, 2, 27), (5, 4, 11), (11, 5, 7)):
        m, n, q = 3**d, 3**(t+1), 3**(d-t-1)
        for x in range(2, m, 3) if d < 6 else (2, 5, m-1):
            hits = {}
            y = (3*x+1)*pow(2, -1, 3*m) % (3*m)
            for j in range(k*q):
                assert y not in hits
                assert (2*pow(4, j, 3*m)*y-1)//3 % m == x
                hits[y] = j
                y = y*pow(4, -1, 3*m) % (3*m)
            offsets = set()
            for r in range(2, 3*q, 3):
                js = sorted(hits[y] for y in range(r, 3*m, 3*q) if y in hits)
                assert len(js) == k and js == [js[0]+i*q for i in range(k)]
                offsets.add(js[0])
                assert 2*sum(js) <= k*((k+1)*q-2)
            assert offsets == set(range(q))
    assert Fraction(3*6*729, 7)+8*243-5 == Fraction(26695, 7)


def check_sliding_reset():
    """从每个提升目标正反核对连续尝试的条件分布。"""
    from collections import Counter
    from fractions import Fraction

    def greedy(y):
        for tail in (0, 2):
            z = ((y << (tail+1))-1)//3
            if z % 3:
                head = int(z % 3 == 1)
                return z << head, head+tail
        raise AssertionError("无合法预备动作")

    for d in range(1, 5):
        m = 3**d
        for y in range(2, 3*m, 3):
            layer = [y]
            for s in range(1, d+1):
                layer = [greedy(v)[0] % m + j*m for v in layer for j in range(3)]
                stride = 3*m//3**s
                assert sorted(layer) == list(range(layer[0] % stride, 3*m, stride))
            assert Counter(greedy(v)[1] for v in layer) == {0: m//3, 1: m//3, 3: m//3}

    # 留出实例。路径带标签，接缝相同后仍须检查下一次读位。
    d, t, k = 8, 4, 4
    m = 3**d
    q = 3**(d-t-1)

    def hits(x, head):
        y = (3*x+(1 << head))*pow(2, -1-head, 3*m) % (3*m)
        result = {}
        for j in range(k*q):
            assert y not in result
            result[y] = j
            y = y*pow(4, -1, 3*m) % (3*m)
        return result

    x = 47
    for head in (0, 1):
        marks = hits(x, head)
        assert Counter(y % (3*q) for y in marks) == {r: k for r in range(2, 3*q, 3)}
        for y, j in marks.items():
            for lift in range(3):
                marked = y+3*m*lift
                direct = ((marked << (2*j+1+head))-(1 << head))//3
                z = marked
                for _ in range(2*j):
                    z *= 2
                assert (2*z-1) % 3 == 0
                staged = ((2*z-1)//3) << head
                assert direct == staged and staged % m == x
                assert greedy(staged)[0] % m == greedy(direct % (3*m))[0] % m
    assert not (hits(x, 0).keys() & hits(x, 1).keys())
    assert hits(35, 0)[9218] == 7 and hits(35, 1)[9218] == 96

    m, j_count = 3**11, 486
    weights = range(2*j_count-1, 0, -2)
    assert Fraction(sum(weights), m) == Fraction(4, 3)
    correction = sum(Fraction(sum(weights[::m//(3**s)]), 3**s) for s in range(1, 11))
    assert 3*10+weights[0]+correction == Fraction(1087778, 729)


def check_fixed_span():
    """先核两个分界步的成本，再以严格余量和共同列覆盖所有后续步。"""
    from growth import _all_tail_totals, _tail_cycle

    # d=2 时从第二步起每项恰增加 19/9。
    cycle = _tail_cycle(2)
    v1 = _all_tail_totals(cycle, [0]*3, 1)
    v2 = _all_tail_totals(cycle, v1, 3)
    v3 = _all_tail_totals(cycle, v2, 9)
    assert v1 == [6, 12, 3] and v2 == [36, 54, 30]
    assert [x-3*y for x, y in zip(v3, v2)] == [57]*3
    for d, peak, next3 in zip(range(3, 12), (5, 6, 8, 9, 10, 11, 12, 14, 15),
                              (13, 17, 21, 25, 28, 31, 35, 39, 42), strict=True):
        check_span_dimension(d, peak, next3)


def check_span_dimension(d, peak, next3):
    from growth import _all_tail_totals, _tail_cycle, return_lengths

    scale, rounds = 10**14, 120
    m = 3**d
    n = m//3
    cycle = _tail_cycle(d)
    h = [0]*n
    spans = []
    for _ in range(rounds):
        totals = _all_tail_totals(cycle, h, scale)
        if len(spans) < d-1:
            assert all(v % 3 == 0 for v in totals)
        if len(spans) == d-1:
            # 第 d 步尚未舍入的三倍成本。逐提升用正向最短长度表反查。
            exact = return_lengths(d)
            assert all(totals[i] == scale*sum(exact[3*i+2+k*m]-(d-1) for k in range(3))
                       for i in range(n))
            assert max(totals)-min(totals) == next3*scale
        low = min(totals)
        h = [(v-low+1)//3 for v in totals]
        spans.append(max(h))
        if len(spans) == d-1:
            exact = return_lengths(d-1)
            assert all(v == scale*(exact[3*i+2]-(d-1)) for i, v in enumerate(h))
            if d == 11:
                assert exact[177146] == 10 and exact[174632] == 25
    if d == 3:
        assert spans[3]+10 < spans[4]
        v = [0]*n
        for j in range(1, 6):
            v = _all_tail_totals(cycle, v, 3**(j-1))
            if j in (4, 5):
                assert max(v)-min(v) == {4: 38*9, 5: 116*9}[j]
    max_height = max(h)
    values = []
    policy = []
    margin = 10**9
    for y in range(2, 3*m, 3):
        # b=0 或 2 至少一种可行。h 最小值为零。
        best = max_cost = max_height+4*scale
        second = max_cost+margin+1
        chosen = -1
        base = scale
        while base <= best+margin:
            z = (2*y-1)//3
            if z % 3:
                head = int(z % 3 == 1)
                x = ((z << head) % m)//3
                cost = base+head*scale+h[x]
                if chosen < 0 or cost < best:
                    if chosen >= 0:
                        second = min(second, best)
                    chosen, best = x, cost
                else:
                    second = min(second, cost)
            y = (4*y) % (3*m)
            base += 2*scale
        assert chosen >= 0 and best <= max_cost and second > best+margin
        policy.append(chosen)
        values.append(best)
    gaps = [sum(values[i::n])-3*h[i] for i in range(n)]
    assert _all_tail_totals(cycle, h, scale) == [sum(values[i::n]) for i in range(n)]
    reach = {n-1}
    for _ in range(d-1):
        reach = {i for i in range(n) if any(x in reach for x in policy[i::n])}
    assert len(reach) == n
    assert spans[d-2] == peak*scale and next3 < 3*peak
    assert max(spans[:d-2]) < peak*scale
    assert 3*(max(spans[d:])+rounds) < next3*scale
    spread = max(gaps)-min(gaps)
    radius = (d-1)*3**(d-1)*spread + rounds
    inside = radius+(d-1)*spread
    assert inside < margin and 3*(max(h)+inside) < next3*scale
    if d == 11:
        assert max(spans[:9]+spans[10:]) <= 14*scale
        assert 3*scale*10**13 > 5527093036340*max(gaps)
        assert (min(gaps), max(gaps)) == (542780803629509, 542780803629518)
        assert max(h) == 1315710620299177
        assert (max(h)+inside)*10**6 < 13157107*scale


def main():
    if len(sys.argv) != 2 or not (Path(sys.argv[1]) / "test_structures.py").is_file():
        raise SystemExit("用法 python -B scripts/check-budget-research.py <可信数学工具箱目录>")
    if not __debug__:
        raise SystemExit("请关闭 -O，保留断言")
    check_partial_reset()
    check_sliding_reset()
    root = Path(sys.argv[1]).resolve()
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(root))
    import test_structures
    check_fixed_span()
    from trajectory import first_losses
    from growth import survivor_counts, return_lengths

    if Path(test_structures.__file__).resolve().parent != root:
        raise SystemExit("工具箱来源不符")

    # 与表中枚举方式独立，逐起点检查目标余类数量。
    for steps in range(1, 13):
        targets = [set() for _ in range(steps+1)]
        for start in range(1, 2**steps+1):
            y, k = start, 0
            for _ in range(steps):
                k += y % 2
                y = (3*y+1)//2 if y % 2 else y//2
            targets[k].add(y % 3**k)
        assert tuple(map(len, targets)) == survivor_counts(steps)

    # 逐个检查七偶轮严格族的来源差和两路见证。
    for k in (12, 13, 20, 31):
        gaps = {}
        for loss in first_losses(k+7, k):
            left, right = loss.paths()
            if min(left[1:]) > left[0]:
                gap = left[0]-right[0]
                gaps[gap] = gaps.get(gap, 0)+1
                assert left[-1] == right[-1]
        expected = {4: 3, 6: 2}
        if k >= 13:
            expected.update({2: 2*k-22, 3: 4*k-44})
        assert gaps == expected
    assert sum(return_lengths(9).values()) == 342998

    # 算法和测试由工具仓维护。按名称加载，缺项报错，不能默默略过。
    groups = {
        "合流与首次下降": (
            "columns_and_sources", "compact_sources", "first_losses_by_forward_steps",
            "two_even_steps", "three_even_steps", "four_even_steps", "five_certificate",
            "six_certificate", "seven_certificate", "seven_prefix_removal",
        ),
        "增长率": (
            "survivor_growth", "growth_bounds", "adaptive_growth", "block_composition",
            "balanced_bound", "balanced_growth_constant",
        ),
        "覆盖阈值": (
            "return_lengths", "return_partition", "seam_certificate", "seam_block_simulation",
            "seam_reset", "horizon_certificate", "all_tail_cycle", "all_tail_bound",
        ),
    }
    for title, names in groups.items():
        print(title, flush=True)
        suite = unittest.TestSuite(test_structures.StructureTests("test_"+n) for n in names)
        if not unittest.TextTestRunner().run(suite).wasSuccessful():
            raise SystemExit(1)


if __name__ == "__main__":
    main()

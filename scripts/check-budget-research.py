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


def main():
    if len(sys.argv) != 2 or not (Path(sys.argv[1]) / "test_structures.py").is_file():
        raise SystemExit("用法 python -B scripts/check-budget-research.py <可信数学工具箱目录>")
    if not __debug__:
        raise SystemExit("请关闭 -O，保留断言")
    check_partial_reset()
    root = Path(sys.argv[1]).resolve()
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(root))
    import test_structures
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

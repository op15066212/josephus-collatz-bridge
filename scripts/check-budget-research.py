"""用受信任的本地 math-toolbox 工作树复算三个同预算研究专题。

用法见 docs/BudgetMergers.md。只需标准库。不会下载依赖或写入工具箱。
"""
from pathlib import Path
import sys
import unittest


def main():
    if len(sys.argv) != 2 or not (Path(sys.argv[1]) / "test_structures.py").is_file():
        raise SystemExit("用法 python -B scripts/check-budget-research.py <可信数学工具箱目录>")
    if not __debug__:
        raise SystemExit("请关闭 -O，保留断言")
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

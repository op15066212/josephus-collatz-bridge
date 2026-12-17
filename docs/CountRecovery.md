# 只记步数、奇数步数和终点，能找回起点吗？

在普通考拉兹规则下，偶数除以 2，奇数乘 3 再加 1。每次操作算一步。统计奇数步时，看的是这一步出发的数。以下结论允许自然数起点，包括 0。

**试一试。** 下面两条路走了同样多的步，经过同样多的奇数步，最后也到了同一个数。

- 4 → 2 → 1 → 4
- 5 → 16 → 8 → 4

两条路都走了三步，只有一步从奇数出发。即使知道准确终点是 4，还是分不清起点是 4 还是 5。

## 什么时候一定能还原？

设总步数为 p，奇数步数为 a。问题是，对每一条符合记录的轨道，能否保证唯一还原起点？我们可以先排除任意有限范围内的小起点，下面的分类仍然成立。

| 条件 | 准确终点能告诉我们什么 |
| --- | --- |
| 2a > p+1 | 没有这样的轨道，因为奇数步之后必为偶数步。 |
| a = 0 | 每步都在折半。起点等于终点乘以 2^p。 |
| 2a = p+1 | 最后再折半一次，转成下一行的情况。 |
| 2a = p | 从终点做 a 次约瑟夫压缩，每次乘 2 再除以 3，舍去小数。所得的数就是起点。 |
| a > 0 且 2a < p | 总能构造任意大的相邻起点，步数、奇数步数与终点全都相同。连起点的奇偶都不能保证恢复。 |

[完整证明](../CountRecovery.lean)中的 `count_decode_iff` 给出统一唯一性的充要条件。`count_adjacent_collision` 和 `count_no_recovery` 给出反例族。没有轨道时，关于任意两条合格轨道的蕴含式自动成立，不表示能造出一条轨道。

## 最容易手算的一组

走四步，其中两步从奇数出发。对终点 17 压缩两次，17 → 11 → 7。正向检查得到 7 → 22 → 11 → 34 → 17。若将 17 换成 18，第一步逆向检查就会失败。

| 起点 | 1 | 3 | 6 | 7 |
| --- | ---: | ---: | ---: | ---: |
| 终点 | 4 | 8 | 16 | 17 |

这张表列出了第一个周期中所有合格的配对。将任一列的起点增加 8，终点相应增加 18。一般地，a ≥ 1 时，合格起点和可达终点的最小正周期分别为 2^(a+1) 和 2×3^a。各自第一个周期内都有 a+2 个合格数，两张表从小到大一一对应。零步时所有自然数都合格，最小正周期为 1。

**任意终点要先检查。** 逆向每次压缩前，当前数必须除以 3 余 2 或除以 6 余 4。两种余数对应末尾两步分别为奇偶或偶奇。所有 a 次检查通过才可达。

## 只保留余数

仍取 p = 2a。若希望对所有合格轨道恢复起点除以 n 的余数，n ≥ 2，则终点的最小正模数为

**M = 3^a × (n / gcd(n, 2^a))。**

所有可用正模数恰好是 M 的倍数。例如走四步想知道起点奇偶，最少要看终点除以 9 的余数。只看终点除以 3 的余数会混淆 1 和 6，因为 4 和 16 除以 3 都余 1。这里的 9 和判断终点是否可达所需的周期 18，回答的是两个不同问题。

## 证明导航

所有名称都在 [CountRecovery.lean](../CountRecovery.lean) 的 `OrbitMass.PrimitiveWindows` 命名空间中。

| 要核对的问题 | Lean 声明 |
| --- | --- |
| 知道完整奇偶顺序时的最小模数 | `branch_least` |
| 只知道两类步数时的全部模数 | `count_recover_iff`、`pair_recover_iff` |
| 从终点还原、判断可达、直接计算 | `count_pairs_decode`、`pairEnd_test`、`pairEnd_direct`、`pairEnd_inverse` |
| 周期、计数和顺序 | `pairEnd_period_iff`、`pairStart_period_iff`、`pairResidues_card`、`pairStart_card`、`pairStart_order` |
| 修正量与分组 | `pairCut_formula`、`cut_periods`、`cutFiber_card`、`delta_recover_iff` |

复用本仓 [滑窗计数](../PrimitiveWindows.lean)、[约瑟夫与考拉兹双步](../WindowJosephus.lean)、[约瑟夫递推](../JnextC.lean)和 Mathlib 的同余计数定理。公开模块把计数、反查、周期和修正量证明放在一起，补入所需的辅助引理。在仓库根目录运行 `lake build CountRecovery`，再运行 `lake env lean -DwarningAsError=true CountRecovery.lean`。本模块带有自己的公理检查，仓库的 [Audit.lean](../Audit.lean) 另选 23 项核验。

这些结果讨论有限轨道的反查，尚未排除非平凡循环或无界轨道，也没有证明考拉兹猜想。

## English summary

For the ordinary Collatz map, record the length p, the number a of odd inputs, and the exact endpoint. Among feasible records, the starting value is uniquely determined for every such path exactly when a = 0 or p ≤ 2a. If 0 < 2a < p, arbitrarily large consecutive starts can share all three observations. For p = 2a, applying the Josephus compression floor(2y/3) a times recovers the start of a valid path. For n ≥ 2 the least positive output modulus that always determines the input modulo n is 3^a × (n / gcd(n, 2^a)). These finite-path statements do not establish convergence.

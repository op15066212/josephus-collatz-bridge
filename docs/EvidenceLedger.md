# 证据台账与可废止推理

更新时间：2026-12-18。公开仓基线：fee3ef6；数学总仓基线：约瑟夫环 f54de23、总仓登记 3e6616a。

这份台账把已复核作品、总仓已有但公开仓尚未回流的结果、条件性推导和已撤回推理分开。它服务于重排和复用，不替代 Lean 定理、反例或独立运行。

## A. 已公开并有核验入口

| 项目 | 入口与证据 | 范围 | 不能推出 |
|---|---|---|---|
| 有限窗口桥 | WindowJosephus.lean；tight_bridge、first_mismatch_iff、no_rejoin_after_first | 给定有限奇偶前缀，判断同步长度、首次失配和差值 | 不推出所有轨道最终到达 1 |
| 错位时钟唯一汇合 | OffsetMerge.lean、docs/OffsetMerge.md、scripts/check-offset-merge.py；first_overlap；公开提交 fee3ef6 | 构造相差一步的起点族并确定有限前缀内唯一交汇点 | 不推出不同起点的一般永久相遇 |
| 首次失配模 32 首降分类 | PairDrop.lean、scripts/check-pair-drop.py；sync_mod32、five_exceptions；公开提交 8401539 | 规定的首次失配对和五类例外 | 不推出所有奇偶字或所有长度的统一分类 |
| 有限长度停时计数修正（数学总仓，本地未发布） | 总仓约瑟夫环/MultiExit.lean、docs/BlockCorrection.md，来源 feef857 | 总仓 Lean 编译记录；公开仓当前没有该源码，尚未独立复编 | 正起点、有限加速长度、同余类初段修正 | 不能作为公开仓定理或推出所有轨道下降 |


## B. 总仓已有、公开仓待回流

总仓 WindowJosephus.lean 的新增后段依赖总仓专用桥接模块，当前不把缺依赖源码片段伪装成可独立发布版本。

- hitOne_iff_eventually_three：到达 1 等价于合法纪录间隔序列最终恒为 3。
- hitOne_iff_threes_cap、hitOne_iff_long_threes：任意长三步纪录段判据，并保留窗口最低值条件。
- orbit_coeff_cap、threes_unbounded_floor、hitOne_iff_threes_relative：固定无界轨道的相对倍率下界；仍不证明所有正整数轨道有界。
- ValleyBudget.lean 的 telescope、route_drop、bounded_start_iff、word_cycle_iff：分段记录的乘积预算和条件性下降判据，依赖较大本地闭包。

回流条件：补齐最小导入闭包，运行公开仓 Lean 构建、Audit.lean 公理审计和反例脚本；任何一步失败都保持待回流。

## C. 条件性结果与明确缺口

1. stopping5754 和 full_count 是起点大于 1、加速步数不超过 5754 的有限视野结果，不是考拉兹猜想。
2. unique_extra 需要 LogGap14 参数；该参数不是已证明的无条件事实。
3. corrected_count 的修正项是规格定义；一次轨道遍历算法仍需新实现和基准。
4. 两个相连起点首次下降时间差任意大、错位轨道任意大处汇合，都是有限构造，不推出一般同步或最终收敛。

## D. 已撤回或降级的推理

- 第 4 次试作的 Lean 计数等价、单射和反例经独立编译通过；但控制样本超出约定，十分钟合规没有独立证据，因此不记为整体通过。
- Nval 只是一般自然数斜率计数接口，尚未连接真实考拉兹轨道。
- 固定奇偶字枚举只支持实际审计的 142 个字和指定检查点，不外推为所有字、所有起点或猜想证明。
- 首次系数下降后只看末值即可得到任意截止长度完整修正，仅在已证明全部真前缀的特例中成立；无前缀证书时撤回推广。

## E. 总体状态

公开仓当前最适合复用的入口是 OffsetMerge、PairDrop、MultiExit 和 BlockCorrection。总仓最近的无限刷新与窗口结果值得继续抽取，但仍需依赖闭包和独立构建。考拉兹猜想、Terras 猜想以及所有正整数轨道都有无限刷新均未解决。

双域协同 Agent 是研究组织和证据修订的元理论，不能替代数学证明：https://github.com/op15066212/dual-domain-agent。

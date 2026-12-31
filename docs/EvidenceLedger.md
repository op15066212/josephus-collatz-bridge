# 证据台账与可废止推理

[文档 D00030](https://op15066212.github.io/josephus-collatz-bridge/documents.html#D00030) · [公开文档索引](https://op15066212.github.io/josephus-collatz-bridge/documents.html)

更新时间：2026-12-18。公开仓基线：fee3ef6；数学总仓基线：约瑟夫环 f54de23、总仓登记 3e6616a。

这份台账把已复核作品、总仓已有但公开仓尚未回流的结果、条件性推导和已撤回推理分开。它服务于重排和复用，不替代 Lean 定理、反例或独立运行。

## 奇段桥与低点分段 · 主题 41、46

[两端获胜的等价与逆像](LayerMinimum.md)改进同一计数法的必要时限，不能排除所有反例。[按高度切开分布误差](WinnerWindows.md)在相同逼近假设下加强一般阈值估计。首位精确命中与落在任意区间的误差指数不同。两者均为纸笔推导，另有[有限测试](../test_local_global_bridge.py)，不是 Lean 全称证明。仍归原主题，层级及分值不变。

## 近期证据 · 主题 45

[负整数首次回程](NegativeReturn.md)把 202 轮特例推广到任意正整除指数的有限搜索。[相遇时钟与极端奇轮比例](MeetingSpectrum.md)证明固定位置集合下的渐近关系；前 40 个位置的整数证书由[反查程序](../test_meeting_spectrum.py)核对。外部停时预印本只用于条件性数值比较。这些不是 Lean 声明，不能拿自动核验的公理报告替代审查。

复评：仍为第三层「探索」，五项 2 / 2 / 2 / 1 / 0，26 分。参数范围扩大，但仍是特定上升前缀的来路限制，不是全域排除。下方为原有核验快照，保留当时的范围与日期。

## A. 已公开并有核验入口

[自动核验](../Audit.lean)共 54 个声明：原 23 个入口，另加下表 31 个。新增入口不等于新增数学成果。脚本复算、定理前提和公理报告分别判断。

| 模块 | 新纳入的声明 |
|---|---|
| [PairedDescent](../PairedDescent.lean) | parameters、many_pairs |
| [PairedResidues](../PairedResidues.lean) | exact19、counter128（不依赖公理） |
| [PairDrop](../PairDrop.lean) | mismatch_drop_iff、five_exceptions |
| [OffsetMerge](../OffsetMerge.lean) | first_overlap、unbounded_gap |
| [MultiExit.Slope](../MultiExit.lean) | classify、corrected_count、zero_short、one_extra、unique_extra（须 LogGap14）、stopping5754 |
| [PairedClassBridge](../PairedClassReach.lean) | separate、zero_reduce、zero_iff、affine_class、odd_solution、position_class、unique_rep |
| [ChainReading](../ChainReading.lean) | root_jnext、root_spec、next_total、next_root、recover、next_unit、cover、disperse、disperse_closed、disperse_even_roots、cycle_bound |

[取整链的两根恢复与计数](ResetRotation.md)：形式化范围限于报三。模三非零的互异折半记录满足 N≤2K+1；末根已出现时满足 N≤2K。`disperse_even_roots` 将这两个上界分别收紧为 N≤K+Kₑ+1 和 N≤K+Kₑ，其中 Kₑ 只数不同的偶根。互异闭段的 N≤2K 不另假设模三非零。任意起点 N≤4K+1、报四以上的碰撞与最小同链上升间隔不在这批 Lean 声明中。

[三根窗口与唯一提升](ResetRotation.md#用三个相邻根检查轨道拼接)：next_iff_affine、root_splice_iff 和 root_path_iff 已形式化。窗口检验可还原整条模三非零的折半记录。root_bounded_iff_eventually_periodic 另证根序列有界当且仅当折半记录最终周期；既不保证有界，也不排除非平凡周期。

[根对状态的图同构](ResetRotation.md#用三个相邻根检查轨道拼接)：`rootPairEquiv` 与 `rootPairEquiv_next_iff` 证明状态双射和后继等价，覆盖全部模三非零正偶状态。

[有限路径的精确迁移](ResetRotation.md#用三个相邻根检查轨道拼接)：`rootPairEquiv_nextN` 对每个步数证明折半状态和合法根对的可达关系等价。

[根对图的逆向增长](ResetRotation.md#用三个相邻根检查轨道拼接)：`root_pair_reverse_level_exponential` 将深度 4n 的 2ⁿ 下界迁移到三根规则定义的根对图。

[折半记录的逆向枚举](ResetRotation.md#用三个相邻根检查轨道拼接)：`next_iff_predecessor` 用整除 y+1 的 3 的幂列全正前驱；限制到模三非零的路径时再按输入余类筛选。

[折半前驱的精确个数](ResetRotation.md#用三个相邻根检查轨道拼接)：`predecessor_finset_card` 证明正偶数 y 的正前驱恰有 v₃(y+1)+1 个，未筛除 3 的倍数。

[更小的模三非零前驱](ResetRotation.md#用三个相邻根检查轨道拼接)：`smaller_unit_next_iff` 对偶数末点给出模 27 余 17 或 26 的充要条件；其余余类不能用一次逆向折半在该状态图中下降。

[模三非零逆图的分岔](ResetRotation.md#用三个相邻根检查轨道拼接)：`unit_branch_iff` 给出非倍增前驱的模 9 充要条件；`unit_branch_within_three` 证明至多三次逆向倍增即可遇到分岔。

[固定深度的逆向增长](ResetRotation.md#用三个相邻根检查轨道拼接)：`two_unit_predecessors_at_four` 与 `reverse_level_exponential` 给出同域四步分岔及深度 4n 的 2ⁿ 个不同来路。

[固定深度的高度界](ResetRotation.md#用三个相邻根检查轨道拼接)：`nextN_source_le` 给出深度 d 的起点上界 2ᵈy；`reverse_level_exponential_bounded` 结合计数，在 16ⁿy 以内给出至少 2ⁿ 个同域来路。

[正偶三倍数的来路与入口](ResetRotation.md#用三个相邻根检查轨道拼接)：`nextN_target_multiple_three` 给出深度 d 的唯一来路 2ᵈy；`next_from_multiple_three_enters_unit_iff` 判定哪一步进入根对桥梁的定义域。

[首次进入的精确步数](ResetRotation.md#用三个相邻根检查轨道拼接)：`nextN_multiple_three_iff_lt_factorization` 对所有正偶三倍数起点给出首次进入深度 v₂(x)，计折半记录边而不计边内奇轮。

[给定末点反查入口](ResetRotation.md#用三个相邻根检查轨道拼接)：`entry_predecessor_iff` 用 y+1 的三进赋值判定是否存在三倍数前驱，并给出唯一候选。

[首次进入的全部外域起点](ResetRotation.md#用三个相邻根检查轨道拼接)：`entry_ray_iff` 给出固定末点、固定入口深度的精确反查；若存在入口前驱 z，深度 d+1 的外域起点恰为 2ᵈz。

[外域到根对的有限路径分解](ResetRotation.md#用三个相邻根检查轨道拼接)：`nextN_to_root_pair_iff` 把入口射线与根对后缀合成双向判据，并保留折半记录路径的总长度。

[入口根对的存在与唯一性](ResetRotation.md#用三个相邻根检查轨道拼接)：`first_root_pair_unique` 验证每个正偶三倍数起点在精确入口深度确定唯一一对合法根。

[固定入口的后缀判据](ResetRotation.md#用三个相邻根检查轨道拼接)：`nextN_after_first_root_pair_iff` 固定唯一入口后，把到达指定根对的等长判据化为入口深度下界与根对后缀。

[全正偶折半图同构](ResetRotation.md#用三个相邻根检查轨道拼接)：`outerRayEquiv` 给出外域射线的唯一坐标，`graftedDecode` 和 `graftedDecode_next_iff` 同时验证顶点双射和逐边双向对应。此结论不判定根对后缀是否终达 `(1,1)`。

[全图等长路径](ResetRotation.md#用三个相邻根检查轨道拼接)：`graftedDecode_nextN` 将根对和外域射线统一纳入任意有限路径的双向迁移。

[带步数的边](ResetRotation.md#用三个相邻根检查轨道拼接)：`nextWithOddCount_eq_factorization` 从起点恢复奇轮数；`nextWithOddCount_TcIter` 给出首次重遇偶数的加速步数 k+1，`graftedNext_citer_exact` 给出对应的标准考拉兹步数 2k+1。

[整条路径的两种时钟](ResetRotation.md#用三个相邻根检查轨道拼接)：`graftedCountedSteps_clocks` 把 n 条折半边与 k 次加速奇轮分别换成 n+k 个加速步和 n+2k 个标准步。

[路径时钟的唯一性](ResetRotation.md#用三个相邻根检查轨道拼接)：`graftedCountedSteps_unique` 验证同一起点与折半边数确定唯一末点和奇轮总数。

[奇轮标签的刚性](ResetRotation.md#用三个相邻根检查轨道拼接)：`same_odd_labels_difference` 给出同标签路径的差值换算，`same_odd_labels_start_gap` 给出起点差的整除条件，`eventually_periodic_odd_labels_iff` 保留周期与起始时刻。

[有限标签字的精确余类](ResetRotation.md#用三个相邻根检查轨道拼接)：`hasOddLabelWord_iff_modEq` 给出正偶起点实现同一有限标签字的充要条件，模数比仅看时钟多一位。

[每个有限标签字都有实现](ResetRotation.md#用三个相邻根检查轨道拼接)：`oddLabelWord_exact_class` 用中国剩余定理消去预给见证的条件；`no_infinite_zero_odd_labels` 给出从有限到无限不能直接推广的反例。

[无限标签字的实现判据](ResetRotation.md#用三个相邻根检查轨道拼接)：`infinite_odd_labels_iff_bounded_minima` 把正整数实现等价为有限前缀的最小正偶起点一致有界。

[最小起点的模数与增量](ResetRotation.md#用三个相邻根检查轨道拼接)：`leastOddPrefixStart_le_modulus` 给每个最小正偶起点一个随前缀变化的上界；`leastOddPrefixStart_dvd_succ_sub` 证明延长一步的增量是旧模数的非负整数倍。这不是所有前缀的统一上界。

[提升数位与无限实现](ResetRotation.md#用三个相邻根检查轨道拼接)：`oddPrefixCarry_spec` 计算延长一条边时的最小起点增量；`infinite_odd_labels_iff_eventually_zero_carries` 说明整条标签流有正偶实现，当且仅当提升数位最终全为零。这里的数位不是奇轮标签。

[提升数位的局部证书](ResetRotation.md#用三个相邻根检查轨道拼接)：`oddWordPath_translate` 给出起点与末点的联动平移；`oddPrefixCarry_iff_local` 只用旧前缀的增益和最小起点对应的末点认证下一数位。它不提供数位最终为零的全局判据。

[有限前缀实现的完整射线](ResetRotation.md#用三个相邻根检查轨道拼接)：`oddWordPath_iff_ray` 从最小正偶起点及其末点出发，刻画所有有限前缀实现的两端；两端由同一个非负整数参数决定，而不是独立挑选。

[根对与外射线的逐边标签对应](ResetRotation.md#用三个相邻根检查轨道拼接)：`graftedWordSteps_iff_oddWordPath` 保留并反映完整有限标签字；`graftedCountedSteps_iff_exists_word` 说明只保留字长和标签总和时，恰得到带计数的图路径。

[图中拼接与无限实现](ResetRotation.md#用三个相邻根检查轨道拼接)：`graftedWordSteps_append_iff` 保留共同中间顶点；`graftedInfiniteLabels_iff_zero_carries` 把全流可实现性搬到图上。`collatz_iff_zero_carries_eventually_one` 给出等价命题，不是猜想的证明。

[已知尾周期时的有限实现证书](ResetRotation.md#用三个相邻根检查轨道拼接)：`periodic_labels_realized_iff_stem_cycle` 把给定正偶起点的全流实现，等价为有限前段能接到周期字的闭路起点。周期是输入假设，不是算法发现的。

[直接反算已知周期尾的起点](ResetRotation.md#用三个相邻根检查轨道拼接)：`oddWordSource_eq_some` 验证给定末点的有限标签段的反算；`periodicLabelStart_eq_some` 组合闭路判定与反算，不必预给或试搜起点。结论要求给定的尾周期确实成立。

[反算可以分段，结果不依赖尾周期的选法](ResetRotation.md#用三个相邻根检查轨道拼接)：`oddWordSource_append` 证明反算长字等于依次反算后段与前段；`periodicLabelStart_independent` 证明任意两组确实成立的尾周期参数给出完全相同的返回值，包括两者都无解的情形。

[约瑟夫根的有界性与奇轮标签](ResetRotation.md#用三个相邻根检查轨道拼接)：`root_bounded_iff_odd_labels_periodic` 和 `root_pairs_escape_of_aperiodic_odd_labels` 迁移有界与非周期行为；`collatz_iff_realized_odd_labels_eventually_one` 仅在已实现的轨道上量化，把考拉兹命中 1 精确对应到最终全 1 的标签。

[周期字的精确闭路判据](ResetRotation.md#用三个相邻根检查轨道拼接)：`oddWordPath_closed_iff` 把闭路等价为一个仿射不动点等式；`oddWordPath_closed_unique` 证明每个非空字至多有一个闭路起点。

[有限标签路径的仿射充要条件](ResetRotation.md#用三个相邻根检查轨道拼接)：`oddWordPath_iff_affine` 覆盖不同起末点，要求正偶起点和偶末点；闭路定理是 y=x 的特例。

[可执行的闭路判定](ResetRotation.md#用三个相邻根检查轨道拼接)：`oddWordCycleStart_eq_some` 证明直接从标签字算出的候选恰好是它的正偶闭路起点。

[四条折半边以内的闭路](ResetRotation.md#用三个相邻根检查轨道拼接)：`oddWordCycleStart_sum_lt_twice_length` 给出无经验截断的有限枚举范围；`oddWordCycleStart_short_eq_two` 核验该范围内起点只能为 2。

[六条折半边以内的闭路](ResetRotation.md#用三个相邻根检查轨道拼接)：`oddWordCycleStart_sum_lt_of_barrier` 允许用精确幂比较缩小枚举；`oddWordCycleStart_six_eq_two` 将已核验范围从四条扩展到六条。长度五、六的总标签分别不超过 8、10，按首标签分块用 Lean 内核枚举。

[任意正偶起点的轨道二分](ResetRotation.md#用三个相邻根检查轨道拼接)：`folded_orbit_eventually_unit` 证明先进入模三非零域，之后不再离开；`root_pair_escape_iff_aperiodic_labels` 因此无需限制起点余类。`avoids_one_iff_six_excluded_or_root_escape` 用六边闭路排除，刻画真实折半轨道避开 1 的两种互斥方式。

[逃逸的乘法刻画](ResetRotation.md#用三个相邻根检查轨道拼接)：`root_pair_escape_iff_prefix_gain_escapes` 证明根对逃逸等价于真实标签前缀的净增益最终超过任意常数；`avoids_one_iff_long_period_or_prefix_gain_escapes` 把避开 1 的非周期分支改写成这个可计算条件。

[根对逃逸与标准轨道趋向无穷](ResetRotation.md#用三个相邻根检查轨道拼接)：`root_pair_escape_iff_standard_escape` 给出严格双向迁移；`avoids_one_iff_long_period_or_standard_escape` 把反例的非周期一支改写成标准时间里的趋向无穷。

[根对射线图无限标签流的总判据](ResetRotation.md#用三个相邻根检查轨道拼接)：`collatz_iff_grafted_infinite_labels_eventually_one` 把标准考拉兹猜想等价地迁移为：每条在根对射线图中确实可实现的无限标签流，最终标签全为 1。实现性由 `GraftedWordSteps` 明确约束；提升数位 `oddPrefixCarry` 负责证明对应，不把任意标签序列当作轨道。

[点态图可达性与无限标签流判据](ResetRotation.md#用三个相邻根检查轨道拼接)：`grafted_reaches_two_iff_infinite_labels_eventually_one` 进一步消去中间的考拉兹量词：根对图每个顶点可达 `graftedTwo`，恰好等价于每条图中可实现的无限标签流最终全为 1。

[短周期尾的标签刚性](ResetRotation.md#用三个相邻根检查轨道拼接)：`oddWordPath_two_iff_all_one` 证明从 2 出发又回到 2 的标签字只能全为 1；结合六边闭路排除，`periodic_grafted_tail_labels_all_one` 证明任何图中可实现、周期不超过六边的尾字都只能由 1 组成。

[七边闭路排除及其独立复算](ResetRotation.md#用三个相邻根检查轨道拼接)：`oddWordCycleStart_seven_eq_two` 用标签总和及仿射偏移界把七边起点限制在 300 以下，仅对小起点用 Lean 内核计算；`graftedSteps_closed_seven_eq_two` 将排除迁移到根对射线图。`scripts/check-cycle-seven.py` 独立枚举 31,824 个标签字并用整数考拉兹复走唯一候选；它是复算，不是 Lean 证明的前提。

[十六边闭路排除与沿途高度下界](ResetRotation.md#用三个相邻根检查轨道拼接)：`oddWordPath_floor_gain` 把每边的高度约束合成为整段乘法不等式；`oddWordCycleStart_sixteen_eq_two` 只核验字长和标签总和的组合，并复用 300 以下起点已回到标准三循环的证书；`graftedSteps_closed_sixteen_eq_two` 将结论迁移至根对射线图。

[保留中间状态的相位世界](ResetRotation.md#用三个相邻根检查轨道拼接)：`foldPhaseValue_eq_citer` 用约瑟夫取整迭代和倍增恢复折半段里的每个标准时刻。`foldWorld_has_nontrivial_seam` 认证从 14 起的第 3 步和从 22 起的第 1 步必须黏合。`foldWorldEquivPositive` 与 `foldWorldStep_iff_read` 分别证明黏合后覆盖且不重算正整数，以及完整保持标准单步。这是报三取整和标准考拉兹之间的共同状态图；不声称所有报数参数或所有约瑟夫圆环过程都已统一。

[实际圆环到相位世界：首圈幸存座号](ResetRotation.md#用三个相邻根检查轨道拼接)：`firstSweepSurvivor_iff` 精确刻画尚未绕回的一次扫圈；`foldPhase_firstSweep_three` 证明每个加速奇轮的标准中间偶点与末点可由同一原座号读出；`firstSweep_clock_parameter_rigid` 说明固定这套读法时只有报三适用于所有奇排名。偶排名和第二圈不在这个对应内。

[完整两步轨迹仍不能恢复回绕淘汰](ResetRotation.md#用三个相邻根检查轨道拼接)：圈长 4 与 5 都给出奇排名 3、原座 4，因而读到同一段 `3→10→5`，但报三绕回后的下一淘汰分别是原座 2 和 1。`no_next_deletion_from_odd_phase_alone` 严格排除了只用这段轨迹恢复淘汰的办法。若尚有至少两名幸存者且未再次绕回，`firstDeletionAfterWrap_iff` 证明余数 `N%q` 和存活范围精确决定这一次淘汰。

**座号桥的三条验收线。** [主线总览](../RESEARCH.md#有限粘合回绕与无限实现)：[层号加余量](https://github.com/op15066212/josephus-collatz-bridge/blob/86078f1641fc4d8403bf9ad27de4c8b16593af35/JosephusOrbitChart.lean#L96)才能双向恢复考拉兹高度，[合流](https://github.com/op15066212/josephus-collatz-bridge/blob/86078f1641fc4d8403bf9ad27de4c8b16593af35/JosephusOrbitChart.lean#L131)与[逆层](https://github.com/op15066212/josephus-collatz-bridge/blob/86078f1641fc4d8403bf9ad27de4c8b16593af35/JosephusOrbitChart.lean#L236)使用该坐标；圆环回绕则保留旋转后的幸存排名列。对无限符号分支，[任意深度存在统一有界的正整数前缀实现](https://github.com/op15066212/josephus-collatz-bridge/blob/86078f1641fc4d8403bf9ad27de4c8b16593af35/JosephusOrbitChart.lean#L181)是有固定正整数起点的充要条件。

[有限淘汰的倒放](https://github.com/op15066212/josephus-collatz-bridge/blob/48819e934c904b76a7f1c8e7d27dbc22acf382a9/JosephusCircleRecovery.lean#L101)、[完整记录唯一恢复](https://github.com/op15066212/josephus-collatz-bridge/blob/48819e934c904b76a7f1c8e7d27dbc22acf382a9/JosephusCircleRecovery.lean#L149)与[首圈后游标恢复](https://github.com/op15066212/josephus-collatz-bridge/blob/48819e934c904b76a7f1c8e7d27dbc22acf382a9/JosephusCircleRecovery.lean#L158)。复现：`lake build JosephusCircleRecovery`、`python -B scripts/check-josephus-orbit-chart.py`。

[两项首圈摘要](https://github.com/op15066212/josephus-collatz-bridge/blob/d911ff5fc08de650d8bba0e2fde0953467c2f802/JosephusCircleRecovery.lean#L306)和[完整后续观测](https://github.com/op15066212/josephus-collatz-bridge/blob/d911ff5fc08de650d8bba0e2fde0953467c2f802/JosephusCircleRecovery.lean#L285)具有相同且精确的圈长碰撞分类。复现：`lake build JosephusCircleRecovery`、`python -B scripts/check-josephus-orbit-chart.py`。

[实际下一淘汰的排名公式](https://github.com/op15066212/josephus-collatz-bridge/blob/96bced9e85c1e68a5ae629dfb61a6bd4844a43ee/JosephusCircleRecovery.lean#L318)与[用下一位出局者恢复圈长的精确边界](https://github.com/op15066212/josephus-collatz-bridge/blob/96bced9e85c1e68a5ae629dfb61a6bd4844a43ee/JosephusCircleRecovery.lean#L416)。复现：`lake build JosephusCircleRecovery`、`python -B scripts/check-josephus-orbit-chart.py`。

[首圈摘要的算术解码](https://github.com/op15066212/josephus-collatz-bridge/blob/cefcd546369675da0120a876ccba6177370c7326/JosephusCircleRecovery.lean#L443)、[候选集精确性](https://github.com/op15066212/josephus-collatz-bridge/blob/cefcd546369675da0120a876ccba6177370c7326/JosephusCircleRecovery.lean#L508)及[恢复整个首圈后状态](https://github.com/op15066212/josephus-collatz-bridge/blob/cefcd546369675da0120a876ccba6177370c7326/JosephusCircleRecovery.lean#L526)。复现：`lake build JosephusCircleRecovery`、`python -B scripts/check-josephus-orbit-chart.py`。

[摘要真实性的充要条件](https://github.com/op15066212/josephus-collatz-bridge/blob/3162d59110a5b39bb39a94d87476e36983845ed4/JosephusCircleRecovery.lean#L593)与[奇数相位读出的联合判据](https://github.com/op15066212/josephus-collatz-bridge/blob/3162d59110a5b39bb39a94d87476e36983845ed4/JosephusCircleRecovery.lean#L608)。复现：`lake build JosephusCircleRecovery`、`python -B scripts/check-josephus-orbit-chart.py`。

[复用首圈排名表的逐轨道容量条件](https://github.com/op15066212/josephus-collatz-bridge/blob/593db6c51aec73d576e6a9a4a9657e44a7c630b9/JosephusCircleRecovery.lean#L657)、[最终周期等价](https://github.com/op15066212/josephus-collatz-bridge/blob/593db6c51aec73d576e6a9a4a9657e44a7c630b9/JosephusCircleRecovery.lean#L719)及[最小圈长](https://github.com/op15066212/josephus-collatz-bridge/blob/593db6c51aec73d576e6a9a4a9657e44a7c630b9/JosephusCircleRecovery.lean#L743)。复现：`lake build JosephusCircleRecovery`、`python -B scripts/check-josephus-orbit-chart.py`。

[奇座图与标准首返时钟](https://github.com/op15066212/josephus-collatz-bridge/blob/ea57957bc9298e3d11d495ce6eb6bfcc8b1836a4/JosephusCircleRecovery.lean#L816)、[逆向奇偶规则](https://github.com/op15066212/josephus-collatz-bridge/blob/ea57957bc9298e3d11d495ce6eb6bfcc8b1836a4/JosephusCircleRecovery.lean#L862)和[圆环限制律](https://github.com/op15066212/josephus-collatz-bridge/blob/ea57957bc9298e3d11d495ce6eb6bfcc8b1836a4/JosephusCircleRecovery.lean#L878)。复现：`lake build JosephusCircleRecovery`、`python -B scripts/check-josephus-orbit-chart.py`。

[图路与有限标准轨道的充要条件](https://github.com/op15066212/josephus-collatz-bridge/blob/a9fa66cad6d8828cb94937854e65a55f1b26ddde/JosephusCircleRecovery.lean#L1040)、[闭路时间](https://github.com/op15066212/josephus-collatz-bridge/blob/a9fa66cad6d8828cb94937854e65a55f1b26ddde/JosephusCircleRecovery.lean#L1055)与[最小圈长](https://github.com/op15066212/josephus-collatz-bridge/blob/a9fa66cad6d8828cb94937854e65a55f1b26ddde/JosephusCircleRecovery.lean#L1084)。复现：`lake build JosephusCircleRecovery`、`python -B scripts/check-josephus-orbit-chart.py`。

[时钟窗内的重复见证](https://github.com/op15066212/josephus-collatz-bridge/blob/9fdbf583c694da5f7ddbc93d9edf299fc119aee5/JosephusCircleRecovery.lean#L1179)、[越界的有限充要条件](https://github.com/op15066212/josephus-collatz-bridge/blob/9fdbf583c694da5f7ddbc93d9edf299fc119aee5/JosephusCircleRecovery.lean#L1226)及[从摘要判断整轨道的检查器](https://github.com/op15066212/josephus-collatz-bridge/blob/9fdbf583c694da5f7ddbc93d9edf299fc119aee5/JosephusCircleRecovery.lean#L1290)。复现：`lake build JosephusCircleRecovery`、`python -B scripts/check-josephus-orbit-chart.py`。

[首次越界的两步出口](https://github.com/op15066212/josephus-collatz-bridge/blob/9edbb791bbcbfd49a092ff9c5b5fcb62bf74b958/JosephusCircleRecovery.lean#L1340)、[出口计数](https://github.com/op15066212/josephus-collatz-bridge/blob/9edbb791bbcbfd49a092ff9c5b5fcb62bf74b958/JosephusCircleRecovery.lean#L1392)及[无出口与所有圈内起点留在圈内的等价](https://github.com/op15066212/josephus-collatz-bridge/blob/9edbb791bbcbfd49a092ff9c5b5fcb62bf74b958/JosephusCircleRecovery.lean#L1468)。复现：`lake build JosephusCircleRecovery`、`python -B scripts/check-josephus-orbit-chart.py`。

[可达状态的精确三分类](https://github.com/op15066212/josephus-collatz-bridge/blob/fad8ec0cd908856b318623adf40bc6f090b72196/JosephusCircleRecovery.lean#L1361)、[状态计数](https://github.com/op15066212/josephus-collatz-bridge/blob/fad8ec0cd908856b318623adf40bc6f090b72196/JosephusCircleRecovery.lean#L1410)及[缩短后的越界判据](https://github.com/op15066212/josephus-collatz-bridge/blob/fad8ec0cd908856b318623adf40bc6f090b72196/JosephusCircleRecovery.lean#L1517)。复现：`lake build JosephusCircleRecovery`、`python -B scripts/check-josephus-orbit-chart.py`（独立复算 11,677 个圈长与状态组合及 4,755 个起点与圈长组合）。

[峰值的模 18 座号约束](https://github.com/op15066212/josephus-collatz-bridge/blob/22609eb9b081de011362899f03bf13c3d21404b3/JosephusCircleRecovery.lean#L1780)、[有限周期检查](https://github.com/op15066212/josephus-collatz-bridge/blob/22609eb9b081de011362899f03bf13c3d21404b3/JosephusCircleRecovery.lean#L1983)及[检查为否与留圈后到 1 的等价](https://github.com/op15066212/josephus-collatz-bridge/blob/22609eb9b081de011362899f03bf13c3d21404b3/JosephusCircleRecovery.lean#L2053)。复现：`lake build JosephusCircleRecovery`、`python -B scripts/check-josephus-orbit-chart.py`。

[余数类排除见证](https://github.com/op15066212/josephus-collatz-bridge/blob/a4c0624848d1b5df1034790fbbe75051fbca794b/JosephusCircleRecovery.lean#L2033)、[87 类计数](https://github.com/op15066212/josephus-collatz-bridge/blob/a4c0624848d1b5df1034790fbbe75051fbca794b/JosephusCircleRecovery.lean#L2067)、[筛后周期检查](https://github.com/op15066212/josephus-collatz-bridge/blob/a4c0624848d1b5df1034790fbbe75051fbca794b/JosephusCircleRecovery.lean#L2077)、[猜想的两条件等价](https://github.com/op15066212/josephus-collatz-bridge/blob/a4c0624848d1b5df1034790fbbe75051fbca794b/JosephusCircleRecovery.lean#L2212)。复现：`lake build JosephusCircleRecovery`、`python -B scripts/check-josephus-orbit-chart.py`。

[越界区间](https://github.com/op15066212/josephus-collatz-bridge/blob/5140e3ed19a65f2b700f0de03e10018be8864e9a/JosephusCircleRecovery.lean#L2266)、[区间分割](https://github.com/op15066212/josephus-collatz-bridge/blob/5140e3ed19a65f2b700f0de03e10018be8864e9a/JosephusCircleRecovery.lean#L2397)、[最小覆盖圈的余数约束](https://github.com/op15066212/josephus-collatz-bridge/blob/5140e3ed19a65f2b700f0de03e10018be8864e9a/JosephusCircleRecovery.lean#L2419)及[无覆盖与趋于无穷的等价](https://github.com/op15066212/josephus-collatz-bridge/blob/5140e3ed19a65f2b700f0de03e10018be8864e9a/JosephusCircleRecovery.lean#L2339)。复现：`lake build JosephusCircleRecovery`、`python -B scripts/check-josephus-orbit-chart.py`；独立复算 8,515 个起点与圈长组合和 257 个正时刻记录区间。

[最小圈长的拼接公式](https://github.com/op15066212/josephus-collatz-bridge/blob/211100fd9133b1cb6ec421722676a5ba3dfc59e8/JosephusCircleRecovery.lean#L2450)、[合流后的首次越界等价](https://github.com/op15066212/josephus-collatz-bridge/blob/211100fd9133b1cb6ec421722676a5ba3dfc59e8/JosephusCircleRecovery.lean#L2481)与[前缀条件反例](https://github.com/op15066212/josephus-collatz-bridge/blob/211100fd9133b1cb6ec421722676a5ba3dfc59e8/JosephusCircleRecovery.lean#L2523)。复现：`lake build JosephusCircleRecovery`、`python -B scripts/check-josephus-orbit-chart.py`；独立核对 2,496 次容量切分、1,491 组移时越界比较。

[重复后的状态代表](https://github.com/op15066212/josephus-collatz-bridge/blob/59c134879489a387790bc67e6f076a36cb3d6682/JosephusCircleRecovery.lean#L2530)、[最小覆盖圈判据](https://github.com/op15066212/josephus-collatz-bridge/blob/59c134879489a387790bc67e6f076a36cb3d6682/JosephusCircleRecovery.lean#L2547)、[到达 1 的判据](https://github.com/op15066212/josephus-collatz-bridge/blob/59c134879489a387790bc67e6f076a36cb3d6682/JosephusCircleRecovery.lean#L2570)及[首次重复的唯一性与步数界](https://github.com/op15066212/josephus-collatz-bridge/blob/59c134879489a387790bc67e6f076a36cb3d6682/JosephusCircleRecovery.lean#L2583)。复现：`lake build JosephusCircleRecovery`、`python -B scripts/check-josephus-orbit-chart.py`；独立核对 129 个首次重复证书及 387 个圈长边界实例。

[有界碰撞搜索的规范](https://github.com/op15066212/josephus-collatz-bridge/blob/39e32f14ebfb07a21e9f675e8fa23ceefacd59bb/JosephusCircleRecovery.lean#L2632)、[圈覆盖失败的判据](https://github.com/op15066212/josephus-collatz-bridge/blob/39e32f14ebfb07a21e9f675e8fa23ceefacd59bb/JosephusCircleRecovery.lean#L2686)、[证书正确性](https://github.com/op15066212/josephus-collatz-bridge/blob/39e32f14ebfb07a21e9f675e8fa23ceefacd59bb/JosephusCircleRecovery.lean#L2695)及[内核验证实例](https://github.com/op15066212/josephus-collatz-bridge/blob/39e32f14ebfb07a21e9f675e8fa23ceefacd59bb/JosephusCircleRecovery.lean#L2709)。复现：`lake build JosephusCircleRecovery`、`lake env lean Audit.lean`。

[最小覆盖圈的模 18 限制](https://github.com/op15066212/josephus-collatz-bridge/blob/400f1fd8465ca527b070a6d5092b5a41d6a92818/JosephusCircleRecovery.lean#L2717)、[缩圈判定](https://github.com/op15066212/josephus-collatz-bridge/blob/400f1fd8465ca527b070a6d5092b5a41d6a92818/JosephusCircleRecovery.lean#L2755)及[内核验证实例](https://github.com/op15066212/josephus-collatz-bridge/blob/400f1fd8465ca527b070a6d5092b5a41d6a92818/JosephusCircleRecovery.lean#L2798)。复现：`lake build JosephusCircleRecovery`、`python -B scripts/check-josephus-orbit-chart.py`；独立比较 4,071 个缩圈实例。

[固定圈首返判据](https://github.com/op15066212/josephus-collatz-bridge/blob/4a46e8f3fe7cdf11dba2924a44e1e4811a2dd8c9/JosephusCircleRecovery.lean#L2813)、[覆盖存在性的双向传递](https://github.com/op15066212/josephus-collatz-bridge/blob/4a46e8f3fe7cdf11dba2924a44e1e4811a2dd8c9/JosephusCircleRecovery.lean#L2832)和[最小无覆盖起点的六类限制](https://github.com/op15066212/josephus-collatz-bridge/blob/4a46e8f3fe7cdf11dba2924a44e1e4811a2dd8c9/JosephusCircleRecovery.lean#L2904)。复现：`lake build JosephusCircleRecovery`、`lake env lean Audit.lean`。

**[逆层的前两大起点可以直接读出](https://github.com/op15066212/josephus-collatz-bridge/blob/f8ae0524b27fca07deac91fe40f7cac6a31a6e0d/JosephusOrbitChart.lean#L376)。** 固定正整数终点 `y` 和加速深度 `n`，考察恰走 `n` 步到 `y` 的所有起点（不要求首次到达）。最大值是 `M=2^n·y`，由全折半路径实现；[其余起点都严格小于 `M/3`](https://github.com/op15066212/josephus-collatz-bridge/blob/f8ae0524b27fca07deac91fe40f7cac6a31a6e0d/JosephusOrbitChart.lean#L252)。[若 `3 | y`，每一层只有最大项](https://github.com/op15066212/josephus-collatz-bridge/blob/f8ae0524b27fca07deac91fe40f7cac6a31a6e0d/JosephusOrbitChart.lean#L302)；若 `3 ∤ y` 且 `n ≥ 2`，第二大值恰为 `⌊M/3⌋`。证明把末端的 `n−2` 步选为折半，再依剩余类构造前两步，达到上界。例如终点 5 的第二逆层是 `{6,20}`。

[逆层可在任意指定深度处分成互不重叠的部分](https://github.com/op15066212/josephus-collatz-bridge/blob/f8ae0524b27fca07deac91fe40f7cac6a31a6e0d/JosephusOrbitChart.lean#L405)：每个起点的中间状态唯一。不同历史后来相遇，不会让同一起点在同一分层中被重复计数。以上结果均不假设考拉兹猜想；独立脚本逐轨道核对了 864 个逆层。

[固定步数逆层的精确平移](https://github.com/op15066212/josephus-collatz-bridge/blob/b6c5f0c0a5fd15f22c59e1b5c507e84a443aef2a/JosephusOrbitChart.lean#L470)与[模 3 不足的反例](https://github.com/op15066212/josephus-collatz-bridge/blob/b6c5f0c0a5fd15f22c59e1b5c507e84a443aef2a/JosephusOrbitChart.lean#L511)均经 Lean 核验。复现：`lake build JosephusOrbitChart`、`python -B scripts/check-josephus-orbit-chart.py`。

[全奇逆层及其最小非空性周期](https://github.com/op15066212/josephus-collatz-bridge/blob/349099201a491968a86ad4197c845eb868e73ad5/JosephusOrbitChart.lean#L587)已形式化，并有[座号坐标唯一性](https://github.com/op15066212/josephus-collatz-bridge/blob/349099201a491968a86ad4197c845eb868e73ad5/JosephusOrbitChart.lean#L606)。复现：`lake build JosephusOrbitChart`、`python -B scripts/check-josephus-orbit-chart.py`。

[共同块号与精确余数分解](https://github.com/op15066212/josephus-collatz-bridge/blob/aa7d147c4d79f21d0f6f6db9334caefff3a38bd4/JosephusOrbitChart.lean#L663)、[按块号判下降](https://github.com/op15066212/josephus-collatz-bridge/blob/aa7d147c4d79f21d0f6f6db9334caefff3a38bd4/JosephusOrbitChart.lean#L690)已形式化。复现：`lake build JosephusOrbitChart`、`python -B scripts/check-josephus-orbit-chart.py`。

[有限代表的规范拼接](https://github.com/op15066212/josephus-collatz-bridge/blob/5b71b14d45594684cf4134b45dce79c8f25b9619/JosephusOrbitChart.lean#L746)与[对齐数字的唯一性](https://github.com/op15066212/josephus-collatz-bridge/blob/5b71b14d45594684cf4134b45dce79c8f25b9619/JosephusOrbitChart.lean#L714)均经 Lean 核验。复现：`lake build JosephusOrbitChart`、`python -B scripts/check-josephus-orbit-chart.py`。

[规范拼接进位等式](https://github.com/op15066212/josephus-collatz-bridge/blob/78f5e38a7713b6d21be4680e44a42258a5eb76a6/JosephusOrbitChart.lean#L779)及[两种括号的代表相同](https://github.com/op15066212/josephus-collatz-bridge/blob/78f5e38a7713b6d21be4680e44a42258a5eb76a6/JosephusOrbitChart.lean#L834)均经 Lean 核验。复现：`lake build JosephusOrbitChart`、`python -B scripts/check-josephus-orbit-chart.py`。

[回返必为收缩型](https://github.com/op15066212/josephus-collatz-bridge/blob/8aa53e9f340bbc9604c03b63c8cfdef3a85bb262/JosephusOrbitChart.lean#L881)，[正回返的精确整除判据](https://github.com/op15066212/josephus-collatz-bridge/blob/8aa53e9f340bbc9604c03b63c8cfdef3a85bb262/JosephusOrbitChart.lean#L914)及[座号中的唯一性](https://github.com/op15066212/josephus-collatz-bridge/blob/8aa53e9f340bbc9604c03b63c8cfdef3a85bb262/JosephusOrbitChart.lean#L959)均经 Lean 核验。复现：`lake build JosephusOrbitChart`、`python -B scripts/check-josephus-orbit-chart.py`。

[可执行扫描的任意高度完备性](https://github.com/op15066212/josephus-collatz-bridge/blob/c279502aa70234ed661a135975d7187e3682c89a/JosephusOrbitChart.lean#L1105)与[1 至 12 步的内核证书](https://github.com/op15066212/josephus-collatz-bridge/blob/c279502aa70234ed661a135975d7187e3682c89a/JosephusOrbitChart.lean#L1120)。复现：`lake build JosephusOrbitChart`、`lake env lean Audit.lean`。

[完整圆环模型与首圈分解](ResetRotation.md#用三个相邻根检查轨道拼接)：`circleRun_partition` 与 `circleRun_complete` 保证淘汰历史无额外座号且最终只余一人；`circleRun_firstSweep` 证明一般报数下的首圈及续报位置，`circleRun_wrap_obstruction` 在完整历史中验证两个小反例。未把后续各圈等同于标准考拉兹。

[首圈以后的有序排名压缩](ResetRotation.md#用三个相邻根检查轨道拼接)：`circleRun_after_firstSweep` 证明缩圈后按旋转排名继续计算，再映回原座号，保留任意长淘汰记录及剩余顺序。`equal_wrap_remainders_different_later_victims` 证明只记首圈奇相位和回绕余数不够，即使回绕后第一淘汰相同也不够。

[同一个实际圆环内的多圈相位读法](ResetRotation.md#用三个相邻根检查轨道拼接)：`firstSweepSeat_three_shift_two` 给出跨圈共用的减二坐标；`circleRun_one_circle_reads_collatz` 在圈长可连续整除 3、全奇前缀及足够幸存者的条件下保留每个对应的偶数时刻。另有去掉全奇前提的 9 人圈反例。

[自选排名读取任意有限奇偶前缀](ResetRotation.md#用三个相邻根检查轨道拼接)：`circleClockTrace` 按上一轮读数选名次，按回收座号解码下一状态和时钟；循环本身不调用考拉兹迭代。`circleClockTrace_spec` 在同一个对齐圆环中同时核验可读性、状态和计时。没有建立不限圈长的回绕对应。

**动态名次的完整标准时语义。** [`circleClockTrace_spec`](https://github.com/op15066212/josephus-collatz-bridge/blob/b9cc05406ee07a02bd01fb1227def117638583f6/ChainReadingCollatz.lean#L3339)证明：同一固定期限圆环的递归读数在第 (j) 轮恰返回 ((operatorname{citer}(j+operatorname{oddCount}(j,x),x),,j+operatorname{oddCount}(j,x)))。第一分量是标准 Collatz 状态，第二分量是精确标准时间；证明过程不调用 Collatz 收敛假设。它把“约瑟夫读数”与“考拉兹时钟”组成了严格的有限时域关系，但没有把有限期限提升成无限固定圆环。

**嵌套圆环的函子式前缀关系。** [`circleRun_horizon_prefix`](https://github.com/op15066212/josephus-collatz-bridge/blob/4abca6c6dc326df56a7d1738195443fce06333c8/ChainReadingCollatz.lean#L3389)不借助考拉兹计算，证明共同圈次下，较大对齐圆环的幸存名单前缀恰等于较小圆环的完整幸存名单；[`circleRun_realizes_every_standard_time`](https://github.com/op15066212/josephus-collatz-bridge/blob/4abca6c6dc326df56a7d1738195443fce06333c8/ChainReadingCollatz.lean#L3525)再把每个正标准时刻实现为稳定圈次和块内位置。这是对齐族上的一致模型，不是一般回绕或收敛结论。

[固定尾长的真实回绕](ResetRotation.md#用三个相邻根检查轨道拼接)：`circleRun_tailThree_length` 核验扫描人数，`circleRun_tailThree_at_rank` 核验回绕后的原座号；`tailThree_shift_rigid` 证明平移原点唯一；`circleRun_tailThree_every_standard_time` 在两个非零尾长族中也覆盖全部标准时刻。

[可变尾长与容量边界](ResetRotation.md#用三个相邻根检查轨道拼接)：`circleRun_residualThree_at_rank` 给出每一圈真实回绕下的精确原座号；`threeTailWord_surjective` 核验任意尾长词可实现；`circleRun_residualThree_every_standard_time` 给出各剩余类足够大圆环的标准时刻读法。`circleRun_residualThree_varying_example` 对照同尾长但容量不同的两圈。

[尾长唯一分类与精确最小圈长](ResetRotation.md#用三个相邻根检查轨道拼接)：`threeTailWord_eq_iff` 给出同尾长词的充要同余条件，`residualMinimumBulk_least` 刻画可读容量的最小值；`residualCircleRead_all_wraps_iff` 与 `threeTailWord_max_residual` 把所有回绕词的统一容量核验缩到一个尾长词。

[有限图族的逆边并正好恢复标准逆图](ResetRotation.md#用三个相邻根检查轨道拼接)：`residualPredecessor_full_branch_iff` 判定奇逆支在随容量增长的并图中是否存在；`residualPredecessor_even_branch_exists` 保证每个目标最终都有偶逆支。因各有限圆只删容量不足的边，所有容量圆环的并图恰等于经典的加速考拉兹逆图。

[两条边共用一只 41 人圆环的精确示例](ResetRotation.md#用三个相邻根检查轨道拼接)：期限 2、尾长 5，边 `3→5` 和 `5→8` 的逐边阈值分别为 3 与 4；最小共同 bulk 为 4。

[有界前缀可在 bulk 1 的圆环中读出](ResetRotation.md#用三个相邻根检查轨道拼接)：若前 K 个加速状态均不超过 M 且 M+2≤2^K，则零尾长、bulk 1 的 (3^K) 人圆环能读出整个前缀。这个条件性结果不是循环存在证据，但警告不能用“有限圆环逐圈删除”来排除假想的有界循环。

[有界轨道的所有足够长前缀都只需 bulk 1](ResetRotation.md#用三个相邻根检查轨道拼接)：这是条件式，前提正是整条加速轨道有统一状态上界 M；所得圆环人数仍随期限 K 变成 (3^K)。

[有限边图的精确最小共同容量](ResetRotation.md#用三个相邻根检查轨道拼接)：每条边有一个由回绕尾长、轮次与输入状态决定的整数阈值；有限边表的共同最小 bulk 是这些逐边阈值的最大值。

[有限边图在同一容量下同时实现](ResetRotation.md#用三个相邻根检查轨道拼接)：`residualPredecessor_finite_graph_iff` 对有限的层标记边表作充要刻画；这不只是逐边取并，而是一个容量同时实现整个有限图。

[有限圆环逆图的容量截断](ResetRotation.md#用三个相邻根检查轨道拼接)：`residualPredecessor_iff` 将原座号排名和加速映射逆支合并；`residualPredecessor_has_two_iff` 精确定位第二个前驱出现的容量门槛。

同一结论由 `graftedSteps_closed_six_eq_two` 迁移到根对射线图：一至六条边的闭路解码只能从 2 出发。

[短闭路分类迁移到根对射线图](ResetRotation.md#用三个相邻根检查轨道拼接)：`graftedSteps_closed_short_eq_two` 将带标签的有限分类用于整张约瑟夫根对射线图。

[任意非空闭路与标签字的双向对应](ResetRotation.md#用三个相邻根检查轨道拼接)：`graftedSteps_closed_iff_cycle_word` 保留闭路长度和起点，并允许把标签判定器的结果译回约瑟夫根对射线图。

[换闭路起点等于旋转标签字](ResetRotation.md#用三个相邻根检查轨道拼接)：`oddWordCycleStart_rotate` 保留切口状态，`oddWordCycleStart_rotate_iff` 证明接受性与切口无关。

[重复标签字不产生新闭路](ResetRotation.md#用三个相邻根检查轨道拼接)：`oddWordCycleStart_power_eq_some` 证明重复任意正次数既不改变接受性，也不改变闭路起点。

[同一标签块重复的位移限制](ResetRotation.md#用三个相邻根检查轨道拼接)：`oddWordPath_repeat_dvd_first_displacement` 给出首块位移的分母幂整除条件；`oddWordPath_repeat_forever_closed` 用它证明无限重复必从首块起闭合。

[考拉兹反例的两类障碍](ResetRotation.md#用三个相邻根检查轨道拼接)：`collatz_iff_excludes_root_obstructions` 把全局猜想等价地拆成排除长非平凡周期与排除约瑟夫根对逃逸两项；两项均未得到证明。

[小标签尾段必到 2](ResetRotation.md#用三个相邻根检查轨道拼接)：`exists_vertex_two_of_odd_labels_eventually_le_one` 证明最终只有 0 或 1 标签足以收敛；`infinitely_often_odd_labels_ge_two_of_avoids_one` 给出反例轨道的必要条件。

[两条折半边的合计预算](ResetRotation.md#用三个相邻根检查轨道拼接)：`two_fold_edges_descend_of_ne_two` 给出除 2 外的严格下降，`exists_vertex_two_of_two_fold_edge_budget` 证明分段端点必到 2；`two_fold_edge_budget_four_counterexample` 反驳将严格下降界放宽到预算 4。

[四条折半边的合计预算](ResetRotation.md#用三个相邻根检查轨道拼接)：`four_fold_word_descend_of_ne_two` 将非下降情形压至有限起点，再由 Lean 内核验算；`exists_vertex_two_of_four_fold_edge_budget` 给出尾段到 2 的充分条件，另有局部上升的明确实例。

[参数化折半预算核验器](ResetRotation.md#用三个相邻根检查轨道拼接)：`foldBudgetCheck_descend` 统一传递解析界与有限检查；`five_fold_word_descend_of_ne_two` 验收五边预算 8。

[核验预算在整条轨道上的推论](ResetRotation.md#用三个相邻根检查轨道拼接)：`infinitely_often_exceeds_foldBudgetCheck` 证明避开 1 的轨道，在任意对齐方式下都有无穷多个超预算块。

[尾段最小状态处同时超越全部核验预算](ResetRotation.md#用三个相邻根检查轨道拼接)：`exists_tail_minimum_exceeds_all_foldBudgets` 先选一个共同起点，再对所有通过核验的参数量化。

[标准奇偶步数与净倍率的迁移](ResetRotation.md#用三个相邻根检查轨道拼接)：`oddWordPath_standard_counts` 同时保存端点和奇偶步数；`odd_label_prefix_gain_escapes` 将 `OrbitMass.escape` 迁移到非周期标签前缀。

[前缀净倍率与标签非最终周期的充要条件](ResetRotation.md#用三个相邻根检查轨道拼接)：`odd_label_prefix_gain_escapes_iff` 用折半状态有界和非负仿射偏移证明反向，不需要模三非零。

[任意尾部窗口共用的倍数误差界](ResetRotation.md#用三个相邻根检查轨道拼接)：`tail_window_compare` 用倒数和的尾部控制任意长度；`odd_label_tail_window_compare` 把不等式迁移到标签非最终周期的实际折半窗口。上界本身不保证首降。

[标签字的仿射拼接律](ResetRotation.md#用三个相邻根检查轨道拼接)：`oddWordGain_append`、`oddWordDen_append` 与 `oddWordOffset_append` 分别给出增益、分母与偏移的精确合成；净倍率乘法直接复用前两式。

[归一化高度的两种极限](ResetRotation.md#用三个相邻根检查轨道拼接)：`oddLabelScaledHeight_add` 给出任意窗口的精确增量；`oddLabelScaledHeight_strictMono` 对所有实际轨道成立。`oddLabelScaledHeight_tendsto_iff` 刻画标签非最终周期，`oddLabelScaledHeight_tendsto_atTop` 刻画最终周期时的发散方向。此判据不排除任何一支。

[倒净倍率级数](ResetRotation.md#用三个相邻根检查轨道拼接)：`oddLabelScaledHeight_succ` 算出单边增量，`oddLabelScaledHeight_eq_sum` 将其累加到任意有限前缀；对真实轨道，`oddLabel_invGain_summable_iff` 证明该级数可求和恰好等价于标签不最终周期。

[倒净倍率可求和但不可实现的标签流](ResetRotation.md#用三个相邻根检查轨道拼接)：`constant_two_invGain_summable_not_realized` 验证恒二标签的每个有限前缀都可实现，且其倒净倍率级数收敛，但不存在实现整个标签流的正偶轨道。

[恒二标签的最小起点](ResetRotation.md#用三个相邻根检查轨道拼接)：`constant_two_least_start` 证明长度 n≥1 的前缀的最小正偶起点恰为 2·8ⁿ−10。有限证据并非缺失，而是它所需的最小见证随 n 无界增长。

[非周期的不可实现标签流](ResetRotation.md#用三个相邻根检查轨道拼接)：`exists_aperiodic_unrealizable_summable_labels` 构造严格递增的标签流，每个有限前缀都有正偶实现，倒净倍率级数收敛，但整条流没有共同起点。

[二字母表上的非周期不可实现流](ResetRotation.md#用三个相邻根检查轨道拼接)：`exists_binary_aperiodic_unrealizable_labels` 将标签限制为 2、3，仍同时满足非最终周期、各有限前缀可实现和倒净倍率级数收敛，但不存在共同正偶起点。

[每个有限长度上限的共同扩张起点](ResetRotation.md#用三个相邻根检查轨道拼接)：`oddWordPath_short_nondescending_bound` 给出只依赖字长上限的起点界；`exists_tail_minimum_short_gain` 用无重复与尾段最小值证明条件性的严格扩张。

[所有非空前缀共用一个扩张起点](ResetRotation.md#用三个相邻根检查轨道拼接)：`exists_tail_all_prefix_gain` 按累计净倍率而非状态值选尾段最小点；在标签不最终周期的真实轨道上，不需预设块长。

[同一扩张起点也是严格状态尾段最小点](ResetRotation.md#用三个相邻根检查轨道拼接)：`exists_tail_all_prefix_gain_and_rise` 由严格扩张和非负仿射偏移推出各后继状态都大于该起点。

[固定长度窗口最终全部收缩的周期判据](ResetRotation.md#用三个相邻根检查轨道拼接)：`odd_labels_periodic_iff_eventual_window_contraction` 将同长窗口的净倍率与实际轨道的最终周期性双向联系。

[变长收缩窗口的周期判据](ResetRotation.md#用三个相邻根检查轨道拼接)：`odd_labels_periodic_iff_eventual_some_window` 不要求各起点使用同样的窗口长度，也不要求长度有共同上界。

[最终周期分支的累计净倍率趋零](ResetRotation.md#用三个相邻根检查轨道拼接)：`odd_label_prefix_gain_tends_zero` 用闭路的收缩和有限余段控制所有前缀，而不仅是整周期的端点。
[变化的收缩块共享上界](ResetRotation.md#用三个相邻根检查轨道拼接)：`oddWordPath_le_source_iff` 给出精确不增长阈值；`odd_labels_periodic_of_bounded_affine_blocks` 在实际分段、各块收缩且阈值统一有界时排除根对逃逸。

[按字长和奇轮总数给出非下降起点界](ResetRotation.md#用三个相邻根检查轨道拼接)：`oddWordOffset_le_den_add_gain` 统一界定仿射偏移，`oddWordPath_nondescending_source_bound` 把每组收缩块的非下降检查缩成有限起点。

[共同仿射上界的反向构造](ResetRotation.md#用三个相邻根检查轨道拼接)：`odd_labels_periodic_iff_bounded_affine_blocks` 从最终周期构造严格递增的闭路分段，建立充要条件。

[全图上的双向归约](ResetRotation.md#用三个相邻根检查轨道拼接)：`collatz_iff_grafted_reaches_two` 将标准猜想等价为根对射线图上每个顶点都能到达 2 的坐标。仍未证明这一可达性。

[固定余类的障碍](ResetRotation.md#用三个相邻根检查轨道拼接)：`unit_next_mod_not_deterministic` 在模三非零折半图中为每个 m > 2 给出见证；`next_mod_not_deterministic` 是忘掉定义域限制后的推论。

[有限确定性编码的障碍](ResetRotation.md#用三个相邻根检查轨道拼接)：`finite_quotient_cannot_recognize_two` 证明若要求准确识别当前是否在折半状态 2，且编码与折半后继交换，则模三非零域已需要无限多编码状态。

[有限商的区分能力](ResetRotation.md#用三个相邻根检查轨道拼接)：`finite_unit_quotient_step_injective` 证明有限商后继为置换，`eventual_two_iff_all_finite_unit_quotients` 证明到 2 的点恰是与 2 在所有这类商中同码的点；分离非收敛点的二值标签使用可达性本身，不给出算法。

[有限上升与固定模板的边界](ResetRotation.md#用三个相邻根检查轨道拼接)：`arbitrarily_long_increasing_unit_folded_prefix` 允许前缀任意长，但起点随长度改变；`twice_odd_folded_prefix_divisibility` 和 `no_infinite_twice_odd_folded_template` 排除一个起点无限重复同一模板。

[固定模板的精确入口条件](ResetRotation.md#用三个相邻根检查轨道拼接)：`twice_odd_folded_prefix_iff` 给出连续 n 条两奇轮折半边的充要条件 2·8ⁿ ∣ x+10，补上仅有 8ⁿ 整除时丢掉的末点偶性。

[根对精确入度](ResetRotation.md#用三个相邻根检查轨道拼接)：`unit_predecessor_finset_card` 从全部前驱扣除唯一可能的三倍数前驱；`root_pair_predecessor_finset_card` 把有限前驱集连同其基数迁移到根对图。

[相邻根对逃逸](ResetRotation.md#用三个相邻根检查轨道拼接)：若模三非零的折半记录不最终周期，`root_pairs_escape_of_not_eventually_periodic` 证明相邻两根最终不会同时落入任何固定有界范围。不主张单根逃逸。

[标准猜想的双向归约](ResetRotation.md#用三个相邻根检查轨道拼接)：`ChainReading.collatz_iff_root_path_hits_one` 证明，正整数考拉兹猜想等价于所有合法无限报三根路径都出现根对 (1,1)。覆盖全部正起点；未证明根对必然出现。

[两根以下的循环排除](ResetRotation.md#只经过一两个链根的非平凡循环被排除)：纸笔证明根图的唯一自环与唯一二环，并用真实拼接条件排除二环。任何非平凡正整数循环至少经过三个链根；不排除更大循环或无界轨道。有限复算不替代全称证明。

[两步相连的首降](PairedDescent.md)：many_pairs 给出无界时差的构造，exact19 则刻画了指定首降对 (19,8) 的全部正奇数参数。后者不是把前者代入一个数：取 N=3 时，parameters 要求 32 整除 27q+1，而 q 除以 256 余 29 时，27q+1 除以 32 余 16。这一整类满足分类，却取不到该构造所需的参数。

[多位置构造](PairedClasses.md)的同余解类及其分离已形式化。轨道首降、统一阈值和一般余类数下界仍须查阅纸笔推导，不属于这七个新增入口。

| 项目 | 入口与证据 | 范围 | 不能推出 |
|---|---|---|---|
| 有限窗口桥 | WindowJosephus.lean；tight_bridge、first_mismatch_iff、no_rejoin_after_first | 给定有限奇偶前缀，判断同步长度、首次失配和差值 | 不推出所有轨道最终到达 1 |
| 错位时钟唯一汇合 | OffsetMerge.lean、docs/OffsetMerge.md、scripts/check-offset-merge.py；first_overlap；公开提交 fee3ef6 | 构造相差一步的起点族并确定有限前缀内唯一交汇点 | 不推出不同起点的一般永久相遇 |
| 首次失配对内的首降 | [PairDrop.lean](../PairDrop.lean#L192)、[复算](../scripts/check-pair-drop.py) | 该对内没有首次下降，当且仅当 x = 1 或 x 模 32 为 7、11、15、27、31 | 不是以后永不下降 |
| 有限长度停时计数修正 | [MultiExit.lean](../MultiExit.lean#L1312)、[分块公式](BlockCorrection.md) | 正起点、任意有限加速长度；`classify` 给出同余类初段，`corrected_count` 统计奇公差块 | 不推出所有轨道下降 |

更正：先前把有限修正误列为未发布。基线 [fee3ef6](https://github.com/op15066212/josephus-collatz-bridge/tree/fee3ef6) 已含源码和专题。半圈偶数偏移引理也已在 [CountRecovery.lean](../CountRecovery.lean#L85) 公开。
## B. 总仓已有、公开仓待回流

总仓 WindowJosephus.lean 的新增后段依赖总仓专用桥接模块，当前不把缺依赖源码片段伪装成可独立发布版本。

- hitOne_iff_eventually_three：到达 1 等价于合法纪录间隔序列最终恒为 3。
- `hitOne_iff_threes_cap` 要求段末相对于原点的倍率有统一上界；`hitOne_iff_long_threes` 要求段首是相对于原点的最低倍率纪录。两者都要求同一正起点上有任意长的三步纪录段，位置可变。
- orbit_coeff_cap、threes_unbounded_floor、hitOne_iff_threes_relative：固定无界轨道的相对倍率下界；仍不证明所有正整数轨道有界。
- ValleyBudget.lean 的 telescope、route_drop、bounded_start_iff、word_cycle_iff：分段记录的乘积预算和条件性下降判据，依赖较大本地闭包。

回流条件：补齐最小导入闭包，运行公开仓 Lean 构建、Audit.lean 公理审计和反例脚本；任何一步失败都保持待回流。

## C. 条件性结果与明确缺口


**已公开：局部条件下降。** 形式化命题 `BlockDescent.selected_drop` / `after_prefix`：四个模类的指定状态，或其带额外 `243x+287<256n` 预算的轨道前缀，保证 11 或 13 个标准步之一下降。缺口是轨道命中与预算覆盖。

**最小反例若命中四类，必须先越过精确高度门槛。** [least_selected_visit_height](https://github.com/op15066212/josephus-collatz-bridge/blob/ebf3966f56a0b0af4834584fe841d7b3bb50fce0/SelectedResidueDescent.lean#L125)证明：若 m 是最小反例且第 a 个加速状态落入四类之一，则必有 256m≤243·TcIter(a,m)+287。否则条件下降块会把轨道带到 m 以下，违背最小性。该必要条件仍允许轨道在高处命中，未证明排除。

**联合定理：条件下降端点有实际约瑟夫座位。** [`selected_descent_has_josephus_readout`](https://github.com/op15066212/josephus-collatz-bridge/blob/272eca06221941a7618fde065701a15a0825c85c/ChainReadingCollatz.lean#L4426)把子仓的四模类条件下降与同仓的标准时刻回绕读法合成：在选中模类条件与大小预算成立时，存在 (d\in\{11,13\}) 使 `citer (a+d) n < n`，且该下降端点对应报三圆环中的实际稳定幸存座位。圆环期限和人数随端点增长，不是固定圆环上的无限行走；轨道是否触发模类与预算仍未证明。

**触发缺口的形式化边界。** [`strict_drop_trigger_excludes_one`](https://github.com/op15066212/josephus-collatz-bridge/blob/09ff20115ad48b56377ce7b572f6ce6b9b50689e/ChainReadingCollatz.lean#L4439)对任意候选 trigger 谓词作一般性证明：若 trigger 为真就保证 citer 11 或 citer 13 严格下降，则它必须排除状态 1，因为精确端点分别是 2、4（[`terminal_one_11_13_endpoints`](https://github.com/op15066212/josephus-collatz-bridge/blob/09ff20115ad48b56377ce7b572f6ce6b9b50689e/ChainReadingCollatz.lean#L4456)）。已用 trigger 本身还证明：256 个余数中恰有 6 个被选中，列表为 7、15、95、135、143、219（[`selected_residues_mod_256`](https://github.com/op15066212/josephus-collatz-bridge/blob/09ff20115ad48b56377ce7b572f6ce6b9b50689e/ChainReadingCollatz.lean#L4449)）；这只是状态残类密度 3/128，不代表轨道命中频率。终端加速轨道 1↔2 始终不命中过滤器（[`terminal_one_never_selected`](https://github.com/op15066212/josephus-collatz-bridge/blob/09ff20115ad48b56377ce7b572f6ce6b9b50689e/ChainReadingCollatz.lean#L4461)）。所以任何覆盖断言须豁免终端轨道；对非终端最小反例的命中及预算，仍无无条件证明。

**任意长的未触发前缀仍可读。** [显式族证明](https://github.com/op15066212/josephus-collatz-bridge/blob/a68e5406dc5e8c8a53269e7ca2f31c45477205d6/ChainReadingCollatz.lean#L4644)给出每个加速期限 `K` 的起点 `256*2^K-1`：从第 0 步到第 K 步既不进入终端轨道，也不命中所选模类。[同圈定理](https://github.com/op15066212/josephus-collatz-bridge/blob/a68e5406dc5e8c8a53269e7ca2f31c45477205d6/ChainReadingCollatz.lean#L4656)仍可在一只报三圆环读出这段前缀的所有边；所以[没有统一的命中或终止期限](https://github.com/op15066212/josephus-collatz-bridge/blob/a68e5406dc5e8c8a53269e7ca2f31c45477205d6/ChainReadingCollatz.lean#L4665)。起点随 K 改变，不等于存在一条正轨道永不终止且永不命中，也没有否定只针对最小反例的路线。

**不再用统一预算代替精确端点。** [逐类规则](https://github.com/op15066212/josephus-collatz-bridge/blob/bba8c1d67a01afd514675195b950339c1a693ba0/SelectedResidueDescent.lean#L135)为选中状态给出标准步数与精确端点。[读数定理](https://github.com/op15066212/josephus-collatz-bridge/blob/bba8c1d67a01afd514675195b950339c1a693ba0/ChainReadingCollatz.lean#L4520)不要求统一预算：实际报三圆环的稳定座位可以读出该端点，且这一段严格下降当且仅当端点小于原起点。[最小反例的必要条件](https://github.com/op15066212/josephus-collatz-bridge/blob/bba8c1d67a01afd514675195b950339c1a693ba0/SelectedResidueDescent.lean#L171)因此是：若命中任一选中类，它的精确端点不得低于起点。尚未证明这种命中一定发生。

[反例](https://github.com/op15066212/josephus-collatz-bridge/blob/bba8c1d67a01afd514675195b950339c1a693ba0/ChainReadingCollatz.lean#L4535)：起点 95，第 2 个标准步到 143（模 128 余 15），再走 11 步到 91，确实低于 95，但统一预算的两边是 35,036 和 24,320，不满足严格小于。独立模拟从 636,417 人圈开始，每轮跳过两人、删除第三人并从其下一人续数。累计删除 611,585 人后，从续数位置起第 184 个幸存者的原座号为 4,678。从座号减 2，再做七次 `z ↦ ⌊2z/3⌋` 得 273，除以 3 读到 91。Lean 的定理证明座位读数存在；这里的具体座号由模拟核对。 在公开仓运行 `lake build` 和 `python -B verify.py` 可复核具名定理。

**只比较原座号，也能判定考拉兹是否越过下界。** 设下界为 `B`，第 `j+1` 圈读数前的游标为 `r`。若 `r` 偶，原座号阈值为 `jiter(j+1, 2B)+2`；若 `r` 奇，则为 `jiter(j+1, ⌊(2B+1)/3⌋)+2`。[原座号小于该阈值，当且仅当下一加速状态小于 B](https://github.com/op15066212/josephus-collatz-bridge/blob/c3f4a0ac87c5b0c83e67cf02624c274bbdb3b927/ChainReadingCollatz.lean#L4555)。在[座位够用的实际报三圆环](https://github.com/op15066212/josephus-collatz-bridge/blob/c3f4a0ac87c5b0c83e67cf02624c274bbdb3b927/ChainReadingCollatz.lean#L4602)中，比较时不必先把座号解码成考拉兹值。

[标准时间第一次低于 B](https://github.com/op15066212/josephus-collatz-bridge/blob/c3f4a0ac87c5b0c83e67cf02624c274bbdb3b927/ChainReadingCollatz.lean#L4566)必发生在加速块末端：奇数块的中间值 `3x+1` 不可能先低于已经不低于 B 的 `x`。例如从 95 出发，第 7 圈读到原座号 6,226，高于相应阈值 3,254；第 8 圈读到 4,678，首次小于阈值 4,880，对应第 13 个标准步的 91。反过来，[若存在最小反例，它读到的每个原座号都不得低于相应阈值](https://github.com/op15066212/josephus-collatz-bridge/blob/c3f4a0ac87c5b0c83e67cf02624c274bbdb3b927/ChainReadingCollatz.lean#L4612)；尚未证明每条非终端轨道都能跨过阈值。

**有多少实际座位能读出低于指定下界的下一状态？** 对起始人数 `3^(j+1)·b` 的无尾报三圆环，做完第 `j+1` 圈后有 `C = 2^(j+1)·b` 个幸存者。按游标加一查座，不查询续数位置的第一个幸存者。[物理座位判据](https://github.com/op15066212/josephus-collatz-bridge/blob/d0c5d57927ea001176462a87fdcd6265a41811c5/ChainReadingCollatz.lean#L4697)与[计数定理](https://github.com/op15066212/josephus-collatz-bridge/blob/d0c5d57927ea001176462a87fdcd6265a41811c5/ChainReadingCollatz.lean#L4677)给出精确数量：`min(B, ⌊C/2⌋) + min(⌊B/3⌋, ⌊(C−1)/2⌋)`，式中的减法在自然数上截断到 0。偶游标 `2u` 读到 `u`，奇游标 `2u+1` 读到 `3u+2`；两类分开计入，容量各自截断。若 `C ≥ 2B`，[数量固定为 `B+⌊B/3⌋`](https://github.com/op15066212/josephus-collatz-bridge/blob/d0c5d57927ea001176462a87fdcd6265a41811c5/ChainReadingCollatz.lean#L4720)，不随圈数再增加。

例如 `B=5`，27 人圈做完三圈后有 8 人，通过阈值的原座号是 2、7、10、16、23；54 人圈有 16 人，新增原座号 29。两例和其他 1,598 组参数用逐位报数独立核对。这里数的是**不同原座号**，不是不同终点值，也不是一条考拉兹轨道命中这些座位的频率。 在公开仓运行 `lake build` 和 `python -B verify.py` 可复核。

**座位已经够多，游标仍可长期不命中。** [Lean 联合反例](https://github.com/op15066212/josephus-collatz-bridge/blob/d00a6393047e8f80757e40c469baaedddbfe5807/ChainReadingCollatz.lean#L4913)：给定任意有限扫圈期限 `K`，取 `x=256·2^K−1`。从第 1 圈到第 K 圈，在同一只 `3^L(x+2)` 人报三圆环里（任意 `L≥K`），每圈恰有 `x+⌊x/3⌋` 个座位能读出小于 `x` 的下一状态，但从 `x` 出发的实际游标每次都读到该集合外的座位。增加圆环容量不能修复这段未命中。

例如 `K=L=2` 时，起点 1,023，圆环 9,225 人，两圈各有 1,364 个这样的座位。实际读取原座号 1,537、3,457，两次都在集合外；加速状态依次是 1,023、1,535、2,303。独立逐位报数模拟共核对 5 组期限与容量组合，包括扩容的情形。此处每个期限可换起点；不能推断同一条轨道永久不下降。 在公开仓运行 `lake build` 和 `python -B verify.py` 可复核。

**从相邻两次读到的原座号恢复标准时钟。** 在同一只[期限足够的无尾报三圆环](https://github.com/op15066212/josephus-collatz-bridge/blob/d08733fb2600ed803eb25bb8efdd697233304f0c/ChainReadingCollatz.lean#L4562)里，按自适应游标读座。下一原座号严格更大，[当且仅当当前游标为奇数](https://github.com/op15066212/josephus-collatz-bridge/blob/d08733fb2600ed803eb25bb8efdd697233304f0c/ChainReadingCollatz.lean#L4611)，计两个标准步；否则计一个。[两次座号相等仅发生在游标为 0 或 2](https://github.com/op15066212/josephus-collatz-bridge/blob/d08733fb2600ed803eb25bb8efdd697233304f0c/ChainReadingCollatz.lean#L4635)。以此计时[恰好得到原来的标准时钟](https://github.com/op15066212/josephus-collatz-bridge/blob/d08733fb2600ed803eb25bb8efdd697233304f0c/ChainReadingCollatz.lean#L4664)。读最后一个比较项需要多看一圈；这里省去的是为计时解码，不是寻找下一次读座的名次。

**原座号不是独立的无时刻状态。** 设 `J(z)=⌊(3z+1)/2⌋`。奇分支的[下一原座号](https://github.com/op15066212/josephus-collatz-bridge/blob/d08733fb2600ed803eb25bb8efdd697233304f0c/ChainReadingCollatz.lean#L4572)是 `J(J(s−2))+2`，不依赖圈次；偶分支则[不存在只看当前原座号就能给出下一座号的统一函数](https://github.com/op15066212/josephus-collatz-bridge/blob/d08733fb2600ed803eb25bb8efdd697233304f0c/ChainReadingCollatz.lean#L4649)。从 14 出发的 144 人圈（第 1、2 圈）读到 23→19；从 24 出发的 2,106 人圈（第 3、4 圈）读到 23→20。两处读 23 时游标分别为偶数 14、6。独立报数模拟共核对 124 次相邻座号比较。此结论说明直接丢掉圈次会丢失信息，不推出收敛。 在公开仓运行 `lake build` 和 `python -B verify.py` 可复核。

**偶分支丢掉圈次，连固定精度近似也做不到。** 给任意间隔 `D`，[可构造两个当前游标都大于 2 的偶分支读数](https://github.com/op15066212/josephus-collatz-bridge/blob/a6db0f967e24af688e869724db9069478dd7a1bf/ChainReadingCollatz.lean#L5118)：它们读到同一个原座号，而下一原座号相差大于 D。取 `D=2E`，[排除任何仅用当前原座号、且声称统一绝对误差不超过 E 的偶分支预测](https://github.com/op15066212/josephus-collatz-bridge/blob/a6db0f967e24af688e869724db9069478dd7a1bf/ChainReadingCollatz.lean#L5221)。证明利用模 `2^n` 的整周期平移让两处原座号相同，再用约瑟夫迭代的整数上下界把后续座号分开。

小实例：从 32 出发的 306 人圈在第 1、2 圈读到 50→38；从 56 出发的 4,698 人圈在第 3、4 圈读到 50→41。当时偶游标分别为 32 和 14，相差 3 的是下一原座号。两例以实际淘汰独立核对；另用整数迭代独立代入了 6 组理论构造。任意间隔由 Lean 证明，不由这些算例外推。这个障碍只针对丢掉圈次的规则，不排除携带圈次或其他状态信息的动态桥。 在公开仓运行 `lake build` 和 `python -B verify.py` 可复核。

**只知道圈次模一个固定整数，仍不能修复偶分支。** 任取正整数 `m` 和座号差 `D`，[可构造两个非终端偶游标，原座号相同且圈次模 m 相同，但下一原座号相差大于 D](https://github.com/op15066212/josephus-collatz-bridge/blob/c47e2e60f3038c0e9f2f020a4c076c3673854d60/ChainReadingCollatz.lean#L5117)。因此，[把原座号和圈次余数一起交给预测函数，仍没有统一绝对误差界](https://github.com/op15066212/josephus-collatz-bridge/blob/c47e2e60f3038c0e9f2f020a4c076c3673854d60/ChainReadingCollatz.lean#L5237)。例如模 3 时，450 人圈第 1、2 圈读到 74→56，27,702 人圈第 4、5 圈读到 74→61；两处读 74 时游标分别是 48 和 14。两例经实际报数模拟核对。

**保留完整圈次则可直接恢复游标。** 若 `s` 是第 `j+1` 圈按规定读到的原座号，[游标恰为 `⌊2^(j+1)·(s−2) / 3^(j+1)⌋`](https://github.com/op15066212/josephus-collatz-bridge/blob/c47e2e60f3038c0e9f2f020a4c076c3673854d60/ChainReadingCollatz.lean#L5253)，无需重复反推座次。独立核对了 320 次实际读数及 28 组模数与差值的理论构造。该公式只用于合法读数；余数反例也不否定任意其他方式补充状态信息。两者都不推出收敛。 在公开仓运行 `lake build` 和 `python -B verify.py` 可复核。

**任意有限种圈次标签都不够。** 保留一个只由圈次决定的标签，可以任意分组，也可以没有周期。只要标签种类有限，就无法用标签和当前原座号统一近似偶分支的下一原座号。证明先对任意两处相隔至少 `4D+11` 的圈次构造相同当前座号、后续相差大于 `D` 的两次非终端偶读数，再用抽屉原理选出一对同标签的圈次。误差上界若为 `E`，取 `D=2E` 即得矛盾。[指定圈次的构造](https://github.com/op15066212/josephus-collatz-bridge/blob/31e561a817e2ed838deb0193c815381d465d8692/ChainReadingCollatz.lean#L5235) · [有限标签定理](https://github.com/op15066212/josephus-collatz-bridge/blob/31e561a817e2ed838deb0193c815381d465d8692/ChainReadingCollatz.lean#L5264)

例如，把从零开始的圈次写成二进制，以 1 的个数的奇偶作标签，则 2 与 4 同标。独立报数模拟中，起点 128 的 10,530 人圈第 3、4 圈读到 110→83，起点 224 的 164,754 人圈第 5、6 圈读到 110→91。两次读到 110 的游标分别是 32 和 14。任意差距由定理保证，此例只核对座号与标签。定理只针对有限种、纯圈次标签的模型。 在公开仓运行 `lake build` 和 `python -B verify.py` 可复核。

**在同一只带尾圆环里反查相邻两圈的原座号。** 若初始有 `3^K·bulk+a` 人，合法的第 `k` 圈原座号 `s` 对应游标 `⌊2^k·(s−3a−2)/3^k⌋`。判据同时检验座号和名次确实出现在该圈。给定下一圈的合法原座号，恢复游标 `y` 后，前一圈的候选游标为 `2y`，以及在 `y ≡ 2 (mod 3)` 时的 `(2y−1)/3`。把候选游标放回前一圈的幸存名单，只保留实际可读的原座号，即得到完整前驱集合。[双端判据](https://github.com/op15066212/josephus-collatz-bridge/blob/e0ba2ace7fd1eedcb4eb4a7e2e042d876d40b522/ChainReadingCollatz.lean#L4206) · [前驱枚举](https://github.com/op15066212/josephus-collatz-bridge/blob/e0ba2ace7fd1eedcb4eb4a7e2e042d876d40b522/ChainReadingCollatz.lean#L4234)

28 人圆环第 2 圈从原座号 23 读得 `y=8`。奇前驱 5 在第 1 圈的原座号是 13，偶前驱 16 的查询名次超出幸存名单。因此原座号 23 在这两圈之间恰有一个前驱座号。Lean 另有此例的独立声明，逐位报数模拟共核对 20,846 个目标座号的前驱集合。[28 人例](https://github.com/op15066212/josephus-collatz-bridge/blob/e0ba2ace7fd1eedcb4eb4a7e2e042d876d40b522/ChainReadingCollatz.lean#L4262) 在公开仓运行 `lake build` 和 `python -B verify.py` 可复核。

**整段轨道有唯一的原座号前缀，且有精确的最小容量。** 给定起点、尾长和 `K` 条相邻转移，须在同一只圆环读到 `K+1` 个原座号，包括终点。每圈都有由游标和剩余尾数决定的整除上取整门槛，最小 bulk 是这 `K+1` 个门槛的最大值。达到门槛后，扩容或延长期限只要仍保留同一尾长，所有共同圈次读出的原座号都相同。这给出任意长、彼此兼容的有限实现。[最小容量定理](https://github.com/op15066212/josephus-collatz-bridge/blob/18a32ea5e33cc11496f60a2e3e74dc2f21640e9f/ChainReadingCollatz.lean#L5550) · [共同前缀定理](https://github.com/op15066212/josephus-collatz-bridge/blob/18a32ea5e33cc11496f60a2e3e74dc2f21640e9f/ChainReadingCollatz.lean#L5579)

从 5 出发，尾长取 1，读一条转移 `5→8`。19 人圈（bulk 2）第一圈读到原座号 13，但第二圈放不下终点的查询名次。28 人圈（bulk 3）能读到完整的 13→23，是这类圆环中人数最少的。独立报数模拟核对了 700 组最小容量和延长期限的情形。[最小 28 人例](https://github.com/op15066212/josephus-collatz-bridge/blob/18a32ea5e33cc11496f60a2e3e74dc2f21640e9f/ChainReadingCollatz.lean#L5587) 在公开仓运行 `lake build` 和 `python -B verify.py` 可复核。

**有限圆环的读数合成分层状态图。** 固定尾长，把所有容量允许读到的「圈次、原座号」并在一起，得到一张图。[状态双射](https://github.com/op15066212/josephus-collatz-bridge/blob/b27162a1008b69e378ad942da0147eb271fc2ee9/ChainReadingCollatz.lean#L5706)把每个节点与「圈次、考拉兹游标」一一对应。[边的双向判据](https://github.com/op15066212/josephus-collatz-bridge/blob/b27162a1008b69e378ad942da0147eb271fc2ee9/ChainReadingCollatz.lean#L5746)表明：图中有边，当且仅当两个原座号能在同一只实际圆环里读成这条边；只要期限包含这两圈，就可以通过增大容量实现。[迭代定理](https://github.com/op15066212/josephus-collatz-bridge/blob/b27162a1008b69e378ad942da0147eb271fc2ee9/ChainReadingCollatz.lean#L5803)保证沿图走任意有限步，与考拉兹加速迭代逐步一致。

**换尾长不会改变合成图，但会改变固定容量能看到的子图。** 由尾长 `a` 换到 `b`，[节点原座号平移 `3(b−a)`，并保留下一步](https://github.com/op15066212/josephus-collatz-bridge/blob/b27162a1008b69e378ad942da0147eb271fc2ee9/ChainReadingCollatz.lean#L5786)。独立报数模拟中，27 人圈和 28 人圈都能读出 `5→8`，原座号分别是 10→20 和 13→23；同样是 bulk 3，27 人圈可读出偶前驱 16（原座号 26），28 人圈却放不下它的查询名次。这是对「换尾长保留固定容量内的每条边」的反例，不是对合成图同构的反例。圈次保留在节点中；合成图不是一只无限圆环，也不推出考拉兹收敛。 在公开仓运行 `lake build` 与 `python -B verify.py` 可复核。

**分层图没有闭路，不等于考拉兹没有循环。** [分层图的圈次每步严格增加](https://github.com/op15066212/josephus-collatz-bridge/blob/0ff69126e0d517ef04e5e7d1a481e8f6672d2fd7/ChainReadingCollatz.lean#L5864)，所以任何节点都不会回到自己。把解码为同一游标的节点认作同一个状态，得到[状态商图](https://github.com/op15066212/josephus-collatz-bridge/blob/0ff69126e0d517ef04e5e7d1a481e8f6672d2fd7/ChainReadingCollatz.lean#L5857)：商图的下一步与加速考拉兹一一对应，[恰好保留原有的回返时间](https://github.com/op15066212/josephus-collatz-bridge/blob/0ff69126e0d517ef04e5e7d1a481e8f6672d2fd7/ChainReadingCollatz.lean#L5875)，不会凭空添上或删去周期。[唯一分解定理](https://github.com/op15066212/josephus-collatz-bridge/blob/0ff69126e0d517ef04e5e7d1a481e8f6672d2fd7/ChainReadingCollatz.lean#L5904)说明，任何在同游标节点上取相同值的观察，都可且只能通过商图来定义。

已知的 [1↔2 周期在商图里恰好两步返回](https://github.com/op15066212/josephus-collatz-bridge/blob/0ff69126e0d517ef04e5e7d1a481e8f6672d2fd7/ChainReadingCollatz.lean#L5888)。例如独立报数模拟在无尾圆环中读到原座号 4→7→7→14，游标却是 1→2→1→2；第 2、3 圈读到同一原座号也不意味着同一状态。共模拟核对 8 种尾长。该结果排除了用分层图的无环性来排除考拉兹周期的论证，并不排除其他周期。 在公开仓运行 `lake build` 与 `python -B verify.py` 可复核。

**固定 bulk 时，整段读数允许多长的初始尾部？** 一圈后尾部按 `a ↦ a−⌊a/3⌋` 缩减。[反推不等式](https://github.com/op15066212/josephus-collatz-bridge/blob/9a89d45fd1ca857c5dcd90cb2fce923c7498abd8/ChainReadingCollatz.lean#L5924)给出精确的逆向上界：若剩余尾长至多为 `t`，则前一圈的尾长至多为 `⌊3t/2⌋`，反复应用即可反推到初始尾长。对于第 `k` 圈游标 `r`，设 `C=2^k·3^(H−k)·bulk`，其中 `H` 是圆环的期限参数。若 `C<r+2`，即使没有尾部也读不到；否则尾长上限从 `⌊(C−r−2)/2⌋` 反推 `k` 圈。[整段判据](https://github.com/op15066212/josephus-collatz-bridge/blob/9a89d45fd1ca857c5dcd90cb2fce923c7498abd8/ChainReadingCollatz.lean#L5960)取所有读数（含末端）上限的最小值。

从 5 读到 8，固定 `H=2`、`bulk=3`，允许的初始尾长恰为 0 或 1。27 人圈读出 10→20，28 人圈读出 13→23；29 人圈只读到第一座 16，最后一座的查询名次超界。所以固定 bulk 时，多加一人不保证原有对应还能读出。[Lean 边界例](https://github.com/op15066212/josephus-collatz-bridge/blob/9a89d45fd1ca857c5dcd90cb2fce923c7498abd8/ChainReadingCollatz.lean#L5990)。独立报数模拟核对了 1,512 组边界情形。这个定理约束有限读数，不推出轨道下降。 在公开仓运行 `lake build` 与 `python -B verify.py` 可复核。

**一只圆环要读全终点的前驱路径，最难放下的是一路倒倍增。** 固定终点 `y`、回溯深度 `K` 与尾长 `a`，每个终点为 `y` 的 `K` 步历史，在每个圈次的游标都不大于从 `2^K·y` 开始一路折半的历史。因此，[读全前驱路径所需的最小 bulk](https://github.com/op15066212/josephus-collatz-bridge/blob/76316653e17a75230eaefdac86b04eddaa930d58/ChainReadingCollatz.lean#L6027)恰等于读完这一条历史所需的最小 bulk，所有路径共享一只实际圆环。另有[不随回溯深度改变的充分 bulk 上界 `y+a+1`](https://github.com/op15066212/josephus-collatz-bridge/blob/76316653e17a75230eaefdac86b04eddaa930d58/ChainReadingCollatz.lean#L6049)；圆环总人数仍随深度增长。

例如终点 8、回溯一步、尾长 1。28 人圈能读到奇前驱 5 的 `13→23`，偶前驱 16 连首座也读不到。最小能读全的圆环有 37 人：奇支仍读成 `13→23`，偶支读成 `29→23`。[Lean 边界例](https://github.com/op15066212/josephus-collatz-bridge/blob/76316653e17a75230eaefdac86b04eddaa930d58/ChainReadingCollatz.lean#L6082) · [独立报数模拟](https://github.com/op15066212/josephus-collatz-bridge/blob/76316653e17a75230eaefdac86b04eddaa930d58/scripts/check-ancestor-seat-capacity.py)覆盖 875 组参数、1,638 条路径，且逐组复核少一单位 bulk 时的失败。它是有限前驱图的容量定理，并不证明所有正整数最终落入终端周期。 在公开仓运行 `lake build`、`python -B verify.py` 和 `python -B scripts/check-ancestor-seat-capacity.py` 可复核。

**读全前驱路径，只需核对首末两圈。** [精确判据](https://github.com/op15066212/josephus-collatz-bridge/blob/3dc9c77972681021abb50849ded57fcc4dd234b8/ChainReadingCollatz.lean#L6162)证明，在从最大前驱一路折半的路径上，中间圈不会提出比首末两圈更高的容量要求。[最小 bulk 随回溯深度单调不增](https://github.com/op15066212/josephus-collatz-bridge/blob/3dc9c77972681021abb50849ded57fcc4dd234b8/ChainReadingCollatz.lean#L6189)：固定终点 `y` 和尾长 `a`，深度 `K≥y+2a` 时，[最小 bulk 必为 1](https://github.com/op15066212/josephus-collatz-bridge/blob/3dc9c77972681021abb50849ded57fcc4dd234b8/ChainReadingCollatz.lean#L6221)。这只是充分深度，不是首次降到 1 的精确位置。圆环总人数仍为 `3^(K+1)·bulk+a`，bulk 减少不等于总人数减少。

例如终点 8、尾长 1：回溯一步的最小 bulk 为 4，圆环须有 37 人；[回溯五步的最小 bulk 为 1](https://github.com/op15066212/josephus-collatz-bridge/blob/3dc9c77972681021abb50849ded57fcc4dd234b8/ChainReadingCollatz.lean#L6249)，圆环却须有 730 人。[独立报数模拟](https://github.com/op15066212/josephus-collatz-bridge/blob/3dc9c77972681021abb50849ded57fcc4dd234b8/scripts/check-ancestor-seat-capacity.py)复核首末公式、深度单调性和上述两只圆环。此结论只控制给定终点的有限前驱路径，不证明所有起点都进入终端周期。 在公开仓运行 `lake build`、`python -B verify.py` 和 `python -B scripts/check-ancestor-seat-capacity.py` 可复核。

**最大前驱与其余前驱之间有一个空区间。** 令 `M=2^K·y`，即从终点 `y` 倒行 `K` 步、每步选偶前驱得到的最大起点。若另一条路径也在 `K` 步后到达 `y`，则它的起点 `x` 满足 [`3x<M`](https://github.com/op15066212/josephus-collatz-bridge/blob/0569d8f7d3f65061474d877901c9a540dd640af3/ChainReadingCollatz.lean#L6283)。实际更强：[若路径有 `q>0` 个奇步，则 `3^q·x<M`](https://github.com/op15066212/josephus-collatz-bridge/blob/0569d8f7d3f65061474d877901c9a540dd640af3/ChainReadingCollatz.lean#L6253)。对每个正深度，都存在任意大的终点使 [`3x+1=M`](https://github.com/op15066212/josephus-collatz-bridge/blob/0569d8f7d3f65061474d877901c9a540dd640af3/ChainReadingCollatz.lean#L6309)，所以三分之一不能统一换成更小的比例。

**在实际圆环里也能识别这道间隔。** 若 `y>0` 且一只圆环容纳全部前驱，[把 `⌊(M−1)/3⌋` 译成第一圈的原座号阈值](https://github.com/op15066212/josephus-collatz-bridge/blob/0569d8f7d3f65061474d877901c9a540dd640af3/ChainReadingCollatz.lean#L6330)，则只有一路折半的路径在阈值之上。37 人例中，终点 8、回溯一步、尾长 1，阈值为原座号 13；奇、偶两支的首座分别为 13 和 29，只有偶支越过阈值。[独立模拟](https://github.com/op15066212/josephus-collatz-bridge/blob/0569d8f7d3f65061474d877901c9a540dd640af3/scripts/check-ancestor-seat-capacity.py)覆盖 875 组前驱图、1,638 条路径。它隔离了已知终点的最大前驱，并未证明每个正整数属于终端周期的前驱图。 在公开仓运行 `lake build`、`python -B verify.py` 及 `python -B scripts/check-ancestor-seat-capacity.py` 可复核。

**最大前驱之外，什么时候还有第二条路径？** [分支充要判据](https://github.com/op15066212/josephus-collatz-bridge/blob/63c5cd82001bfbdb3aeaf811cc22a098360fadfd/ChainReadingCollatz.lean#L6424)：回溯零步时没有第二条；回溯一步时恰在 `y ≡ 2 (mod 3)` 有第二条；回溯至少两步时恰在 `3 ∤ y` 有第二条。存在时，第二大起点恰为 `⌊(2^K·y−1)/3⌋`，不是只有上界（[一步](https://github.com/op15066212/josephus-collatz-bridge/blob/63c5cd82001bfbdb3aeaf811cc22a098360fadfd/ChainReadingCollatz.lean#L6370) · [至少两步](https://github.com/op15066212/josephus-collatz-bridge/blob/63c5cd82001bfbdb3aeaf811cc22a098360fadfd/ChainReadingCollatz.lean#L6383)）。构造第二大起点时，先由终点倒倍增 `K−2` 次；剩下两次选前驱时，恰有一种顺序能插入一个奇前驱并取得这个上界。

在能读全路径的实际圆环里，[第二大起点也是最大前驱之外首座最大的路径](https://github.com/op15066212/josephus-collatz-bridge/blob/63c5cd82001bfbdb3aeaf811cc22a098360fadfd/ChainReadingCollatz.lean#L6452)。例如终点 8、深度 2、尾长 1 的 55 人圈，起点 3、10、32 分别读为 `10→17→32`、`20→17→32`、`53→41→32`；第二大起点 10，第二大首座 20。[独立报数模拟](https://github.com/op15066212/josephus-collatz-bridge/blob/63c5cd82001bfbdb3aeaf811cc22a098360fadfd/scripts/check-ancestor-seat-capacity.py)核对 875 组前驱图和 1,638 条路径；另用正向遍历复核 640 组小参数。这个判据回答已知终点的分支结构，不证明任一起点可到达 1。 在公开仓运行 `lake build`、`python -B verify.py` 及 `python -B scripts/check-ancestor-seat-capacity.py` 可复核。

**恰有一次奇步的前驱可以直接列出。** 设终点为 `y`，总深度为 `K`，奇步前先折半 `i` 次。对每个 `0≤i<K`，恰在 `2^(K−i)·y ≡ 1 (mod 3)` 时得到一个起点，值为 `2^i·((2^(K−i)·y−1)/3)`。这些就是[全部恰有一次奇步的起点](https://github.com/op15066212/josephus-collatz-bridge/blob/9c1dcdd42bbc2f8a6dbc424083087a6caf659f8c/ChainReadingCollatz.lean#L6570)，不必递归展开前驱树。

**一次奇步和多次奇步之间还有一道间隔。** 写 `M=2^K·y`。一次奇步给出 `3x+2^i=M`，有两次或更多奇步的起点 `z` 则满足 [`9z<M`](https://github.com/op15066212/josephus-collatz-bridge/blob/9c1dcdd42bbc2f8a6dbc424083087a6caf659f8c/ChainReadingCollatz.lean#L6504)。当 `y>0`，所有一次奇步起点都比所有多奇步起点大；[同一圆环里的首圈原座号也按这两类严格分开](https://github.com/op15066212/josephus-collatz-bridge/blob/9c1dcdd42bbc2f8a6dbc424083087a6caf659f8c/ChainReadingCollatz.lean#L6602)。55 人例中，到达 8 的两步路径：起点 10 恰有一次奇步，首座 20；起点 3 有两次奇步，首座 10。有限正向穷举独立核对了 765 组终点与深度；[报数模拟](https://github.com/op15066212/josephus-collatz-bridge/blob/9c1dcdd42bbc2f8a6dbc424083087a6caf659f8c/scripts/check-ancestor-seat-capacity.py)另核对实际座号。

**奇步数不是无条件的座号排序键。** 对固定深度 `K`、终点 `y`，记 `A=2^q`、`B=3^q`、`D=2^K`。含 `q` 次奇步的起点 `x` 满足 [`A·D·(y+1) ≤ B·(A·x+D)`](https://github.com/op15066212/josephus-collatz-bridge/blob/db200190112ed1046035f554760508124320a515/ChainReadingCollatz.lean#L6615)；[先折半再连续奇步的显式路径](https://github.com/op15066212/josephus-collatz-bridge/blob/db200190112ed1046035f554760508124320a515/ChainReadingCollatz.lean#L6720)能取等。若 `3B ≤ A·(2y+3)`，[恰有 q 次奇步的一层严格高于所有更多奇步的层](https://github.com/op15066212/josephus-collatz-bridge/blob/db200190112ed1046035f554760508124320a515/ChainReadingCollatz.lean#L6652)，且[这也成立于同一圆环的首圈原座号](https://github.com/op15066212/josephus-collatz-bridge/blob/db200190112ed1046035f554760508124320a515/ChainReadingCollatz.lean#L6741)。这是充分条件，不是必要条件。

不能把条件直接删去：起点 8 和 9 在第 12 个加速步后都读到 2（并非首次到达），奇步数分别是 5 和 6；在同一只 1,594,323 人无尾圈中，两条完整轨道的首圈原座号却为 14 和 16，后者更大。[轨道核对](https://github.com/op15066212/josephus-collatz-bridge/blob/db200190112ed1046035f554760508124320a515/ChainReadingCollatz.lean#L6685) · [同圈反例](https://github.com/op15066212/josephus-collatz-bridge/blob/db200190112ed1046035f554760508124320a515/ChainReadingCollatz.lean#L6754)。另用枚举独立核对了 3,900 次满足条件的层间比较和 1,296 个等号实例，并逐位报数核对反例的首圈座号。 复现：`lake build`，再运行 `python -B verify.py`。

**只数一个有限前缀里的奇步，也能证明已经下降。** 对起点 `x>1`，若前 `K>0` 个加速步中奇步数 `q` 满足 `5q≤3K`，[则这段轨道里必有状态严格小于起点](https://github.com/op15066212/josephus-collatz-bridge/blob/6721609cf49bcd72f3d0c23d69c20ce953269609/ChainReadingCollatz.lean#L6840)。对 `x≥6`，反设未下降时每个奇步的未折半乘数至多 `19/6`，而 `(19/6)^3<2^5`；更小的起点逐个核对。[圆环定理](https://github.com/op15066212/josephus-collatz-bridge/blob/6721609cf49bcd72f3d0c23d69c20ce953269609/ChainReadingCollatz.lean#L6870)把这次下降落实为同一只无尾报三圆环中一个低于相应阈值的原座号。

例如从 15 出发，前 7 个加速步有 4 个奇步，第 7 步到 10；在 37,179 人圈第 7 圈的实际原座号是 347，低于阈值 520（[Lean 边界例](https://github.com/op15066212/josephus-collatz-bridge/blob/6721609cf49bcd72f3d0c23d69c20ce953269609/ChainReadingCollatz.lean#L6940)，另经逐位报数核对）。有限计算另核对了 722,018 个满足比例条件的前缀。这个比例是有限下降的充分条件，不是同一时刻的必要条件：27 的第 59 步已到 23，但这 59 步有 37 个奇步。

[全局等价](https://github.com/op15066212/josephus-collatz-bridge/blob/6721609cf49bcd72f3d0c23d69c20ce953269609/ChainReadingCollatz.lean#L6921)：考拉兹猜想成立，当且仅当每个 `x>1` 都有某个有限前缀满足 `5q≤3K`。反向用最小反例不会下降；正向用到达 1 后的加速周期 `1↔2`，延长前缀会把奇步比例拉向 `1/2`。这没有证明所需的前缀存在。等价的[反例必要条件](https://github.com/op15066212/josephus-collatz-bridge/blob/6721609cf49bcd72f3d0c23d69c20ce953269609/ChainReadingCollatz.lean#L6859)是：若最小反例存在，它的**每个**正长度前缀都必须有超过五分之三的奇步。

**奇步比例的门槛可换，而且下界可以精确检验。** 若 `(3m+1)^p < 2^d·m^p`、起点 `x≥m>0`，那么任何满足 `dq≤pK` 的正长度加速前缀都[曾低于起点](https://github.com/op15066212/josephus-collatz-bridge/blob/bbeb271097d0248e6a1d5e8e4c4c78a2d3d4705c/ChainReadingCollatz.lean#L6826)。只要 `3^p<2^d`，就有[显式足够下界 `m=4^p+1`](https://github.com/op15066212/josephus-collatz-bridge/blob/bbeb271097d0248e6a1d5e8e4c4c78a2d3d4705c/ChainReadingCollatz.lean#L6968)，不需要先猜下界。取 `p/d=17/27` 时，上述整数不等式[当且仅当 `m≥147` 成立](https://github.com/op15066212/josephus-collatz-bridge/blob/bbeb271097d0248e6a1d5e8e4c4c78a2d3d4705c/ChainReadingCollatz.lean#L7029)；Lean 逐个复算了 1 至 146。故若最小反例存在，[它的每个正长度前缀都必须有 `27q>17K`](https://github.com/op15066212/josephus-collatz-bridge/blob/bbeb271097d0248e6a1d5e8e4c4c78a2d3d4705c/ChainReadingCollatz.lean#L7055)。

例如起点 175 的前 8 个加速步有 5 次奇步，`5/8` 大于旧门槛 `3/5`、不超过新门槛 `17/27`，第 8 步到 167。在 1,161,297 人圈第 8 圈，[原座号 8,569 小于阈值 8,980](https://github.com/op15066212/josephus-collatz-bridge/blob/bbeb271097d0248e6a1d5e8e4c4c78a2d3d4705c/ChainReadingCollatz.lean#L7086)，另经逐位报数核对。[新的全局等价](https://github.com/op15066212/josephus-collatz-bridge/blob/bbeb271097d0248e6a1d5e8e4c4c78a2d3d4705c/ChainReadingCollatz.lean#L7066)仍需证明每个起点都有这种有限前缀；147 只是此整数估计的精确下界，不是猜想的验证上界或最佳奇步比例。 复现：`lake build` 后执行 `python -B verify.py`。

**临界奇步比例把进入周期和逃向无穷分开。** 设 `q(K)` 是正整数起点的前 `K` 个加速步中的奇步数。称 `p/d` 低于临界值，若 `3^p<2^d`（即 `p/d<log_3 2`）。[逃向无穷的充要条件](https://github.com/op15066212/josephus-collatz-bridge/blob/02a4e7e59c53056c529ed90d7ad9804b9f85d172/ChainReadingCollatz.lean#L7314)是：对每个这样的比例，所有充分长的前缀都满足 `dq(K)>pK`；期限可依赖比例。[最终进入某个周期的充要条件](https://github.com/op15066212/josephus-collatz-bridge/blob/02a4e7e59c53056c529ed90d7ad9804b9f85d172/ChainReadingCollatz.lean#L7269)是：存在一个固定的这类比例，对任意期限 `N`，都还有 `K≥N` 满足 `dq(K)≤pK`。入周期后实际上[可找到一个使所有充分长的前缀都满足该不等式的比例](https://github.com/op15066212/josephus-collatz-bridge/blob/02a4e7e59c53056c529ed90d7ad9804b9f85d172/ChainReadingCollatz.lean#L7291)。此处判定的是进入**某个**周期，并不判定该周期是否为 `1↔2`。

[原座号时钟版](https://github.com/op15066212/josephus-collatz-bridge/blob/02a4e7e59c53056c529ed90d7ad9804b9f85d172/ChainReadingCollatz.lean#L7301)把 `dq(K)≤pK` 改写成 `d·C(K)≤(d+p)K`，其中 `C(K)` 由相邻座号的升降累计得到。独立报数模拟：起点 3 的 10,935 人圈前 7 圈读到原座号 `7, 14, 29, 23, 20, 20, 43`，前 6 个加速转移对应 9 个标准步（3 奇步）。因此读座号可以复算某个有限前缀是否满足比例；要判定无穷行为，仍需定理要求的任意晚前缀，而不是一次或若干次实测。 复现：`lake build` 后运行 `python -B verify.py`。

**临界座号时钟对应亚指数逃逸。** 对正起点，记前 `K` 轮的时钟为 `C(K)`，加速高度为 `x_K`。[定理](https://github.com/op15066212/josephus-collatz-bridge/blob/d4894576a42e07f90ce470d39fbb0dafaa4a6b1f/ForwardSeatGrowth.lean#L172)：`C(K)/K → 1 + log(2)/log(3)`，当且仅当 `x_K → ∞` 且 `log(x_K)/K → 0`。时钟趋于临界值本身就蕴含逃逸；反过来，只有逃逸还不够，另需归一化对数高度趋零。定理不假设这样的轨道存在。

[有限对数账](https://github.com/op15066212/josephus-collatz-bridge/blob/d4894576a42e07f90ce470d39fbb0dafaa4a6b1f/ForwardSeatGrowth.lean#L39)精确记录 `log(x_K/x_0) = q(K)·log(3) − K·log(2) + E(K)`，其中 `E(K)` 是各奇步的 `log(1+1/(3x_i))` 之和。逃逸时这些单步修正趋零，因而 [`E(K)/K → 0`](https://github.com/op15066212/josephus-collatz-bridge/blob/d4894576a42e07f90ce470d39fbb0dafaa4a6b1f/ForwardSeatGrowth.lean#L83)（式中固定起点的对数除以 `K` 也趋零）。不能对周期轨道照搬：终端周期 `1→2→1` 每两步的对数修正是 `log(4/3)`，均值严格为正。独立用有理数验证了起点 1 至 400、长度 1、2、5、17、64 的 2,000 个有限前缀的乘积公式；这不验证无穷轨道。 复现形式证明：`lake build`、`python -B verify.py`。

**[不同奇高度的六次幂预算可认证终点下降](https://github.com/op15066212/josephus-collatz-bridge/blob/4a6473b2ae7976510eb68d260c7a6b4e67782d27/ForwardSeatBudget.lean#L121)。** 设前 `K` 步的原座号时钟为 `C(K)`，因此奇步数是 `q=C(K)−K`。若前 `K` 个高度都不低于 `L≥2`，且其中的奇高度互不相同，当 `(L−1+2q)·3^(6q) < (L−1)·2^(6K)` 时，第 `K` 步的高度严格小于起点。若不预先核对奇高度互异，则同一个整数不等式只保证“[终点下降，或窗口内已有奇高度重复](https://github.com/op15066212/josephus-collatz-bridge/blob/4a6473b2ae7976510eb68d260c7a6b4e67782d27/ForwardSeatBudget.lean#L139)”。时钟提供奇步数，不单独提供高度下界；不能把它当作无条件下降定理。

**[实例 3431](https://github.com/op15066212/josephus-collatz-bridge/blob/4a6473b2ae7976510eb68d260c7a6b4e67782d27/ForwardSeatBudget.lean#L158)。** 取 `L=3431`、`K=46`：前 46 个高度都不低于 3431 且互不相同，时钟为 75（即 29 次奇步）；上述整数不等式成立，终点是 3349。所有长度 1–46 的前缀都严格高于 `17/27` 门槛。独立用标准考拉兹步重放并核对了这 75 步；原座号时钟是由形式对应换算，不是对该规模圆环逐席枚举。复现：`lake build` 和 `python -B verify.py`。

[反例：起点不能代替全程下界](https://github.com/op15066212/josephus-collatz-bridge/blob/4a6473b2ae7976510eb68d260c7a6b4e67782d27/ForwardSeatBudget.lean#L179)。 `2→1→2` 的窗口若把起点 2 错当下界，就会通过不等式（`2187 < 4096`），却没有终点下降。

**模 6 的分组给出九次幂预算。** 起点不是 3 的倍数时，后续都不是 3 的倍数；任一正轨道从[首次奇步之后](https://github.com/op15066212/josephus-collatz-bridge/blob/8a7ece4fedceeb9ad5281a90e20480149562e228/ForwardSeatBudget.lean#L209)也落入这一区域。奇高度只能是模 6 的 1 或 5，同组间距至少为 6；两组套用同一个[间距预算引理](https://github.com/op15066212/josephus-collatz-bridge/blob/8a7ece4fedceeb9ad5281a90e20480149562e228/PeriodBridge.lean#L156)，旧的六次幂预算也改为复用此引理。对于输入高度下界 `L≥4`、奇高度互异、起点不被 3 整除的窗口，记 `q=C(K)−K`；若 `(L−3+3q)·3^(9q) < (L−3)·2^(9K)`，则[终点严格低于起点](https://github.com/op15066212/josephus-collatz-bridge/blob/8a7ece4fedceeb9ad5281a90e20480149562e228/ForwardSeatBudget.lean#L247)。两种预算适用条件不同，不能无条件用九次幂版替换六次幂版。

**[保留两个模 6 奇高度类别的下降证书](https://github.com/op15066212/josephus-collatz-bridge/blob/de55da540acbf1cb7879c644779fd6cd43347538/ForwardSeatBudget.lean#L287)**：在不含 3 因子的窗口里，分别记奇高度 `1 mod 6` 和 `5 mod 6` 的数量；不把两类过早平均，就得到保持乘积的下降预算。原座号时钟只提供总奇步数，不能单独确定类别分布。[类别版时钟下降](https://github.com/op15066212/josephus-collatz-bridge/blob/de55da540acbf1cb7879c644779fd6cd43347538/ForwardSeatBudget.lean#L318)。

**[91 的分离类别实例](https://github.com/op15066212/josephus-collatz-bridge/blob/de55da540acbf1cb7879c644779fd6cd43347538/ForwardSeatBudget.lean#L336)**：51 个加速步的奇步数为 32，两个类别分别为 10 与 22，终点为 80。用总数平均的九次幂预算不通过，而保留两个类别的预算通过。另有 [座号序列恢复类别](https://github.com/op15066212/josephus-collatz-bridge/blob/de55da540acbf1cb7879c644779fd6cd43347538/ForwardSeatBudget.lean#L395)；首个奇高度的类别不能由一个时钟读数单独确定，[5 与 7 的反例](https://github.com/op15066212/josephus-collatz-bridge/blob/de55da540acbf1cb7879c644779fd6cd43347538/ForwardSeatBudget.lean#L407) 保留了这个边界。

**[用每类最小允许高度求精确误差上界](https://github.com/op15066212/josephus-collatz-bridge/blob/daffac386ca6ced300c1fecd04de4751daa73c29/ForwardSeatBudget.lean#L424)**：对模 6 的一个奇高度类，若有 (n) 个互异输入、且类内下界为 (L_r)，则把每个输入按从小到大的秩换成 (L_r,L_r+6,…,L_r+6(n-1))，会把 `+1` 的乘积修正放大或保持不变。[极值集合](https://github.com/op15066212/josephus-collatz-bridge/blob/daffac386ca6ced300c1fecd04de4751daa73c29/ForwardSeatBudget.lean#L456)本身达到这个界；这是只知道类内下界和数量时的最坏情况，不主张极值集合按某个顺序构成考拉兹轨道。

**[343 的第 43 步](https://github.com/op15066212/josephus-collatz-bridge/blob/daffac386ca6ced300c1fecd04de4751daa73c29/ForwardSeatBudget.lean#L585)**：实际共同下界 31，模 6 的 1 类与 5 类的最低允许值分别为 31 和 35，两类计数为 10 和 17。用总时钟 70 得到 27 个奇步；分组十八次幂预算在共同下界 31 不通过，但[精确乘积证书](https://github.com/op15066212/josephus-collatz-bridge/blob/daffac386ca6ced300c1fecd04de4751daa73c29/ForwardSeatBudget.lean#L556)通过，终点 319 小于 343。这不是首次下降。用 `lake build` 与 `python -B verify.py` 复核。

**[闭合轨道的模 3 计数守恒](https://github.com/op15066212/josephus-collatz-bridge/blob/240f22cfdef5a52ee4b2507bdf5afdae0c9c964c/ForwardSeatBudget.lean#L645)**：设窗口长为 K，原座号时钟读数为 C，模 6 的 1 类、4 类输入分别有 u、v 次（含重复）。每个正整数非空回返都避开 3 的倍数，且满足 `C + u + 2v = 2K`。因此 u 不超过 `2K−C`，且 u 与 C 同奇偶。[奇高度互异时](https://github.com/op15066212/josephus-collatz-bridge/blob/240f22cfdef5a52ee4b2507bdf5afdae0c9c964c/ForwardSeatBudget.lean#L754)，这里的 u 正是精确乘积预算使用的 1 类计数。开放窗口还必须保留[首尾模 3 的差项](https://github.com/op15066212/josephus-collatz-bridge/blob/240f22cfdef5a52ee4b2507bdf5afdae0c9c964c/ForwardSeatBudget.lean#L632)。

**[同一时钟，不同回返](https://github.com/op15066212/josephus-collatz-bridge/blob/240f22cfdef5a52ee4b2507bdf5afdae0c9c964c/ForwardSeatBudget.lean#L764)**：1 → 2 → 1 与 5 → 8 → 4 的两轮时钟都为 3，模 6 的 1 类输入却分别有 1 次与 0 次。第二条轨道违反回返所需的同奇偶条件，第一条满足且确实回返。独立逐位报三复核：81 人圈读取 4、7、7；189 人圈读取 10、20、16。另以标准考拉兹步复核 50,000 个窗口前缀的守恒式；普遍结论由 Lean 证明，守恒条件本身不是回返充分条件。复现：`lake build` 与 `python -B verify.py`。

[守恒恰好等价于首尾模 3 指示量相同](https://github.com/op15066212/josephus-collatz-bridge/blob/267c4f6e77285facc115c57e61a2e8f0230c2ad3/ForwardSeatBudget.lean#L776)，不等价于高度回返。[5 → 8 的一轮反例](https://github.com/op15066212/josephus-collatz-bridge/blob/267c4f6e77285facc115c57e61a2e8f0230c2ad3/ForwardSeatBudget.lean#L786)通过完整守恒测试，但没有闭合。

**[有限座号升降串的二进制起点与三进制终点](https://github.com/op15066212/josephus-collatz-bridge/blob/ef3918a62dc25e7cfde23631e5914b860e050ebb/ForwardSeatWords.lean#L91)**：对长 K 的一条升降串，设最小非负代表为 x，奇步数为 q。所有非负起点恰为 `x + 2^K t`，终点恰为 `T^K(x) + 3^q t`，其中 t 为非负整数。终点模 `3^q` 由升降串确定；要再确定 a 位，恰好需要知道 t 模 `3^a`。[精度双向定理](https://github.com/op15066212/josephus-collatz-bridge/blob/ef3918a62dc25e7cfde23631e5914b860e050ebb/ForwardSeatWords.lean#L105) · [相邻提升达到精度上限](https://github.com/op15066212/josephus-collatz-bridge/blob/ef3918a62dc25e7cfde23631e5914b860e050ebb/ForwardSeatWords.lean#L114)。

**[有限可实现，无限不保证](https://github.com/op15066212/josephus-collatz-bridge/blob/ef3918a62dc25e7cfde23631e5914b860e050ebb/ForwardSeatWords.lean#L181)**：每条有限升降串都有正整数起点；但[全上升的无限串没有正整数起点](https://github.com/op15066212/josephus-collatz-bridge/blob/ef3918a62dc25e7cfde23631e5914b860e050ebb/ForwardSeatWords.lean#L196)。实例 [3 与 11](https://github.com/op15066212/josephus-collatz-bridge/blob/ef3918a62dc25e7cfde23631e5914b860e050ebb/ForwardSeatWords.lean#L129)：405 人圈逐位读出 7、14、29、23；1,053 人圈读出 19、41、91、70。两条序列都是升、升、不升，对应终点 4 与 13，模 9 同余而模 27 不同余。独立计算另核对了 5,115 对有限起点与提升；普遍结论由 Lean 证明。复现：`lake build` 与 `python -B verify.py`。

**[无限升降串的正整数实现判据](https://github.com/op15066212/josephus-collatz-bridge/blob/15ed6b4291ea01fd1918c0a2b8c585bfcb8d4370/ForwardSeatWords.lean#L275)**：取每个长度 K 前缀唯一落在 `[0, 2^K)` 内的代表 `r_K`。向后加一轮，代表只能保持不变或加上 `2^K`。因此[有界恰好等价于最终恒定](https://github.com/op15066212/josephus-collatz-bridge/blob/15ed6b4291ea01fd1918c0a2b8c585bfcb8d4370/ForwardSeatWords.lean#L205)，恒定值就是整个串唯一的非负整数起点。若要求正整数，还须至少出现一次上升；全不升只对应 0。这是对整个无限串的等价判据，不是给任意无限输入一个有限时间判定算法。

**[正整数路径不会从某一轮起永远不升](https://github.com/op15066212/josephus-collatz-bridge/blob/15ed6b4291ea01fd1918c0a2b8c585bfcb8d4370/ForwardSeatWords.lean#L308)**。例如，只有首轮上升而之后全不升的串，每个有限前缀都可实现，整串却没有正整数起点。独立复算了长度 0 至 7 的全部 255 条有限串；在实例中，`1↔2` 的升降串代表稳定于 1，从起点 3 的串稳定于 3。另把已有仿射提升归入[共同底层定理](https://github.com/op15066212/josephus-collatz-bridge/blob/15ed6b4291ea01fd1918c0a2b8c585bfcb8d4370/AcceleratedWordAffine.lean#L23)，三个模块共用证明。复现：`lake build` 与 `python -B verify.py`。

**[无限循环一个有限座号块，有精确整数判据](https://github.com/op15066212/josephus-collatz-bridge/blob/1586328f6564b923aecc7e4418f17c9ce507eea5/ForwardSeatWords.lean#L445)**。长 K 的块取最小正代表 a（即 `1≤a≤2^K` 的唯一代表），令 b 为第 K 步高度、q 为奇步数、D 为 `2^K−3^q`。无限重复该块可由正整数实现，当且仅当 `D>0`、`b≥a` 且 `D ∣ (b−a)`；此时唯一的回返起点是 `a+2^K·((b−a)/D)`，其中先做括号内的整除。[完整升降串平移不变等价于高度回返](https://github.com/op15066212/josephus-collatz-bridge/blob/1586328f6564b923aecc7e4418f17c9ce507eea5/ForwardSeatWords.lean#L363)。

**[有限可读却不能循环：升、不升、升、不升、升](https://github.com/op15066212/josephus-collatz-bridge/blob/1586328f6564b923aecc7e4418f17c9ce507eea5/ForwardSeatWords.lean#L471)**。起点 1 的这个五轮块给出 b=2、q=3、D=5。增益和符号两关都通过，但 5 不整除 1。独立逐位报三：2,187 人圈依次读出 4、7、7、14、14、29。另独立穷举长度 1 至 12 的 8,190 个块，只有 1↔2 的交替块通过；这不是对任意长度的排除。[最终周期与高度回返等价](https://github.com/op15066212/josephus-collatz-bridge/blob/1586328f6564b923aecc7e4418f17c9ce507eea5/ForwardSeatWords.lean#L480)，[最终出现以上升开头的交替尾串与到达 1 等价](https://github.com/op15066212/josephus-collatz-bridge/blob/1586328f6564b923aecc7e4418f17c9ce507eea5/ForwardSeatWords.lean#L497)。复现：`lake build` 与 `python -B verify.py`。

公开入口 [`ChainReading.seatPrefixLoopStart`](https://github.com/op15066212/josephus-collatz-bridge/blob/5baac6396810913aa3fd7a62565fddd0623d6e49/ForwardSeatWords.lean#L527) 返回唯一回返起点或 `none`；[正确性定理](https://github.com/op15066212/josephus-collatz-bridge/blob/5baac6396810913aa3fd7a62565fddd0623d6e49/ForwardSeatWords.lean#L538)同时排除误报和漏报。在 Lean 导入 `ForwardSeatWords` 后，[两个可执行样例](https://github.com/op15066212/josephus-collatz-bridge/blob/5baac6396810913aa3fd7a62565fddd0623d6e49/ForwardSeatWords.lean#L585)分别得到 `seatPrefixLoopStart 1 2 = some 1` 与 `seatPrefixLoopStart 1 5 = none`。

**[直接读升降位，不必先找代表起点](https://github.com/op15066212/josephus-collatz-bridge/blob/5a42ec44ab71bfd634811951512c8fa097676352/ForwardSeatBlock.lean#L127)**。从 0 累计仿射常数 C：第 i 位上升则令 `C←3C+2^i`，不上升则不变。长度 K、上升 q 次的非空块可无限重复，当且仅当 `D=2^K−3^q>0`、`C>0` 且 `D∣C`；通过时返回 `C/D`。[直接核验器正确性](https://github.com/op15066212/josephus-collatz-bridge/blob/5a42ec44ab71bfd634811951512c8fa097676352/ForwardSeatBlock.lean#L135) · [与代表起点版输出完全一致](https://github.com/op15066212/josephus-collatz-bridge/blob/5a42ec44ab71bfd634811951512c8fa097676352/ForwardSeatBlock.lean#L236)。

**[从周期块的任意位置开始读，判定不变](https://github.com/op15066212/josephus-collatz-bridge/blob/5a42ec44ab71bfd634811951512c8fa097676352/ForwardSeatBlock.lean#L217)**：循环移位不能把不成立的块变成成立的块；若成立，向前移 J 位就把回返起点沿考拉兹轨道推进 J 个加速步。[起点迁移](https://github.com/op15066212/josephus-collatz-bridge/blob/5a42ec44ab71bfd634811951512c8fa097676352/ForwardSeatBlock.lean#L195)。独立复算了长度 1 至 12 的 8,190 个块，与代表起点版逐项对照，并检查了全部循环移位。例如块 `10` 和 `01` 分别返回 1 与 2；块 `10101` 的 C=37、D=5，五个移位都不通过。复现：`lake build`、`python -B verify.py`，或在 Lean 导入 `ForwardSeatBlock` 调用 `ChainReading.seatBlockLoopStart`。

**[循环移位连约分后的分母也保持不变](https://github.com/op15066212/josephus-collatz-bridge/blob/403825959ee03cde256695c2906426c45f3e16d2/ForwardSeatBlock.lean#L441)**。长 K 的块有 q 次上升，令 `D=2^K−3^q`，仿射常数为 C。把第一位移到末尾，新常数 R 满足 [`2R=3C+D`（第一位上升）或 `2R=C`（第一位不升）](https://github.com/op15066212/josephus-collatz-bridge/blob/403825959ee03cde256695c2906426c45f3e16d2/ForwardSeatBlock.lean#L282)；这条有符号等式对净增长块也成立。当 D>0，C/D 约分后的分母 `D/gcd(D,C)` 在所有循环移位下相同。若 C>0，[分母为 1 恰好是存在正整数回返的条件](https://github.com/op15066212/josephus-collatz-bridge/blob/403825959ee03cde256695c2906426c45f3e16d2/ForwardSeatBlock.lean#L465)。

**[五轮反例的精确信息](https://github.com/op15066212/josephus-collatz-bridge/blob/403825959ee03cde256695c2906426c45f3e16d2/ForwardSeatBlock.lean#L458)**：`10101` 的五个仿射固定点依次为 37/5、58/5、29/5、46/5、23/5。分子随读块起点改变，分母始终为 5；这些分数是候选固定点，不是正整数轨道。复算命令：`python -B scripts/check-seat-block-denominator.py`（[脚本](https://github.com/op15066212/josephus-collatz-bridge/blob/403825959ee03cde256695c2906426c45f3e16d2/scripts/check-seat-block-denominator.py)）；默认核对长度 1 至 14 的 32,766 个块、343,819 次正缺口分母比较。普遍结论由 Lean 证明，复现可运行 `lake build` 与 `python -B verify.py`。

**[约分分母恰好是实现该周期块的最小奇加法参数](https://github.com/op15066212/josephus-collatz-bridge/blob/e5469665fd2108c4e4a8491adc2738fd09fa8584/ForwardSeatScaled.lean#L173)**。把奇步改为 `(3n+d)/2`，偶步仍为 `n/2`；d 取正奇数，d=1 就是普通加速考拉兹。若块的净缺口 D 与仿射常数 C 都为正，记 `m=D/gcd(D,C)`。那么这个块能在参数 d 下形成正整数周期，[当且仅当 m 整除 d](https://github.com/op15066212/josephus-collatz-bridge/blob/e5469665fd2108c4e4a8491adc2738fd09fa8584/ForwardSeatScaled.lean#L95)；成立时，给定起读位置的高度序列唯一。

**[五轮块在 d=5 下确实回返](https://github.com/op15066212/josephus-collatz-bridge/blob/e5469665fd2108c4e4a8491adc2738fd09fa8584/ForwardSeatScaled.lean#L205)**：`10101` 从 37 经 58、29、46、23 回到 37；[d=1 下没有这个块的正整数实现](https://github.com/op15066212/josephus-collatz-bridge/blob/e5469665fd2108c4e4a8491adc2738fd09fa8584/ForwardSeatScaled.lean#L228)。这是改变奇步规则后的周期，不是普通考拉兹反例。复算：`python -B scripts/check-seat-block-denominator.py --max-length 10 --scaled`（[脚本](https://github.com/op15066212/josephus-collatz-bridge/blob/e5469665fd2108c4e4a8491adc2738fd09fa8584/scripts/check-seat-block-denominator.py)），逐步重放了 1,625 个符合前提的块，每块检查最小参数和三倍参数，共 3,250 条整数闭路。普遍命题由 Lean 证明，可运行 `lake build` 与 `python -B verify.py` 验证。

**[同一周期块在更大可行参数下只会整体放大](https://github.com/op15066212/josephus-collatz-bridge/blob/b739b5e85904217c6d1445332d52ea8247a2117e/ForwardSeatScaled.lean#L317)**。设最小奇参数为 m，可行奇参数为 d，放大倍数 `s=d/m`。设最小参数下各轮高度为 `u_j`，则参数 d 下的各轮高度恰为 `s·u_j`，并且[每轮都有 `gcd(d,v_j)=s`](https://github.com/op15066212/josephus-collatz-bridge/blob/b739b5e85904217c6d1445332d52ea8247a2117e/ForwardSeatScaled.lean#L245)。因此任取一个相位就能读出公共倍数；在最小参数下，每个高度都与 m 互素。

**[d=15 的五轮周期是 d=5 的三倍](https://github.com/op15066212/josephus-collatz-bridge/blob/b739b5e85904217c6d1445332d52ea8247a2117e/ForwardSeatScaled.lean#L364)**：111 → 174 → 87 → 138 → 69 → 111，各轮与 15 的最大公因数都是 3。[奇倍放大与单步更新交换](https://github.com/op15066212/josephus-collatz-bridge/blob/b739b5e85904217c6d1445332d52ea8247a2117e/ForwardSeatScaled.lean#L338)；[偶倍不行](https://github.com/op15066212/josephus-collatz-bridge/blob/b739b5e85904217c6d1445332d52ea8247a2117e/ForwardSeatScaled.lean#L378)，例如 `scaledTc 2 2=1` 而 `2·scaledTc 1 1=4`。这里保留的是升降块对应的奇偶串，不声称已为每个参数 d 构造实体报三圆环。复算入口：[脚本](https://github.com/op15066212/josephus-collatz-bridge/blob/b739b5e85904217c6d1445332d52ea8247a2117e/scripts/check-seat-block-denominator.py) `python -B scripts/check-seat-block-denominator.py --max-length 10 --scaled`，重放 3,250 条闭路并逐轮检查公因数。

**[同一报三删除规则实现所有正奇参数的有限轨道](https://github.com/op15066212/josephus-collatz-bridge/blob/d64ccb7b30bd5b9eb7cf79e2ced2f0a9d32eaaab/ScaledJosephusRead.lean#L94)**。每轮仍按三报数删人，按游标读一个幸存原座号，反去此前各圈的位移后取读数 z：若 z 是 3 的倍数就用 `z/3` 更新，否则用 `z+(d−1)/2`。改变的是读完后的游标政策，不是报数和删人规则。[一步解码](https://github.com/op15066212/josephus-collatz-bridge/blob/d64ccb7b30bd5b9eb7cf79e2ced2f0a9d32eaaab/ScaledJosephusRead.lean#L35)正好等于加速的 `3n+d` 规则，[相邻原座号严格上升](https://github.com/op15066212/josephus-collatz-bridge/blob/d64ccb7b30bd5b9eb7cf79e2ced2f0a9d32eaaab/ScaledJosephusRead.lean#L65)仍等价于当前高度为奇数。任意预先指定的有限地平线，可以在同一只足够大的实体圈上实现；不主张一只有限圈可以无限运行。

**[参数 5 的实体五轮对照](https://github.com/op15066212/josephus-collatz-bridge/blob/d64ccb7b30bd5b9eb7cf79e2ced2f0a9d32eaaab/ScaledJosephusRead.lean#L133)**：32,076 人圈逐位报三，六次原座读数是 58、133、101、236、182、428；游标则为 37、58、29、46、23、37。闭合的是游标高度，不是原座号。用 `python -B scripts/check-scaled-josephus-read.py` [复算 120 组实体圈](https://github.com/op15066212/josephus-collatz-bridge/blob/d64ccb7b30bd5b9eb7cf79e2ced2f0a9d32eaaab/scripts/check-scaled-josephus-read.py)；统一证明用 `lake build` 与 `python -B verify.py`。

**[原座号加圈次可反解游标](https://github.com/op15066212/josephus-collatz-bridge/blob/26335768edb0a6e431937074f6111c30a728ad3a/ScaledJosephusRead.lean#L151)**。第 j 轮的原座号减 2 后，重复 j+1 次取 `⌊2n/3⌋`，即可恢复游标高度，无须知道参数。若两次相邻原座号严格上升，由反解的高度 h、h' 立即[恢复参数 `d=2h'−3h`](https://github.com/op15066212/josephus-collatz-bridge/blob/26335768edb0a6e431937074f6111c30a728ad3a/ScaledJosephusRead.lean#L176)。对于同一个正起点，不同正奇参数在首个奇输入之后的第一条读数才分开；[整个读数流唯一确定起点和参数](https://github.com/op15066212/josephus-collatz-bridge/blob/26335768edb0a6e431937074f6111c30a728ad3a/ScaledJosephusRead.lean#L274)。[起点 0 无法识别参数](https://github.com/op15066212/josephus-collatz-bridge/blob/26335768edb0a6e431937074f6111c30a728ad3a/ScaledJosephusRead.lean#L289)。

**[同一只 3,645 人圈上的对照](https://github.com/op15066212/josephus-collatz-bridge/blob/26335768edb0a6e431937074f6111c30a728ad3a/ScaledJosephusRead.lean#L226)**：起点 8 时，参数 1 的读数为 14、11、10、10、20，参数 5 的读数为 14、11、10、10、34。第五次读取才有差异；最后一对读数分别还原参数 1 与 5。两种读法都满足[同一圈的容量条件](https://github.com/op15066212/josephus-collatz-bridge/blob/26335768edb0a6e431937074f6111c30a728ad3a/ScaledJosephusRead.lean#L94)。复现：`lake build`、`python -B verify.py` 和 [逐位报数复算](https://github.com/op15066212/josephus-collatz-bridge/blob/26335768edb0a6e431937074f6111c30a728ad3a/scripts/check-scaled-josephus-read.py) `python -B scripts/check-scaled-josephus-read.py`。

**[固定读法需要多大的圆环，可以精确算出](https://github.com/op15066212/josephus-collatz-bridge/blob/c69783d418b14293009b6c7fdb9c4f9f8573d5d4/ScaledJosephusRead.lean#L337)。** 对齐圆环大小为 `3^K·B`，第 j 次（从 0 起）读取零基秩 `h_j+1`，该轮幸存 `2^(j+1)·3^(K−j−1)·B` 个座位。最小 B 是前 K 轮的 `⌊(h_j+1)/(2^(j+1)·3^(K−j−1))⌋+1` 的最大值；K=0 时取 0。小于这个 B 时，[至少有一轮读不到](https://github.com/op15066212/josephus-collatz-bridge/blob/c69783d418b14293009b6c7fdb9c4f9f8573d5d4/ScaledJosephusRead.lean#L349)。这是对齐圆环族中固定读法的最小值，不涉及其他圆环大小或读法。

**[实体失败边界](https://github.com/op15066212/josephus-collatz-bridge/blob/c69783d418b14293009b6c7fdb9c4f9f8573d5d4/ScaledJosephusRead.lean#L386)：** 参数 5、从 37 起读三轮，108 人圈在第二轮失去所需秩（59 不在 48 个幸存座位内），135 人圈完整读出 58、133、101。上轮从 8 起的参数对照，在[同一只 243 人圈](https://github.com/op15066212/josephus-collatz-bridge/blob/c69783d418b14293009b6c7fdb9c4f9f8573d5d4/ScaledJosephusRead.lean#L398)就已足够；3,645 人只是原先的充分大小。脚本 [`check-scaled-josephus-read.py`](https://github.com/op15066212/josephus-collatz-bridge/blob/c69783d418b14293009b6c7fdb9c4f9f8573d5d4/scripts/check-scaled-josephus-read.py) 对 120 组实例逐位复算最小值及少一个 B 的失败。

**[容量边界不能证明收敛](https://github.com/op15066212/josephus-collatz-bridge/blob/c69783d418b14293009b6c7fdb9c4f9f8573d5d4/ScaledJosephusRead.lean#L441)。** 对固定起点 x 和正奇参数 d，只要 `K−1 ≥ 3(x+d+1)`，就有最小 B=1，不需要轨道有界。因为圆环大小 `3^K` 仍随 K 增长，B=1 并不是固定大小圆环上的无限实现。复现：`lake build`、`python -B verify.py`、`python -B scripts/check-scaled-josephus-read.py`。

**[普通考拉兹的非终端回返至少要 233 个加速步](https://github.com/op15066212/josephus-collatz-bridge/blob/61672a5820c39ae77f511ed387379e0f06bd464a/ForwardSeatCycleBound.lean#L108)。** 设加速回返长度为 K，原座号时钟为 C，故奇步数 `q=C−K`。若回返窗口不经过 1，则 `q≥147`、`K≥233`，从而 `C≥380`。Lean 核验 1 至 4,095 都能到 1，所以假设的回返各高度至少为 4,096；再结合 `3^q<2^K` 与 `2^K·4096^q≤12289^q`，只需对 `q=0,…,146` 各核查一个最小允许步长，不必枚举全部升降块。

**[排除法的边界](https://github.com/op15066212/josephus-collatz-bridge/blob/61672a5820c39ae77f511ed387379e0f06bd464a/ForwardSeatCycleBound.lean#L118)：** 两个整数不等式都允许 `(K,q)=(233,147)`，这不是发现周期。独立脚本按 K 反向检查最大 q，并逐步重放 4,095 个起点：[复算入口](https://github.com/op15066212/josephus-collatz-bridge/blob/61672a5820c39ae77f511ed387379e0f06bd464a/scripts/check-seat-cycle-floor.py) `python -B scripts/check-seat-cycle-floor.py`。形式核验运行 `lake build` 和 `python -B verify.py`。本结果是仓内可复验的下界，不是文献最强下界；例如 [Hercher](https://arxiv.org/abs/2201.00406) 已排除局部最小点数至多 90 的非平凡循环。

**[八轮筛分把候选周期最小点压到模 256 的 19 类](https://github.com/op15066212/josephus-collatz-bridge/blob/ddfe584b4246034ae7ec21c9b150472b19d5a3c1/ForwardSeatCycleBound.lean#L144)。** 对代表 r 的某个前缀，若终点不大于 r，且前缀的奇步数 q 满足 `3^q<2^j`，则这个代表的每个正提升都严格下降。留在区间 [4096,32768) 的 2,128 个候选起点全部到达 1，故[任何未经过 1 的正回返的最小高度至少为 32768](https://github.com/op15066212/josephus-collatz-bridge/blob/ddfe584b4246034ae7ec21c9b150472b19d5a3c1/ForwardSeatCycleBound.lean#L199)。

**[改进后的仓内回返下界](https://github.com/op15066212/josephus-collatz-bridge/blob/ddfe584b4246034ae7ec21c9b150472b19d5a3c1/ForwardSeatCycleBound.lean#L227)：** 至少 306 个奇步、485 个加速步，对应座号时钟至少 791。两个整数增长不等式仍允许 [(485,306)](https://github.com/op15066212/josephus-collatz-bridge/blob/ddfe584b4246034ae7ec21c9b150472b19d5a3c1/ForwardSeatCycleBound.lean#L256)，不是周期实例；文献已有更强结论。脚本 `python -B scripts/check-seat-cycle-floor.py` 独立复算筛分、候选轨道与算术边界。两版下界现在共用同一条 Lean 转移证明；复现 `lake build` 和 `python -B verify.py`。

**[给定升降前缀，下降门槛可以精确算出](https://github.com/op15066212/josephus-collatz-bridge/blob/aa16c2e9f05153c934b4491e1f41275213a801b8/ForwardSeatDescentThreshold.lean#L26)。** 固定长度 K 的串，取同类起点 `r+2^K·t`，记 `b=T^K(r)`、`D=2^K−3^q`，其中 q 是该串的奇步数。若 D≤0，同类起点在该终点都不下降；若 D>0，下降恰好当 t 达到整数门槛：b<r 时为 0，否则为 `⌊(b−r)/D⌋+1`。[整个有限窗口的门槛](https://github.com/op15066212/josephus-collatz-bridge/blob/aa16c2e9f05153c934b4491e1f41275213a801b8/ForwardSeatDescentThreshold.lean#L156)是把各前缀的门槛换算到同一提升单位后取最小；若所有前缀都不能下降，则没有门槛。

**[原来的八轮筛分恰好划出了下降边界](https://github.com/op15066212/josephus-collatz-bridge/blob/aa16c2e9f05153c934b4491e1f41275213a801b8/ForwardSeatDescentThreshold.lean#L173)。** 对模 256 的 19 个保留类，任意正提升的前八轮都不下降；其余 237 类在前八轮必降。保留并不表示后面也不下降。另一个边界：[起点 1 的五轮终点是 2，而同串的第一个提升 33 到 29](https://github.com/op15066212/josephus-collatz-bridge/blob/aa16c2e9f05153c934b4491e1f41275213a801b8/ForwardSeatDescentThreshold.lean#L82)；这个类恰在 t=1 跨过终点下降门槛。独立脚本 `python -B scripts/check-seat-cycle-floor.py` 逐步复算了 8,188 组提升窗口；普遍结论由 Lean 验证。

**[座号时钟给出有限块内的不降比例上界](https://github.com/op15066212/josephus-collatz-bridge/blob/522a05fa3a97330c831ea30cce167980c3c5f681/ForwardSeatWindowDensity.lean#L29)。** 对任意起点 a≥147、任意奇步长 d 和 n≥1，在 a+d·i（0≤i<2^(8n)）这一整块里，前 8n 个加速步始终不低于起点的比例至多为 `(6561/8192)^n / 2`。不降迫使[座号时钟超过 13n](https://github.com/op15066212/josephus-collatz-bridge/blob/522a05fa3a97330c831ea30cce167980c3c5f681/ForwardSeatWindowDensity.lean#L14)，也就是至少有 5n+1 个奇步；对整块求和的奇步计数矩则固定为 `3^(8n)`。这个上界给出有限停止时刻的经典密度一结论的一种推导（[Terras 1976](https://doi.org/10.4064/aa-30-3-241-252)，Everett 独立得出）：先固定 n 切分连续整数，首尾不完整块在密度极限中消失，再令 n 增大。这一步极限推论是文字推导；有限块不等式已经过 Lean 核验。

**[密度小不等于不存在](https://github.com/op15066212/josephus-collatz-bridge/blob/522a05fa3a97330c831ea30cce167980c3c5f681/ForwardSeatWindowDensity.lean#L60)。** 对每个 K，都存在一个至少为 147 的起点，前 K 轮全是奇步，因而整段不降。起点可以随 K 变化，这不是反例轨道。[每个正对齐的 256 起点块](https://github.com/op15066212/josephus-collatz-bridge/blob/522a05fa3a97330c831ea30cce167980c3c5f681/ForwardSeatWindowDensity.lean#L83)则精确有 19 个起点前八轮不降。独立复算：`python -B scripts/check-seat-cycle-floor.py`，对多组奇步长及 8、16 轮逐步验算。

**[按奇偶分别加权，可进一步压低有限块的不降比例](https://github.com/op15066212/josephus-collatz-bridge/blob/28c977a4c094f3e3749d695284b069a0ac690ae3/ForwardSeatWindowDensity.lean#L133)。** 首项至少为 147、步长为奇数时，取一块 `2^(27n)` 个起点（n≥1），前 27n 个加速步不降的比例至多为 `(10/17)·(2/5)^n`。关键是[任意权重的恒等式](https://github.com/op15066212/josephus-collatz-bridge/blob/28c977a4c094f3e3749d695284b069a0ac690ae3/OrbitMass.lean#L36)：偶步权 e、奇步权 o 时，长度 K 的完整块总权恰为 `(e+o)^K`，原来只给奇步权 2 是它的特例，复用同一证明。座号时钟的不降条件在长度 27n 上迫使至少 17n+1 个奇步；代入 `e=10, o=17` 即得上界。独立脚本复算 135 组有限块加权和，另以二项式尾和复查若干尺度的计数上界；它们不是逐轨道的最终下降证明。

**[给定有限轮数，足够大的起点只看前缀系数就能判定是否下降](https://github.com/op15066212/josephus-collatz-bridge/blob/a2b91c1d00e926bfaa16f81cf55d0dea6098e960/ForwardSeatFirstContraction.lean#L55)。** 取 K 个加速步，若 `3x≥K·2^K`，那么前 K 步有严格下降，当且仅当某个前缀 j 满足 `3^q(j)<2^j`（q(j) 为该前缀的奇步数）；[首次满足的轮数就是首次实际下降的轮数](https://github.com/op15066212/josephus-collatz-bridge/blob/a2b91c1d00e926bfaa16f81cf55d0dea6098e960/ForwardSeatFirstContraction.lean#L88)。证明只对首次收缩之前的奇步累加修正量，每次在归一化高度上至多贡献 1/3；更细的[整数缺口证书](https://github.com/op15066212/josephus-collatz-bridge/blob/a2b91c1d00e926bfaa16f81cf55d0dea6098e960/ForwardSeatFirstContraction.lean#L35)保留 `3x·(2^j−3^q(j))>q(j)·3^q(j)` 这一条件。这是 [Terras 的系数停止时间问题](https://doi.org/10.4064/aa-30-3-241-252)的有限范围证书，不宣称两个停止时间对所有大于 1 的起点总相同。

**[同一奇偶类的下降门槛有统一上界](https://github.com/op15066212/josephus-collatz-bridge/blob/a2b91c1d00e926bfaa16f81cf55d0dea6098e960/ForwardSeatFirstContraction.lean#L121)。** 对起点 `r+2^K·t`，若有某个收缩前缀，有限窗口的最小下降提升量至多为 `⌈K/3⌉`；若没有收缩前缀，则任何提升都不降。[边界样本](https://github.com/op15066212/josephus-collatz-bridge/blob/a2b91c1d00e926bfaa16f81cf55d0dea6098e960/ForwardSeatFirstContraction.lean#L164)：起点 1 在两步后回到 1，系数却为 `3/4`，说明不加高度条件不能直接推论。它不是起点大于 1 的反例。用 `python -B scripts/check-seat-cycle-floor.py` 独立逐步复算了 6,141 个提升窗口。

**[不降窗口的精确计数递推](https://github.com/op15066212/josephus-collatz-bridge/blob/26b8afbd5986341a4699851184d81dd7bc10d797/ForwardSeatPrefixCount.lean#L93)。** 令 `C(k,q)` 为前 `k` 轮没有收缩前缀、且恰有 `q` 个奇步的模 `2^k` 剩余类数。同一个剩余类的两个提升相差 `2^k`；前 `k` 步的奇偶相同，第 `k+1` 步一奇一偶。因此若 `2^(k+1) ≤ 3^q`，下一行等于 `C(k,q) + C(k,q−1)`，否则为零；初值只有 `C(0,0)=1`，负下标视为零。轨道高度并不相等。

[Lean 核验了逐行算法](https://github.com/op15066212/josephus-collatz-bridge/blob/26b8afbd5986341a4699851184d81dd7bc10d797/ForwardSeatPrefixCount.lean#L145)：截至第 `K` 行只有二次量级的表项，无须遍历 `2^K` 个起点。对齐块 `[2^K t, 2^K(t+1))` 在 `K ≤ 3t` 时，[行和恰好等于实际不降起点数](https://github.com/op15066212/josephus-collatz-bridge/blob/26b8afbd5986341a4699851184d81dd7bc10d797/ForwardSeatPrefixCount.lean#L173)。[三个经内核核算的行和](https://github.com/op15066212/josephus-collatz-bridge/blob/26b8afbd5986341a4699851184d81dd7bc10d797/ForwardSeatPrefixCount.lean#L183)是 `19, 2114, 286581`（分别对应 `K=8,16,24`）。`python -B scripts/check-seat-cycle-floor.py` 用显式分支独立复算三行，并对前两行逐起点比对了完整的奇步数直方图。这是有限块计数，不排除单个起点永远不降。

**[精确直方图不依赖对齐](https://github.com/op15066212/josephus-collatz-bridge/blob/42a60f6420a3eaf5807e66d284fde30bedf284f8/ForwardSeatPrefixCount.lean#L243)。** 取完整的 `2^K` 项等差块 `a+d·i`。如果 `d` 为奇数且 `3a ≥ K·2^K`，则实际不降起点按奇步数分组后，恰好是同一递推的整行 `C(K,q)`；[总数](https://github.com/op15066212/josephus-collatz-bridge/blob/42a60f6420a3eaf5807e66d284fde30bedf284f8/ForwardSeatPrefixCount.lean#L266)与首项和奇步长无关。原因是乘以奇步长再平移会置换模 `2^K` 的剩余类，降低到代表元时保留每个前缀的奇步数。两处前缀平移证明已合用同一个引理。

[两个条件各有反例](https://github.com/op15066212/josephus-collatz-bridge/blob/42a60f6420a3eaf5807e66d284fde30bedf284f8/ForwardSeatPrefixCount.lean#L277)：`K=1` 的块 `{2,4}` 高度足够，却因步长为偶数而没有不降起点，递推给 1；`K=2` 的块 `{1,2,3,4}` 步长为奇数，却因首项过低而有 2 个不降起点，递推也给 1。复算命令 `python -B scripts/check-seat-cycle-floor.py` 对 `K=8,16` 各比对三个块的完整直方图，包含达到高度下界的非对齐块。

**[给出首次下降轮次的精确分布](https://github.com/op15066212/josephus-collatz-bridge/blob/5bd4b2888d63880aec1f00a0e8e019dba1f97341/ForwardSeatPrefixCount.lean#L343)。** 取首项 `a`、奇步长的完整 `2^(k+1)` 项等差块，并要求 `3a ≥ (k+1)·2^(k+1)`。按前 `k` 步的奇步数 `q` 分组，恰在第 `k+1` 步首次严格下降的起点数，在 `3^q < 2^(k+1)` 时是 `C(k,q)`，否则为零。每个合格的前缀恰贡献一个偶步延伸；奇步不能把尚未收缩的系数变成收缩。

[该组非空恰好当](https://github.com/op15066212/josephus-collatz-bridge/blob/5bd4b2888d63880aec1f00a0e8e019dba1f97341/ForwardSeatPrefixCount.lean#L409) `2^k ≤ 3^q < 2^(k+1)`；充分性可把 `q` 个奇步放在前面，再接偶步。[每层至多一个这样的 `q`](https://github.com/op15066212/josephus-collatz-bridge/blob/5bd4b2888d63880aec1f00a0e8e019dba1f97341/ForwardSeatPrefixCount.lean#L430)。例如第 1、2、4、5 步允许首次下降，第 3、6 步在上述块内不可能。复现：`python -B scripts/check-seat-cycle-floor.py` 对第 1–12 步、每步三个完整块逐起点比对了 36 个首次下降直方图。这里的非空只保证块中存在相应起点，不保证任何指定起点终将下降。

**[前 24 个加速步不再需要随窗口增长的起点高度条件](https://github.com/op15066212/josephus-collatz-bridge/blob/e31322c00667340fd24ccac6c7c8a09dd268590d/ForwardSeatOffsetBound.lean#L132)。** 对任意整数起点 `x ≥ 2`，如果前 24 步内有首次系数收缩，那么该轮正是首次实际跌破起点；对任何不超过 24 步的窗口，不降与没有收缩前缀等价。不能把 `x ≥ 2` 换成 `x ≥ 1`：从 1 出发两步系数收缩，却回到 1。

[证明](https://github.com/op15066212/josephus-collatz-bridge/blob/e31322c00667340fd24ccac6c7c8a09dd268590d/ForwardSeatOffsetBound.lean#L45)对精确仿射式 `2^k T^k(x)=3^q x+b` 的加性项 `b` 按深度和奇步数计算上界：偶步保持 `b`，奇步改成 `3b+2^k`，删去已收缩的状态。表项是上界，不假定每个表项都能由同一初值实现。[Lean 内核核算](https://github.com/op15066212/josephus-collatz-bridge/blob/e31322c00667340fd24ccac6c7c8a09dd268590d/ForwardSeatOffsetBound.lean#L64)给出 `x ≥ 25` 时的有限统一条件，再逐一核验 2 至 24。复现：`python -B scripts/check-seat-cycle-floor.py` 显式分支，独立检查了 81,119 个首次收缩奇偶串及上述 23 个小起点。结论不声称 24 步之内必有收缩。

**[把无需额外高度条件的窗口延长到 256 步](https://github.com/op15066212/josephus-collatz-bridge/blob/2afa3960cfc728b26342b57458008c75374f4589/ForwardSeatOffsetBound.lean#L221)。** 对任意 `x ≥ 2` 和 `K ≤ 256`，前 `K` 轮不下降，当且仅当没有系数收缩前缀。若首次收缩发生在第 `k+1` 步，该步必为偶步，奇步数 `q` 落在 `2^k ≤ 3^q < 2^(k+1)`。每层至多检查一个 `q`，因此这次不必扩张偏移上界表，也不必枚举剩余类。

[同一个检查器](https://github.com/op15066212/josephus-collatz-bridge/blob/2afa3960cfc728b26342b57458008c75374f4589/ForwardSeatOffsetBound.lean#L186)分别接受两份证书：[大起点分界](https://github.com/op15066212/josephus-collatz-bridge/blob/2afa3960cfc728b26342b57458008c75374f4589/ForwardSeatOffsetBound.lean#L211)为 `x ≥ 6701`，此时每个可能收缩轮次的乘法差距都严格压过加性误差；剩下 `2 ≤ x < 6701` 的 6,699 个起点，由[小起点扫描](https://github.com/op15066212/josephus-collatz-bridge/blob/2afa3960cfc728b26342b57458008c75374f4589/ForwardSeatOffsetBound.lean#L216)逐一核验。复现：`python -B scripts/check-seat-cycle-floor.py` 直接扫描候选指数及这些轨道；该批小起点首次下降最迟为第 81 步。原 24 步定理现复用同一个总证书。分界 6701 是充分条件，不声称最优；256 步不是任意起点的统一下降期限。

**[前 256 步的精确直方图不再要求首项很高](https://github.com/op15066212/josephus-collatz-bridge/blob/c124f047a0e49b3271a338d696201d0a68b98be9/ForwardSeatPrefixCount.lean#L558)。** 取完整的 `2^K` 项奇步长等差块。只要 `K ≤ 256` 且首项至少为 2，原递推就精确给出实际不降起点的整行奇步数分布。原先的对齐和随深度增长的首项门槛都不需要。

[若块含 0 或 1，偏差也能精确扣出](https://github.com/op15066212/josephus-collatz-bridge/blob/c124f047a0e49b3271a338d696201d0a68b98be9/ForwardSeatPrefixCount.lean#L547)：0 在 `K ≥ 1` 时额外贡献一项；1 在 `K ≥ 2` 时额外贡献一项；各自进入其奇步数对应的格子。[两项修正可直接由首项和步长判断](https://github.com/op15066212/josephus-collatz-bridge/blob/c124f047a0e49b3271a338d696201d0a68b98be9/ForwardSeatPrefixCount.lean#L591)。例如前八轮在块 `[0,256)` 内实际有 [21 个不降起点](https://github.com/op15066212/josephus-collatz-bridge/blob/c124f047a0e49b3271a338d696201d0a68b98be9/ForwardSeatPrefixCount.lean#L582)，恰为递推的 19 加上 0 和 1。复现：`python -B scripts/check-seat-cycle-floor.py` 逐轨道核对深度 0–12、四种小首项和三种奇步长的 156 个完整直方图。

**[任意正步长的完整块也可精确计数](https://github.com/op15066212/josephus-collatz-bridge/blob/11ba610d0f2cfb68c22168d2e0bcf6cad93a4333/ForwardSeatPrefixCount.lean#L746)。** 将步长唯一拆成 `2^s·d`，其中 `d` 为奇数；看前 `s+n` 步时，取连续 `2^n` 项。前 `s` 步的奇偶串由首项固定。若这一前缀已经收缩，初始行全零；否则只在首项前缀的奇步数位置放一个 1。然后沿用原来的[两项递推与可执行行更新](https://github.com/op15066212/josephus-collatz-bridge/blob/11ba610d0f2cfb68c22168d2e0bcf6cad93a4333/ForwardSeatPrefixCount.lean#L773)，无须重新遍历起点。系数直方图对所有深度成立；首项至少为 2 且 `s+n ≤ 256` 时，它等于实际不降直方图。

例如步长为 8、深度为 8，均取 32 项：首项 3 的奇步数 6、7、8 三格分别为 [3、1、0](https://github.com/op15066212/josephus-collatz-bridge/blob/11ba610d0f2cfb68c22168d2e0bcf6cad93a4333/ForwardSeatPrefixCount.lean#L789)，首项 7 则为 9、5、1。偶步长不能直接用未分组的整行；条件化后，奇步长因子只改变遍历顺序。复现：`python -B scripts/check-seat-cycle-floor.py` 独立逐轨道比对了 1,344 个偶步长块。

**[任一不收缩前缀都能延伸成一条相容、却没有自然数起点的分支](https://github.com/op15066212/josephus-collatz-bridge/blob/b74b96d631eddd0255ca9829a9827036de0a90d7/ForwardSeatOddTail.lean#L130)。** 固定深度 `K`、代表元 `r < 2^K`，并要求前 `K` 轮没有收缩前缀。在其后接 `m` 个奇步，[模 `2^(K+m)` 恰有一个延伸剩余类](https://github.com/op15066212/josephus-collatz-bridge/blob/b74b96d631eddd0255ca9829a9827036de0a90d7/ForwardSeatOddTail.lean#L99)：前缀后的高度必须加一后被 `2^m` 整除；将起点提高 `2^K·t` 会把该高度提高 `3^q·t`，而奇数 `3^q` 在模 `2^m` 下可逆。

[各层剩余类逐层相容](https://github.com/op15066212/josephus-collatz-bridge/blob/b74b96d631eddd0255ca9829a9827036de0a90d7/ForwardSeatOddTail.lean#L119)，且[每个有限层都有任意高的实际不降起点](https://github.com/op15066212/josephus-collatz-bridge/blob/b74b96d631eddd0255ca9829a9827036de0a90d7/ForwardSeatOddTail.lean#L167)。然而[任何固定自然数都在某个有限深度被排除](https://github.com/op15066212/josephus-collatz-bridge/blob/b74b96d631eddd0255ca9829a9827036de0a90d7/ForwardSeatOddTail.lean#L156)：取 `m=T^K(x)+1`，便会要求 `2^m` 整除正数 `m`。因此相容路径存在、各层有任意高的代表，都不能推出存在一个固定的不降起点。独立脚本 `python -B scripts/check-seat-cycle-floor.py` 对深度 0–8 的全部合格前缀复算了 312 个延伸阶段，并逐类核对了唯一性与相容性。

**[相容分支即使不最终周期，也可能没有自然数起点](https://github.com/op15066212/josephus-collatz-bridge/blob/0008ad0745e9a7a30324ab78dc0d5790409885c8/ForwardSeatMixedTail.lean#L195)。** 从任一不收缩前缀出发，在第 `n` 个拼接阶段、当前深度 `p` 后接 `p+n+2` 个奇步，再接一个偶步。奇步留下足够余量覆盖末尾的偶步；各阶段相容，且[每个有限阶段仍有任意高的实际不降起点](https://github.com/op15066212/josephus-collatz-bridge/blob/0008ad0745e9a7a30324ab78dc0d5790409885c8/ForwardSeatMixedTail.lean#L229)。这个无限字有无穷多个偶步，又有任意长的连续奇步，所以不是最终周期字。

[自然数轨道还有额外的长度限制](https://github.com/op15066212/josephus-collatz-bridge/blob/0008ad0745e9a7a30324ab78dc0d5790409885c8/ForwardSeatMixedTail.lean#L23)：若 `x+1 ≤ 2^c`，那么深度 `p` 之后连续奇步至多 `p+c` 个，因为 `2^m ∣ (T^p(x)+1)` 而 `T^p(x)+1 ≤ 2^p(x+1)`。因此[任何固定起点都无法实现这条分支](https://github.com/op15066212/josephus-collatz-bridge/blob/0008ad0745e9a7a30324ab78dc0d5790409885c8/ForwardSeatMixedTail.lean#L179)。换言之，“两个奇偶符号都反复出现”和“非最终周期”合起来也不能补上自然数可实现性。用 `python -B scripts/check-seat-cycle-floor.py` 逐位独立复算了 48 个拼接阶段及高提升的实际不降。

**[即使连续奇步最多只有四个，也可能没有自然数起点](https://github.com/op15066212/josephus-collatz-bridge/blob/79835ae8df89d4ff45c0653d86dcf13d0b9acb0a/ForwardSeatBoundedBranch.lean#L153)。** 在任一不收缩前缀后，每六步从 `111100` 和 `111010` 中独立选一个块（1 表示奇步）。两块的每个前缀都不收缩；[每个整块恰有四个奇步](https://github.com/op15066212/josephus-collatz-bridge/blob/79835ae8df89d4ff45c0653d86dcf13d0b9acb0a/ForwardSeatBoundedBranch.lean#L98)，使系数乘以 `81/64`。两种块都以偶步结束，且[尾部任意连续五步必含偶步](https://github.com/op15066212/josephus-collatz-bridge/blob/79835ae8df89d4ff45c0653d86dcf13d0b9acb0a/ForwardSeatBoundedBranch.lean#L128)。

第 `n` 个块选成在第 4 个位置恰好与自然数起点 `n` 的轨道相反。这样排除所有固定起点，但[有限代表元仍逐层相容](https://github.com/op15066212/josephus-collatz-bridge/blob/79835ae8df89d4ff45c0653d86dcf13d0b9acb0a/ForwardSeatBoundedBranch.lean#L120)，并且[每个有限窗口都有任意高的实际不降代表](https://github.com/op15066212/josephus-collatz-bridge/blob/79835ae8df89d4ff45c0653d86dcf13d0b9acb0a/ForwardSeatBoundedBranch.lean#L165)。这说明给奇段长度加统一上限，甚至再要求系数在块边界严格增长，也不能确保自然数可实现。复现：`python -B scripts/check-seat-cycle-floor.py` 逐位核对了 144 个对角拼接阶段。

[实例 1351](https://github.com/op15066212/josephus-collatz-bridge/blob/8a7ece4fedceeb9ad5281a90e20480149562e228/ForwardSeatBudget.lean#L265)：前 78 个输入高度的最小值是 31，彼此不同；时钟为 127（49 个奇步），终点是 1154。在同一窗口、同一下界上，六次幂不等式不通过，九次幂不等式通过。独立按 127 个标准步复算并用整数比较复核；这不声称六次幂判据在所有更短前缀也失败。形式复现：`lake build` 和 `python -B verify.py`。

**有限正向前缀同一圆环定理。** [`residualOrbitPath_in_one_circle`](https://github.com/op15066212/josephus-collatz-bridge/blob/3511338d5b069b2a0b039e8071f51654bb88e9ec/ChainReadingCollatz.lean#L4437) 对任一起点、期限 K 与固定回绕余数 a，证明存在一个 bulk，使前 K 条加速考拉兹转移边全部同时成为实际幸存座位逆图的边。该共同圆环存在，不代表 K 不变或圆环固定。

**自适应名次的轨道语义。** [实际单圈读出](https://github.com/op15066212/josephus-collatz-bridge/blob/20845af2d42911aca17b41e7c95b088f437fc633/ChainReadingCollatz.lean#L3229)把前述同圈边表强化为状态读数：固定期限 K 的 `3^K(x+2)` 人圆环，对每个 j<K 都实际含有名次 `TcIter j x+1` 的幸存座位；从其座位反解后，得到加速轨道下一状态，时钟 `1+TcIter j x%2` 记录其标准迭代耗步数。底层单步恒等式 `threeSweepDecode (JosephusW.jnext n)=Tc n` 见[Lean 定理](https://github.com/op15066212/josephus-collatz-bridge/blob/20845af2d42911aca17b41e7c95b088f437fc633/ChainReadingCollatz.lean#L3184)。这是有限期限上的真实动态对应；名次需自适应且圆环随 K 扩大，所以没有推出无限循环或全局下降。

**有限但非平凡的独立核验样本。** [Lean 计算证据](https://github.com/op15066212/josephus-collatz-bridge/blob/20845af2d42911aca17b41e7c95b088f437fc633/ChainReadingCollatz.lean#L3262)在同一 135 人原圈的 45、75、85 次淘汰后，从 3 连读三次：三次幸存名次为 5、7、10（零基索引 4、6、9），对应原座号 7、14、29；解码为 5、8、4，时钟为 2、2、1。按 Josephus 报三的实际逐次淘汰列表求得座位，不是拿 Collatz 数字改名。此有限例子演示动态名次，但不构成无限收敛证据。

**有限前缀的精确最低容量。** [`residualOrbitPath_capacity_iff`](https://github.com/op15066212/josephus-collatz-bridge/blob/3511338d5b069b2a0b039e8071f51654bb88e9ec/ChainReadingCollatz.lean#L4463)补上数值阈值：固定起点、期限 K 与余数类 a，前 K 条真实转移边能在同一圆环全部出现，当且仅当它们逐边整数阈值的最大值不超过 bulk。K 增长时最低 bulk 也可能增长。

**容量曲线的极限：所有考拉兹轨道都通过统一 bulk 上界。** [精确判据](https://github.com/op15066212/josephus-collatz-bridge/blob/20845af2d42911aca17b41e7c95b088f437fc633/ChainReadingCollatz.lean#L4552)把容量统一有界等价于 `TcIter j x ≤ C·2^j`；而[加速映射逐步至多翻倍](https://github.com/op15066212/josephus-c...

**显式上界而非渐近猜测。** [`residualOrbitBulk_uniform_explicit_bound`](https://github.com/op15066212/josephus-collatz-bridge/blob/7d497fde6abdc16b1f0ce992af91ba7d68f53007/ChainReadingCollatz.lean#L4656)逐边证明任意起点 (x)、回绕余数 (a)、期限 (K) 都满足 `residualOrbitBulkNeed x a K ≤ x+2a+2`。它把容量诊断的失效边界形式化：Josephus 容量不会区分收敛、周期和逃逸；真正尚未解决的是 Collatz 动力学本身。

**周期候选也逐期限可读。** [`periodic_orbit_has_all_large_finite_circle_reads`](https://github.com/op15066212/josephus-collatz-bridge/blob/2fd1df2dd9f176a8a9029dd20b66f06ca0951e94/ChainReadingCollatz.lean#L4520)说明：若某个加速轨道周期返回且相位状态有界 M，则 K≥M+1 后每个 K 前缀都能在 bulk 1 的 (3^K) 人圆环读完。圆环人数随期限增长；这是一项失效边界，不排除也不证明非平凡周期。

1. `stopping5754` 限起点大于 1 且加速步数不超过 5754；`full_count` 还要求奇公差和编码底数 B > 2^k + 1。
2. unique_extra 需要 LogGap14 参数；该参数不是已证明的无条件事实。
3. corrected_count 的修正项是规格定义；一次轨道遍历算法仍需新实现和基准。
4. 两个相连起点首次下降时间差任意大、错位轨道任意大处汇合，都是有限构造，不推出一般同步或最终收敛。

## D. 已撤回或降级的推理

- 第 4 次试作的 Lean 计数等价、单射和反例经独立编译通过；但控制样本超出约定，十分钟合规没有独立证据，因此不记为整体通过。
- Nval 只是一般自然数斜率计数接口，尚未连接真实考拉兹轨道。
- 固定奇偶字枚举只支持实际审计的 142 个字和指定检查点，不外推为所有字、所有起点或猜想证明。
- 撤回“只看最后一步就能算任意长度的修正”。仅当此前所有真前缀的倍率均不低于 1、末步倍率首次低于 1 时，才可直接用末值计数；这里尚未给出该组合的 Lean 证明。

## E. 总体状态

公开仓当前最适合复用的入口是 OffsetMerge、PairDrop、MultiExit 和 BlockCorrection。总仓最近的无限刷新与窗口结果值得继续抽取，但仍需依赖闭包和独立构建。考拉兹猜想、Terras 猜想以及所有正整数轨道都有无限刷新均未解决。

**历史审查记录（保留当时的版本和署名）**

> 本轮审查采用 op15066212 的[双域协同 Agent 1.8](https://github.com/op15066212/dual-domain-agent/blob/bfb96107eb233c651a51000bd86741f953d1fe0d/README.md)（[CC BY 4.0](https://github.com/op15066212/dual-domain-agent/blob/bfb96107eb233c651a51000bd86741f953d1fe0d/LICENSE)）。在本项目中的用法：分开核验同余定理、轨道推导和脚本算例。若某处前提失效，只撤回依赖它的判断。审计入口增加不代表研究能力提升，后者需要在可比条件下换题复验并检查原有能力。此方法不替代数学证明。

**现行复核方法**

AWM（Algebraic World Model）是唯一核心理论。[双域协同 2.0](https://github.com/op15066212/dual-domain-agent/blob/main/PROMPT.md) 是可替换的协作方法。可说域要分清“满足充分条件”和“轨道实际下降”，显形域分别复算不等式与标准步。探索时寻找能区分两者的输入，交付时两项都要报告。

用[起点 95 的算例](../ChainReadingCollatz.lean#L4650)复查。第 2 步是 143，第 12 步仍为 182，第 13 步到 91，已低于 95。预算检验却要求 35,036 小于 24,320。这个算例推翻了“预算不通过就不会下降”的推断，充分条件本身仍保留。

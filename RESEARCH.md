# 按问题查找研究

[中文首页](./README.md) · [来源与假设](REFERENCES.md) · [核验的定理](Audit.lean)

**[证据台账与可废止推理](docs/EvidenceLedger.md)** · 公开证明、待回流模块、条件性结果和已撤回推理分开记录。

[回流与重排队列](docs/ReturnQueue.md) · 查看未公开候选的依赖闭包、核验状态和排序决定。

[通用工具：按纪录筛选首个超期者](tools/DeadlineSearch/README.md) · 比较“第一个是谁”和“有没有人”需要保留的信息。

**考拉兹猜想仍未解决。** 要证明所有正整数最终到达 1，还要排除无界轨道，并证明正整数中只有 1 → 4 → 2 → 1 这一种循环。

[无界轨道与最大倍率来路](docs/GainRay.md)：给定起点，逐个检查第 n 轮的终点是否存在一条不超过 2n 轮、倍率更大的来路。无界轨道存在，恰好等价于有一个固定起点永远通过这项检查。

## 按研究方向找主题

按问题分组，每项只列一次。编号固定，不是名次；在[总榜](https://op15066212.github.io/josephus-collatz-bridge/#rank)选择方向，或搜索 #45。方向回答研究什么，类型回答产出什么，层级表示项目内的评价。

| 方向 | 项数 | 主题编号 |
|---|---:|---|
| 约瑟夫递推与获胜 | 4 | #3、#13、#15、#47 |
| 奇偶编码与分块 | 10 | #1、#5、#6、#10、#12、#16、#21、#22、#24、#39 |
| 重置、旋转与高度 | 7 | #25、#26、#27、#28、#34、#46、#48 |
| 周期与闭路排除 | 8 | #8、#14、#19、#32、#33、#35、#36、#37 |
| 下降与停时 | 9 | #2、#17、#30、#31、#38、#41、#42、#43、#44 |
| 来源、汇合与最小反例 | 3 | #4、#40、#45 |
| 计数工具与外部复核 | 7 | #7、#9、#11、#18、#20、#23、#29 |

**不混入排名的工作。** [Mahler Z 数与近似平方](docs/FiniteWindows.md)只检验有限窗口；[Terras 系数停时](docs/FullHorizon.md)只覆盖给定时长。强哥德巴赫是拓展目标，算术张量几何是待核查的研究线索，均无本仓验收的解答。原始手稿、文献对照、上游依赖及未移植证明不按新主题计分。

## 从两道可以手算的题开始

**能从终点找回起点吗？** 标准考拉兹规则每步只做一次操作，奇数乘 3 加 1，偶数除以 2。奇数步看出发时的数。

- 4 → 2 → 1 → 4 和 5 → 16 → 8 → 4 都走了三步，只有一步从奇数出发。即使知道终点也无法区分。
- 若已知走了四步，恰有两步从奇数出发，终点是 17，就能唯一找回起点。连续两次乘 2 除以 3、向下取整，得到 17 → 11 → 7。正向验算是 7 → 22 → 11 → 34 → 17。

[计数反查](docs/CountRecovery.md) 给出一般条件。要检查证明，可在 [Lean 源码](CountRecovery.lean) 搜索 `count_decode_iff` 和 `count_adjacent_collision`。

**只要两条轨道相遇，首次下降时间就接近吗？** 79 → 238 → 119，随后两条路完全重合。首次下降要分别与 79 和 119 比，所以两段等待时间仍可不同。见[相连起点的首次下降](docs/PairedDescent.md)。

**同一对首降时刻能对应多少类起点？** [构造与余类下界](docs/PairedClasses.md)给出一串首降对，能保证的余类数随参数增长。[余类的存在、唯一与分离](PairedClassReach.lean)已用 Lean 核验；轨道和首降下界仍是纸笔证明。附整列复算脚本。

**五类是全部吗？** [首降图册与报三筛选](docs/PairedAtlas.md)给出 (32,8) 的全部 113 类、一般的旋转下界和小初值核验。报三末位获胜能筛出其中的实例，但反向有同余障碍。

**起点与首降终点能用同一把筛子吗？** [整列反查](docs/EndpointTransfer.md)把三进制条件换回二进制条件，给出整列排除和两个可复算的报三实例。另见[首次倍率下穿与实际下降](docs/CrossingTree.md)：区分 5754 轮的 Lean 证据与 75234 轮的计算辅助论证。

**从两个例子能推广到整个首降族吗？** [终点重数与反查容量](docs/EndpointScarcity.md)用前缀约束限制碰撞，再计算有足够多代前驱的终点余数比例。

**覆盖两亿多个起点，要拆多少组？** [从终点数反推全部前缀数](docs/SurvivalProfile.md)，解释分裂树规模和固定首降对的密度，并证明归一化后的存活词数没有单一极限。

**能否在更短的时钟里按终点合并？** [可变门槛的同步压缩](docs/ClockCompression.md)从固定区间的平方时钟转为分层控制指数损失，保留终点和奇轮数两种信息。

**合并究竟能少查多少？** [首降前的汇合对与终点下界](docs/SurvivorMerge.md)把相差 4 的实例扩到任意完整块，区分较小来源和较小同步起点。

**允许两边走不同步数呢？** [限时相遇的排除](docs/EarlyMeeting.md) · [必须经过多少高点](docs/MeetingCost.md) · [202 轮的精确相遇门槛](docs/MeetingTime.md) · [延长未降窗口](docs/LongSurvival.md)

**整除指数改变，最早相遇时间怎样变？** [负整数首次回程](docs/NegativeReturn.md)给有限算法，区分至少与恰好整除。[首达奇轮比例与相遇平台](docs/MeetingSpectrum.md)给一般恒等式及前 40 个位置的统一节省上界。两项均补入 #45，不当作逐点收敛证明。

**获胜位置只在无限轨道上有规律吗？** [有限样本的相位误差与分布界](docs/WinnerWindows.md)利用单向舍入误差和同步压缩，区分允许重复的可计算界与互异样本的渐近界。 第 6 节把低点单列，按同一对数下界改进误差指数。

**改成 5x+1 还能用吗？** [两种漂移的实际计数](docs/TwoDrifts.md)将前缀估计迁移到上升问题。真正的失配发生在从小值回升的路径上；一次上升不保证发散。

**取整与同余还能检验哪些猜想？** [Mahler 的 Z 数与近似平方](docs/FiniteWindows.md)：有限窗的极值词分类、分母为素数时的同余段长和有限整化核验。

## 约瑟夫递推能跟踪多少步？

- [从重置记录到旋转与高度](docs/ResetRotation.md) · [用旋转位置限制起点范围](docs/RotationGrid.md)
- [一步递推与两步考拉兹何时分开](docs/WindowJosephus.md) · [检验整个窗口的充分条件](docs/WindowTest.md)

- [错步汇合与任意大的首降时间差](docs/OffsetMerge.md)：先给出全部步数配对，再证两条轨道的首降时差无上界。
- [首次失配时会跌破起点吗](docs/WindowJosephus.md#首次失配时会跌破起点吗)：逐步区分第 1、3、6、8 步和没有跌破的五类余数（起点 1 单列）。
- [相邻起点的反例](docs/AdjacentRotation.md)说明相同的有限记录仍可对应相反的涨跌。

## 轨道能在同一高度范围里留多久？

- 先看[分层方法](docs/LayerMethod.md)，再看 [8∶5 窄带](docs/StripSharp.md)、[3∶2 高度带](docs/HalfBand.md)与[临界带的方向](docs/CriticalBand.md)。
- 想改变观察长度，可查[固定长度的最小跨度](docs/SpanSpectrum.md)和[互异记录数与高度的关系](docs/LogBand.md)。
- 允许离开再返回时，分别看[振幅](docs/StripEntropy.md)和[带外记录的比例](docs/StripDensity.md)。

## 离开约瑟夫层后会怎样？

[留层的起点计数](docs/LayerCount.md) → [首次离层的方向](docs/LayerExit.md) → [沿同一轨道反复离层](docs/MultiExit.md)。最后一个问题不能在每次离层后重新抽取起点。

## 何时能用倍率判断实际下降？

- 先分清标准步和加速步。[5754 个加速步以内的结论](docs/FullHorizon.md)适用于所有大于 1 的起点。延长观察期时，查看[任意有限长度的起点门槛](docs/AnyLength.md)与[有限修正公式](docs/BlockCorrection.md)。
- 比较[两种步数下的计数](docs/SlopePath.md)与[逐前缀筛选](docs/PrefixPath.md)。例外比例很小，仍须检查是否有起点一直例外。

## 假如轨道形成了循环，能推出什么？


- 从[加权计数与重置差](docs/CyclePressure.md)出发，看[整圈平均](docs/CycleEnvelope.md)、[端点改进](docs/CycleTrim.md)和[周期长度对界的影响](docs/CycleLength.md)。
- 再查[整除条件](docs/RecordLattice.md)与[整倍时的计数](docs/LockedCounts.md)。计数可以约分，步序是否重复还要看[滑动窗口与提前返回](docs/PrimitiveWindows.md)。

## 从记录回到实际轨道

- **重置能说明什么？** [短禁块](docs/ResetBlocks.md) · [到 1 的精确时限](docs/ResetHorizon.md) · [重置字频率](docs/ResetFrequencies.md) · [所有起点的字数](docs/ResetLanguage.md) · [同钟来路与最多奇轮](docs/SyncClass.md) · [平窗中的奇轮数](docs/JointEnvelope.md)
- **什么时候整段越界？** [纯折半](docs/PurePrefix.md) · [补前缀](docs/ResetCover.md) · [原起点门槛与全部补法](docs/SplitProfile.md) · [逆取样树](docs/InverseCover.md) · [同终点最小值](docs/LayerMinimum.md)
- **队尾赢家和队首赢家怎样互换？** [奇段桥与完整反查](docs/LayerMinimum.md)把 n 人的队尾获胜，转成从 2n+1 取样后队首获胜；由此提高越界检验的必要时限下界，并限制重复命中。
- **能否排除最小反例？** [较小来源的密度](docs/AncestorDensity.md) · [按完整账本分组](docs/LedgerResolution.md) · [旋转间隙与还原比例](docs/GapProfile.md) · [最低误判率](docs/LedgerRisk.md) · [四点组的差异](docs/FourPointRisk.md)
- **倍率与实际首降何时失配？** [奇段筛选](docs/CrossingCone.md) · [有限高度带](docs/CrossingBands.md) · [末点加权](docs/CrossingPressure.md)
- **假设闭路存在**：[计数分列](docs/CycleColumns.md) · [重置与高度错位](docs/CycleShifts.md) · [谷底密度](docs/ValleyDensity.md) · [纪录分段](docs/RecordPressure.md) · [双对数条件](docs/TwoLogBridge.md)

## 如何判断证据够不够？

看定理写明的起点、步数和假设。有限枚举能检验指定范围，也能找反例。带假设的定理只能在假设成立时使用。方法是否首创还需另查文献。复现命令和自动核验范围见[首页](README.md#复现与限制)。

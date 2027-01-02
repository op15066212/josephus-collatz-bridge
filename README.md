# 约瑟夫环与考拉兹轨道

[文档 D00001](https://op15066212.github.io/josephus-collatz-bridge/documents.html#D00001) · [公开文档索引](https://op15066212.github.io/josephus-collatz-bridge/documents.html)

## 核心研究 · 开放问题

> **一个由极其简单的规则产生的世界，如果想永远逃离已经认识的结构，它究竟需要付出什么代价？**

**研究愿景**　我现在认为，最值得我们创造的数学，是一套能够解释不同世界为什么能够逃离、为什么不能逃离，以及逃离必须牺牲什么的理论。

**研究追问**　简单规则如何产生复杂世界，而复杂世界又为什么无法任意逃离自身的结构。

[研究地图](https://op15066212.github.io/josephus-collatz-bridge/map.html) · [组合排行榜](https://op15066212.github.io/josephus-collatz-bridge/combinations.html) · [57 个主题](docs/topics/topic-index.md) · [在研究主页查看愿景与总榜](https://op15066212.github.io/josephus-collatz-bridge/?view=vision#vision)

我们用约瑟夫环和考拉兹轨道检验这个问题。逃离可能意味着进入未知的循环，也可能意味着永不重复。代价是什么、是否必然增长，仍待回答。

已有成果用来检验这些可能性。从核心问题引出的推论须逐项证明，并注明成立条件。

[AWM 六问 · 世界与观察者必须保留哪些差异？](RESEARCH.md#awm-六问世界与观察者必须保留哪些差异) · [三个猜想 · 命运、逃离与最小充分结构](RESEARCH.md#awm-三个猜想命运逃离与最小充分结构) · [在线阅读](https://op15066212.github.io/josephus-collatz-bridge/index.html#D00008)

### 怎样读这份研究

| 想核对什么 | 入口 | 先看哪一步 |
|---|---|---|
| 一个反例能推翻什么？ | [八轮手算](#从-7-到-8-的反例) | 保持八轮的奇偶顺序相同，只换起点，比较涨跌。 |
| 约瑟夫环和考拉兹在哪里对应？ | [共同相位与回绕边界](docs/topics/topic-49.md) | 分清原座号和幸存排名，再查何时需要换坐标。 |
| 哪些结论还带条件？ | [证据台账](docs/EvidenceLedger.md) · [回流队列](docs/ReturnQueue.md) | 找到命题的前提、证明入口和仍待复查的部分。 |
| 怎样独立复核？ | [复现与限制](#复现与限制) · [文献与假设](REFERENCES.md) | 把有限计算、Lean 核验和未解决的问题分开看。 |

这套提问方法见[双域协同 2.0 的三槽试验](https://github.com/op15066212/dual-domain-agent/blob/main/guide.md)。[六问原文](https://github.com/op15066212/dual-domain-agent/blob/main/AWM-six-questions.md)和[三个猜想](https://github.com/op15066212/dual-domain-agent/blob/main/AWM-three-conjectures.md)说明问题的由来。这里的数学结论以各自的假设和证明为准。

### 从两个有限实验进入研究

[双域 2.0 的八种未来与四条来路](https://github.com/op15066212/dual-domain-agent/blob/main/orbit-cases.md)列出原始数据和独立复算方法。两例都把奇数乘三加一与紧接的折半合成一轮。

- 从[#39 观察、记忆、预测与最小充分结构](docs/topics/topic-39.md)与[#49 约瑟夫环与考拉兹的共同相位结构](docs/topics/topic-49.md)出发，用[数学工具箱的相位记录](https://github.com/op15066212/math-toolbox/blob/main/phase_runs.py)找八个起点。记录相同，接下来三轮却覆盖全部八种奇偶顺序。
- 从[#4 最小反例与较小来源合流理论](docs/topics/topic-04.md)出发，用[工具箱的来源反查](https://github.com/op15066212/math-toolbox/blob/main/trajectory.py)找出走 18 轮、其中 12 个奇轮到达 246260 的四个起点。只有 121471 在这段路上始终严格高于起点。

两例说明有限观察的边界。它们没有判定一条轨道的长期命运。

### 从整数来源到覆盖阈值

从同一条路径出发，先问谁能更早合流，再数筛选后剩下多少种记录，最后考察哪些目标仍可到达。各篇保留推导、算例和适用条件。

- [同预算合流与首次下降前的来源筛选](docs/BudgetMergers.md) · [在线阅读](https://op15066212.github.io/josephus-collatz-bridge/index.html#D00828)。从奇偶词反推整数来源，分类二至七个偶轮的首次合流。重点区分较小来源、同预算来源与全程高于起点三个条件。
- [同预算筛选后的词数增长率](docs/SurvivorGrowth.md) · [在线阅读](https://op15066212.github.io/josephus-collatz-bridge/index.html#D00829)。考察跨起点的词数。增长率满足 1.93181 < λ < 1.953。密度为零的例外集仍可能无限。
- [目标余类覆盖阈值与接缝证书](docs/TargetCoverage.md) · [在线阅读](https://op15066212.github.io/josephus-collatz-bridge/index.html#D00830)。沿用上一篇的记号，b(T,k) 是 T 步、k 个奇轮的目标模 3^k 的可达余类数，λ 是所有预算合计的生存词增长率。逐步改进得到 0.552709 < θ ≤ 0.6091。固定读入位数的误差不包括逼近 θ 的误差。
- [混沌与尺度常数的待验证问题](docs/ChaosQuestions.md) · [在线阅读](https://op15066212.github.io/josephus-collatz-bridge/index.html#D00831)。这是一条研究线索。前几篇给出可比较的量，尚未建立与混沌常数的联系。

## 当前主线的问题

**两条核心主线共用 #49 和 #28。** 一条问世界如何逃离，另一条问世界如何被认识。

### 一个世界为了永久逃离，必须付出什么代价？

> **一个世界为了永远逃离自身已经形成的结构，可能必须不断增加某种代价；而它自身的生成规则，又限制了它能够承担的代价。**

取到不了 1 的最小正整数。若轨道重复，须另查非平凡周期。若从不重复，轨道必定无界，此时才使用联合记录下界。

**假设存在永久幸存者，它必须满足的这些必要条件，能否同时成立？**

假设存在永久幸存者，它必须避免已知结构。

| [#4 最小反例与较小来源合流理论](docs/topics/topic-04.md) | [#28 重置语言、联合记录与逃逸代价](docs/topics/topic-28.md) |
|---|---|
| 必须避开与较小来源合流的轨道 | 必须产生足够多的不同记录 |

↓ [#49 约瑟夫环与考拉兹的共同相位结构](docs/topics/topic-49.md) 将两种要求放到同一结构中。

**可用的结构容量够不够容纳必须产生的信息复杂度？**

| 不够 | 两界尚未冲突 |
|---|---|
| 产生矛盾，排除一类轨道 | 继续检验同一起点能否实现 |

**为了逃离而必须保留的可能性，是否超过了为了逃离而实际能够保留的可能性？**

这个问题仍然开放。假设存在无界的最小反例轨道，在同一条轨道、同一固定尾部上，数长度为 n 的「报三重置位与奇轮数」联合记录。若必须出现的种数下界 L(n) 超过所有允许记录的种数上界 U(n)，就能排除该类轨道。反过来，L(n)≤U(n) 只说明这两个界没有冲突。还要检验同一个正整数起点能否实现所有长度。[最终进入非平凡周期](docs/topics/topic-08.md)的情形另查，不能套用无界轨道的 2n+1 下界。

[查看高清路线图](https://op15066212.github.io/josephus-collatz-bridge/assets/survivor-route.png) · [在研究主页查看当前主线](https://op15066212.github.io/josephus-collatz-bridge/?view=vision#mainline)

[可编辑的 SVG 源图](assets/survivor-route.svg)

![从最小反例分出周期与无界两支，仅在无界分支比较合流限制和联合记录下界。](assets/survivor-route.svg)

### 一个世界需要保留多少信息，才能预测自己的未来？

> 当我们不断压缩一个世界的描述时，究竟从哪一步开始，丢掉了决定未来命运的信息？

第二条核心主线 **#49 + #39 + #28** 从一对整数开始。99 和 323 连续三组读数相同，下一轮却走向不同分支。[逐步复算与一般证明](docs/topics/topic-39.md) · [八条研究路线与优先级](RESEARCH.md#八条研究路线与优先级)

### 两条主线在哪里相遇？

> 一个世界为了创造不同的未来，至少需要产生多少差异？
>
> 一个观察者为了辨认这些不同的未来，至少需要保留多少差异？

**世界能够创造的差异，与我们为了理解它而不能遗忘的差异，究竟是不是同一种结构的两种表现？**

按长期理论创造力与解释力，前三条依次研究生存（#49 + #4 + #28）、认识（#49 + #39 + #28）和存在（#4 + #27 + #28）。第三条追问每个局部都可以成立的世界，为什么可能无法整体存在。

### 研究地图

[打开交互地图](https://op15066212.github.io/josephus-collatz-bridge/map.html) · [查看 #28 连接的路线](https://op15066212.github.io/josephus-collatz-bridge/map.html#topic-28) · [生存路线](https://op15066212.github.io/josephus-collatz-bridge/map.html#route-1)

每行是一条研究路线。实心站点是核心主题，空心站点是支撑研究。虚线连接不同路线上的同一主题。横线只表示组合关系。

[![八条研究路线的主题交集](assets/research-map.svg)](https://op15066212.github.io/josephus-collatz-bridge/map.html)

### 组合排行榜

[独立页面](https://op15066212.github.io/josephus-collatz-bridge/combinations.html) · [单题榜](https://op15066212.github.io/josephus-collatz-bridge/index.html#rank)

| 排名 | 研究方向 | 主题组合 | 最先检验的问题 |
|---:|---|---|---|
| 1 | 生存 · 永久逃离的代价 | [#49 约瑟夫环与考拉兹的共同相位结构](docs/topics/topic-49.md) + [#4 最小反例与较小来源合流理论](docs/topics/topic-04.md) + [#28 重置语言、联合记录与逃逸代价](docs/topics/topic-28.md) | 一个世界为了永久逃离，必须付出什么代价？ 支撑研究含[#55 首次合流的有限状态生成与最终多项式规律](docs/topics/topic-55.md) + [#56 生存词增长常数与零密度定理](docs/topics/topic-56.md) |
| 2 | 认识 · 预测未来的代价 | [#49 约瑟夫环与考拉兹的共同相位结构](docs/topics/topic-49.md) + [#39 观察、记忆、预测与最小充分结构](docs/topics/topic-39.md) + [#28 重置语言、联合记录与逃逸代价](docs/topics/topic-28.md) | 一个世界需要保留多少信息，才能预测自己的未来？ 支撑研究含[#56 生存词增长常数与零密度定理](docs/topics/topic-56.md) + [#57 目标覆盖阈值与最优接缝策略](docs/topics/topic-57.md) |
| 3 | 存在 · 从局部到整体 | [#4 最小反例与较小来源合流理论](docs/topics/topic-04.md) + [#27 旋转分层与双向同余排斥](docs/topics/topic-27.md) + [#28 重置语言、联合记录与逃逸代价](docs/topics/topic-28.md) | 每个局部都可以成立的世界，为什么可能无法整体存在？ 支撑研究含[#50 有限圆环容量与有界性的等价归约](docs/topics/topic-50.md) + [#55 首次合流的有限状态生成与最终多项式规律](docs/topics/topic-55.md) + [#57 目标覆盖阈值与最优接缝策略](docs/topics/topic-57.md) |
| 4 | 永久避开较小来源的代价 | [#4 最小反例与较小来源合流理论](docs/topics/topic-04.md) + [#40 具有较小来源的目标密度与最小反例筛选](docs/topics/topic-40.md) + [#45 同步汇合的步数节省与异步首次相遇](docs/topics/topic-45.md) | 前一次躲过合流留下的同余限制，是否与下一次避让冲突？ |
| 5 | 有限世界与周期闭合 | [#49 约瑟夫环与考拉兹的共同相位结构](docs/topics/topic-49.md) + [#50 有限圆环容量与有界性的等价归约](docs/topics/topic-50.md) + [#37 周期长度指数与最低高度的条件渐近界](docs/topics/topic-37.md) + [#35 闭路折半相位的旋转包络与整圈平均界](docs/topics/topic-35.md) | 独立检查周期分支。周期长度、峰谷高度、排名和相位能否同时闭合？ |
| 6 | 无理旋转对整数轨道的约束 | [#25 报三座号、重置相位与高度辨识](docs/topics/topic-25.md) + [#27 旋转分层与双向同余排斥](docs/topics/topic-27.md) + [#46 互异轨道上重置字的频数偏差界](docs/topics/topic-46.md) | 哪些重置字必须反复出现？能否证明其中一个字的所有整数实现都违反避让条件？ |
| 7 | 逆向来源的分叉与重叠 | [#4 最小反例与较小来源合流理论](docs/topics/topic-04.md) + [#53 相同时钟差下较小来源的多重性](docs/topics/topic-53.md) + [#54 三条逆向分支共用尾段的最少候选数](docs/topics/topic-54.md) | 多条逆向来路共享一段路径时，扣除重叠后还剩多少种独立选择？ |
| 8 | 从有限验证到全称结论 | [#41 全体起点的有限越界集归约与分量计数](docs/topics/topic-41.md) + [#48 连续离层次数与轨道净下降条件](docs/topics/topic-48.md) + [#51 固定起点的短返回切点与首降时间下界](docs/topics/topic-51.md) | 有限越界集或离层下降条件能否覆盖每个起点？分别检查固定起点与统一期限。 |

[两条主线的研究原文、两张结构图与三个猜想](RESEARCH.md#两条主线在哪里相遇)

## 我最看好的方向

**研究猜想 · 未证明**

我现在最感兴趣的是一个更大胆的猜想。

**在适当条件下，永久逃离所需的代价可以转移，却不能同时消除。**

例如，一个世界或许可以：

- 用更大的空间换取更简单的行为。
- 用更长的时间换取更少的分支。
- 用更多的共同逃离者换取自身的周期性。
- 用更大的信息损失换取更简洁的描述。

当然，这目前只是一种研究猜想。我们已经找到足以否定无条件版本的简单反例，因此关键在于发现它成立所需的自然条件。

如果能够找到一种数学关系，让这些代价在不同世界中接受同一套检验，那就非常有价值。

## 研究入口

[跨系统对照 · A6 纸带上的 1 如何随时间增长](docs/topics/topic-28.md) · [逐步复算](scripts/check-a6-ink.py)

[#4 最小反例与较小来源合流理论 · 多少起点会一起汇入，峰值能重复几次](docs/topics/topic-04.md) · [#28 重置语言、联合记录与逃逸代价 · 至少 2n+1 种联合记录](docs/topics/topic-28.md) · [#49 约瑟夫环与考拉兹的共同相位结构 · 两种覆盖率](docs/topics/topic-49.md) · [整数复算](scripts/check-escape-cost.py)

[#49 约瑟夫环与考拉兹的共同相位结构 · 给定高度只查两类排名](docs/topics/topic-49.md) · [#40 具有较小来源的目标密度与最小反例筛选 · 五筛交集](docs/topics/topic-40.md) · [#54 三条逆向分支共用尾段的最少候选数 · 为什么需要读 2900 位](docs/topics/topic-54.md)

[新增 #53 · 同差来源](docs/topics/topic-53.md) · [#54 三条逆向分支共用尾段的最少候选数 · 六点逆路覆盖](docs/topics/topic-54.md) · [同尺重排与漏项核对](docs/ResearchRegister.md)

[新专题 #52 · 任意次变号与首次相遇](docs/topics/topic-52.md) · [整数复算程序](scripts/check-signed-meetings.py)

**考拉兹猜想仍未解决。** 两种递推从同一个奇数出发会暂时重合，从偶数出发就会分开。这里研究怎样用报三游戏的记录，判断一段考拉兹轨道是否下降。

[成果总榜 · 57 个主题](https://op15066212.github.io/josephus-collatz-bridge/) · [五站演算](https://op15066212.github.io/josephus-collatz-bridge/experiment.html) · [离线总榜](index.html) · [专题索引](RESEARCH.md) · [来源与假设](REFERENCES.md) · [自动核验](.github/workflows/lean.yml)

**[七个研究方向](RESEARCH.md#按研究方向找主题)** · [首尾获胜的等价](docs/LayerMinimum.md) · [分布误差的新界](docs/WinnerWindows.md) · [相遇时钟](docs/MeetingSpectrum.md)

**[约瑟夫—考拉兹完整对应图、已证范围与未接通的桥](docs/GlobalCorrespondence.md)**：含固定起点容量覆盖、整轨道有界与最终周期的双向 Lean 定理。

**近期收录：[约瑟夫环与考拉兹的共同相位结构（#49）](RESEARCH.md#约瑟夫淘汰与考拉兹能不能放进同一个世界)。** 保留标准中间状态与合流，并说明首圈幸存座号能读出哪两步、为何回绕后的淘汰还须保留计数器。

## 从约瑟夫走到考拉兹

| 检查站 | 能核对什么 | 证据 |
|---|---|---|
| 奇偶 | 上取整 J(x)=⌈3x/2⌉。奇数时等于标准考拉兹两步，偶数时等于一步结果的三倍。 | [单步因子](SyracuseLedger.lean) |
| 分歧 | 把乘三加一及紧接的折半合为奇轮。其余折半另记，约瑟夫指标只退一级时记为重置。 | [指标账本](docs/ResetRotation.md) |
| Syracuse 分块 | 对奇数 x 写 3x+1=2^r y，y 为奇数。只有后 r−1 次折半可能重置。 | [块恒等式](SyracuseLedger.lean) |
| 周期 | 闭路必须满足计数与高度限制。这些必要条件还排不掉全部非平凡循环。 | [周期范围](docs/CycleEnvelope.md) |
| 下降 | 每个 x>1 都曾低于自身，等价于所有正整数都到 1。等价不是证明。 | [首降等价](SyracuseLedger.lean) · [有限窗](docs/ResetBlocks.md) |

## 从 7 到 8 的反例

    7 → 11 → 17 → 26 → 13 → 20 → 10 → 5 → 8

把奇数乘三加一和紧接着的折半合为一轮，其余折半单独计数。这条路径有 5 个奇数轮、3 次单独折半。忽略加一项得到的倍率是 243/256，实际却上升。不能只凭倍率判断下降。

**只换起点，再算一次。** 把 7 加上 256，得到 263。按同样的规则走八轮，每轮开始时仍依次为奇、奇、奇、偶、奇、偶、偶、奇。

    263 → 395 → 593 → 890 → 445 → 668 → 334 → 167 → 251

第一条轨道净增 1，第二条净减 12。可以逐步相减来核对。两条轨道遇到奇数时，差乘以 3/2；遇到偶数时，差减半。因此起点相差 256，终点相差 243。两段的净变化相差 13，正好是 1 和 −12 的差。

这说明即使知道这八轮的完整奇偶顺序，仍不能单凭它判断终点比起点大还是小。这里比较的是两个有限片段，没有断言任一起点会永久上升。

设约瑟夫递推从 1 开始，每次乘 3/2 后向上取整。记 I(x) 为递推值第一次超过 2x 的下标。单独折半时，如果指标只退一级，就计一次重置。起点 x 到终点 y 之间有 o 个奇数轮、s 次单独折半、R 次重置，则有[精确恒等式](OrbitMass.lean#L1395)：

    I(y) + 2s = I(x) + o + R

在这段里，I(7)=I(8)=6，两边的总数都是 12。相同指标也不能单独判定涨跌。[账本的分辨能力](docs/LedgerResolution.md)说明哪些读数仍可能对应多个起点。

[证据台账](docs/EvidenceLedger.md)区分已核验、条件性与撤回结果；[回流队列](docs/ReturnQueue.md)列出仍需复查的材料。

## 复现与限制

推荐使用 [Git](https://git-scm.com/)、[elan 4.5.0](https://github.com/leanprover/elan/releases/tag/v4.5.0) 与 [CPython 3.15.3](https://www.python.org/downloads/release/python-3153/)。Lean、Lake 与 Mathlib 按 [工具链](lean-toolchain) 和 [精确锁文件](lake-manifest.json) 配套加载，无需手改全局默认值。重建阅读页另用 Node.js 26.15.1 LTS 和 npm 12.2.3。

以下命令在仓库根目录运行。Windows 若 `python3` 指向应用商店，改用已验证的 Python 解释器路径。若已由 mise 管理 Python，可先运行 `mise exec python -- python --version` 核实版本，再将下方的 `python3` 替换为 `mise exec python -- python`。

    lake exe cache get
    lake build
    python3 -B scripts/numeric-gate.py --selftest
    python3 -B scripts/numeric-gate.py
    python3 -B -m unittest discover -v
    python3 verify.py

`numeric-gate.py` 逐个运行 `scripts/check-*.py` 和[取整链全范围枚举](scripts/rounding_chains.py)，同一路径只运行一次。若缺少 `check-paired-classes.py` 或 `rounding_chains.py`，或任一检查失败、超时，命令返回非零。数值复算只核对可执行检查，不等于 Lean 证明或对数学命题的完整证明；`verify.py` 仍单独检查声明类型与公理依赖。

[工作区只读盘点工具](scripts/workspace-inventory.py)：`python3 -B scripts/workspace-inventory.py "目录" --git --limit 100`。每次只列一层；有 `next_after` 就用相同参数加 `--after` 接续。盘点期间目录若有变动，重新从第一页开始。工具不跟随链接或 Windows 重解析点；`--git` 只给本页普通文件标注 Git 索引和忽略状态，不能用这些状态判断文件是否可删除。`page_logical_bytes` 不含子目录，也不是可回收空间。回归测试：`python3 -B -m unittest test_workspace_inventory`。

要按路径继续盘点子目录，可用 `python3 -B scripts/workspace-inventory.py "目录" --tree --depth 6 --limit 100 --git`。树模式按目录优先顺序输出相对路径；从 `next_after` 用同一根目录、深度和模式加 `--after` 接续。每页最多 200 条，深度最多 6（根的直接子项为第 1 层）。`pruned` 标明未进入的链接、Git 元数据或深度边界。加 `--git` 时，每个已分类的普通文件单列 `git_root`，嵌套仓不会继承外仓标签；Git 不可用或无法判断归属时该页失败，不返回假完整的结果。树模式的 `page_logical_bytes` 只合计这一页未被裁剪的普通文件，不是整个子树的大小或物理磁盘占用。无续页只表示当前深度和边界内的枚举结束。工具不修改或删除文件。

启用 `--git` 时，`git_root` 是 Git 实际使用的仓库根；对子仓和母仓的普通子目录分别核对它。普通文件的 `git_xy` 使用 Git porcelain 的两字符状态（先索引、后工作树）：如 `"MM"` 表示两个层面都有修改，`" M"` 表示仅工作树修改。已暂存删除但又在磁盘重建的文件可能同时标为 `untracked` 与 `"D "`；两个字段不能互相替代。`"  "` 仅表示 Git 未报告该路径的受跟踪改动，不代表文件可清理。工具不列磁盘上不存在的路径；另用 `git status --short --untracked-files=all` 检查删除和在途改动。

单次核验盘点工具时可用 `ruff check --no-cache scripts/workspace-inventory.py test_workspace_inventory.py` 和 `python3 -B -m unittest test_workspace_inventory`，避免在项目目录写入 Ruff 缓存或 Python 字节码。需要复用 Ruff 缓存时，可用 `RUFF_CACHE_DIR` 指向工作区之外；Git 忽略状态本身不是缓存或可删除性的证据。

GitHub Actions 在每个 PR 上运行 Lean 核验；直接推送时，提交消息含 `[lean]` 才运行该任务。手动运行须勾选 `run_lean`。阅读页一致性单独核验；判断远端 Lean 是否通过，要看 `build` 任务是否成功，不能只看整个工作流是否显示绿色。

同一 Git ref 的核验仍串行，但使用 GitHub Actions 的 [`queue: max`](https://docs.github.com/en/actions/how-tos/write-workflows/choose-when-workflows-run/control-workflow-concurrency)。后续推送不会按默认单等待位规则替换前一个待运行核验；每组最多允许 100 个等待项，超过上限仍可能取消。排队不是核验通过，请查目标提交对应的 `build` 任务。
第一条命令只下载上游构建缓存。构建后，先跑[检查器正反例](test_verify.py)、[首降分类测试](test_local_global_bridge.py)、[前驱与账本测试](test_ancestor_density.py)、[有限窗测试](test_finite_windows.py)和整列复算，再用 [verify.py](verify.py) 核验 [Audit.lean](Audit.lean) 的指定声明，具体范围见[证据台账](docs/EvidenceLedger.md)。其中包括[两根恢复与取整链计数](ChainReading.lean)，不是审计整个依赖图。使用 Lean 4.37.1，Mathlib 和传递依赖版本已锁定。

检查器逐行匹配 Lean 的 JSON 输出，每个完整名称必须有一份类型报告和一份公理报告。明确的“无公理依赖”是有效报告，缺失、重复、额外报告或未知格式都不能通过。允许的公理只有 `propext`、`Classical.choice` 和 `Quot.sound`。[取整链的五项类型检查](ChainReadingSpec.lean)在构建时另外用 Lean 固定关键命题，避免仅凭名称相同就接受变弱的结论；其余声明的假设仍需人工核对。增减核验入口要同时审阅 `REQUIRED` 和 Lean 文件中的命令对。

若两个本地 Lean 工作树共用整个 Lake 包目录，用 [共享依赖检查](scripts/check-shared-lean-dependencies.mjs) 核对它们的工具链、依赖锁定条目和已检出的包提交。运行 `node scripts/check-shared-lean-dependencies.mjs "工作树一" "工作树二"`，或加 `--selftest` 跑正反例。目录独立时报告不适用；不检查编译产物、工作树内容或个别包的共享，也不会删缓存。退出码：0 通过或不适用，1 检查不符，2 无法核验。

**核对名称和公理不等于核对命题没有变弱。** 请阅读打印的完整类型。例如，`unique_extra` 仍要求 `LogGap14`；将 46,407 的复杂度用于所有避开 1 的轨道仍假设 14 亿以下正整数收敛。公理检查不证明这些前提。

[46,407 界](OrbitMass.lean#L9475)要求轨道始终不低于 14 亿；[避开 1 的推论](OrbitMass.lean#L9483)另需有限收敛假设。[近二次界](OrbitMass.lean#L9598)依赖无理性指数假设，[有效多项式界](OrbitMass.lean#L9669)依赖对数间隙假设。[下降筛](OrbitMass.lean#L7225)的例外比例很小，不代表没有例外。

[原问题的等价表述](OrbitMass.lean#L6936)仍需要排除非平凡周期，并排除同一正整数能产生任意长的增长路径。有限例子、密度结果或等价变换均不足以完成这两步。

### 总榜评分与筛选复核

全站导航由 `scripts/build-site-nav.py` 统一维护。修改导航后先运行 `python -B scripts/build-site-nav.py --write`，再重建地图。修改组合表或题名后运行 `python -B scripts/build-research-map.py --write` 同步网页与仓库地图。

运行 `python -B scripts/check-topic-articles.py` 对照七项证据、显示分及排名。

[排名规则与逐题文献对照](docs/ResearchRegister.md) · [原文与证据边界](REFERENCES.md)。原 54 题保留编号，补入三题后共 57 个主题，142 条登记含 4 条待证。三问分别占生存 21 分、认识 19 分、存在 20 分，AWM 七项证据占 40 分。[单题榜](index.html#rank)前三为 [#28 重置语言、联合记录与逃逸代价](docs/topics/topic-28.md)、[#49 约瑟夫环与考拉兹的共同相位结构](docs/topics/topic-49.md)、[#56 生存词增长常数与零密度定理](docs/topics/topic-56.md)。[组合排行榜](https://op15066212.github.io/josephus-collatz-bridge/combinations.html)另列八条路线。加权分与 20 次权重试验单列供比较。新增 [#55 首次合流的有限状态生成与最终多项式规律](docs/topics/topic-55.md)、[#56 生存词增长常数与零密度定理](docs/topics/topic-56.md)、[#57 目标覆盖阈值与最优接缝策略](docs/topics/topic-57.md)。原创榜仅接纳经核定的新数学结论，目前空缺。

[主题文章目录](docs/topics/topic-index.md) 收录总榜 57 个主题的独立 Markdown；从榜单展开主题也可直接站内阅读。每篇区分主结论、已登记的子成果和待证项。

在仓库根目录运行 `npm --prefix scripts ci --ignore-scripts`，再运行 `npm --prefix scripts test`。使用 Node.js 26 LTS（CI 锁定 26.15.1）和已安装的 Chrome。Playwright 操作页面，TanStack Table Core 独立复算分组，axe-core 检查筛选区的部分无障碍规则。依赖版本见 [锁文件](scripts/package-lock.json)，不在访客浏览器加载。搜索与重置图标来自 [Primer Octicons 19.15.3](https://github.com/primer/octicons/tree/v19.15.3)，保留原路径数据，添加无障碍和样式属性；MIT 许可见 [ranking.css](ranking.css)。
总榜输入文档号（如 D00078）后按回车，或点击搜索结果上方的正式标题，即可在站内阅读。主题编号（如 #28）仍定位到成果卡片。分享正文可直接用 [D00078](https://op15066212.github.io/josephus-collatz-bridge/index.html#D00078) 这样的链接。

更新公开文档或目录后，用 `npm --prefix scripts run build` 从 `documents.html` 和 Markdown 重新生成目录与正文。正文使用 markdown-it 构建，只在阅读时加载，不需要在线解析服务。

只检查阅读页是否过期，可运行 `node scripts/build-reader.mjs --check`，不需要 Chrome。[工作流](.github/workflows/lean.yml)的 `reader` 任务会对推送和拉取请求执行这项只读检查，独立于 Lean 构建。它比较生成的目录、正文与已提交文件，不验证证明、外部链接或 Pages 部署；直接推送后的检查不会拦截独立运行的 Pages 发布。

由 op15066212 维护，AI 辅助研究、形式化与编写说明。这是可复现的研究源码，不是同行评审或原创性认证。原创代码及 Lean 文件采用 [Apache-2.0](LICENSE)，原创 Markdown 说明采用 [CC BY 4.0](LICENSE-DOCS)。外部依赖和引用作品沿用各自许可。引用时请附仓库地址和版本。
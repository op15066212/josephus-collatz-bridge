# 按问题查找研究

[文档 D00008](https://op15066212.github.io/josephus-collatz-bridge/documents.html#D00008) · [公开文档索引](https://op15066212.github.io/josephus-collatz-bridge/documents.html)

**核心研究 · 开放问题**　一个由极其简单的规则产生的世界，如果想永远逃离已经认识的结构，它究竟需要付出什么代价？

**研究愿景**　我现在认为，最值得我们创造的数学，是一套能够解释不同世界为什么能够逃离、为什么不能逃离，以及逃离必须牺牲什么的理论。

## 当前研究主线

**永久幸存者的容量矛盾猜想 · 研究提议，尚未证明**

为了逃离而必须保留的可能性，是否超过了为了逃离而实际能够保留的可能性？

假设有正整数始终到不了 1，取其中最小的 x。它的轨道一旦重复，就会进入非平凡周期，须走[周期分支](docs/topics/topic-08.md)。若始终不重复，有限高度内只有有限个正整数，因此轨道无界。下面的记录下界只用于后一支。

| 同一条轨道上的检验 | 已知条件 | 仍需解决 |
|---|---|---|
| [#4 最小反例](docs/topics/topic-04.md) | 若有正整数 y<x 与它合流，y 也到不了 1，违反最小性。 | 哪些记录必然暴露这样的来源？ |
| [#28 记录复杂度](docs/topics/topic-28.md) | 无界轨道的任意尾部，长度 n 的联合记录至少有 2n+1 种。 | 避开合流后还能留下多少种？ |
| [#49 共同相位世界](docs/topics/topic-49.md) | 报三首圈幸存排名与原座号可以互译，沿轨道换表示时须保留相位与修正。 | 能否把前两条约束同时写在同一份记录上？ |

### 优先检验的三条路线

1. **信息需求与幸存容量。** 在同一条假设无界的最小反例轨道上固定一个尾部。每次单独折半时，记录报三重置位和紧接在这次折半前的连续奇轮数。数长度 n 的不同联合记录，记为 P(n)。从动力学推出需求下界 L(n)，再从避开较小来源、相位合法性和整数条件独立推出容量上界 U(n)。若能对每个候选找到 n 使 L(n)>U(n)，便排除无界最小反例。矛盾判据本身很简单，难点在于证明这样的上界和交叉点。不能把有限样本中见过的种数当成整个尾部的上界。
2. **无限逃离与有限起点。** 令 Aₙ 是通过前 n 轮必要检验的正整数起点集合，最小反例必须属于每个 Aₙ。若能证明 min Aₙ 趋于无穷（空集取正无穷），便没有固定起点能永远通过。例如每轮要求 2ⁿ 整除 x，各轮都有解，最小解却是 2ⁿ。这个例子只说明量词差异，实际轨道还需要自己的高度下界。
3. **逃离与合流。** 用联合记录恢复奇偶前缀，反查该前缀允许哪些更小的整数来源。若能证明维持所需的复杂度必然暴露这样的来源，就与最小性矛盾。先用[有限合流算例](docs/topics/topic-04.md)检查筛法究竟排除了什么。

### 已经排除的一种组合

在抽象无理旋转中，联合记录可以恰有 2n+1 种。对真实无界整数轨道，若连续奇轮数有界且长期均值 μ 存在，令 λ=log₂(3/2)，则 λμ≥1。只数奇轮向量得到的种数 Q(n) 满足

    liminf Q(n)/n ≥ (1+μ)/(λμ−1)。

分母为零时右端按正无穷计。因为 Q(n)≤P(n)，若同一固定尾部对无穷多个 n 有 P(n)=2n+1，则 μ≥3/(2λ−1)≈17.655。

| μ | 下界系数（约） | 能否在无穷多个长度上恰取 2n+1？ |
|---|---|---|
| 2 | 17.655 | 排除 |
| 10 | 2.268 | 排除 |
| 17 | 2.012 | 排除 |
| 18 | 1.994 | 仅凭此界不能排除 |

这只排除了某些均值下反复取等的情形。记录更多的轨道仍须检验。[完整推导与抽象取等例](docs/topics/topic-28.md)为纸笔论证，尚未作 Lean 认证。即使各个长度都满足 L(n)≤U(n)，也不能据此断言存在一条永久幸存轨道。

[查看研究路线原图](https://op15066212.github.io/josephus-collatz-bridge/assets/survivor-route.png) · [回到主线问题](README.md#当前主线的问题)

## 八条研究路线与优先级

**一个由简单规则生成的世界，能否无限地产生新的差异，同时永远避开那些迫使它回归已有结构的条件？**

如果能够，它必须具有什么结构？如果不能，究竟是哪几种必要条件发生了不可调和的矛盾？

以 AWM 为唯一核心理论。用 #49 对齐状态和相位，分别检验无界与周期两条分支。信息与辨识、来源与合流、旋转与高度三组工具都要回到同一候选轨道上复核。

下表保留最初提出的八组组合，按本轮建议的攻关顺序排列。原提议兼顾创造力、解释力、突破潜力、独立价值和可验证性。本轮优先考虑能否直接约束同一条轨道、能否给出可反驳的有限检验，以及失败时能否指出漏掉的条件。这是研究取舍，与[54 个单题的评分](docs/ResearchRegister.md)分开，不表示成功概率。

| 本轮 | 原提议 | 主题组合 | 最先检验的问题 |
|---|---|---|---|
| 1 | 1 | #49 + #4 + #28 | 在统一相位表示中，避开较小来源后还容得下无界轨道必需的联合记录吗？ |
| 2 | 2 | #4 + #27 + #28 | 对同一段记录同时做起点和终点同余检查。延长记录后，仍能保留同一个正整数起点吗？ |
| 3 | 6 | #25 + #27 + #46 | 哪些重置字必须反复出现？能否证明其中一个字的所有整数实现都违反避让条件？ |
| 4 | 4 | #4 + #40 + #45 | 前一次躲过合流留下的同余限制，是否与下一次避让冲突？ |
| 5 | 5 | #49 + #50 + #37 + #35 | 独立检查周期分支。周期长度、峰谷高度、排名和相位能否同时闭合？ |
| 6 | 3 | #49 + #39 + #28 | 同一份观测能否给出相反的较小来源判定？还需保留哪一位信息？ |
| 7 | 7 | #4 + #53 + #54 | 多条逆向来路共享一段路径时，扣除重叠后还剩多少种独立选择？ |
| 8 | 8 | #41 + #48 + #51 | 有限越界集或离层下降条件能否覆盖每个起点？分别检查固定起点与统一期限。 |

### 为什么把频次检验提前

仅有「至少出现多少种」很难指定哪一种必须出现。[#46](docs/topics/topic-46.md) 在互异样本上给出固定重置字的计数误差界。若某个字的旋转区间长度为正、计数误差对样本长度有界，它就不能永远缺席。下一步用 [#27](docs/topics/topic-27.md) 检查这个字对应的所有整数实现，再用 [#4](docs/topics/topic-04.md) 查它们能否避开更小来源。这里有两个缺口。重置字未必决定奇轮数，排除一种读法也未必排除了整个字。指定高度带内的限制还须处理出带后返回的轨道。

若找到一个必现的重置字，但同字有的实现能避开合流、有的不能，就把 [#39](docs/topics/topic-39.md) 提到前面，先查两者被哪项观测区分。[#28 的 170 与 169](docs/topics/topic-28.md) 说明放宽最坏读数可能节省总费用，不能直接断定轨道会合流。[#40 的 46.69% 到 46.95%](docs/topics/topic-40.md) 是具有严格较小来源的目标占比的极限范围，也不能当成某条轨道下一步遇到较小来源的概率。

**保留哪些主题？** 三个主题固定为 #49、#4、#28。第四个加入 #27，检验整数可实现性。若能保留第五个，原提议选 #39，适合研究观测与预测的边界。本轮先选 #46，检验哪些结构无法长期避开。周期分支独立保留，不随这五个主题的取舍撤销。

[中文首页](./README.md) · [来源与假设](REFERENCES.md) · [核验的定理](Audit.lean)

**[证据台账与可废止推理](docs/EvidenceLedger.md)** · 公开证明、待回流模块、条件性结果和已撤回推理分开记录。

[回流与重排队列](docs/ReturnQueue.md) · 查看未公开候选的依赖闭包、核验状态和排序决定。

[通用工具：按纪录筛选首个超期者](tools/DeadlineSearch/README.md) · 比较“第一个是谁”和“有没有人”需要保留的信息。

**考拉兹猜想仍未解决。** 要证明所有正整数最终到达 1，还要排除无界轨道，并证明正整数中只有 1 → 4 → 2 → 1 这一种循环。

[全局依赖与验收边界](docs/GlobalCorrespondence.md#全局依赖与验收边界)区分已证的约瑟夫读数、固定轨道上的较小源强归纳，以及可选的有界／排环路线。当前最直接的缺口不是改检查器，而是证明每个剩余固定起点都有有效证书。

[跨系统对照 · A6 纸带上的 1 如何随时间增长](docs/topics/topic-28.md) · [逐步复算](scripts/check-a6-ink.py)

[#4 · 多少起点会一起汇入，峰值能重复几次](docs/topics/topic-04.md) · [#28 · 至少 2n+1 种联合记录](docs/topics/topic-28.md) · [#49 · 两种覆盖率](docs/topics/topic-49.md) · [整数复算](scripts/check-escape-cost.py)

[#49 · 给定高度只查两类排名](docs/topics/topic-49.md) · [#40 · 五筛交集](docs/topics/topic-40.md) · [#54 · 为什么需要读 2900 位](docs/topics/topic-54.md)

[新增 #53 · 同差来源](docs/topics/topic-53.md) · [#54 · 六点逆路覆盖](docs/topics/topic-54.md) · [同尺重排与漏项核对](docs/ResearchRegister.md)

[新增 #52 · 轨道交换与搜索边界](docs/topics/topic-52.md)

[主题文章目录](docs/topics/topic-index.md) · 54 篇独立 Markdown，逐项介绍主题成果、证据与仍未解决的问题。

## 全量重排与本轮补登记

**[54 个主题的 AWM 评分与文献核查](docs/ResearchRegister.md)** · [总榜](index.html#rank) · [116 条登记，含 3 条待证](docs/topics/topic-index.md)。双域协同 2.0 加权榜把 60 分分给核心问题（直接性 36、代价 24），40 分分给 AWM 七项证据。前三位为 [#4 共同来路](docs/topics/topic-04.md)、[#28 记录下界](docs/topics/topic-28.md)、[#50 有界与周期](docs/topics/topic-50.md)。54 个总分互异，名次范围给出 18 次权重试验的影响。原创榜暂无已核准条目。

v4 补齐的公开证明如下。

- [M08-CLOCK-01 · 非平凡闭字的标准步下界](docs/topics/topic-08.md)。有正整数起点且含非 1 标签的非平凡闭字至少用 14,543 个标准步。较短时钟检查器全部拒绝。此为仓内证书，不能与局部极小点个数直接比较。
- [M40-LAYER-01 · 全奇逆层的统一周期](docs/topics/topic-40.md)。固定 q。对所有正终点 y，同时保持 Walk x q 0 y 的起点存在性不变的非负平移恰为 3^q 的倍数。全奇层不能替代混合层。
- [M49-SEAT-54 · 固定三步与五步的最小周期](docs/topics/topic-49.md)。分别固定 b=3 或 5，谓词“存在严格较小正来源恰走 b 步到 x”的最终周期恰为 18 的倍数。区别于 SEAT-47 的统一充分周期。
- [M49-SEAT-55 · 区间内多条直达路径的目标边界](docs/topics/topic-49.md)。固定 P>0。存在依赖 x、P 的 C>0，使 C(m+1)^9≤B^5 时，区间 [B,B+B/P] 中有多于 m 个不同奇核的起点能在自身高度内到达 x，当且仅当 3 不整除 x。与 SEAT-51 合用时，新增的是必要性。
- [M50-CIRCLE-03 · 连续正起点的覆盖证书](docs/topics/topic-50.md)。每个小于 2,097,152 的正整数都到达 1 且满足有限覆盖 Fits。Barina 已报告更大计算范围，此处登记 Lean 证明，不主张刷新验证纪录。
- [M50-CIRCLE-04 · 从首次出界时刻反推可用圈长](docs/topics/topic-50.md)。固定 r、t，恰在 t 首次出界要求该时刻为奇数，圈长从此前前缀容量起，严格小于该时刻的首圈座号。区间可以为空。
- [M50-CIRCLE-05 · 有限圈最小未覆盖者的余类排除](docs/topics/topic-50.md)。假设 r 为未获有限圈覆盖的奇数且每个较小奇数都有某个覆盖圈，则 r 模 1,048,576 避开指定的已认证列表。只约束最小者，不能据此判定列表外的起点。

- **过去已证**：#49 保留两边的状态和变换结构；#50 新登记逐点有限覆盖、最终周期和全称排环之间的桥，不与 #49 合并。
- **固定起点**：#51 证明切点前没有下降；统一期限的反例与挑余数构造的正例分开。 `46e63c2` 只修正覆盖边界，不额外计定理。
- **不下降也可排除最小反例（#4，M04-MEET-01）**：原轨道的一个实际出口可在原起点以上，却与严格更小起点相遇。`7847+8192k` 的前 18 步就是这样的整类证书；精确逆判据及模 3 反例见[全局对应](docs/GlobalCorrespondence.md#8-固定起点的短返回切点)。
- **少按余数类特判（#4，M04-MEET-03、04）**：按较小源的实际奇步计数统一限制逆搜深度；在原轨道还没下降时，也能找出确实需要超出原一奇步判据的类。见[有限逆搜的时钟界和整类反例](docs/GlobalCorrespondence.md#9-按实际奇步数限制较小源搜索)。
- **固定难例的精确预算分界（#4，M04-MEET-05）**：比较时固定原起点，只改变允许的源奇步预算。对 `34111`，直到第 19 步，无下降、无任何至多两奇步的较小源，但确有三奇步来源。[核验接口与定点证书](InverseClockChecker.lean#L102)。
- **合流只查必要的分支点（#4，M04-MEET-06）**：同分支前驱相等，可同时回退两边时钟。保留两种零时钟边界后，新检查器只在 `4 mod 6` 双分支点从另一条入边逆查，与旧版对所有有限时钟盒等价。[证明及范围](docs/GlobalCorrespondence.md#10-合流的规范切点不在共同后缀上重复逆查)。
- **双分支的方向有实质差别（#4，M04-MEET-07）**：一条必要的折半给出任意标准段的两奇步高度界，排除原轨道从奇支入汇合时的低预算较小源，但不能丢掉这个方向：[精确判据与固定反例](docs/GlobalCorrespondence.md#10-合流的规范切点不在共同后缀上重复逆查)。
- **直接构造较小源，不再提高逆搜预算（#4，M04-MEET-08）**：对指定汇合点，提尽平移坐标中 9 的幂，就得到所有纯短块来路里最小的源。首次入层的一族在逆深度 4 有严格分界。[公式、适用范围与反例](docs/GlobalCorrespondence.md#11-按目标坐标直接构造较小源)。
- **等待同种短返回不会创造较小来源（#4，M04-MEET-09）**：纯短块首尾保持较小源存在性。对每个 `7 mod 8` 起点，首次入层和随后最长连续短块的全部返回点均被这一障碍覆盖。[不变量、两侧样例与剩余缺口](docs/GlobalCorrespondence.md#12-短返回不能创造新的较小纯短块来源)。
- **退出后才出现新的较小来源（#4，M04-MEET-10）**：两对奇偶步入层后，三次折半退出的一奇步较小来源在 2–4 个短块时存在，5 个及以上不存在。[公式与边界用例](docs/GlobalCorrespondence.md#13-三次折半退出后的精确合流分界)。
- **同一条轨道越过五段失败点（#4，M04-MEET-11）**：在原先五段反例所在的一整类，实际第 33 步无较小的一奇步加折半来路，但第 43 步有较小奇前驱，首次下降为第 44 步。[证明与不能外推之处](docs/GlobalCorrespondence.md#14-固定五段失败族的后续合流)。
- **一个公式覆盖整个退出尾（#4，M04-MEET-12）**：若退出后的奇终点不低于原起点，一奇步来源的充要条件同时判定所有尾上位置。偶数次退出时全尾失败，但八折半整族在同一出口有两奇步来源。[证明与实物对照](docs/GlobalCorrespondence.md#15-一次奇步判定整个退出尾)。
- **同一公式判定偶次退出的两奇步来源（#4，M04-MEET-13）**：不逐个试折半数，比较退出次数模 6 与共点高度，即得充要条件。四次折半的实际反例解释了为什么高度窗本身不够。[证明与对照](docs/GlobalCorrespondence.md#16-偶次退出的两奇步来源分界)。
- **不限来路时钟，精确求出固定共点的所需峰值（#4，M04-MEET-14）**：用三个反向封闭状态排除所有更低的竞争来路，并给出达到下界的实际路径。四折半受阻整族在第 29 步没有下降，却已与较小来源合流。[证明与复算](docs/GlobalCorrespondence.md#17-三个反向状态给出精确的合流峰值)。
- **所有高度共用同一张约瑟夫偶排名图（#49，M49-SEAT-02）**：压掉标准轨道的折半段，用偶排名的幸存者原座号重建全部限高合流分量，准入高度恰为原座号的两倍。[正反向证明](docs/GlobalCorrespondence.md#19-偶排名恢复每一层合流分量)。
- **同一闭集比较两种首次合流高度（#49，M49-SEAT-03）**：对一族固定起点，在相同高度 (4x) 精确区分有解与无解；在部分失败支上给出严格更晚的精确高度。不是限时钟枚举。[证明与对照](docs/GlobalCorrespondence.md#20-同一高度为什么有的起点能合流有的不能)。
- **同一个排名扫描也识别标准周期（#49，M49-SEAT-04）**：新边合并异分量说明发生合流；两端原本同分量则精确证明一个以该高度为峰的实际返回，无须枚举周期长度。[证明与逐点接口](docs/GlobalCorrespondence.md#21-同一张图怎样区分合流与闭环)。
- **固定起点的唯一出口与跳层（#49，M49-SEAT-05）**：每层只问给定起点所在的分量是否有未准入出边；若有，直达真实下一峰；若无，得到整轨道高度证书。[证明与正反对照](docs/GlobalCorrespondence.md#22-固定起点的唯一出口与跳层)。
- **每个非闭合排名恰给一个奇起点首次发证（#49，M49-SEAT-06）**：两个分量只让较大的旧最小值获得严格较小来源；名单无重复且不漏已有较小合流的起点。[首次获证名单与终证接口](docs/GlobalCorrespondence.md#23-每个非闭合排名恰给一个奇起点发证)。
- **三支公式直接读出 31/36 的首次发证排名（#49，M49-SEAT-07）**：分别由较小逆向来源、原点下降、竞争分量合并产生；不扫时钟或起点。[上下界、同层对照及未覆盖支](docs/GlobalCorrespondence.md#24-三支公式直接读出首次获证者)。
- **只证一侧的最小值，也能决定本次获证者（#49，M49-SEAT-08）**：当已知最小值的一侧大于另一侧的某个现成成员，不必再求另一侧最小值。符号排名覆盖扩至 66／72。[比较、紧界和遗漏范围](docs/GlobalCorrespondence.md#25-何时无须同时求两个最小值)。
- **直接缩小固定起点的终证范围（#49，M49-SEAT-09）**：剪掉三倍数叶点不丢保留点间的合流；若要读取原最小来源，给邻点保留叶标签。十二个模 144 起点类是现行充分且必要的逐点接口。[定理与反例](docs/GlobalCorrespondence.md#26-剪去叶点但不丢来源)。
- **同一模数下，待证起点类从 144 减到 80（#49，M49-SEAT-10）**：在四倍峰值精确区分保留来源与只剩叶标签，再接三支真实下降或合流。[判据、正反例和剩余起点](docs/GlobalCorrespondence.md#27-四倍峰值何时仍有较小来源)。
- **同一回放器核验下降与合流（#49，M49-SEAT-11）**：按模 6912 比较同一批待证起点，从 320 类减至 200 类；有限计算只核验模板，实际证书覆盖每类的任意提升。[回放、对照与边界](docs/GlobalCorrespondence.md#28-用同一个回放器核验下降与合流)。
- **不用再细分二进奇偶类，也能新增保留来源（#49，M49-SEAT-12）**：四奇步逆词给出三进同余判据，同一模数 62208 下待证类从 1800 减到 1760。[见证与剪枝反例](docs/GlobalCorrespondence.md#29-不切分二进类的较小来源)。
- **三个六奇步逆词再去掉 120 个待证起点类（#49，M49-SEAT-13）**：在同一模数 559872 下从 15840 类减到 15720 类，仍不切分二进类。[全参数证书与边界](docs/GlobalCorrespondence.md#30-三条六奇步逆词共用一组斜率)。
- **正向核验逆向提出的较小来源（#49，M49-SEAT-14）**：14 个七奇步词一次核验三种提升，每词恰两种通过；在共同模数 1679616 下，待证类从 47160 减到 46600。[证明与边界](docs/GlobalCorrespondence.md#31-通用的逆向候选与正向核验)。
- **延长固定预算的逆向目录不能独立完成终证（#49，M49-SEAT-15）**：对任意奇步上限，当前待证域内都有无限多起点没有预算内的较小直接来源；折半次数不限。[等差族与实际下降反例](docs/GlobalCorrespondence.md#32-直接逆向目录不能靠统一预算覆盖)。
- **把待证余类拆成二进与三进两张小表（#49，M49-SEAT-16）**：一次覆盖 318 个二进类，各类全参数正向下降；在共同模数 53747712 下，待证类从 1491200 减到 750260。[分解、核验与终证缺口](docs/GlobalCorrespondence.md#33-将待证域拆成二进与三进两张表)。
- **后续共点能在首降前发出较小来源证书（#49，M49-SEAT-17）**：一奇步来源窗证明 17 个先前未通过正向筛选的二进类整类获证。[精确窗口、给定起点对照与证据范围](docs/GlobalCorrespondence.md#34-在首降前用后续共点发证)。
- **有些较小来源至少要走三个奇步（#49，M49-SEAT-18）**：在真实首降之前区分两奇步无解和三奇步有解，并外推两个仿射参数轨道同时核验。[严格对照与新增 11 类](docs/GlobalCorrespondence.md#35-在同一段轨道上区分一两三奇步来源)。
- **最后一次越阈给出精确的来源搜索界（#49，M49-SEAT-19）**：统一缩短到十步，证明四奇步界的完备性和紧性，并给出五奇步确有必要的固定前缀。[定理与对照](docs/GlobalCorrespondence.md#36-从最后一次越阈得到紧的来源搜索界)。
- **交替前缀的有界合流只需检查最早几个点（#49，M49-SEAT-20）**：把即将发生的偶步折半计入高度，得到不依赖前缀长度的奇步屏障。[统一势函数与例族](docs/GlobalCorrespondence.md#37-把偶步折半提前计入高度)。
- **二进标签可细分而不重建三进筛选（#49，M49-SEAT-21）**：只细分未发证的类，在同一细化模数下排除约三分之一待证类。[分支证明及复算](docs/GlobalCorrespondence.md#38-只细分还没有下降证书的类)。
- **未下降的细化类也能自动发现较小来源（#49，M49-SEAT-22）**：搜索提出候选，再单独回放两条实际轨道；新增 736 个整类见证。[固定起点对照与复算](docs/GlobalCorrespondence.md#39-不写合流词也能找到较小来源)。
- **双轨斜率能证明需要多少三进信息（#49，M49-SEAT-23）**：给出相位下界，并用固定配对来源 `(n−1)/2` 对保留的相位发证。[证明及新覆盖](docs/GlobalCorrespondence.md#40-三进相位何时必要何时能发证)。
- **同一个固定种子可换配对深度，不必再搜两条长交替前缀（#49，M49-SEAT-24）**：共未来双向等价与标签精确判据给出半／四分之一来源的新覆盖。[正规化与反例对照](docs/GlobalCorrespondence.md#41-固定起点可换配对深度)。
- **删叶来源可以换成另一条更小的来源（#49，M49-SEAT-25）**：精确缩小例外带，并证明同一折叠候选在何处失去严格大小优势。[证明范围](docs/GlobalCorrespondence.md#42-修复被删去的较小来源)。
- **用共同未来分量的最小元定位终证缺口（#49，M49-SEAT-26）**：[任意较小合流来源的精确义务](docs/GlobalCorrespondence.md#43-共同未来分量的最小元)。
- **在给定三进相位直接构造较小来源（#49，M49-SEAT-27）**：[任意深度的构造、边界和终证接口](docs/GlobalCorrespondence.md#44-两段形状构造较小来源)。
- **对固定目标直接算出该词族最小来源（#49，M49-SEAT-28）**：[非等深判据与严格对照](docs/GlobalCorrespondence.md#45-同一词族的最小来源不必枚举)。
- **绕到第一步寻找较小来源（#49，M49-SEAT-29）**。[无限族与剩余条件](docs/GlobalCorrespondence.md#46-绕到第一步寻找较小来源)。
- **较小起点不限步也要等到第九十五步（#49，M49-SEAT-30）**。[合流时间的下界](docs/GlobalCorrespondence.md#47-较小起点不限步也要等到第九十五步)。
- **固定两边的步数后哪些起点有较小来源（#49，M49-SEAT-31）**。[固定前缀与放宽前缀的区别](docs/GlobalCorrespondence.md#48-固定两边的步数后哪些起点有较小来源)。
- **两边都给定时限会漏掉任意大的起点（#49，M49-SEAT-32）**。[来源偶步不限的排除](docs/GlobalCorrespondence.md#49-两边都给定时限会漏掉任意大的起点)。
- **通往较小顶点的最短排名路径可以恰有任意多条边（#49，M49-SEAT-33）**。[距离与逐点覆盖](docs/GlobalCorrespondence.md#50-通往较小顶点的最短排名路径可以恰有任意多条边)。
- **从给定起点的二因子和三因子读出距离下界（#49，M49-SEAT-34）**。[逐点下界与取等条件](docs/GlobalCorrespondence.md#51-从给定起点的二因子和三因子读出距离下界)。
- **每个固定距离层的收敛都等价于全体收敛（#49，M49-SEAT-35）**。[指定终点与双向证明](docs/GlobalCorrespondence.md#52-每个固定距离层的收敛都等价于全体收敛)。
- **用一次奇步接回数列时最多需要三十四次折半（#49，M49-SEAT-36）**。[构造和等待下界](docs/GlobalCorrespondence.md#53-用一次奇步接回数列时最多需要三十四次折半)。
- **固定公差下未找到较小来源的比例上界（#49，M49-SEAT-37）**。[定量上界与反例](docs/GlobalCorrespondence.md#54-固定公差下未找到较小来源的比例上界)。
- **永不重复的轨道迫使每个高度区间都有延后合流的例外（#49，M49-SEAT-38）**。[从永不重复到圆环判据](docs/GlobalCorrespondence.md#55-永不重复的轨道迫使每个高度区间都有延后合流的例外)。
- **首次返回给出整批轨道的最小圆环容量（#49，M49-SEAT-39）**。[首次返回、最小容量与一次排环](docs/GlobalCorrespondence.md#56-首次返回给出整批轨道的最小圆环容量)。
- **只有刷新高度纪录时才需要扩大圆环（#49，M49-SEAT-40）**。[容量继承与纪录归纳](docs/GlobalCorrespondence.md#57-只有刷新高度纪录时才需要扩大圆环)。
- **新增一个起点只需扫描一段轨道和新增候选（#49，M49-SEAT-41）**。[增量检查与三个结果](docs/GlobalCorrespondence.md#58-新增一个起点只需扫描一段轨道和新增候选)。
- **整批轨道的峰值等于最后获证的排名高度（#49，M49-SEAT-42）**。[从排名边读出峰值和容量变化](docs/GlobalCorrespondence.md#59-整批轨道的峰值等于最后获证的排名高度)。
- **获证后还要多高才能下降（#49，M49-SEAT-43）**。[相遇条件与下降高度](docs/GlobalCorrespondence.md#60-获证后还要多高才能下降)。
- **七族最低获证高度与第八族反例（#49，M49-SEAT-44）**。[最低高度与其他合流路径](docs/GlobalCorrespondence.md#61-七族最低获证高度与第八族反例)。
- **固定前缀下的最小正公差（#49，M49-SEAT-45）**。[证明与范围](docs/GlobalCorrespondence.md#62-固定前缀下的最小正公差)。其他时钟及逐项自由选步的最小公差未定。
- **给定时钟集合的整列判定（#49，M49-SEAT-46）**。[证明与范围](docs/GlobalCorrespondence.md#63-给定时钟集合的整列判定)。没有给出寻找可行预算的统一上界。
- **有限时钟预算下的最终周期（#49，M49-SEAT-47）**。[证明与范围](docs/GlobalCorrespondence.md#64-有限时钟预算下的最终周期)。通用周期未必最小，漏项取决于预算。
- **短区间内允许多少个奇数代表不连通（#49，M49-SEAT-48）**。[代表数下界、连通判据和有限样本](docs/GlobalCorrespondence.md#65-短区间内允许多少个奇数代表不连通)。
- **[短区间原像重数与例外数下界](docs/GlobalCorrespondence.md#66-短区间原像重数与例外数下界)** · M49-SEAT-49。用多个分支抵消不同目标共享奇数代表的损失。
- **[短区间的平方根例外与固定宽度](docs/GlobalCorrespondence.md#67-短区间的平方根例外与固定宽度)** · M49-SEAT-50。用加权逆像计数放宽例外上限，保留固定相对宽度。
- **[在自身高度内直接到达指定目标](docs/GlobalCorrespondence.md#68-在自身高度内直接到达指定目标)** · M49-SEAT-51。来源路径在初始高度内到达指定目标，短区间证书可传给有限起点范围。
- **[平方根例外迫使高度超线性增长](docs/GlobalCorrespondence.md#69-平方根例外迫使高度超线性增长)** · M49-SEAT-52。排除按固定高度倍数搜寻任意高处的平方根例外证书。
- **[混合折半提高连通高度下界](docs/GlobalCorrespondence.md#70-混合折半提高连通高度下界)** · M49-SEAT-53。平方根例外预算下，必要高度的增长指数提高到 35/27。
- **固定起点、任意共点：按高度精确判定较小合流（#4，M04-MEET-15）**：限高无向分量里的最小数就是该范围的最小合流来源。同一个扫描不限制两边步数，求得首次成功的峰值；若只给出高度上界，失败不外推到更高。[证明与独立复算](docs/GlobalCorrespondence.md#18-固定起点的最小共同峰值)。
- **任意长度的特定排环 #8（M08-SHORTEXIT-01）**：排除连续五步短块后仅一次奇步及连续折半便闭合的任何非平凡周期。[证明、文献边界与 528 对整数核对](docs/ShortExitCycle.md)。这个形状接回 #51 的返回字，不代表排尽所有周期。
- **两次直接退出（#8，M08-SHORTEXIT-02）**：同一平移坐标允许两段不同的短块长度和折半数；[第 5 节](docs/ShortExitCycle.md#5-同一坐标再排除恰有两次直接退出的闭字)排除整个形状的非平凡闭字，不改列 #8 的阶段、排序键或全局待证义务。
- **同一坐标的后续（M08-SHORTEXIT-03、M51-RETURN-07）**：排除任意长度、三次或四次直接出口的非平凡闭字；任意固定出口数有有限归约。对固定不重复轨道，只用这两类块的后缀还必须有足够短块密度。[两条结论与各自缺口](docs/ShortExitCycle.md#6-任意固定出口数有限搜索归约三次与四次的完整排除)。
- **未完成**：逐点容量存在性、任意长度排环、切点后的逐点下降均有各自义务；全局理论和到 1 的无条件终证不因排行或公开而完成。优先权逐命题核定尚未完成。

[#45 · 不限时追赶密度](docs/AscentShield.md)：固定任意 m≥1，在 3^100 整除 x 且 2^m 整除 x+1 的起点中，即使不限追赶时间，能被较小数赶上前 m 轮的极限比例也低于 0.0021524%。D00012 第 4 节进一步证明：将指数换为 e≥1，固定 m 时追赶比例对 e 可求和；允许任意段长时，指数窗口均值一致趋零。逐点不趋零等价于某条无界正轨道无限次满足负回程条件。

[无界轨道与最大倍率来路](docs/GainRay.md)：给定起点，逐个检查第 n 轮的终点是否存在一条不超过 2n 轮、倍率更大的来路。无界轨道存在，恰好等价于有一个固定起点永远通过这项检查。

## 按研究方向找主题

按问题分组，每项只列一次。**主题编号固定，名次会变。** 例如 [#45 同步汇合能省多少？不同步时最早何时相遇？](https://op15066212.github.io/josephus-collatz-bridge/#topic-45) 下有“最大倍率判据”。在[总榜](https://op15066212.github.io/josephus-collatz-bridge/#rank)可搜“#45”、“最大倍率”、“GainRay.md”，或按本版名次搜“第 6 名”。

<details><summary>按固定编号查标题、相关名称和直达链接（54 项）</summary>

| 固定编号 | 总榜标题 | 相关名称 |
|---|---|---|
| [#01](https://op15066212.github.io/josephus-collatz-bridge/#topic-1) | 找走法相同的数 | 平移与整除 · 共同奇偶前缀 |
| [#02](https://op15066212.github.io/josephus-collatz-bridge/#topic-2) | 三步变小 | 四余一起点 · 三步下降 |
| [#03](https://op15066212.github.io/josephus-collatz-bridge/#topic-3) | 从两次队尾获胜到到达 1 | 两次获胜判据 · 两次队尾获胜 |
| [#04](https://op15066212.github.io/josephus-collatz-bridge/#topic-4) | 最小反例与相邻轨道汇合 | 最小反例筛选 · 相邻汇合 |
| [#05](https://op15066212.github.io/josephus-collatz-bridge/#topic-5) | 列出前十步走法 | 八余七的走法 · 十步分类 |
| [#06](https://op15066212.github.io/josephus-collatz-bridge/#topic-6) | 按奇偶分组 | 按奇偶分支 |
| [#07](https://op15066212.github.io/josephus-collatz-bridge/#topic-7) | 从总数倒推明细 | 子集反演 |
| [#08](https://op15066212.github.io/josephus-collatz-bridge/#topic-8) | 排除短循环 | 短循环排除 · 短周期排除 |
| [#09](https://op15066212.github.io/josephus-collatz-bridge/#topic-9) | 查哪一组影响最大 | 状态贡献 |
| [#10](https://op15066212.github.io/josephus-collatz-bridge/#topic-10) | 奇偶记录与有界性判据 | 奇偶记录 · 起点还原 · 步数反查 |
| [#11](https://op15066212.github.io/josephus-collatz-bridge/#topic-11) | 复算别人的结果 | 外部结果复算 |
| [#12](https://op15066212.github.io/josephus-collatz-bridge/#topic-12) | 两种规则轮着算 | 复合映射下降 |
| [#13](https://op15066212.github.io/josephus-collatz-bridge/#topic-13) | 报数绕回队首 | 约瑟夫绕回 |
| [#14](https://op15066212.github.io/josephus-collatz-bridge/#topic-14) | 看能不能回到起点 | 周期端点 |
| [#15](https://op15066212.github.io/josephus-collatz-bridge/#topic-15) | 换个办法找赢家 | 固定点编码 |
| [#16](https://op15066212.github.io/josephus-collatz-bridge/#topic-16) | 一步记一位 | 逐位生成 |
| [#17](https://op15066212.github.io/josephus-collatz-bridge/#topic-17) | 两步后看大小 | 两步下降 |
| [#18](https://op15066212.github.io/josephus-collatz-bridge/#topic-18) | 找出范围的尽头 | 递推门槛 |
| [#19](https://op15066212.github.io/josephus-collatz-bridge/#topic-19) | 看数字变长还是变短 | 二进制位数 |
| [#20](https://op15066212.github.io/josephus-collatz-bridge/#topic-20) | 判断一个数算不算在内 | 集合判定 |
| [#21](https://op15066212.github.io/josephus-collatz-bridge/#topic-21) | 一口气算很多步 | 特殊输入族 |
| [#22](https://op15066212.github.io/josephus-collatz-bridge/#topic-22) | 数一数能对半分几次 | 奇偶分解 |
| [#23](https://op15066212.github.io/josephus-collatz-bridge/#topic-23) | 排除一个不可能的值 | 集合排除 |
| [#24](https://op15066212.github.io/josephus-collatz-bridge/#topic-24) | 弄清最基本的变化 | 基础递推 |
| [#25](https://op15066212.github.io/josephus-collatz-bridge/#topic-25) | 整数轨道的重置—旋转—高度理论 | 重置旋转高度 · 相邻起点涨跌相反 · 旋转带定理 |
| [#26](https://op15066212.github.io/josephus-collatz-bridge/#topic-26) | 只查一个长度的高度判据 | 单点窗口检验 · 高度门槛 |
| [#27](https://op15066212.github.io/josephus-collatz-bridge/#topic-27) | 旋转分层与双向同余排斥 | 旋转分层计数 · 高度带密度 |
| [#28](https://op15066212.github.io/josephus-collatz-bridge/#topic-28) | 短记录为什么恰有 n+1 种 | 记录复杂度 · 全起点记录 · 同字汇合 · 同步来路 · 同钟来路 · 最短周期锁定 · 全时长限制 |
| [#29](https://op15066212.github.io/josephus-collatz-bridge/#topic-29) | 寻找首个超期者的通用最小候选集 | 期限搜索 · 超期实验 · 最小通过者 |
| [#30](https://op15066212.github.io/josephus-collatz-bridge/#topic-30) | 约瑟夫首次失配对内的实际首降分类 | 失配首降 · 约瑟夫首次失配 |
| [#31](https://op15066212.github.io/josephus-collatz-bridge/#topic-31) | 错步汇合后的任意大首次下降时间差 | 错步汇合 · 无界首降时差 |
| [#32](https://op15066212.github.io/josephus-collatz-bridge/#topic-32) | 闭路高度的非整倍纪录代价 | 非整倍纪录代价 · 单列分裂 |
| [#33](https://op15066212.github.io/josephus-collatz-bridge/#topic-33) | 闭路纪录整倍分支的精确约分 | 整倍计数约分 · 计数锁定 |
| [#34](https://op15066212.github.io/josephus-collatz-bridge/#topic-34) | 折半记录在 4∶3 高度带内最多能留几项？ | 高度带逃逸 · 临界高度带 |
| [#35](https://op15066212.github.io/josephus-collatz-bridge/#topic-35) | 闭路折半相位包络界 | 闭路包络 · 谷底密度 |
| [#36](https://op15066212.github.io/josephus-collatz-bridge/#topic-36) | 闭路相位分支与端点修正 | 闭路端点修正 · 周期压力 |
| [#37](https://op15066212.github.io/josephus-collatz-bridge/#topic-37) | 周期长度指数与约瑟夫纪录界 | 闭路长度指数 · 双对数下界 |
| [#38](https://op15066212.github.io/josephus-collatz-bridge/#topic-38) | 两步相连的起点：首降时差与精确分类 | 两步相连首降 · 首降图册 |
| [#39](https://op15066212.github.io/josephus-collatz-bridge/#topic-39) | 同一份约瑟夫账本，能辨认出哪些起点？ | 账本分辨与误判 · 四点误判 · 间隙分布 |
| [#40](https://op15066212.github.io/josephus-collatz-bridge/#topic-40) | 有多少数能从更小的起点到达？ | 较小来源密度 · 较小起点到达 |
| [#41](https://op15066212.github.io/josephus-collatz-bridge/#topic-41) | 把所有起点的问题归约到一列有限越界集 | 越界集覆盖 · 稀疏换位定理 · 原起点越界门槛 · 全部补法 · 奇段桥 · 逆树覆盖 · 首尾获胜等价 |
| [#42](https://op15066212.github.io/josephus-collatz-bridge/#topic-42) | 不符合旋转规律的记录，多久能到达 1？ | 非旋转时限 · 最小禁块 · 越界时限 |
| [#43](https://op15066212.github.io/josephus-collatz-bridge/#topic-43) | 什么时候只用倍率就能判断首次下降？ | 停时倍率修正 · Terras 系数停时 · 首次倍率下穿 |
| [#44](https://op15066212.github.io/josephus-collatz-bridge/#topic-44) | 未下降起点的数量为什么会振荡？ | 存活词相位 · 分裂树 · 两种漂移 |
| [#45](https://op15066212.github.io/josephus-collatz-bridge/#topic-45) | 同步汇合能省多少？不同步时最早何时相遇？ | 同步压缩 · 最大倍率判据 · 最大倍率来路 · 双倍时限 · 相遇时钟 · 负整数回程 · 不限时追赶密度 · 201 轮时差 · 跨指数求和 · 移动窗口均值 · 负回程例外判据 |
| [#46](https://op15066212.github.io/josephus-collatz-bridge/#topic-46) | 报三记录的出现次数能偏离多少？ | 重置频率 · 重叠禁块的联合计费定理 · 低点切分 · 分布误差 |
| [#47](https://op15066212.github.io/josephus-collatz-bridge/#topic-47) | 首降终点能反推出报三末位获胜吗？ | 首降终点筛选 · 末位获胜反查 |
| [#48](https://op15066212.github.io/josephus-collatz-bridge/#topic-48) | 连续离开约瑟夫层，怎样保证净下降？ | 多次离层 · 净下降 |
| [#49](https://op15066212.github.io/josephus-collatz-bridge/#topic-49) | 约瑟夫淘汰与考拉兹的共同相位世界 | 相位黏合 · 首圈幸存座号 · 回绕边界 |
| [#50](https://op15066212.github.io/josephus-collatz-bridge/#topic-50) | 固定奇起点的有限圆环覆盖与周期桥 | 有限容量 · 整轨道有界 · 完整单圈读数 |
| [#51](https://op15066212.github.io/josephus-collatz-bridge/#topic-51) | 固定起点的短返回切点与下降期限障碍 | 首次入层 · 连续短块 · 同一原起点 |
| [#52](https://op15066212.github.io/josephus-collatz-bridge/#topic-52) | 两条轨道首次相遇前，逆推关系能变号多少次？ | 逆推变号 · 轨道交换 · 有限树 |
| [#53](https://op15066212.github.io/josephus-collatz-bridge/#topic-53) | 两条较小来路能否拥有完全相同的时钟差？ | 同差重数 · 首次接回 · 21 条奇边 |
| [#54](https://op15066212.github.io/josephus-collatz-bridge/#topic-54) | 三条分支共用一段逆路，至少要备几种选择？ | 六点形状 · 共同尾段 · 规范余数 |

</details>

引用格式：**#编号 · 总榜标题｜具体成果名**，附对应的总榜锚点或证明文件。新增证据沿用主题号，不以名次重新编号；改标题时保留旧名用于检索，退役编号不复用。方向回答研究什么，类型回答产出什么，层级表示项目内的评价。

| 方向 | 项数 | 主题编号 |
|---|---:|---|
| 约瑟夫递推与获胜 | 4 | #3、#13、#15、#47 |
| 奇偶编码与分块 | 10 | #1、#5、#6、#10、#12、#16、#21、#22、#24、#39 |
| 重置、旋转与高度 | 9 | #25、#26、#27、#28、#34、#46、#48、#49、#50 |
| 周期与闭路排除 | 8 | #8、#14、#19、#32、#33、#35、#36、#37 |
| 下降与停时 | 10 | #2、#17、#30、#31、#38、#41、#42、#43、#44、#51 |
| 来源、汇合与最小反例 | 6 | #4、#40、#45、#52、#53、#54 |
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


**四模类条件下降块。** [SelectedResidueDescent.lean](SelectedResidueDescent.lean) 形式化证明：若状态 n 满足 `n % 128 ∈ {7, 15}` 或 `n % 256 ∈ {219, 95}`，则 11 或 13 个加速步之一会低于 n；若从起点 N 经 a 步先到 x，且预算 `243*x+287 < 256*N`，则相应的 `a+11` 或 `a+13` 步低于 N。尚未证明任意轨道会命中这些模类并满足预算，故不推出全域收敛。

**最小反例高度门槛。** 若一个最小反例轨道到达所选的四个余数类之一，其当前状态 x 必满足 `256*m ≤ 243*x+287`。较低命中点可用 11/13 步下降打破最小性；较高命中点仍未排除。

**整段有限轨道可共用一只圆环。** [`residualOrbitPath_in_one_circle`](https://github.com/op15066212/josephus-collatz-bridge/blob/3511338d5b069b2a0b039e8071f51654bb88e9ec/ChainReadingCollatz.lean#L4437)把任意给定 K 步加速轨道前缀的全部边同时实现于一只固定尾长类的报三圆环。圆环允许随 K 变化；这不是一只有限圆环承载无限轨道。

**周期假设不会被有限读数排除。** [周期前缀定理](https://github.com/op15066212/josephus-collatz-bridge/blob/2fd1df2dd9f176a8a9029dd20b66f06ca0951e94/ChainReadingCollatz.lean#L4520)：若相位状态有界，足够长的每个有限前缀仍能在人数随期限增大的 bulk 1 圆环中实现。这没有证明周期存在，但表明“每个有限前缀都能找到一只圆环”不与周期假设矛盾。

**约瑟夫座位能读到条件下降端点。** [联合定理](https://github.com/op15066212/josephus-collatz-bridge/blob/2e1b9e3f6f41e52ac0012f8e2b80dba1191488a6/ChainReadingCollatz.lean#L4365)在子仓给出的模类和预算假设下，证明存在 11 或 13 个加速步的严格下降；同一个足够大期限的报三圆环可以读出该终点。它没有证明轨道一定进入这些条件，也没有把期限增长圆环变成一个固定无限运行的装置。

## 假如轨道形成了循环，能推出什么？


- 从[加权计数与重置差](docs/CyclePressure.md)出发，看[整圈平均](docs/CycleEnvelope.md)、[端点改进](docs/CycleTrim.md)和[周期长度对界的影响](docs/CycleLength.md)。
- 再查[整除条件](docs/RecordLattice.md)与[整倍时的计数](docs/LockedCounts.md)。计数可以约分，步序是否重复还要看[滑动窗口与提前返回](docs/PrimitiveWindows.md)。

## 约瑟夫淘汰与考拉兹能不能放进同一个世界？

**[共同相位世界（#49）](index.html#topic-49)。** 把折半段按标准时刻展开，把读到同一个整数的坐标合成一个点。Lean 证明这个图恰好保留所有正整数及标准考拉兹单步。比如从 14 出发的第 3 步与从 22 出发的第 1 步同到 11。[点、边和合流](https://github.com/op15066212/josephus-collatz-bridge/blob/9cf9e0e135797f9e677346def610ca21bc661867/ChainReadingCollatz.lean#L2499)

报三首圈的第 r 名幸存者，若 r 为奇数、圆环够长，其原座号 s 能读出标准轨道 `r→2(s+1)→s+1`。四人圈和五人圈都能读出 `3→10→5`，绕回后下一淘汰却分别是 2 号和 1 号。因此，保留了考拉兹相位，并不等于保留了圆环计数器或完整淘汰史。[首圈](https://github.com/op15066212/josephus-collatz-bridge/blob/9cf9e0e135797f9e677346def610ca21bc661867/ChainReadingCollatz.lean#L2654) · [回绕反例](https://github.com/op15066212/josephus-collatz-bridge/blob/9cf9e0e135797f9e677346def610ca21bc661867/ChainReadingCollatz.lean#L2720)

### 有限粘合、回绕与无限实现

**有限路径保留什么。** 正整数 `x` 的两项坐标是 (b=I`x`-1)、`e=2x-D_b`，其中 `D_b ≤ 2x < D_{b+1}`。[取坐标和读回高度互逆](https://github.com/op15066212/josephus-collatz-bridge/blob/86078f1641fc4d8403bf9ad27de4c8b16593af35/JosephusOrbitChart.lean#L96)；[一步直接更新](https://github.com/op15066212/josephus-collatz-bridge/blob/86078f1641fc4d8403bf9ad27de4c8b16593af35/JosephusOrbitChart.lean#L111) 先把 `n=D_b+e` 变成 `n/2`（`4 | n`）或 `(3n+2)/2`（其余偶数），再找所属层。有限路径可截断和拼接，[不同步合流亦可双向识别](https://github.com/op15066212/josephus-collatz-bridge/blob/86078f1641fc4d8403bf9ad27de4c8b16593af35/JosephusOrbitChart.lean#L131)。沿混合步账本仍有 (I(y)+2s=I`x`+o+R)；[这不是额外假设](https://github.com/op15066212/josephus-collatz-bridge/blob/86078f1641fc4d8403bf9ad27de4c8b16593af35/JosephusOrbitChart.lean#L142)。例如 `I(4)=I(5)`，但下一步的层不同，所以单独的 `I` 甚至不能推进一步。

**圈长迁移的精确边界。** [路径限制与有向并](JosephusCircleRecovery.lean)用 `circleOddSeatWalk_restrict` 证明：增大圈长保留路径和标准时钟；缩小圈长则当且仅当路径上**每个奇状态**的座位都能放进去。例如 `3 → 10 → 5 → 16 → 8 → 4 → 2 → 1` 的两端座位为 4 和 1，最小圈长却由中途的座位 7 决定。逆层按同一个条件裁剪全部前驱。有限族的容量是各段容量的最大值。任何无界圈长族的并恰好恢复全体有限奇端点整数路径；两条路径若到同一奇状态，有一个圈同时承载原来的两套时钟。这是按实际路径取并，不将越界视为终止。

[同一个带时钟的圈长接口](CircleClockSystem.lean)将候选路径是否真实与所需容量分开；有限族用同一个最大容量上移，共同终点的合流保留两套时钟，逆层按路径容量缩回。越界证书表示在当前圈放不下，但同一条路径可在增大后的圈恢复。

**固定步数不够。** [同一条覆盖归约](CircleReduction.lean)同时接受直接下降（小起点的时钟为 0）和错步合流：给定较小正起点的覆盖，把两条有限前缀接到共同尾部，就能为原起点找到覆盖圈。对起点做强归纳，仍须证明每个正起点已经有覆盖、或确实有这样的归约。[双时钟障碍](ShortcutClockBarrier.lean)证明：任意预设两侧标准步数上限，都有大于 1 的奇起点，在这些上限内不能与任何较小起点合流。构造让前一段加速步全走奇分支，再用 3 的幂整除排除早期合流。它不排除更晚的合流，也不是无界轨道或非平凡周期的证据。

**同一筛查也能证明一段覆盖范围。** [Lean 证明](CircleReduction.lean)从任何假设永不到达 1 的正轨道中，选出加速轨道实际达到的最小状态。从该状态继续既不会下降，也不会到 1，因此筛查迫使它至少为 330,752。这证明每个小于 330,752 的正起点最终到达 1，再由确切的共同尾部反传得到固定有限圈。更一般地，任何永不到达 1 的正轨道在每个标准时刻都不能进入这个已核验区间，包括乘三加一之后、折半之前的中间时刻。这里不假设反例轨道有周期，也不推出更大的起点都有覆盖。

**固定时钟障碍不是少数例外。** Lean 按每个奇分支实际占用两步标准时间计数：给定两侧标准时钟上限 `A, B`，有一个完整的奇数等差数列在这两个上限内都不能与更小起点合流。公差是 `2^(⌊(A+1)/2⌋+1) · 3^⌊(B+1)/2⌋`，且第一个大于 1 的见证小于公差的两倍。给固定窗口加有限个单独基例仍不够；这个结论不限制依起点变化的窗口。

**错步合流的较小轨道也受约束。** 若原起点 `n` 是 3 的倍数，且它只走以奇数为起点的捷径步就与更小起点相遇，较小起点的路径上必有一段非空、长度为偶数的连续偶步块。消去合流前的共同奇步，可把偶块末端定位到原前缀上。最紧的情形是原前缀第一步接入、偶块恰有两步；块前奇数 `4n+1` 模 3 余 1，不可能由奇捷径步直接得到，往前追到上一个奇数会得到更高的座位。Lean 证明竞争前缀至少需要 `8n+1` 个座位，并核验 `111 → 167 ← 47` 的较小侧前缀恰需 889 座。Python 逐步复算了起点不超过 3,000、较小侧捷径时钟不超过 22 的 76 个合流。这个下界仍不能证明每个起点都会下降或合流。

同一座位下界也适用于标准时钟：即使左侧在奇数乘三加一后、折半前就合流，右侧在**原合流时刻以内**也已经用到至少 `8n+1` 个座位。例：111 走 1 个标准步、47 走 36 个标准步，在偶数 334 相遇，较小侧此时恰需 889 座。有限圈的奇数端点合流同样受此下界约束；Python 独立复算了左侧起点不超过 3,000、右侧不超过 37 标准步的 160 个合流。

**两个不能跨过的边界。** 同一条自然数后继路径的每段前缀都有圈，但整条路径没有统一圈长；这是量词交换的反例，**不是**一条已找到的无界考拉兹轨道。实际奇数回归 `5 → 1` 则在模 4 投影成自环，但五个标准步以后的整数是 1，不是 5。两条反例都已形式化。
**回绕和逆层区分两套数据。** [逆层从同一个终点坐标递推](https://github.com/op15066212/josephus-collatz-bridge/blob/86078f1641fc4d8403bf9ad27de4c8b16593af35/JosephusOrbitChart.lean#L236)：双倍高度为 `v` 时一定有前驱 `2v`，且恰在 `v ≡ 4 (mod 6)` 时另有奇数高度前驱，其双倍高度为 `(2v-2)/3`。这恢复的是考拉兹前驱，不是圆环淘汰史。[首圈后原圈长的商和余数](https://github.com/op15066212/josephus-collatz-bridge/blob/86078f1641fc4d8403bf9ad27de4c8b16593af35/JosephusOrbitChart.lean#L223) 恢复圈长，进而恢复带计数游标的[旋转幸存排名列](https://github.com/op15066212/josephus-collatz-bridge/blob/86078f1641fc4d8403bf9ad27de4c8b16593af35/ChainReadingCollatz.lean#L3024)。只给余数也不够：四人圈与七人圈同余、首个后续淘汰相同，第二个却不同。

**[有限淘汰记录何时能恢复计数游标](https://github.com/op15066212/josephus-collatz-bridge/blob/48819e934c904b76a7f1c8e7d27dbc22acf382a9/JosephusCircleRecovery.lean#L101)。** 固定报数步长，保留按顺序淘汰的座号、以及从下一个开始报数的位置排列的剩余座号。按淘汰顺序反向逐个插回，就能唯一恢复原圆环。若只有一个剩余座位，[完整淘汰名单加赢家](https://github.com/op15066212/josephus-collatz-bridge/blob/48819e934c904b76a7f1c8e7d27dbc22acf382a9/JosephusCircleRecovery.lean#L149)恰对应一个按计数游标排列的初始圆环。只保留淘汰名单则不足：[报三时 `[1,2]` 与 `[1,3]` 都先淘汰 1，赢家却不同](https://github.com/op15066212/josephus-collatz-bridge/blob/48819e934c904b76a7f1c8e7d27dbc22acf382a9/JosephusCircleRecovery.lean#L142)。在首圈桥梁中，[从淘汰名单去掉已知的首圈前缀，再倒放剩余记录](https://github.com/op15066212/josephus-collatz-bridge/blob/48819e934c904b76a7f1c8e7d27dbc22acf382a9/JosephusCircleRecovery.lean#L158)，可恢复首圈后带游标的幸存排名列。这恢复的是圆环观测，不是从单独考拉兹读出反推圆环。独立脚本核对了 73,809 次倒放和 54,135 条正向复演。

**[首圈后恢复原圈长的唯一歧义](https://github.com/op15066212/josephus-collatz-bridge/blob/d911ff5fc08de650d8bba0e2fde0953467c2f802/JosephusCircleRecovery.lean#L306)。** 固定报数步长 `q≥2`，完成 `⌊N/q⌋` 次首圈淘汰后，只看幸存人数和下一位开始报数的原座号（空圈记 0）。两种原圈长给出相同观测，当且仅当圈长相同，或恰是 `q−1` 与 `q`。前者首圈无人出局，后者首圈删去 `q` 号，剩余状态完全相同。[即使观察任意多步的后续淘汰和有序剩余状态](https://github.com/op15066212/josephus-collatz-bridge/blob/d911ff5fc08de650d8bba0e2fde0953467c2f802/JosephusCircleRecovery.lean#L285)，也不会消除这对歧义，且没有别的碰撞。若已知首圈至少淘汰一人，原圈长便唯一。脚本从实际淘汰规则独立核对了 4,991 个状态（`2≤q≤32`、`0≤N≤160`），比较短摘要和三种长度的后续观测。

**[幸存人数与下一位出局者也能恢复原圈长](https://github.com/op15066212/josephus-collatz-bridge/blob/96bced9e85c1e68a5ae629dfb61a6bd4844a43ee/JosephusCircleRecovery.lean#L416)。** 上一条用计数游标的原座号；这一条不看游标，只看首圈后幸存多少人、下一次实际淘汰哪一个原座号（若已停止则记为无）。这两个观测的唯一圈长碰撞仍是 `q−1` 与 `q`。若幸存人数至少为 `q`，[实际淘汰的幸存者排名](https://github.com/op15066212/josephus-collatz-bridge/blob/96bced9e85c1e68a5ae629dfb61a6bd4844a43ee/JosephusCircleRecovery.lean#L318)就是 `q−N%q`，其原座号由 `firstSweepSeat` 读出。例：报三时，5 人和 6 人首圈后都剩 4 人，但下一位分别是 1 号、4 号；人数相同也可区分。脚本对 `2≤q≤32`、`0≤N≤160` 的 4,991 个状态逐一从实际淘汰验证摘要和适用时的排名公式。

**[从首圈摘要直接逆算圈长](https://github.com/op15066212/josephus-collatz-bridge/blob/cefcd546369675da0120a876ccba6177370c7326/JosephusCircleRecovery.lean#L443)。** 给定真实观测的幸存人数 `L` 与下一位出局者，先算 `L+⌊L/(q−1)⌋`；仅当 `L≥q` 且下一位出局的是原 1 号时减一。不必猜测原圈长或重放淘汰。在唯一的歧义处，公式选 `q` 为代表，[候选列表](https://github.com/op15066212/josephus-collatz-bridge/blob/cefcd546369675da0120a876ccba6177370c7326/JosephusCircleRecovery.lean#L508)恰是 `[q−1,q]`；其余观测只有一个候选。即使有歧义，[解码后也能恢复同一个首圈后带游标的排名列](https://github.com/op15066212/josephus-collatz-bridge/blob/cefcd546369675da0120a876ccba6177370c7326/JosephusCircleRecovery.lean#L526)。例如报三剩 4 人时，下一位是 1 号则原圈 5 人，是 4 号则原圈 6 人。判据假设观测确由该规则产生，不是任意输入的校验器。脚本在 4,991 个首圈状态上核对了圈长、候选集及恢复的圆环。

**[任意首圈摘要的真实性，以及与奇数考拉兹读出的兼容性](https://github.com/op15066212/josephus-collatz-bridge/blob/3162d59110a5b39bb39a94d87476e36983845ed4/JosephusCircleRecovery.lean#L593)。** 先从幸存人数和下一位出局者解码圈长，再用[不重放淘汰的算术编码](https://github.com/op15066212/josephus-collatz-bridge/blob/3162d59110a5b39bb39a94d87476e36983845ed4/JosephusCircleRecovery.lean#L579)重算摘要。Lean 证明两者一致恰当且仅当存在能产生该摘要的圈长（自然数模型允许空圈，只有 `(0, none)` 对应空圈）；短圈再次绕回也包含在内。进一步，[报三时给定奇排名 `r`、原座号 `s`、标准时间读出 `r→z→y`](https://github.com/op15066212/josephus-collatz-bridge/blob/3162d59110a5b39bb39a94d87476e36983845ed4/JosephusCircleRecovery.lean#L608)，存在同时实现摘要与读出的圆环，当且仅当摘要通过校验、`s=firstSweepSeat 3 r` 且不超过解码得到的最大兼容圈长，并且 `z=2(s+1)`、`y=s+1`。例如，剩四人时下一位为 1 或 4 都可能，是 2 则不可能；有 4 个幸存者、下一位为 1 的摘要可与奇排名 3 的读出 `3→10→5` 同时实现。脚本独立核对了 4,991 个真实首圈状态及 180,482 个真假摘要探针。

**[整个考拉兹轨道何时能共用一个报三圆环](https://github.com/op15066212/josephus-collatz-bridge/blob/593db6c51aec73d576e6a9a4a9657e44a7c630b9/JosephusCircleRecovery.lean#L719)。** 对一个真实首圈摘要，幸存人数为 `L`。[同一个首圈排名表能读出轨道上的每次奇数步](https://github.com/op15066212/josephus-collatz-bridge/blob/593db6c51aec73d576e6a9a4a9657e44a7c630b9/JosephusCircleRecovery.lean#L657)，恰当且仅当所有出现的奇数都不超过 `L`；下一位出局者不改变容量，但仍须与摘要相容。若最大奇数为 `R`，[最小圈长恰为它在报三首圈中的原座号](https://github.com/op15066212/josephus-collatz-bridge/blob/593db6c51aec73d576e6a9a4a9657e44a7c630b9/JosephusCircleRecovery.lean#L743)，即 `R+⌊(R−1)/2⌋`。例如从 3 出发，剩四人的真实摘要可以读出 `3→10→5`，但下一次要用奇排名 5，[同一个排名表就放不下](https://github.com/op15066212/josephus-collatz-bridge/blob/593db6c51aec73d576e6a9a4a9657e44a7c630b9/JosephusCircleRecovery.lean#L757)。脚本在 13 条达到重复点的轨道上重放圈长临界值。存在某个有限圆环覆盖整条轨道，当且仅当轨道最终周期；这里的“覆盖”是反复查同一张排名表，并不是连续重放约瑟夫淘汰，也不证明每条轨道都有这样的圆环或最终进入 `1→4→2→1`。

**[报三首圈的奇排名座号图，精确读出考拉兹的下一奇数](https://github.com/op15066212/josephus-collatz-bridge/blob/ea57957bc9298e3d11d495ce6eb6bfcc8b1836a4/JosephusCircleRecovery.lean#L816)。** 圆环长为 `N`，顶点是原座号不超过 `N`、且幸存排名为奇数的座。以 `e` 标边，标准考拉兹时钟走 `e+2` 步，中途没有奇数；[从真实的两个排名也能反向识别同一条边](https://github.com/op15066212/josephus-collatz-bridge/blob/ea57957bc9298e3d11d495ce6eb6bfcc8b1836a4/JosephusCircleRecovery.lean#L901)。对目标排名 `r`，[给定时钟的唯一候选前驱](https://github.com/op15066212/josephus-collatz-bridge/blob/ea57957bc9298e3d11d495ce6eb6bfcc8b1836a4/JosephusCircleRecovery.lean#L862)为原座号 `2^e r−1`：它必须在圈内，并满足 `r ≡ 1 (mod 3)` 时 `e` 奇、`r ≡ 2 (mod 3)` 时 `e` 偶；`3 | r` 则没有前驱。[扩大圆环](https://github.com/op15066212/josephus-collatz-bridge/blob/ea57957bc9298e3d11d495ce6eb6bfcc8b1836a4/JosephusCircleRecovery.lean#L878)不修改旧顶点之间的边或其时钟。例：圈长 7 时有原座号 `4 → 7 → 1`，分别对应奇数 `3 → 5 → 1` 的 2 步和 5 步；圈长缩到 6 时，第一条边因目标 7 不在圈内而消失。脚本对圈长 0 到 96 用真实淘汰和标准时钟独立比对，核对了 1,311 条边及其逆向候选。这张图重用首圈的排名，不把每条边当作一次约瑟夫出局。

**[报三座号图与考拉兹整段轨道保留同一时钟](https://github.com/op15066212/josephus-collatz-bridge/blob/a9fa66cad6d8828cb94937854e65a55f1b26ddde/JosephusCircleRecovery.lean#L1040)。** 图路的时长是各边标准步数之和，不是边数。[可拼接](https://github.com/op15066212/josephus-collatz-bridge/blob/a9fa66cad6d8828cb94937854e65a55f1b26ddde/JosephusCircleRecovery.lean#L1069)且不会产生虚假的奇数终点；反过来，一段从奇数到奇数的标准轨道能按原时长放进同一个圆环，当且仅当途中所有奇数（含起终点）的逆排名座号都在圈内。[最小圈长](https://github.com/op15066212/josephus-collatz-bridge/blob/a9fa66cad6d8828cb94937854e65a55f1b26ddde/JosephusCircleRecovery.lean#L1084)正是这些座号的最大值，偶值再大也不需要座号。例如 `3→10→5→16→8→4→2→1` 历时 7 步，起终点原座号分别为 4、1，但途中奇数 5 的座号是 7，[所以最小圈长恰是 7](https://github.com/op15066212/josephus-collatz-bridge/blob/a9fa66cad6d8828cb94937854e65a55f1b26ddde/JosephusCircleRecovery.lean#L1104)，不必为偶值 16 扩圈。对任意奇起点，[能在某个有限圆环中以指定时长绕图回到同一座](https://github.com/op15066212/josephus-collatz-bridge/blob/a9fa66cad6d8828cb94937854e65a55f1b26ddde/JosephusCircleRecovery.lean#L1055)，恰当且仅当标准考拉兹在那个时刻回到同一奇数；因此也保留最小正周期（若存在）。脚本对 1,584 个圆环与起点组合逐时比对到 32 步。该结论不保证有回路，也不排除非平凡周期。

**[固定圆环的越界问题只需检查一个有限时钟窗](https://github.com/op15066212/josephus-collatz-bridge/blob/9fdbf583c694da5f7ddbc93d9edf299fc119aee5/JosephusCircleRecovery.lean#L1226)。** 对奇起点和圈长 `N`，从时刻 0 检查到 `H=N+1+⌊(N+2)/3⌋`（含两端）。只要存在未来奇数的座号越界，就一定在这个窗口内越界；若窗口内都合格，[其中已经有两个标准考拉兹状态相同](https://github.com/op15066212/josephus-collatz-bridge/blob/9fdbf583c694da5f7ddbc93d9edf299fc119aee5/JosephusCircleRecovery.lean#L1179)，所以以后不会越界。证明把窗口中的状态放入不重叠的格子：最多 `⌊(N+2)/3⌋` 个奇排名，外加不超过 `2(N+1)` 的 `N+1` 个正偶数。[一次顺扫的检查器](https://github.com/op15066212/josephus-collatz-bridge/blob/9fdbf583c694da5f7ddbc93d9edf299fc119aee5/JosephusCircleRecovery.lean#L1283)也能[配合摘要校验与解码](https://github.com/op15066212/josephus-collatz-bridge/blob/9fdbf583c694da5f7ddbc93d9edf299fc119aee5/JosephusCircleRecovery.lean#L1290)，直接判定所给摘要能否实现整条轨道。脚本用真实淘汰所得的排名表独立校对 4,755 个圈长与起点组合：3,662 个先越界，1,093 个先重复。例：起点 3 在 6 人圈的时刻 2 越界，而在 7 人圈通过检查。这只决定**给定**圆环是否足够，不保证任意起点都能找到一个足够大的圆环，也不判定重复的是哪条周期。

**[首次越界只能从一个可预先列出的座号出发](https://github.com/op15066212/josephus-collatz-bridge/blob/9edbb791bbcbfd49a092ff9c5b5fcb62bf74b958/JosephusCircleRecovery.lean#L1340)。** 固定报三圈长 `N`，记首圈幸存数 `L=N−⌊N/3⌋`。从圈内奇排名出发，若整条轨道后来第一次越界，则恰在越界前两步经过原座号 `s`，且 `L≤s≤N`、`s≡4 (mod 6)`；反过来，[每一个这样的座号都会在两步后越界](https://github.com/op15066212/josephus-collatz-bridge/blob/9edbb791bbcbfd49a092ff9c5b5fcb62bf74b958/JosephusCircleRecovery.lean#L1328)。因此可以先列出全部出口，再把“最终越界”化为[在有限窗口内命中出口](https://github.com/op15066212/josephus-collatz-bridge/blob/9edbb791bbcbfd49a092ff9c5b5fcb62bf74b958/JosephusCircleRecovery.lean#L1441)。[出口数](https://github.com/op15066212/josephus-collatz-bridge/blob/9edbb791bbcbfd49a092ff9c5b5fcb62bf74b958/JosephusCircleRecovery.lean#L1392)恰为 `⌊(N+2)/6⌋−⌊(L+1)/6⌋`，[与 `N/18` 的整数误差界](https://github.com/op15066212/josephus-collatz-bridge/blob/9edbb791bbcbfd49a092ff9c5b5fcb62bf74b958/JosephusCircleRecovery.lean#L1409)为 `N−9≤18·出口数≤N+14`。[没有出口](https://github.com/op15066212/josephus-collatz-bridge/blob/9edbb791bbcbfd49a092ff9c5b5fcb62bf74b958/JosephusCircleRecovery.lean#L1415)恰发生在 `N≤3` 或 `7≤N≤9`，此时[所有起始座号在圈内的奇数都不会越界](https://github.com/op15066212/josephus-collatz-bridge/blob/9edbb791bbcbfd49a092ff9c5b5fcb62bf74b958/JosephusCircleRecovery.lean#L1468)（空圈没有可选的奇起点）。例如，6 人圈的唯一出口是原 4 号，增到 7 人后该出口消失。脚本用真实首圈和逐奇数首返独立核对了 786 个出口，并复查了此前有限窗实验中的首次越界。此结论给出了固定圈长的失效机制，不证明轨道一定避开出口。

**[精确列出越界前可能出现的状态，把检查窗缩到约 `5N/6`](https://github.com/op15066212/josephus-collatz-bridge/blob/fad8ec0cd908856b318623adf40bc6f090b72196/JosephusCircleRecovery.lean#L1517)。** 记报三首圈的幸存人数为 `L=N−⌊N/3⌋`。从圈内奇数出发，在第一次奇数越界前，标准考拉兹状态 `y` 只能落入三类：圈内奇数 `y≤L`；`y≡4 (mod 6)` 且 `y≤3L+1`；或 `y≡2 (mod 6)` 且 `2y≤3L+1`。[这三类的每个值都可由某个圈内奇数在零、一步或两步内到达](https://github.com/op15066212/josephus-collatz-bridge/blob/fad8ec0cd908856b318623adf40bc6f090b72196/JosephusCircleRecovery.lean#L1361)，并非只有单向上界。[总数恰为](https://github.com/op15066212/josephus-collatz-bridge/blob/fad8ec0cd908856b318623adf40bc6f090b72196/JosephusCircleRecovery.lean#L1410) `H=2⌊(L+1)/2⌋+⌊(L+3)/4⌋`，满足 `5N≤6H≤5N+13`。检查第 `0…H` 步，若还未越界，则必有两个相同的标准状态，[单趟检查器](https://github.com/op15066212/josephus-collatz-bridge/blob/fad8ec0cd908856b318623adf40bc6f090b72196/JosephusCircleRecovery.lean#L1539)据此缩短窗口。例如，7 人圈从第 0 步检查到第 8 步即可，旧窗口到第 11 步。这里算准的是可能状态总数，不保证窗口对每个圈都是最短的，也不保证总能找到足够大的圈。

**[非平凡考拉兹周期的最大奇数，只能落在原座号 `18k+7`](https://github.com/op15066212/josephus-collatz-bridge/blob/22609eb9b081de011362899f03bf13c3d21404b3/JosephusCircleRecovery.lean#L1780)。** 把一个周期从其中最大的奇数 `r>1` 开始读：进入它的上一段必须是 `(2r−1)/3 → 2r → r`，而且 `r≡5 (mod 12)`。在给定的 `N` 人报三圆环，只需测试至多 `⌊(N+11)/18⌋` 个候选，对每个候选用它自己的最小圈扫描；若遇到更大的奇数就剔除，若在窗口内回到起点就得到周期。Lean 证明[检查器恰好判定圆环是否容得下非平凡奇周期](https://github.com/op15066212/josephus-collatz-bridge/blob/22609eb9b081de011362899f03bf13c3d21404b3/JosephusCircleRecovery.lean#L1983)，以及[检查器返回否，当且仅当每条留在圈内的奇数轨道都到达 1](https://github.com/op15066212/josephus-collatz-bridge/blob/22609eb9b081de011362899f03bf13c3d21404b3/JosephusCircleRecovery.lean#L2053)。独立枚举了 259 个有限奇数图，对照 2,375 个候选，两种算法一致。这个判据既不排除圈外的周期，也不证明所有轨道留在某个有限圈内。

**[按余数类先排除不可能的周期峰值](https://github.com/op15066212/josephus-collatz-bridge/blob/a4c0624848d1b5df1034790fbbe75051fbca794b/JosephusCircleRecovery.lean#L2033)。** 原座号候选 `18k+7` 对应奇排名 `12k+5`。固定 `k mod 256`，就得到初值族 `3072u+12(k mod 256)+5`；系数为偶数时，每个成员的奇偶分支相同，可同时跟踪整族。若在前 16 个标准时刻（第 0 至第 15 步）出现对整族都大于初值的奇数，该类就不是峰值。[Lean 核验 256 类中可排除 87 类](https://github.com/op15066212/josephus-collatz-bridge/blob/a4c0624848d1b5df1034790fbbe75051fbca794b/JosephusCircleRecovery.lean#L2067)，并证明把这条筛子加到[固定圈周期检查器](https://github.com/op15066212/josephus-collatz-bridge/blob/a4c0624848d1b5df1034790fbbe75051fbca794b/JosephusCircleRecovery.lean#L2077)不会漏掉周期；其余 169 类只是未被这个前缀排除。例：`k=3` 代表从 41 出发的一类，第 5 步出现 47；`k=0` 的代表 5 虽未被筛掉，但它不是非平凡周期峰值。独立复算在 259 个有限奇数图中跳过了 2,375 个原候选中的 632 个。

**[全局问题的精确拆分](https://github.com/op15066212/josephus-collatz-bridge/blob/a4c0624848d1b5df1034790fbbe75051fbca794b/JosephusCircleRecovery.lean#L2212)。** 考拉兹猜想等价于两条同时成立：每个奇数起点都存在一个永不越界的有限报三圆环；每个有限报三圆环都没有非平凡奇周期。前者提供全轨道覆盖，后者排除周期反例。证明把两种待解决的问题分开，不证明其中任何一条。

**在任意无界圈长族中排除周期。** [形式化源码](JosephusCircleRecovery.lean)中的 `circleOddCycleCheck_clear_iff_cofinal` 证明：只要所选圈长能超过任意给定圈长（例如只取 2 的幂），在这些圈上都排除了非平凡奇周期，就等价于在所有圈上排除。理由是小圈中的周期见证在大圈仍然能放下，且不依赖周期检查器内部如何筛候选。这个结论只改变周期排除的验收范围；验证任意有限批圈长既不能替代无界族上的证明，也不能证明轨道覆盖。

**固定核心词后，一次穷尽其零尾。** [Lean 证明与反射式检查器](PaddedCycleCore.lean)：把折叠核心词写成未平移仿射式 `D·y = G·x + E`。追加 `z` 个零标签只把 `D` 改成 `D·2^z`；正闭路存在恰好要求 `D·2^z > G`、`E > 0`，且 `D·2^z−G` 整除 `E`。对非平凡周期，已核验的起点下界 `2,097,152` 给出 `D·2^z ≤ G + ⌊E/2,097,152⌋`，因此对任意固定非空核心，有限检查可以决定所有长度的零尾。若核心含非 1 标签且 `E < 2,097,152`，所有零尾均被排除；例如核心 `[2,2]`。这不限制核心总数。[独立整数重放](scripts/check-padded-core.py)只用于有限对照。

**所有有限圈无非平凡周期，等价于所有末标签为正的核心均拒绝。** [Lean 目录归约](PaddedCycleCatalogue.lean)把各有限圈的回返回证词分解成核心与零尾，单独排除全零词；再用固定核心检查器穷尽该核心的全部零尾。核心的集合仍然无界。

**先筛单奇段周期。** [Lean 证明](SingleRunCycles.lean)：若正规折叠标签词只有一个正标签 `k`，后接 `z` 个零标签，令 `L = k+1+z`。它有正整数回返，当且仅当 `3^k < 2^L` 且 `2^L - 3^k` 整除 `2^(z+1) - 1`。返还时钟 `L` 必须与 `k` 互素；每个 `k` 至多允许一个 `z`。这排除了任意长度的非互素单奇段词、其循环移位及其重复幂，不排除所有含多个奇段的周期。[独立整数重放](scripts/check-single-run-cycles.py)另测有限网格。

**先压缩周期词，再做整除。** [周期词正规形](CycleWordNormalForm.lean)先取最短重复根，再取字典序最小的循环移位。Lean 证明原词有正整数闭路，当且仅当代表词有；代表词还保留出现过的标签，所以不会把含有非 1 标签的词误归成全 1 词。[整数复算](scripts/check-cycle-normal-form.py)另外对 1 至 8 个标签的所有可能标签和，逐步检查奇偶并核对精确回返。正规化对任意有限长度成立；有限复算不排除更长的非平凡周期。

若从一条假设的非平凡标准回返提取周期词，正规形的**标准步数整除原回返步数**；原回返若是最短正周期，两者的标准步数恰好相等。理由是：删去重复部分后，同一个周期点已经按根词的标准步数回返；循环移位则只改变从哪一段开始读。独立程序复算了长度 1 至 8、标签 0 至 2 的 9,840 个词，其中 135 个是可缩短的重复词。这是保留周期长度的定理，不排除任意长度的非平凡周期。

**只限制步数，不限制起点。** [标准时钟检查器](CircleCycleNormalization.lean)枚举权重（字长加标签和的两倍）不超过给定步数的词，先正规化，再做整除与合法回返检查。Lean 证明它报出周期，当且仅当某个奇起点大于 1 的轨道在该步数范围内回返。Python 独立复算了权重不超过 16 的 2,584 个词（含空词），其中有回返的词均对应平凡周期。

**把标准步数下界从 791 提到 2,510。** [Lean 筛查](ForwardSeatCycleBound.lean)沿用模 256 的 19 个保留余类，在 32,768 至 131,071 之间再核验 7,296 个起点，把假设非平凡周期的最小状态推到至少 131,072。两个整数幂比较把「加速步数 / 奇数起步数」夹在 `1054/665` 和 `485/306` 之间；两分数的交叉乘积相差 1，因此奇数起步至少有 971 次，加速步至少有 1,539 次。两者相加是标准步数。结论排除 2,509 步以内的非平凡周期，不是穷举这些周期，不排除更长的周期，也不是新的文献纪录。

**标准步数下界再提高到 4,229。** 继续用同一余类筛查，在 131,072 至 330,751 之间为 14,820 个候选核验了首次严格下降，不再要求逐条走到 1。由此，假设非平凡周期的最小状态至少为 330,752。新版 [相邻分数判据](ForwardSeatCycleBound.lean)不要求这个下界是 2 的幂：取 330,750，两个整数幂比较就把加速步数与奇步数之比夹在 `1054/665` 和 `1539/971` 之间，推出至少 2,593 个加速步、1,636 个奇步，共至少 4,229 个标准步。这排除 4,228 步以内的非平凡周期；更长周期仍未排除。

**复用下降证书，覆盖和排环分别推进。** [筛查模块](CircleScreenedFrontier.lean)把模 256 的余类筛查与逐页下降证书分开：每页只检查保留的余类，统一推出该页不含轨道的最小值。新增覆盖 330,752 到 583,423 的 18,753 条严格下降证书。结合已验证的范围，Lean 证明每个小于 583,424 的正起点都到达 1、都有固定有限覆盖圈；另一方面，以 583,288 为较弱的最小值下界，整数幂比较将非平凡周期排除到 5,947 个标准步。两个结论都仍有有限边界。

**连续覆盖推进到 1,048,575，非平凡周期排除到 7,666 个标准步。** [Lean 证书](CircleScreenedMillion.lean)验证新增 34,523 个候选极小起点均严格下降，推出每个正起点小于 1,048,576 都到达 1 且有有限覆盖圈。再用纯整数幂比较，证明任何非平凡周期至少要走 7,667 个标准步，不假设周期起点有上界。Python 另用标准步规则逐一复算这段连续范围；区间外没有全称收敛证明，更长的非平凡周期也未排除。

**毋须扩大起点范围，配对奇状态把排环推进到 9,385 个标准步。** [Lean 配对增益证明](CirclePairedCycleGain.lean)把周期内相邻的奇状态按真实折半段配对。已知周期状态的共同下界为 `L = 1,048,576` 时，每对至少有一个状态不小于 1,398,101：折半一次则后一个够大，折半两次以上则前一个必须够大。把所有配对的增益相乘（包括末尾到开头），再用整数幂比较，得到任意非平凡周期至少有 9,386 个标准步。Python 复算 9,198 对及算术门槛；更长周期仍未排除。

**连续覆盖推进到 2,097,151，非平凡周期排除到 14,542 个标准步。** [Lean 证明](CircleScreenedDouble.lean)在原底座上新增 32 页，每页 128 块，只检查每块 19 个余类；共 77,824 个候选在 224 个加速步内严格下降。把新下界代入配对增益，得到非平凡回返至少走 5,626 个奇步和 8,917 个折半步。这不是全局覆盖，也不排除更长周期。

**有限圈与正规周期词能互相给证据。** [两套周期检查的对应](CircleCycleNormalization.lean)证明：某个有限圈查到非平凡周期，当且仅当某个带非 1 标签的词，其正规形通过正整数闭路检查。证书从词回到有限圈时按真实标准时钟拼接；从圈取词时先换到正偶状态，并把实际回路读成偶到偶标签。这样，全局排环可准确写成「对所有词都没有这种证书」，仍须证明全部长度都被排除。

**从标准回路取词，保留原时钟。** 从周期最小值往前一、两步，分别是它的 2 倍、4 倍，最后一次折半因此提供取词边界。从这个边界走完原回返，逐段读取标签；标准步数正好等于字长加上标签和的两倍，故标签数也不超过原步数。从词回到圈时，以真实标准回路上的最大奇数座号作为容量，不把偶数中间状态当作座位。

**[一次记录把所有首次越界的圈长划成不重叠区间](https://github.com/op15066212/josephus-collatz-bridge/blob/5140e3ed19a65f2b700f0de03e10018be8864e9a/JosephusCircleRecovery.lean#L2266)。** 固定奇起点，记第 `t` 步前见到的最大奇数座号为 `C`（无则为零）。若该步是奇数且对应座号为 `s`，则首次越界恰发生于所有满足 `C≤N<s` 的圈长；其他时刻没有区间。比如从 3 出发，第 2 步从原座号 4 对应的奇数走到原座号 7 对应的奇数，恰好让 4、5、6 人圈同时首次越界。[正时刻的记录落点](https://github.com/op15066212/josephus-collatz-bridge/blob/5140e3ed19a65f2b700f0de03e10018be8864e9a/JosephusCircleRecovery.lean#L2309)模 9 余 7；若整条轨道的[最小覆盖圈](https://github.com/op15066212/josephus-collatz-bridge/blob/5140e3ed19a65f2b700f0de03e10018be8864e9a/JosephusCircleRecovery.lean#L2419)大于初始座号，圈长也模 9 余 7。[给定奇起点没有任何有限覆盖圈](https://github.com/op15066212/josephus-collatz-bridge/blob/5140e3ed19a65f2b700f0de03e10018be8864e9a/JosephusCircleRecovery.lean#L2339)，则其标准考拉兹状态趋于无穷，反之亦然；这里的“趋于”强于只在某些时刻任意高，并不证明这样的起点存在。

**[精确合流可以复用后缀的首次越界检查](https://github.com/op15066212/josephus-collatz-bridge/blob/211100fd9133b1cb6ec421722676a5ba3dfc59e8/JosephusCircleRecovery.lean#L2481)。** 两条考拉兹轨道在各自第 `a`、`b` 步到达同一个标准状态。若圈长至少容纳两段合流前缀的所有奇座号，那么第一条在 `a+t` 步首次越界，当且仅当第二条在 `b+t` 步首次越界；合流点可以是偶数。[任一时刻切开轨道，整段所需圈长是前后两段所需圈长的最大值](https://github.com/op15066212/josephus-collatz-bridge/blob/211100fd9133b1cb6ec421722676a5ba3dfc59e8/JosephusCircleRecovery.lean#L2450)。对奇数起点，只要两段前缀都容得下，[是否永不越界的布尔检查也相同](https://github.com/op15066212/josephus-collatz-bridge/blob/211100fd9133b1cb6ec421722676a5ba3dfc59e8/JosephusCircleRecovery.lean#L2510)。不能删去前缀条件：3 在第 7 步到达 1，但对 6 人圈，3 在合流前就已越界，1 则始终留在圈内。

**[首次重复给出最小覆盖圈和到达 1 的有限证书](https://github.com/op15066212/josephus-collatz-bridge/blob/59c134879489a387790bc67e6f076a36cb3d6682/JosephusCircleRecovery.lean#L2583)。** 固定奇数起点，假设它能一直留在给定报三圆环内。设标准轨道第一次重复发生在第 `j` 步；重复的是此前唯一一个第 `i<j` 步的状态。以后出现的每个状态，都已在第 `0…j−1` 步出现。因此这段前缀中最大的奇数对应座号[恰是最小覆盖圈长](https://github.com/op15066212/josephus-collatz-bridge/blob/59c134879489a387790bc67e6f076a36cb3d6682/JosephusCircleRecovery.lean#L2547)；轨道最终到达 1，当且仅当[这段前缀中已出现 1](https://github.com/op15066212/josephus-collatz-bridge/blob/59c134879489a387790bc67e6f076a36cb3d6682/JosephusCircleRecovery.lean#L2570)。换成任何更晚的重复证书也不会改变最小圈长。这个结论要求先有覆盖圈或标准状态重复的见证，不保证每个起点都有这样的见证。

**[固定圆环可直接提取首次重复证书](https://github.com/op15066212/josephus-collatz-bridge/blob/39e32f14ebfb07a21e9f675e8fa23ceefacd59bb/JosephusCircleRecovery.lean#L2682)。** 给定圈长和奇数起点，程序返回最早的一对重复时刻 `(i,j)`，或在该圈无法覆盖轨道时返回 `none`。Lean [证明返回值符合这一判据](https://github.com/op15066212/josephus-collatz-bridge/blob/39e32f14ebfb07a21e9f675e8fa23ceefacd59bb/JosephusCircleRecovery.lean#L2686)，且[返回的前缀足以确定最小覆盖圈及是否到达 1](https://github.com/op15066212/josephus-collatz-bridge/blob/39e32f14ebfb07a21e9f675e8fa23ceefacd59bb/JosephusCircleRecovery.lean#L2695)。例如从 3 出发，7 人圈返回 `some (5,8)`，因为第 5 步和第 8 步都是 4；6 人圈返回 `none`。这里的 `none` 只否定所给圆环，不否定更大的圆环。

**[最小覆盖圈若大于种子的初始座号，圈长必模 18 余 7](https://github.com/op15066212/josephus-collatz-bridge/blob/400f1fd8465ca527b070a6d5092b5a41d6a92818/JosephusCircleRecovery.lean#L2717)。** 新的奇数座号纪录本来只保证模 9 余 7；若该纪录已是整条轨道的最大值，它的奇排名还必须模 4 余 1，否则两步后会到达更大的奇数。因此给定一个容得下种子的圈，向下取到初始座号与不超过原圈长的最近合格圈长中的较大者（没有合格圈长时只保留初始座号），[留圈判定不变](https://github.com/op15066212/josephus-collatz-bridge/blob/400f1fd8465ca527b070a6d5092b5a41d6a92818/JosephusCircleRecovery.lean#L2755)，[最多可缩 17 个座位](https://github.com/op15066212/josephus-collatz-bridge/blob/400f1fd8465ca527b070a6d5092b5a41d6a92818/JosephusCircleRecovery.lean#L2793)。从 3 出发，24 人圈缩到 7 人仍可覆盖整条轨道；6 人圈缩到 4 人后仍不能覆盖。这个结论限制最小覆盖圈可能的大小，但不保证覆盖圈存在。

**[有限覆盖沿奇数首返双向传递](https://github.com/op15066212/josephus-collatz-bridge/blob/4a46e8f3fe7cdf11dba2924a44e1e4811a2dd8c9/JosephusCircleRecovery.lean#L2813)。** 固定报三圈长，源奇数能始终留在圈内，当且仅当它的初始座号在圈内、且下一个奇数的轨道始终留在同一个圈内。对更长的奇数到奇数路径，回推时只需把圈放大到能容下这段前缀的所有奇座号。因此[是否存在有限覆盖圈](https://github.com/op15066212/josephus-collatz-bridge/blob/4a46e8f3fe7cdf11dba2924a44e1e4811a2dd8c9/JosephusCircleRecovery.lean#L2832)在这类路径上是双向不变量。若存在最小的无有限覆盖奇数起点，它的标准轨道不能降到该起点以下（偶数状态也算）；它也不能有更小的奇数前驱。结合两个可精确复核的下降公式，Lean 证明[该起点模 48 只能余 7、15、27、31、39 或 43](https://github.com/op15066212/josephus-collatz-bridge/blob/4a46e8f3fe7cdf11dba2924a44e1e4811a2dd8c9/JosephusCircleRecovery.lean#L2904)。这些是必要条件，不证明无覆盖起点存在或不存在。

**无限分支何时有自然数起点。** [充要条件](https://github.com/op15066212/josephus-collatz-bridge/blob/86078f1641fc4d8403bf9ad27de4c8b16593af35/JosephusOrbitChart.lean#L181)：存在同一个有限高度界 `B`，使得在任意大的深度都能找到一个不超过 `B` 的正整数，实现该分支的对应前缀。起点可以随深度变化，也不必逐层提交证书；但高度界必须统一。它等价于最小剩余类代表有界并且字中出现过奇步，已有[有界等价于最终稳定的定理](https://github.com/op15066212/josephus-collatz-bridge/blob/86078f1641fc4d8403bf9ad27de4c8b16593af35/ForwardSeatWords.lean#L205)。奇段有界的反例仍只排除「逐层相容即实现」，不是考拉兹反例。以上定理不假设考拉兹猜想，也不声称任意正整数最终到 1。

**最小无覆盖起点的余类必要条件。** 假设存在奇数起点没有有限覆盖圈，且它是最小这样的起点。Lean 以仿射提升证书排除 173 个模 32768 基类；每类第 24 步下降、系数 19683，且覆盖所有整数提升。[模 32768 定理](https://github.com/op15066212/josephus-collatz-bridge/blob/c9397fc6944979c9f2a11542c88e55b07f7bfe45/JosephusCircleRecovery.lean#L3218)。

后续 Lean 基类证书又排除 476 个模 65536 类（第 26 步、斜率 59049）、961 个模 262144 类（第 29 步、斜率 177147）和 2652 个模 1048576 类（第 32 步、斜率 531441）。[模 65536](https://github.com/op15066212/josephus-collatz-bridge/blob/c9397fc6944979c9f2a11542c88e55b07f7bfe45/JosephusCircleRecovery.lean#L3306) · [模 262144](https://github.com/op15066212/josephus-collatz-bridge/blob/c9397fc6944979c9f2a11542c88e55b07f7bfe45/JosephusCircleRecovery.lean#L3415) · [模 1048576](https://github.com/op15066212/josephus-collatz-bridge/blob/c9397fc6944979c9f2a11542c88e55b07f7bfe45/JosephusCircleRecovery.lean#L3594)。另一个**尚未形式化**的有界搜索观察是：在模 6291456 的 109312 个当前候选细类中找到 16090 个第 34 步下降分支，投影到 8045 个模 2097152 类；这不是定理或完整排除。所有已证明结果都只排除指定类，不对剩余起点作结论。

**错步合流也能排除候选。** 两条从奇数出发的轨道若在任意标准时刻相遇，存在有限覆盖圈这一性质在两边等价；合流点可以是偶数。取共同后缀，并把两段有限前缀都装进扩大的圈即可。比如从 3 出发第 4 步和从 5 出发第 2 步都到 8。因此最小无覆盖奇数若存在，不能与任何更小奇数合流。五步逆向前驱 `8q+3 →⋯→ 9q+4` 排除模 9 余 4；和模 48 必要条件相交后，模 144 从 18 个细类缩为 15 个，再与模 96 八类相交，模 288 只剩 20 类。[合流覆盖等价](https://github.com/op15066212/josephus-collatz-bridge/blob/main/JosephusCircleRecovery.lean#L2904) · [模 144](https://github.com/op15066212/josephus-collatz-bridge/blob/main/JosephusCircleRecovery.lean#L3019) · [模 288](https://github.com/op15066212/josephus-collatz-bridge/blob/main/JosephusCircleRecovery.lean#L3080)。这些是必要条件，不是剩余起点都已覆盖。

**更小的偶数起点也能提供覆盖证书。** 若较小起点是正偶数，先折半到更小奇数，再由合流把覆盖圈放大到容纳两段前缀。这个判据复用了已有的 `576q+207` 与 `486q+175` 的合流证书：它们分别走 9 步与 1 步，同到 `1458q+526`。因此若最小的无覆盖奇数存在，其余数不能是 `207 mod 576`。[Lean 定理](https://github.com/op15066212/josephus-collatz-bridge/blob/main/JosephusCircleRecovery.lean#L2950)。

**模 48 的合流族也已迁移。** `48q+3` 在五步后与 `18q+1` 的一步后相遇，因此最小无覆盖奇数不能落在 `3 mod 48`。这条结论与模 576 余 207 的排除共用同一个“较小正起点合流即传递覆盖”引理，证明不依赖考拉兹猜想。[Lean 定理](https://github.com/op15066212/josephus-collatz-bridge/blob/main/JosephusCircleRecovery.lean#L2950)。

**不加深模数也能排除候选。** [模 64 余 15 的精确合流](JosephusCircleRecovery.lean)把 `64q+15` 的第 9 步与 `54q+13` 的第 1 步对齐，二者都是 `162q+40`，所以最小无覆盖奇数不可能落在该类。这一类包含未被上一轮前向余类表排除的 1743；逐步复算表明它前 33 步未低于自己。逐点实验是对比，不是余类证明。

**同一检查器，四个仿射族。** [`AffineMeeting`](AffineMeeting.lean)对任意自然参数逐步核验整条奇偶词、两段标准时钟、较小正起点及精确相遇；模 48、模 576 和模 64 的旧族均能复验。新证书给出 `512q+367` 的第 14 步与 `486q+349` 的第 1 步同为 `1458q+1048`，排除最小无覆盖奇数的 `367 mod 512` 类，原模 64 引理已改用通用检查器。搜索对四份样例的边界是左钟至多 14、右钟至多 3；3951 通过旧余类筛及 33 步无首降检查，它在整个新定理中只是一个对照点。

**奇数座位模型不损失合流所需的最小联合容量。** [Lean 源码](OddMeetingCapacity.lean)：前后拼接的容量是两段最大值，回返段正次数重复不增容量。两个奇起点在标准轨道的偶状态相遇时，可沿共同轨道回查此前的奇合流，或者在两前驱不同处向前补到首个奇状态；两条新路径的联合峰值不大于原证书，但标准步数不保证同时不增。例如 `3` 与 `13` 在第 `1`、`3` 步合流到 `10`，要等各多一步才在 `5` 奇合流，联合容量不变。较小正起点若是偶数，也可换成它更小或相等的首个奇状态。一切奇种子 `n > 1` 都在某圈有较小来源合流，等价于原始考拉兹命题；这里没有证明该存在性。[独立重放](scripts/check-odd-meeting-capacity.py)。

**固定圈内，合流检查不需要猜左右时钟。** [Lean 检查器](CircleMeetingSearch.lean)用标准时钟包络界 `H(N)` 保留每个可达状态的圈内代表。给定容量，沿原轨道记录首次越界前的状态；只有奇数才消耗座位，偶数照常走。两条扫描的末值集合相交，当且仅当两个奇起点确实能在该圈内合流；也可以穷尽较小奇种子。没有为每个起点证明存在接受容量，因此这不是考拉兹的全局证明。[整数重放](scripts/check-circle-horizon-search.py)独立比对 3,250 对起点和容量下的端点集合。

**用逆图检查有界合流。** [Lean 反射式检查器](InverseClockChecker.lean)只生成一步转移的两个可能前驱并精确复核；任意给定左右时钟上的接受和拒绝均等价于精确的较小合流存在性与不存在性。直接下降等于右时钟为零。原猜想等价于每个 `n > 1` 都有某个检查器可接受的预算；检查器不提供该全局存在性。

**从单次合流提取一整个归约族。** [仿射提升判据](AffineMeeting.lean)从两个标准时钟的实际奇偶词构造两条斜率配平的轨道，使它们对每个自然参数仍精确合流。若较大侧的增益 `3^奇步数 / 2^偶步数` 不超过较小侧的增益，且原来是较小正起点、两侧时钟不同，则所有参数都保留严格的起点大小关系，可以反传覆盖。仅有合流不够：5 走 3 步到 4，3 走 5 步也到 4；较小侧若改为走 11 步，仍到 4，但配平后从参数 1 起就不再是较小起点。程序独立复算了起点不超过 50、两侧时钟不超过 12 的 6,689 个保持顺序和 193 个不保持顺序的合流。判据不保证每个起点都有这样的合流。

**固定时钟时，换步长不能补救。** 固定两个起点偏移与两侧标准时钟后，只要存在任何较小侧步长为正的保序仿射证书，上述规范提升就一定通过检查。因而 5 走 3 步、3 走 11 步的合流在这些偏移与时钟下，无论另选哪对正步长，都不能做成保序证书。两侧同时延长相同的共同尾段，增益比较也不会改变。改变两侧时钟的差值或选择别的合流，则须重新判断。

**先找最早合流，再缩小证书步长。** 给定两侧时钟之差，只需检查这对轨道在该时差下的第一次合流：后续同时延长不会改判。同一对时钟的仿射证书也可以只按实际折半次数预留因子 2，而不为奇步额外预留；两个输入步长都缩小为原来的 `1 / 2^(两侧奇步总数)`，判定保持不变。Python 复算了起点不超过 50、两侧时钟不超过 12 的 6,882 个错步合流。这减少了重复检查，不证明需要搜索的时差或起点范围有限。

**按实际奇偶词算出精确的二进制步长要求。** [Lean 判据](AffineMeeting.lean)给出一个充要条件：输入步长必须被该词所需的 2 的幂整除。折半消耗一个二进制因子；奇步乘 3 不消耗因子，但仍需要偶步长来保持整族奇偶一致。成功重放时，输出步长严格等于输入步长乘以 `3^奇步数 / 2^偶步数`。

**两次合流把有限覆盖接到更远的离散起点。** [Lean 证书](CircleScreenedFrontier.lean)验证余数 287、411、487 模 512 的三族归约，对所有自然参数均保留较小正起点与精确合流。把已验证的连续区间作为底座，再接上一到两次合流，得到区间外 1,213 个可收敛起点，其中 55 个来自两次合流，最大的为 1,225,115。Python 用标准规则逐一复算；这些只是离散起点，不把连续覆盖上界改写为 1,225,115。

**用起点大小限制归约次数，不预设标准步数。** [Lean 归约链检查器](CircleAffineChain.lean)只有重放证书、验证输入属于相应仿射族，并确认孩子在已验证区间或可继续归约，才接受。每次归约的孩子严格小于父起点，因此固定有限证书表下，若有链可达底座，用起点本身作归约次数上限就不会漏报。对上面的三族，Python 从连续区间逆推并用正向检查复算：区间外 1,222 个起点与底座连通，最少使用一、二、三次归约者分别有 1,158、59、5 个，第四层为空。Lean 验证了以前未覆盖的 9 个起点，最大为 2,068,891。三族的穷尽性只相对于这三张证书，不是全局覆盖。

**Lean 证明三族证书在任意归约深度的精确边界。** [逆向闭包与完备性](CircleAffineClosure.lean)证明：区间外一个起点被三族检查器在某个深度接受，当且仅当它在逆向生成的三层名单内。第四层为空，最大成员为 2,068,891；因此无论把归约深度调多大，只用这三族都不能再扩大底座。这不是大起点不收敛，而是这三张证书无法覆盖它们。

**同一组三族，换用百万底座。** [Lean 闭包证书](CircleAffineMillion.lean)以小于 1,048,576 的正整数为底座。区间外按归约次数逆推，四层分别有 2,082、111、10、1 项，第五层为空。Lean 证明名单与任意深度可达底座的起点完全一致，名单中的起点都到达 1。第四层唯一成员 4,428,187 也是最大成员。这不是连续覆盖到 4,428,187，也不排除其他归约证书。

**固定证书目录的通用限制。** [Lean 证明](CircleOrbitBarrier.lean)：不论有限目录多大、起步区间多长，都有任意大的奇起点连第一步归约也不满足，因此增加链深度无济于事。该结论不排除按起点生成无统一时钟上界的证书。若存在最小无覆盖正起点 `r`，其轨道命中三个模 512 余类时，命中值 `x` 必须分别满足 `512r ≤ 486x+294`（余 287）、`512r+96 ≤ 288x`（余 411）和 `512r ≤ 432x+48`（余 487）。高处命中仍未排除；这不是全局覆盖。

**最小未覆盖起点的成对逆链约束。** [Lean 证明](CircleInverseFloor.lean)：若 `r` 是最小的未被有限圈覆盖的正起点，`x` 是其任意轨道点，且 `k>0` 满足 `3^k ∣ x+1`，则 `3^k(r+1) ≤ 2^k(x+1)`。否则，从更小的正起点 `2^k((x+1)/3^k)-1` 走 `2k` 个标准步就到达 `x`，从而反传其有限圈覆盖。现有两百万验证还给出 `r ≥ 2,097,152`。没有证明候选逃逸轨道必然违反此约束。

**二次幂提升逆链。** [Lean 证明](CircleInverseFloor.lean)：在轨道点 `x` 上，若 `3^k ∣ 2^e x+1`，先逆向构造到 `2^e x` 的成对链，再经 `e` 次折半到 `x`。设 `w=(2^e x+1)/3^k`；链的正起点 `2^k w−1` 小于 `x` 当且仅当 `2^(k+e)<3^k`。若 `x` 是最小未覆盖正起点，则这样严格收缩的链不可能存在。对一般轨道点，所得下界约束的是最小未覆盖起点，不排除所有候选逃逸轨道。

**初始成对上升段不会产生新的零提升逆链归约。** [Lean 证明](CircleInverseFloor.lean)：从 `r=2^j u−1` 走 `2j` 个标准步。若终点的零提升逆链深度 `k≤j`，它只回到已访问的状态；若 `k>j`，约去这段前缀即可从 `r` 构造同一个逆链起点。因此在这段上升路径上扫描零提升逆链，不会发现新的、更小的合流起点。该结论不涉及正提升，也不涉及额外折半后的轨道。

**不能把零提升的去重规则用于正提升。** [Lean 反例族](CircleInverseFloor.lean)：对每个 `q≥0`，从 `273+4374q` 走 2 个标准步，与更小的 `255+4096q` 走 20 步，都到达 `410+6561q`。后者先走 8 次成对步，再折半 4 次。原起点是 3 的倍数，所以任何正深度提升逆链都不能直接用于原起点。这证明沿初始成对上升段扫描正提升有时确实有用，但并不证明此类扫描穷尽。

**正提升逆链在初始成对步上的搜索截止式。** [Lean 定理](CircleInverseFloor.lean)：从正奇起点 `r` 走过 `j≥1` 次成对步后，若正提升逆链能找到严格更小的合流起点，则 `j+2·3^(j−1)+1 ≤ ⌊log₂ r⌋`。例如 `r<2,097,152` 时，不必检查第三次及以后的成对步终点。证明用三幂整除约束提升次数，扣除已走的成对前缀后再比较收缩；不适用于额外折半后的轨道，也不保证存在归约。

**按起点的三次幂因子收紧正提升截止式。** [Lean 定理](CircleInverseFloor.lean)：设 `r=2^j u−1`、`j≥1`，且 `3^s∣u`。初始 `j` 次成对步之后，若深度 `k`、提升次数 `e>0` 的精确逆链给出更小起点，则 `k>j+s`、`2·3^(j+s−1)∣e`，并且 `j+2·3^(j+s−1)+1≤⌊log₂ r⌋`。例如在 `r≤2,097,151` 内，若 `3∣r+1`，第二次成对步终点的此类搜索可以跳过。这里证明的是必要条件，不保证存在归约。

**正提升次数的精确三幂筛选。** [Lean 定理](CircleInverseFloor.lean)：若 `r=2^j u−1`、`j≥1`，且 `3^s∣u`、`3^(s+1)∤u`，那么从初始第 `j` 次成对步的终点出发，能给出更小合流起点的正提升次数 `e` 必须满足 `2·3^(j+s−1)∣e`，但 `2·3^(j+s)∤e`。即使满足这些条件，仍需核对精确合流；它们不保证存在更小起点。

**固定提升只需检查最大逆链深度。** [Lean 定理](CircleInverseFloor.lean)：对 `N=2^e x+1`，令 `K=v₃(N)`。存在深度为正的精确逆链给出小于阈值 `r` 的起点，当且仅当 `K>0` 且 `2^K·(N/3^K)−1<r`。增大可整除的深度只会减小候选，因此这个检查不漏掉同一提升内的收缩；它不保证有合适的提升或轨道点。

**以二进位数限制逆链搜索高度。** [Lean 定理](CircleInverseFloor.lean)：若 `2^L≤r<2^(L+1)`，则所有满足 `w>0` 且 `2^k·w−1<r` 的整数候选中，`3^k·w` 的最大值恰是 `3^L`，由 `k=L,w=1` 实现。若轨道点 `x≥3^L`，则 `2^e·x+1>3^L` 对所有 `e≥0` 成立，可以跳过该点的逆链搜索；这不排除轨道稍后返回搜索范围。上界的等号构造不保证在固定轨道上出现。

**先精确判定对数时钟的辅助权重。** [整数预算判据](IntegerClockBudget.lean)证明既有不对称障碍所需辅助权重存在，当且仅当 `2^p * 3^s < 2^(2*q)`。对称实例从 `27/35` 推到 `188/243`：任意大的奇起点中都有一些在左右各 `⌊188 ⌊log₂ n⌋/243⌋` 步内无较小合流。有限时钟不合流，不代表不能再晚些合流。

**两侧时钟随起点增长仍可能不够。** [Lean 证明](CircleLogClock.lean)：若正整数 `u, q` 与自然数 `v, p` 满足 `3^u ≤ 2^v`、`p(u+v) < 2qu`，则存在任意大的奇起点 `n`，两侧各走至多 `⌊p⌊log₂ n⌋/q⌋` 个标准步时，没有更小的精确合流起点。例如 `u=34, v=54` 给出 `p/q=27/35`，强于此前的 `3/4`。这是时钟限制，不排除更晚合流，也不表示轨道发散。

**两侧合流时钟可以不同。** [Lean 证明](CircleLogClock.lean)：若正整数 `u,w,q` 和自然数 `v,p,s` 满足 `3^w ≤ 2^v`、`p(u+v) < 2qu`、`s(u+v) < 2qw`，则存在任意大的奇起点 `n`，源侧走至多 `⌊p⌊log₂ n⌋/q⌋` 个标准步、竞争侧走至多 `⌊s⌊log₂ n⌋/q⌋` 步时，没有更小的精确合流起点。例如两侧系数可分别为 `1` 和 `3/5`；令 `u=w`、`p=s` 恢复旧对称结论。该结果不排除更晚合流，也不表示轨道发散。

**周期字的整数否决。** [七边标签字的仿射障碍](ChainReadingWords.lean)对 `[1,2,1,1,1,1,1]` 给出差 `32768−6561=26207`，偏移 `116492` 除它余 `11664`。因此该字、任意循环移位和任意正次重复都不能闭合。一般的接受条件仍是整数回返与逐步奇偶路径的等价，不是只判同余。独立[发现与复算脚本](scripts/check-bridge-certificates.py)只扫模 64、至多 9 步，以及标签 0 到 2 的 2187 个七边词；Lean 的两个定理分别量化全部 `q`、全部旋转与正次重复。它们都不证明全局有界或排除所有非平凡周期。

周期搜索把同一原始周期字的正次重复、各循环切口归为一类。标签 0 到 2 的 2187 个七边词得到 315 个代表，唯一经逐步奇偶和整数回返复验通过的代表是 `[1]`（偶记录态 2）。[`oddWordCycleStart_normalForm_iff`](ChainReadingWords.lean)对任意已核验的旋转与正次幂分解证明闭路存在性等价；315 只是这次搜索的规模，不是全局周期上界。
复现：`lake build JosephusCircleRecovery`；`python -B verify.py`（909 项声明审计）；`python -B scripts/check-josephus-orbit-chart.py`；余类发现复算：`python -B scripts/search-least-uncovered-residues.py --selftest` 与 `python -B scripts/search-least-uncovered-residues.py`。后者是有界发现/清单对照，不替代 Lean 证明。
复现：`lake build JosephusOrbitChart`；`python -B scripts/check-josephus-orbit-chart.py`。

**[逆层的前两大起点可以直接读出](https://github.com/op15066212/josephus-collatz-bridge/blob/f8ae0524b27fca07deac91fe40f7cac6a31a6e0d/JosephusOrbitChart.lean#L376)。** 固定正整数终点 `y` 和加速深度 `n`，考察恰走 `n` 步到 `y` 的所有起点（不要求首次到达）。最大值是 `M=2^n·y`，由全折半路径实现；[其余起点都严格小于 `M/3`](https://github.com/op15066212/josephus-collatz-bridge/blob/f8ae0524b27fca07deac91fe40f7cac6a31a6e0d/JosephusOrbitChart.lean#L252)。[若 `3 | y`，每一层只有最大项](https://github.com/op15066212/josephus-collatz-bridge/blob/f8ae0524b27fca07deac91fe40f7cac6a31a6e0d/JosephusOrbitChart.lean#L302)；若 `3 ∤ y` 且 `n ≥ 2`，第二大值恰为 `⌊M/3⌋`。证明把末端的 `n−2` 步选为折半，再依剩余类构造前两步，达到上界。例如终点 5 的第二逆层是 `{6,20}`。

[逆层可在任意指定深度处分成互不重叠的部分](https://github.com/op15066212/josephus-collatz-bridge/blob/f8ae0524b27fca07deac91fe40f7cac6a31a6e0d/JosephusOrbitChart.lean#L405)：每个起点的中间状态唯一。不同历史后来相遇，不会让同一起点在同一分层中被重复计数。以上结果均不假设考拉兹猜想；独立脚本逐轨道核对了 864 个逆层。

**[固定奇偶步数的逆层按剩余类平移](https://github.com/op15066212/josephus-collatz-bridge/blob/b6c5f0c0a5fd15f22c59e1b5c507e84a443aef2a/JosephusOrbitChart.lean#L470)。** 固定奇步数 `o` 与偶步数 `s`。将正整数终点从 `y` 换成 `y + 3^o·k`，整个逆层的起点恰好各加 `2^(o+s)·k`；反向减去同一个量，不会漏掉额外的小起点。因此，给定步型计数，逆层可由终点模 `3^o` 的正代表生成，起点个数和相对次序不变。不过只看模 3 不够：5 与 8 同余模 3，5 没有两步均奇的前驱，8 有 `3→5→8`。这对固定 `o,s` 有效，不把任意步数的覆盖化成有限检验。独立脚本交叉检查 3,456 次平移。 [座号坐标中的双射](https://github.com/op15066212/josephus-collatz-bridge/blob/b6c5f0c0a5fd15f22c59e1b5c507e84a443aef2a/JosephusOrbitChart.lean#L490) · [模 3 不足的反例](https://github.com/op15066212/josephus-collatz-bridge/blob/b6c5f0c0a5fd15f22c59e1b5c507e84a443aef2a/JosephusOrbitChart.lean#L511)。

**[全奇逆层给出最小统一周期](https://github.com/op15066212/josephus-collatz-bridge/blob/349099201a491968a86ad4197c845eb868e73ad5/JosephusOrbitChart.lean#L587)。** 固定 `q` 步且每步均奇。终点 `y` [恰有一个前驱](https://github.com/op15066212/josephus-collatz-bridge/blob/349099201a491968a86ad4197c845eb868e73ad5/JosephusOrbitChart.lean#L555)当且仅当 `3^q | y+1`；否则没有。写作 `y=3^q·v−1` 时，唯一起点为 `2^q·v−1`，在[座号坐标中也唯一](https://github.com/op15066212/josephus-collatz-bridge/blob/349099201a491968a86ad4197c845eb868e73ad5/JosephusOrbitChart.lean#L606)。任一保持所有正终点的逆层非空性的平移 `p` 必是 `3^q` 的倍数。取 `q≥1`、`y=3^q−1` 即可排除每个 `0<p<3^q`；这说明上条定理中的模数不能在包括全奇路径的整个族上一律缩小，不主张每个含偶步的子层都具有相同最小周期。脚本独立核对 19,680 个终点、9,832 个更小平移。

**[混合轨道分解为同一块号与两个有界余数](https://github.com/op15066212/josephus-collatz-bridge/blob/aa7d147c4d79f21d0f6f6db9334caefff3a38bd4/JosephusOrbitChart.lean#L663)。** 固定 `o` 次奇步和 `s` 次偶步，把起点写成 `x=2^(o+s)·k+a`，终点写成 `y=3^o·l+b`，余数分别小于对应块宽。存在这条轨道当且仅当 `k=l` 且从 `a` 到 `b` 有同样奇偶步数的轨道。[座号坐标读出](https://github.com/op15066212/josephus-collatz-bridge/blob/aa7d147c4d79f21d0f6f6db9334caefff3a38bd4/JosephusOrbitChart.lean#L682)保留这一分解；原起点为正的轨道仍可能有零余数，例如 `2→1` 的代表是 `0→0`。

[同一余数对何时下降](https://github.com/op15066212/josephus-collatz-bridge/blob/aa7d147c4d79f21d0f6f6db9334caefff3a38bd4/JosephusOrbitChart.lean#L690)只看 `b−a < (2^(o+s)−3^o)·k`（按整数比较）。例如 `1→2` 是三个奇步、两个偶步的五步读出，本身不下降；同一代表在块号 1 的读出是 `33→29`，已经下降。独立脚本核对 57,344 条轨道的块号、余数轨道及下降判据。这给出固定步数的精确判据，不保证每条轨道最终出现下降。

**[有界代表的规范拼接](https://github.com/op15066212/josephus-collatz-bridge/blob/5b71b14d45594684cf4134b45dce79c8f25b9619/JosephusOrbitChart.lean#L746)。** 前段终点余数记为 `b`，奇步数为 `o₁`；后段起点余数为 `c`，总步数为 `n₂`。在 `0 ≤ t < 2^n₂` 中，恰有一个[对齐数字](https://github.com/op15066212/josephus-collatz-bridge/blob/5b71b14d45594684cf4134b45dce79c8f25b9619/JosephusOrbitChart.lean#L714)使 `b+3^o₁·t` 模 `2^n₂` 的余数为 `c`。前段用 `t` 平移，后段用 `⌊(b+3^o₁·t)/2^n₂⌋` 平移。两段此时确实相遇，拼接后仍是总步数对应的有界代表，无须重新跑完整轨道。例如，前段 `1→2` 与后段的两次偶步代表 `0→0→0` 不能直接拼接：唯一对齐数字是 2，得到 `5→8→4→2`。脚本穷举核对了两段各至多五步的全部 3,969 对代表。

**[规范拼接不依赖括号](https://github.com/op15066212/josephus-collatz-bridge/blob/78f5e38a7713b6d21be4680e44a42258a5eb76a6/JosephusOrbitChart.lean#L834)。** 对三段有界代表，记先拼前两段的对齐数字为 `t₁₂`，再拼第三段的数字为 `tL`；先拼后两段时，第一段与拼好尾段对齐所用的数字为 `tR`。若中段长 `n₂`，则[进位等式](https://github.com/op15066212/josephus-collatz-bridge/blob/78f5e38a7713b6d21be4680e44a42258a5eb76a6/JosephusOrbitChart.lean#L779)是 `tR=t₁₂+2^n₂·tL`。所以两种括号恢复出同一个起点；轨道的确定性保证终点也相同。脚本对三段各至多四步的全部 29,791 组三元组核对进位、两种括号的结果及直接逐步读出。定理适用于有限路径，不声明无限拼接必有自然数起点。

**[正整数回返化为有限代表的整除判据](https://github.com/op15066212/josephus-collatz-bridge/blob/8aa53e9f340bbc9604c03b63c8cfdef3a85bb262/JosephusOrbitChart.lean#L914)。** 给定代表轨道 `a→b`，有 `o` 次奇步、`s` 次偶步，写 `A=2^(o+s)`、`B=3^o`、`a<A`。非空回返[必满足 `A>B`](https://github.com/op15066212/josephus-collatz-bridge/blob/8aa53e9f340bbc9604c03b63c8cfdef3a85bb262/JosephusOrbitChart.lean#L881)。在固定起点余数 `a` 的所有高度中，有正整数在这段步数后回到自身，当且仅当 `b>0`、`b≥a` 且 `A−B | b−a`。若有，唯一解为 `a+A·((b−a)/(A−B))`；[座号坐标保留该唯一性](https://github.com/op15066212/josephus-collatz-bridge/blob/8aa53e9f340bbc9604c03b63c8cfdef3a85bb262/JosephusOrbitChart.lean#L959)。这检查的是回返，不要求该步数是最小周期。脚本遍历了 1 至 12 步共 8,190 个代表：奇数步无正回返，偶数步只得到 `1↔2`；另与起点 1 至 4,096 的直接迭代对照。有限步数结果不能排除更长周期或不回返的轨道。

**[有限扫描完整决定固定步数的正回返](https://github.com/op15066212/josephus-collatz-bridge/blob/c279502aa70234ed661a135975d7187e3682c89a/JosephusOrbitChart.lean#L1105)。** 可执行的 `radixReturnScan n` 只扫 `2^n` 个标准起点余数。Lean 证明对每个正步数 `n`，返回列表恰好包含全部满足 `T^n(x)=x` 的正整数 `x`，没有高度上限。随后[用 Lean 内核直接核出 1 至 12 步的完整列表](https://github.com/op15066212/josephus-collatz-bridge/blob/c279502aa70234ed661a135975d7187e3682c89a/JosephusOrbitChart.lean#L1120)：奇数步为空，偶数步只有 1 和 2。这里检查的是恰好走指定步数后回返，不主张偶数步都是最小周期，也不排除更长周期或不回返的路径。

**完整圆环现已可重放。** [Lean 模型](ChainReadingCollatz.lean#L2919)以表头记录续报位置，逐次删除并旋转余表，直到只剩赢家。首圈公式给出一般报数下的淘汰序列和续报位置；报三四人圈与五人圈的赢家分别是 1 和 4。全程淘汰模型不等于全程考拉兹对应。

**后来各圈也能用排名表表示。** 首圈后将原座号压缩到幸存排名，先把未报的尾段移到表头，才保留续报位置。在这个缩小的圆环上算任意步，把排名映回原座号，整份后续淘汰史和剩余顺序都不变。报三时圈长 4 和 7 回绕余数相同，也同先淘汰 2 号，但下一步分别淘汰 4 和 7；只记余数不能替代这张排名表。

**一个实际圆环还能读出多个考拉兹时刻。** 18 人报三，固定看第五个幸存排名，原座号经过零、一、二圈依次为 5、7、10；各减 2 得到 3、5、8，正是标准轨道从 3 出发的第 0、2、4 步。Lean 证明这一读法对可连续整除 3 的圈长与全奇前缀成立；缺少这两个条件不能直接套用。

**单圈内的自适应名次给出精确轨道读出。** [单步关系](https://github.com/op15066212/josephus-collatz-bridge/blob/20845af2d42911aca17b41e7c95b088f437fc633/ChainReadingCollatz.lean#L3184)：`threeSweepDecode (JosephusW.jnext n)=Tc n`，时钟 `1+n%2` 正好记录一次加速步耗用 1 或 2 个标准 Collatz 步。[实际单圈定理](https://github.com/op15066212/josephus-collatz-bridge/blob/20845af2d42911aca17b41e7c95b088f437fc633/ChainReadingCollatz.lean#L3260)进一步说明：对任意起点 x、期限 K，每个 j<K 都在同一个 `3^K(x+2)` 人报三圆环上，以动态名次 `TcIter j x+1` 找到幸存座位；反解后的值为第 j+1 个加速状态，时钟由当前态奇偶给出。因此这不是把每条边放进不同圆环，而是“每个有限期限一只圆环、期限内名次随轨道变化”。一个精确算例 [circleRun_135_reads_mixed_prefix](https://github.com/op15066212/josephus-collatz-bridge/blob/20845af2d42911aca17b41e7c95b088f437fc633/ChainReadingCollatz.lean#L3305)在 45、75、85 次淘汰后给出幸存名次 5、7、10（座号 7、14、29），解码为 5→8→4，时钟 2、2、1。期限 K 仍改变圆环，不导出固定有限圆环的无限运行或收敛证明。

**把不同期限的圆环接起来。** 在任何共有圈次，小圆环的全部原座号保持顺序，恰是大圆环幸存名单的前缀。每次读出的座号可恢复一个完整的标准时间块，奇步后还没折半的偶数也不再丢失。从 3 出发前三块是 `[10,5]`、`[16,8]`、`[4]`。每个正标准时刻可在所有足够大的对齐圆环中按同一圈次和块内位置读出；收敛和非对齐回绕仍需另证。

**从整除推进到一种真实回绕。** 若初始人数为 `3^K·b+r`（`r=0,1,2`），前 K 圈的尾长恒为 r。把读数原点从 2 改为 `3r+2`，仍能读取每个标准时刻。190 人、起点 3 的非对齐例沿同一实际圆环读出 `[10,5]、[16,8]、[4]`。尾长随圈次变化及无限收敛仍未处理。

**进一步允许尾长任意变化。** 初始人数为 `3^K·b+a` 时，让 `a` 单独按 `a−⌊a/3⌋` 缩减，用每圈的剩余 `aⱼ` 决定读数原点 `3aⱼ+2`。任何有限尾长序列都能这样实现；足量的对齐部分保证名次存在。59 人的尾长为 2、1、0，仍能读出完整步块；32 人虽有同样尾长，读到第二圈便越界。结果不等于考拉兹收敛。

**精确回答“至少需要多少座”。** 同一尾长词唯一确定圈长模 `3^K` 的剩余类；各圈所需容量的最大值恰是成功读完整段的阈值。对所有尾长词统一预留容量时，只需看最大余数对应的尾长 `2,0,…,0`。结论区分有限圈的容量和考拉兹轨道的状态上界。

**极限图已识别，动力学难题仍在。** 对固定层扩大真实圆环容量，其逆边逐步增加，最终恰好得到加速考拉兹映射的标准逆图。这解释有限截断为什么不改变可能的代数前驱；但无限路径是否存在不等于在某个单一有限圆环里走下去。

**有限图统一嵌入。** 同一对齐/回绕圆环容量能够同时容纳任意有限表中所有符合加速转移律的边；反过来，圆环读出的边没有额外动力学。容量增大保持旧边，因而不止单个前驱边，任意有限边图都可在一个物理圆环中实现。

**这条容量渐近量对所有 Collatz 轨道都有限。** [精确判据](https://github.com/op15066212/josephus-collatz-bridge/blob/2ae9e5ea90861f36c0304ac16d1b0b1321553c4a/ChainReadingCollatz.lean#L4534)给出容量 profile 与 `O(2^j)` 轨道增长的充要对应；但 accelerated `Tc` 每步至多翻倍，因此[每个起点都自动有统一 bulk 上界](ChainReadingCollatz.lean#L5690)。这不推出轨道有界。

一只具体圆环演算：期限 2、余数 5 的两条合法边分别需 bulk 3 和 bulk 4，故同一圆环的最小 bulk 是 4，即 41 人。降到 32 人便无法读取第二条边。

**一张边表的容量下界。** 固定期限和尾长，逐条转移的所需 bulk 由整除式精确计算；整张图取最大值就是最小共同容量。不存在“每条边分别能读，但合起来无共同大小”的问题。

**别把圆环随期限变大当成排除循环。** 若轨道前缀在 (M) 内，且 (M+2≤2^K)，长度 (3^K) 的真实圆环已能读出 K 轮。对于一个假想有界周期，这对任意足够大 K 都成立；圆环人数随 K 增长，所以它不提供固定有限装置上的无限循环，也不证明周期真实存在。

**全局有界轨道的渐近有限模型。** 若假设存在统一状态上界 M，K≥M+1 后可用 bulk 1 的 (3^K) 人圆环读完前 K 轮。圈长依旧随 K 增长；这精确区分“每个有限前缀都能读”与“固定圆环可无限运行”。

**逆图的物理容量截断。** 约瑟夫回绕坐标下，逆加速映射只有通常的偶支和条件性奇支；当前圈的排名容量决定哪些边真实出现。六人圆只容纳一个前驱，九人圆两个都容纳。这不证明任意长逆路径必有或必无。

[折半图内十六边闭路排除（#8）](https://github.com/op15066212/josephus-collatz-bridge/blob/9cf9e0e135797f9e677346def610ca21bc661867/ChainReadingCollatz.lean#L2363)是另一个已证结果，不另计主题。它按折半边计时，不等于标准步数的周期下界，也不排除更长周期或逃逸。

## 从记录回到实际轨道

- **重置能说明什么？** [短禁块](docs/ResetBlocks.md) · [到 1 的精确时限](docs/ResetHorizon.md) · [重置字频率](docs/ResetFrequencies.md) · [所有起点的字数](docs/ResetLanguage.md) · [同钟来路与最多奇轮](docs/SyncClass.md) · [平窗中的奇轮数](docs/JointEnvelope.md)
- **什么时候整段越界？** [纯折半](docs/PurePrefix.md) · [补前缀](docs/ResetCover.md) · [原起点门槛与全部补法](docs/SplitProfile.md) · [逆取样树](docs/InverseCover.md) · [同终点最小值](docs/LayerMinimum.md)
- **队尾赢家和队首赢家怎样互换？** [奇段桥与完整反查](docs/LayerMinimum.md)把 n 人的队尾获胜，转成从 2n+1 取样后队首获胜；由此提高越界检验的必要时限下界，并限制重复命中。
- **能否排除最小反例？** [较小来源的密度](docs/AncestorDensity.md) · [按完整账本分组](docs/LedgerResolution.md) · [旋转间隙与还原比例](docs/GapProfile.md) · [最低误判率](docs/LedgerRisk.md) · [四点组的差异](docs/FourPointRisk.md)
- **倍率与实际首降何时失配？** [奇段筛选](docs/CrossingCone.md) · [有限高度带](docs/CrossingBands.md) · [末点加权](docs/CrossingPressure.md)
- **假设闭路存在**：[计数分列](docs/CycleColumns.md) · [重置与高度错位](docs/CycleShifts.md) · [谷底密度](docs/ValleyDensity.md) · [纪录分段](docs/RecordPressure.md) · [双对数条件](docs/TwoLogBridge.md)

## 如何判断证据够不够？

看定理写明的起点、步数和假设。有限枚举能检验指定范围，也能找反例。带假设的定理只能在假设成立时使用。方法是否首创还需另查文献。复现命令和自动核验范围见[首页](README.md#复现与限制)。

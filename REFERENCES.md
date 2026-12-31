# 参考资料与核验范围

[文档 D00007](https://op15066212.github.io/josephus-collatz-bridge/documents.html#D00007) · [公开文档索引](https://op15066212.github.io/josephus-collatz-bridge/documents.html)

本仓用约瑟夫指标研究考拉兹轨道。这里列出部分数学背景，不主张经典工具、旋转恒等式或本仓定理为首创，也没有穷尽检索优先权。

## 数学背景

- 奥德利兹科与威尔夫（1991），《函数迭代与约瑟夫问题》。[递推](OW.lean)与[获胜位置](JOW.lean)使用从零开始的编号。
- 伯姆与松塔基（1978）研究了考拉兹周期方程。[整数迭代公式](CollatzIterate.lean)注明了相关的 [SamuelSchlesinger 形式化工作](https://github.com/SamuelSchlesinger/collatz-conjecture)。本仓核心证明自行给出。
- [最小反例思路](https://github.com/EuclidProofs/collatz-lean4)：[本地模块](LeastCounterexample.lean)仅提供路径汇合论证所需的初等事实，没有从该项目导入收敛结果。
- 源码注释涉及的 3/2 递推与加速映射背景：[整数数列 A061419](https://oeis.org/A061419)、预印本 [2609.19007](https://arxiv.org/abs/2609.19007)、[2502.00948](https://arxiv.org/abs/2502.00948)、[2605.13886](https://arxiv.org/abs/2605.13886)。这些文献不构成额外的 Lean 假设。
- 莫尔斯与赫德伦德（1940），《符号动力学之二：斯图姆轨道》。有限窗口内的复杂度不足以推出整条序列是斯图姆词。
- 陶哲轩，[几乎所有考拉兹轨道都达到几乎有界的值](https://arxiv.org/abs/1909.03562)。该文使用对数密度，与本仓结论的量词不同。

## 条件性结果

[OpenAI 数学项目第 382 组](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md)启发了周期域和对数接口。本仓没有导入或认证那些上游结果。请查看[周期桥](PeriodBridge.lean)与[轨道证明](OrbitMass.lean)中 `reset_sharp_via_field`、`height_of_sharp`、`height_of_log_gap` 的显式假设。`avoiding_complexity_46407` 还需要单独提供有限收敛结论。

## 如何核验

从[核验入口](Audit.lean)开始。导入文件含辅助引理、例子和研究笔记。说明与形式陈述有差异时，以 Lean 声明中的全部前提和量词为准。复现不需要私人研究记录或其他外部证明库。[数学库 Mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf)由 Lake 单独获取。

## 总榜逐项对照的原文与计量单位

[按主题查对照](docs/ResearchRegister.md)。下表只列已定位的范围。摘要、综述和预印本均保留其证据边界。

- **J** [Halbeisen 与 Hungerbühler，The Josephus Problem，1997，第 303 页及报三公式](https://jtnb.centre-mersenne.org/item/JTNB_1997__9_2_303_0.pdf)。已给出步长 2、3 的 Josephus 数公式。跨到另一动力系统时，须另验时钟与映射。
- **P** [Rozier 与 Terracol，Paradoxical behavior in Collatz sequences，§1–2](https://arxiv.org/pdf/2502.00948)。加速步的奇偶向量、仿射余项及首降后的反常片段。比较标准时钟时要还原折半。
- **B** [Beale，Three is a Magic Number，预印本摘要与同步预算](https://arxiv.org/pdf/2612.31375)。首次同步合流且双方奇偶步计数相同。乘数 3 的最小纯折半预算允许任意正奇步数。
- **H** [Hercher，arXiv:2201.00406，摘要及 §1](https://arxiv.org/pdf/2201.00406)。周期下界的 m 按局部极小点计。它不同于标准时钟、记录数或指定退出次数。
- **T** [Tao，Almost all orbits，定理 1.3](https://arxiv.org/pdf/1909.03562)。任意趋于无穷的界，对对数密度意义下几乎所有起点约束轨道最小值。未给出每个起点的统一轨道高度。
- **K** [Krasikov 与 Lagarias，Bounds for the 3x+1 Problem，摘要](https://arxiv.org/pdf/math/0205002)。固定不被 3 整除的目标，在足够大截断下给出前驱数量下界，非短区间自身高度限制。
- **S** [Le、Pavlov 与 Schlortt，On subshifts with low maximal pattern complexity，导言](https://arxiv.org/pdf/2508.13420)。区分连续子字复杂度和任意位置的模式复杂度。这里只核背景，未核定具体重置定理的优先权。
- **L** [Lagarias，The 3x+1 Problem: An Overview，§1](https://arxiv.org/pdf/2111.02635)。标准迭代与问题定义。综述仅作背景定位，不能独立认证首创。
- **V** [Barina，Improved verification limit，2025，摘要](https://doi.org/10.1007/s11227-025-07337-0)。报道计算验证至 2^71。较小范围的 Lean 证书须与扩大数学范围分开。

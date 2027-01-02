# 主题 8：非平凡周期的分类排除

[文档 D00094](https://op15066212.github.io/josephus-collatz-bridge/documents.html#D00094) · [公开文档索引](https://op15066212.github.io/josephus-collatz-bridge/documents.html)

[主题文章目录](topic-index.md) · [返回成果总榜](../../index.html#topic-8) · [站内阅读 D00094](../../index.html#D00094)

## 主题介绍

本页链接的公开闭字证书把非平凡周期的下界推到 14,543 个标准步。这里只列可从公开证明复核的界。

短圈可以分开排除。新证用沿途高度与标签总和排除了十六条折半边以内的非平凡闭路；折半边数不是上面所用的标准步数。

**相关名称：** 短循环排除 · 短周期排除。

## 主题下的成果

### 1. 主题主结论

**登记状态：** 数学成果候选。

**结论与适用范围：** 有限长度及若干不限长度的特定闭字；部分证据用文献定理。

**在原目标中的作用：** 排非平凡周期。

**原文及证明入口：**

- [任意长度的短块＋一至四次退出排环](../../docs/ShortExitCycle.md)
- [CycleMod3.lean](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/CycleMod3.lean)
- [CycleMinimal.lean](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/CycleMinimal.lean)
- [十六边排除 · 标准公理核验](https://github.com/op15066212/josephus-collatz-bridge/blob/044e775f1ac4a4265d5224b4c346f810af7b5029/ChainReadingCollatz.lean#L2363)

### 2. 实际闭周期的步数比例界 · `M08-DENSITY-01`

**登记状态：**定理。

按真实奇偶步计数得到闭合非平凡周期的幂次与密度区间；不是排尽所有周期。

**证据与范围：** [CycleActualCounts](../../CycleActualCounts.lean)、[规范字的密度窗口](../../CycleWordActualWindow.lean)


### 3. 比例界不能替代闭合检查 · `M08-DENSITY-02`

**登记状态：**反例。

密度必要条件本身容许任意长候选非平凡字；反例不是实际 Collatz 周期。

**证据与范围：** [density_bound_alone_has_unbounded_nontrivial_words](../../CycleWordActualWindow.lean)


### 4. 一次直接出口的闭字 · `M08-SHORTEXIT-01`

**登记状态：**纸笔证明＋精确整数核对。

排除任意多个五步短块后仅接一次奇步和连续折半便闭合的非平凡周期；不排除其他返回字。

**证据与范围：** [ShortExitCycle.md](../ShortExitCycle.md)；Lean 核验闭路等式，解析上界引用 Matveev，整段未在 Lean 形式化；优先权未核。


### 5. 两次直接出口的闭字 · `M08-SHORTEXIT-02`

**登记状态：**纸笔证明＋精确整数核对。

排除恰有两次直接折半退出（短段长度与折半数可不同）的非平凡闭字，也排除固定轨道最终反复读到这种闭字；不排除其他返回形状。

**证据与范围：** [ShortExitCycle 第 5 节](../ShortExitCycle.md#5-同一坐标再排除恰有两次直接退出的闭字)：Matveev 与同一有理区间，8 个总时钟、21 个拆分；未在 Lean 形式化，优先权未核。


### 6. 三、四次直接出口的闭字 · `M08-SHORTEXIT-03`

**登记状态：**纸笔证明＋精确整数核对。

任意固定直接出口数有显式有限归约；三、四次直接出口的非平凡闭字全部排除。

**证据与范围：** [一般出口数和三、四次排除](../ShortExitCycle.md#6-任意固定出口数有限搜索归约三次与四次的完整排除)：24/47 个总时钟，830/44308 个拆分；整体未在 Lean 形式化，文献优先权未核。

### 7. 非平凡闭字的标准步下界 · `M08-CLOCK-01`

有正整数起点且含非 1 标签的非平凡闭字至少用 14,543 个标准步。较短时钟检查器全部拒绝。此为仓内证书，不能与局部极小点个数直接比较。

**证据与范围：** [`nontrivial_word_standard_clock_ge_14543`](../../CircleScreenedDouble.lean#L103)。形式化核验。

**外部计算与标准步换算。** [Hercher 推论 29](https://arxiv.org/pdf/2201.00406#page=20) 要求已核验到 3·2^69。[Bařina 2025](https://doi.org/10.1007/s11227-025-07337-0) 报告核验至 2^71，覆盖该门槛。依赖这两项外部结果，非平凡正周期的奇数项数 K>137500000000。若 H 是标准步中全部除二次数，沿周期连乘得 2^H>3^K。因 3^12>2^19，标准长度 H+K>31K/12，故至少 355208333334 步。这是保守换算。本仓没有重做外部大规模计算，上述独立 Lean 证书仍只主张自身范围。

## 仍未解决

**主要缺口：** 未排除其他闭字或无界轨道。

更长的圈还没排除，也可能一直走下去不绕圈。

[完整登记与排序依据](../ResearchRegister.md)；主题编号固定，榜单名次和证据状态可随复核更新。

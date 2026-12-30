# 主题 31：错步汇合后的任意大首次下降时间差

[文档 D00117](https://op15066212.github.io/josephus-collatz-bridge/documents.html#D00117) · [公开文档索引](https://op15066212.github.io/josephus-collatz-bridge/documents.html)

[主题文章目录](topic-index.md) · [返回成果总榜](../../index.html#topic-31) · [站内阅读 D00117](../../index.html#D00117)

## 主题介绍

构造两条时钟错开一步的整数轨道，在首次下降前汇合；两边有限首降时刻之差可大于任意给定 N。

把“两步相连的起点”推广为一步错位；新增 Lean 定理还证明两个有限前缀里唯一的交点是第 6 步与第 7 步。

**相关名称：** 错步汇合 · 无界首降时差。

## 主题下的成果

### 1. 主题主结论

**登记状态：** 数学成果候选。

**结论与适用范围：** 选定合流族，时差任意大。

**在原目标中的作用：** 构造合流首降时差。

**原文及证明入口：**

- [D00053 · OffsetMerge.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/OffsetMerge.md)
- [OffsetMerge.lean](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/OffsetMerge.lean)

## 仍未解决

**主要缺口：** 不判定任意给定起点的首次下降。

4 条 Lean 定理仅标准公理，513 组逐前缀交点、2048 组轨道和 134 组大参数构造复算。只给出一族无界时差，不分类所有差值、不证明全体轨道下降。文献首创性未核。

[完整登记与排序依据](../ResearchRegister.md)；主题编号固定，榜单名次和证据状态可随复核更新。

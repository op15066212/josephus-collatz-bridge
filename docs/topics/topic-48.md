# 主题 48：连续离开约瑟夫层，怎样保证净下降？

[文档 D00134](https://op15066212.github.io/josephus-collatz-bridge/documents.html#D00134) · [公开文档索引](https://op15066212.github.io/josephus-collatz-bridge/documents.html)

[主题文章目录](topic-index.md) · [返回成果总榜](../../index.html#topic-48) · [站内阅读 D00134](../../index.html#D00134)

## 主题介绍

固定原来的一批起点，跟踪每次单独折半后指标是否改变。不把到达下一层的数重新当作均匀样本。

在给定的起点高度和样本规模下，可同时控制离层次数与净下降幅度，并给出例外比例上界。

**相关名称：** 多次离层 · 净下降。

## 主题下的成果

### 1. 主题主结论

**登记状态：** 数学成果候选。

**结论与适用范围：** 实际跨层段满足确定性判据；比例估计另有条件。

**在原目标中的作用：** 跨层净下降。

**原文及证明入口：**

- [D00051 · MultiExit.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/MultiExit.md)
- [D00039 · LayerCount.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/LayerCount.md)
- [D00040 · LayerExit.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/LayerExit.md)
- [MultiExit.lean](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/MultiExit.lean)

## 仍未解决

**主要缺口：** 不保证每个固定起点有合格段。

确定性下降判据有 Lean 证明；例外比例仍是纸笔推导，不能把大多数起点的结论推广到每个起点。

[完整登记与排序依据](../ResearchRegister.md)；主题编号固定，榜单名次和证据状态可随复核更新。

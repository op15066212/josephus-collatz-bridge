# 主题 40：有多少数能从更小的起点到达？

[文档 D00126](https://op15066212.github.io/josephus-collatz-bridge/documents.html#D00126) · [公开文档索引](https://op15066212.github.io/josephus-collatz-bridge/documents.html)

[主题文章目录](topic-index.md) · [返回成果总榜](../../index.html#topic-40) · [站内阅读 D00126](../../index.html#D00126)

## 主题介绍

对正整数按奇轮和折半追踪，存在严格较小来源的目标占比趋于一个介于 46.69% 和 46.95% 之间的常数。

最小反例不能有这样的来源。即使筛选窗口不断增长，只要剩余二进制位数趋于无穷，未降者中的占比仍趋于同一常数。

**相关名称：** 较小来源密度 · 较小起点到达。

## 主题下的成果

### 1. 主题主结论

**登记状态：** 数学成果候选。

**结论与适用范围：** 较小来源的计数与筛选；有限域有证据。

**在原目标中的作用：** 最小反例的较小前驱。

**原文及证明入口：**

- [D00010 · AncestorDensity.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/AncestorDensity.md)
- [ancestor_density.py](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/scripts/ancestor_density.py)
- [test_ancestor_density.py](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/test_ancestor_density.py)

### 2. 全奇逆层的统一周期 · `M40-LAYER-01`

固定 q。对所有正终点 y，同时保持 Walk x q 0 y 的起点存在性不变的非负平移恰为 3^q 的倍数。全奇层不能替代混合层。

**证据与范围：** [`all_odd_inverse_layer_period_iff`](../../JosephusOrbitChart.lean#L594)。新意待核。

## 仍未解决

**主要缺口：** 不能证明每条未知轨道有更小来源。

推导和整数证书没有覆盖每个具体目标。没有较小来源，不等于不会到达 1。

[完整登记与排序依据](../ResearchRegister.md)；主题编号固定，榜单名次和证据状态可随复核更新。

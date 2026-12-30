# 主题 41：把所有起点的问题归约到一列有限越界集

[文档 D00127](https://op15066212.github.io/josephus-collatz-bridge/documents.html#D00127) · [公开文档索引](https://op15066212.github.io/josephus-collatz-bridge/documents.html)

[主题文章目录](topic-index.md) · [返回成果总榜](../../index.html#topic-41) · [站内阅读 D00127](../../index.html#D00127)

## 主题介绍

在奇起点前补折半段，把它放进报三检验集。再看前几轮没有越界的起点，分别从全体和高处报三偶根抽样，按连通分量计数。

两种主分量占比沿同一列高度同时趋近各自上限（约 59.30% 和 73.82%），或都不趋近。另有条件性检验：两边各抽一个点，不必标出 1，只看它们能否在框内连通。

**相关名称：** 越界集覆盖 · 稀疏换位定理 · 原起点越界门槛 · 全部补法 · 奇段桥 · 逆树覆盖 · 首尾获胜等价。

## 主题下的成果

### 1. 主题主结论

**登记状态：** 归约／待全域。

**结论与适用范围：** 部分极限条件及外部典型轨道、密度前提未闭合。

**在原目标中的作用：** 全域目标归约为有限集序列。

**原文及证明入口：**

- [D00063 · ResetCover.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/ResetCover.md)
- [D00037 · InverseCover.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/InverseCover.md)
- [D00042 · 奇段桥与必要时限](https://github.com/op15066212/josephus-collatz-bridge/blob/main/docs/LayerMinimum.md)
- [D00059 · PurePrefix.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/PurePrefix.md)
- [D00072 · 原起点与全部补法](https://github.com/op15066212/josephus-collatz-bridge/blob/main/docs/SplitProfile.md)

## 仍未解决

**主要缺口：** 未证所需子序列或全域覆盖。

尚未证明存在达到上限的序列。两张分量表接近不代表两点连通概率趋于 1。两点检验依赖外部定时低点、典型轨道和前驱密度结论，未在本仓独立复核。

[完整登记与排序依据](../ResearchRegister.md)；主题编号固定，榜单名次和证据状态可随复核更新。

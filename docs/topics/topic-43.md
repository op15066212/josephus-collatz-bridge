# 主题 43：什么时候只用倍率就能判断首次下降？

[文档 D00129](https://op15066212.github.io/josephus-collatz-bridge/documents.html#D00129) · [公开文档索引](https://op15066212.github.io/josephus-collatz-bridge/documents.html)

[主题文章目录](topic-index.md) · [返回成果总榜](../../index.html#topic-43) · [站内阅读 D00129](../../index.html#D00129)

## 主题介绍

把每种奇偶走法的加一误差单独计入，得到任意长度的计数修正，并核对倍率首次低于 1 与真实下降是否一致。

对所有大于 1 的起点，5754 个加速步内的判定已有 Lean 证明；计算辅助核验另推进到 75234 轮。

**相关名称：** 停时倍率修正 · Terras 系数停时 · 首次倍率下穿。

## 主题下的成果

### 1. 主题主结论

**登记状态：** 数学成果候选。

**结论与适用范围：** 轨道前缀达到指定倍率及修正条件时。

**在原目标中的作用：** 实际首降门槛。

**原文及证明入口：**

- [D00033 · FullHorizon.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/FullHorizon.md)
- [D00013 · BlockCorrection.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/BlockCorrection.md)
- [D00020 · CrossingTree.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/CrossingTree.md)
- [MultiExit.lean](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/MultiExit.lean)
- [D00018 · CrossingCone.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/CrossingCone.md)
- [D00017 · CrossingBands.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/CrossingBands.md)
- [D00019 · CrossingPressure.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/CrossingPressure.md)
- [D00011 · AnyLength.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/AnyLength.md)
- [D00057 · PrefixPath.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/PrefixPath.md)
- [D00070 · SlopePath.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/SlopePath.md)

## 仍未解决

**主要缺口：** 未证每条实际轨道会越过该门槛。

两个范围的证据等级不同。这不是说每个起点都在 75234 轮内下降，也不是无限时域的证明。

[完整登记与排序依据](../ResearchRegister.md)；主题编号固定，榜单名次和证据状态可随复核更新。

# 主题 25：整数轨道的重置—旋转—高度理论

[文档 D00111](https://op15066212.github.io/josephus-collatz-bridge/documents.html#D00111) · [公开文档索引](https://op15066212.github.io/josephus-collatz-bridge/documents.html)

[主题文章目录](topic-index.md) · [返回成果总榜](../../index.html#topic-25) · [站内阅读 D00111](../../index.html#D00111)

## 主题介绍

同一排报三座位，读右邻原座号得到约瑟夫递推；若右邻出局就改读其出局名次，得到加速考拉兹映射。沿同一取整链，可以精确计算还要几种标记才能确定下一次除法。

允许除法落点在链内互换，向上最多挪 m 步、向下不限。要让每个输入的下一次除法位置都不变，最少恰好要 m+1 种颜色。这对每个报数 q≥3 都成立。

**相关名称：** 重置旋转高度 · 相邻起点涨跌相反 · 旋转带定理。

## 主题下的成果

### 1. 主题主结论

**登记状态：** 数学成果候选。

**结论与适用范围：** 实际系统有高度判据；对照系统的落点交换另外计。

**在原目标中的作用：** 重置—旋转—高度结构。

**原文及证明入口：**

- [D00067 · ResetRotation.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/ResetRotation.md)
- [OrbitMass.lean](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/OrbitMass.lean)
- [SyracuseLedger.lean](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/SyracuseLedger.lean)
- [D00009 · AdjacentRotation.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/AdjacentRotation.md)
- [D00069 · RotationGrid.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/RotationGrid.md)
- [D00031 · FiniteWindows.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/FiniteWindows.md)
- [根对逃逸与前缀净增益](https://github.com/op15066212/josephus-collatz-bridge/blob/c2e54353d9eb5a7ca488f78f5c364ca1a6aa2a1c/ChainReadingCollatz.lean#L2151)

## 仍未解决

**主要缺口：** 不排除实际系统的无界或周期。

这是对照系统的纸笔定理。只保留链根、入度和全部越界记录，换两个落点就能造新圈。改动系统不是原猜想的反例。尚未排除标准规则下的无界轨道或非平凡周期。

[完整登记与排序依据](../ResearchRegister.md)；主题编号固定，榜单名次和证据状态可随复核更新。

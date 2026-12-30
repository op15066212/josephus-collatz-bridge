# 主题 39：同一份约瑟夫账本，能辨认出哪些起点？

[文档 D00125](https://op15066212.github.io/josephus-collatz-bridge/documents.html#D00125) · [公开文档索引](https://op15066212.github.io/josephus-collatz-bridge/documents.html)

[主题文章目录](topic-index.md) · [返回成果总榜](../../index.html#topic-39) · [站内阅读 D00125](../../index.html#D00125)

## 主题介绍

逐轮记下指标，研究未下降起点何时共用一份账本，以及只读账本能否判断它有没有更小的来源。

旋转间隙给出唯一还原的比例。即使组大小分布的极限相同，三进制余数的重叠仍能让最低误判率不同。

**相关名称：** 账本分辨与误判 · 四点误判 · 间隙分布。

## 主题下的成果

### 1. 主题主结论

**登记状态：** 数学成果候选。

**结论与适用范围：** 在约瑟夫账本及给定观测条件下。

**在原目标中的作用：** 账本辨识。

**原文及证明入口：**

- [D00032 · FourPointRisk.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/FourPointRisk.md)
- [D00044 · LedgerRisk.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/LedgerRisk.md)
- [D00035 · GapProfile.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/GapProfile.md)
- [D00043 · LedgerResolution.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/LedgerResolution.md)
- [test_ancestor_density.py](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/test_ancestor_density.py)

## 仍未解决

**主要缺口：** 辨识不保证会合或下降。

纸笔推导附有限证书。比较的是两列观察参数的极限，不能据此判定某个起点会不会下降。

[完整登记与排序依据](../ResearchRegister.md)；主题编号固定，榜单名次和证据状态可随复核更新。

# 主题 38：两步相连的起点：首降时差与精确分类

[文档 D00124](https://op15066212.github.io/josephus-collatz-bridge/documents.html#D00124) · [公开文档索引](https://op15066212.github.io/josephus-collatz-bridge/documents.html)

[主题文章目录](topic-index.md) · [返回成果总榜](../../index.html#topic-38) · [站内阅读 D00124](../../index.html#D00124)

## 主题介绍

取正奇数 q，从 16q−1 走两步就到 24q−1。两边首降时差可以任意大；首降恰为第 19 步和第 8 步，当且仅当 q 除以 256 余 29 或 77。

不只找到单个解，还能找出整列解。例如首降对 (32,8) 在模 65536 下至少有五类，每类从最小正代表起都成立。

**相关名称：** 两步相连首降 · 首降图册。

## 主题下的成果

### 1. 主题主结论

**登记状态：** 数学成果候选。

**结论与适用范围：** 所造相连轨道和指定前缀。

**在原目标中的作用：** 相连起点首降差。

**原文及证明入口：**

- [D00056 · PairedDescent.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/PairedDescent.md)
- [D00055 · PairedClasses.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/PairedClasses.md)
- [D00054 · PairedAtlas.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/PairedAtlas.md)
- [PairedResidues.lean](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/PairedResidues.lean)

## 仍未解决

**主要缺口：** 有限首降差不决定其他实际后缀。

原构造、(19,8) 分类和插入位置的同余解类已用 Lean 证明。不同位置的参数不重合，不等于轨道一定按时首降；一般下界仍是纸笔证明。

[完整登记与排序依据](../ResearchRegister.md)；主题编号固定，榜单名次和证据状态可随复核更新。

# 主题 47：首降终点与报三末位获胜的反推限制

[文档 D00133](https://op15066212.github.io/josephus-collatz-bridge/documents.html#D00133) · [公开文档索引](https://op15066212.github.io/josephus-collatz-bridge/documents.html)

[主题文章目录](topic-index.md) · [返回成果总榜](../../index.html#topic-47) · [站内阅读 D00133](../../index.html#D00133)

## 主题介绍

在两步相连的起点族里，检查首降终点能否写成 2m+1，且 m 人报三时末位获胜。

首降时刻为（32，8）的 113 类都不命中；（37，8）的 698 类里恰有两类命中。还能估计命中类占比的衰减。

**相关名称：** 首降终点筛选 · 末位获胜反查。

## 主题下的成果

### 1. 主题主结论

**登记状态：** 数学成果候选。

**结论与适用范围：** 指定末位获胜及首降终点条件。

**在原目标中的作用：** 首降与赢家反推。

**原文及证明入口：**

- [D00029 · EndpointTransfer.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/EndpointTransfer.md)
- [D00028 · EndpointScarcity.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/EndpointScarcity.md)
- [EndpointTransfer.lean](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/EndpointTransfer.lean)
- [D00054 · PairedAtlas.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/PairedAtlas.md)

## 仍未解决

**主要缺口：** 未知轨道可能不触发前提。

整列反查判据有 Lean 证明，具体分类用有限核验。这里统计整类是否命中，不是单个起点的概率。

[完整登记与排序依据](../ResearchRegister.md)；主题编号固定，榜单名次和证据状态可随复核更新。

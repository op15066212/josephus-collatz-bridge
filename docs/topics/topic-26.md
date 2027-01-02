# 主题 26：单一窗口对整段高度条件的判定

[文档 D00112](https://op15066212.github.io/josephus-collatz-bridge/documents.html#D00112) · [公开文档索引](https://op15066212.github.io/josephus-collatz-bridge/documents.html)

[主题文章目录](topic-index.md) · [返回成果总榜](../../index.html#topic-26) · [站内阅读 D00112](../../index.html#D00112)

## 主题介绍

在 1 到 N 内找出重置率小数部分最大的下标 u，只检验 u 就够了。

一个高度条件可以同时认证整段长度范围，避免把每个长度当成孤立问题。

**相关名称：** 单点窗口检验 · 高度门槛。

## 主题下的成果

### 1. 主题主结论

**登记状态：** 数学成果候选。

**结论与适用范围：** 给定窗口或长度满足高度判据时。

**在原目标中的作用：** 整轨道高度障碍。

**原文及证明入口：**

- [D00083 · WindowTest.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/WindowTest.md)
- [OrbitMass.lean](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/OrbitMass.lean)

## 仍未解决

**主要缺口：** 未证明每个起点会出现所需窗口。

指标的选取仍需依据；检验不过不等于轨道会上升。检验通过也不保证未来一直满足高度条件。

[完整登记与排序依据](../ResearchRegister.md)；主题编号固定，榜单名次和证据状态可随复核更新。

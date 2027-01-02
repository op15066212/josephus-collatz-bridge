# 主题 14：周期候选路径的端点闭合条件

[文档 D00100](https://op15066212.github.io/josephus-collatz-bridge/documents.html#D00100) · [公开文档索引](https://op15066212.github.io/josephus-collatz-bridge/documents.html)

[主题文章目录](topic-index.md) · [返回成果总榜](../../index.html#topic-14) · [站内阅读 D00100](../../index.html#D00100)

## 主题介绍

先检查一串走法的开头和结尾能不能接上。

接不上的走法肯定绕不成圈。

**相关名称：** 周期端点。

## 主题下的成果

### 1. 主题主结论

**登记状态：** 数学成果候选。

**结论与适用范围：** 端点匹配、单正标签及其零尾；仅特定形状。

**在原目标中的作用：** 闭路端点。

**原文及证明入口：**

- [PeriodBridge.lean](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/PeriodBridge.lean)
- [单奇段周期 Lean 源码](https://github.com/op15066212/josephus-collatz-bridge/blob/11ebe3de08f9186fa7067c9d9d78d6c1fbf886a3/SingleRunCycles.lean)

### 2. 单正标签闭路的整除障碍 · `M14-SINGLE-01`

**登记状态：**定理。

单正折叠标签后接零标签的闭路整除、互素障碍；只覆盖该形状及其移位和正重复。

**证据与范围：** [SingleRunCycles](../../SingleRunCycles.lean)


## 仍未解决

**主要缺口：** 未排尽其他正周期。

首尾看起来接得上，中间每一步还得真能走通。

[完整登记与排序依据](../ResearchRegister.md)；主题编号固定，榜单名次和证据状态可随复核更新。

# 主题 19：二进制位长变化与轨道不回返条件

[文档 D00105](https://op15066212.github.io/josephus-collatz-bridge/documents.html#D00105) · [公开文档索引](https://op15066212.github.io/josephus-collatz-bridge/documents.html)

[主题文章目录](topic-index.md) · [返回成果总榜](../../index.html#topic-19) · [站内阅读 D00105](../../index.html#D00105)

## 主题介绍

把数写成一串 0 和 1，观察这串数字有多长。

如果能证明绕一圈后长度不同，就不可能回到原数。

**相关名称：** 二进制位数。

## 主题下的成果

### 1. 主题主结论

**登记状态：** 数学成果候选。

**结论与适用范围：** 指定增长量和局部时钟。

**在原目标中的作用：** 增长估计。

**原文及证明入口：**

- [EvenLoss.lean](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/EvenLoss.lean)

## 仍未解决

**主要缺口：** 不能控制任意轨道的累计增长。

位数相同的数也可能不同，比如二进制的 10 和 11。

[完整登记与排序依据](../ResearchRegister.md)；主题编号固定，榜单名次和证据状态可随复核更新。

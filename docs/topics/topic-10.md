# 主题 10：奇偶编码、起点还原与有界性判据

[文档 D00096](https://op15066212.github.io/josephus-collatz-bridge/documents.html#D00096) · [公开文档索引](https://op15066212.github.io/josephus-collatz-bridge/documents.html)

[主题文章目录](topic-index.md) · [返回成果总榜](../../index.html#topic-10) · [站内阅读 D00096](../../index.html#D00096)

## 主题介绍

判断一段考拉兹记录能不能唯一确定起点。

证明了哪些记录可以倒推，也找到了无论起点多大都可能混淆的情形。

**相关名称：** 奇偶记录 · 起点还原 · 步数反查。

## 主题下的成果

### 1. 主题主结论

**登记状态：** 数学成果候选。

**结论与适用范围：** 奇偶记录、有限反演及有界条件；依赖实际轨道满足相应判据。

**在原目标中的作用：** 固定轨道的增长与有界。

**原文及证明入口：**

- [D00015 · CountRecovery.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/CountRecovery.md)
- [CountRecovery.lean](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/CountRecovery.lean)
- [D00058 · PrimitiveWindows.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/PrimitiveWindows.md)

## 仍未解决

**主要缺口：** 不能证明每个固定起点满足判据。

能还原有限步的起点，仍不能保证以后一定到 1。

[完整登记与排序依据](../ResearchRegister.md)；主题编号固定，榜单名次和证据状态可随复核更新。

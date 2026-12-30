# 主题 28：短记录为什么恰有 n+1 种

[文档 D00114](https://op15066212.github.io/josephus-collatz-bridge/documents.html#D00114) · [公开文档索引](https://op15066212.github.io/josephus-collatz-bridge/documents.html)

[主题文章目录](topic-index.md) · [返回成果总榜](../../index.html#topic-28) · [站内阅读 D00114](../../index.html#D00114)

## 主题介绍

把单独折半当作时钟，统计每种长度的累计重置记录，而不是只数奇偶步。

若轨道无界，就有一个关于奇轮数的固定是非题；而旋转与半速提升还构造了“每个有限前缀都可独立实现、但共同起点未得”的严格边界。

**相关名称：** 记录复杂度 · 全起点记录 · 同字汇合 · 同步来路 · 同钟来路 · 最短周期锁定 · 全时长限制。

## 主题下的成果

### 1. 主题主结论

**登记状态：** 数学成果候选。

**结论与适用范围：** 实际有限记录；构造不同起点实现各前缀。

**在原目标中的作用：** 逃逸的记录障碍。

**原文及证明入口：**

- [OrbitMass.lean](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/OrbitMass.lean)
- [D00067 · ResetRotation.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/ResetRotation.md)
- [D00066 · 全起点记录与同字汇合](https://github.com/op15066212/josephus-collatz-bridge/blob/main/docs/ResetLanguage.md)
- [D00078 · 同步来路与最短时钟](https://github.com/op15066212/josephus-collatz-bridge/blob/main/docs/SyncClass.md)

## 仍未解决

**主要缺口：** 前缀可实现不等于存在共同无限起点。

有限前缀起点可能不同，不能据此构造无界轨道；固定二值障碍和首次返回判据仍未推出考拉兹反例。

[完整登记与排序依据](../ResearchRegister.md)；主题编号固定，榜单名次和证据状态可随复核更新。

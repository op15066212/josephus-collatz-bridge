# 主题 33：闭路折半数与约瑟夫上纪录的整倍约分

[文档 D00119](https://op15066212.github.io/josephus-collatz-bridge/documents.html#D00119) · [公开文档索引](https://op15066212.github.io/josephus-collatz-bridge/documents.html)

[主题文章目录](topic-index.md) · [返回成果总榜](../../index.html#topic-33) · [站内阅读 D00119](../../index.html#D00119)

## 主题介绍

正整数闭路中，上纪录 u 整除折半数 n（u ∣ n），且最低高度 M 满足 3n≤2M 时，可将折半数与奇数合并轮数约分。

约分后折半数呈上纪录 u 的精确整数倍结构，与非整倍分支构成互补。

**相关名称：** 整倍计数约分 · 计数锁定。

## 主题下的成果

### 1. 主题主结论

**登记状态：** 数学成果候选。

**结论与适用范围：** 整倍分支及其显式前提。

**在原目标中的作用：** 闭轨道纪录约分。

**原文及证明入口：**

- [D00045 · LockedCounts.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/LockedCounts.md)
- [D00025 · CycleShifts.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/CycleShifts.md)

## 仍未解决

**主要缺口：** 剩余分支无总排除。

依赖闭路与高度前提，不排除非平凡周期；只对所引 Lean 声明负责。

[完整登记与排序依据](../ResearchRegister.md)；主题编号固定，榜单名次和证据状态可随复核更新。

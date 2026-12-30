# 主题 45：同步汇合能省多少？不同步时最早何时相遇？

[文档 D00131](https://op15066212.github.io/josephus-collatz-bridge/documents.html#D00131) · [公开文档索引](https://op15066212.github.io/josephus-collatz-bridge/documents.html)

[主题文章目录](topic-index.md) · [返回成果总榜](../../index.html#topic-45) · [站内阅读 D00131](../../index.html#D00131)

## 主题介绍

在 3^e 整除 x、2^m 整除 x+1 的起点中，看有多少能被较小数赶上前 m 轮报三上升段。不限追赶时间，固定 m 时，这些极限比例对 e 可求和；即使每个 e 都取所有段长的上确界，任意连续 L 个指数上的平均值也一致趋零。

若有无界轨道，就有一个起点，每个前缀的倍率都不输给同终点、至多两倍轮数的来路；反过来也成立。当 e=100，追赶比例低于 0.0021524%，倍率胜出至少多走 201 轮，且能取等。

**相关名称：** 同步压缩 · 最大倍率判据 · 最大倍率来路 · 双倍时限 · 相遇时钟 · 负整数回程 · 不限时追赶密度 · 201 轮时差 · 跨指数求和 · 移动窗口均值 · 负回程例外判据。

## 主题下的成果

### 1. 主题主结论

**登记状态：** 数学成果候选。

**结论与适用范围：** 实际轨道在指定时钟及相遇条件下。

**在原目标中的作用：** 异步与同步会合。

**原文及证明入口：**

- [D00049 · 相遇平台与 597 轮上界](https://github.com/op15066212/josephus-collatz-bridge/blob/main/docs/MeetingSpectrum.md)
- [D00052 · 任意整除指数的算法](https://github.com/op15066212/josephus-collatz-bridge/blob/main/docs/NegativeReturn.md)
- [D00050 · 3¹⁰⁰ 整除时的 202 轮相遇门槛](https://github.com/op15066212/josephus-collatz-bridge/blob/3c6891213074fae17f1819ae3ba67ac5301f7a5c/docs/MeetingTime.md)
- [D00048 · 相遇前的高点个数](https://github.com/op15066212/josephus-collatz-bridge/blob/5338f8db010ac05fe2ca02272f08b38c39d2eafa/docs/MeetingCost.md)
- [D00027 · 限时异步相遇](https://github.com/op15066212/josephus-collatz-bridge/blob/267bff907fa454fb4d070d930ce1f31f7d076b8c/docs/EarlyMeeting.md)
- [D00047 · 延长未降窗口的下界](https://github.com/op15066212/josephus-collatz-bridge/blob/cad6f61ff288afcbd752157505dd93e30d5ca2f3/docs/LongSurvival.md)
- [D00077 · SurvivorMerge.md](https://github.com/op15066212/josephus-collatz-bridge/blob/13538968283ee60c14ad9547aed3d1a5c6b520d6/docs/SurvivorMerge.md)
- [D00014 · ClockCompression.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/ClockCompression.md)
- [clock_compression.py](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/scripts/clock_compression.py)
- [D00034 · 最大倍率判据](https://github.com/op15066212/josephus-collatz-bridge/blob/main/docs/GainRay.md)
- [D00012 · 不限时追赶密度](https://github.com/op15066212/josephus-collatz-bridge/blob/main/docs/AscentShield.md)

## 仍未解决

**主要缺口：** 缺对任意来源存在相遇的证明。

先固定 e、m 求极限比例。允许段长变化时，平均趋零不代表每个指数都有效；尚未排除同一条无界轨道反复满足负回程条件。纸笔推导，未形式化。

[完整登记与排序依据](../ResearchRegister.md)；主题编号固定，榜单名次和证据状态可随复核更新。

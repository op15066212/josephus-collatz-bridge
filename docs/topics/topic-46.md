# 主题 46：报三记录的出现次数能偏离多少？

[文档 D00132](https://op15066212.github.io/josephus-collatz-bridge/documents.html#D00132) · [公开文档索引](https://op15066212.github.io/josephus-collatz-bridge/documents.html)

[主题文章目录](topic-index.md) · [返回成果总榜](../../index.html#topic-46) · [站内阅读 D00132](../../index.html#D00132)

## 主题介绍

固定一段重置字，比较它在真实轨道里的出现次数和旋转区间长度给出的预测。

样本互异时，固定字长的计数误差一致有界。连续取样 64 次，若报三赢家在前半区的次数不在 27 至 30 之间，轨道必到 1。符合范围则不能判定升降。

**相关名称：** 重置频率 · 重叠禁块的联合计费定理 · 低点切分 · 分布误差。

## 主题下的成果

### 1. 主题主结论

**登记状态：** 数学成果候选。

**结论与适用范围：** 固定字长；互异样本要求不能删。

**在原目标中的作用：** 有限记录分布。

**原文及证明入口：**

- [D00064 · ResetFrequencies.md](https://github.com/op15066212/josephus-collatz-bridge/blob/main/docs/ResetFrequencies.md)
- [D00084 · 分布误差与分段证书](https://github.com/op15066212/josephus-collatz-bridge/blob/main/docs/WinnerWindows.md)

## 仍未解决

**主要缺口：** 不能推断无限轨道或有重复样本。

纸笔结果。常数可以依赖字长；有重复的轨道不能直接套用互异样本的结论。

[完整登记与排序依据](../ResearchRegister.md)；主题编号固定，榜单名次和证据状态可随复核更新。

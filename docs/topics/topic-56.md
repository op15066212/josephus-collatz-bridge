# 主题 56：筛去较大来源后，剩下的词增长多快？

[文档 D00833](https://op15066212.github.io/josephus-collatz-bridge/documents.html#D00833) · [主题文章目录](topic-index.md) · [返回成果总榜](../../index.html#topic-56)

## 主题介绍

每种奇轮预算都只保留最小来源，把各预算的幸存词合起来计数。

## 主题下的成果

### 1. 主题主结论

幸存词数的指数增长率 λ 存在，且 1.93181 < λ < 1.953。永久通过此筛的起点集合自然密度为零。 这里的一轮指奇数取 (3x+1)/2、偶数取 x/2。以下结果附推导与有限核对，未作 Lean 形式化。

**原文及证明入口：**
- [完整推导](https://op15066212.github.io/josephus-collatz-bridge/index.html#D00829)
- [专题复算](https://github.com/op15066212/josephus-collatz-bridge/blob/main/scripts/check-budget-research.py)
- [评分与文献](https://op15066212.github.io/josephus-collatz-bridge/index.html#D00718)

### 余类拼接与增长极限 · `M56-RATE`

每个被占据的目标类只留一个最小来源。由拼接证明增长率存在，永久未筛起点的数量为 O(X^0.9655)。

**证据与范围：** [原文](../SurvivorGrowth.md)。限于所列条件，未据此认定首创或形式化。

### 固定块与自适应块 · `M56-BLOCK`

固定奇轮块的下界收敛，不需要单调性。允许不同余类选择不同深度时，祖先与后代不可重复计数。

**证据与范围：** [原文](../SurvivorGrowth.md)。限于所列条件，未据此认定首创或形式化。

### 前缀比例与重叠 · `M56-ENTROPY`

循环移位配合仿射常数区间限制碰撞，得到 1.93181 < λ < 1.953。达标词本身仍可能被筛掉。

**证据与范围：** [原文](../SurvivorGrowth.md)。限于所列条件，未据此认定首创或形式化。

## 仍未解决

### 混沌与尺度 · `M56-CHAOS`

**状态：待证。** 跨起点的有限词增长与单轨熵或混沌常数有何联系？尚无等同证明，不计入得分。

**证据与范围：** [原文](../ChaosQuestions.md)。尚无对应定理。

零密度集合仍可能无限，单条轨道的记录增长还须另查。

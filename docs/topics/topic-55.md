# 主题 55：首次合流的有限状态生成与最终多项式规律

[文档 D00832](https://op15066212.github.io/josephus-collatz-bridge/documents.html#D00832) · [主题文章目录](topic-index.md) · [返回成果总榜](../../index.html#topic-55)

## 主题介绍

从同一个终点往回找，最早发生合流的那条路是否来自最小的起点？

## 主题下的成果

### 1. 主题主结论

在相同总轮数和奇轮数下，固定目标类，仿射常数最大的词给出最小来源。删去共同前缀会保留合流，却可能改变最小性。 这里的一轮指奇数取 (3x+1)/2、偶数取 x/2。以下结果附推导与有限核对，未作 Lean 形式化。

**原文及证明入口：**
- [完整推导](https://op15066212.github.io/josephus-collatz-bridge/index.html#D00828)
- [专题复算](https://github.com/op15066212/josephus-collatz-bridge/blob/main/scripts/check-budget-research.py)
- [评分与文献](https://op15066212.github.io/josephus-collatz-bridge/index.html#D00718)

### 路径计数与最小来源 · `M55-SOURCE`

从转移矩阵的路径列和回查具体整数，固定预算下按仿射常数识别最小来源。单看路径总数无法确定它。

**证据与范围：** [原文](../BudgetMergers.md)。限于所列条件，未据此认定首创或形式化。

### 固定偶轮的首次落败 · `M55-LOSS`

分类二至五偶轮并给出固定偶轮的模板生成法。六偶轮出现两处独立延长，七偶轮严格高于族有四种来源差。

**证据与范围：** [原文](../BudgetMergers.md)。限于所列条件，未据此认定首创或形式化。

### 共同前缀删除 · `M55-CUT`

七偶轮严格高于族删去共同前缀后仍合流，较小来源却可能失去最小性。结论限于指定截短方法。

**证据与范围：** [原文](../BudgetMergers.md)。限于所列条件，未据此认定首创或形式化。

## 仍未解决

固定偶轮分类不能替代所有预算下的较小来源存在性证明。

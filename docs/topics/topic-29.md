# 主题 29：首个超期者的固定点判据与最小候选集

[文档 D00115](https://op15066212.github.io/josephus-collatz-bridge/documents.html#D00115) · [公开文档索引](https://op15066212.github.io/josephus-collatz-bridge/documents.html)

[主题文章目录](topic-index.md) · [返回成果总榜](../../index.html#topic-29) · [站内阅读 D00115](../../index.html#D00115)

## 主题介绍

把“最小通过者”M(d)与不减期限f组合，证明首个超期者必须满足 M(f(x))=x；并刻画跨所有期限及固定上界的最小候选集。

这把约瑟夫—考拉兹的逐前缀测试抽象成无需 Mathlib、可复用的 Lean 工具；包含期限有上界/无上界时的不同最小性判据。

**相关名称：** 期限搜索 · 超期实验 · 最小通过者。

## 主题下的成果

### 1. 主题主结论

**登记状态：** 数学成果候选。

**结论与适用范围：** 给定筛选族及可用的期限比较。

**在原目标中的作用：** 首个超期的通用工具。

**原文及证明入口：**

- [DeadlineSearch.lean](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/tools/DeadlineSearch/DeadlineSearch.lean)
- [RecordCounterexample.lean](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/tools/DeadlineSearch/RecordCounterexample.lean)

## 仍未解决

**主要缺口：** 不提供 Collatz 全域期限。

21 条 Lean 定理仅用标准公理；135726 组有限子集实验通过。只形式化通用接口，未形式化 Python，也未证明实际轨道总有有限截止。文献首创性未核。

[完整登记与排序依据](../ResearchRegister.md)；主题编号固定，榜单名次和证据状态可随复核更新。

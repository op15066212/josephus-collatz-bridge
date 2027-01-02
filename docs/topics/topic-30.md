# 主题 30：约瑟夫首次失配区间内的五类首降结果

[文档 D00116](https://op15066212.github.io/josephus-collatz-bridge/documents.html#D00116) · [公开文档索引](https://op15066212.github.io/josephus-collatz-bridge/documents.html)

[主题文章目录](topic-index.md) · [返回成果总榜](../../index.html#topic-30) · [站内阅读 D00116](../../index.html#D00116)

## 主题介绍

区分两个迭代端点何时不同，与考拉兹轨道何时首次低于起点。

对所有正起点刻画首次失配对内的首降：只可能在第 1、3、6、8 步，或这段内未下降；等价压缩为模 32 余数类。

**相关名称：** 失配首降 · 约瑟夫首次失配。

## 主题下的成果

### 1. 主题主结论

**登记状态：** 数学成果候选。

**结论与适用范围：** 适用正起点的首次失配对；端点同索引分离。

**在原目标中的作用：** 首次失配定位。

**原文及证明入口：**

- [PairDrop.lean](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/PairDrop.lean)
- [D00082 · WindowJosephus.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/WindowJosephus.md)

### 2. 全奇初段的像与唯一首次偶分岔 · `M30-SPLIT-01`

**登记状态：**定理。

固定初段的像是满足三幂整除的终点；若首次偶分岔存在，索引唯一。

**证据与范围：** [jiter_prefix_endpoint_range、first_even_split_index_unique](../../JnextC.lean)


### 3. 二步因子对应在首次偶分岔后失效 · `M30-SPLIT-02`

**登记状态：**反例。

JnextC 的二步因子解释并非全局成立；首次偶分岔后仍强行使用同一对应无效。

**证据与范围：** [jiter_two_two_factor_counterexample](../../JnextC.lean)


### 4. 首次偶分岔后的同索引严格分离 · `M30-SPLIT-03`

**登记状态：**定理。

同一起点下，两种迭代在每个严格晚于首个偶分岔的相同索引上都严格分离；不排除不同索引上的相遇。

**证据与范围：** [陈述和适用范围](../GlobalCorrespondence.md#首个偶分岔后的永久严格分离)


## 仍未解决

**主要缺口：** 失配之后的逐点下降未证。

10 条 Lean 定理仅标准公理，前 32000 个起点和 24 个长同步样例复算通过。只描述首次失配对内，不决定五个例外类之后何时下降。文献首创性未核。

[完整登记与排序依据](../ResearchRegister.md)；主题编号固定，榜单名次和证据状态可随复核更新。

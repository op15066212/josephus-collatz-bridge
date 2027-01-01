# 主题 40：有多少数能从更小的起点到达？

[文档 D00126](https://op15066212.github.io/josephus-collatz-bridge/documents.html#D00126) · [公开文档索引](https://op15066212.github.io/josephus-collatz-bridge/documents.html)

[主题文章目录](topic-index.md) · [返回成果总榜](../../index.html#topic-40) · [站内阅读 D00126](../../index.html#D00126)

## 主题介绍

对正整数按奇轮和折半追踪，存在严格较小来源的目标占比趋于一个介于 46.69% 和 46.95% 之间的常数。

最小反例不能有这样的来源。即使筛选窗口不断增长，只要剩余二进制位数趋于无穷，未降者中的占比仍趋于同一常数。

**相关名称：** 较小来源密度 · 较小起点到达。

## 主题下的成果

### 1. 主题主结论

**登记状态：** 数学成果候选。

**结论与适用范围：** 较小来源的计数与筛选；有限域有证据。

**在原目标中的作用：** 最小反例的较小前驱。

**原文及证明入口：**

- [D00010 · AncestorDensity.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/AncestorDensity.md)
- [ancestor_density.py](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/scripts/ancestor_density.py)
- [test_ancestor_density.py](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/test_ancestor_density.py)

### 2. 全奇逆层的统一周期 · `M40-LAYER-01`

固定 q。对所有正终点 y，同时保持 Walk x q 0 y 的起点存在性不变的非负平移恰为 3^q 的倍数。全奇层不能替代混合层。

**证据与范围：** [`all_odd_inverse_layer_period_iff`](../../JosephusOrbitChart.lean#L594)。新意待核。

### 3. 没有较小直达来源，仍能很快下降 · `M40-JOINT`

**证据与范围：** 模6余1、无较小直达来源、649步内下降且有排名覆盖的交集下自然密度至少1/1024。

取 t≥2^400，H=3072t，目标为 (2304t,H] 内模6余1的 128t 个数。若较小来源能到 y，取首次到达之前最后一个不超过 H 的值 x。它不能一步到 y，也不能为偶。令 z=(3x+1)/2。若 z 偶，再折半已不超过 3H/4。若 z 奇则模6余5。故 H<z<3H/2，且 y 是此后首次返回 [1,H] 的值。

写 z=1536q+6i+5，2t≤q<3t，0≤i<256。跟踪 aq+b，从 a=1536,b=6i+5 开始。只要 b≤10^6，因 a 是三的倍数，命中必须满足 768≤a<1536、b≡1 mod3，且 a,b 至少一个奇。若无此可能且 a<1024，就已返回，删去该入口。否则按 b 的奇偶走标准步。斜率为奇、偏移过大、32 次预算用完或可能命中时都保留。只剩124个 i。每个 z 至多贡献一个目标，故至少4t个目标没有较小来源。这一上界没有限制来源时钟。

奇步合并一次折半得 T。长度 2^400 的整块内，前 400 拍奇分支数 O 的权重 2^O 总和为 3^400，因为相差 2^j 的输入前 j 拍同支，此后奇偶相反。用整块覆盖 [0,H]，总长度≤3073t，3073·3^400≤2^650，故 O≥250 者至多 t 个。其余点令 q′=⌊y/2^400⌋+1，逐拍向上取界得 T^400(y)<3^O q′（奇步时用整数上界先减1再代入）。由 2^400 q′≤2y 和 2·3^250≤2^400 得严格下降，对应标准步≤649。于是至少 3t 个目标同时满足两条件。取 t=⌊N/3072⌋ 即得所述下界。排名覆盖另由[实际下降引理](../../JosephusPeakBridge.lean#L1818)推出，未把整个计数声称为公开 Lean 定理。

[复算与边界样本](../../scripts/check-clock-collisions.py) · 纸笔推导，新增命题未作公开 Lean 审计，优先权待核。

## 仍未解决

**主要缺口：** 不能证明每条未知轨道有更小来源。

推导和整数证书没有覆盖每个具体目标。没有较小来源，不等于不会到达 1。

[完整登记与排序依据](../ResearchRegister.md)；主题编号固定，榜单名次和证据状态可随复核更新。

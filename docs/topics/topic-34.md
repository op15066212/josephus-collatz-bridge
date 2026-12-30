# 主题 34：折半记录在 4∶3 高度带内最多能留几项？

[文档 D00120](https://op15066212.github.io/josephus-collatz-bridge/documents.html#D00120) · [公开文档索引](https://op15066212.github.io/josephus-collatz-bridge/documents.html)

[主题文章目录](topic-index.md) · [返回成果总榜](../../index.html#topic-34) · [站内阅读 D00120](../../index.html#D00120)

## 主题介绍

单独折半后的正整数加一作为高度。连续七项若最高不超过最低的 4/3，就只能全是 2。

任意高处都能构造符合带宽的六项。上限和取等例子一起确定了临界长度。

**相关名称：** 高度带逃逸 · 临界高度带。

## 主题下的成果

### 1. 主题主结论

**登记状态：** 数学成果候选。

**结论与适用范围：** 有给定高度带和记录条件的轨道。

**在原目标中的作用：** 带内振幅与逃逸。

**原文及证明入口：**

- [D00016 · CriticalBand.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/CriticalBand.md)
- [CriticalBand.lean](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/CriticalBand.lean)
- [D00074 · StripEntropy.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/StripEntropy.md)
- [D00041 · LayerMethod.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/LayerMethod.md)
- [D00071 · SpanSpectrum.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/SpanSpectrum.md)
- [D00046 · LogBand.md](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/docs/LogBand.md)

## 仍未解决

**主要缺口：** 未证明任意固定轨道必须受控。

七项排除与六项构造有 Lean 证明；一般方向判据仍是纸笔推导，也没有排除反复出带再返回。

[完整登记与排序依据](../ResearchRegister.md)；主题编号固定，榜单名次和证据状态可随复核更新。

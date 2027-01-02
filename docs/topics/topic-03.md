# 主题 3：两次队尾获胜的到达 1 判据

[文档 D00089](https://op15066212.github.io/josephus-collatz-bridge/documents.html#D00089) · [公开文档索引](https://op15066212.github.io/josephus-collatz-bridge/documents.html)

[主题文章目录](topic-index.md) · [返回成果总榜](../../index.html#topic-3) · [站内阅读 D00089](../../index.html#D00089)

## 主题介绍

把沿途的数字当作参加报数游戏的人数，看哪两次都是队尾的人赢。

有时不用一直算到 1，光看这两次获胜就能知道一定会到 1。

**相关名称：** 两次获胜判据 · 两次队尾获胜。

## 主题下的成果

### 1. 主题主结论

**登记状态：** 数学成果候选。

**结论与适用范围：** 两次指定获胜间匹配报三与轨道，另有有限步数证书。

**在原目标中的作用：** 获胜到首降。

**原文及证明入口：**

- [CollatzBridgeNoMeet.lean](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/CollatzBridgeNoMeet.lean)
- [JOW.lean](https://github.com/op15066212/josephus-collatz-bridge/blob/b7ed6a3d7dacf58e4b952b1fce6488b5c3f849a6/JOW.lean)

## 仍未解决

**主要缺口：** 未证每条未知轨道都有所需获胜。

要按完整轮次算，中间额外对半分 1 到 27766 次才在保证范围内。还没证明每条轨道都会遇到这样的两次获胜。

[完整登记与排序依据](../ResearchRegister.md)；主题编号固定，榜单名次和证据状态可随复核更新。

# 纪录整倍分支：计数约分后还剩什么？

[文档 D00045](https://op15066212.github.io/josephus-collatz-bridge/documents.html#D00045) · [公开文档索引](https://op15066212.github.io/josephus-collatz-bridge/documents.html)

[Lean 证明 · lattice_refined](../OrbitMass.lean#L10058) · [复算与步序对照](../scripts/check-locked-counts.py) · [前一条二择](RecordLattice.md)

令正整数考拉兹闭路有 n>0 次单独折半、o 个奇数合并轮，最低值不小于正整数 M。记 J 为重置数，ρ=2−ln 2/ln(3/2)，取相邻上纪录 u≤n<s，A=⌊ρu⌋+1。

**若 u 整除 n 且 3n≤2M，令 t=gcd(n,o)，则 n=tu，J=tA，o=t(2u−A)。** 换言之，把两类轮数约去最大公因子，剩下的折半数恰好是上纪录 u。若 n、o 互素，则 n=u。没有使用外部渐近下界。

[最短一圈的全长界](SyncClass.md)给出另一种锁定方式：最低点大于等于 2^29 时（非平凡周期由本地扫描保证），重置数必等于 ⌈nρ⌉，故若 u∣n 可去掉 3n≤2M；不适用于任意重复圈。

[从计数到逐位记录](CycleColumns.md)：一旦锁定，在 u≥2 时，所有偏离均值的 u 窗只能从同一模 u 余类开始。最短越界长度只能是 u 或 s。这里说的是重置字，不是标准奇偶字。

## 整倍如何约束余量

先前只把 k=uJ−nA 分成零和正两种。现在保留其数值。令 B=⌊ρs⌋+1，由 sA−uB=1，

    n+sk = u(sJ−nB)，    2M(sk+n)<3sun。

第一式是代数恒等式，第二式由闭路对数界得到（lattice_refined）。若 u∣n，则 u∣k。若 k>0，必有 k≥u，此时 2M(sk+n)>2Msu≥3nsu，矛盾。因此 k=0。由相邻纪录行列式为 1，u 与 A 互素，故 n、J 的最大公因子正是倍数。再用 J+o=2n 得 gcd(n,J)=gcd(n,o)。见 locked_counts、count_gcd、cycle_locked。

一个直接合并：若 u≥2 且 4M≥3su，则由 cycle_multiple 得 u∣n；又 2M≥3s>3n，所以上述约分结论自动适用。

## 两组相同计数，不同顺序

写 O 为奇数合并轮，H 为单独折半。下面两段都有 n=6、o=10，对应 u=3、s=10，计数都是 (3,5) 的两倍。

| 起点 | 前八轮 | 后八轮 | 终点 |
|---:|---|---|---:|
| 97 | OHOHOOOH | HOOOOHOH | 91 |
| 5063 | OOOHOHOH | OOOHOHOH | 4564 |

它们都**不是闭路**，仅反驳“单凭轮数有公因子就能推出步序重复”。不能拿这两个例子断言实际最小周期的计数一定互素或一定不互素。要从约分走到排除闭路，仍需利用整圈首尾相等这一额外条件。

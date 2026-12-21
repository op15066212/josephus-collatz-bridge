# 闭路高度与纪录整除：非整倍时的额外代价

[文档 D00060](https://op15066212.github.io/josephus-collatz-bridge/documents.html#D00060) · [公开文档索引](https://op15066212.github.io/josephus-collatz-bridge/documents.html)

[Lean 证明 · gap_lattice](../OrbitMass.lean#L9959) · [整数核对](../scripts/check-record-lattice.py) · [相邻上纪录](CycleEnvelope.md)

设正整数考拉兹闭路有 n>0 次单独折半，所有值均不低于正整数 M。把奇数步及紧接的一次折半合成一轮，不计入 n。令 ρ=2−ln 2/ln(3/2)，把 {ρj} 严格创新高的正下标叫上纪录。取相邻上纪录 u≤n<s。

**若 u 不整除 n，则 2M(s+n)<3sun，即 2M<3su·n/(s+n)<3su/2。** 因此只要 4M≥3su，就必须有 u∣n。这里没有“充分大”、最小周期或文献对数下界假设。它比原来的 2M<3su 多用了计数的整数性，但只在非整倍分支改进高度上界。

## 为什么出现整除

记 A=⌊ρu⌋+1，B=⌊ρs⌋+1，J 为闭路的重置总数。相邻纪录恒等式给出 sA−uB=1。由 J>ρn 和纪录斜率最小性，

    k = uJ−nA ≥ 0，   u(J−ρn) = n(A−ρu)+k。

k 是整数。k=0 时，n=nsA−nuB=u(sJ−nB)，所以 u∣n。反过来，u∣n 本身不能保证任意候选 J 都使 k=0。

若 k≥1，由 s(A−ρu)>1 得 su(J−ρn)>n+s。又闭路满足 (J−ρn)ln(3/2)≤n/(2M)，且 ln(3/2)≥1/3。合并即得上述不等式。更一般地，保留 k 会得到 2M(n+ks)<3sun；本次 Lean 的高度定理只取 k≥1 这一支。

## 可核对的边界

- gap_lattice：非负整数余量与零余量时的整除。
- lattice_bound：给定对数误差界，推出整除或加强的高度界。
- cycle_record_lattice、cycle_multiple：从实际闭路直接推出上述二择和整除条件。
- 脚本用有理区间确定到 111457 的纪录。只在相邻纪录之间取两个候选 J 检查，候选不代表真实闭路。脚本中的反向失败仅针对任意候选 J。

若没有非平凡闭路，必要条件依然成立。此结果不证明闭路存在，不排除整倍分支，也不涉及非周期无界轨道。

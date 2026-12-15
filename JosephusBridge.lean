import Init.Omega

/-!
# 约瑟夫环 ↔ Collatz：一个候选桥（本仓推导，不是文献）

## 文献检索结果（详见汇报）

三问都没找到已证的桥。但 3/2 基的精确对象找到了：

```
x₀ 正整数,  xₙ = ⌈3xₙ₋₁/2⌉
wₙ = 2xₙ₊₁ − 3xₙ ∈ {0,1}               ← 3/2 基的词（Dubickas 研究）
x₀ = 1: 轨道 = OEIS A061419，w = AFS 有理基 3/2 的 minimal word g_{3/2}
K = lim xₙ(2/3)ⁿ = ω_{3/2} = K(3) = 1.6222705028…（无理性自 1977 开放）
来源：Ralf Stephan, arXiv:2609.19007v2 (2026-09)
```

**但那篇全文 `Collatz`、`Syracuse`、`3x+1` 各出现 0 次。** 它不接 Collatz。

## 本文件证的（本仓推导）

```
jnext x = (3x+1)/2          Nat 除法下等于 ⌈3x/2⌉，对所有 x 成立
wbit x  = 2*jnext x - 3x
wbit_eq_mod : wbit x = x % 2
```

**即 3/2 基的第 n 位恰好等于 xₙ 的奇偶。**

## 为什么这算「桥的一半」

```
x 奇:  M(x) = (3x+1)/2 = C(C(x))     Collatz 两步
x 偶:  M(x) = 3x/2     = 3·C(x)      不是 Collatz 的步（多了 3 倍）
```

**所以 M 只在奇数步与 Collatz 重合。** 而 `w_n = 0`（x_n 偶）的连续段长正是 `v₂(x_n)`：

```
w_n = 0 ⟺ x_n 偶
⇒ w 的连续 0 段长 = v₂(xₙ) = 该块的 2-adic 赋值
```

**这条直接对应「每块 v₂」。** 但把它接到 Collatz 轨道还差一步：
Collatz 在偶步是 `x/2`，而 M 在偶步是 `3x/2`，**差一个因子 3**。

**所以「M 的轨道」与「Collatz 的轨道」不是同一条**，只是共享奇偶模式。


**差距已量化为等式**（见 `CollatzTiterBridge.lean`）：
`jnext x = 3^(1-x%2) · C^cstep(x)`，以及 `T^k(x) = C^(2k-ev_k)(x)`。
所以两条轨道的关系是「3 的幂次 + 步数错位」，不是同一条、也不是随便两条。
另注：对任意**奇数** x 都有 `jnext x = C²(x)`，故奇起点在 j=1 必然相等。
-/

namespace JosephusW

/-- `⌈3x/2⌉` 在 Nat 除法下等于 `(3x+1)/2`，对所有 `x` 成立。 -/
def jnext (x : Nat) : Nat := (3 * x + 1) / 2

/-- 3/2 基的第 `n` 位：`w = 2·x_{n+1} − 3·x_n`。 -/
def wbit (x : Nat) : Nat := 2 * jnext x - 3 * x

/-- **候选桥**：w 位恰好等于 x 的奇偶。 -/
theorem wbit_eq_mod (x : Nat) : wbit x = x % 2 := by
  unfold wbit jnext
  rcases Nat.eq_zero_or_pos (x % 2) with h | h
  · obtain ⟨k, hk⟩ : ∃ k, x = 2 * k := ⟨x / 2, by omega⟩
    subst hk
    have h1 : (3 * (2 * k) + 1) / 2 = 3 * k := by omega
    rw [h1]; omega
  · have hx : x % 2 = 1 := by omega
    obtain ⟨k, hk⟩ : ∃ k, x = 2 * k + 1 := ⟨x / 2, by omega⟩
    subst hk
    have h1 : (3 * (2 * k + 1) + 1) / 2 = 3 * k + 2 := by omega
    rw [h1]; omega

end JosephusW

#print axioms JosephusW.wbit_eq_mod
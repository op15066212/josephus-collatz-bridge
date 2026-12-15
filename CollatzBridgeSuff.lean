import JnextC
import CollatzIterate
import CollatzBridgeK1
import CollatzBridgeK2
import CollatzBridgeNecessity
import Mathlib.Tactic

/-!
# 桥的充分方向：任意 k 的完整证明

`2 ^ k` 整除 `x + 1` 时，压缩 Josephus 步 `jnext` 走 k 步恰等于 `collatz` 走 2k 步：

```
2 ^ k | x + 1,  x > 0   =>   jiter k x = citer (2 * k) x
```

无范围限制、无 `decide`、无额外前提（除 `x > 0`）。

## 机制

核心是 `step_preserves`：若 `2 ^ k | y + 1`（`k >= 2`），则
`2 ^ (k - 1) | jnext y + 1` 且 `jnext y` 为奇。

写 `y = 2 ^ k * m - 1`，则 `jnext y = 3 * 2 ^ (k - 1) * m - 1`，
两件事同时读出：`2 ^ (k - 1)` 整除 `jnext y + 1`，且减 1 前是偶数所以结果为奇。

于是归纳：每一步都在奇数上，`jnext` 每步等于 `collatz` 两步，k 步共 2k 步。 -/

namespace CollatzBridgeSuff

open CollatzIterate CollatzBridgeK1 CollatzBridgeK2 CollatzBridgeNecessity

/-- `2 ^ k = 2 * 2 ^ (k - 1)`（`k >= 2`）。 -/
theorem pow_split (k : Nat) (hk : 2 <= k) : 2 ^ k = 2 * 2 ^ (k - 1) := by
  obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [hj, Nat.pow_succ]
  simp [Nat.mul_comm]

/-- 偶数因子乘任何数仍是偶数。 -/
theorem three_mul_even (P m : Nat) (he : P % 2 = 0) : (3 * (P * m)) % 2 = 0 := by
  rw [Nat.mul_mod]
  rw [show (P * m) % 2 = 0 by rw [Nat.mul_mod, he]; simp]

/-- `2 ^ k | x + 1`（`k >= 1`）推出 `x` 为奇。 -/
theorem odd_of_pow_dvd (k x : Nat) (hk : 1 <= k) (hdvd : 2 ^ k ∣ x + 1) : x % 2 = 1 := by
  obtain ⟨m, hm⟩ := hdvd
  obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [hj, Nat.pow_succ] at hm
  have h2 : (2 ^ j * 2 * m) % 2 = 0 := by
    rw [Nat.mul_mod]
    rw [show (2 ^ j * 2) % 2 = 0 by rw [Nat.mul_mod]; simp]
    simp
  omega

/-- **单步降幂**：`2 ^ k | y + 1`（`k >= 2`）推出 `2 ^ (k - 1) | jnext y + 1`
    且 `jnext y` 为奇。这是整个充分方向的引擎。 -/
theorem step_preserves (k y : Nat) (hk : 2 <= k)
    (hdvd : 2 ^ k ∣ y + 1) :
    2 ^ (k - 1) ∣ JosephusW.jnext y + 1 ∧ JosephusW.jnext y % 2 = 1 := by
  obtain ⟨m, hm⟩ := hdvd
  have hps := pow_split k hk
  have hy : y = 2 ^ k * m - 1 := by omega
  have hPeven : (2 ^ (k - 1)) % 2 = 0 := by
    obtain ⟨j, hj⟩ : ∃ j, k - 1 = j + 1 := ⟨k - 2, by omega⟩
    rw [hj, Nat.pow_succ]
    simp
  have hA : 2 * 2 ^ (k - 1) * m = 2 * (2 ^ (k - 1) * m) := by ring
  have hj : JosephusW.jnext y = 3 * (2 ^ (k - 1) * m) - 1 := by
    unfold JosephusW.jnext
    rw [hy, hps, hA]
    omega
  have hval : 1 <= 3 * (2 ^ (k - 1) * m) := by
    have h1 : 1 <= 2 ^ (k - 1) * m := by
      have hp := Nat.two_pow_pos (k - 1)
      rcases Nat.eq_zero_or_pos m with h0 | hmm
      · rw [h0] at hm
        have := Nat.two_pow_pos k
        omega
      · nlinarith
    omega
  constructor
  · refine ⟨3 * m, ?_⟩
    rw [hj, Nat.sub_add_cancel hval]
    ring
  · rw [hj]
    have hev : (3 * (2 ^ (k - 1) * m)) % 2 = 0 := three_mul_even _ _ hPeven
    omega

/-- `citer` 步数可加：`citer (a+b) n = citer a (citer b n)`。 -/
theorem cadd (a b n : Nat) : citer (a + b) n = citer a (citer b n) := by
  induction a with
  | zero => simp [citer]
  | succ a ih =>
    have h1 : a + 1 + b = (a + b) + 1 := by omega
    rw [h1]
    show collatz (citer (a + b) n) = collatz (citer a (citer b n))
    rw [ih]

/-- `jiter` 平移：`jiter (n+1) x = jiter n (jnext x)`。 -/
theorem jiter_shift (n x : Nat) :
    JnextC.jiter (n + 1) x = JnextC.jiter n (JosephusW.jnext x) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have h1 : JnextC.jiter (m + 1 + 1) x = JosephusW.jnext (JnextC.jiter (m + 1) x) := rfl
    have h2 : JnextC.jiter (m + 1) (JosephusW.jnext x) =
        JosephusW.jnext (JnextC.jiter m (JosephusW.jnext x)) := rfl
    rw [h1, h2, ih]

/-- **充分方向（任意 k）**：`2 ^ k | y + 1` 且 `y > 0` 推出 `jiter k y = citer (2k) y`。 -/
theorem suff : ∀ k : Nat, ∀ y : Nat, 0 < y → 2 ^ k ∣ y + 1 →
    JnextC.jiter k y = citer (2 * k) y := by
  intro k
  induction k with
  | zero => intro y hy hdvd; rfl
  | succ n ih =>
    intro y hy hdvd
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      have hodd : y % 2 = 1 := odd_of_pow_dvd 1 y (by omega) (by simpa using hdvd)
      show JnextC.jiter 1 y = citer (2 * 1) y
      show JosephusW.jnext y = collatz (collatz y)
      exact JnextC.jnext_odd y hodd
    · obtain ⟨hdiv, hoddnext⟩ := step_preserves (n + 1) y (by omega) hdvd
      have hdiv2 : 2 ^ n ∣ JosephusW.jnext y + 1 := by
        have hn : n + 1 - 1 = n := by omega
        rwa [hn] at hdiv
      have hypos : 0 < JosephusW.jnext y := by
        unfold JosephusW.jnext
        omega
      have hrec := ih (JosephusW.jnext y) hypos hdiv2
      rw [jiter_shift n y, hrec]
      have hstep : JosephusW.jnext y = collatz (collatz y) :=
        JnextC.jnext_odd y (odd_of_pow_dvd (n + 1) y (by omega) hdvd)
      rw [hstep]
      have h3 : 2 * (n + 1) = 2 * n + 2 := by omega
      rw [h3, cadd (2 * n) 2]
      show citer (2 * n) (collatz (collatz y)) = citer (2 * n) (citer 2 y)
      rfl

end CollatzBridgeSuff

#print axioms CollatzBridgeSuff.step_preserves
#print axioms CollatzBridgeSuff.suff
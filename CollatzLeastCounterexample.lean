import CollatzIterate
import ModSixteenDescent
import CycleMinimal
import Mathlib.Tactic

/-! # 最小反例的轨道形态

这里使用标准映射，奇数一步到 3n+1。最小反例指永远到不了 1 的最小正整数。
最小性只比较正整数。0 的轨道恒为 0，把它包括在内会使正起点的前提矛盾。
正起点的轨道始终为正，若轨道落到更小的数，最小性保证该点能到达 1。 -/

namespace CollatzLeastCounterexample

open CollatzIterate

/-- 迭代可加：`citer (a+b) n = citer b (citer a n)`。 -/
theorem citer_add (a b n : Nat) : citer (a + b) n = citer b (citer a n) := by
  induction b with
  | zero => simp [citer]
  | succ b ih =>
    show collatz (citer (a + b) n) = collatz (citer b (citer a n))
    rw [ih]


/-- 若轨道上某点到达 1，则起点也到达 1。 -/
theorem reaches_of_reaches_iter (n : Nat) (a : Nat)
    (h : ∃ k, citer k (citer a n) = 1) : ∃ k, citer k n = 1 := by
  obtain ⟨k, hk⟩ := h
  exact ⟨a + k, by rw [citer_add]; exact hk⟩

/-- **最小反例的轨道不下探**：隧道上任何一点都不小于 `n`。

纯逻辑，不涉及数论：若某点 `m < n`，则由最小性 `m` 到得了 1，
而原轨道包含该点之后的全部路径，于是 `n` 也到得了 1，矛盾。 -/
theorem least_counterexample_orbit_ge (n : Nat)
    (hn : ¬ ∃ k, citer k n = 1)
    (hmin : ∀ m, 0 < m → m < n → ∃ k, citer k m = 1) :
    ∀ a, n ≤ citer a n := by
  intro a
  by_contra hlt
  have hlt2 : citer a n < n := by omega
  have hpos := CycleMinimal.citer_pos n (Nat.zero_lt_of_lt hlt2) a
  obtain ⟨k, hk⟩ := hmin (citer a n) hpos hlt2
  exact hn (reaches_of_reaches_iter n a ⟨k, hk⟩)

/-- 推论：最小反例不是偶数。

若 `n` 是偶数，一步就到 `n/2 < n`，由最小性 `n/2` 到得了 1，矛盾。 -/
theorem least_counterexample_odd (n : Nat) (hn2 : 2 ≤ n)
    (hn : ¬ ∃ k, citer k n = 1)
    (hmin : ∀ m, 0 < m → m < n → ∃ k, citer k m = 1) :
    n % 2 = 1 := by
  rcases Nat.eq_zero_or_pos (n % 2) with h | h
  · exfalso
    have he : citer 1 n = n / 2 := collatz_even h
    have hhalf : n / 2 < n := by omega
    obtain ⟨k, hk⟩ := hmin (n / 2) (by omega) hhalf
    have hreach : ∃ j, citer j n = 1 := by
      refine ⟨k + 1, ?_⟩
      rw [show k + 1 = 1 + k from by omega, citer_add 1 k]
      rw [show citer 1 n = n / 2 from he]
      exact hk
    exact hn hreach
  · omega

/-- 推论：最小反例走一步后不小于自己，即 `n ≤ (3n+1)/2`。

注意这**不是**矛盾，只是约束。朴素反证在这里断掉，就因为把这条当成了矛盾。 -/
theorem least_counterexample_step_ge (n : Nat)
    (hn : ¬ ∃ k, citer k n = 1)
    (hmin : ∀ m, 0 < m → m < n → ∃ k, citer k m = 1) :
    n ≤ citer 1 n := by
  have := least_counterexample_orbit_ge n hn hmin 1
  exact this


/-- 推论：最小反例不可能 ≡ 1 (mod 4)。

若 n ≡ 1 (mod 4)，则 3n+1 ≡ 0 (mod 4)，两步都除 2，得
`citer 3 n = ((3n+1)/2)/2 = (3n+1)/4`。而 n = 4k+1 给 (3n+1)/4 = 3k+1 < 4k+1。
与「最小反例的轨道不下探」在 a = 3 处矛盾。

所以最小反例必 ≡ 3 (mod 4)。这是所有 2-adic 筛的共同起点：
朴素反证把 `least_counterexample_step_ge` 当成矛盾会断，因为它只给 n ≤ (3n+1)/2。 -/
theorem least_counterexample_mod_four_ne_one (n : Nat) (hn2 : 2 ≤ n)
    (hn : ¬ ∃ k, citer k n = 1)
    (hmin : ∀ m, 0 < m → m < n → ∃ k, citer k m = 1) :
    n % 4 ≠ 1 := by
  intro h4
  have hge := least_counterexample_orbit_ge n hn hmin 3
  have hodd : n % 2 = 1 := by omega
  have h1 : citer 1 n = 3 * n + 1 := collatz_odd hodd
  have he1 : (3 * n + 1) % 2 = 0 := by omega
  have h2 : citer 2 n = (3 * n + 1) / 2 := by
    rw [show 2 = 1 + 1 from rfl, citer_add 1 1, h1]
    exact collatz_even he1
  have he2 : ((3 * n + 1) / 2) % 2 = 0 := by omega
  have h3 : citer 3 n = ((3 * n + 1) / 2) / 2 := by
    rw [show 3 = 2 + 1 from rfl, citer_add 2 1, h2]
    exact collatz_even he2
  have hlt : citer 3 n < n := by rw [h3]; omega
  omega

/-- 推论：最小反例不可能 ≡ 3 (mod 16)。

ModSixteenDescent 给 16m+3 六步降到 9m+2，且对所有 m 严格下降（差 7m+1 > 0，
不需要 m >= 1）。结合最小反例的轨道不下探，n ≡ 3 (mod 16) 直接矛盾。

这条比 least_counterexample_mod_four_ne_one 更强：本文件已证 n 不 ≡ 1 (mod 4)，
即 n mod 16 落在 {3,7,11,15}；这里再排除 3，剩 {7,11,15}。 -/
theorem least_counterexample_mod_sixteen_ne_three (n : Nat) (_hn2 : 2 ≤ n)
    (hn : ¬ ∃ k, citer k n = 1)
    (hmin : ∀ m, 0 < m → m < n → ∃ k, citer k m = 1) :
    n % 16 ≠ 3 := by
  intro h16
  have hge := least_counterexample_orbit_ge n hn hmin 6
  obtain ⟨m, hm⟩ : ∃ m, n = 16 * m + 3 := ⟨n / 16, by omega⟩
  have hlt : citer 6 n < n := by
    rw [hm]
    exact citer_six_sixteen_mul_add_three_lt m
  omega
end CollatzLeastCounterexample

#print axioms CollatzLeastCounterexample.least_counterexample_orbit_ge
#print axioms CollatzLeastCounterexample.least_counterexample_mod_four_ne_one
#print axioms CollatzLeastCounterexample.least_counterexample_mod_sixteen_ne_three

-- 台账按定理全名核对公理依赖。
#print axioms CollatzLeastCounterexample.least_counterexample_odd
#print axioms CollatzLeastCounterexample.least_counterexample_step_ge

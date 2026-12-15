import JOW
import CollatzBridgeNoMeet
import ModFourDescent

/-! Minimal-counterexample lemmas needed by the merge tests. The presentation
uses the standard Collatz clock. See REFERENCES.md for related approaches. -/
namespace LeastCounterexample

open CollatzIterate

/-- `n` 是一个反例：正数且永远到不了 1。 -/
def IsCounterexample (n : Nat) : Prop :=
  0 < n ∧ ∀ k, CollatzIterate.citer k n ≠ 1

/-- `m` 是最小反例：它是反例，且比它小的正数都能到 1。 -/
def IsLeast (m : Nat) : Prop :=
  IsCounterexample m ∧ ∀ n, 0 < n → n < m → ∃ k, CollatzIterate.citer k n = 1

/-- 若存在反例，则存在最小反例（良序的 Nat）。 -/
theorem exists_least (h : ∃ n, IsCounterexample n) : ∃ m, IsLeast m := by
  classical
  obtain ⟨n, hn⟩ := h
  have hex : ∃ m, IsCounterexample m ∧ ∀ j, j < m → ¬ IsCounterexample j := by
    refine ⟨Nat.find (p := IsCounterexample) ⟨n, hn⟩, Nat.find_spec ⟨n, hn⟩, ?_⟩
    intro j hj
    exact Nat.find_min ⟨n, hn⟩ hj
  obtain ⟨m, hmc, hmmin⟩ := hex
  refine ⟨m, hmc, ?_⟩
  intro j hjpos hjlt
  by_contra hne
  exact hmmin j hjlt ⟨hjpos, by
    intro k hk
    exact hne ⟨k, hk⟩⟩

/-- 最小反例不下降：若 `citer k m < m`，则那个更小的数也到不了 1。 -/
theorem least_not_descend (m : Nat) (hm : IsLeast m) :
    ∀ k, ¬ (CollatzIterate.citer k m < m) := by
  intro k hlt
  obtain ⟨hc, hsmall⟩ := hm
  have hpos : 0 < CollatzIterate.citer k m := CycleMinimal.citer_pos m hc.1 k
  obtain ⟨j, hj⟩ := hsmall (CollatzIterate.citer k m) hpos hlt
  exact hc.2 (k + j) (by rw [CycleMod3.citer_add]; exact hj)


/-- 最小反例是奇数：否则一步减半就下降。 -/
theorem least_odd (m : Nat) (hm : IsLeast m) : m % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · exfalso
    have hpos : 0 < m := hm.1.1
    have hd : CollatzIterate.citer 1 m = m / 2 := by
      rw [show CollatzIterate.citer 1 m = CollatzIterate.collatz m from rfl,
          CollatzIterate.collatz_even h]
    have hlt : CollatzIterate.citer 1 m < m := by rw [hd]; omega
    exact least_not_descend m hm 1 hlt
  · exact h

/-- 最小反例不等于 1、3。 -/
theorem least_gt_four (m : Nat) (hm : IsLeast m) : 4 < m := by
  have hpos : 0 < m := hm.1.1
  have h1 : m ≠ 1 := by
    intro h; exact hm.1.2 0 (by rw [h]; rfl)
  have hmod : m % 2 = 1 := least_odd m hm
  by_contra hle
  interval_cases m <;> simp_all
  · exact hm.1.2 7 (by decide)


theorem least_mod_four (m : Nat) (hm : IsLeast m) : m % 4 = 3 := by
  have odd := least_odd m hm
  have big := least_gt_four m hm
  by_contra bad
  have h := citer_three_four_mul_add_one_lt (m / 4) (by omega)
  rw [show 4 * (m / 4) + 1 = m by omega] at h
  exact least_not_descend m hm 3 h

end LeastCounterexample

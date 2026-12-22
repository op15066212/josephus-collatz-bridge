import ChainReading
import CollatzBridgeNoMeet

namespace ChainReading

open Accelerated CollatzIterate

private theorem next_citer {x y : ℕ} (h : Next x y) : ∃ t, 0 < t ∧ citer t x = y := by
  obtain ⟨_, he, _, k, e, _⟩ := h
  rw [TcIter_eq_citer, Tc_eq_collatz_of_even he, ← citer_one, citer_add] at e
  exact ⟨_, by omega, e.symm⟩

private theorem citer_chain {v : ℕ → ℕ} (h : ∀ i, Next (v i) (v (i+1))) (i : ℕ) :
    ∃ t, i ≤ t ∧ citer t (v 0) = v i := by
  induction i with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ i ih =>
    obtain ⟨t, ht, e⟩ := ih
    obtain ⟨s, hs, f⟩ := next_citer (h i)
    exact ⟨s+t, by omega, by rw [← citer_add, e, f]⟩

private theorem citer_one_cycle (t : ℕ) : citer t 1 = 1 ∨ citer t 1 = 2 ∨ citer t 1 = 4 := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    change collatz (citer t 1) = 1 ∨ collatz (citer t 1) = 2 ∨ collatz (citer t 1) = 4
    rcases ih with h | h | h <;> rw [h] <;> decide

private theorem even_unit_entry (n : ℕ) (hn : 0 < n) :
    ∃ t, 0 < citer t n ∧ citer t n % 2 = 0 ∧ citer t n % 3 ≠ 0 := by
  obtain ⟨t, ht⟩ := CollatzBridgeNoMeet.exists_citer_not_mod_three n hn
  by_cases he : citer t n % 2 = 0
  · exact ⟨t, CycleMinimal.citer_pos n hn t, he, ht⟩
  · refine ⟨t+1, CycleMinimal.citer_pos n hn _, ?_⟩
    change collatz (citer t n) % 2 = 0 ∧ collatz (citer t n) % 3 ≠ 0
    rw [collatz_odd (by omega)]
    omega

private theorem chain_from {x : ℕ} (hx : 0 < x) (he : x % 2 = 0) :
    ∃ v : ℕ → ℕ, v 0 = x ∧ ∀ i, Next (v i) (v (i+1)) := by
  let E := {n : ℕ // 0 < n ∧ n % 2 = 0}
  have successor (a : E) : ∃ b : E, Next a.val b.val := by
    obtain ⟨b, h⟩ := next_exists a.property.1 a.property.2
    obtain ⟨t, _, e⟩ := next_citer h
    have hb : 0 < b := e ▸ CycleMinimal.citer_pos a.val a.property.1 t
    exact ⟨⟨b, hb, h.2.2.1⟩, h⟩
  let w : ℕ → E := Nat.rec ⟨x, hx, he⟩ fun _ a => Classical.choose (successor a)
  exact ⟨fun i => (w i).val, rfl, fun i => Classical.choose_spec (successor (w i))⟩

/-- 标准考拉兹猜想等价于：每条可拼接的报三根序列都出现相邻的两个 1。 -/
theorem collatz_iff_root_path_hits_one :
    (∀ n : ℕ, 0 < n → ∃ t, citer t n = 1) ↔
    ∀ r : ℕ → ℕ, (∀ i, Splices (r i) (r (i+1)) (r (i+2))) →
      ∃ i, r i = 1 ∧ r (i+1) = 1 := by
  have h22 : Next 2 2 := by
    exact ⟨by decide, by decide, by decide, 1, by decide, fun i hi => by
      have : i = 0 := by omega
      subst i
      decide⟩
  have h42 : Next 4 2 := ⟨by decide, by decide, by decide, 0, by decide, by simp⟩
  have hroot : root 2 = 1 := by
    rw [root.eq_1 2]
    change root 1 = 1
    rw [root.eq_1 1]
    decide
  constructor
  · intro hc r hr
    obtain ⟨v, ⟨step, _, observed⟩, _⟩ := (root_path_iff r).mp hr
    obtain ⟨t, ht⟩ := hc (v 0) (step 0).1
    obtain ⟨s, hs, he⟩ := citer_chain step t
    have h : v t = citer (s-t) 1 := by
      rw [← ht, citer_add, Nat.sub_add_cancel hs, he]
    have parity := (step t).2.1
    have hv : v t = 2 ∨ v t = 4 := by
      rcases citer_one_cycle (s-t) with h₁ | h₂ | h₄ <;> omega
    have e : v (t+1) = 2 := next_unique (step t) (hv.elim (· ▸ h22) (· ▸ h42))
    have f : v (t+1+1) = 2 := next_unique (step (t+1)) (e.symm ▸ h22)
    exact ⟨t+1, (observed _).symm.trans (e ▸ hroot), (observed _).symm.trans (f ▸ hroot)⟩
  · intro hc n hn
    obtain ⟨t, hp, he, hu⟩ := even_unit_entry n hn
    obtain ⟨v, hv, step⟩ := chain_from hp he
    have units (i : ℕ) : v i % 3 ≠ 0 := by
      induction i with
      | zero => simpa only [hv] using hu
      | succ i ih => exact next_unit (step i) ih
    let r (i : ℕ) := root (v i)
    have hr (i : ℕ) : Splices (r i) (r (i+1)) (r (i+2)) :=
      (root_splice_iff _ _ _).mp ⟨_, _, _, step i, step (i+1), units i, rfl, rfl, rfl⟩
    obtain ⟨i, hi, hj⟩ := hc r hr
    have e := recover (step i) (units i)
    change root (v i) = 1 at hi
    change root (v (i+1)) = 1 at hj
    rw [hi, hj] at e
    obtain ⟨s, _, hs⟩ := citer_chain step i
    refine ⟨1 + (s+t), ?_⟩
    rw [← citer_add, ← citer_add, ← hv, hs, e]
    decide

end ChainReading

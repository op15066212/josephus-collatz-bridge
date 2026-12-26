import PaddedCycleCore

open ChainReading JosephusCircleRecovery JosephusCircleRecovery.CircleCycleNormalization
open PaddedCycleCore

namespace PaddedCycleCatalogue

/-- Partition a word at its last nonzero label. The zero-only case is
separate; neither case relies on truncating any actual orbit. -/
theorem trim_zero_suffix (w : List Nat) :
    (∃ z, w = List.replicate z 0) ∨
      (∃ (p : List Nat) (k z : Nat), w = padded (p ++ [k+1]) z) := by
  induction w with
  | nil => exact Or.inl ⟨0, rfl⟩
  | cons a w ih =>
    rcases ih with ⟨z, rfl⟩ | ⟨p, k, z, h⟩
    · cases a with
      | zero => exact Or.inl ⟨z+1, by rw [List.replicate_succ]⟩
      | succ b => exact Or.inr ⟨[], b, z, rfl⟩
    · exact Or.inr ⟨a::p, k, z, by rw [h]; rfl⟩

theorem zeros_do_not_close (z x : Nat) :
    oddWordCycleStart (List.replicate z 0) ≠ some x := by
  intro h
  cases z with
  | zero =>
    have hn := ((oddWordCycleStart_eq_some _ _).mp h).1
    exact hn rfl
  | succ z =>
    have h' : oddWordCycleStart (padded [0] z) = some x := by
      rwa [List.replicate_succ] at h
    have bad := ((padded_cycle_iff (u := [0]) (by decide) z).mp ⟨x, h'⟩).2.1
    exact (by decide : ¬ 0 < coreExcess [0]) bad

/-- The family of finite checks, indexed by nonempty cores ending in a
positive label, characterizes finite-circle cycle exclusion exactly.
The index family is infinite; the theorem does not say its checks are clear. -/
theorem clears_iff_last_positive_cores :
    (∀ N : Nat, circleOddCycleCheck N = false) ↔
      ∀ (p : List Nat) (k : Nat), finiteCoreCheck (p ++ [k+1]) = false := by
  constructor
  · intro clear p k
    have hu : p ++ [k+1] ≠ [] := by simp
    cases checked : finiteCoreCheck (p ++ [k+1]) with
    | false => rfl
    | true =>
      obtain ⟨z, nontrivial, x, h⟩ := (finiteCoreCheck_iff hu).mp checked
      obtain ⟨N, found⟩ := circle_detects_word nontrivial h
      rw [clear N] at found
      contradiction
  · intro checks N
    cases c : circleOddCycleCheck N with
    | false => rfl
    | true =>
      obtain ⟨_, _, w, x, _, _, _, _, _, nontrivial, h⟩ := word_detects_circle c
      rcases trim_zero_suffix w with ⟨z, hw⟩ | ⟨p, k, z, hw⟩
      · rw [hw] at h
        exact (zeros_do_not_close z x h).elim
      · have ne : p ++ [k+1] ≠ [] := by simp
        rw [hw] at nontrivial h
        have accepted := (finiteCoreCheck_iff ne).mpr ⟨z, nontrivial, x, h⟩
        rw [checks p k] at accepted
        contradiction


end PaddedCycleCatalogue
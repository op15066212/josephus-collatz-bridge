import ChainReadingCollatz
import Mathlib.Data.Nat.Log
open Accelerated
namespace ChainReading

private def terminalWithin (fuel x : ℕ) : Bool :=
  if x == 1 then true else
  match fuel with
  | 0 => false
  | k+1 => terminalWithin k (Tc x)

private theorem terminalWithin_sound {fuel x : ℕ} (he : terminalWithin fuel x = true) :
    ∃ k, TcIter k x = 1 := by
  induction fuel generalizing x with
  | zero =>
    by_cases xx : x = 1
    · exact ⟨0,xx⟩
    · simp [terminalWithin,xx] at he
  | succ k ih =>
    by_cases xx : x = 1
    · exact ⟨0,xx⟩
    · have t : terminalWithin k (Tc x) = true := by simpa [terminalWithin,xx] using he
      obtain ⟨i,e⟩ := ih t
      exact ⟨1+i,by rw [TcIter_add_bridge]; exact e⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem check_floor4096 :
    ((List.range 4095).all (fun i ↦ terminalWithin 150 (i+1))) = true := by
  decide +kernel

theorem forward_small_starts_hit_one {x : ℕ} (xp : 0 < x) (small : x < 4096) :
    ∃ k, TcIter k x = 1 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
  apply terminalWithin_sound (fuel := 150)
  exact List.all_eq_true.mp check_floor4096 i (List.mem_range.mpr (by omega))

private def cycleDepthForOddCount (q : ℕ) : ℕ :=
  Nat.log 2 (3^q) + 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
set_option exponentiation.threshold 3000 in
private theorem check_gain146 :
    ∀ q : Fin 147, 12289^q.val < 2^(cycleDepthForOddCount q.val+12*q.val) := by
  decide +kernel

/-- A return whose positive orbit has not visited 1 must use more than
146 rises and at least 233 accelerated steps. -/
theorem forward_nonterminal_return_clock_bounds {x K : ℕ}
    (xp : 0 < x) (kp : 0 < K) (closed : TcIter K x = x)
    (avoids : ∀ j, TcIter j x ≠ 1) :
    147 ≤ adaptiveRawOrderClock x K-K ∧ 233 ≤ K := by
  have floor : ∀ j < K, 4096 ≤ TcIter j x := by
    intro j _
    by_contra! small
    have pos : 0 < TcIter j x := by
      rw [TcIter_eq_citer]
      exact CycleMinimal.citer_pos x xp _
    obtain ⟨k,hit⟩ := forward_small_starts_hit_one pos small
    exact avoids (j+k) (by rw [TcIter_add_bridge,hit])
  let q := oddCount K x
  have strict : 3^q < 2^K := forward_return_odd_ratio_subcritical xp kp closed
  have multiplier : 2^K*4096^q ≤ 12289^q := by
    have h := forward_oddCount_upper_of_floor floor
    rw [closed] at h
    exact Nat.le_of_mul_le_mul_right h xp
  have depth : cycleDepthForOddCount q ≤ K := by
    have pos : (3:ℕ)^q ≠ 0 := by positivity
    exact Nat.succ_le_of_lt ((Nat.log_lt_iff_lt_pow (by decide : 1 < (2:ℕ)) pos).mpr strict)
  have qlarge : 147 ≤ q := by
    by_contra! small
    have ht := check_gain146 ⟨q,small⟩
    change 12289^q < 2^(cycleDepthForOddCount q+12*q) at ht
    have form : (4096:ℕ)^q = 2^(12*q) := by
      rw [pow_mul]
      rfl
    rw [form,← pow_add] at multiplier
    have p := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.add_le_add_right depth (12*q))
    exact (Nat.not_lt_of_ge (p.trans multiplier)) ht
  have qPow : (3:ℕ)^147 ≤ 3^q := Nat.pow_le_pow_right (by decide) qlarge
  have edge : (2:ℕ)^232 < 3^147 := by decide
  have large : 233 ≤ K := by
    by_contra! small
    have l : (2:ℕ)^K ≤ 2^232 := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.not_lt_of_ge (l.trans (edge.le.trans qPow))) strict
  rw [adaptiveRawOrderClock_eq,Nat.add_sub_cancel_left]
  exact ⟨qlarge,large⟩

private theorem forward_track_index_mod {x K : ℕ} (hk : 0 < K)
    (closed : TcIter K x = x) (j : ℕ) : TcIter j x = TcIter (j%K) x := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases small : j < K
    · rw [Nat.mod_eq_of_lt small]
    · have eq : K+(j-K) = j := by omega
      calc
        TcIter j x = TcIter (K+(j-K)) x := congrArg (fun l ↦ TcIter l x) eq.symm
        _ = TcIter (j-K) x := by rw [TcIter_add_bridge,closed]
        _ = TcIter ((j-K)%K) x := ih (j-K) (by omega)
        _ = TcIter (j%K) x := by
          have md := congrArg (·%K) eq
          rw [Nat.add_mod_left] at md
          rw [md]

/-- It suffices to test the K seat heights in the proposed return, rather
than to assert an infinite avoidance hypothesis. -/
theorem forward_nonterminal_return_window_clock_bounds {x K : ℕ}
    (xp : 0 < x) (kp : 0 < K) (closed : TcIter K x = x)
    (avoids : ∀ j < K, TcIter j x ≠ 1) :
    147 ≤ adaptiveRawOrderClock x K-K ∧ 233 ≤ K :=
  forward_nonterminal_return_clock_bounds xp kp closed (fun j ↦ by
    rw [forward_track_index_mod kp closed j]
    exact avoids _ (Nat.mod_lt j kp))

/-- The two gain inequalities do not by themselves exclude the next
pair of counts. This is arithmetic feasibility, not a cycle witness. -/
theorem forward_clock_bound_gain_boundary :
    (3:ℕ)^147 < 2^233 ∧ (2:ℕ)^233*4096^147 ≤ 12289^147 := by
  set_option exponentiation.threshold 3500 in decide

end ChainReading

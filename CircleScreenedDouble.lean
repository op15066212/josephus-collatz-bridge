import CirclePairedCycleGain

namespace ChainReading
open Accelerated

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem doublePages0 (p : Nat) (hi : p < 4) :
    screenedDescentPage 4096 128 224 p = true := by
  interval_cases p <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem doublePages1 (p : Nat) (lo : 4 ≤ p) (hi : p < 8) :
    screenedDescentPage 4096 128 224 p = true := by
  interval_cases p <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem doublePages2 (p : Nat) (lo : 8 ≤ p) (hi : p < 12) :
    screenedDescentPage 4096 128 224 p = true := by
  interval_cases p <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem doublePages3 (p : Nat) (lo : 12 ≤ p) (hi : p < 16) :
    screenedDescentPage 4096 128 224 p = true := by
  interval_cases p <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem doublePages4 (p : Nat) (lo : 16 ≤ p) (hi : p < 20) :
    screenedDescentPage 4096 128 224 p = true := by
  interval_cases p <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem doublePages5 (p : Nat) (lo : 20 ≤ p) (hi : p < 24) :
    screenedDescentPage 4096 128 224 p = true := by
  interval_cases p <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem doublePages6 (p : Nat) (lo : 24 ≤ p) (hi : p < 28) :
    screenedDescentPage 4096 128 224 p = true := by
  interval_cases p <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem doublePages7 (p : Nat) (lo : 28 ≤ p) (hi : p < 32) :
    screenedDescentPage 4096 128 224 p = true := by
  interval_cases p <;> decide +kernel

/-- Extend the reflected descent screen from the million floor to two million. -/
theorem forward_minimum_avoiding_one_floor2097152 {y : Nat} (pos : 0 < y)
    (least : ∀ j, y ≤ TcIter j y) (avoids : ∀ j, TcIter j y ≠ 1) : 2097152 ≤ y := by
  have pages (p : Nat) (hi : p < 32) : screenedDescentPage 4096 128 224 p = true := by
    by_cases cut0 : p < 4
    · exact doublePages0 p cut0
    by_cases cut1 : p < 8
    · exact doublePages1 p (by omega) cut1
    by_cases cut2 : p < 12
    · exact doublePages2 p (by omega) cut2
    by_cases cut3 : p < 16
    · exact doublePages3 p (by omega) cut3
    by_cases cut4 : p < 20
    · exact doublePages4 p (by omega) cut4
    by_cases cut5 : p < 24
    · exact doublePages5 p (by omega) cut5
    by_cases cut6 : p < 28
    · exact doublePages6 p (by omega) cut6
    exact doublePages7 p (by omega) hi
  exact forward_minimum_avoids_screened_window (by decide) (by decide) pages
    (forward_minimum_avoiding_one_floor1048576 pos least avoids) least
end ChainReading

namespace JosephusCircleRecovery.CircleReduction
open CollatzIterate ChainReading

theorem reaches_one_below_2097152 {n : Nat} (pos : 0 < n) (small : n < 2097152) :
    ∃ t, citer t n = 1 :=
  reaches_one_below_screened_floor pos small
    (fun _ => forward_minimum_avoiding_one_floor2097152)

theorem fits_below_2097152 {n : Nat} (pos : 0 < n) (small : n < 2097152) : Fits n := by
  obtain ⟨t, hit⟩ := reaches_one_below_2097152 pos small
  exact fits_of_reaches_one hit
end JosephusCircleRecovery.CircleReduction

namespace JosephusCircleRecovery.CircleCycleNormalization
open ChainReading

set_option exponentiation.threshold 240000 in
theorem paired_double_conditional_clock {q K : Nat}
    (pos : 0 < q) (strict : 3^q < 2^K)
    (growth : 2^(2*K)*(2097152*2796202)^q ≤ ((3*2097152+1)*(3*2796202+1))^q) :
    5626 ≤ q ∧ 8917 ≤ K := by
  obtain ⟨big, lo, _⟩ := squared_growth_farey
    (A := 1054) (B := 665) (C := 7863) (D := 4961)
    pos (by decide) strict growth (by decide) (by decide) (by decide)
  exact ⟨big, by omega⟩

theorem nontrivial_word_standard_clock_ge_14543 {w : List Nat} {x : Nat}
    (nontrivial : ∃ k ∈ w, k ≠ 1) (found : oddWordCycleStart w = some x) :
    14543 ≤ standardWordClock w := by
  obtain ⟨positive, strict, growth⟩ := screened_word_growth_paired (L := 2097152) (M := 2796202)
    (by decide) (by decide) (by decide)
    (fun _ => forward_minimum_avoiding_one_floor2097152) nontrivial found
  obtain ⟨a,b⟩ := paired_double_conditional_clock positive strict growth
  unfold standardWordClock
  omega

theorem standardCycleClockCheck_clear_before_14543 {B : Nat} (small : B < 14543) :
    standardCycleClockCheck B = false := by
  cases h : standardCycleClockCheck B with
  | false => rfl
  | true =>
    obtain ⟨r, p, odd, big, pos, bound, ret⟩ := (standardCycleClockCheck_iff B).mp h
    obtain ⟨w, x, clk, nontrivial, found⟩ := exact_word_of_nontrivial_return odd big pos ret
    have lower := nontrivial_word_standard_clock_ge_14543 nontrivial found
    unfold standardWordClock at lower
    omega
end JosephusCircleRecovery.CircleCycleNormalization

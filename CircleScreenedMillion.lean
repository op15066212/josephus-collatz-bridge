import CircleScreenedFrontier

namespace ChainReading
open Accelerated

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem millionPage0 (p : Nat) (hi : p < 6) :
    screenedDescentPage 2279 60 183 p = true := by
  interval_cases p <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem millionPage1 (p : Nat) (lo : 6 ≤ p) (hi : p < 12) :
    screenedDescentPage 2279 60 183 p = true := by
  interval_cases p <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem millionPage2 (p : Nat) (lo : 12 ≤ p) (hi : p < 18) :
    screenedDescentPage 2279 60 183 p = true := by
  interval_cases p <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem millionPage3 (p : Nat) (lo : 18 ≤ p) (hi : p < 24) :
    screenedDescentPage 2279 60 183 p = true := by
  interval_cases p <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem millionPage4 (p : Nat) (lo : 24 ≤ p) (hi : p < 30) :
    screenedDescentPage 2279 60 183 p = true := by
  interval_cases p <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem millionTail : screenedDescentPage 4079 17 183 0 = true := by
  decide +kernel

theorem forward_minimum_avoiding_one_floor1048576 {y : Nat} (pos : 0 < y)
    (least : ∀ j, y ≤ TcIter j y) (avoids : ∀ j, TcIter j y ≠ 1) : 1048576 ≤ y := by
  have lo := forward_minimum_avoiding_one_floor583424 pos least avoids
  have pages (p : Nat) (hi : p < 30) : screenedDescentPage 2279 60 183 p = true := by
    by_cases h0 : p < 6
    · exact millionPage0 p h0
    by_cases h1 : p < 12
    · exact millionPage1 p (by omega) h1
    by_cases h2 : p < 18
    · exact millionPage2 p (by omega) h2
    by_cases h3 : p < 24
    · exact millionPage3 p (by omega) h3
    exact millionPage4 p (by omega) hi
  have mid : 1044224 ≤ y :=
    forward_minimum_avoids_screened_window (by decide) (by decide) pages lo least
  have tail (p : Nat) (hi : p < 1) : screenedDescentPage 4079 17 183 p = true := by
    have zero : p = 0 := by omega
    subst p
    exact millionTail
  exact forward_minimum_avoids_screened_window (by decide) (by decide) tail mid least

set_option exponentiation.threshold 50000 in
theorem floor1048576_conditional_clock {q K : Nat} (qpos : 0 < q)
    (strict : 3 ^ q < 2 ^ K) (growth : 2^K * 1048576^q ≤ 3145729^q) :
    2966 ≤ q ∧ 4701 ≤ K := by
  obtain ⟨qbig, lo, _⟩ := floor_growth_farey_transfer
    (L := 1048576) (A := 1054) (B := 665) (C := 3647) (D := 2301)
    qpos (by decide) (by decide) strict growth (by decide) (by decide) (by decide)
  exact ⟨qbig, by omega⟩

end ChainReading

namespace JosephusCircleRecovery.CircleCycleNormalization
open ChainReading

theorem nontrivial_word_standard_clock_ge_7667 {w : List Nat} {x : Nat}
    (nontrivial : ∃ k ∈ w, k ≠ 1) (found : oddWordCycleStart w = some x) :
    7667 ≤ standardWordClock w := by
  obtain ⟨positive, strict, growth⟩ := screened_word_growth (L := 1048576)
    (fun _ => forward_minimum_avoiding_one_floor1048576) nontrivial found
  obtain ⟨oddBound, shortcutBound⟩ := floor1048576_conditional_clock positive strict growth
  unfold standardWordClock
  omega

theorem standardCycleClockCheck_clear_before_7667 {B : Nat} (small : B < 7667) :
    standardCycleClockCheck B = false := by
  cases h : standardCycleClockCheck B with
  | false => rfl
  | true =>
    obtain ⟨r, p, odd, big, pos, bound, ret⟩ := (standardCycleClockCheck_iff B).mp h
    obtain ⟨w, x, clk, nontrivial, found⟩ := exact_word_of_nontrivial_return odd big pos ret
    have lower := nontrivial_word_standard_clock_ge_7667 nontrivial found
    unfold standardWordClock at lower
    omega

end JosephusCircleRecovery.CircleCycleNormalization

namespace JosephusCircleRecovery.CircleReduction
open CollatzIterate ChainReading

theorem reaches_one_below_1048576 {n : Nat} (pos : 0 < n) (small : n < 1048576) :
    ∃ t, citer t n = 1 :=
  reaches_one_below_screened_floor pos small (fun _ => forward_minimum_avoiding_one_floor1048576)

theorem fits_below_1048576 {n : Nat} (pos : 0 < n) (small : n < 1048576) : Fits n := by
  obtain ⟨t, hit⟩ := reaches_one_below_1048576 pos small
  exact fits_of_reaches_one hit

end JosephusCircleRecovery.CircleReduction

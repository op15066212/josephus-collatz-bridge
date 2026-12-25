import CircleCycleNormalization

namespace ChainReading
open Accelerated

/-- Check for a strict drop within a finite shortcut clock. -/
def screenedDropWithin (fuel bound x : Nat) : Bool :=
  if x < bound then true else
  match fuel with
  | 0 => false
  | k + 1 => screenedDropWithin k bound (Tc x)

private theorem screenedDropWithin_sound {fuel bound x : Nat}
    (ok : screenedDropWithin fuel bound x = true) : ∃ j, TcIter j x < bound := by
  induction fuel generalizing x with
  | zero =>
    by_cases small : x < bound
    · exact ⟨0, small⟩
    · simp [screenedDropWithin, small] at ok
  | succ k ih =>
    by_cases small : x < bound
    · exact ⟨0, small⟩
    · have next : screenedDropWithin k bound (Tc x) = true := by
        simpa [screenedDropWithin, small] using ok
      obtain ⟨j, drop⟩ := ih next
      exact ⟨1+j, by rw [TcIter_add_bridge]; exact drop⟩

/-- One page of bounded descent certificates. Only the nineteen
residues surviving the eight-step screen are checked. -/
def screenedDescentPage (base width fuel page : Nat) : Bool :=
  (List.range width).all fun j =>
    seatMinimumResidues8.all fun r =>
      let x := 256 * (base + width * page + j) + r
      screenedDropWithin fuel x x

/-- Reusable transfer from independent verified pages to an interval with no
forward minimum. It has no assumption about cycles or terminal behaviour. -/
theorem forward_minimum_avoids_screened_window {base width pages fuel : Nat}
    (basePos : 0 < base) (widthPos : 0 < width)
    (checked : ∀ p < pages, screenedDescentPage base width fuel p = true)
    {x : Nat} (lo : 256 * base ≤ x)
    (least : ∀ j, x ≤ TcIter j x) :
    256 * (base + width * pages) ≤ x := by
  by_contra! hi
  have mem := seatMinimumResidues8_necessary (by omega : 256 ≤ x) least
  let i := x / 256 - base
  let p := i / width
  let t := i % width
  have form := Nat.mod_add_div i width
  have ht : t < width := Nat.mod_lt _ widthPos
  have qlo : base ≤ x / 256 := by omega
  have qhi : x / 256 < base + width * pages := by omega
  have idea : i < width * pages := by dsimp [i]; omega
  have psmall : p < pages := by
    dsimp [p]
    exact (Nat.div_lt_iff_lt_mul widthPos).mpr (by simpa only [Nat.mul_comm] using idea)
  have repr : 256 * (base + width * p + t) + x % 256 = x := by
    change t + width * p = i at form
    have b : base + width * p + t = x / 256 := by dsimp [i] at form; omega
    rw [b, Nat.add_comm, Nat.mod_add_div]
  have all := checked p psmall
  unfold screenedDescentPage at all
  have witness := List.all_eq_true.mp (List.all_eq_true.mp all t (List.mem_range.mpr ht)) _ mem
  change screenedDropWithin fuel (256 * (base + width*p + t) + x%256)
    (256 * (base + width*p + t) + x%256) = true at witness
  rw [repr] at witness
  obtain ⟨j, drop⟩ := screenedDropWithin_sound witness
  exact (Nat.not_lt_of_ge (least j)) drop


set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem nextFloorPage8 (p : Nat) (lt : p < 8) :
    screenedDescentPage 1292 60 173 p = true := by
  interval_cases p <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem nextFloorPage8to16 (p : Nat) (lo : 8 ≤ p) (hi : p < 16) :
    screenedDescentPage 1292 60 173 p = true := by
  interval_cases p <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem nextFloorPageTail : screenedDescentPage 2252 27 173 0 = true := by
  decide +kernel

theorem forward_minimum_avoiding_one_floor583424 {y : Nat} (pos : 0 < y)
    (least : ∀ j, y ≤ TcIter j y) (avoids : ∀ j, TcIter j y ≠ 1) :
    583424 ≤ y := by
  have lo := forward_minimum_avoiding_one_floor330752 pos least avoids
  have pages (p : Nat) (hi : p < 16) : screenedDescentPage 1292 60 173 p = true := by
    by_cases h : p < 8
    · exact nextFloorPage8 p h
    · exact nextFloorPage8to16 p (by omega) hi
  have mid : 576512 ≤ y :=
    forward_minimum_avoids_screened_window (by decide) (by decide) pages lo least
  have tail (p : Nat) (hi : p < 1) : screenedDescentPage 2252 27 173 p = true := by
    have zero : p = 0 := by omega
    subst p
    exact nextFloorPageTail
  exact forward_minimum_avoids_screened_window (by decide) (by decide) tail mid least

set_option exponentiation.threshold 35000 in
theorem floor583288_conditional_clock {q K : Nat} (qpos : 0 < q)
    (strict : 3 ^ q < 2 ^ K) (growth : 2^K * 583288^q ≤ 1749865^q) :
    2301 ≤ q ∧ 3647 ≤ K := by
  obtain ⟨qbig, lo, _⟩ := floor_growth_farey_transfer
    (L := 583288) (A := 1054) (B := 665) (C := 2593) (D := 1636)
    qpos (by decide) (by decide) strict growth (by decide) (by decide) (by decide)
  exact ⟨qbig, by omega⟩

end ChainReading

namespace JosephusCircleRecovery.CircleCycleNormalization

open CollatzIterate ChainReading Accelerated

/-- A lower bound on the least state of a nonterminal shortcut orbit is
valid at every point of an accepted nontrivial word. The exact accelerated
counts therefore satisfy the two integer growth inequalities at that floor. -/
theorem screened_word_growth {L : Nat}
    (screen : ∀ x, 0 < x → (∀ j, x ≤ TcIter j x) → (∀ j, TcIter j x ≠ 1) → L ≤ x)
    {w : List Nat} {x : Nat} (nontrivial : ∃ k ∈ w, k ≠ 1)
    (found : oddWordCycleStart w = some x) :
    0 < w.sum ∧ 3^w.sum < 2^(w.length + w.sum) ∧
      2^(w.length + w.sum) * L^w.sum ≤ (3*L+1)^w.sum := by
  obtain ⟨ne, pos, even, path⟩ := (oddWordCycleStart_eq_some w x).mp found
  obtain ⟨k, km, kn⟩ := nontrivial
  have x2 : x ≠ 2 := fun eq => kn ((oddWordPath_two_iff_all_one w).mp (eq ▸ path) k km)
  have avoids (t : Nat) : citer t x ≠ 1 := fun hit =>
    x2 (closedOddWord_eq_two_of_hits_one ne even path ⟨t, hit⟩)
  let K := w.length + w.sum
  have Kp : 0 < K := by
    have l := List.length_pos_iff.mpr ne
    dsimp [K]
    omega
  obtain ⟨closed, exactCount⟩ := word_shortcut_counts path
  change TcIter K x = x at closed
  change Accelerated.oddCount K x = w.sum at exactCount
  have floor (j : Nat) : L ≤ TcIter j x := by
    rw [TcIter_eq_citer]
    exact CircleReduction.screened_floor_along_orbit_avoiding_one screen pos avoids _
  have strict := forward_return_odd_ratio_subcritical pos Kp closed
  have growth := forward_oddCount_upper_of_floor (fun j (_ : j < K) => floor j)
  rw [closed, exactCount] at growth
  rw [exactCount] at strict
  have gain : 2^K * L^w.sum ≤ (3*L+1)^w.sum := Nat.le_of_mul_le_mul_right growth pos
  have positive : 0 < w.sum := by
    by_contra! zero
    have z : w.sum = 0 := by omega
    have lower : (2 : Nat)^1 ≤ 2^K := Nat.pow_le_pow_right (by decide) (by omega)
    simp [z] at gain
    simp at lower
    omega
  exact ⟨positive, strict, gain⟩

theorem nontrivial_word_standard_clock_ge_5948 {w : List Nat} {x : Nat}
    (nontrivial : ∃ k ∈ w, k ≠ 1) (found : oddWordCycleStart w = some x) :
    5948 ≤ standardWordClock w := by
  obtain ⟨positive, strict, growth⟩ := screened_word_growth (L := 583288)
    (fun x pos least avoids => (by decide : 583288 ≤ 583424).trans
      (forward_minimum_avoiding_one_floor583424 pos least avoids)) nontrivial found
  obtain ⟨oddBound, shortcutBound⟩ := floor583288_conditional_clock positive strict growth
  unfold standardWordClock
  omega

/-- Finite period exclusion for all seeds. It does not assert that all
positive orbits stay in a circle or exclude returns above this clock. -/
theorem standardCycleClockCheck_clear_before_5948 {B : Nat} (small : B < 5948) :
    standardCycleClockCheck B = false := by
  cases h : standardCycleClockCheck B with
  | false => rfl
  | true =>
    obtain ⟨r, p, odd, big, pos, bound, ret⟩ := (standardCycleClockCheck_iff B).mp h
    obtain ⟨w, x, clk, nontrivial, found⟩ := exact_word_of_nontrivial_return odd big pos ret
    have lower := nontrivial_word_standard_clock_ge_5948 nontrivial found
    unfold standardWordClock at lower
    omega

end JosephusCircleRecovery.CircleCycleNormalization

namespace JosephusCircleRecovery.CircleReduction

open CollatzIterate ChainReading

theorem reaches_one_below_583424 {n : Nat} (pos : 0 < n) (small : n < 583424) :
    ∃ t, citer t n = 1 :=
  reaches_one_below_screened_floor pos small (fun _ => forward_minimum_avoiding_one_floor583424)

theorem fits_below_583424 {n : Nat} (pos : 0 < n) (small : n < 583424) : Fits n := by
  obtain ⟨t, hit⟩ := reaches_one_below_583424 pos small
  exact fits_of_reaches_one hit

def middle287 : AffineMeeting.Certificate :=
  ⟨⟨512, 287⟩, ⟨486, 273⟩, [true, false, true, false, true, false, true, false, true, false, false, true, false, false],
    [true]⟩

def middle411 : AffineMeeting.Certificate :=
  ⟨⟨512, 411⟩, ⟨288, 231⟩, [true, false, true, false, false, true, false, true, false, true, false, true, false, false],
    [true, false, true, false, true, false, false, true]⟩

def middle487 : AffineMeeting.Certificate :=
  ⟨⟨512, 487⟩, ⟨432, 411⟩, [true, false, true, false, true, false, false, true, false, true, false, true, false, false],
    [true, false, true, false, false, true]⟩

theorem middle_all_checked :
    middle287.check = true ∧ middle411.check = true ∧ middle487.check = true := by decide

/-- A verified affine meeting transfers reaching one from the smaller
seed, including when the larger seed is outside a contiguous verified range. -/
theorem reaches_one_of_affine {c : AffineMeeting.Certificate} (checked : c.check = true)
    (q : Nat) (smaller : ∃ t, citer t (c.small.eval q) = 1) :
    ∃ t, citer t (c.large.eval q) = 1 :=
  CollatzBridgeNoMeet.reaches_one_of_common_iterate _ _ _ _ ((c.sound checked q).2.2.2) smaller

/-- Each of these exact residue classes reduces at every parameter, with
no bound on the input. Termination is only propagated from verified children. -/
theorem middle_residues_reduce {x : Nat}
    (which : x % 512 = 287 ∨ x % 512 = 411 ∨ x % 512 = 487) :
    ∃ m, Reduces x m := by
  have h := Nat.mod_add_div x 512
  rcases which with r | r | r
  · have xeq : x = 512 * (x / 512) + 287 := by omega
    rw [xeq]
    exact ⟨_, reduces_of_affine (c := middle287) middle_all_checked.1 _⟩
  · have xeq : x = 512 * (x / 512) + 411 := by omega
    rw [xeq]
    exact ⟨_, reduces_of_affine (c := middle411) middle_all_checked.2.1 _⟩
  · have xeq : x = 512 * (x / 512) + 487 := by omega
    rw [xeq]
    exact ⟨_, reduces_of_affine (c := middle487) middle_all_checked.2.2 _⟩

theorem middle287_reaches_one_beyond_frontier (q : Nat) (hq : q ≤ 1199) :
    ∃ t, citer t (512*q+287) = 1 := by
  apply reaches_one_of_affine (c := middle287) middle_all_checked.1 q
  change ∃ t, citer t (486*q+273) = 1
  exact reaches_one_below_583424 (by omega) (by omega)

theorem middle411_reaches_one_beyond_frontier (q : Nat) (hq : q ≤ 2024) :
    ∃ t, citer t (512*q+411) = 1 := by
  apply reaches_one_of_affine (c := middle411) middle_all_checked.2.1 q
  change ∃ t, citer t (288*q+231) = 1
  exact reaches_one_below_583424 (by omega) (by omega)

theorem middle487_reaches_one_beyond_frontier (q : Nat) (hq : q ≤ 1349) :
    ∃ t, citer t (512*q+487) = 1 := by
  apply reaches_one_of_affine (c := middle487) middle_all_checked.2.2 q
  change ∃ t, citer t (432*q+411) = 1
  exact reaches_one_below_583424 (by omega) (by omega)

/-- A second reduction is possible on a subprogression of the 411 class:
its smaller seed is on the verified 487 progression. -/
theorem middle411_reaches_one_two_meetings (u : Nat) (hu : u ≤ 149) :
    ∃ t, citer t (512*(16*u+8)+411) = 1 := by
  apply reaches_one_of_affine (c := middle411) middle_all_checked.2.1 (16*u+8)
  change ∃ t, citer t (288*(16*u+8)+231) = 1
  rw [show 288*(16*u+8)+231 = 512*(9*u+4)+487 by omega]
  exact middle487_reaches_one_beyond_frontier _ (by omega)

/-- The other composition sends the indicated 487 subprogression into
the verified 411 progression. -/
theorem middle487_reaches_one_two_meetings (u : Nat) (hu : u ≤ 74) :
    ∃ t, citer t (512*(32*u)+487) = 1 := by
  apply reaches_one_of_affine (c := middle487) middle_all_checked.2.2 (32*u)
  change ∃ t, citer t (432*(32*u)+411) = 1
  rw [show 432*(32*u)+411 = 512*(27*u)+411 by omega]
  exact middle411_reaches_one_beyond_frontier _ (by omega)

end JosephusCircleRecovery.CircleReduction

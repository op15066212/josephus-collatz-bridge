import CircleScreenedDouble

/-! Exact arithmetic and a complete finite padding check for a fixed folded core. -/

open ChainReading CollatzIterate

namespace PaddedCycleCore

def padded (u : List Nat) (z : Nat) : List Nat := u ++ List.replicate z 0

/-- The affine constant in the unshifted even coordinate. -/
def coreExcess (u : List Nat) : Nat :=
  oddWordOffset u + 2*oddWordGain u - 2*oddWordDen u

def paddedDen (u : List Nat) (z : Nat) : Nat := oddWordDen u * 2^z

def gap (u : List Nat) (z : Nat) : Nat := paddedDen u z - oddWordGain u

private theorem zeros_data (z : Nat) :
    oddWordGain (List.replicate z 0) = 1 ∧
    oddLabelWordClock (List.replicate z 0) = z ∧
    oddWordOffset (List.replicate z 0) + 2 = 2*(2:Nat)^z := by
  induction z with
  | zero => decide
  | succ z ih =>
    obtain ⟨g, d, c⟩ := ih
    rw [List.replicate_succ]
    refine ⟨?_, ?_, ?_⟩
    · unfold oddWordGain at *
      simpa only [List.sum_cons, Nat.zero_add] using g
    · change 0+1+oddLabelWordClock (List.replicate z 0) = z+1
      omega
    · rw [oddWordOffset, g, pow_succ]
      norm_num
      omega

theorem padding_affine (u : List Nat) (z : Nat) :
    oddWordGain (padded u z) = oddWordGain u ∧
    oddWordDen (padded u z) = paddedDen u z ∧
    oddWordOffset (padded u z) + 2*oddWordDen u =
      oddWordOffset u + 2*paddedDen u z := by
  obtain ⟨gain, clock, off⟩ := zeros_data z
  refine ⟨?_, ?_, ?_⟩
  · rw [padded, oddWordGain_append, gain, Nat.mul_one]
  · unfold padded paddedDen
    rw [oddWordDen_append]
    congr 1
    unfold oddWordDen
    rw [clock]
  · unfold padded paddedDen
    rw [oddWordOffset_append, gain, Nat.one_mul]
    have hh := congrArg (fun i : Nat => oddWordDen u*i) off
    change oddWordDen u*(oddWordOffset (List.replicate z 0)+2) =
      oddWordDen u*(2*2^z) at hh
    rw [Nat.mul_add] at hh
    calc
      oddWordOffset u + oddWordDen u*oddWordOffset (List.replicate z 0) + 2*oddWordDen u =
        oddWordOffset u + (oddWordDen u*oddWordOffset (List.replicate z 0) + oddWordDen u*2) := by ring
      _ = oddWordOffset u + oddWordDen u*(2*2^z) := by rw [hh]
      _ = oddWordOffset u + 2*(oddWordDen u*2^z) := by ring

private theorem padded_nonempty {u : List Nat} (hu : u ≠ []) (z : Nat) :
    padded u z ≠ [] := by
  cases u with
  | nil => contradiction
  | cons k w => simp [padded]

/-- Padding changes the denominator, but not the unshifted numerator
of the fixed-point equation. The legally returned start is kept explicit. -/
theorem padded_start_iff {u : List Nat} (hu : u ≠ []) (z x : Nat) :
    oddWordCycleStart (padded u z) = some x ↔
      0 < x ∧ x % 2 = 0 ∧ oddWordGain u < paddedDen u z ∧
        gap u z*x = coreExcess u := by
  obtain ⟨g, D, off⟩ := padding_affine u z
  constructor
  · intro h
    obtain ⟨ne, xp, xe, path⟩ := (oddWordCycleStart_eq_some _ _).mp h
    have affine := (oddWordPath_closed_iff _ xp xe).mp path
    rw [g, D] at affine
    have positive := oddWordOffset_pos ne
    have gt : oddWordGain u < paddedDen u z := by
      by_contra! le
      have hle := Nat.mul_le_mul_right (x+2) le
      omega
    have dadd : gap u z+oddWordGain u = paddedDen u z := Nat.sub_add_cancel gt.le
    have mul := congrArg (fun n : Nat => n*(x+2)) dadd
    change (gap u z+oddWordGain u)*(x+2) = paddedDen u z*(x+2) at mul
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm (gap u z) 2] at mul
    refine ⟨xp, xe, gt, ?_⟩
    unfold coreExcess
    omega
  · rintro ⟨xp, xe, gt, eq⟩
    have dadd : gap u z+oddWordGain u = paddedDen u z := Nat.sub_add_cancel gt.le
    have dp : 0 < gap u z := Nat.sub_pos_of_lt gt
    have ep : 0 < coreExcess u := eq ▸ Nat.mul_pos dp xp
    have comp : 2*oddWordDen u ≤ oddWordOffset u + 2*oddWordGain u := by
      unfold coreExcess at ep
      omega
    have eadd : coreExcess u+2*oddWordDen u = oddWordOffset u+2*oddWordGain u :=
      Nat.sub_add_cancel comp
    have hg : gap u z*(x+2) = oddWordOffset (padded u z) := by
      rw [Nat.mul_add, Nat.mul_comm (gap u z) 2]
      omega
    refine (oddWordCycleStart_eq_some _ _).mpr ⟨padded_nonempty hu z, xp, xe, ?_⟩
    apply (oddWordPath_closed_iff _ xp xe).mpr
    rw [g, D, ← dadd, Nat.add_mul, hg, Nat.add_comm]

private theorem gain_odd (u : List Nat) : oddWordGain u % 2 = 1 := by
  unfold oddWordGain
  generalize u.sum = k
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem den_even {u : List Nat} (hu : u ≠ []) : oddWordDen u % 2 = 0 := by
  cases u with
  | nil => contradiction
  | cons k u =>
    have e : oddLabelWordClock (k :: u) = (k+oddLabelWordClock u)+1 := by
      change k+1+oddLabelWordClock u = _
      omega
    rw [oddWordDen, e, pow_succ, Nat.mul_mod]
    simp

private theorem excess_even (u : List Nat) : coreExcess u % 2 = 0 := by
  have he : oddWordOffset u % 2 = 0 := by
    cases u with
    | nil => decide
    | cons k w =>
      rw [oddWordOffset, pow_succ, Nat.mul_comm ((2:Nat)^k) 2]
      simp [Nat.mul_mod]
  unfold coreExcess
  omega

/-- A single arithmetic test is exact: positivity and every branch's
parity are recovered through the existing affine legality theorem. -/
theorem padded_cycle_iff {u : List Nat} (hu : u ≠ []) (z : Nat) :
    (∃ x, oddWordCycleStart (padded u z) = some x) ↔
      oddWordGain u < paddedDen u z ∧ 0 < coreExcess u ∧ gap u z ∣ coreExcess u := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨xp, _, gt, eq⟩ := (padded_start_iff hu z x).mp hx
    exact ⟨gt, eq ▸ Nat.mul_pos (Nat.sub_pos_of_lt gt) xp, x, eq.symm⟩
  · rintro ⟨gt, ep, x, eq⟩
    have xp : 0 < x := by
      by_contra! no
      have zero : x = 0 := by omega
      rw [zero, Nat.mul_zero] at eq
      omega
    have D : paddedDen u z % 2 = 0 := by
      unfold paddedDen
      rw [Nat.mul_mod, den_even hu]
      simp
    have dadd : gap u z+oddWordGain u = paddedDen u z := Nat.sub_add_cancel gt.le
    have remainder := congrArg (fun n : Nat => n % 2) dadd
    change (gap u z+oddWordGain u) % 2 = paddedDen u z % 2 at remainder
    rw [Nat.add_mod, gain_odd, D] at remainder
    have dOdd : gap u z % 2 = 1 := by omega
    have rem := congrArg (fun n : Nat => n % 2) eq
    change coreExcess u % 2 = (gap u z*x) % 2 at rem
    rw [excess_even, Nat.mul_mod, dOdd] at rem
    have xe : x % 2 = 0 := by omega
    exact ⟨x, (padded_start_iff hu z x).mpr ⟨xp, xe, gt, eq.symm⟩⟩

theorem padded_den_bound {u : List Nat} (hu : u ≠ []) {z x M : Nat}
    (Mpos : 0 < M) (floor : M ≤ x) (h : oddWordCycleStart (padded u z) = some x) :
    paddedDen u z ≤ oddWordGain u + coreExcess u / M := by
  obtain ⟨_, _, gt, eq⟩ := (padded_start_iff hu z x).mp h
  have le : gap u z*M ≤ coreExcess u := by
    rw [← eq]
    exact Nat.mul_le_mul_left _ floor
  have bound := (Nat.le_div_iff_mul_le Mpos).mpr le
  have dadd : gap u z+oddWordGain u = paddedDen u z := Nat.sub_add_cancel gt.le
  omega

theorem nontrivial_cycle_start_floor {w : List Nat} {x : Nat}
    (nontrivial : ∃ k ∈ w, k ≠ 1) (h : oddWordCycleStart w = some x) :
    2097152 ≤ x := by
  obtain ⟨ne, xp, xe, path⟩ := (oddWordCycleStart_eq_some _ _).mp h
  by_contra! small
  obtain ⟨k, km, kn⟩ := nontrivial
  have hit := JosephusCircleRecovery.CircleReduction.reaches_one_below_2097152 xp small
  have x2 := closedOddWord_eq_two_of_hits_one ne xe path hit
  exact kn ((oddWordPath_two_iff_all_one w).mp (x2 ▸ path) k km)

theorem padded_den_bound_screened {u : List Nat} (hu : u ≠ []) {z x : Nat}
    (nontrivial : ∃ k ∈ padded u z, k ≠ 1)
    (h : oddWordCycleStart (padded u z) = some x) :
    paddedDen u z ≤ oddWordGain u + coreExcess u / 2097152 :=
  padded_den_bound hu (by decide) (nontrivial_cycle_start_floor nontrivial h) h

/-- For a nontrivial core with small unshifted numerator, no zero suffix
of any length can create a genuine closed word. -/
theorem small_core_excludes_all_padding {u : List Nat}
    (nontrivial : ∃ k ∈ u, k ≠ 1) (small : coreExcess u < 2097152)
    (z x : Nat) : oddWordCycleStart (padded u z) ≠ some x := by
  intro h
  obtain ⟨k, km, kn⟩ := nontrivial
  have hu : u ≠ [] := by intro eq; simp [eq] at km
  have bound := padded_den_bound_screened hu ⟨k, List.mem_append_left _ km, kn⟩ h
  have gt := ((padded_start_iff hu z x).mp h).2.2.1
  rw [Nat.div_eq_of_lt small, Nat.add_zero] at bound
  exact (not_le_of_gt gt) bound

theorem sample_two_runs_all_padding (z x : Nat) :
    oddWordCycleStart (padded [2,2] z) ≠ some x :=
  small_core_excludes_all_padding ⟨2, by simp, by decide⟩ (by decide) z x

theorem coreExcess_le_count_bound {u : List Nat} (hu : u ≠ []) :
    coreExcess u ≤ 2^u.length * 3^u.sum - oddWordDen u := by
  have off := oddWordOffset_le_den_add_gain u
  have len : 1 ≤ u.length := List.length_pos_iff.mpr hu
  have two : 2 ≤ (2:Nat)^u.length :=
    Nat.pow_le_pow_right (show 0 < (2:Nat) by decide) len
  have eq : ((2:Nat)^u.length-2)*oddWordGain u + 2*oddWordGain u =
      2^u.length*oddWordGain u := by
    rw [← Nat.add_mul, Nat.sub_add_cancel two]
  unfold coreExcess
  rw [← show oddWordGain u = 3^u.sum from rfl]
  omega

theorem short_core_excludes_all_padding {u : List Nat}
    (nontrivial : ∃ k ∈ u, k ≠ 1)
    (budget : 2^u.length*3^u.sum - oddWordDen u < 2097152)
    (z x : Nat) : oddWordCycleStart (padded u z) ≠ some x := by
  obtain ⟨k, km, kn⟩ := nontrivial
  have hu : u ≠ [] := by intro eq; simp [eq] at km
  exact small_core_excludes_all_padding ⟨k, km, kn⟩
    (lt_of_le_of_lt (coreExcess_le_count_bound hu) budget) z x

/-- Every possible padding count of a nontrivial cycle is at most this
natural logarithm. A core with proposed padding zero is still checked. -/
def maxZeroTail (u : List Nat) : Nat :=
  ((oddWordGain u + coreExcess u/2097152)/oddWordDen u).log2

theorem zero_tail_le_screened_budget {u : List Nat} (hu : u ≠ []) {z x : Nat}
    (nontrivial : ∃ k ∈ padded u z, k ≠ 1)
    (h : oddWordCycleStart (padded u z) = some x) : z ≤ maxZeroTail u := by
  have hd : 0 < oddWordDen u := by unfold oddWordDen; positivity
  have den := padded_den_bound_screened hu nontrivial h
  unfold paddedDen at den
  have pow : (2:Nat)^z ≤ (oddWordGain u + coreExcess u/2097152)/oddWordDen u :=
    (Nat.le_div_iff_mul_le hd).mpr (by rwa [Nat.mul_comm])
  have pos : 0 < (oddWordGain u + coreExcess u/2097152)/oddWordDen u :=
    lt_of_lt_of_le (by positivity) pow
  exact (Nat.le_log2 (Nat.ne_of_gt pos)).mpr pow

def coreCandidate (u : List Nat) (z : Nat) : Bool :=
  (padded u z).any (fun k => decide (k ≠ 1)) &&
    (oddWordCycleStart (padded u z)).isSome

theorem coreCandidate_iff (u : List Nat) (z : Nat) :
    coreCandidate u z = true ↔
      (∃ k ∈ padded u z, k ≠ 1) ∧ ∃ x, oddWordCycleStart (padded u z) = some x := by
  simp [coreCandidate, Bool.and_eq_true, List.any_eq_true, Option.isSome_iff_exists]

def finiteCoreCheck (u : List Nat) : Bool :=
  (List.range (maxZeroTail u + 1)).any (coreCandidate u)

/-- A finite check decides all padding counts of a fixed nonempty core.
This does not bound the set of cores. -/
theorem finiteCoreCheck_iff {u : List Nat} (hu : u ≠ []) :
    finiteCoreCheck u = true ↔
      ∃ z, (∃ k ∈ padded u z, k ≠ 1) ∧ ∃ x, oddWordCycleStart (padded u z) = some x := by
  simp only [finiteCoreCheck, List.any_eq_true, List.mem_range, coreCandidate_iff]
  constructor
  · rintro ⟨z, _, nontrivial, x, accepted⟩
    exact ⟨z, nontrivial, x, accepted⟩
  · rintro ⟨z, nontrivial, x, accepted⟩
    have le := zero_tail_le_screened_budget hu nontrivial accepted
    exact ⟨z, by omega, nontrivial, x, accepted⟩

theorem padded_fixtures :
    oddWordCycleStart (padded [1] 0) = some 2 ∧
    finiteCoreCheck [1] = false ∧ finiteCoreCheck [2,2] = false := by decide



end PaddedCycleCore
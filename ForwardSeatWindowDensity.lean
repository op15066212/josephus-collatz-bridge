import ForwardSeatDescentThreshold

/-! Finite counting consequences of the seat-order clock.
These bounds do not establish eventual descent for every starting height. -/
namespace ChainReading
open Accelerated Finset

/-- Indices in a complete binary-residue block with no strict descent
during the first K accelerated steps. -/
def seatNonDroppingIndices (a d K : ℕ) : Finset ℕ :=
  (range (2^K)).filter (fun i ↦ ∀ j < K+1, a+d*i ≤ TcIter j (a+d*i))

/-- No descent forces an excess of odd steps, recorded by the seat clock. -/
theorem seatWindow_no_drop_clock_large {x n : ℕ} (floor : 147 ≤ x) (hn : 0 < n)
    (noDrop : ∀ j < 8*n+1, x ≤ TcIter j x) :
    13*n < adaptiveRawOrderClock x (8*n) := by
  have strict : 17*(8*n) < 27*oddCount (8*n) x := by
    by_contra! h
    have fit := (forward_seventeen_twentysevenths_exact_floor 147).mpr le_rfl
    obtain ⟨j,_,bound,drop⟩ := forward_descent_of_ratio (by omega : 0 < x) floor
      (by omega : 0 < 8*n) fit h
    exact (Nat.not_lt_of_ge (noDrop j (by omega))) drop
  rw [adaptiveRawOrderClock_eq]
  omega

/-- In any full block of 2^(8n) starts in an odd-step progression above
146, the fraction with no descent in the first 8n steps is at most
(6561/8192)^n / 2. This is a finite block estimate. -/
theorem seatWindow_no_drop_count (a d n : ℕ) (floor : 147 ≤ a) (odd : d%2=1)
    (hn : 0 < n) :
    (seatNonDroppingIndices a d (8*n)).card * (2*8192^n) ≤ 6561^n * 2^(8*n) := by
  let K := 8*n
  let S := seatNonDroppingIndices a d K
  have inside : S ⊆ range (2^K) := filter_subset _ _
  have lower (i : ℕ) (hi : i ∈ S) : 5*n+1 ≤ oddCount K (a+d*i) := by
    have h := (Finset.mem_filter.mp hi).2
    have px : 147 ≤ a+d*i := floor.trans (Nat.le_add_right ..)
    have c := seatWindow_no_drop_clock_large px hn h
    rw [adaptiveRawOrderClock_eq] at c
    change 13*n < 8*n+oddCount K (a+d*i) at c
    omega
  have cap : S.card * 2^(5*n+1) ≤ 3^K := by
    calc
      _ = ∑ _i ∈ S, 2^(5*n+1) := by simp
      _ ≤ ∑ i ∈ S, 2^oddCount K (a+d*i) :=
        sum_le_sum (fun i hi ↦ Nat.pow_le_pow_right (by decide) (lower i hi))
      _ ≤ ∑ i ∈ range (2^K), 2^oddCount K (a+d*i) :=
        sum_le_sum_of_subset_of_nonneg inside (fun _ _ _ ↦ Nat.zero_le _)
      _ = _ := OrbitMass.progression_moment K a d odd
  have prod : (2:ℕ)^(5*n+1)*2^(8*n) = 2*8192^n := by
    rw [← pow_add,show 5*n+1+8*n = 1+13*n by omega,pow_add,pow_mul]
    rfl
  have right : (3:ℕ)^K = 6561^n := by dsimp [K]; rw [pow_mul]; rfl
  have h := Nat.mul_le_mul_right (2^(8*n)) cap
  rw [mul_assoc,prod,right] at h
  exact h

/-- For every horizon, some positive start above 146 has no descent
in that horizon. The start can change with the horizon. -/
theorem seatWindow_no_uniform_deadline (K : ℕ) :
    ∃ x ≥ 147, ∀ j ≤ K, x ≤ TcIter j x := by
  obtain ⟨r,⟨_,parity⟩,_⟩ := forward_parity_word_canonical K (fun _ ↦ 1)
    (fun _ _ ↦ by decide)
  let x := r+2^K*147
  have wp (i : ℕ) (hi : i < K) : TcIter i x%2=1 :=
    ((forward_shift_word_affine r K 147).1 i hi).symm.trans (parity i hi)
  have c : 1 ≤ (2:ℕ)^K := Nat.succ_le_of_lt (by positivity)
  have h : 147 ≤ 2^K*147 := by simpa only [one_mul] using Nat.mul_le_mul_right 147 c
  refine ⟨x,h.trans (Nat.le_add_left ..),?_⟩
  intro j hj
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    have p := wp j (by omega)
    rw [TcIter_succ]
    apply (ih (by omega)).trans
    unfold Tc
    rw [ite_eq_right (by omega : ¬ TcIter j x%2=0)]
    omega

/-- On every positive aligned block of 256 consecutive starts, the
exact eight-step non-descent count is 19. -/
theorem seatWindow_eight_aligned_count (t : ℕ) (ht : 0 < t) :
    (seatNonDroppingIndices (256*t) 1 8).card = 19 := by
  have sets : seatNonDroppingIndices (256*t) 1 8 = seatMinimumResidues8.toFinset := by
    ext i
    simp only [seatNonDroppingIndices,mem_filter,mem_range,one_mul,List.mem_toFinset]
    constructor
    · rintro ⟨hi,w⟩
      have i256 : i < 256 := hi
      apply (seatMinimumResidues8_iff_no_lift_descent i256 ht).mpr
      intro j hj
      simpa only [Nat.add_comm i (256*t)] using w j (by omega)
    · intro h
      have i256 : i < 256 := List.mem_range.mp (List.mem_filter.mp h).1
      refine ⟨i256,fun j hj ↦ ?_⟩
      simpa only [Nat.add_comm i (256*t)] using
        (seatMinimumResidues8_iff_no_lift_descent i256 ht).mp h j (by omega)
  rw [sets]
  decide +kernel

/-- Weighted odd/even counting at the clock's certified 17/27 boundary.
This estimates complete progression blocks; it makes no uniform
claim for individual orbits. -/
theorem seatWindow_weighted_no_drop_count (a d n : ℕ) (floor : 147 ≤ a) (odd : d%2=1)
    (hn : 0 < n) :
    (seatNonDroppingIndices a d (27*n)).card * (17*(10^10*17^17)^n) ≤ 10*27^(27*n) := by
  let K := 27*n
  let S := seatNonDroppingIndices a d K
  have inside : S ⊆ range (2^K) := filter_subset _ _
  have lower (i : ℕ) (hi : i ∈ S) : 17*n+1 ≤ oddCount K (a+d*i) := by
    have w := (mem_filter.mp hi).2
    have px : 147 ≤ a+d*i := floor.trans (Nat.le_add_right ..)
    by_contra! h
    have fit := (forward_seventeen_twentysevenths_exact_floor 147).mpr le_rfl
    have few : 27*oddCount K (a+d*i) ≤ 17*K := by dsimp [K] at h ⊢; omega
    obtain ⟨j,_,bound,drop⟩ := forward_descent_of_ratio (by omega : 0 < a+d*i)
      px (by dsimp [K]; omega) fit few
    exact (Nat.not_lt_of_ge (w j (by omega))) drop
  have cap := OrbitMass.progression_weighted_tail a d K (17*n+1) 10 17 odd (by decide)
    S inside lower
  have exp : K-(17*n+1)+1 = 10*n := by dsimp [K]; omega
  have rescale : (10:ℕ)*(10^(K-(17*n+1))*17^(17*n+1)) =
      17*(10^10*17^17)^n := by
    rw [pow_succ 17 (17*n), mul_pow,← pow_mul,← pow_mul,← exp, pow_succ 10 (K-(17*n+1))]
    ac_rfl
  have out := Nat.mul_le_mul_left 10 cap
  rw [mul_left_comm 10,rescale] at out
  exact out

/-- The fraction not dropping in the first 27n accelerated steps is
at most (10/17)*(2/5)^n in a full block of 2^(27n) starts. -/
theorem seatWindow_weighted_fraction_bound (a d n : ℕ) (floor : 147 ≤ a) (odd : d%2=1)
    (hn : 0 < n) :
    (seatNonDroppingIndices a d (27*n)).card * (17*5^n) ≤ 10*2^n*2^(27*n) := by
  let c := (10^10*17^17)^n
  have cp : 0 < c := by dsimp [c]; positivity
  apply Nat.le_of_mul_le_mul_right (c:=c) ?_ cp
  have h := Nat.mul_le_mul_right (5^n) (seatWindow_weighted_no_drop_count a d n floor odd hn)
  have hp := Nat.pow_le_pow_left (by decide : 27^27*5 ≤ 2*2^27*(10^10*17^17)) n
  rw [mul_pow,← pow_mul,mul_pow,mul_pow,← pow_mul] at hp
  calc
    _ = (seatNonDroppingIndices a d (27*n)).card * (17*c) * 5^n := by ac_rfl
    _ ≤ 10*27^(27*n)*5^n := h
    _ = 10*(27^(27*n)*5^n) := Nat.mul_assoc ..
    _ ≤ 10*(2^n*2^(27*n)*c) := Nat.mul_le_mul_left _ hp
    _ = _ := by ac_rfl

end ChainReading

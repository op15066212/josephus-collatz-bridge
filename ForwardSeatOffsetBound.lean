import ForwardSeatFirstContraction

/-! A dynamic upper envelope for the affine correction of surviving
prefixes. It tracks only depth and odd-count, not the input residues. -/
namespace ChainReading
open Accelerated

/-- Exact additive offset in the unnormalized affine iterate. -/
def seatAffineOffset (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if TcIter k x%2=0 then seatAffineOffset x k else 3*seatAffineOffset x k+2^k

theorem seatAffineOffset_eq (x k : ℕ) :
    2^k*TcIter k x = 3^oddCount k x*x+seatAffineOffset x k := by
  induction k with
  | zero => simp [TcIter,oddCount,seatAffineOffset]
  | succ k ih =>
    rw [TcIter_succ,oddCount_succ,pow_succ (2:ℕ),seatAffineOffset]
    by_cases even : TcIter k x%2=0
    · have step : 2*Tc (TcIter k x)=TcIter k x := by unfold Tc; rw [ite_eq_left even]; omega
      rw [ite_eq_left even,ite_eq_left even,Nat.add_zero,mul_assoc,step]
      exact ih
    · have step : 2*Tc (TcIter k x)=3*TcIter k x+1 := by
        unfold Tc
        rw [ite_eq_right even]
        have bit : TcIter k x%2=1 := by omega
        omega
      rw [ite_eq_right even,ite_eq_right even,mul_assoc,step,pow_succ (3:ℕ)]
      calc
        _ = 3*(2^k*TcIter k x)+2^k := by ring
        _ = _ := by rw [ih]; ring

private def seatOffsetStep (k : ℕ) (row : Array ℕ) : Array ℕ :=
  Array.ofFn fun q : Fin (k+2) ↦
    if 2^(k+1) ≤ 3^q.val then
      max (row[q.val]?.getD 0)
        (if q.val=0 then 0 else 3*(row[q.val-1]?.getD 0)+2^k)
    else 0

/-- One envelope row. Impossible cells may be assigned nonzero upper
bounds; the algorithm does not assert attainability. -/
def seatOffsetRow : ℕ → Array ℕ
  | 0 => #[0]
  | k+1 => seatOffsetStep k (seatOffsetRow k)

theorem seatOffsetRow_upper (k x : ℕ) (safe : ∀ j ≤ k, 2^j ≤ 3^oddCount j x) :
    seatAffineOffset x k ≤ (seatOffsetRow k)[oddCount k x]?.getD 0 := by
  induction k with
  | zero => simp [seatAffineOffset]
  | succ k ih =>
    have prev := ih (fun j hj ↦ safe j (by omega))
    have bound : oddCount (k+1) x < k+2 :=
      Nat.lt_succ_of_le (seat_oddCount_le (k+1) x)
    have keep := safe (k+1) le_rfl
    rw [seatOffsetRow,seatOffsetStep,Array.getElem?_ofFn]
    simp only [bound,dite_true,Option.getD_some,keep,ite_true]
    rw [seatAffineOffset,oddCount_succ]
    by_cases even : TcIter k x%2=0
    · simp only [ite_eq_left even,Nat.add_zero]
      exact prev.trans (le_max_left _ _)
    · simp only [ite_eq_right even,Nat.add_sub_cancel,show oddCount k x+1 ≠ 0 by omega]
      exact (Nat.add_le_add_right (Nat.mul_le_mul_left 3 prev) _).trans (le_max_right _ _)

set_option maxRecDepth 4096 in
theorem seatOffsetRow_twenty_four :
    ∀ k : Fin 24, ∀ q : Fin 25,
      2^k.val ≤ 3^q.val → 3^q.val < 2^(k.val+1) →
        (seatOffsetRow k.val)[q.val]?.getD 0 < (2^(k.val+1)-3^q.val)*25 := by
  decide +kernel


private theorem seat_offset_no_drop {x j : ℕ} (gain : 2^j ≤ 3^oddCount j x) :
    x ≤ TcIter j x := by
  have h : 2^j*x ≤ 2^j*TcIter j x := by
    rw [seatAffineOffset_eq]
    exact (Nat.mul_le_mul_right x gain).trans (Nat.le_add_right _ _)
  exact Nat.le_of_mul_le_mul_left h (by positivity)


private def seatBandExponent (k : ℕ) : ℕ := Nat.log 3 (2^(k+1)-1)

private theorem seatBandExponent_eq {k q : ℕ} (band : 2^k ≤ 3^q ∧ 3^q < 2^(k+1)) :
    q = seatBandExponent k := by
  have z : 2^(k+1)-1 ≠ 0 := by
    have h : 0 < (2:ℕ)^k := by positivity
    rw [pow_succ]
    omega
  have le : q ≤ seatBandExponent k :=
    (Nat.le_log_iff_pow_le (by decide : 1<3) z).mpr (by omega)
  have upper : 3^seatBandExponent k ≤ 2^(k+1)-1 := Nat.pow_log_le_self 3 z
  by_contra! ne
  have lower := Nat.pow_le_pow_right (by decide : 0<3) (show q+1≤seatBandExponent k by omega)
  rw [pow_succ (3:ℕ)] at lower
  rw [pow_succ (2:ℕ)] at upper
  omega

/-- Bound the correction by checking only the one possible coefficient
band at each depth. No residue tree or offset row is evaluated here. -/
def seatMassCheck (H K : ℕ) : Bool :=
  (List.range K).all fun k ↦
    let q := seatBandExponent k
    decide (q*3^q < (2^(k+1)-3^q)*(3*H)) || decide (3^q < 2^k)

private theorem seatMassCheck_sound {H K k q : ℕ} (checked : seatMassCheck H K=true)
    (hK : k<K) (band : 2^k ≤ 3^q ∧ 3^q < 2^(k+1)) :
    q*3^q < (2^(k+1)-3^q)*(3*H) := by
  have check := List.all_eq_true.mp checked k (List.mem_range.mpr hK)
  simp only [← seatBandExponent_eq band, Bool.or_eq_true,decide_eq_true_eq] at check
  exact check.resolve_right (Nat.not_lt_of_ge band.1)

private theorem seat_contraction_drop_of_mass_check {x n H K : ℕ}
    (checked : seatMassCheck H K=true) (hx : H≤x) (hn : n≤K)
    (gap : 3^oddCount n x < 2^n) (prior : ∀ j<n, 2^j ≤ 3^oddCount j x) : TcIter n x < x := by
  cases n with
  | zero => simp [oddCount] at gap
  | succ k =>
    have low := prior k (Nat.lt_succ_self k)
    have even : TcIter k x%2=0 := by
      by_contra odd
      rw [oddCount_succ,ite_eq_right odd,pow_succ (3:ℕ),pow_succ (2:ℕ)] at gap
      omega
    have high : 3^oddCount k x < 2^(k+1) := by
      simpa only [oddCount_succ,ite_eq_left even,Nat.add_zero] using gap
    apply seat_first_contraction_drop gap prior
    rw [oddCount_succ,ite_eq_left even,Nat.add_zero]
    exact (seatMassCheck_sound checked hn ⟨low,high⟩).trans_le
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 hx))

private def seatSmallScan (x : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | n+1, y, g, p =>
    if g<p then decide (y<x)
    else seatSmallScan x n (Tc y) (if y%2=0 then g else 3*g) (2*p)

private theorem seatSmallScan_sound (x n k : ℕ)
    (checked : seatSmallScan x n (TcIter k x) (3^oddCount k x) (2^k)=true)
    (prior : ∀ j<k, 2^j ≤ 3^oddCount j x) :
    ∃ t, (3^oddCount t x < 2^t ∧ TcIter t x < x) ∧ ∀ j<t, 2^j ≤ 3^oddCount j x := by
  induction n generalizing k with
  | zero => simp [seatSmallScan] at checked
  | succ n ih =>
    by_cases gap : 3^oddCount k x < 2^k
    · exact ⟨k,⟨gap,by simpa only [seatSmallScan,ite_eq_left gap,decide_eq_true_eq] using checked⟩,prior⟩
    · refine ih (k+1) ?_ ?_
      · rw [TcIter_succ,oddCount_succ,pow_succ (2:ℕ)]
        rw [seatSmallScan,ite_eq_right gap] at checked
        by_cases even : TcIter k x%2=0
        · simpa only [ite_eq_left even,Nat.add_zero,Nat.mul_comm (2^k) 2] using checked
        · simpa only [ite_eq_right even,pow_succ (3:ℕ) (oddCount k x),
            Nat.mul_comm (3^oddCount k x) 3,Nat.mul_comm (2^k) 2] using checked
      · intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
        · exact prior j lt
        · exact Nat.le_of_not_gt gap

/-- Small-start check: every tested start reaches a first coefficient
contraction that is also a strict drop, within the fuel budget. -/
def seatSmallRangeCheck (lo hi fuel : ℕ) : Bool :=
  (List.range (hi-lo)).all fun i ↦ seatSmallScan (lo+i) fuel (lo+i) 1 1

private theorem seatSmallRangeCheck_sound {lo hi fuel x : ℕ}
    (checked : seatSmallRangeCheck lo hi fuel = true) (low : lo≤x) (high : x<hi) :
    ∃ t, (3^oddCount t x < 2^t ∧ TcIter t x < x) ∧ ∀ j<t, 2^j ≤ 3^oddCount j x := by
  have check := List.all_eq_true.mp checked (x-lo) (List.mem_range.mpr (by omega))
  have id : lo+(x-lo)=x := by omega
  apply seatSmallScan_sound x fuel 0
  · simpa only [id,TcIter,oddCount,pow_zero] using check
  · intro j hj
    omega

/-- A finite certificate separates a proof for all large starts from
a check of small starts. Neither check enumerates the large starts. -/
theorem seat_first_contraction_first_drop_of_checks {H K fuel x n : ℕ}
    (envelope : seatMassCheck H K = true)
    (small : seatSmallRangeCheck 2 H fuel = true) (hx : 2≤x) (hn : n≤K)
    (gap : 3^oddCount n x < 2^n) (prior : ∀ j<n, 2^j ≤ 3^oddCount j x) :
    TcIter n x < x ∧ ∀ j<n, x ≤ TcIter j x := by
  refine ⟨?_, fun j hj ↦ seat_offset_no_drop (prior j hj)⟩
  by_cases large : H≤x
  · exact seat_contraction_drop_of_mass_check envelope large hn gap prior
  · obtain ⟨t,⟨tg,drop⟩,tp⟩ := seatSmallRangeCheck_sound small hx (by omega : x<H)
    have tn : t≤n := by
      by_contra! nt
      exact (Nat.not_lt_of_ge (tp n nt)) gap
    have nt : n≤t := by
      by_contra! tn
      exact (Nat.not_lt_of_ge (prior t tn)) tg
    simpa only [Nat.le_antisymm tn nt] using drop

theorem seat_window_no_drop_of_checks_iff {H horizon fuel x K : ℕ}
    (envelope : seatMassCheck H horizon = true)
    (small : seatSmallRangeCheck 2 H fuel = true) (hx : 2≤x) (hK : K≤horizon) :
    (∀ j ≤ K, x ≤ TcIter j x) ↔ ∀ j ≤ K, 2^j ≤ 3^oddCount j x := by
  constructor
  · intro safe j hj
    by_contra! gap
    let p (k : ℕ) := 3^oddCount k x < 2^k
    have ex : ∃ k, p k := ⟨j,gap⟩
    let k := Nat.find ex
    have kgap : p k := Nat.find_spec ex
    have kK : k≤K := (Nat.find_min' ex gap).trans hj
    have prior (l : ℕ) (hl : l<k) : 2^l ≤ 3^oddCount l x :=
      Nat.le_of_not_gt (Nat.find_min ex hl)
    exact (Nat.not_lt_of_ge (safe k kK))
      (seat_first_contraction_first_drop_of_checks envelope small hx (kK.trans hK) kgap prior).1
  · intro good j hj
    exact seat_offset_no_drop (good j hj)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem seatMassCheck_256 : seatMassCheck 6701 256 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem seatSmallRangeCheck_6701 : seatSmallRangeCheck 2 6701 82 = true := by
  decide +kernel

/-- No extra height cutoff is needed for starts at least 2 and windows
of at most 256 accelerated steps. -/
theorem seat_window_no_drop_iff_no_contraction_256 {x K : ℕ} (hx : 2≤x) (hK : K≤256) :
    (∀ j ≤ K, x ≤ TcIter j x) ↔ ∀ j ≤ K, 2^j ≤ 3^oddCount j x :=
  seat_window_no_drop_of_checks_iff seatMassCheck_256 seatSmallRangeCheck_6701 hx hK

/-- The earlier 24-round statement, now a specialization of the
common certificate checker. -/
theorem seat_first_contraction_is_first_drop_24 {x k : ℕ} (hx : 2≤x) (hk : k≤24)
    (gap : 3^oddCount k x < 2^k) (prior : ∀ j < k, 2^j ≤ 3^oddCount j x) :
    TcIter k x < x ∧ ∀ j < k, x ≤ TcIter j x :=
  seat_first_contraction_first_drop_of_checks seatMassCheck_256 seatSmallRangeCheck_6701 hx
    (hk.trans (by decide)) gap prior

theorem seat_window_no_drop_iff_no_contraction_24 {x K : ℕ} (hx : 2≤x) (hK : K≤24) :
    (∀ j ≤ K, x ≤ TcIter j x) ↔ ∀ j ≤ K, 2^j ≤ 3^oddCount j x :=
  seat_window_no_drop_iff_no_contraction_256 hx (hK.trans (by decide))

end ChainReading

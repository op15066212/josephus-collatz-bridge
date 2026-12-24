import ForwardSeatDescentThreshold

/-! The first contractive parity prefix controls finite stopping
above an explicit uniform height. No eventual contraction is assumed. -/
namespace ChainReading
open Accelerated

/-- Before any contractive prefix, the odd-step correction at the
next round is bounded by one third per odd step in normalized height. -/
theorem seat_prefix_correction_bound (x k : ℕ)
    (prior : ∀ j < k, 2^j ≤ 3^oddCount j x) :
    3*2^k*TcIter k x ≤ 3^oddCount k x*(3*x+oddCount k x) := by
  induction k with
  | zero => simp [TcIter,oddCount]
  | succ k ih =>
    have small := ih (fun j hj ↦ prior j (by omega))
    have prev := prior k (Nat.lt_succ_self k)
    rw [TcIter_succ,oddCount_succ,pow_succ (2:ℕ)]
    set r := TcIter k x
    by_cases even : r%2=0
    · have step : 2*Tc r = r := by unfold Tc; rw [ite_eq_left even]; omega
      rw [ite_eq_left even,Nat.add_zero,← mul_assoc 3 (2^k) 2,mul_assoc (3*2^k) 2,step]
      exact small
    · have step : 2*Tc r = 3*r+1 := by unfold Tc; rw [ite_eq_right even]; omega
      rw [ite_eq_right even,pow_succ (3:ℕ),← mul_assoc 3 (2^k) 2,mul_assoc (3*2^k) 2,step]
      calc
        _ = 3*(3*2^k*r)+3*2^k := by ring
        _ ≤ 3*(3^oddCount k x*(3*x+oddCount k x))+3*3^oddCount k x :=
          Nat.add_le_add (Nat.mul_le_mul_left _ small) (Nat.mul_le_mul_left _ prev)
        _ = _ := by ring

/-- A quantitative certificate at the very first contractive prefix:
its multiplicative gap, times the initial height, must overwhelm the
additive budget. -/
theorem seat_first_contraction_drop {x k : ℕ} (gap : 3^oddCount k x < 2^k)
    (prior : ∀ j < k, 2^j ≤ 3^oddCount j x)
    (large : oddCount k x*3^oddCount k x < (2^k-3^oddCount k x)*(3*x)) :
    TcIter k x < x := by
  have cap := seat_prefix_correction_bound x k prior
  apply Nat.lt_of_mul_lt_mul_left (a:=3*2^k)
  calc
    _ ≤ 3^oddCount k x*(3*x+oddCount k x) := cap
    _ = 3^oddCount k x*(3*x)+oddCount k x*3^oddCount k x := by ring
    _ < 3^oddCount k x*(3*x)+(2^k-3^oddCount k x)*(3*x) :=
      Nat.add_lt_add_left large _
    _ = _ := by rw [← Nat.add_mul,Nat.add_sub_of_le gap.le]; ring

private theorem seat_oddCount_le (k x : ℕ) : oddCount k x ≤ k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih => rw [oddCount_succ]; split <;> omega

/-- Above an explicit height, absence of descent in a finite window
is equivalent to absence of a contractive parity prefix. -/
theorem seat_window_no_drop_iff_no_contraction {x K : ℕ} (large : K*2^K ≤ 3*x) :
    (∀ j ≤ K, x ≤ TcIter j x) ↔ ∀ j ≤ K, 2^j ≤ 3^oddCount j x := by
  constructor
  · intro no j hj
    by_contra! bad
    let p (k : ℕ) := 3^oddCount k x < 2^k
    have ex : ∃ k, p k := ⟨j,bad⟩
    let k := Nat.find ex
    have gap : p k := Nat.find_spec ex
    have kK : k ≤ K := (Nat.find_min' ex bad).trans hj
    have prior (i : ℕ) (hi : i < k) : 2^i ≤ 3^oddCount i x :=
      Nat.le_of_not_gt (Nat.find_min ex hi)
    have pos : 0 < k := by
      by_contra! z
      have zero : k = 0 := by omega
      simp [p,zero,oddCount] at gap
    change 3^oddCount k x < 2^k at gap
    have bound : oddCount k x*3^oddCount k x < (2^k-3^oddCount k x)*(3*x) := by
      calc
        _ ≤ k*3^oddCount k x := Nat.mul_le_mul_right _ (seat_oddCount_le k x)
        _ < k*2^k := Nat.mul_lt_mul_of_pos_left gap pos
        _ ≤ K*2^K := Nat.mul_le_mul kK (Nat.pow_le_pow_right (by decide) kK)
        _ ≤ 3*x := large
        _ ≤ _ := by
          have one : 1 ≤ 2^k-3^oddCount k x := by omega
          simpa only [one_mul] using Nat.mul_le_mul_right (3*x) one
    exact (Nat.not_lt_of_ge (no k kK)) (seat_first_contraction_drop gap prior bound)
  · intro no j hj
    have h := (reverseHistory_oddCount_bound j x).1
    exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right x (no j hj)).trans h) (by positivity)

/-- If the first contractive prefix occurs below the size budget,
its time is the actual first descent time. -/
theorem seat_first_contraction_is_first_drop {x k : ℕ} (large : k*2^k ≤ 3*x)
    (gap : 3^oddCount k x < 2^k) (prior : ∀ j < k, 2^j ≤ 3^oddCount j x) :
    TcIter k x < x ∧ ∀ j < k, x ≤ TcIter j x := by
  have earlier (j : ℕ) (hj : j < k) : x ≤ TcIter j x := by
    have h := (reverseHistory_oddCount_bound j x).1
    exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right x (prior j hj)).trans h) (by positivity)
  refine ⟨?_,earlier⟩
  by_contra! no
  have noDrop (j : ℕ) (hj : j ≤ k) : x ≤ TcIter j x :=
    hj.lt_or_eq.elim (earlier j) (fun eq ↦ eq.symm ▸ no)
  exact (Nat.not_lt_of_ge ((seat_window_no_drop_iff_no_contraction large).mp noDrop k le_rfl)) gap

/-- A shift at depth K preserves every prefix odd-count up to K. -/
theorem forward_shift_prefix_oddCount (x K t j : ℕ) (hj : j ≤ K) :
    oddCount j (x+2^K*t) = oddCount j x := by
  have eq : 2^j*(2^(K-j)*t) = 2^K*t := by
    rw [← mul_assoc,← pow_add,Nat.add_sub_cancel' hj]
  simpa only [eq] using (forward_shift_word_affine x j (2^(K-j)*t)).2.1

/-- A uniform test for all sufficiently large lifts of a residue.
The right side uses only the residue's prefix word, not its orbit
heights after lifting. -/
theorem seat_window_stable_lifts (r K t : ℕ) (lift : K ≤ 3*t) :
    (∀ j ≤ K, r+2^K*t ≤ TcIter j (r+2^K*t)) ↔
      ∀ j ≤ K, 2^j ≤ 3^oddCount j r := by
  have floor : K*2^K ≤ 3*(r+2^K*t) := calc
    _ ≤ (3*t)*2^K := Nat.mul_le_mul_right _ lift
    _ ≤ _ := by nlinarith only [Nat.zero_le (3*r)]
  rw [seat_window_no_drop_iff_no_contraction floor]
  have same := forward_shift_prefix_oddCount r K t
  exact ⟨fun f j hj ↦ by simpa only [same j hj] using f j hj,
    fun f j hj ↦ by simpa only [same j hj] using f j hj⟩

/-- Either a residue has no descent threshold or its least lift is
at most ceil(K/3); the exact classifier for the former is its
prefix-gain word. -/
theorem seat_window_threshold_classification (r K : ℕ) :
    ((seatWindowDescentThreshold r K = none) ↔ ∀ j ≤ K, 2^j ≤ 3^oddCount j r) ∧
    (∀ m, seatWindowDescentThreshold r K = some m → m ≤ (K+2)/3) := by
  let t := (K+2)/3
  have size : K ≤ 3*t := by dsimp [t]; omega
  have stable := seat_window_stable_lifts r K t size
  have spec (v : ℕ) := seatWindowDescentThreshold_spec r K v
  have cover_at_cut (bad : ¬ ∃ m, seatWindowDescentThreshold r K = some m ∧ m ≤ t) :
      ∀ j ≤ K, r+2^K*t ≤ TcIter j (r+2^K*t) := by
    intro j jK
    by_contra! drop
    have jp : 0 < j := by
      by_contra! z
      have eq : j=0 := by omega
      simp [eq,TcIter] at drop
    exact bad ((spec t).mp ⟨j,jp,jK,drop⟩)
  have impossible {m : ℕ} (h : seatWindowDescentThreshold r K = some m)
      (words : ∀ j ≤ K, 2^j ≤ 3^oddCount j r) : False := by
    obtain ⟨j,_,jK,drop⟩ := (spec (t+m)).mpr ⟨m,h,by omega⟩
    have cover := (seat_window_stable_lifts r K (t+m) (by omega)).mpr words j jK
    exact (Nat.not_lt_of_ge cover) drop
  constructor
  · constructor
    · intro none
      apply stable.mp (cover_at_cut ?_)
      rintro ⟨m,e,_⟩
      rw [none] at e
      cases e
    · intro words
      cases h : seatWindowDescentThreshold r K with
      | none => rfl
      | some m => exact (impossible h words).elim
  · intro m h
    by_contra! hm
    apply impossible h (stable.mp (cover_at_cut ?_))
    rintro ⟨v,e,vt⟩
    rw [h] at e
    obtain rfl := Option.some.inj e
    exact (Nat.not_le_of_gt hm) vt

/-- The positive-height restriction cannot simply be erased: the
orbit from 1 has no strict drop although its two-step coefficient
is strictly below one. This is not a counterexample above 1. -/
theorem seat_contraction_without_drop_at_one :
    3^oddCount 2 1 < 2^2 ∧ ∀ j ≤ 2, 1 ≤ TcIter j 1 := by
  refine ⟨by decide,fun j hj ↦ ?_⟩
  have check : ∀ i : Fin 3, 1 ≤ TcIter i.val 1 := by decide
  exact check ⟨j,by omega⟩

end ChainReading

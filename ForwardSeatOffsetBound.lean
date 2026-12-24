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

/-- One envelope row. Impossible cells may be assigned nonzero upper
bounds; the algorithm does not assert attainability. -/
def seatOffsetRow : ℕ → Array ℕ
  | 0 => #[0]
  | k+1 =>
    let row := seatOffsetRow k
    Array.ofFn fun q : Fin (k+2) ↦
      if 2^(k+1) ≤ 3^q.val then
        max (row[q.val]?.getD 0)
          (if q.val=0 then 0 else 3*(row[q.val-1]?.getD 0)+2^k)
      else 0

theorem seatOffsetRow_upper (k x : ℕ) (safe : ∀ j ≤ k, 2^j ≤ 3^oddCount j x) :
    seatAffineOffset x k ≤ (seatOffsetRow k)[oddCount k x]?.getD 0 := by
  induction k with
  | zero => simp [seatAffineOffset]
  | succ k ih =>
    have prev := ih (fun j hj ↦ safe j (by omega))
    have bound : oddCount (k+1) x < k+2 :=
      Nat.lt_succ_of_le (seat_oddCount_le (k+1) x)
    have keep := safe (k+1) le_rfl
    rw [seatOffsetRow,Array.getElem?_ofFn]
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

private theorem seat_first_contraction_drop_24_large {x n : ℕ} (hx : 25≤x) (hn : n≤24)
    (gap : 3^oddCount n x < 2^n) (prior : ∀ j < n, 2^j ≤ 3^oddCount j x) :
    TcIter n x < x := by
  cases n with
  | zero => simp [oddCount] at gap
  | succ k =>
    have safe (j : ℕ) (hj : j≤k) : 2^j ≤ 3^oddCount j x := prior j (by omega)
    have band := safe k le_rfl
    have even : TcIter k x%2=0 := by
      by_contra odd
      rw [oddCount_succ,ite_eq_right odd,pow_succ (3:ℕ),pow_succ (2:ℕ)] at gap
      omega
    have hgap : 3^oddCount k x < 2^(k+1) := by
      simpa only [oddCount_succ,ite_eq_left even,Nat.add_zero] using gap
    have env := seatOffsetRow_upper k x safe
    have odd_le := seat_oddCount_le k x
    have bound := seatOffsetRow_twenty_four ⟨k,by omega⟩ ⟨oddCount k x,by omega⟩ band hgap
    have margin : seatAffineOffset x k < (2^(k+1)-3^oddCount k x)*x :=
      lt_of_le_of_lt env (bound.trans_le (Nat.mul_le_mul_left _ (by omega : 25≤x)))
    have final := seatAffineOffset_eq x (k+1)
    rw [seatAffineOffset,ite_eq_left even,oddCount_succ,ite_eq_left even,Nat.add_zero] at final
    apply Nat.lt_of_mul_lt_mul_left (a:=2^(k+1))
    rw [final]
    calc
      _ < 3^oddCount k x*x+(2^(k+1)-3^oddCount k x)*x := Nat.add_lt_add_left margin _
      _ = _ := by rw [← Nat.add_mul,Nat.add_sub_of_le hgap.le]

private theorem seat_offset_no_drop {x j : ℕ} (gain : 2^j ≤ 3^oddCount j x) :
    x ≤ TcIter j x := by
  have h : 2^j*x ≤ 2^j*TcIter j x := by
    rw [seatAffineOffset_eq]
    exact (Nat.mul_le_mul_right x gain).trans (Nat.le_add_right _ _)
  exact Nat.le_of_mul_le_mul_left h (by positivity)

private theorem seat_small_first_drop :
    ∀ x : Fin 25, 2≤x.val →
      ∃ t : Fin 8, 3^oddCount t.val x.val < 2^t.val ∧
        TcIter t.val x.val < x.val ∧
        ∀ j : Fin 8, j.val<t.val → 2^j.val ≤ 3^oddCount j.val x.val := by
  decide +kernel

/-- For every nonterminal start, a first coefficient contraction by
round 24 is the actual first strict descent. -/
theorem seat_first_contraction_is_first_drop_24 {x k : ℕ} (hx : 2≤x) (hk : k≤24)
    (gap : 3^oddCount k x < 2^k) (prior : ∀ j < k, 2^j ≤ 3^oddCount j x) :
    TcIter k x < x ∧ ∀ j < k, x ≤ TcIter j x := by
  constructor
  · by_cases large : 25≤x
    · exact seat_first_contraction_drop_24_large large hk gap prior
    · obtain ⟨t,tgap,drop,tprior⟩ := seat_small_first_drop ⟨x,by omega⟩ hx
      have tk : t.val ≤ k := by
        by_contra! kt
        exact (Nat.not_lt_of_ge (tprior ⟨k,by omega⟩ kt)) gap
      have kt : k ≤ t.val := by
        by_contra! tk
        exact (Nat.not_lt_of_ge (prior t.val tk)) tgap
      simpa only [Nat.le_antisymm tk kt] using drop
  · intro j hj
    exact seat_offset_no_drop (prior j hj)

/-- The equivalence now covers every positive nonterminal start for any
window of at most 24 accelerated steps. -/
theorem seat_window_no_drop_iff_no_contraction_24 {x K : ℕ} (hx : 2≤x) (hK : K≤24) :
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
      (seat_first_contraction_is_first_drop_24 hx (kK.trans hK) kgap prior).1
  · intro good j hj
    exact seat_offset_no_drop (good j hj)

end ChainReading

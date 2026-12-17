import PairDrop
open CollatzIterate CollatzBridgeNoMeet PairedDescent
namespace OffsetMerge

/-- 两支在不同步数到达同一点。大起点刚好首降，小起点尚未下降。 -/
theorem meet (t : ℕ) :
    citer 7 (16*t+11) = 27*t+20 ∧
    citer 8 (32*t+23) = 27*t+20 ∧ FirstDrop (32*t+23) 8 ∧
    ∀ i ≤ 7, 16*t+11 ≤ citer i (16*t+11) := by
  have h4 := (odd_prefix_exit 2 (4*t+3) (by omega)).1
  norm_num at h4
  rw [show 4*(4*t+3)-1 = 16*t+11 by omega] at h4
  have h5 : citer 5 (16*t+11) = 18*t+13 := by
    change collatz (citer 4 _) = _
    rw [collatz_even (by omega)]
    omega
  have h6 : citer 6 (16*t+11) = 54*t+40 := by
    change collatz (citer 5 _) = _
    rw [h5, collatz_odd (by omega)]
    omega
  have h7 : citer 7 (16*t+11) = 27*t+20 := by
    change collatz (citer 6 _) = _
    rw [h6, collatz_even (by omega)]
    omega
  obtain ⟨drop, eq⟩ := PairDrop.first_drop_23_mod32 t
  refine ⟨h7, eq, drop, ?_⟩
  intro i hi
  by_cases h : i ≤ 4
  · exact prefix_ge 2 _ i (by omega) (by norm_num; omega) h
  rcases (show i = 5 ∨ i = 6 ∨ i = 7 by omega) with rfl | rfl | rfl <;> omega

/-- 把共同轨道上的奇数轮和折半段接回小起点。 -/
theorem later (N L t r v : ℕ) (hr : r % 2 = 1)
    (port : 27*t+20+1 = 2^N*(3*r)) (ev : 3^(N+1)*r = 2^L*v+1)
    (hv : v < 16*t+11 ∧ 16*t+11 ≤ 2*v) :
    FirstDrop (16*t+11) (7+2*N+L) := by
  obtain ⟨eq, _, _, pre⟩ := meet t
  apply halving_suffix _ _ _ v _ _ hv
  · intro i hi
    by_cases h : i ≤ 7
    · exact pre i h
    have ge := prefix_ge N (27*t+20) (i-7) (by omega) ⟨3*r, port⟩ (by omega)
    rw [show i = i-7+7 by omega, CollatzBridgeSuff.cadd, eq]
    omega
  · rw [add_comm, CollatzBridgeSuff.cadd, eq]
    have h := (odd_prefix_exit N (3*r) (by omega)).1
    rw [← port, Nat.add_sub_cancel] at h
    rw [pow_succ, mul_assoc] at ev
    rw [h, ev, Nat.add_sub_cancel]

/-- 起点和首降时间差都可以任意大，且两个首降时间都是有限的。 -/
theorem unbounded_gap (N : ℕ) (hn : 0 < N) :
    ∃ L : ℕ, 0 < L ∧ ∀ B : ℕ, ∃ x : ℕ, B < x ∧ x % 32 = 27 ∧
      citer 7 x = citer 8 (2*x+1) ∧ FirstDrop (2*x+1) 8 ∧
      FirstDrop x (7+2*N+L) ∧ 8+N ≤ 7+2*N+L := by
  let A := 48*2^N
  let D := 3^(N+4)
  have pa : 0 < A := by unfold A; positivity
  have ad : A ≤ D := by
    unfold A D
    rw [pow_add]
    have le := Nat.pow_le_pow_left (by decide : 2 ≤ 3) N
    norm_num
    omega
  have big : ∃ l : ℕ, D < A*2^l :=
    ⟨D, Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_left _ pa)⟩
  let L := Nat.find big
  have high : D < A*2^L := Nat.find_spec big
  have lp : 0 < L := by
    by_contra! bad
    rw [show L = 0 by omega, pow_zero, mul_one] at high
    omega
  have low : A*2^L ≤ 2*D := by
    have le : A*2^(L-1) ≤ D := le_of_not_gt (Nat.find_min big (show L-1 < L by omega))
    rw [show L = L-1+1 by omega, pow_succ, ← mul_assoc, mul_comm]
    exact Nat.mul_le_mul_left 2 le
  refine ⟨L, lp, ?_⟩
  intro B
  obtain ⟨r,q,v,kr,_,hr,eq,ev⟩ := parameters N L (27*B+1+39*2^L) lp
  have qr : r ≤ 2^(N+2)*r := Nat.le_mul_of_pos_left _ (by positivity)
  have qm : q % 8 = 5 := by
    have h : 8 ∣ 27*q+1 := by
      rw [eq]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (show 3 ≤ N+2 by omega)) _
    omega
  let t := (12*q-12)/16
  have tq : 16*t+11 = 12*q-1 := by dsimp [t]; omega
  have port : 27*t+20+1 = 2^N*(3*r) := by
    rw [pow_add] at eq
    ring_nf at eq ⊢
    omega
  have hx : 27*(16*t+11)+39 = A*r := by
    unfold A
    ring_nf at port ⊢
    omega
  have hu : 27*(2^L*v)+27 = D*r := by
    unfold D
    rw [pow_add]
    rw [pow_succ] at ev
    ring_nf at ev ⊢
    omega
  have hv : v < 16*t+11 ∧ 16*t+11 ≤ 2*v := by
    have hi := Nat.mul_le_mul_right r high
    rw [Nat.succ_mul] at hi
    have lo := Nat.mul_le_mul_right r low
    have hp := congrArg (fun n : ℕ => 2^L*n) hx
    have pp : 0 < (2:ℕ)^L := by positivity
    constructor
    · apply Nat.lt_of_mul_lt_mul_left (a := 2^L)
      nlinarith only [hp, hu, hi, kr]
    · apply Nat.le_of_mul_le_mul_left _ pp
      nlinarith only [hp, hu, lo, pp]
  obtain ⟨left, right, drop, _⟩ := meet t
  refine ⟨16*t+11, by omega, by omega, ?_, ?_, later N L t r v hr port ev hv, by omega⟩
  · rw [show 2*(16*t+11)+1 = 32*t+23 by omega, left, right]
  · rwa [show 2*(16*t+11)+1 = 32*t+23 by omega]

/-- 两段轨迹的所有交点。在所列的两个前缀内，只有第 6、7 步这一对相等。 -/
theorem first_overlap (t : ℕ) :
    citer 6 (16*t+11) = 54*t+40 ∧ citer 7 (32*t+23) = 54*t+40 ∧
    ∀ i ≤ 6, ∀ j ≤ 7,
      citer i (16*t+11) = citer j (32*t+23) ↔ i = 6 ∧ j = 7 := by
  have a0 : citer 0 (16*t+11) = 16*t+11 := rfl
  have a1 : citer 1 (16*t+11) = 48*t+34 := by
    change collatz (citer 0 _) = _
    rw [a0, collatz_odd (by omega)]
    omega
  have a2 : citer 2 (16*t+11) = 24*t+17 := by
    change collatz (citer 1 _) = _
    rw [a1, collatz_even (by omega)]
    omega
  have a3 : citer 3 (16*t+11) = 72*t+52 := by
    change collatz (citer 2 _) = _
    rw [a2, collatz_odd (by omega)]
    omega
  have a4 : citer 4 (16*t+11) = 36*t+26 := by
    change collatz (citer 3 _) = _
    rw [a3, collatz_even (by omega)]
    omega
  have a5 : citer 5 (16*t+11) = 18*t+13 := by
    change collatz (citer 4 _) = _
    rw [a4, collatz_even (by omega)]
    omega
  have a6 : citer 6 (16*t+11) = 54*t+40 := by
    change collatz (citer 5 _) = _
    rw [a5, collatz_odd (by omega)]
    omega
  have b0 : citer 0 (32*t+23) = 32*t+23 := rfl
  have b1 : citer 1 (32*t+23) = 96*t+70 := by
    change collatz (citer 0 _) = _
    rw [b0, collatz_odd (by omega)]
    omega
  have b2 : citer 2 (32*t+23) = 48*t+35 := by
    change collatz (citer 1 _) = _
    rw [b1, collatz_even (by omega)]
    omega
  have b3 : citer 3 (32*t+23) = 144*t+106 := by
    change collatz (citer 2 _) = _
    rw [b2, collatz_odd (by omega)]
    omega
  have b4 : citer 4 (32*t+23) = 72*t+53 := by
    change collatz (citer 3 _) = _
    rw [b3, collatz_even (by omega)]
    omega
  have b5 : citer 5 (32*t+23) = 216*t+160 := by
    change collatz (citer 4 _) = _
    rw [b4, collatz_odd (by omega)]
    omega
  have b6 : citer 6 (32*t+23) = 108*t+80 := by
    change collatz (citer 5 _) = _
    rw [b5, collatz_even (by omega)]
    omega
  have b7 : citer 7 (32*t+23) = 54*t+40 := by
    change collatz (citer 6 _) = _
    rw [b6, collatz_even (by omega)]
    omega
  refine ⟨a6, b7, ?_⟩
  intro i hi j hj
  interval_cases i <;> interval_cases j <;>
    simp only [a0,a1,a2,a3,a4,a5,a6,b0,b1,b2,b3,b4,b5,b6,b7] <;> norm_num <;> omega

end OffsetMerge

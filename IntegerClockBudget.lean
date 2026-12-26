import CircleLogClock

/-! An exact integer boundary for the auxiliary weights in the asymmetric no-meeting clock bound. -/

namespace ShortcutClockBarrier
open CollatzIterate

private theorem integer_power_margin (c k : Nat) :
    (k+c)*c^k ≤ c*(c+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      (k+1+c)*c^(k+1) = ((k+c)*c+c)*c^k := by rw [pow_succ]; ring
      _ ≤ ((k+c)*c+(k+c))*c^k :=
        Nat.mul_le_mul_right _ (by omega)
      _ = (c+1)*((k+c)*c^k) := by ring
      _ ≤ (c+1)*(c*(c+1)^k) := Nat.mul_le_mul_left _ ih
      _ = c*(c+1)^(k+1) := by rw [pow_succ]; ring
/-- The auxiliary weights of the existing asymmetric clock obstruction. -/
def HasLogClockWeights (p s q : Nat) : Prop :=
  ∃ u w v : Nat, 0 < u ∧ 0 < w ∧ 0 < q ∧
    (3:Nat)^w ≤ 2^v ∧ p*(u+v) < 2*q*u ∧ s*(u+v) < 2*q*w

theorem log_clock_weights_of_integer_budget (p s q : Nat)
    (budget : (2:Nat)^p * 3^s < 2^(2*q)) : HasLogClockWeights p s q := by
  have power_lt : (2:Nat)^p < 2^(2*q) := by
    have h1 : 1 ≤ (3:Nat)^s :=
      Nat.succ_le_of_lt (show 0 < (3:Nat)^s by positivity)
    exact lt_of_le_of_lt (by simpa using Nat.mul_le_mul_left ((2:Nat)^p) h1) budget
  have plt : p < 2*q := by
    by_contra! h
    have bad := Nat.pow_le_pow_right (show 0 < (2:Nat) by decide) h
    omega
  have hq : 0 < q := by omega
  let e := 2*q-p
  have epos : 0 < e := by dsimp [e]; omega
  have split : p+e = 2*q := by dsimp [e]; omega
  let c := (3:Nat)^s
  have cp : 0 < c := by dsimp [c]; positivity
  have small : c < (2:Nat)^e := by
    have weighted : (2:Nat)^p*c < 2^p*2^e := by
      rw [← pow_add, split]
      exact budget
    exact Nat.lt_of_mul_lt_mul_left weighted
  let k := 11*c
  have kpos : 2 ≤ k := by dsimp [k]; omega
  have gain : (12:Nat)*c^k ≤ (c+1)^k := by
    apply Nat.le_of_mul_le_mul_left _ cp
    have h := integer_power_margin c k
    have hk : k+c = 12*c := by dsimp [k]; omega
    rw [hk] at h
    calc
      c*(12*c^k) = (12*c)*c^k := by ring
      _ ≤ c*(c+1)^k := h
  let u := p*k+1
  let w := s*k+1
  let v := e*k-2
  have exp_split : v+2 = e*k := by
    have h := Nat.le_mul_of_pos_left k epos
    dsimp [v]
    omega
  have capacity : u+v ≤ 2*q*k := by
    have h := congrArg (fun i : Nat => i*k) split
    rw [Nat.add_mul] at h
    dsimp [u]
    omega
  have powers : (3:Nat)^w ≤ 2^v := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 by decide)
    calc
      4*(3:Nat)^w = 12*c^k := by
        dsimp [w, c]
        rw [pow_add, pow_mul]
        ring
      _ ≤ (c+1)^k := gain
      _ ≤ ((2:Nat)^e)^k := Nat.pow_le_pow_left (by omega) _
      _ = 4*2^v := by
        rw [← pow_mul, ← exp_split, pow_add]
        norm_num [Nat.mul_comm]
  have clock (d : Nat) : d*(u+v) < 2*q*(d*k+1) := by
    calc
      d*(u+v) ≤ d*(2*q*k) := Nat.mul_le_mul_left _ capacity
      _ = (2*q)*(d*k) := by ring
      _ < 2*q*(d*k+1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by positivity)
  exact ⟨u, w, v, by dsimp [u]; omega, by dsimp [w]; omega, hq,
    powers, clock p, clock s⟩

/-- This is necessity for the auxiliary weights, not for every possible
proof of a clock obstruction. -/
theorem integer_budget_of_weights {p s q : Nat}
    (weights : HasLogClockWeights p s q) :
    (2:Nat)^p*3^s < 2^(2*q) := by
  obtain ⟨u,w,v,_,_,_,powers,left,right⟩ := weights
  have L := Nat.pow_lt_pow_right (show 1 < (2:Nat) by decide) left
  have R := Nat.pow_le_pow_right (show 0 < (3:Nat) by decide) right.le
  have lift : (3:Nat)^(2*q*w) ≤ 2^(2*q*v) := by
    have h := Nat.pow_le_pow_left powers (2*q)
    simpa only [← pow_mul, Nat.mul_comm w (2*q), Nat.mul_comm v (2*q)] using h
  have gap : ((2:Nat)^p*3^s)^(u+v) < (2^(2*q))^(u+v) := calc
    ((2:Nat)^p*3^s)^(u+v) = 2^(p*(u+v))*3^(s*(u+v)) := by
      simp only [mul_pow, pow_mul]
    _ < 2^(2*q*u)*3^(s*(u+v)) := Nat.mul_lt_mul_of_pos_right L (by positivity)
    _ ≤ 2^(2*q*u)*3^(2*q*w) := Nat.mul_le_mul_left _ R
    _ ≤ 2^(2*q*u)*2^(2*q*v) := Nat.mul_le_mul_left _ lift
    _ = (2^(2*q))^(u+v) := by rw [← pow_add, ← pow_mul, Nat.mul_add]
  by_contra! bad
  exact (not_lt_of_ge (Nat.pow_le_pow_left bad (u+v))) gap

theorem has_log_clock_weights_iff (p s q : Nat) :
    HasLogClockWeights p s q ↔ (2:Nat)^p * 3^s < 2^(2*q) :=
  ⟨integer_budget_of_weights, log_clock_weights_of_integer_budget p s q⟩

/-- This rules out completeness within these budgets, not a later meeting. -/
theorem log_clock_barrier_of_integer_budget (p s q : Nat)
    (budget : (2:Nat)^p * 3^s < 2^(2*q)) (bound : Nat) :
    ∃ n > bound, n % 2 = 1 ∧
      ∀ a ≤ p*n.log2/q, ∀ b ≤ s*n.log2/q, ∀ m < n, citer a n ≠ citer b m := by
  obtain ⟨u,w,v,hu,hw,hq,powers,left,right⟩ := (has_log_clock_weights_iff p s q).mpr budget
  exact standard_clock_barrier_log2_asymmetric u w v p s q hu hw hq powers left right bound

set_option exponentiation.threshold 500 in
/-- A concrete symmetric instance beyond the repository's 27/35 bound. -/
theorem log_clock_barrier_symmetric_188_243 (bound : Nat) :
    ∃ n > bound, n % 2 = 1 ∧
      ∀ a ≤ 188*n.log2/243, ∀ b ≤ 188*n.log2/243, ∀ m < n, citer a n ≠ citer b m :=
  log_clock_barrier_of_integer_budget 188 188 243 (by decide) bound

set_option exponentiation.threshold 500 in
theorem no_weights_symmetric_188_242 : ¬ HasLogClockWeights 188 188 242 := by
  rw [has_log_clock_weights_iff]
  decide

end ShortcutClockBarrier
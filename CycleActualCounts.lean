import CollatzIterate
set_option exponentiation.threshold 1200
set_option maxRecDepth 4096

/-! Actual parity counts for the standard-clock cycle witness used by
`JosephusCircleRecovery.circleOddCycleCheck_iff`. No odd-time compression is required. -/

namespace CollatzIterate

/-- The strict power comparison for the actual even and odd branch counts
of a positive return, not for an existential decomposition of its length. -/
theorem cycle_actual_counts_power {n p : Nat} (hn : 0 < n) (hp : 0 < p)
    (hret : citer p n = n) : 3 ^ countOdd p n < 2 ^ countEven p n := by
  obtain ⟨c, hc⟩ := iterate_explicit n p
  rw [hret] at hc
  rcases Nat.lt_or_ge (3 ^ countOdd p n) (2 ^ countEven p n) with hlt | hge
  · exact hlt
  · have hle := Nat.mul_le_mul_right n hge
    have heq : 2 ^ countEven p n * n = 3 ^ countOdd p n * n := by omega
    have hpow := Nat.eq_of_mul_eq_mul_right hn heq
    obtain ⟨he, ho⟩ := two_pow_ne_three_pow hpow
    have hsum := count_add n p
    omega

/-- A density bound on the actual odd steps of any positive standard-clock
return. In particular it applies to the witnesses of the finite circle checker. -/
theorem cycle_actual_odd_density_137 {n p : Nat} (hn : 0 < n) (hp : 0 < p)
    (hret : citer p n = n) : 137 * countOdd p n < 53 * p := by
  let a := countEven p n
  let b := countOdd p n
  have hsum : a + b = p := count_add n p
  have hpow : 3 ^ b < 2 ^ a := cycle_actual_counts_power hn hp hret
  have hbase : 2 ^ 84 < 3 ^ 53 := by decide
  have hdensity : 84 * b < 53 * a := by
    by_cases hb : b = 0
    · omega
    · have hleft : 2 ^ (84 * b) < 3 ^ (53 * b) := by
        simpa [Nat.pow_mul] using Nat.pow_lt_pow_left hbase hb
      have hright : 3 ^ (53 * b) < 2 ^ (53 * a) := by
        simpa [Nat.pow_mul, Nat.mul_comm] using
          Nat.pow_lt_pow_left hpow (by decide : 53 ≠ 0)
      have hchain : 2 ^ (84 * b) < 2 ^ (53 * a) := Nat.lt_trans hleft hright
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hchain
  change 137 * b < 53 * p
  omega

/-- An endpoint bound using the actual full-step branch counts. The floor
is needed only at odd pre-states of this same segment. -/
theorem citer_actual_counts_floor_bound (F p n : Nat)
    (floor : ∀ t < p, citer t n % 2 = 1 → F ≤ citer t n) :
    F ^ countOdd p n * 2 ^ countEven p n * citer p n ≤ (3 * F + 1) ^ countOdd p n * n := by
  induction p generalizing n with
  | zero => simp [countOdd, countEven, citer]
  | succ k ih =>
    have shift (t : Nat) : citer (t + 1) n = citer t (collatz n) := citer_comm t n
    have tail := ih (collatz n) (fun t ht ho => by
      rw [← shift t] at ho ⊢
      exact floor (t + 1) (by omega) ho)
    let a := countEven k (collatz n)
    let b := countOdd k (collatz n)
    let y := citer k (collatz n)
    change F ^ b * 2 ^ a * y ≤ (3 * F + 1) ^ b * collatz n at tail
    by_cases he : n % 2 = 0
    · have htwo : 2 * collatz n = n := by rw [collatz_even he]; omega
      simp only [shift, countOdd, countEven, ite_eq_left he, Nat.zero_add, Nat.pow_add, Nat.pow_one]
      change F ^ b * (2 * 2 ^ a) * y ≤ (3 * F + 1) ^ b * n
      calc
        _ = 2 * (F ^ b * 2 ^ a * y) := by ac_rfl
        _ ≤ 2 * ((3 * F + 1) ^ b * collatz n) := Nat.mul_le_mul_left 2 tail
        _ = (3 * F + 1) ^ b * (2 * collatz n) := by ac_rfl
        _ = _ := by rw [htwo]
    · have ho : n % 2 = 1 := by omega
      have hF : F ≤ n := floor 0 (by omega) ho
      have hfac : F * collatz n ≤ (3 * F + 1) * n := by
        rw [collatz_odd ho, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
        rw [show F * (3 * n) = 3 * F * n by ac_rfl]
        exact Nat.add_le_add_left hF _
      simp only [shift, countOdd, countEven, ite_eq_right he, Nat.zero_add, Nat.pow_add, Nat.pow_one]
      change (F * F ^ b) * 2 ^ a * y ≤ ((3 * F + 1) * (3 * F + 1) ^ b) * n
      calc
        _ = F * (F ^ b * 2 ^ a * y) := by ac_rfl
        _ ≤ F * ((3 * F + 1) ^ b * collatz n) := Nat.mul_le_mul_left F tail
        _ = (3 * F + 1) ^ b * (F * collatz n) := by ac_rfl
        _ ≤ (3 * F + 1) ^ b * ((3 * F + 1) * n) := Nat.mul_le_mul_left _ hfac
        _ = _ := by ac_rfl

/-- The actual branch counts give a strict bound on a smaller source
that reaches the specified height. The floor is only on odd pre-states
of the source segment; it need not hold on the target orbit. -/
theorem smaller_source_count_window {F p w x : Nat} (hp : 0<F)
    (small : w<x) (reaches : x≤citer p w)
    (floor : ∀ t<p, citer t w%2=1 → F≤citer t w) :
    F^countOdd p w * 2^countEven p w < (3*F+1)^countOdd p w := by
  let L := F^countOdd p w * 2^countEven p w
  let R := (3*F+1)^countOdd p w
  have h : L * citer p w ≤ R*w := citer_actual_counts_floor_bound F p w floor
  have rpos : 0<R := Nat.pow_pos (by omega)
  have lt : L*x < R*x :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left L reaches)
      (Nat.lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_left small rpos))
  exact Nat.lt_of_mul_lt_mul_right lt

/-- Search depth is bounded by the number of odd steps, uniformly in the
seed and endpoint. This applies to a smaller source meeting an orbit at
or above the original seed, not to reaching arbitrary lower endpoints. -/
theorem smaller_source_clock_lt {p w x : Nat} (small : w<x) (reaches : x≤citer p w) :
    p < 3*countOdd p w := by
  have h := smaller_source_count_window (F:=1) (by decide) small reaches
    (fun t _ odd => by omega)
  have pow : 2^countEven p w < 2^(2*countOdd p w) := by
    simpa only [Nat.one_pow,Nat.one_mul,show 3*1+1=4 by decide,Nat.pow_mul,
      show (2:Nat)^2=4 by decide] using h
  have lt := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:Nat))).mp pow
  have counts := count_add w p
  omega

/-- An arbitrary positive return satisfies a two-sided integer power window
with its actual counts, at any floor valid for its odd states. -/
theorem cycle_actual_counts_power_window {F p n : Nat} (hn : 0 < n) (hp : 0 < p)
    (ret : citer p n = n)
    (floor : ∀ t < p, citer t n % 2 = 1 → F ≤ citer t n) :
    3 ^ countOdd p n < 2 ^ countEven p n ∧
      F ^ countOdd p n * 2 ^ countEven p n ≤ (3 * F + 1) ^ countOdd p n := by
  refine ⟨cycle_actual_counts_power hn hp ret, ?_⟩
  have h := citer_actual_counts_floor_bound F p n floor
  rw [ret] at h
  exact Nat.le_of_mul_le_mul_right h hn

/-- A sharper strict density constraint for actual counts of a positive return. -/

theorem cycle_actual_odd_density_1719 {n p : Nat} (hn : 0 < n) (hp : 0 < p)
    (hret : citer p n = n) : 1719 * countOdd p n < 665 * p := by
  let a := countEven p n
  let b := countOdd p n
  have hsum : a + b = p := count_add n p
  have hpow : 3 ^ b < 2 ^ a := cycle_actual_counts_power hn hp hret
  have hbase : 2 ^ 1054 < 3 ^ 665 := by decide
  have hratio : 1054 * b < 665 * a := by
    by_cases hb : b = 0
    · omega
    · have hl : 2 ^ (1054 * b) < 3 ^ (665 * b) := by
        simpa [Nat.pow_mul] using Nat.pow_lt_pow_left hbase hb
      have hr : 3 ^ (665 * b) < 2 ^ (665 * a) := by
        simpa [Nat.pow_mul, Nat.mul_comm] using
          Nat.pow_lt_pow_left hpow (by decide : 665 ≠ 0)
      have hh := Nat.lt_trans hl hr
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hh
  change 1719 * b < 665 * p
  omega

private theorem citer_zero_odd_le {p w : Nat} (h : countOdd p w = 0) :
    citer p w ≤ w := by
  induction p generalizing w with
  | zero => exact Nat.le_refl _
  | succ p ih =>
    by_cases he : w % 2 = 0
    · simp only [countOdd, ite_eq_left he, Nat.zero_add] at h
      rw [show citer (p+1) w = citer p (collatz w) from citer_comm p w]
      have hh := ih h
      rw [collatz_even he] at hh ⊢
      omega
    · simp only [countOdd, ite_eq_right he] at h
      omega

/-- At most one odd step increases a source by at most the odd rule,
regardless of the number of intervening halvings. -/
theorem citer_one_odd_upper {p w : Nat} (h : countOdd p w ≤ 1) :
    citer p w ≤ 3*w + 1 := by
  induction p generalizing w with
  | zero => change w ≤ 3*w+1; omega
  | succ p ih =>
    rw [show citer (p+1) w = citer p (collatz w) from citer_comm p w]
    by_cases he : w % 2 = 0
    · simp only [countOdd, ite_eq_left he, Nat.zero_add] at h
      have hh := ih h
      rw [collatz_even he] at hh ⊢
      omega
    · simp only [countOdd, ite_eq_right he] at h
      have hh := citer_zero_odd_le (by omega : countOdd p (collatz w) = 0)
      rw [collatz_odd (by omega : w % 2 = 1)] at hh ⊢
      exact hh

/-- Two odd steps must be separated by an actual halving. The bound
retains that contraction for every standard-clock source segment. -/
theorem citer_two_odd_upper {p w : Nat} (h : countOdd p w ≤ 2) :
    2*citer p w ≤ 9*w + 5 := by
  induction p generalizing w with
  | zero => change 2*w ≤ 9*w+5; omega
  | succ p ih =>
    by_cases he : w % 2 = 0
    · simp only [countOdd, ite_eq_left he, Nat.zero_add] at h
      rw [show citer (p+1) w = citer p (collatz w) from citer_comm p w]
      have hh := ih h
      rw [collatz_even he] at hh ⊢
      omega
    · have step : collatz w = 3*w+1 := collatz_odd (by omega)
      rw [show citer (p+1) w = citer p (collatz w) from citer_comm p w]
      cases p with
      | zero => change 2*collatz w ≤ _; rw [step]; omega
      | succ p =>
        have even : collatz w % 2 = 0 := by rw [step]; omega
        have twice : 2*collatz (collatz w) = 3*w+1 := by
          rw [collatz_even even, step]
          omega
        simp only [countOdd, ite_eq_right he, ite_eq_left even, Nat.zero_add] at h
        rw [show citer (p+1) (collatz w) = citer p (collatz (collatz w)) from citer_comm p (collatz w)]
        have hh := citer_one_odd_upper (by omega : countOdd p (collatz (collatz w)) ≤ 1)
        omega

end CollatzIterate

#print axioms CollatzIterate.cycle_actual_counts_power
#print axioms CollatzIterate.cycle_actual_odd_density_137
#print axioms CollatzIterate.citer_actual_counts_floor_bound
#print axioms CollatzIterate.cycle_actual_counts_power_window
#print axioms CollatzIterate.cycle_actual_odd_density_1719

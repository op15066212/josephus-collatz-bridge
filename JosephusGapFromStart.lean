import WindowJosephus
open JnextC CollatzIterate OrbitMass.PrimitiveWindows

namespace OrbitMass.PrimitiveWindows

/-- On an odd Josephus prefix the common value at pair k is 3^k q - 1
when x+1 = 2^k q. For positive x it is the last common pair only if q is odd. -/
theorem paired_start_closed_form (k x q : ℕ)
    (oddPrefix : ∀ i < k, jiter i x % 2 = 1)
    (factor : 2^k * q = x+1) :
    citer (2*k) x + 1 = 3^k * q := by
  have lostMax := JnextC.lost_max_of_odd_prefix k x oddPrefix
  have expanded := JnextC.jiter_expand k x
  have balanced : 2^k * jiter k x + 2^k = 3^k * x + 3^k := by
    rw [expanded]
    omega
  have divides : 2^k ∣ x+1 := ⟨q, factor.symm⟩
  have sync := JnextC.jiter_eq_citer_two_mul_of_dvd k x divides
  have common : 2^k * (citer (2*k) x + 1) = 3^k * (x+1) := by
    calc
      2^k * (citer (2*k) x + 1) = 2^k * jiter k x + 2^k := by rw [sync, Nat.mul_add, Nat.mul_one]
      _ = 3^k * x + 3^k := balanced
      _ = 3^k * (x+1) := by rw [Nat.mul_add]; simp
  have cancel : 2^k * (citer (2*k) x + 1) = 2^k * (3^k*q) := by
    calc
      _ = 3^k * (x+1) := common
      _ = 3^k * (2^k*q) := by rw [← factor]
      _ = 2^k * (3^k*q) := by ac_rfl
  exact Nat.mul_left_cancel (by positivity) cancel

/-- The quotient after removing the exact 2-adic factor is odd. -/
theorem quotient_after_exact_power_odd (k x q : ℕ)
    (factor : 2^k * q = x+1)
    (exact : ¬ 2^(k+1) ∣ x+1) : q % 2 = 1 := by
  by_contra h
  have even : q % 2 = 0 := by omega
  obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero even
  apply exact
  refine ⟨r, ?_⟩
  rw [Nat.pow_succ]
  calc
    x+1 = 2^k*q := factor.symm
    _ = 2^k*(2*r) := by rw [hr]
    _ = 2^k*2*r := by rw [Nat.mul_assoc]

theorem first_gap_from_start_factor (x k q : ℕ) (hx : 0 < x)
    (factor : 2^k*q = x+1)
    (exact : ¬ 2^(k+1) ∣ x+1) :
    (3^k*q % 4 = 1 ∧ jiter (k+1) x = citer (2*(k+1)) x +
      5 * (citer (2*k) x / 4)) ∨
    (3^k*q % 4 = 3 ∧ jiter (k+1) x + 1 = citer (2*(k+1)) x) := by
  have divides : 2^k ∣ x+1 := ⟨q, factor.symm⟩
  have oddPrefix := (JnextC.jiter_odd_prefix_iff k x).mpr divides
  have closed := paired_start_closed_form k x q oddPrefix factor
  have gap := first_mismatch_gap hx divides exact
  dsimp only at gap
  omega

/-- Starting values 2 and 5 give opposite signed first gaps. -/
theorem first_gap_from_start_examples :
    (3^0*3 % 4 = 3 ∧ jiter 1 2 + 1 = citer 2 2) ∧
    (3^1*3 % 4 = 1 ∧ jiter 2 5 = citer 4 5 + 10) := by decide

/-- The direction and magnitude can both be determined before iterating.
The division in the first branch is natural-number division. -/
theorem first_gap_input_only (x k q : ℕ) (hx : 0 < x)
    (factor : 2^k*q = x+1) (exact : ¬ 2^(k+1) ∣ x+1) :
    (3^k*q % 4 = 1 ∧ jiter (k+1) x = citer (2*(k+1)) x + 5 * (3^k*q / 4)) ∨
    (3^k*q % 4 = 3 ∧ jiter (k+1) x + 1 = citer (2*(k+1)) x) := by
  have gap := first_gap_from_start_factor x k q hx factor exact
  have closed := paired_start_closed_form k x q
    ((JnextC.jiter_odd_prefix_iff k x).mpr ⟨q, factor.symm⟩) factor
  omega

end OrbitMass.PrimitiveWindows

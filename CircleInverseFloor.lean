import CircleOrbitBarrier
import CircleScreenedDouble

namespace JosephusCircleRecovery.CircleReduction
open CollatzIterate

/-- An inverse chain of k odd shortcuts with no extra halving. Writing the
coordinate as x+1 makes the chain homogeneous. -/
theorem paired_inverse_chain (k w : Nat) (pos : 0 < w) :
    citer (2*k) (2^k*w-1) = 3^k*w-1 := by
  induction k generalizing w with
  | zero => simp [citer]
  | succ k ih =>
    have h2 : 0 < (2:Nat)^k := by positivity
    have h3 : 0 < (3:Nat)^k := by positivity
    have p : 0 < 3^k*w := Nat.mul_pos h3 pos
    have e2 : (2:Nat)^(k+1)*w = 2^k*(2*w) := by rw [pow_succ]; ring
    have e3 : (3:Nat)^(k+1)*w = 3*(3^k*w) := by rw [pow_succ]; ring
    have small := ih (2*w) (by omega)
    rw [e2, show 2*(k+1) = 2+2*k by omega, CollatzBridgeSuff.cadd, small, e3]
    have qm : (3:Nat)^k*(2*w) = 2*(3^k*w) := by ring
    rw [qm]
    have odd : (2*(3^k*w)-1)%2 = 1 := by omega
    have eq : collatz (2*(3^k*w)-1) = 2*(3*(3^k*w)-1) := by
      rw [collatz_odd odd]
      omega
    change collatz (collatz (2*(3^k*w)-1)) = 3*(3^k*w)-1
    rw [eq, collatz_even (by omega)]
    omega

/-- At a visit x to the orbit of a least uncovered seed r, every available
inverse chain of this form must start at or above r. -/
theorem LeastEscape.paired_inverse_floor {r : Nat} (h : LeastEscape r)
    (t k : Nat) (hk : 0 < k) (dv : (3:Nat)^k ∣ citer t r+1) :
    3^k*(r+1) ≤ 2^k*(citer t r+1) := by
  obtain ⟨w, hw⟩ := dv
  have wp : 0 < w := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, Nat.mul_zero] at hw
    omega
  have two : 2 ≤ (2:Nat)^k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (show 1 ≤ k by omega)
  have ww : 2 ≤ (2:Nat)^k*w := two.trans (Nat.le_mul_of_pos_right _ wp)
  have meet := paired_inverse_chain k w wp
  have fl := h.meeting_floor (a := t) (b := 2*k) (m := 2^k*w-1) (by omega)
    (show citer t r = citer (2*k) (2^k*w-1) by rw [meet]; omega)
  calc
    3^k*(r+1) ≤ 3^k*(2^k*w) := Nat.mul_le_mul_left _ (by omega)
    _ = 2^k*(citer t r+1) := by rw [hw]; ring

/-- The two-million verification updates the least uncovered seed floor. -/
theorem LeastEscape.double_floor {r : Nat} (h : LeastEscape r) : 2097152 ≤ r := by
  by_contra! small
  exact h.2.1 (fits_below_2097152 h.1 small)

private theorem halve_power (e x : Nat) : citer e (2^e*x) = x := by
  induction e with
  | zero => simp [citer]
  | succ e ih =>
    rw [CollatzBridgeSuff.cadd]
    have he : (2:Nat)^(e+1)*x = 2*(2^e*x) := by rw [pow_succ]; ring
    change citer e (collatz (2^(e+1)*x)) = x
    rw [he, collatz_even (by omega)]
    simpa using ih

/-- A paired inverse chain may start from a dyadic lift of the visited state.
The final halvings then return to the original orbit. -/
theorem LeastEscape.lifted_inverse_floor {r : Nat} (h : LeastEscape r)
    (t k e : Nat) (hk : 0 < k) (dv : (3:Nat)^k ∣ 2^e*citer t r+1) :
    3^k*(r+1) ≤ 2^k*(2^e*citer t r+1) := by
  obtain ⟨w, hw⟩ := dv
  have wp : 0 < w := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, Nat.mul_zero] at hw
    omega
  have two : 2 ≤ (2:Nat)^k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (show 1 ≤ k by omega)
  have ww : 2 ≤ (2:Nat)^k*w := two.trans (Nat.le_mul_of_pos_right _ wp)
  have mid : (3:Nat)^k*w-1 = 2^e*citer t r := by omega
  have reach : citer (2*k+e) (2^k*w-1) = citer t r := by
    rw [show 2*k+e = e+2*k by omega, CollatzBridgeSuff.cadd, paired_inverse_chain k w wp, mid, halve_power]
  have fl := h.meeting_floor (m := 2^k*w-1) (a := t) (b := 2*k+e)
    (by omega) reach.symm
  calc
    3^k*(r+1) ≤ 3^k*(2^k*w) := Nat.mul_le_mul_left _ (by omega)
    _ = 2^k*(2^e*citer t r+1) := by rw [hw]; ring

theorem LeastEscape.mod_twenty_seven_ne_thirteen {r : Nat} (h : LeastEscape r) :
    r%27 ≠ 13 := by
  intro hr
  have rep := Nat.mod_add_div r 27
  have dv : (3:Nat)^3 ∣ 2^1*citer 0 r+1 := by
    refine ⟨2*(r/27)+1, ?_⟩
    change 2*r+1 = 27*(2*(r/27)+1)
    omega
  have floor := h.lifted_inverse_floor 0 3 1 (by decide) dv
  change 27*(r+1) ≤ 8*(2*r+1) at floor
  omega

theorem LeastEscape.mod_eighty_one_ne_twenty {r : Nat} (h : LeastEscape r) :
    r%81 ≠ 20 := by
  intro hr
  have rep := Nat.mod_add_div r 81
  have dv : (3:Nat)^4 ∣ 2^2*citer 0 r+1 := by
    refine ⟨4*(r/81)+1, ?_⟩
    change 4*r+1 = 81*(4*(r/81)+1)
    omega
  have floor := h.lifted_inverse_floor 0 4 2 (by decide) dv
  change 81*(r+1) ≤ 16*(4*r+1) at floor
  omega

/-- Every contracting dyadic lift excludes one exact congruence at the root. -/
theorem LeastEscape.no_contracting_lift {r : Nat} (h : LeastEscape r)
    (k e : Nat) (hk : 0 < k) (contract : (2:Nat)^k * 2^e < 3^k) :
    ¬ (3:Nat)^k ∣ 2^e*r+1 := by
  intro dv
  have hfloor := h.lifted_inverse_floor 0 k e hk dv
  change 3^k*(r+1) ≤ 2^k*(2^e*r+1) at hfloor
  have cmp : (2:Nat)^k ≤ 2^k * 2^e := Nat.le_mul_of_pos_right _ (by positivity)
  have step := Nat.mul_le_mul_right (r+1) (Nat.succ_le_of_lt contract)
  have mono := Nat.mul_le_mul_right r contract.le
  simp only [Nat.mul_add, Nat.mul_one] at step hfloor
  rw [← Nat.mul_assoc] at hfloor
  omega

/-- On exact lifted witnesses, the integer step contracts if and only if its
multiplicative coefficient contracts. No exceptional small input is needed. -/
theorem lifted_inverse_strict_iff {x k e w : Nat} (wp : 0 < w)
    (lift : 2^e*x+1 = 3^k*w) : 2^k*w-1 < x ↔ (2:Nat)^k * 2^e < 3^k := by
  have positive : 0 < (2:Nat)^k*w := Nat.mul_pos (by positivity) wp
  have product : (2:Nat)^e*(2^k*w) = (2^k*2^e)*w := by ring
  constructor
  · intro drop
    have le : 2^k*w ≤ x := by omega
    have scaled := Nat.mul_le_mul_left ((2:Nat)^e) le
    rw [product] at scaled
    have h : (2:Nat)^k * 2^e * w < 3^k*w := by omega
    exact Nat.lt_of_mul_lt_mul_right h
  · intro contract
    have scaled := Nat.mul_lt_mul_of_pos_right contract wp
    rw [← product] at scaled
    have le : 2^e*(2^k*w) ≤ 2^e*x := by omega
    have lo := Nat.le_of_mul_le_mul_left le (by positivity : 0 < (2:Nat)^e)
    omega

/-- At the end of the paired prefix from 2^j*u−1, any exact zero-lift
inverse that goes deeper than j is already an inverse of the original seed. -/
theorem paired_inverse_prefix_cancel (j h u w : Nat) (up : 0 < u)
    (witness : citer (2*j) (2^j*u-1)+1 = 3^(j+h)*w) :
    (2^j*u-1)+1 = 3^h*(2^j*w) ∧
      2^(j+h)*w-1 = 2^h*(2^j*w)-1 := by
  rw [paired_inverse_chain j u up] at witness
  have positive : 0 < (3:Nat)^j*u := Nat.mul_pos (by positivity) up
  have eq : (3:Nat)^j*u = 3^(j+h)*w := by omega
  rw [pow_add, Nat.mul_assoc] at eq
  have cancel : u = 3^h*w := Nat.eq_of_mul_eq_mul_left (by positivity) eq
  have p2 : 0 < (2:Nat)^j*u := Nat.mul_pos (by positivity) up
  constructor
  · rw [show (2:Nat)^j*u-1+1 = 2^j*u by omega, cancel]
    ring
  · rw [pow_add]
    congr 1
    ring

/-- A zero-lift inverse of depth at most the paired prefix length returns
to an already visited state, and therefore cannot reduce the seed. -/
theorem paired_inverse_prefix_retrace (k d u w : Nat) (up : 0 < u)
    (witness : citer (2*(k+d)) (2^(k+d)*u-1)+1 = 3^k*w) :
    2^k*w-1 = citer (2*d) (2^(k+d)*u-1) ∧ 2^(k+d)*u-1 ≤ 2^k*w-1 := by
  rw [paired_inverse_chain (k+d) u up] at witness
  have hp : 0 < (3:Nat)^(k+d)*u := Nat.mul_pos (by positivity) up
  have eq : (3:Nat)^(k+d)*u = 3^k*w := by omega
  rw [pow_add, Nat.mul_assoc] at eq
  have cancel : 3^d*u = w := Nat.eq_of_mul_eq_mul_left (by positivity) eq
  have seed : (2:Nat)^(k+d)*u = 2^d*(2^k*u) := by rw [pow_add]; ring
  constructor
  · rw [seed, paired_inverse_chain d (2^k*u) (Nat.mul_pos (by positivity) up), ← cancel]
    congr 1
    ring
  · rw [seed, ← cancel]
    have le : (2:Nat)^d ≤ 3^d := Nat.pow_le_pow_left (by decide) d
    apply Nat.sub_le_sub_right
    calc
      (2:Nat)^d*(2^k*u) ≤ 3^d*(2^k*u) := Nat.mul_le_mul_right _ le
      _ = 2^k*(3^d*u) := by ring

/-- Searching the entire zero-lift inverse family after a paired prefix adds
no strictly smaller predecessor that was unavailable at the original seed. -/
theorem paired_inverse_prefix_no_new_smaller (j k u w : Nat) (up : 0 < u)
    (witness : citer (2*j) (2^j*u-1)+1 = 3^k*w)
    (drop : 2^k*w-1 < 2^j*u-1) :
    ∃ h > 0, ∃ z : Nat, (2^j*u-1)+1 = 3^h*z ∧ 2^k*w-1 = 2^h*z-1 := by
  by_cases short : k ≤ j
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le short
    exact (not_lt_of_ge (paired_inverse_prefix_retrace k d u w up witness).2 drop).elim
  · have le : j ≤ k := by omega
    obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le le
    obtain ⟨eq, val⟩ := paired_inverse_prefix_cancel j h u w up witness
    exact ⟨h, by omega, 2^j*w, eq, val⟩

/-- A positive lift after just one paired step can give a smaller meeting
seed even when all positive-depth lifted inverse chains at the root are absent. -/
theorem positive_lift_after_paired_step (q : Nat) :
    let r := 273+4374*q
    let x := 410+6561*q
    let y := 255+4096*q
    0 < y ∧ y < r ∧ citer 2 r = x ∧ citer 20 y = x ∧
      2^4*x+1 = 3^8*(1+16*q) ∧
      ∀ e k : Nat, 0 < k → ¬ (3:Nat)^k ∣ 2^e*r+1 := by
  dsimp only
  have left := paired_inverse_chain 1 (137+2187*q) (by omega)
  norm_num at left
  have reachLeft : citer 2 (273+4374*q) = 410+6561*q := by
    rw [← show 2*(137+2187*q)-1 = 273+4374*q by omega]
    exact left.trans (by omega)
  have right := paired_inverse_chain 8 (1+16*q) (by omega)
  norm_num at right
  have reachRight : citer 20 (255+4096*q) = 410+6561*q := by
    rw [show (20:Nat) = 4+16 by decide, CollatzBridgeSuff.cadd]
    rw [← show 256*(1+16*q)-1 = 255+4096*q by omega, right]
    rw [show 6561*(1+16*q)-1 = 2^4*(410+6561*q) by norm_num; omega, halve_power]
  refine ⟨by omega, by omega, reachLeft, reachRight, by norm_num; omega, ?_⟩
  intro e k hk wit
  have a : 3 ∣ (3:Nat)^k := by
    simpa using Nat.pow_dvd_pow 3 (show 1 ≤ k by omega)
  have b : 3 ∣ 273+4374*q := ⟨91+1458*q, by omega⟩
  have c : 3 ∣ 2^e*(273+4374*q) := dvd_mul_of_dvd_right b _
  obtain ⟨i, hi⟩ := dvd_trans a wit
  obtain ⟨j, hj⟩ := c
  omega

end JosephusCircleRecovery.CircleReduction

import CircleOrbitBarrier
import Mathlib.NumberTheory.Multiplicity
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

/-- Subtract the paired prefix from a lifted inverse witness. The strict
comparison is with the original seed, not with the last orbit point. -/
theorem positive_lift_residual (j h e u w : Nat) (jp : 0 < j) (ep : 0 < e)
    (up : 0 < u) (wp : 0 < w)
    (wit : 2^e * (citer (2*j) (2^j*u-1)) + 1 = 3^(j+h)*w) :
    (2^(j+h)*w-1 < 2^j*u-1 ↔ (2:Nat)^h*2^e < 3^h) := by
  rw [paired_inverse_chain j u up] at wit
  let a : Nat := 3^j
  let b : Nat := 3^h
  let l : Nat := 2^e
  let c : Nat := 2^h
  have ap : 0 < a := by dsimp [a]; positivity
  have lp : 0 < l := by dsimp [l]; positivity
  have hp : 0 < a*u := Nat.mul_pos ap up
  have ah : 1 < a := by dsimp [a]; exact Nat.one_lt_pow (by omega) (by decide)
  have lh : 1 < l := by dsimp [l]; exact Nat.one_lt_pow (by omega) (by decide)
  have eq : a*(l*u)+1 = a*(b*w)+l := by
    have lin := Nat.mul_add l (a*u-1) 1
    rw [show a*u-1+1 = a*u by omega, Nat.mul_one] at lin
    rw [pow_add, Nat.mul_assoc] at wit
    change l*(a*u-1)+1 = a*(b*w) at wit
    rw [show a*(l*u) = l*(a*u) by ring]
    omega
  have seeds : (2^(j+h)*w-1 < 2^j*u-1) ↔ c*w < u := by
    rw [pow_add, Nat.mul_assoc]
    change 2^j*(c*w)-1 < 2^j*u-1 ↔ c*w < u
    have hu : 0 < (2:Nat)^j*u := Nat.mul_pos (by positivity) up
    have hw : 0 < (2:Nat)^j*(c*w) := Nat.mul_pos (by positivity) (Nat.mul_pos (by dsimp [c]; positivity) wp)
    rw [show (2^j*(c*w)-1 < 2^j*u-1) ↔ 2^j*(c*w) < 2^j*u by omega]
    exact ⟨Nat.lt_of_mul_lt_mul_left, fun lt => Nat.mul_lt_mul_of_pos_left lt (by positivity)⟩
  rw [seeds]
  change c*w < u ↔ c*l < b
  have ac : a*l+1 > l := by
    have mul := Nat.mul_le_mul_right l (show 1 ≤ a by omega)
    simp only [Nat.one_mul] at mul
    omega
  have compare : (a*l)*(c*w) = a*((c*l)*w) := by ring
  constructor
  · intro lt
    have le := Nat.mul_le_mul_left (a*l) (Nat.succ_le_of_lt lt)
    rw [Nat.mul_succ, compare, show (a*l)*u = a*(l*u) by ring] at le
    have strict : a*((c*l)*w) < a*(b*w) := by omega
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_left strict)
  · intro lt
    by_contra! le
    have q := Nat.mul_le_mul_left (a*l) le
    rw [compare, Nat.mul_assoc] at q
    have s := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right lt wp) ap
    omega

/-- A contracting witness of depth j+h leaves more residual depth than
lift steps, and its total depth is bounded by the seed's binary logarithm. -/
theorem positive_lift_residual_clock (j h e u w : Nat) (jp : 0 < j) (ep : 0 < e)
    (up : 0 < u) (wp : 0 < w)
    (wit : 2^e * citer (2*j) (2^j*u-1) + 1 = 3^(j+h)*w)
    (drop : 2^(j+h)*w-1 < 2^j*u-1) :
    e < h ∧ j+h ≤ (2^j*u-1).log2 := by
  have gain := (positive_lift_residual j h e u w jp ep up wp wit).mp drop
  constructor
  · by_contra! le
    have p := Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) le
    have comp : (3:Nat)^h ≤ 4^h := Nat.pow_le_pow_left (by decide) h
    have eq : (4:Nat)^h = 2^h*2^h := by rw [← mul_pow]; norm_num
    exact (not_lt_of_ge ((comp.trans_eq eq).trans (Nat.mul_le_mul_left _ p))) gain
  · have lo := Nat.le_mul_of_pos_right ((2:Nat)^(j+h)) wp
    have p : 0 < (2:Nat)^(j+h) := by positivity
    exact (Nat.le_log2 (by omega : 2^j*u-1 ≠ 0)).mpr (by omega)


private theorem ternary_lift_period (j e : Nat) (jp : 0 < j) (ep : 0 < e)
    (dv : (3:Nat)^j ∣ 2^e-1) : 2*3^(j-1) ∣ e := by
  have d3 : 3 ∣ (2:Nat)^e-1 := dvd_trans (by simpa using Nat.pow_dvd_pow 3 jp) dv
  have modPow : ∀ t : Nat, (4:Nat)^t % 3 = 1 := by
    intro t
    induction t with
    | zero => decide
    | succ t ih => rw [pow_succ, Nat.mul_mod, ih]
  have evenE : e%2 = 0 := by
    by_contra! ne
    have rep := Nat.mod_add_div e 2
    have repr : e = 2*(e/2)+1 := by omega
    have m : (2:Nat)^e % 3 = 2 := by
      rw [repr, pow_succ, pow_mul, Nat.mul_mod]
      change (4^(e/2)%3*(2%3))%3 = 2
      rw [modPow]
    have p : 0 < (2:Nat)^e := by positivity
    have z := Nat.mod_eq_zero_of_dvd d3
    omega
  let t := e/2
  have et : e = 2*t := by dsimp [t]; omega
  have tp : t ≠ 0 := by omega
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have lte := Nat.multiplicity_pow_sub_pow (p := 3) (x := 4) (y := 1)
    (by decide) (by decide) (by decide) (by decide) tp
  have value : multiplicity 3 ((4:Nat)^t-1) = 1 + multiplicity 3 t := by
    simpa using lte
  have nt : (4:Nat)^t-1 ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow tp (by decide))
  rw [et, pow_mul] at dv
  change (3:Nat)^j ∣ 4^t-1 at dv
  have le := (Nat.pow_dvd_iff_le_multiplicity (by decide : (3:Nat) ≠ 1) nt).mp dv
  have divt : (3:Nat)^(j-1) ∣ t :=
    (Nat.pow_dvd_iff_le_multiplicity (by decide : (3:Nat) ≠ 1) tp).mpr (by omega)
  rw [et]
  exact Nat.mul_dvd_mul_left 2 divt

private theorem prefix_lift_dvd (j k e u w m : Nat) (up : 0 < u)
    (mj : m ≤ j) (mk : m ≤ k)
    (wit : 2^e*citer (2*j) (2^j*u-1)+1 = 3^k*w) : (3:Nat)^m ∣ 2^e-1 := by
  rw [paired_inverse_chain j u up] at wit
  have hp : 0 < (3:Nat)^j*u := Nat.mul_pos (by positivity) up
  have lin := Nat.mul_add (2^e) ((3:Nat)^j*u-1) 1
  rw [show (3:Nat)^j*u-1+1 = 3^j*u by omega, Nat.mul_one] at lin
  have eq : (2:Nat)^e-1 = 3^j*(u*2^e)-3^k*w := by
    rw [show (3:Nat)^j*(u*2^e) = 2^e*(3^j*u) by ring]
    omega
  rw [eq]
  exact Nat.dvd_sub (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 mj) _)
    (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 mk) _)

private theorem shallow_lift_no_drop (j k e u w : Nat) (up : 0 < u) (ep : 0 < e)
    (kj : k ≤ j) (wit : 2^e*citer (2*j) (2^j*u-1)+1 = 3^k*w) :
    2^j*u-1 ≤ 2^k*w-1 := by
  have div := prefix_lift_dvd j k e u w k up kj le_rfl wit
  have big : 1 < (2:Nat)^e := Nat.one_lt_pow (by omega) (by decide)
  have le : (3:Nat)^k ≤ 2^e := (Nat.le_of_dvd (by omega) div).trans (Nat.sub_le ..)
  rw [paired_inverse_chain j u up] at wit
  have bound := Nat.mul_le_mul_right ((3:Nat)^j*u-1) le
  have strict : (3:Nat)^k*(3^j*u-1) < 3^k*w := by omega
  have ww := Nat.lt_of_mul_lt_mul_left strict
  have p := Nat.pow_le_pow_left (by decide : (2:Nat) ≤ 3) j
  have cmp := Nat.mul_le_mul_right u p
  have seed : 2^j*u ≤ w := by omega
  exact Nat.sub_le_sub_right (seed.trans (Nat.le_mul_of_pos_left w (by positivity))) 1

/-- A contracting positive lift after j≥1 paired steps needs at least
j+2⋅3^(j−1)+1 bits in the floor-logarithm of the original seed. -/
theorem positive_lift_prefix_cutoff (j k e u w : Nat) (jp : 0 < j) (ep : 0 < e)
    (up : 0 < u) (wp : 0 < w)
    (wit : 2^e*citer (2*j) (2^j*u-1)+1 = 3^k*w)
    (drop : 2^k*w-1 < 2^j*u-1) :
    j+2*3^(j-1)+1 ≤ (2^j*u-1).log2 := by
  have jk : j < k := by
    by_contra! kj
    exact (not_lt_of_ge (shallow_lift_no_drop j k e u w up ep kj wit)) drop
  have dv := prefix_lift_dvd j k e u w j up le_rfl jk.le wit
  have eMin : 2*3^(j-1) ≤ e := Nat.le_of_dvd ep (ternary_lift_period j e jp ep dv)
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le jk.le
  obtain ⟨eh, cap⟩ := positive_lift_residual_clock j h e u w jp ep up wp wit drop
  omega

private theorem pow_three_succ_lower (n : Nat) : n+1 ≤ (3:Nat)^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

/-- A known power of three dividing the normalized seed increases the lower
bound for the lift after an initial paired prefix. -/
theorem positive_lift_residual_divisor_cutoff (j h e u w s : Nat)
    (jp : 0 < j) (ep : 0 < e) (up : 0 < u) (wp : 0 < w)
    (du : (3:Nat)^s ∣ u)
    (wit : 2^e*citer (2*j) (2^j*u-1)+1 = 3^(j+h)*w)
    (drop : 2^(j+h)*w-1 < 2^j*u-1) :
    s < h ∧ 2*3^(j+s-1) ∣ e ∧ j+2*3^(j+s-1)+1 ≤ (2^j*u-1).log2 := by
  obtain ⟨eh, cap⟩ := positive_lift_residual_clock j h e u w jp ep up wp wit drop
  rw [paired_inverse_chain j u up] at wit
  have hp : 0 < (3:Nat)^j*u := Nat.mul_pos (by positivity) up
  have lin := Nat.mul_add (2^e) ((3:Nat)^j*u-1) 1
  rw [show (3:Nat)^j*u-1+1 = 3^j*u by omega, Nat.mul_one] at lin
  have eq : (2:Nat)^e-1 = (3^j*u)*2^e-3^(j+h)*w := by
    rw [Nat.mul_comm (3^j*u) (2^e)]
    omega
  have div (m : Nat) (ms : m ≤ s) (mh : m ≤ h) : 2*3^(j+m-1) ∣ e := by
    apply ternary_lift_period (j+m) e (by omega) ep
    rw [eq]
    apply Nat.dvd_sub
    · rw [pow_add]
      exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left _ (dvd_trans (Nat.pow_dvd_pow 3 ms) du)) _
    · exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 (by omega)) _
  have sh : s<h := by
    by_contra! hs
    have emin := Nat.le_of_dvd ep (div h hs le_rfl)
    have p := pow_three_succ_lower (j+h-1)
    omega
  have de := div s le_rfl sh.le
  have emin := Nat.le_of_dvd ep de
  exact ⟨sh, de, by omega⟩

/-- Apply the divisor cutoff without assuming in advance that the witness
has depth exceeding the paired prefix. -/
theorem positive_lift_prefix_divisor_cutoff (j k e u w s : Nat)
    (jp : 0 < j) (ep : 0 < e) (up : 0 < u) (wp : 0 < w)
    (du : (3:Nat)^s ∣ u)
    (wit : 2^e*citer (2*j) (2^j*u-1)+1 = 3^k*w)
    (drop : 2^k*w-1 < 2^j*u-1) :
    j+s < k ∧ 2*3^(j+s-1) ∣ e ∧ j+2*3^(j+s-1)+1 ≤ (2^j*u-1).log2 := by
  have jk : j < k := by
    by_contra! kj
    exact (not_lt_of_ge (shallow_lift_no_drop j k e u w up ep kj wit)) drop
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le jk.le
  obtain ⟨sh, de, cap⟩ := positive_lift_residual_divisor_cutoff j h e u w s jp ep up wp du wit drop
  exact ⟨by omega, de, cap⟩

/-- A shrinking positive inverse lift has the same exact ternary factor in
its lift quotient as in the normalized seed. -/
theorem positive_lift_prefix_exact_divisor (j k e u w s : Nat)
    (jp : 0 < j) (ep : 0 < e) (up : 0 < u) (wp : 0 < w)
    (du : (3:Nat)^s ∣ u) (un : ¬ (3:Nat)^(s+1) ∣ u)
    (wit : 2^e*citer (2*j) (2^j*u-1)+1 = 3^k*w)
    (drop : 2^k*w-1 < 2^j*u-1) :
    2*3^(j+s-1) ∣ e ∧ ¬ 2*3^(j+s) ∣ e := by
  obtain ⟨depth, lower, _⟩ := positive_lift_prefix_divisor_cutoff j k e u w s jp ep up wp du wit drop
  refine ⟨lower, ?_⟩
  rintro ⟨m, em⟩
  let t := (3:Nat)^(j+s)*m
  have et : e = 2*t := by rw [em]; dsimp [t]; ring
  have tp : t ≠ 0 := by intro hz; rw [hz] at et; omega
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hv : multiplicity 3 ((4:Nat)^t-1) = 1 + multiplicity 3 t := by
    simpa using Nat.multiplicity_pow_sub_pow (p := 3) (x := 4) (y := 1)
      (by decide) (by decide) (by decide) (by decide) tp
  have vt : j+s ≤ multiplicity 3 t :=
    (Nat.pow_dvd_iff_le_multiplicity (by decide : (3:Nat) ≠ 1) tp).mp (dvd_mul_right _ _)
  have nt : (4:Nat)^t-1 ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow tp (by decide))
  have de : (3:Nat)^(j+(s+1)) ∣ 2^e-1 := by
    rw [et, pow_mul]
    change (3:Nat)^(j+(s+1)) ∣ 4^t-1
    exact (Nat.pow_dvd_iff_le_multiplicity (by decide : (3:Nat) ≠ 1) nt).mpr (by omega)
  rw [paired_inverse_chain j u up] at wit
  have hp : 0 < (3:Nat)^j*u := Nat.mul_pos (by positivity) up
  have lin := Nat.mul_add (2^e) ((3:Nat)^j*u-1) 1
  rw [show (3:Nat)^j*u-1+1 = 3^j*u by omega, Nat.mul_one] at lin
  have epow : 0 < (2:Nat)^e := by positivity
  have sub : (2:Nat)^e - 1 + 1 = 2^e := Nat.sub_add_cancel epow
  have eq : (3:Nat)^j*(u*2^e) = (2^e-1)+3^k*w := by
    rw [show (3:Nat)^j*(u*2^e) = 2^e*(3^j*u) by ring]
    omega
  have db : (3:Nat)^(j+(s+1)) ∣ 3^j*(u*2^e) := by
    rw [eq]
    exact Nat.dvd_add de (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 (by omega)) _)
  rw [pow_add] at db
  obtain ⟨q, hq⟩ := db
  have dprod : (3:Nat)^(s+1) ∣ u*2^e := by
    refine ⟨q, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (show 0 < (3:Nat)^j by positivity)
    simpa only [Nat.mul_assoc] using hq
  have co : Nat.Coprime ((3:Nat)^(s+1)) ((2:Nat)^e) :=
    Nat.coprime_pow_primes _ _ (by decide) (by decide) (by decide)
  exact un (co.dvd_of_dvd_mul_right dprod)

/-- Among exact inverses of one positive lifted numerator, the maximal
ternary depth minimizes the seed. Thus testing a fixed lift needs one depth. -/
theorem inverse_exists_smaller_iff_max_depth (n r : Nat) (hn : 0 < n) :
    (∃ k w : Nat, 0 < k ∧ 0 < w ∧ n = 3^k*w ∧ 2^k*w-1 < r) ↔
    0 < padicValNat 3 n ∧ 2^(padicValNat 3 n)*(n/3^(padicValNat 3 n))-1 < r := by
  rw [Nat.padicValNat_def]
  let K := multiplicity 3 n
  let W := n/3^K
  change (∃ k w : Nat, 0 < k ∧ 0 < w ∧ n = 3^k*w ∧ 2^k*w-1 < r) ↔
    0 < K ∧ 2^K*W-1 < r
  have exactK : n = 3^K*W := (Nat.mul_div_cancel' (pow_multiplicity_dvd 3 n)).symm
  have wp : 0 < W := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.mul_zero] at exactK
    exact (Nat.ne_of_gt hn) exactK
  constructor
  · rintro ⟨k, w, kp, _, hk, lt⟩
    have divk : (3:Nat)^k ∣ n := ⟨w, hk⟩
    have le : k ≤ K := (Nat.pow_dvd_iff_le_multiplicity (by decide : (3:Nat) ≠ 1) (by omega : n ≠ 0)).mp divk
    have Kp : 0 < K := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le le
    have mul_eq : (3:Nat)^k*w = 3^k*(3^d*W) := by rw [← hk, exactK, hd, pow_add, Nat.mul_assoc]
    have p3 : 0 < (3:Nat)^k := Nat.pow_pos (by decide)
    have eq := Nat.eq_of_mul_eq_mul_left p3 mul_eq
    have cmp : (2:Nat)^d*W ≤ 3^d*W := Nat.mul_le_mul_right W (Nat.pow_le_pow_left (by decide) d)
    have bound : (2:Nat)^K*W ≤ 2^k*w := by
      rw [eq, hd, pow_add, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ cmp
    exact ⟨Kp, (Nat.sub_le_sub_right bound 1).trans_lt lt⟩
  · rintro ⟨kp, lt⟩
    exact ⟨K, W, kp, wp, exactK, lt⟩

/-- Every numerator of an exact inverse with a seed strictly below a
threshold of at most L+1 bits is bounded by 3^L. -/
theorem inverse_numerator_le_of_seed_lt (L r k w : Nat) (hw : 0 < w)
    (hr : r < 2^(L+1)) (h : 2^k*w-1 < r) : 3^k*w ≤ 3^L := by
  have pk : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
  have hn : (2:Nat)^k*w < 2^(L+1) := by omega
  have boundk : k ≤ L := by
    by_contra! noise
    have p := Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (show L+1 ≤ k by omega)
    exact (not_lt_of_ge (p.trans (Nat.le_mul_of_pos_right _ hw))) hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le boundk
  have hwlt : w < (2:Nat)^(d+1) := by
    rw [show k+d+1 = k+(d+1) by omega, pow_add] at hn
    exact Nat.lt_of_mul_lt_mul_left hn
  have comp (d : Nat) : (2:Nat)^(d+1) ≤ 3^d + 1 := by
    induction d with
    | zero => decide
    | succ d ih =>
      rw [pow_succ 2 (d+1), pow_succ 3 d]
      have hp : 0 < (3:Nat)^d := Nat.pow_pos (by decide)
      omega
  rw [pow_add]
  exact Nat.mul_le_mul_left _ (by have h := comp d; omega)

/-- The numerator bound is attained when the threshold straddles the two
consecutive binary powers. This is sharp for unrestricted numerators, not for a fixed orbit. -/
theorem inverse_numerator_sharp (L r : Nat) (low : 2^L ≤ r)
    (high : r < 2^(L+1)) :
    (∃ k w : Nat, 0 < w ∧ 2^k*w-1 < r ∧ 3^k*w = 3^L) ∧
    (∀ k w : Nat, 0 < w → 2^k*w-1 < r → 3^k*w ≤ 3^L) := by
  refine ⟨⟨L, 1, Nat.one_pos, ?_, by simp⟩, ?_⟩
  · have p : 0 < (2:Nat)^L := Nat.pow_pos (by decide)
    rw [Nat.mul_one]
    omega
  · intro k w wp h
    exact inverse_numerator_le_of_seed_lt L r k w wp high h

end JosephusCircleRecovery.CircleReduction

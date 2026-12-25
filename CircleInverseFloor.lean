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

end JosephusCircleRecovery.CircleReduction

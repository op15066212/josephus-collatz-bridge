import Mathlib.Data.Nat.ModEq

/- Algebraic part of docs/PairedClasses.md, section 2 (6d99aae).
   No size bound, orbit, or existence of a witness for each position is assumed. -/
namespace PairedClassBridge

def AtPos (E C d q a : ℕ) : Prop :=
  C * (27*q+1) + E * 2^a ≡ 3*E [MOD E * 2^d]

/-- Positions below d cannot share a residue class of q. -/
theorem separate {E C d q q' a a' : ℕ} (hE : 0 < E) (ha : a < d) (hb : a' < d)
    (h : AtPos E C d q a) (h' : AtPos E C d q' a')
    (hq : q ≡ q' [MOD E * 2^d]) : a = a' := by
  unfold AtPos at h h'
  have one : 1 ≡ 1 [MOD E * 2^d] := by rfl
  have common := ((hq.mul_left 27).add one).mul_left C
  have scaled := common.add_left_cancel (h.trans h'.symm)
  have powers := Nat.ModEq.mul_left_cancel' (Nat.ne_of_gt hE) scaled
  exact Nat.pow_right_injective (by decide : 2 ≤ 2)
    (powers.eq_of_lt_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) ha)
      (Nat.pow_lt_pow_right (by decide : 1 < 2) hb))

/-- At zero the full factor for the next cancellation is 2*E. -/
theorem zero_reduce (E C l q : ℕ) :
    AtPos E C (l+1) q 0 ↔ C * (27*q+1) ≡ 2*E [MOD (2*E)*2^l] := by
  have m : E * 2^(l+1) = (2*E)*2^l := by
    rw [Nat.pow_succ, Nat.mul_comm (2^l) 2, ← Nat.mul_assoc, Nat.mul_comm E 2]
  unfold AtPos
  rw [m, Nat.pow_zero, Nat.mul_one, show 3*E = E+2*E by omega, Nat.add_comm (C * (27*q+1)) E]
  have same : E ≡ E [MOD (2*E)*2^l] := by rfl
  exact ⟨fun h => same.add_left_cancel h, fun h => same.add h⟩

/-- The original parameter equations, including both oddness facts but no
    auxiliary lower bound on s, characterize position zero when l is positive. -/
theorem zero_iff (N l q : ℕ) (hl : 0 < l) :
    AtPos (2^(N+1)) (3^(N+1)) (l+1) q 0 ↔
      q%2 = 1 ∧ ∃ s : ℕ, s%2 = 1 ∧ 27*q+1 = 2^(N+2)*s ∧
        ∃ v : ℕ, 3^(N+1)*s = 2^l*v+1 := by
  have et : 2 * 2^(N+1) = 2^(N+2) := by
    rw [Nat.mul_comm, Nat.pow_succ 2 (N+1)]
  rw [zero_reduce, et]
  have hm : 0 < 2^(N+2) := Nat.pow_pos (by decide)
  have cop : Nat.Coprime (2^(N+2)) (3^(N+1)) :=
    ((show Nat.Coprime 2 3 by decide).pow_left (N+2)).pow_right (N+1)
  have hd : 2 ∣ 2^l := by
    simpa only [Nat.pow_one] using Nat.pow_dvd_pow 2 (show 1 ≤ l from hl)
  have hp : 1 < 2^l := by
    simpa only [Nat.pow_zero] using Nat.pow_lt_pow_right (by decide : 1 < 2) hl
  constructor
  · intro h
    have dvd := (h.dvd_iff (Nat.dvd_mul_right (2^(N+2)) (2^l))).mpr (dvd_refl _)
    obtain ⟨s, hs⟩ := cop.dvd_of_dvd_mul_left dvd
    have oddq : q%2 = 1 := by
      rw [← et, Nat.mul_assoc] at hs
      omega
    rw [hs, Nat.mul_left_comm (3^(N+1)) (2^(N+2)) s] at h
    have cs : 3^(N+1)*s ≡ 1 [MOD 2^l] := by
      apply Nat.ModEq.mul_left_cancel' (Nat.ne_of_gt hm)
      rw [Nat.mul_one]
      exact h
    have odds : s%2 = 1 := by
      have h2 : (3^(N+1)*s)%2 = 1 := cs.of_dvd hd
      by_contra bad
      have es : s%2 = 0 := by omega
      rw [Nat.mul_mod, es, Nat.mul_zero] at h2
      omega
    have rem : (3^(N+1)*s)%2^l = 1 := Eq.trans cs (Nat.mod_eq_of_lt hp)
    have split := Nat.mod_add_div (3^(N+1)*s) (2^l)
    rw [rem] at split
    exact ⟨oddq, s, odds, hs, (3^(N+1)*s)/2^l, split.symm.trans (Nat.add_comm 1 _)⟩
  · rintro ⟨_, s, _, hs, v, hv⟩
    have cs : 3^(N+1)*s ≡ 1 [MOD 2^l] := by
      rw [hv]
      have z : 2^l*v ≡ 0 [MOD 2^l] := by
        unfold Nat.ModEq
        rw [Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right _ _), Nat.zero_mod]
      have same : 1 ≡ 1 [MOD 2^l] := by rfl
      simpa only [Nat.zero_add] using z.add same
    rw [hs, Nat.mul_left_comm (3^(N+1)) (2^(N+2)) s]
    simpa only [Nat.mul_one] using cs.mul_left' (2^(N+2))

#print axioms separate
#print axioms zero_reduce
#print axioms zero_iff

-- Positions at and above the cut can collide.
example : AtPos 2 1 1 3 1 ∧ AtPos 2 1 1 3 2 ∧ (1:ℕ) ≠ 2 := by
  unfold AtPos Nat.ModEq
  decide

-- Cancelling 2 without changing the modulus is unsound.
example : (2*1 ≡ 2*3 [MOD 2*2]) ∧ ¬ (1 ≡ 3 [MOD 2*2]) := by
  unfold Nat.ModEq
  decide

end PairedClassBridge

namespace PairedClassBridge

/-- An affine congruence with invertible coefficient has a single solution
    class. Subtract only a reduced residue from M, never B from R. -/
theorem affine_class (A B R M : ℕ) (hm : 1 < M) (hc : Nat.Coprime A M) :
    ∃ x : ℕ, x < M ∧ ∀ y : ℕ, (A*y+B ≡ R [MOD M]) ↔ y ≡ x [MOD M] := by
  obtain ⟨u, _, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc hm
  have inv : A*u ≡ 1 [MOD M] := hu.trans (Nat.mod_eq_of_lt hm).symm
  have pos : 0 < M := by omega
  let w := R + (M - B%M)
  have shift : w + B ≡ R [MOD M] := by
    have small := Nat.mod_lt B pos
    have h : w + B%M = R + M := by unfold w; omega
    have z : M ≡ 0 [MOD M] := by
      unfold Nat.ModEq
      rw [Nat.mod_self, Nat.zero_mod]
    have sum : R + M ≡ R [MOD M] := by
      simpa only [Nat.add_zero] using z.add_left R
    have b := (Nat.mod_modEq B M).symm.add_left w
    rw [h] at b
    exact b.trans sum
  have prod : A*(u*w) ≡ w [MOD M] := by
    rw [← Nat.mul_assoc]
    simpa only [Nat.one_mul] using inv.mul_right w
  have root : A*((u*w)%M)+B ≡ R [MOD M] :=
    ((((Nat.mod_modEq (u*w) M).mul_left A).trans prod).add_right B).trans shift
  refine ⟨_, Nat.mod_lt (u*w) pos, ?_⟩
  intro y
  constructor
  · intro h
    have bb : B ≡ B [MOD M] := by rfl
    exact Nat.ModEq.cancel_left_of_coprime hc.symm (bb.add_right_cancel (h.trans root.symm))
  · intro h
    exact ((h.mul_left A).add_right B).trans root

/-- Every solution for the specified powers is odd, even when d = 0. -/
theorem odd_solution {N d q a : ℕ}
    (h : AtPos (2^(N+1)) (3^(N+1)) d q a) : q%2 = 1 := by
  unfold AtPos at h
  have ev : 2 ∣ 2^(N+1) := ⟨2^N, by rw [Nat.pow_succ, Nat.mul_comm]⟩
  have plus := (h.dvd_iff (dvd_mul_of_dvd_left ev (2^d))).mpr (dvd_mul_of_dvd_right ev 3)
  have term := dvd_mul_of_dvd_left ev (2^a)
  have mul : 2 ∣ 3^(N+1) * (27*q+1) := by
    obtain ⟨i, hi⟩ := plus
    obtain ⟨j, hj⟩ := term
    exact ⟨i-j, by omega⟩
  have cop := (show Nat.Coprime 2 3 by decide).pow_right (N+1)
  obtain ⟨k, hk⟩ := cop.dvd_of_dvd_mul_left mul
  omega

/-- No bound on a is needed for existence or uniqueness at a fixed position.
    The bound is used by separate when comparing different positions. -/
theorem position_class (N d a : ℕ) :
    ∃ x : ℕ, x < 2^(N+1)*2^d ∧ x%2 = 1 ∧
      ∀ q : ℕ, AtPos (2^(N+1)) (3^(N+1)) d q a ↔ q ≡ x [MOD 2^(N+1)*2^d] := by
  let E := 2^(N+1)
  let C := 3^(N+1)
  have hm : 1 < E * 2^d := by
    unfold E
    rw [← Nat.pow_add]
    simpa only [Nat.pow_zero] using
      Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : 0 < N+1+d)
  have h2 : Nat.Coprime (C*27) 2 :=
    ((show Nat.Coprime 3 2 by decide).pow_left (N+1)).mul_left (by decide)
  have cop : Nat.Coprime (C*27) (E*2^d) :=
    (h2.pow_right (N+1)).mul_right (h2.pow_right d)
  obtain ⟨x, hx, eqv⟩ := affine_class (C*27) (C+E*2^a) (3*E) (E*2^d) hm cop
  have spec : ∀ q : ℕ, AtPos E C d q a ↔ q ≡ x [MOD E*2^d] := by
    intro q
    unfold AtPos
    rw [Nat.mul_add C, Nat.mul_one, ← Nat.mul_assoc C 27 q, Nat.add_assoc]
    exact eqv q
  exact ⟨x, hx, odd_solution (N := N) ((spec x).mpr (by rfl)), spec⟩

/-- Uniqueness is among all solutions in the range, without assuming oddness. -/
theorem unique_rep (N d a : ℕ) :
    ∃ x : ℕ, x < 2^(N+1)*2^d ∧ AtPos (2^(N+1)) (3^(N+1)) d x a ∧
      ∀ q : ℕ, q < 2^(N+1)*2^d → AtPos (2^(N+1)) (3^(N+1)) d q a → q = x := by
  obtain ⟨x, hx, _, h⟩ := position_class N d a
  exact ⟨x, hx, (h x).mpr (by rfl), fun q hq sol =>
    ((h q).mp sol).eq_of_lt_of_lt hq hx⟩

#print axioms affine_class
#print axioms odd_solution
#print axioms position_class
#print axioms unique_rep

-- The smallest positive d includes position zero.
example : AtPos (2^(0+1)) (3^(0+1)) 1 1 0 := by
  unfold AtPos Nat.ModEq
  decide

end PairedClassBridge

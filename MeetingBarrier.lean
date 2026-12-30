import AcceleratedIter
import JnextC
import InverseClockChecker
import Mathlib.Tactic.Ring

namespace MeetingBarrier
open CollatzIterate Accelerated

/-- The numerator is split into a part carrying powers of three and
a positive remainder. Neither is assumed to be a canonical residue. -/
def Shield (x b d y : Nat) : Prop :=
  ∃ M Z, 2^d*(y+1)=M+Z ∧ 3^b ∣ M ∧ 3^d ≤ Z ∧ x*Z ≤ M

theorem shield_lower {x b d y : Nat} (h : Shield x b d y) : x ≤ y := by
  obtain ⟨M,Z,eq,_,floor,le⟩ := h
  have e : 2^d ≤ Z := (Nat.pow_le_pow_left (by decide : 2≤3) d).trans floor
  have q := Nat.mul_le_mul_left (x+1) e
  simp only [Nat.add_mul,one_mul] at q
  by_contra! bad
  have z := Nat.mul_lt_mul_of_pos_right (show y+1<x+1 by omega)
    (Nat.pow_pos (by decide : 0<(2:Nat)) (n:=d))
  rw [Nat.mul_comm (y+1),Nat.add_mul x 1,one_mul] at z
  omega

theorem shield_back {x b d w : Nat} (h : Shield x (b+1) d (Tc w)) :
    Shield x b (d-1) w := by
  obtain ⟨M,Z,eq,dv,floor,le⟩ := h
  have lift : 3^b ∣ M := dvd_trans (Nat.pow_dvd_pow 3 (by omega : b≤b+1)) dv
  by_cases par : w%2=0
  · have rel : w+2=2*(Tc w+1) := by simp only [Tc,par,↓reduceIte]; omega
    cases d with
    | zero =>
      simp only [pow_zero,one_mul,Nat.zero_sub] at *
      refine ⟨2*M,2*Z-1,by omega,dvd_mul_of_dvd_right lift _,by omega,?_⟩
      have up := Nat.mul_le_mul_left x (show 2*Z-1≤2*Z by omega)
      rw [Nat.mul_left_comm x 2] at up
      omega
    | succ d =>
      simp only [Nat.add_sub_cancel,pow_succ] at *
      have p := Nat.pow_le_pow_left (by decide : 2≤3) d
      have e : 2^d*(w+1)+2^d=M+Z := by
        rw [← eq, Nat.mul_assoc, ← rel]
        ring
      exact ⟨M,Z-2^d,by omega,lift,by omega,
        (Nat.mul_le_mul_left x (Nat.sub_le _ _)).trans le⟩
  · have rel : 3*(w+1)=2*(Tc w+1) := by
      simp only [Tc,par,↓reduceIte]; omega
    obtain ⟨r,hr⟩ := dv
    let A := 3^b*r
    have m : M=3*A := by dsimp [A]; rw [hr,pow_succ];ring
    have da : 3^b ∣ A := ⟨r,rfl⟩
    cases d with
    | zero =>
      simp only [pow_zero,one_mul,Nat.zero_sub] at *
      have z3 : 3 ∣ Z := by omega
      obtain ⟨v,hv⟩ := z3
      refine ⟨2*A,2*v,by omega,dvd_mul_of_dvd_right da _,by omega,?_⟩
      rw [hv,Nat.mul_left_comm x 3] at le
      rw [Nat.mul_left_comm x 2]
      omega
    | succ d =>
      simp only [Nat.add_sub_cancel,pow_succ] at *
      rw [Nat.mul_assoc,← rel,Nat.mul_left_comm] at eq
      obtain ⟨v,hv⟩ := (show 3 ∣ Z by omega)
      refine ⟨A,v,by omega,da,by omega,?_⟩
      rw [hv,Nat.mul_left_comm x 3] at le
      omega

theorem shield_iter {x b d w : Nat} (h : Shield x b d (TcIter b w)) : x ≤ w := by
  induction b generalizing d with
  | zero => exact shield_lower h
  | succ b ih => exact ih (shield_back h)

/-- At an odd standard endpoint, every preceding odd step has already
been paired with a halving. -/
theorem odd_endpoint (b w : Nat) (odd : citer b w % 2 = 1) :
    ∃ l ≤ b, TcIter l w = citer b w := by
  have cover (t : Nat) :
      (∃ l ≤ t, TcIter l w = citer t w) ∨
      (citer t w % 2 = 0 ∧ ∃ l ≤ t, TcIter l w = citer (t+1) w) := by
    induction t with
    | zero => exact Or.inl ⟨0,by omega,rfl⟩
    | succ t ih =>
      rcases ih with ⟨l,le,eq⟩|⟨_,l,le,eq⟩
      · by_cases e : citer t w % 2=0
        · left
          exact ⟨l+1,by omega,by rw [TcIter_succ,eq,Tc_eq_collatz_of_even e,citer]⟩
        · right
          have o : citer t w % 2=1 := by omega
          refine ⟨by rw [citer,collatz_odd o];omega,l+1,by omega,?_⟩
          rw [TcIter_succ,eq,Tc_eq_collatz_collatz_of_odd o,citer,citer]
      · exact Or.inl ⟨l,by omega,eq⟩
  exact (cover b).resolve_right (fun h => by have := h.1;omega)

theorem no_early_meeting {x w A B a b : Nat}
    (two : 2^(A+2) ∣ x+1) (three : 3^(B+1) ∣ x)
    (ha : a ≤ 2*A+1) (hb : b ≤ B) (lt : w<x) :
    citer a x ≠ citer b w := by
  intro hit
  let j := (a+1)/2
  have d : 2^(j+1) ∣ x+1 :=
    dvd_trans (Nat.pow_dvd_pow 2 (by dsimp [j];omega : j+1≤A+2)) two
  obtain ⟨q,hq⟩ := d
  rw [pow_succ,Nat.mul_assoc] at hq
  have ep := JnextC.citer_two_mul_odd_residue_quotient j x (2*q) ⟨_,hq⟩ hq
  have odd : citer (2*j) x % 2=1 := by
    rw [Nat.mul_left_comm] at ep
    omega
  obtain ⟨t,tb,meet⟩ : ∃ t ≤ B+1, citer t w=citer (2*j) x := by
    rcases (show 2*j=a ∨ 2*j=a+1 by dsimp [j];omega) with e|e
    · exact ⟨b,by omega,by rw [e,hit]⟩
    · exact ⟨b+1,by omega,by rw [e,citer,citer,hit]⟩
  obtain ⟨l,le,acc⟩ := odd_endpoint t w (by rw [meet];exact odd)
  apply (Nat.not_le_of_lt lt)
  apply shield_iter (b:=l) (d:=j)
  refine ⟨3^j*x,3^j,?_,?_,le_rfl,by rw [Nat.mul_comm]⟩
  · rw [acc,meet,ep,Nat.mul_left_comm,← hq,Nat.mul_add,Nat.mul_one]
  · exact dvd_mul_of_dvd_right (dvd_trans (Nat.pow_dvd_pow 3 (by omega : l≤B+1)) three) _

/-- No pair of uniform finite clock bounds, even chosen independently,
can certify all inputs by meetings with smaller sources. -/
theorem simultaneous_clock_barrier (A B H : Nat) :
    ∃ x : Nat, H<x ∧ 1<x ∧ ∀ a ≤ A, ∀ b ≤ B, ∀ w<x, citer a x ≠ citer b w := by
  let m := 2^(A+2)
  let n := 3^(B+1)
  have mp : 0<m := Nat.pow_pos (by decide)
  have np : 0<n := Nat.pow_pos (by decide)
  have co : Nat.Coprime m n := Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3)
  obtain ⟨r,h₁,h₂⟩ := Nat.chineseRemainder co (m-1) 0
  have d : m ∣ r+1 := by
    have h := h₁.add_right 1
    rw [Nat.sub_add_cancel mp] at h
    exact Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  let t := m*n*(H+2)
  have big : H+2 ≤ t := Nat.le_mul_of_pos_left _ (Nat.mul_pos mp np)
  have dt : m ∣ t := ⟨n*(H+2),Nat.mul_assoc _ _ _⟩
  have et : n ∣ t := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  refine ⟨r+t,by omega,by omega,?_⟩
  intro a ha b hb w lt
  apply no_early_meeting (A:=A) (B:=B) _ _ (by omega) hb lt
  · rw [Nat.add_right_comm]
    exact Nat.dvd_add d dt
  · exact Nat.dvd_add (Nat.modEq_zero_iff_dvd.mp h₂) et

/-- The partner may take arbitrarily many even steps. -/
theorem simultaneous_odd_barrier (A B H : Nat) :
    ∃ x : Nat, H<x ∧ 1<x ∧ ∀ a ≤ A, ∀ w<x, ∀ b, countOdd b w≤B →
      citer a x ≠ citer b w := by
  obtain ⟨x,high,big,no⟩ := simultaneous_clock_barrier A (3*B-1) H
  have rejected := (InverseClockChecker.boundedSmallerMeeting_false_iff x A (3*B-1)).mpr no
  exact ⟨x,high,big,fun _ ha _ lt _ h => InverseClockChecker.odd_budget_excluded_of_rejected
    rejected ha lt h⟩

end MeetingBarrier

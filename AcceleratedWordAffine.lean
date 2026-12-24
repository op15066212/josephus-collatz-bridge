import AcceleratedIter
import Mathlib.Tactic

/-! # Affine lifts of accelerated parity words

This is the shared low-level proof. It does not import the Josephus seat
realization or any of the downstream descent and counting modules. -/
namespace ChainReading
open Accelerated

/-- A parity word retains the order of all steps, not just the final count. -/
def SameForwardParity (x y K : ℕ) : Prop :=
  ∀ j < K, TcIter j x % 2 = TcIter j y % 2

private theorem forward_step_add_two_mul (a t : ℕ) :
    Tc (a+2*t) = Tc a + (if a%2=0 then 1 else 3)*t := by
  unfold Tc
  rw [show (a+2*t)%2 = a%2 by omega]
  split <;> omega

/-- Translating the start by a multiple of the binary modulus preserves
the full parity word and moves the endpoint by a ternary multiple. -/
theorem forward_shift_word_affine (x K t : ℕ) :
    SameForwardParity x (x+2^K*t) K ∧
    oddCount K (x+2^K*t) = oddCount K x ∧
    TcIter K (x+2^K*t) = TcIter K x + 3^(oddCount K x)*t := by
  induction K generalizing t with
  | zero =>
    exact ⟨fun j hj ↦ by omega,by simp [oddCount],by simp [TcIter,oddCount]⟩
  | succ k ih =>
    rw [pow_succ,mul_assoc]
    obtain ⟨word,count,finish⟩ := ih (2*t)
    have e : 3^oddCount k x*(2*t) = 2*(3^oddCount k x*t) := by ring
    have par : TcIter k (x+2^k*(2*t))%2 = TcIter k x%2 := by rw [finish,e]; omega
    refine ⟨fun j hj ↦ ?_, ?_, ?_⟩
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|eq
      · exact word j lt
      · simpa [eq] using par.symm
    · rw [oddCount_succ,oddCount_succ,count,par]
    · rw [TcIter_succ,TcIter_succ,finish,e,forward_step_add_two_mul,oddCount_succ,pow_add]
      split <;> simp only [pow_zero,pow_one,mul_one] <;> ring

/-- A forward parity word determines both a binary input class and the
exact ternary output progression. Here the starting points are ordered. -/
theorem forward_same_parity_iff_exact_affine {x y : ℕ} (hxy : x ≤ y) (K : ℕ) :
    SameForwardParity x y K ↔ ∃ t, y = x+2^K*t ∧
      TcIter K y = TcIter K x+3^(oddCount K x)*t := by
  induction K with
  | zero =>
    constructor
    · intro _
      exact ⟨y-x,by simp; omega,by simp [TcIter,oddCount]; omega⟩
    · intro _ j hj
      omega
  | succ k ih =>
    constructor
    · intro word
      obtain ⟨t,hy,hend⟩ := ih.mp (fun j hj ↦ word j (by omega))
      have hm := word k (by omega)
      rw [hend] at hm
      have h3 : (3^oddCount k x : ℕ)%2 = 1 := by rw [Nat.pow_mod]; simp
      have even : t%2 = 0 := by
        have e : (3^oddCount k x*t)%2 = 0 := by omega
        rw [Nat.mul_mod,h3,one_mul,Nat.mod_mod] at e
        exact e
      let u := t/2
      have ut : 2*u = t := by dsimp [u]; omega
      have hshift : 3^oddCount k x*t = 2*(3^oddCount k x*u) := by rw [← ut]; ring
      refine ⟨u,?_,?_⟩
      · rw [hy,pow_succ,mul_assoc,ut]
      · rw [TcIter_succ,TcIter_succ,hend,hshift,forward_step_add_two_mul,oddCount_succ,pow_add]
        split <;> simp only [pow_zero,pow_one,mul_one] <;> ring
    · rintro ⟨t,hy,_⟩
      rw [hy]
      exact (forward_shift_word_affine x (k+1) t).1

end ChainReading

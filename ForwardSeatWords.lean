import ChainReadingCollatz
import Mathlib.Data.Nat.ModEq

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

/-- Original-seat rises have exactly the information of the accelerated
parity word; the seat values themselves are not part of this relation. -/
def SameSeatOrderWord (x y K : ℕ) : Prop :=
  ∀ i < K, (adaptiveOriginalSeat x i < adaptiveOriginalSeat x (i+1)) ↔
    (adaptiveOriginalSeat y i < adaptiveOriginalSeat y (i+1))

theorem sameSeatOrderWord_iff_forwardParity (x y K : ℕ) :
    SameSeatOrderWord x y K ↔ SameForwardParity x y K := by
  constructor
  · intro h i hi
    have h' := h i hi
    rw [adaptiveOriginalSeat_rises_iff,adaptiveOriginalSeat_rises_iff] at h'
    omega
  · intro h i hi
    rw [adaptiveOriginalSeat_rises_iff,adaptiveOriginalSeat_rises_iff,h i hi]

/-- On a complete order-word class, the possible endpoints at or above
the base run are exactly an arithmetic progression with ternary step. -/
theorem forward_seat_word_endpoint_progression (x K z : ℕ) :
    (∃ y ≥ x, SameSeatOrderWord x y K ∧ TcIter K y = z) ↔
      ∃ t, z = TcIter K x+3^(oddCount K x)*t := by
  constructor
  · rintro ⟨y,ge,word,rfl⟩
    obtain ⟨t,_,eq⟩ := (forward_same_parity_iff_exact_affine ge K).mp
      ((sameSeatOrderWord_iff_forwardParity x y K).mp word)
    exact ⟨t,eq⟩
  · rintro ⟨t,rfl⟩
    obtain ⟨word,_,eq⟩ := forward_shift_word_affine x K t
    exact ⟨x+2^K*t,by omega,(sameSeatOrderWord_iff_forwardParity ..).mpr word,eq⟩

/-- In the lift index, a further a digits of ternary precision are
preserved exactly at the endpoint, in addition to the q automatic digits. -/
theorem forward_word_ternary_precision (x K t u a : ℕ) :
    Nat.ModEq (3^(oddCount K x+a)) (TcIter K (x+2^K*t)) (TcIter K (x+2^K*u)) ↔
      Nat.ModEq (3^a) t u := by
  rw [(forward_shift_word_affine x K t).2.2,(forward_shift_word_affine x K u).2.2,pow_add]
  rw [Nat.ModEq.add_iff_left (Nat.ModEq.refl (TcIter K x))]
  exact Nat.ModEq.mul_left_cancel_iff' (by positivity)

/-- The adjacent lift witnesses sharpness for every base run, not merely
for a sample word. -/
theorem forward_seat_word_ternary_sharp (x K : ℕ) :
    SameSeatOrderWord x (x+2^K) K ∧
      Nat.ModEq (3^oddCount K x) (TcIter K x) (TcIter K (x+2^K)) ∧
      ¬ Nat.ModEq (3^(oddCount K x+1)) (TcIter K x) (TcIter K (x+2^K)) := by
  refine ⟨(sameSeatOrderWord_iff_forwardParity ..).mpr (by
    simpa only [mul_one] using (forward_shift_word_affine x K 1).1),?_,?_⟩
  · have h := (forward_word_ternary_precision x K 0 1 0).mpr
      (by decide : Nat.ModEq (3^0) 0 1)
    simpa only [mul_zero,mul_one,add_zero] using h
  · have h := not_congr (forward_word_ternary_precision x K 0 1 1)
    have no : ¬ Nat.ModEq (3^1) 0 1 := by decide
    simpa only [mul_zero,mul_one,add_zero] using h.mpr no

/-- The same three-round seat order gives two ternary digits, but not
three, for heights 4 and 13. -/
theorem forward_seat_word_example_3_11 :
    SameSeatOrderWord 3 11 3 ∧ TcIter 3 3 = 4 ∧ TcIter 3 11 = 13 ∧
    Nat.ModEq 9 4 13 ∧ ¬ Nat.ModEq 27 4 13 := by
  refine ⟨?_,by decide,by decide,by decide,by decide⟩
  exact (forward_seat_word_ternary_sharp 3 3).1

/-- Every finite binary word has one canonical start below 2^K. The two
lifts of a shorter word have opposite parities at the next position. -/
theorem forward_parity_word_canonical (K : ℕ) (w : ℕ → ℕ)
    (bits : ∀ i < K, w i < 2) :
    ∃! x, x < 2^K ∧ ∀ i < K, TcIter i x%2 = w i := by
  have existsStart : ∃ x < 2^K, ∀ i < K, TcIter i x%2 = w i := by
    induction K with
    | zero => exact ⟨0,by decide,fun _ h ↦ by omega⟩
    | succ k ih =>
      obtain ⟨x,small,word⟩ := ih (fun j hj ↦ bits j (by omega))
      by_cases base : TcIter k x%2 = w k
      · refine ⟨x,?_,fun j hj ↦ ?_⟩
        · rw [pow_succ]
          omega
        · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|eq
          · exact word j lt
          · simpa [eq] using base
      · obtain ⟨same,_,endEq⟩ := forward_shift_word_affine x k 1
        simp only [mul_one] at same endEq
        have h3 : (3^oddCount k x : ℕ)%2 = 1 := by rw [Nat.pow_mod]; simp
        refine ⟨x+2^k,?_,fun j hj ↦ ?_⟩
        · rw [pow_succ]
          omega
        · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|eq
          · exact (same j lt).symm.trans (word j lt)
          · subst j
            have bit := bits k (by omega)
            rw [endEq]
            omega
  obtain ⟨x,hx,word⟩ := existsStart
  refine ⟨x,⟨hx,word⟩,?_⟩
  intro y ⟨hy,other⟩
  have single {a b : ℕ} (ge : a ≤ b) (high : b < 2^K)
      (same : SameForwardParity a b K) : b = a := by
    obtain ⟨t,eq,_⟩ := (forward_same_parity_iff_exact_affine ge K).mp same
    by_cases hz : t = 0
    · simpa [hz] using eq
    · have H : 2^K ≤ 2^K*t := by
        simpa only [mul_one] using Nat.mul_le_mul_left (2^K) (by omega : 1 ≤ t)
      omega
  rcases le_total x y with le|le
  · exact single le hy (fun i hi ↦ (word i hi).trans (other i hi).symm)
  · exact (single le hx (fun i hi ↦ (other i hi).trans (word i hi).symm)).symm

/-- Every finite prescribed sequence of rises and non-rises is realized
by a positive start, even if its canonical representative is zero. -/
theorem forward_every_finite_seat_order_word (K : ℕ) (rise : ℕ → Bool) :
    ∃ x > 0, ∀ i < K, (adaptiveOriginalSeat x i < adaptiveOriginalSeat x (i+1)) ↔
      rise i = true := by
  let w (i : ℕ) := if rise i then 1 else 0
  obtain ⟨x,⟨_,word⟩,_⟩ := forward_parity_word_canonical K w (by
    intro i _
    dsimp [w]
    split <;> decide)
  have same := (forward_shift_word_affine x K 1).1
  refine ⟨x+2^K*1,by positivity,fun i hi ↦ ?_⟩
  rw [adaptiveOriginalSeat_rises_iff,← same i hi,word i hi]
  cases h : rise i <;> simp [w,h]

/-- Finite realization does not extend to every infinite word.
In particular, an infinite sequence of rises has no positive start. -/
theorem no_positive_all_rising_seat_word :
    ¬ ∃ x > 0, ∀ i, adaptiveOriginalSeat x i < adaptiveOriginalSeat x (i+1) := by
  rintro ⟨x,hx,rise⟩
  have odd (i : ℕ) := (adaptiveOriginalSeat_rises_iff x i).mp (rise i)
  have eq (i : ℕ) : TcIter i x = JnextC.jiter i x := by
    induction i with
    | zero => rfl
    | succ k ih =>
      rw [TcIter_succ,JnextC.jiter,
        (Tc_eq_collatz_collatz_of_odd (odd k)).trans (JnextC.jnext_odd _ (odd k)).symm,ih]
  have dv := (CollatzBridgeDvd.all_odd_iff (x+1) x hx).mp
    (fun j _ ↦ by rw [← eq]; exact odd j)
  exact (Nat.not_lt_of_ge (Nat.le_of_dvd (by omega) dv)) Nat.lt_two_pow_self

end ChainReading

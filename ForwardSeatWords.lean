import ChainReadingCollatz
import AcceleratedWordAffine
import Mathlib.Data.Nat.ModEq

namespace ChainReading
open Accelerated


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

/-- The smallest nonnegative start for the first K prescribed
seat comparisons. This is meaningful even for an unrealizable infinite word. -/
noncomputable def seatWordRepresentative (rise : ℕ → Bool) (K : ℕ) : ℕ :=
  (forward_parity_word_canonical K (fun i ↦ if rise i then 1 else 0) (by
    intro i _
    split <;> decide)).exists.choose

theorem seatWordRepresentative_spec (rise : ℕ → Bool) (K : ℕ) :
    seatWordRepresentative rise K < 2^K ∧
    ∀ i < K, TcIter i (seatWordRepresentative rise K)%2 = (if rise i then 1 else 0) :=
  (forward_parity_word_canonical K (fun i ↦ if rise i then 1 else 0) (by
    intro i _
    split <;> decide)).exists.choose_spec

/-- Any realization of the finite word reduces to its canonical start. -/
theorem seatWordRepresentative_mod_of_prefix (rise : ℕ → Bool) {x K : ℕ}
    (word : ∀ i < K, TcIter i x%2 = (if rise i then 1 else 0)) :
    x % 2^K = seatWordRepresentative rise K := by
  have sc := forward_shift_word_affine (x%2^K) K (x/2^K)
  rw [Nat.mod_add_div] at sc
  obtain ⟨z,_,uniq⟩ := forward_parity_word_canonical K
    (fun i ↦ if rise i then 1 else 0) (by intro i _; split <;> decide)
  have small : x%2^K < 2^K := Nat.mod_lt _ (by positivity)
  exact (uniq _ ⟨small,fun i hi ↦ (sc.1 i hi).trans (word i hi)⟩).trans
    (uniq _ (seatWordRepresentative_spec rise K)).symm

/-- The next canonical representative is obtained by appending one binary
digit, without changing any earlier digit. -/
theorem seatWordRepresentative_succ (rise : ℕ → Bool) (K : ℕ) :
    seatWordRepresentative rise (K+1) = seatWordRepresentative rise K ∨
    seatWordRepresentative rise (K+1) = seatWordRepresentative rise K + 2^K := by
  let x := seatWordRepresentative rise (K+1)
  have small : x < 2^(K+1) := (seatWordRepresentative_spec rise (K+1)).1
  have eq : x%2^K = seatWordRepresentative rise K :=
    seatWordRepresentative_mod_of_prefix rise (fun i hi ↦ (seatWordRepresentative_spec rise (K+1)).2 i (by omega))
  rw [pow_succ] at small
  have div : x/2^K < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).2 (by rw [mul_comm]; exact small)
  have e := Nat.mod_add_div x (2^K)
  rw [eq] at e
  have d : x/2^K = 0 ∨ x/2^K = 1 := by
    generalize x/2^K = n at div ⊢
    omega
  rcases d with d | d
  · left
    simpa only [d,mul_zero,add_zero] using e.symm
  · right
    simpa only [d,mul_one] using e.symm

theorem seatWordRepresentative_monotone (rise : ℕ → Bool) :
    Monotone (seatWordRepresentative rise) := by
  apply monotone_nat_of_le_succ
  intro k
  rcases seatWordRepresentative_succ rise k with eq|eq
  · exact eq.ge
  · rw [eq]
    exact Nat.le_add_right ..

/-- The canonical starts determine actual natural-number realizability:
they stay bounded exactly when they eventually stop changing. -/
theorem seatWordRepresentative_bounded_iff_stationary (rise : ℕ → Bool) :
    (∃ B, ∀ K, seatWordRepresentative rise K ≤ B) ↔
    ∃ N x, ∀ K ≥ N, seatWordRepresentative rise K = x := by
  constructor
  · intro bound
    classical
    let m := Nat.find bound
    have upper : ∀ K, seatWordRepresentative rise K ≤ m := Nat.find_spec bound
    have hit : ∃ n, seatWordRepresentative rise n = m := by
      by_contra! no
      have p : 0 < m := by
        have l := upper 0
        have e := no 0
        omega
      have less : ∀ K, seatWordRepresentative rise K ≤ m-1 := fun K ↦ by
        have l := upper K
        have e := no K
        omega
      have z : m ≤ m-1 := Nat.find_min' bound less
      omega
    obtain ⟨N,eq⟩ := hit
    exact ⟨N,m,fun K hk ↦ (upper K).antisymm (eq ▸ seatWordRepresentative_monotone rise hk)⟩
  · rintro ⟨N,x,stable⟩
    refine ⟨x,fun K ↦ ?_⟩
    have le := seatWordRepresentative_monotone rise (le_max_left K N)
    rw [stable _ (le_max_right K N)] at le
    exact le

private theorem forward_zero_iter (i : ℕ) : TcIter i 0 = 0 := by
  induction i with
  | zero => rfl
  | succ k ih => rw [TcIter_succ,ih]; decide

/-- Natural realizability is precisely boundedness and the natural start
is unique. The all-nonrise word is allowed here via start zero. -/
theorem forward_infinite_seat_word_iff_bounded (rise : ℕ → Bool) :
    (∃ B, ∀ K, seatWordRepresentative rise K ≤ B) ↔
    ∃! x, ∀ i, (adaptiveOriginalSeat x i < adaptiveOriginalSeat x (i+1)) ↔ rise i = true := by
  have parity {x : ℕ} (h : ∀ i, (adaptiveOriginalSeat x i < adaptiveOriginalSeat x (i+1)) ↔
      rise i = true) (i : ℕ) : TcIter i x%2 = (if rise i then 1 else 0) := by
    specialize h i
    rw [adaptiveOriginalSeat_rises_iff] at h
    cases e : rise i <;> simp [e] at h ⊢ <;> omega
  constructor
  · intro bound
    obtain ⟨N,x,stable⟩ := (seatWordRepresentative_bounded_iff_stationary rise).mp bound
    have ok : ∀ i, (adaptiveOriginalSeat x i < adaptiveOriginalSeat x (i+1)) ↔ rise i = true := by
      intro i
      let K := max (i+1) N
      have h := (seatWordRepresentative_spec rise K).2 i
        (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left ..))
      rw [stable K (le_max_right ..)] at h
      rw [adaptiveOriginalSeat_rises_iff,h]
      cases rise i <;> decide
    refine ⟨x,ok,fun y hy ↦ ?_⟩
    let K := max x y + 1
    have xx : x < 2^K := (le_max_left x y).trans_lt (by
      exact lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self)
    have yy : y < 2^K := (le_max_right x y).trans_lt (by
      exact lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self)
    have a := seatWordRepresentative_mod_of_prefix rise (x := x) (K := K) (fun i _ ↦ parity ok i)
    have b := seatWordRepresentative_mod_of_prefix rise (x := y) (K := K) (fun i _ ↦ parity hy i)
    simpa only [Nat.mod_eq_of_lt xx,Nat.mod_eq_of_lt yy] using b.trans a.symm
  · rintro ⟨x,hx,_⟩
    refine ⟨x,fun K ↦ ?_⟩
    rw [← seatWordRepresentative_mod_of_prefix rise (x := x) (K := K) (fun i _ ↦ parity hx i)]
    exact Nat.mod_le _ _

/-- Positive realization is boundedness plus at least one rise; the
nonnegative theorem's sole excluded start is zero. -/
theorem forward_positive_infinite_seat_word_iff (rise : ℕ → Bool) :
    (∃ x > 0, ∀ i, (adaptiveOriginalSeat x i < adaptiveOriginalSeat x (i+1)) ↔ rise i = true) ↔
    (∃ B, ∀ K, seatWordRepresentative rise K ≤ B) ∧ ∃ i, rise i = true := by
  constructor
  · rintro ⟨x,pos,h⟩
    have zeroOdd : ∀ i, ¬ adaptiveOriginalSeat 0 i < adaptiveOriginalSeat 0 (i+1) := by
      intro i
      rw [adaptiveOriginalSeat_rises_iff,forward_zero_iter]
      decide
    have parity (i : ℕ) : TcIter i x%2 = (if rise i then 1 else 0) := by
      have e := (adaptiveOriginalSeat_rises_iff x i).symm.trans (h i)
      cases r : rise i <;> simp [r] at e ⊢ <;> omega
    have bounded : ∃ B, ∀ K, seatWordRepresentative rise K ≤ B := ⟨x,fun K ↦ by
      rw [← seatWordRepresentative_mod_of_prefix rise (x := x) (K := K) (fun i _ ↦ parity i)]
      exact Nat.mod_le _ _⟩
    refine ⟨bounded,?_⟩
    by_contra! no
    obtain ⟨y,_,unique⟩ := (forward_infinite_seat_word_iff_bounded rise).mp bounded
    have zy : 0 = y := unique 0 (fun i ↦ iff_of_false (zeroOdd i) (no i))
    exact (by omega : x ≠ y) (unique _ h)
  · rintro ⟨bounded,i,hi⟩
    obtain ⟨x,word,_⟩ := (forward_infinite_seat_word_iff_bounded rise).mp bounded
    have odd := (adaptiveOriginalSeat_rises_iff x i).mp ((word i).mpr hi)
    have pos : 0 < x := by
      by_contra! h
      have e : x = 0 := by omega
      rw [e,forward_zero_iter] at odd
      omega
    exact ⟨x,pos,word⟩

/-- Positive orbits cannot have a tail containing only non-rises.
In particular an infinite word with one rise followed by silence is not
realizable, even though every finite prefix is. -/
theorem forward_positive_seat_rises_cofinally {x : ℕ} (pos : 0 < x) (N : ℕ) :
    ∃ i ≥ N, adaptiveOriginalSeat x i < adaptiveOriginalSeat x (i+1) := by
  by_contra! flat
  let y := TcIter N x
  let K := y+1
  have yp : 0 < y := by
    dsimp [y]
    rw [TcIter_eq_citer]
    exact CycleMinimal.citer_pos x pos _
  have word : SameForwardParity 0 y K := by
    intro i _
    rw [forward_zero_iter,Nat.zero_mod]
    have ne := (adaptiveOriginalSeat_rises_iff x (N+i)).not.mp
      (not_lt_of_ge (flat (N+i) (by omega)))
    rw [TcIter_add_bridge] at ne
    change TcIter i y%2 ≠ 1 at ne
    omega
  obtain ⟨t,eq,_⟩ := (forward_same_parity_iff_exact_affine (Nat.zero_le y) K).mp word
  rw [zero_add] at eq
  have tp : 1 ≤ t := by
    cases t with
    | zero => simp at eq; omega
    | succ n => exact Nat.succ_le_succ (Nat.zero_le n)
  have ly : 2^K ≤ y := by
    rw [eq]
    simpa only [mul_one] using Nat.mul_le_mul_left (2^K) tp
  have h : y < 2^K := lt_trans (Nat.lt_succ_self y) (Nat.lt_two_pow_self (n := K))
  exact (Nat.not_lt_of_ge ly) h

end ChainReading

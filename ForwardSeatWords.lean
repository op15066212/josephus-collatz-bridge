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

/-- One lifetime order word determines at most one natural start. -/
theorem forward_infinite_seat_order_start_unique {x y : ℕ}
    (same : ∀ K, SameSeatOrderWord x y K) : x = y := by
  have small {a b : ℕ} (le : a ≤ b) (high : b < 2^(b+1))
      (word : SameSeatOrderWord a b (b+1)) : a = b := by
    obtain ⟨t,eq,_⟩ := (forward_same_parity_iff_exact_affine le (b+1)).mp
      ((sameSeatOrderWord_iff_forwardParity ..).mp word)
    by_cases hz : t = 0
    · simpa [hz] using eq.symm
    · have p : 2^(b+1) ≤ 2^(b+1)*t := by
        simpa only [mul_one] using Nat.mul_le_mul_left (2^(b+1)) (by omega : 1 ≤ t)
      omega
  rcases le_total x y with le|le
  · exact small le ((Nat.lt_succ_self _).trans Nat.lt_two_pow_self) (same _)
  · exact (small le ((Nat.lt_succ_self _).trans Nat.lt_two_pow_self)
      (fun i hi ↦ (same _ i hi).symm)).symm

/-- Only consecutive seat comparisons, not the numeric seats themselves,
commute with restarting the orbit at a later height. -/
theorem forward_seat_rise_restart (x N j : ℕ) :
    (adaptiveOriginalSeat x (N+j) < adaptiveOriginalSeat x (N+j+1)) ↔
    (adaptiveOriginalSeat (TcIter N x) j < adaptiveOriginalSeat (TcIter N x) (j+1)) := by
  rw [adaptiveOriginalSeat_rises_iff,adaptiveOriginalSeat_rises_iff,TcIter_add_bridge]

/-- The lifetime seat word is invariant under a shift by K exactly when
the actual height returns after K accelerated steps. -/
theorem forward_seat_order_period_iff_return (x K : ℕ) :
    (∀ i, (adaptiveOriginalSeat x (K+i) < adaptiveOriginalSeat x (K+i+1)) ↔
      (adaptiveOriginalSeat x i < adaptiveOriginalSeat x (i+1))) ↔ TcIter K x = x := by
  constructor
  · intro invariant
    exact forward_infinite_seat_order_start_unique
      (fun _ i _ ↦ (forward_seat_rise_restart x K i).symm.trans (invariant i))
  · intro back i
    simpa only [back] using forward_seat_rise_restart x K i

/-- The infinite word starting at y repeats the first K order bits at x. -/
def RepeatsSeatPrefix (x K y : ℕ) : Prop :=
  ∀ i, (adaptiveOriginalSeat y i < adaptiveOriginalSeat y (i+1)) ↔
    (adaptiveOriginalSeat x (i%K) < adaptiveOriginalSeat x (i%K+1))

theorem repeatsSeatPrefix_iff_return_and_word {x K y : ℕ} (pos : 0 < K) :
    RepeatsSeatPrefix x K y ↔ SameSeatOrderWord x y K ∧ TcIter K y = y := by
  constructor
  · intro rep
    refine ⟨fun i hi ↦ ?_,(forward_seat_order_period_iff_return y K).mp ?_⟩
    · simpa only [Nat.mod_eq_of_lt hi] using (rep i).symm
    · intro i
      have h := rep (K+i)
      rw [Nat.add_mod,Nat.mod_self,zero_add,Nat.mod_mod] at h
      exact h.trans (rep i).symm
  · rintro ⟨word,back⟩
    have period := (forward_seat_order_period_iff_return y K).mpr back
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases h : i < K
      · simpa only [Nat.mod_eq_of_lt h] using (word i h).symm
      · let j := i-K
        have eq : i = K+j := by dsimp [j]; omega
        have step := ih j (by dsimp [j]; omega)
        have modEq : i%K = j%K := by
          rw [eq,Nat.add_mod,Nat.mod_self,zero_add,Nat.mod_mod]
        rw [modEq,eq]
        exact (period j).trans step

/-- Exact integer test for repeating a finite seat word at a start
at least as large as its positive reference start. -/
theorem forward_seat_prefix_repetition_test {x K : ℕ} (hx : 0 < x) (hk : 0 < K) :
    (∃ y ≥ x, RepeatsSeatPrefix x K y) ↔
      3^oddCount K x < 2^K ∧ x ≤ TcIter K x ∧
      (2^K-3^oddCount K x) ∣ (TcIter K x-x) := by
  let A := 2^K
  let B := 3^oddCount K x
  let b := TcIter K x
  change (∃ y ≥ x, RepeatsSeatPrefix x K y) ↔ B < A ∧ x ≤ b ∧ (A-B) ∣ (b-x)
  constructor
  · rintro ⟨y,le,rep⟩
    obtain ⟨word,back⟩ := (repeatsSeatPrefix_iff_return_and_word hk).mp rep
    have count : oddCount K y = oddCount K x := by
      obtain ⟨t,eq,_⟩ := (forward_same_parity_iff_exact_affine le K).mp
        ((sameSeatOrderWord_iff_forwardParity ..).mp word)
      rw [eq]
      exact (forward_shift_word_affine x K t).2.1
    have gap := forward_return_odd_ratio_subcritical (hx.trans_le le) hk back
    rw [count] at gap
    change B < A at gap
    obtain ⟨t,hy,endEq⟩ := (forward_same_parity_iff_exact_affine le K).mp
      ((sameSeatOrderWord_iff_forwardParity ..).mp word)
    rw [back] at endEq
    have eq : x+A*t = b+B*t := hy.symm.trans endEq
    have hd : A*t = (A-B)*t+B*t := by rw [← Nat.add_mul,Nat.sub_add_cancel gap.le]
    rw [hd] at eq
    exact ⟨gap,by omega,t,by omega⟩
  · rintro ⟨gap,high,t,ht⟩
    let y := x+A*t
    have w := forward_shift_word_affine x K t
    refine ⟨y,by dsimp [y]; omega,(repeatsSeatPrefix_iff_return_and_word hk).mpr
      ⟨(sameSeatOrderWord_iff_forwardParity ..).mpr w.1,?_⟩⟩
    change TcIter K (x+2^K*t) = y
    rw [w.2.2]
    change b+B*t = x+A*t
    have eq : A*t = (A-B)*t+B*t := by rw [← Nat.add_mul,Nat.sub_add_cancel gap.le]
    rw [eq,← ht]
    omega

/-- A minimal positive reference suffices to decide every realization,
not just those above the given start. -/
theorem forward_seat_prefix_global_repetition_test {x K : ℕ} (hx : 0 < x)
    (small : x ≤ 2^K) (hk : 0 < K) :
    (∃ y > 0, RepeatsSeatPrefix x K y) ↔
      3^oddCount K x < 2^K ∧ x ≤ TcIter K x ∧
      (2^K-3^oddCount K x) ∣ (TcIter K x-x) := by
  rw [← forward_seat_prefix_repetition_test hx hk]
  constructor
  · rintro ⟨y,hy,rep⟩
    refine ⟨y,?_,rep⟩
    by_contra! lt
    have w := ((repeatsSeatPrefix_iff_return_and_word hk).mp rep).1
    have eq : SameSeatOrderWord y x K := fun i hi ↦ (w i hi).symm
    obtain ⟨t,h,_⟩ := (forward_same_parity_iff_exact_affine lt.le K).mp
      ((sameSeatOrderWord_iff_forwardParity ..).mp eq)
    have p : 2^K ≤ 2^K*t := by
      simpa only [mul_one] using Nat.mul_le_mul_left (2^K) (by
        by_contra! h0
        have e : t = 0 := by omega
        simp [e] at h
        omega : 1 ≤ t)
    omega
  · rintro ⟨y,le,h⟩
    exact ⟨y,hx.trans_le le,h⟩

/-- Five bits of the ordinary 1-cycle are realizable as a prefix. Looping
that five-bit block passes the gain and sign tests, but divisibility fails. -/
theorem forward_repeated_five_seat_prefix_impossible :
    TcIter 5 1 = 2 ∧ oddCount 5 1 = 3 ∧
    ¬ ∃ y > 0, RepeatsSeatPrefix 1 5 y := by
  refine ⟨by decide,by decide,?_⟩
  rw [forward_seat_prefix_global_repetition_test (by decide) (by decide) (by decide)]
  decide

/-- Eventual periodicity of seat comparisons is equivalent to actual
periodicity after some initial segment, not merely to recurrence of counts. -/
theorem forward_eventually_periodic_seat_order_iff_orbit_repeats (x : ℕ) :
    (∃ N K, 0 < K ∧ ∀ i,
      (adaptiveOriginalSeat x (N+(K+i)) < adaptiveOriginalSeat x (N+(K+i)+1)) ↔
      (adaptiveOriginalSeat x (N+i) < adaptiveOriginalSeat x (N+i+1))) ↔
    ∃ N K, 0 < K ∧ TcIter (N+K) x = TcIter N x := by
  constructor
  · rintro ⟨N,K,hk,h⟩
    refine ⟨N,K,hk,?_⟩
    rw [TcIter_add_bridge,← forward_seat_order_period_iff_return]
    exact fun i ↦ (forward_seat_rise_restart x N (K+i)).symm.trans ((h i).trans (forward_seat_rise_restart x N i))
  · rintro ⟨N,K,hk,h⟩
    rw [TcIter_add_bridge] at h
    have period := (forward_seat_order_period_iff_return (TcIter N x) K).mpr h
    exact ⟨N,K,hk,fun i ↦ (forward_seat_rise_restart x N (K+i)).trans ((period i).trans (forward_seat_rise_restart x N i).symm)⟩

/-- The terminal alternating word, with its rise first, occurs as a tail
exactly when the accelerated orbit hits 1. -/
theorem forward_terminal_seat_order_tail_iff_hits_one (x : ℕ) :
    (∃ N, ∀ i, (adaptiveOriginalSeat x (N+i) < adaptiveOriginalSeat x (N+i+1)) ↔
      i%2 = 0) ↔ ∃ N, TcIter N x = 1 := by
  have terminal (i : ℕ) : TcIter i 1 = if i%2=0 then 1 else 2 := by
    induction i with
    | zero => rfl
    | succ k ih =>
      rw [TcIter_succ,ih]
      have half := Nat.mod_two_eq_zero_or_one k
      rcases half with h | h
      · have next : (k+1)%2 ≠ 0 := by omega
        simp only [h,next,ite_true,ite_false]
        decide
      · have next : (k+1)%2 = 0 := by omega
        have no : k%2 ≠ 0 := by omega
        simp only [no,next,ite_true,ite_false]
        decide
  have alternating (i : ℕ) :
      (adaptiveOriginalSeat 1 i < adaptiveOriginalSeat 1 (i+1)) ↔ i%2=0 := by
    rw [adaptiveOriginalSeat_rises_iff,terminal]
    by_cases h : i%2=0 <;> simp [h]
  constructor
  · rintro ⟨N,word⟩
    exact ⟨N,forward_infinite_seat_order_start_unique (fun _ i _ ↦
      (forward_seat_rise_restart x N i).symm.trans ((word i).trans (alternating i).symm))⟩
  · rintro ⟨N,endEq⟩
    exact ⟨N,fun i ↦ (forward_seat_rise_restart x N i).trans (by rw [endEq]; exact alternating i)⟩

/-- Compute the returning start of the periodic extension of a word.
Use a positive reference in [1, 2^K] to cover every possible start. -/
def seatPrefixLoopStart (x K : ℕ) : Option ℕ :=
  let b := TcIter K x
  let A := 2^K
  let B := 3^oddCount K x
  let D := A-B
  if 0 < x ∧ 0 < K ∧ B < A ∧ x ≤ b ∧ D ∣ (b-x)
  then some (x+A*((b-x)/D))
  else none

/-- The executable test produces exactly the positive realization,
with no false positive or false negative on canonical positive inputs. -/
theorem seatPrefixLoopStart_eq_some_iff {x K y : ℕ} (hx : 0 < x)
    (small : x ≤ 2^K) (hk : 0 < K) :
    seatPrefixLoopStart x K = some y ↔ 0 < y ∧ RepeatsSeatPrefix x K y := by
  let b := TcIter K x
  let A := 2^K
  let B := 3^oddCount K x
  let D := A-B
  let c := (b-x)/D
  have sound (good : B < A ∧ x ≤ b ∧ D ∣ (b-x)) :
      0 < x+A*c ∧ RepeatsSeatPrefix x K (x+A*c) := by
    obtain ⟨gap,high,dvd⟩ := good
    refine ⟨by omega,(repeatsSeatPrefix_iff_return_and_word hk).mpr ⟨?_,?_⟩⟩
    · exact (sameSeatOrderWord_iff_forwardParity ..).mpr (forward_shift_word_affine x K c).1
    · rw [(forward_shift_word_affine x K c).2.2]
      change b+B*c = x+A*c
      have eq : A*c = D*c+B*c := by
        have sum : D+B = A := Nat.sub_add_cancel gap.le
        rw [← Nat.add_mul,sum]
      have times : D*c = b-x := by rw [mul_comm]; exact Nat.div_mul_cancel dvd
      rw [eq,times]
      omega
  by_cases good : B < A ∧ x ≤ b ∧ D ∣ (b-x)
  · have sc := sound good
    unfold seatPrefixLoopStart
    change (if 0 < x ∧ 0 < K ∧ B < A ∧ x ≤ b ∧ D ∣ (b-x)
      then some (x+A*c) else none) = some y ↔ _
    rw [ite_eq_left ⟨hx,hk,good⟩]
    constructor
    · intro h
      exact (Option.some.inj h) ▸ sc
    · intro h
      have same : ∀ l, SameSeatOrderWord (x+A*c) y l := fun l i _ ↦
        (sc.2 i).trans (h.2 i).symm
      exact congrArg some (forward_infinite_seat_order_start_unique same)
  · have no : ¬ ∃ y > 0, RepeatsSeatPrefix x K y :=
      fun h ↦ good ((forward_seat_prefix_global_repetition_test hx small hk).mp h)
    unfold seatPrefixLoopStart
    change (if 0 < x ∧ 0 < K ∧ B < A ∧ x ≤ b ∧ D ∣ (b-x)
      then some (x+A*c) else none) = some y ↔ _
    rw [ite_eq_right (fun h ↦ good h.2.2)]
    constructor
    · intro h
      cases h
    · exact fun h ↦ (no ⟨y,h⟩).elim

/-- The alternating two-bit loop is accepted and the alternating-looking
five-bit block with an odd-length seam is rejected. -/
theorem seatPrefixLoopStart_small_examples :
    seatPrefixLoopStart 1 2 = some 1 ∧ seatPrefixLoopStart 1 5 = none := by decide

end ChainReading

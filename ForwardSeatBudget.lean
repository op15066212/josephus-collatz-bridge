import ChainReadingCollatz
import PeriodBridge

namespace ChainReading
open Accelerated

private def forwardOddHeights (x : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | k+1 =>
      let y := TcIter k x
      if y % 2 = 0 then forwardOddHeights x k else insert y (forwardOddHeights x k)

private theorem mem_forwardOddHeights {x k y : ℕ} :
    y ∈ forwardOddHeights x k ↔ ∃ i < k, TcIter i x = y ∧ y % 2 = 1 := by
  induction k with
  | zero => simp [forwardOddHeights]
  | succ k ih =>
    rw [forwardOddHeights]
    split_ifs with even
    · rw [ih]
      constructor
      · rintro ⟨i,hi,eq,odd⟩
        exact ⟨i,by omega,eq,odd⟩
      · rintro ⟨i,hi,eq,odd⟩
        have ne : i ≠ k := by
          intro e
          subst i
          rw [eq,odd] at even
          omega
        exact ⟨i,by omega,eq,odd⟩
    · rw [Finset.mem_insert,ih]
      constructor
      · rintro (rfl | ⟨i,hi,eq,odd⟩)
        · exact ⟨k,by omega,rfl,by omega⟩
        · exact ⟨i,by omega,eq,odd⟩
      · rintro ⟨i,hi,eq,odd⟩
        by_cases e : i = k
        · exact Or.inl (e ▸ eq.symm)
        · exact Or.inr ⟨i,by omega,eq,odd⟩

/-- Distinctness is needed only at odd heights strictly before the endpoint. -/
def ForwardOddInjective (x K : ℕ) : Prop :=
  ∀ i < K, ∀ j < K, TcIter i x % 2 = 1 → TcIter i x = TcIter j x → i = j

private theorem forward_odd_product (x K e : ℕ) (unique : ForwardOddInjective x K) :
    let S := forwardOddHeights x K
    S.card = oddCount K x ∧
      (2^K*TcIter K x)^e * (∏ y ∈ S, (3*y)^e) =
        (3^(oddCount K x)*x)^e * (∏ y ∈ S, (3*y+1)^e) := by
  induction K with
  | zero => simp [forwardOddHeights, TcIter, oddCount]
  | succ k ih =>
    obtain ⟨hc,h⟩ := ih (fun i hi j hj p eq ↦ unique i (by omega) j (by omega) p eq)
    dsimp at hc h ⊢
    rw [forwardOddHeights,oddCount_succ,TcIter_succ]
    let y := TcIter k x
    let S := forwardOddHeights x k
    let q := oddCount k x
    change S.card = q at hc
    change (2^k*y)^e * (∏ a ∈ S, (3*a)^e) =
      (3^q*x)^e * (∏ a ∈ S, (3*a+1)^e) at h
    let R := if y%2=0 then S else insert y S
    let Q := q+(if y%2=0 then 0 else 1)
    change R.card = Q ∧
      (2^(k+1)*Tc y)^e * (∏ a ∈ R, (3*a)^e) =
        (3^Q*x)^e * (∏ a ∈ R, (3*a+1)^e)
    by_cases even : y % 2 = 0
    · have double : 2*Tc y = y := by
        simp only [Tc,even,ite_true]
        have z := Nat.div_add_mod y 2
        omega
      simp only [R,Q,even,ite_true,add_zero,pow_succ (2:ℕ) k, mul_assoc (2^k),double]
      exact ⟨hc,h⟩
    · have odd : y % 2 = 1 := by omega
      have double : 2*Tc y = 3*y+1 := by
        simp only [Tc,even,ite_false]
        have z := Nat.div_add_mod (3*y+1) 2
        omega
      have out : y ∉ S := by
        intro mem
        obtain ⟨i,hi,eq,_⟩ := mem_forwardOddHeights.mp mem
        exact (by omega : i ≠ k) (unique i (by omega) k (by omega) (eq ▸ odd) eq)
      simp only [R,Q,even,ite_false,Finset.card_insert_of_notMem out,
        Finset.prod_insert out,pow_succ (2:ℕ) k,mul_assoc (2^k),double,pow_succ (3:ℕ) q]
      refine ⟨congrArg (·+1) hc,?_⟩
      calc
        _ = ((2^k*y)^e * (∏ a ∈ S, (3*a)^e))*(3^e*(3*y+1)^e) := by
          rw [mul_pow (2^k) (3*y+1),mul_pow (2^k) y,mul_pow (3:ℕ) y]
          ring
        _ = _ := by
          rw [h,show 3^q*3*x = (3^q*x)*3 by ac_rfl,mul_pow (3^q*x) (3:ℕ)]
          ring

/-- A quantitative correction budget; no assumption on the endpoint height
or on the existence of any escaping orbit is used. -/
theorem forward_distinct_odd_budget {x K L : ℕ} (Lpos : 1 < L)
    (high : ∀ i < K, L ≤ TcIter i x) (unique : ForwardOddInjective x K) :
    (L-1)*(2^K*TcIter K x)^6 ≤
      (L-1+2*oddCount K x)*(3^(oddCount K x)*x)^6 := by
  let S := forwardOddHeights x K
  have good : ∀ y ∈ S, L ≤ y ∧ y % 2 = 1 := by
    intro y mem
    obtain ⟨i,hi,eq,odd⟩ := mem_forwardOddHeights.mp mem
    exact ⟨eq ▸ high i hi,odd⟩
  obtain ⟨card,eq⟩ := forward_odd_product x K 6 unique
  change S.card = _ at card
  have bound := PeriodBridge.odd_height_product_bound S L Lpos good
  have nz : 0 < ∏ y ∈ S, (3*y)^6 := by
    apply Finset.prod_pos
    intro y mem
    have h := (good y mem).1
    exact pow_pos (Nat.mul_pos (by decide) (lt_of_lt_of_le (by omega : 0 < L) h)) _
  apply Nat.le_of_mul_le_mul_right _ nz
  rw [mul_assoc,eq,← mul_assoc]
  have h := Nat.mul_le_mul_left ((3^oddCount K x*x)^6) bound
  rw [card] at h
  simpa only [mul_assoc,mul_comm,mul_left_comm] using h

/-- The original-seat clock supplies the odd count needed to certify a
strict endpoint drop, as long as the odd heights in the window are distinct. -/
theorem forward_distinct_seat_clock_descent {x K L : ℕ} (Lpos : 1 < L) (hx : 0 < x)
    (high : ∀ i < K, L ≤ TcIter i x) (unique : ForwardOddInjective x K)
    (margin : (L-1+2*(adaptiveRawOrderClock x K-K))*3^(6*(adaptiveRawOrderClock x K-K)) <
      (L-1)*2^(6*K)) : TcIter K x < x := by
  have same : adaptiveRawOrderClock x K-K = oddCount K x := by
    rw [adaptiveRawOrderClock_eq]
    omega
  rw [same,Nat.mul_comm 6,Nat.mul_comm 6 K,pow_mul,pow_mul] at margin
  have budget := forward_distinct_odd_budget Lpos high unique
  rw [mul_pow,mul_pow,← mul_assoc,← mul_assoc] at budget
  by_contra! notdrop
  have pos : 0 < x^6 := by positivity
  have cmp := Nat.mul_lt_mul_of_pos_right margin pos
  have le := Nat.mul_le_mul_left ((L-1)*(2^K)^6) (Nat.pow_le_pow_left notdrop 6)
  exact (Nat.not_lt_of_ge (le.trans budget)) cmp

/-- If the budget margin holds but the endpoint has not dropped, the
window already contains two occurrences of the same odd height. -/
theorem forward_seat_clock_descent_or_odd_repeat {x K L : ℕ} (Lpos : 1 < L) (hx : 0 < x)
    (high : ∀ i < K, L ≤ TcIter i x)
    (margin : (L-1+2*(adaptiveRawOrderClock x K-K))*3^(6*(adaptiveRawOrderClock x K-K)) <
      (L-1)*2^(6*K)) :
    TcIter K x < x ∨ ∃ i < K, ∃ j < K,
      i < j ∧ TcIter i x % 2 = 1 ∧ TcIter i x = TcIter j x := by
  classical
  by_cases h : ForwardOddInjective x K
  · exact Or.inl (forward_distinct_seat_clock_descent Lpos hx high h margin)
  · right
    unfold ForwardOddInjective at h
    push Not at h
    obtain ⟨i,hi,j,hj,odd,eq,ne⟩ := h
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨i,hi,j,hj,h,odd,eq⟩
    · exact ⟨j,hj,i,hi,h,eq ▸ odd,eq.symm⟩

/-- This horizon certifies an endpoint drop although no earlier prefix
(including the full horizon) meets the 17/27 density rule. -/
theorem forward_distinct_clock_example_3431 :
    adaptiveRawOrderClock 3431 46 = 75 ∧ TcIter 46 3431 = 3349 ∧
      (∀ i : Fin 46, 17*(i.val+1) < 27*oddCount (i.val+1) 3431) ∧
      TcIter 46 3431 < 3431 := by
  have clock : adaptiveRawOrderClock 3431 46 = 75 := by
    rw [adaptiveRawOrderClock_eq]
    decide
  refine ⟨clock,by decide,by decide,?_⟩
  have high (i : Fin 46) : 3431 ≤ TcIter i 3431 := by
    have h : ∀ i : Fin 46, 3431 ≤ TcIter i 3431 := by decide
    exact h i
  have nodup : ∀ i j : Fin 46, TcIter i 3431 = TcIter j 3431 → i = j := by decide
  apply forward_distinct_seat_clock_descent (L := 3431) (by decide) (by decide)
  · exact fun i hi ↦ high ⟨i,hi⟩
  · exact fun i hi j hj _ eq ↦ congrArg Fin.val (nodup ⟨i,hi⟩ ⟨j,hj⟩ eq)
  · rw [clock]
    set_option exponentiation.threshold 300 in decide

/-- The start height alone cannot replace the lower bound on all input
heights: 2 → 1 → 2 passes the numerical margin with L = 2 and has no
repeated input height, but its endpoint does not drop. -/
theorem forward_seat_budget_floor_counterexample :
    adaptiveRawOrderClock 2 2 = 3 ∧
      (2-1+2*(adaptiveRawOrderClock 2 2-2))*3^(6*(adaptiveRawOrderClock 2 2-2)) <
        (2-1)*2^(6*2) ∧
      ForwardOddInjective 2 2 ∧ TcIter 1 2 < 2 ∧ TcIter 2 2 = 2 := by
  have clock : adaptiveRawOrderClock 2 2 = 3 := by
    rw [adaptiveRawOrderClock_eq]
    decide
  refine ⟨clock, by rw [clock]; decide, ?_, by decide, by decide⟩
  have h : ∀ i j : Fin 2, TcIter i 2 = TcIter j 2 → i = j := by decide
  exact fun i hi j hj _ e ↦ congrArg Fin.val (h ⟨i,hi⟩ ⟨j,hj⟩ e)

private theorem forward_Tc_mod_three {x : ℕ} (h : x % 3 ≠ 0 ∨ x % 2 = 1) :
    Tc x % 3 ≠ 0 := by
  unfold Tc
  split_ifs with even
  · have d := Nat.div_add_mod x 2
    omega
  · have d := Nat.div_add_mod (3*x+1) 2
    omega

/-- The complement of multiples of 3 is forward invariant. -/
theorem forward_avoids_three_of_start {x : ℕ} (h : x % 3 ≠ 0) (k : ℕ) :
    TcIter k x % 3 ≠ 0 := by
  induction k with
  | zero => exact h
  | succ k ih => exact forward_Tc_mod_three (.inl ih)

/-- Even a start divisible by 3 enters the invariant region right after
its first odd step. -/
theorem forward_avoids_three_after_odd {x i : ℕ} (h : TcIter i x % 2 = 1) (k : ℕ) :
    TcIter ((i+1)+k) x % 3 ≠ 0 := by
  rw [TcIter_add_bridge]
  exact forward_avoids_three_of_start (forward_Tc_mod_three (.inr h)) k

/-- A window starting outside the multiples of 3 has the tighter ninth-power
error bound. Only its odd input heights have to be distinct. -/
theorem forward_coprime_odd_budget {x K L : ℕ} (Lpos : 3 < L) (h3 : x%3 ≠ 0)
    (high : ∀ i < K, L ≤ TcIter i x) (unique : ForwardOddInjective x K) :
    (L-3)*(2^K*TcIter K x)^9 ≤
      (L-3+3*oddCount K x)*(3^(oddCount K x)*x)^9 := by
  let S := forwardOddHeights x K
  have good : ∀ y ∈ S, L ≤ y ∧ (y%6=1 ∨ y%6=5) := by
    intro y mem
    obtain ⟨i,hi,eq,odd⟩ := mem_forwardOddHeights.mp mem
    have mod3 : y%3 ≠ 0 := eq ▸ forward_avoids_three_of_start h3 i
    exact ⟨eq ▸ high i hi,by omega⟩
  obtain ⟨card,eq⟩ := forward_odd_product x K 18 unique
  change S.card = _ at card
  have bound := PeriodBridge.coprime_odd_height_product_bound S L Lpos good
  have nz : 0 < ∏ y ∈ S, (3*y)^18 := by
    apply Finset.prod_pos
    intro y mem
    have hy := (good y mem).1
    exact pow_pos (Nat.mul_pos (by decide) (lt_of_lt_of_le (by omega : 0 < L) hy)) _
  have raw : (L-3)^2*(2^K*TcIter K x)^18 ≤
      (L-3+3*oddCount K x)^2*(3^(oddCount K x)*x)^18 := by
    apply Nat.le_of_mul_le_mul_right _ nz
    rw [mul_assoc,eq,← mul_assoc]
    have h := Nat.mul_le_mul_left ((3^oddCount K x*x)^18) bound
    rw [card] at h
    simpa only [mul_assoc,mul_comm,mul_left_comm] using h
  apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).1
  rw [mul_pow (L-3) ((2^K*TcIter K x)^9) 2,
    mul_pow (L-3+3*oddCount K x) ((3^(oddCount K x)*x)^9) 2,
    ← pow_mul (2^K*TcIter K x) 9 2, ← pow_mul (3^(oddCount K x)*x) 9 2]
  exact raw

theorem forward_coprime_seat_clock_descent {x K L : ℕ} (Lpos : 3 < L) (hx : 0 < x)
    (h3 : x%3 ≠ 0) (high : ∀ i < K, L ≤ TcIter i x) (unique : ForwardOddInjective x K)
    (margin : (L-3+3*(adaptiveRawOrderClock x K-K))*3^(9*(adaptiveRawOrderClock x K-K)) <
      (L-3)*2^(9*K)) : TcIter K x < x := by
  have same : adaptiveRawOrderClock x K-K = oddCount K x := by
    rw [adaptiveRawOrderClock_eq]
    omega
  rw [same,Nat.mul_comm 9,Nat.mul_comm 9 K,pow_mul,pow_mul] at margin
  have budget := forward_coprime_odd_budget Lpos h3 high unique
  rw [mul_pow,mul_pow,← mul_assoc,← mul_assoc] at budget
  by_contra! notdrop
  have pos : 0 < x^9 := by positivity
  have cmp := Nat.mul_lt_mul_of_pos_right margin pos
  have le := Nat.mul_le_mul_left ((L-3)*(2^K)^9) (Nat.pow_le_pow_left notdrop 9)
  exact (Nat.not_lt_of_ge (le.trans budget)) cmp

/-- At this horizon and even with the actual minimum input height,
the sixth-power margin fails but the ninth-power margin succeeds. -/
theorem forward_coprime_clock_example_1351 :
    adaptiveRawOrderClock 1351 78 = 127 ∧
      (31-1)*2^(6*78) ≤ (31-1+2*oddCount 78 1351)*3^(6*oddCount 78 1351) ∧
      TcIter 78 1351 = 1154 ∧ TcIter 78 1351 < 1351 := by
  have clock : adaptiveRawOrderClock 1351 78 = 127 := by
    rw [adaptiveRawOrderClock_eq]
    decide
  refine ⟨clock, ?_, by decide, ?_⟩
  · set_option exponentiation.threshold 750 in decide
  have high : ∀ i : Fin 78, 31 ≤ TcIter i 1351 := by decide
  have nodup : ∀ i j : Fin 78, TcIter i 1351 = TcIter j 1351 → i = j := by decide
  apply forward_coprime_seat_clock_descent (L := 31) (by decide) (by decide) (by decide)
  · exact fun i hi ↦ high ⟨i,hi⟩
  · exact fun i hi j hj _ eq ↦ congrArg Fin.val (nodup ⟨i,hi⟩ ⟨j,hj⟩ eq)
  · rw [clock]
    set_option exponentiation.threshold 750 in decide

/-- Number of distinct odd input heights of a given residue in the window.
When odd inputs do not repeat, this equals the number of visits in the class. -/
def forwardOddClassCount (x K r : ℕ) : ℕ :=
  ((forwardOddHeights x K).filter (· % 6 = r)).card

theorem forward_coprime_class_budget {x K L : ℕ} (Lpos : 3 < L) (h3 : x%3 ≠ 0)
    (high : ∀ i < K, L ≤ TcIter i x) (unique : ForwardOddInjective x K) :
    (L-3)^2*(2^K*TcIter K x)^18 ≤
      ((L-3+6*forwardOddClassCount x K 1)*(L-3+6*forwardOddClassCount x K 5))*
      (3^(oddCount K x)*x)^18 := by
  let S := forwardOddHeights x K
  have good : ∀ y ∈ S, L ≤ y ∧ (y%6=1 ∨ y%6=5) := by
    intro y mem
    obtain ⟨i,hi,eq,odd⟩ := mem_forwardOddHeights.mp mem
    have mod3 : y%3 ≠ 0 := eq ▸ forward_avoids_three_of_start h3 i
    exact ⟨eq ▸ high i hi,by omega⟩
  obtain ⟨_,eq⟩ := forward_odd_product x K 18 unique
  have bound := PeriodBridge.coprime_odd_height_class_budget S L Lpos good
  have eqFilter : S.filter (· % 6 ≠ 1) = S.filter (· % 6 = 5) := by
    apply Finset.filter_congr
    intro y hy
    have h := (good y hy).2
    omega
  rw [eqFilter] at bound
  have nz : 0 < ∏ y ∈ S, (3*y)^18 := by
    apply Finset.prod_pos
    intro y mem
    have hy := (good y mem).1
    exact pow_pos (Nat.mul_pos (by decide) (lt_of_lt_of_le (by omega : 0 < L) hy)) _
  apply Nat.le_of_mul_le_mul_right _ nz
  rw [mul_assoc,eq,← mul_assoc]
  have h := Nat.mul_le_mul_left ((3^oddCount K x*x)^18) bound
  simpa only [forwardOddClassCount,mul_assoc,mul_comm,mul_left_comm] using h

/-- Keeping the residue counts separate gives a descent certificate for the
same clock and floor, even when the averaged margin fails. -/
theorem forward_coprime_class_clock_descent {x K L : ℕ} (Lpos : 3 < L) (hx : 0 < x)
    (h3 : x%3 ≠ 0) (high : ∀ i < K, L ≤ TcIter i x) (unique : ForwardOddInjective x K)
    (margin : ((L-3+6*forwardOddClassCount x K 1)*(L-3+6*forwardOddClassCount x K 5))*
        3^(18*(adaptiveRawOrderClock x K-K)) < (L-3)^2*2^(18*K)) : TcIter K x < x := by
  have same : adaptiveRawOrderClock x K-K = oddCount K x := by
    rw [adaptiveRawOrderClock_eq]
    omega
  rw [same,Nat.mul_comm 18,Nat.mul_comm 18 K,pow_mul,pow_mul] at margin
  have budget := forward_coprime_class_budget Lpos h3 high unique
  rw [mul_pow,mul_pow,← mul_assoc,← mul_assoc] at budget
  by_contra! notdrop
  have pos : 0 < x^18 := by positivity
  have cmp := Nat.mul_lt_mul_of_pos_right margin pos
  have le := Nat.mul_le_mul_left ((L-3)^2*(2^K)^18) (Nat.pow_le_pow_left notdrop 18)
  exact (Nat.not_lt_of_ge (le.trans budget)) cmp

/-- At the same horizon and floor, the averaged ninth-power margin fails
but the separate-class margin succeeds. The orbit may have earlier drops. -/
theorem forward_coprime_class_clock_example_91 :
    adaptiveRawOrderClock 91 51 = 83 ∧
    forwardOddClassCount 91 51 1 = 10 ∧ forwardOddClassCount 91 51 5 = 22 ∧
    20*2^(9*51) ≤ (20+3*oddCount 51 91)*3^(9*oddCount 51 91) ∧
    TcIter 51 91 = 80 ∧ TcIter 51 91 < 91 := by
  have clock : adaptiveRawOrderClock 91 51 = 83 := by
    rw [adaptiveRawOrderClock_eq]
    decide
  have c1 : forwardOddClassCount 91 51 1 = 10 := by decide
  have c5 : forwardOddClassCount 91 51 5 = 22 := by decide
  refine ⟨clock,c1,c5,?_,by decide,?_⟩
  · set_option exponentiation.threshold 1000 in decide
  have high : ∀ i : Fin 51, 23 ≤ TcIter i 91 := by decide
  have nodup : ∀ i j : Fin 51, TcIter i 91 = TcIter j 91 → i = j := by decide
  apply forward_coprime_class_clock_descent (L := 23) (by decide) (by decide) (by decide)
  · exact fun i hi ↦ high ⟨i,hi⟩
  · exact fun i hi j hj _ eq ↦ congrArg Fin.val (nodup ⟨i,hi⟩ ⟨j,hj⟩ eq)
  · rw [clock,c1,c5]
    set_option exponentiation.threshold 1000 in decide


private theorem after_odd_residue_two {y : Nat} (h : y%2 = 1) : Tc y%3 = 2 := by
  have d := Nat.div_add_mod (3*y+1) 2
  simp only [Tc,show ¬ y%2 = 0 by omega,ite_false]
  omega

private theorem after_even_residue_flip {y : Nat} (e : y%2 = 0) (h : y%3 ≠ 0) :
    Tc y%3 = 3-y%3 := by
  have d := Nat.div_add_mod y 2
  simp only [Tc,e,ite_true]
  omega

/-- After an odd input, each intervening even input toggles the residue mod
3. In particular parity alone identifies the class of the next odd height. -/
theorem forward_residue_after_odd_and_even_run {x i : Nat} (odd : TcIter i x%2 = 1)
    (k : Nat) (run : ∀ j < k, TcIter (i+1+j) x%2 = 0) :
    TcIter (i+1+k) x%3 = (if k%2 = 0 then 2 else 1) := by
  induction k with
  | zero =>
    simpa only [Nat.add_zero,TcIter_succ,ite_true] using after_odd_residue_two odd
  | succ k ih =>
    have h := ih (fun j hj ↦ run j (by omega))
    have e := run k (by omega)
    have hn : TcIter (i+1+k) x%3 ≠ 0 := by rw [h]; split <;> decide
    rw [← Nat.add_assoc,TcIter_succ,after_even_residue_flip e hn,h]
    split <;> split <;> omega

/-- For every odd input after the first one, its mod-six class is encoded by
the length parity of the intervening even run. -/
theorem forward_odd_class_of_even_run {x i : Nat} (odd : TcIter i x%2 = 1)
    (k : Nat) (run : ∀ j < k, TcIter (i+1+j) x%2 = 0)
    (nextOdd : TcIter (i+1+k) x%2 = 1) :
    TcIter (i+1+k) x%6 = (if k%2 = 0 then 5 else 1) := by
  have h := forward_residue_after_odd_and_even_run odd k run
  split at h <;> split <;> omega

/-- Read the mod-six class of a noninitial odd input from original-seat
comparisons: after a rise, an even number of non-rises gives class 5,
while an odd number gives class 1 at the next rise. -/
theorem forward_odd_class_of_seat_run (x i k : ℕ)
    (rise : adaptiveOriginalSeat x i < adaptiveOriginalSeat x (i+1))
    (run : ∀ j < k, ¬ adaptiveOriginalSeat x (i+1+j) < adaptiveOriginalSeat x (i+1+j+1))
    (nextRise : adaptiveOriginalSeat x (i+1+k) < adaptiveOriginalSeat x (i+1+k+1)) :
    TcIter (i+1+k) x%6 = (if k%2 = 0 then 5 else 1) := by
  refine forward_odd_class_of_even_run ((adaptiveOriginalSeat_rises_iff x i).mp rise)
    k (fun j hj ↦ ?_) ((adaptiveOriginalSeat_rises_iff x (i+1+k)).mp nextRise)
  have hn := (adaptiveOriginalSeat_rises_iff x (i+1+j)).not.mp (run j hj)
  omega

/-- Even a one-round clock reading cannot distinguish the class of the
first odd input. The extra residue information is necessary there. -/
theorem forward_clock_does_not_determine_first_class :
    adaptiveRawOrderClock 5 1 = adaptiveRawOrderClock 7 1 ∧
      forwardOddClassCount 5 1 1 ≠ forwardOddClassCount 7 1 1 := by
  constructor
  · rw [adaptiveRawOrderClock_eq,adaptiveRawOrderClock_eq]
    decide
  · decide


/-- Consecutive lattice points starting at a class floor. -/
def oddLatticeProduct (f : ℕ → ℕ) (L : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => f L * oddLatticeProduct f (L+6) n

/-- Distinct heights in one residue class, above a floor belonging to that
class, have no larger product of corrections than the lowest allowed heights.
The inequality is cross-multiplied to use exact integers. -/
theorem odd_lattice_correction_bound (S : Finset ℕ) (L r : ℕ)
    (res : L%6 = r) (good : ∀ y ∈ S, L ≤ y ∧ y%6 = r) :
    (∏ y ∈ S, (3*y+1))*oddLatticeProduct (fun y ↦ 3*y) L S.card ≤
      oddLatticeProduct (fun y ↦ 3*y+1) L S.card*(∏ y ∈ S, (3*y)) := by
  induction S using Finset.induction_on_min generalizing L with
  | empty => simp [oddLatticeProduct]
  | insert a S lower ih =>
    have ha := good a (Finset.mem_insert_self _ _)
    have out : a ∉ S := fun m ↦ (lower _ m).false
    have follow := ih (L+6) (by omega) (fun y hy ↦ by
      have ⟨h,q⟩ := good y (Finset.mem_insert_of_mem hy)
      have z := lower y hy
      exact ⟨by omega,q⟩)
    have first : (3*a+1)*(3*L) ≤ (3*L+1)*(3*a) := by nlinarith [ha.1]
    rw [Finset.prod_insert out,Finset.prod_insert out,Finset.card_insert_of_notMem out,
      oddLatticeProduct,oddLatticeProduct]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul first follow

theorem odd_lattice_den_pos {L : ℕ} (pos : 0 < L) (n : ℕ) :
    0 < oddLatticeProduct (fun y ↦ 3*y) L n := by
  induction n generalizing L with
  | zero => simp [oddLatticeProduct]
  | succ n ih =>
    rw [oddLatticeProduct]
    exact Nat.mul_pos (Nat.mul_pos (by decide) pos) (ih (by omega))

private def oddLattice (L : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | n+1 => insert L (oddLattice (L+6) n)

/-- The lower lattice attains the product bound. Thus no tighter bound
based only on a class floor and cardinality can apply to every such set. -/
theorem odd_lattice_extremizer (L n : ℕ) :
    ∃ S : Finset ℕ, S.card = n ∧
      (∀ y ∈ S, L ≤ y ∧ y%6 = L%6) ∧
      (∀ f : ℕ → ℕ, ∏ y ∈ S, f y = oddLatticeProduct f L n) := by
  have H (L n : ℕ) :
      (oddLattice L n).card = n ∧
      (∀ y ∈ oddLattice L n, L ≤ y ∧ y%6 = L%6) ∧
      (∀ f : ℕ → ℕ, ∏ y ∈ oddLattice L n, f y = oddLatticeProduct f L n) := by
    induction n generalizing L with
    | zero => simp [oddLattice,oddLatticeProduct]
    | succ n ih =>
      obtain ⟨hc,mem,hf⟩ := ih (L+6)
      have no : L ∉ oddLattice (L+6) n := fun h ↦ by have z := (mem L h).1; omega
      rw [oddLattice]
      refine ⟨by rw [Finset.card_insert_of_notMem no,hc],?_,?_⟩
      · intro y h
        rcases Finset.mem_insert.mp h with rfl | m
        · exact ⟨Nat.le_refl _,rfl⟩
        · have ⟨a,b⟩ := mem y m
          exact ⟨by omega,by omega⟩
      · intro f
        rw [Finset.prod_insert no,hf,oddLatticeProduct]
  exact ⟨oddLattice L n,H L n⟩

/-- Separate lattice floors replace the power approximation by exact
products. The inputs need not be increasing in time. -/
theorem forward_lattice_class_budget {x K L₁ L₅ : ℕ}
    (r₁ : L₁%6 = 1) (r₅ : L₅%6 = 5) (h3 : x%3 ≠ 0)
    (floor : ∀ i < K, (TcIter i x%6 = 1 → L₁ ≤ TcIter i x) ∧
                      (TcIter i x%6 = 5 → L₅ ≤ TcIter i x))
    (unique : ForwardOddInjective x K) :
    let u := forwardOddClassCount x K 1
    let v := forwardOddClassCount x K 5
    (2^K*TcIter K x) * (oddLatticeProduct (fun y ↦ 3*y) L₁ u *
        oddLatticeProduct (fun y ↦ 3*y) L₅ v) ≤
      (3^(oddCount K x)*x) * (oddLatticeProduct (fun y ↦ 3*y+1) L₁ u *
        oddLatticeProduct (fun y ↦ 3*y+1) L₅ v) := by
  dsimp only
  let S := forwardOddHeights x K
  let U := S.filter (· % 6 = 1)
  let V := S.filter (· % 6 = 5)
  have H : ∀ y ∈ S, (y%6=1 → L₁ ≤ y) ∧ (y%6=5 → L₅ ≤ y) ∧
      (y%6=1 ∨ y%6=5) := by
    intro y mem
    obtain ⟨i,hi,eq,odd⟩ := mem_forwardOddHeights.mp mem
    have mod3 : y%3 ≠ 0 := eq ▸ forward_avoids_three_of_start h3 i
    exact ⟨eq ▸ (floor i hi).1,eq ▸ (floor i hi).2,by omega⟩
  have ofU : ∀ y ∈ U, L₁ ≤ y ∧ y%6=1 := by
    intro y hy
    obtain ⟨m,r⟩ := Finset.mem_filter.mp hy
    exact ⟨(H y m).1 r,r⟩
  have ofV : ∀ y ∈ V, L₅ ≤ y ∧ y%6=5 := by
    intro y hy
    obtain ⟨m,r⟩ := Finset.mem_filter.mp hy
    exact ⟨(H y m).2.1 r,r⟩
  have part : S.filter (· % 6 ≠ 1) = V := by
    apply Finset.filter_congr
    intro y hy
    have h := (H y hy).2.2
    omega
  have prod (f : ℕ → ℕ) : (∏ a ∈ U, f a)*(∏ a ∈ V, f a) = ∏ a ∈ S, f a := by
    rw [← part]
    exact Finset.prod_filter_mul_prod_filter_not S (· % 6 = 1) f
  have packing := Nat.mul_le_mul (odd_lattice_correction_bound U L₁ 1 r₁ ofU)
    (odd_lattice_correction_bound V L₅ 5 r₅ ofV)
  have packed : (∏ a ∈ S, (3*a+1))*
      (oddLatticeProduct (fun y ↦ 3*y) L₁ U.card * oddLatticeProduct (fun y ↦ 3*y) L₅ V.card) ≤
      (oddLatticeProduct (fun y ↦ 3*y+1) L₁ U.card * oddLatticeProduct (fun y ↦ 3*y+1) L₅ V.card)*
      (∏ a ∈ S, (3*a)) := by
    rw [← prod (fun y ↦ 3*y+1),← prod (fun y ↦ 3*y)]
    let A := ∏ a ∈ U, (3*a+1)
    let B := ∏ a ∈ V, (3*a+1)
    let C := ∏ a ∈ U, (3*a)
    let E := ∏ a ∈ V, (3*a)
    let a := oddLatticeProduct (fun y ↦ 3*y) L₁ U.card
    let b := oddLatticeProduct (fun y ↦ 3*y) L₅ V.card
    let c := oddLatticeProduct (fun y ↦ 3*y+1) L₁ U.card
    let d := oddLatticeProduct (fun y ↦ 3*y+1) L₅ V.card
    change (A*a)*(B*b) ≤ (c*C)*(d*E) at packing
    change (A*B)*(a*b) ≤ (c*d)*(C*E)
    calc
      _ = (A*a)*(B*b) := by ring
      _ ≤ (c*C)*(d*E) := packing
      _ = _ := by ring
  have nz : 0 < ∏ a ∈ S, (3*a) := by
    apply Finset.prod_pos
    intro a m
    have h := (H a m).2.2
    exact Nat.mul_pos (by decide) (by omega)
  obtain ⟨_,eq⟩ := forward_odd_product x K 1 unique
  simp only [pow_one] at eq
  apply Nat.le_of_mul_le_mul_right _ nz
  change (2^K*TcIter K x)*(oddLatticeProduct (fun y ↦ 3*y) L₁ U.card *
      oddLatticeProduct (fun y ↦ 3*y) L₅ V.card)*(∏ a ∈ S, (3*a)) ≤ _
  rw [mul_right_comm (2^K*TcIter K x),eq]
  simpa only [forwardOddClassCount,mul_assoc,mul_left_comm,mul_comm] using
    Nat.mul_le_mul_left (3^oddCount K x*x) packed

/-- The exact worst-case correction over the two classes gives an endpoint
certificate using the class floors and the original-seat clock. -/
theorem forward_lattice_class_clock_descent {x K L₁ L₅ : ℕ}
    (r₁ : L₁%6 = 1) (r₅ : L₅%6 = 5) (hx : 0 < x) (h3 : x%3 ≠ 0)
    (floor : ∀ i < K, (TcIter i x%6 = 1 → L₁ ≤ TcIter i x) ∧
                      (TcIter i x%6 = 5 → L₅ ≤ TcIter i x))
    (unique : ForwardOddInjective x K)
    (margin : 3^(adaptiveRawOrderClock x K-K) *
      (oddLatticeProduct (fun y ↦ 3*y+1) L₁ (forwardOddClassCount x K 1) *
       oddLatticeProduct (fun y ↦ 3*y+1) L₅ (forwardOddClassCount x K 5)) <
       2^K * (oddLatticeProduct (fun y ↦ 3*y) L₁ (forwardOddClassCount x K 1) *
        oddLatticeProduct (fun y ↦ 3*y) L₅ (forwardOddClassCount x K 5))) :
    TcIter K x < x := by
  rw [adaptiveRawOrderClock_eq,Nat.add_sub_cancel_left] at margin
  have h := forward_lattice_class_budget r₁ r₅ h3 floor unique
  by_contra! ge
  let D := oddLatticeProduct (fun y ↦ 3*y) L₁ (forwardOddClassCount x K 1) *
        oddLatticeProduct (fun y ↦ 3*y) L₅ (forwardOddClassCount x K 5)
  let U := oddLatticeProduct (fun y ↦ 3*y+1) L₁ (forwardOddClassCount x K 1) *
        oddLatticeProduct (fun y ↦ 3*y+1) L₅ (forwardOddClassCount x K 5)
  change 3^(oddCount K x)*U < 2^K*D at margin
  change (2^K*TcIter K x)*D ≤ (3^(oddCount K x)*x)*U at h
  have le : (2^K*x)*D ≤ (2^K*TcIter K x)*D :=
    Nat.mul_le_mul_right D (Nat.mul_le_mul_left (2^K) ge)
  have lt := Nat.mul_lt_mul_of_pos_right margin hx
  rw [mul_right_comm _ U x,mul_right_comm _ D x] at lt
  exact (Nat.not_lt_of_ge (le.trans h)) lt

/-- At round 43 the exact lattice certificate sees a drop that the
separate eighteenth-power margin misses at the common floor 31. This
round is not the first drop. -/
theorem forward_lattice_clock_example_343 :
    adaptiveRawOrderClock 343 43 = 70 ∧
    forwardOddClassCount 343 43 1 = 10 ∧ forwardOddClassCount 343 43 5 = 17 ∧
    28^2*2^(18*43) ≤ ((28+6*10)*(28+6*17))*3^(18*27) ∧
    TcIter 43 343 = 319 ∧ TcIter 43 343 < 343 := by
  have clock : adaptiveRawOrderClock 343 43 = 70 := by
    rw [adaptiveRawOrderClock_eq]
    decide
  have u : forwardOddClassCount 343 43 1 = 10 := by decide
  have v : forwardOddClassCount 343 43 5 = 17 := by decide
  refine ⟨clock,u,v,?_,by decide,?_⟩
  · set_option exponentiation.threshold 1000 in decide
  have floors : ∀ i : Fin 43, (TcIter i 343%6 = 1 → 31 ≤ TcIter i 343) ∧
      (TcIter i 343%6 = 5 → 35 ≤ TcIter i 343) := by decide
  have nodup : ∀ i j : Fin 43, TcIter i 343 = TcIter j 343 → i = j := by decide
  apply forward_lattice_class_clock_descent (L₁ := 31) (L₅ := 35)
    (by decide) (by decide) (by decide) (by decide)
  · exact fun i hi ↦ floors ⟨i,hi⟩
  · exact fun i hi j hj _ eq ↦ congrArg Fin.val (nodup ⟨i,hi⟩ ⟨j,hj⟩ eq)
  · rw [clock,u,v]
    decide

end ChainReading

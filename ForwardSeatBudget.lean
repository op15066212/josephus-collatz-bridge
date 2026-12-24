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

private theorem forward_odd_product (x K : ℕ) (unique : ForwardOddInjective x K) :
    let S := forwardOddHeights x K
    S.card = oddCount K x ∧
      (2^K*TcIter K x)^6 * (∏ y ∈ S, (3*y)^6) =
        (3^(oddCount K x)*x)^6 * (∏ y ∈ S, (3*y+1)^6) := by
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
    change (2^k*y)^6 * (∏ a ∈ S, (3*a)^6) =
      (3^q*x)^6 * (∏ a ∈ S, (3*a+1)^6) at h
    let R := if y%2=0 then S else insert y S
    let Q := q+(if y%2=0 then 0 else 1)
    change R.card = Q ∧
      (2^(k+1)*Tc y)^6 * (∏ a ∈ R, (3*a)^6) =
        (3^Q*x)^6 * (∏ a ∈ R, (3*a+1)^6)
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
        _ = ((2^k*y)^6 * (∏ a ∈ S, (3*a)^6))*(3^6*(3*y+1)^6) := by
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
  obtain ⟨card,eq⟩ := forward_odd_product x K unique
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

end ChainReading

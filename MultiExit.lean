import OrbitMass

namespace OrbitMass.MultiExit
open MixedGap OW Finset CollatzIterate

abbrev level (x : ℕ) := dfind 3 (2*x)

/-- Each entry counts paired odd steps before the next unpaired halving. -/
def Trace (y a : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ i < m, Walk (y i) (a i) 0 (2*y (i+1))

/-- Standard Collatz clock at each recorded endpoint. -/
theorem clock {y a : ℕ → ℕ} {m : ℕ} (w : Trace y a m) (t : ℕ) (ht : t ≤ m) :
    citer (2*(∑ i ∈ range t, a i)+t) (y 0) = y t := by
  induction t with
  | zero => simp [citer]
  | succ t ih =>
    have e := (w t ht).standard.1
    rw [Nat.add_zero] at e
    rw [sum_range_succ,show 2*((∑ i ∈ range t, a i)+a t)+(t+1) =
      (2*a t+1)+(2*(∑ i ∈ range t, a i)+t) by omega,← Accelerated.citer_add,ih (by omega),
      citer,e,collatz_even (by omega)]
    omega

def exits (y : ℕ → ℕ) (t : ℕ) :=
  ∑ i ∈ range t, if level (y i) = level (y (i+1)) then 0 else 1

def flag (x : ℕ) := if ((4*x+1+miss (2*x))*2/3)*2/3 ≤ 2*x then 1 else 0

private theorem pure {x k z : ℕ} (w : Walk x k 0 z) (p : 0 < x) :
    x ≤ z ∧ level z = level x + k := by
  have step := index_balance w p
  have aux : x ≤ z ∧ resets (k+0) x = 0 := by
    clear step
    generalize e : 0 = s at w ⊢
    induction w with
    | done => simp [resets]
    | odd h _ ih =>
      have r := ih (by omega) e
      rw [show ∀ k s : ℕ, k+1+s=k+s+1 by omega,resets,ite_eq_right (by omega)]
      exact ⟨by omega,r.2⟩
    | even => omega
  unfold level
  exact ⟨aux.1,by omega⟩

private theorem step {x k z : ℕ} (w : Walk x k 0 (2*z)) (p : 0 < x) :
    level z + 2 = level x + k + flag z := by
  obtain ⟨h,eq⟩ := pure w p
  have r := (half_index z (by omega)).1
  unfold level at *
  unfold flag
  split_ifs at * <;> omega

private theorem triple {x y z a b : ℕ} (h : 100 ≤ x)
    (p : Walk x a 0 (2*y)) (q : Walk y b 0 (2*z)) : flag x + flag y + flag z ≤ 1 := by
  have hy := (pure p (by omega)).1
  by_cases r : reset x
  · obtain ⟨s,t⟩ := two_shrink h r p q
    unfold reset at r s t
    simp [flag,r,s,t]
  by_cases s : reset y
  · have t := (forced_shrink q (by omega) s).1
    unfold reset at r s t
    simp [flag,r,s,t]
  unfold reset at r s
  simp [flag,r,s]
  split <;> omega

private theorem high {y a : ℕ → ℕ} {m : ℕ} (w : Trace y a m) (big : 100*2^m ≤ y 0) :
    ∀ t ≤ m, 100 ≤ y t := by
  have aux : ∀ t ≤ m, 100*2^(m-t) ≤ y t := by
    intro t ht
    induction t with
    | zero => simpa using big
    | succ t ih =>
      have r := ih (by omega)
      rw [show m-t=m-(t+1)+1 by omega,pow_succ] at r
      have pos : 0 < 2^(m-(t+1)) := by positivity
      have h := (pure (w t ht) (by omega)).1
      omega
  intro t ht
  have p : 0 < 2^(m-t) := by positivity
  have := aux t ht
  omega

private theorem cap {y a : ℕ → ℕ} {m : ℕ} (w : Trace y a m) (big : 100*2^m ≤ y 0)
    (t : ℕ) (ht : t ≤ m) : 3*(∑ i ∈ range t, flag (y (i+1))) ≤ t+2 := by
  have unit : ∀ i, flag (y i) ≤ 1 := by intro i; unfold flag; split <;> omega
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases low : t < 3
    · interval_cases t
      · simp
      · simp; have := unit 1; omega
      · have b := high w big 1 (by omega)
        by_cases h : reset (y 1)
        · have r := (forced_shrink (w 1 (by omega)) (by omega) h).1
          have u : flag (y 2) = 0 := ite_eq_right r
          simp [sum_range_succ,u]; have := unit 1; omega
        · unfold reset at h
          have u := unit 2
          simp [sum_range_succ,show flag (y 1) = 0 by simp [flag,h]]
          omega
    obtain ⟨j,rfl⟩ : ∃ j, t=j+3 := ⟨t-3,by omega⟩
    have u := ih j (by omega) (by omega)
    have r := triple (high w big (j+1) (by omega)) (w (j+1) (by omega)) (w (j+2) (by omega))
    rw [sum_range_succ,sum_range_succ,sum_range_succ]
    omega

theorem drop {y a : ℕ → ℕ} {m t : ℕ} (w : Trace y a m) (big : 100*2^m ≤ y 0)
    (ht : t ≤ m) (few : 2*(∑ i ∈ range t, a i) ≤ 3*t) :
    level (y t) + t/6 ≤ level (y 0) := by
  have balance : level (y t) + 2*t = level (y 0) + (∑ i ∈ range t, a i) +
      ∑ i ∈ range t, flag (y (i+1)) := by
    clear few
    induction t with
    | zero => simp
    | succ t ih =>
      have p := high w big t (by omega)
      have r := step (w t ht) (by omega)
      have := ih (by omega)
      rw [sum_range_succ,sum_range_succ]
      omega
  have := cap w big t ht
  omega

/-- Sufficient conditions on the original run lengths, without resampling. -/
theorem many {y a : ℕ → ℕ} {n : ℕ} (hn : 0 < n) (w : Trace y a (2*n))
    (big : 100*2^(2*n) ≤ y 0)
    (rare : (∑ i ∈ range (2*n), if a i = 1 ∨ a i = 2 then 1 else 0) ≤ n)
    (few : ∀ t, n ≤ t → t ≤ 2*n → 2*(∑ i ∈ range t, a i) ≤ 3*t) :
    n ≤ exits y (2*n) ∧
    (∀ t, n ≤ t → t ≤ 2*n → level (y t) + n/6 ≤ level (y 0)) ∧
    ∃ t, n ≤ t ∧ t ≤ 2*n ∧ exits y t = n ∧ (∀ j < t, exits y j < n) ∧
      level (y t) + n/6 ≤ level (y 0) := by
  have e : n ≤ exits y (2*n) := by
    have total : ∑ _i ∈ range (2*n), (1:ℕ) ≤ exits y (2*n) +
        ∑ i ∈ range (2*n), if a i = 1 ∨ a i = 2 then 1 else 0 := by
      unfold exits
      rw [← sum_add_distrib]
      refine sum_le_sum ?_
      intro i hi
      have h := mem_range.mp hi
      have p := high w big i h.le
      have r := step (w i h) (by omega)
      unfold flag at r
      split_ifs at * <;> omega
    simp only [sum_const,card_range,smul_eq_mul,mul_one] at total
    omega
  have d : ∀ t, n ≤ t → t ≤ 2*n → level (y t) + n/6 ≤ level (y 0) := by
    intro t lo hi
    have := drop w big hi (few t lo hi)
    omega
  refine ⟨e,d,?_⟩
  have ex : ∃ t, n ≤ exits y t := ⟨_,e⟩
  let t := Nat.find ex
  have ht : n ≤ exits y t := Nat.find_spec ex
  have up : t ≤ 2*n := Nat.find_min' ex e
  have low : n ≤ t := by
    have b : exits y t ≤ ∑ _i ∈ range t, (1:ℕ) := by
      apply sum_le_sum
      intro i _; split <;> omega
    simp at b
    omega
  have first : ∀ j < t, exits y j < n := fun j hj => lt_of_not_ge (Nat.find_min ex hj)
  refine ⟨t,low,up,?_,first,d t low up⟩
  have prev := first (t-1) (by omega)
  have eq : exits y t = exits y (t-1) + (if level (y (t-1)) = level (y t) then 0 else 1) := by
    unfold exits
    conv => lhs; arg 1; rw [show t=t-1+1 by omega]
    rw [sum_range_succ,show t-1+1=t by omega]
  split at eq <;> omega

/-- Strict descent at the n-th change on the original standard clock. -/
theorem descent {y a : ℕ → ℕ} {n : ℕ} (hn : 6 ≤ n) (w : Trace y a (2*n))
    (big : 100*2^(2*n) ≤ y 0)
    (rare : (∑ i ∈ range (2*n), if a i = 1 ∨ a i = 2 then 1 else 0) ≤ n)
    (few : ∀ t, n ≤ t → t ≤ 2*n → 2*(∑ i ∈ range t, a i) ≤ 3*t) :
    ∃ t, n ≤ t ∧ t ≤ 2*n ∧ exits y t = n ∧ (∀ j < t, exits y j < n) ∧
      ∃ k, n ≤ k ∧ k ≤ 8*n ∧ citer k (y 0) = y t ∧ y t < y 0 := by
  obtain ⟨t,lo,hi,e,f,d⟩ := (many (by omega) w big rare few).2.2
  have h := few t lo hi
  refine ⟨t,lo,hi,e,f,2*(∑ i ∈ range t, a i)+t,by omega,by omega,clock w t hi,?_⟩
  unfold level at d
  have u := dfind_min 3 (2*y 0) (dfind 3 (2*y t)) (by omega)
  have v := dfind_spec 3 (2*y t) (by decide)
  omega

#print axioms descent
#print axioms drop
#print axioms many
end OrbitMass.MultiExit

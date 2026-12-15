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
private theorem joinWalk {x o s y a b z : ℕ} (w : Walk x o s y) (v : Walk y a b z) :
    Walk x (o+a) (s+b) z := by
  induction w with
  | done => simpa using v
  | odd h _ ih => rw [Nat.succ_add]; exact .odd h (ih v)
  | even h _ ih => rw [Nat.succ_add]; exact .even h (ih v)

theorem traceWalk {y a : ℕ → ℕ} {m : ℕ} (w : Trace y a m) (t : ℕ) (ht : t ≤ m) :
    Walk (y 0) (∑ i ∈ range t, a i) t (y t) := by
  induction t with
  | zero => simpa using Walk.done (y 0)
  | succ t ih =>
    rw [sum_range_succ]
    have e : Walk (2*y (t+1)) 0 1 (y (t+1)) :=
      .even (by omega) (by rw [show 2*y (t+1)/2=y (t+1) by omega];exact .done _)
    exact joinWalk (ih (by omega)) (joinWalk (w t ht) e)

private theorem small {x o s z : ℕ} (w : Walk x o s z) (pos : 0 < x)
    (peak : s+3 ≤ 3*resets (o+s) x) : z ≤ 4 := by
  by_cases h : ∃ t ≤ 2*o+s, citer t x = 1
  · obtain ⟨t,le,hit⟩ := h
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le le
    have e := w.standard.1
    rw [hd,Nat.add_comm t d,← Accelerated.citer_add,hit] at e
    have tri : ∀ k, citer k 1 = 1 ∨ citer k 1 = 4 ∨ citer k 1 = 2 := by
      intro k
      induction k with
      | zero => exact Or.inl rfl
      | succ k ih => rw [citer];rcases ih with a|a|a <;> rw [a] <;> decide
    have := tri d
    omega
  push Not at h
  exact (boundary_four w pos h peak).1.le

/-- No exponential height hypothesis. An endpoint above four must exhibit a level drop. -/
theorem low_or_drop {x o s z : ℕ} (w : Walk x o s z) (pos : 0 < x)
    (few : 2*o ≤ 3*s) : z ≤ 4 ∨ level z + s/6 ≤ level x := by
  by_cases h : s+3 ≤ 3*resets (o+s) x
  · exact .inl (small w pos h)
  have := index_balance w pos
  unfold level
  omega

private theorem deterministic {x a b y z : ℕ} (p : Walk x a 0 (2*y)) (q : Walk x b 0 (2*z)) :
    a = b ∧ y = z := by
  generalize ey : 2*y = v at p
  generalize e : 0 = s at p
  induction p generalizing b with
  | done => cases q <;> omega
  | odd h _ ih =>
    cases q with
    | done => omega
    | odd _ q => obtain ⟨rfl,rfl⟩ := ih q ey e; exact ⟨rfl,rfl⟩
  | even => omega

private theorem tiny {x z k : ℕ} (p : 0 < x) (h : x ≤ 4) (w : Walk x k 0 (2*z)) :
    z ≤ 4 ∧ (x=3 ∨ z ≤ 2) ∧ (x=3 ∨ x=4 ∨ z=1) ∧ (x≠3 ∨ z=4) := by
  interval_cases x
  · have q := deterministic w (show Walk 1 1 0 (2*1) from .odd (by decide) (.done _))
    omega
  · have q := deterministic w (show Walk 2 0 0 (2*1) from .done _)
    omega
  · have q := deterministic w (show Walk 3 2 0 (2*4) from .odd (by decide) (.odd (by decide) (.done _)))
    omega
  · have q := deterministic w (show Walk 4 0 0 (2*2) from .done _)
    omega

private theorem positive {y a : ℕ → ℕ} {m : ℕ} (w : Trace y a m) (big : 1 < y 0) : ∀ i ≤ m, 0 < y i := by
    intro i hi
    induction i with
    | zero => omega
    | succ i ih =>
      have b := ih (by omega)
      have := (pure (w i hi) b).1
      omega

/-- Sufficient descent certificate in the standard clock. -/
theorem strict_budget {x o t z : ℕ} (w : Walk x o t z) (big : 4 < x)
    (budget : 3*o+3 ≤ 5*t) : z < x := by
  by_cases r : t+3 ≤ 3*resets (o+t) x
  · have := small w (by omega) r; omega
  have h := index_balance w (by omega)
  have u := dfind_min 3 (2*x) (dfind 3 (2*z)) (by omega)
  have v := dfind_spec 3 (2*z) (by decide)
  omega

/-- A single prefix suffices, without any assumption on the number of exits. -/
theorem endpoint {y a : ℕ → ℕ} {m t : ℕ} (w : Trace y a m) (big : 1 < y 0)
    (lo : 3 ≤ t) (hi : t ≤ m) (h : 3*(∑ i ∈ range t, a i)+3 ≤ 5*t) :
    y t < y 0 := by
  by_cases bound : 4 < y 0
  · exact strict_budget (traceWalk w t hi) bound h
  · have j : 0 < y 0 := by omega
    have pos := positive w big
    have h1 := tiny j (by omega) (w 0 (by omega))
    have h2 := tiny (pos 1 (by omega)) h1.1 (w 1 (by omega))
    have h3 := tiny (pos 2 (by omega)) h2.1 (w 2 (by omega))
    have base3 : y 3 = 1 := by
      have a1 : y 1 ≠ 3 := by
        rcases h1.2.1 with eq|le
        · have a4 : y 1 = 4 := h1.2.2.2.resolve_left (not_not.mpr eq)
          rw [a4]; decide
        · exact Nat.ne_of_lt (Nat.lt_succ_of_le le)
      have a2 : y 2 ≤ 2 := h2.2.1.resolve_left a1
      exact (h3.2.2.1.resolve_left (by omega)).resolve_left (by omega)
    have tail : ∀ i, 3 ≤ i → i ≤ m → y i = 1 := by
      intro i start finish
      induction i, start using Nat.le_induction with
      | base => exact base3
      | succ i ih rec =>
        have := rec (by omega)
        have := tiny (pos i (by omega)) (by omega) (w i finish)
        omega
    have := tail t (by omega) hi
    omega

/-- Under the same run counts, a constant start bound suffices for strict descent. -/
theorem descent_unscaled {y a : ℕ → ℕ} {n : ℕ} (hn : 6 ≤ n) (w : Trace y a (2*n))
    (big : 1 < y 0)
    (rare : (∑ i ∈ range (2*n), if a i = 1 ∨ a i = 2 then 1 else 0) ≤ n)
    (few : ∀ t, n ≤ t → t ≤ 2*n → 2*(∑ i ∈ range t, a i) ≤ 3*t) :
    ∃ t, n ≤ t ∧ t ≤ 2*n ∧ exits y t = n ∧ (∀ j < t, exits y j < n) ∧
      ∃ k, n ≤ k ∧ k ≤ 8*n ∧ citer k (y 0) = y t ∧ y t < y 0 := by
  have pos := positive w big
  have e : n ≤ exits y (2*n) := by
    have total : ∑ _i ∈ range (2*n), (1:ℕ) ≤ exits y (2*n) +
        ∑ i ∈ range (2*n), if a i = 1 ∨ a i = 2 then 1 else 0 := by
      unfold exits
      rw [← sum_add_distrib]
      refine sum_le_sum ?_
      intro i hi
      have h := mem_range.mp hi
      have p := pos i h.le
      have r := step (w i h) (by omega)
      unfold flag at r
      split_ifs at * <;> omega
    simp only [sum_const,card_range,smul_eq_mul,mul_one] at total
    omega
  have d : ∀ t, n ≤ t → t ≤ 2*n →
      ∃ k, n ≤ k ∧ k ≤ 8*n ∧ citer k (y 0) = y t ∧ y t < y 0 := by
    intro t lo hi
    have h := few t lo hi
    refine ⟨2*(∑ i ∈ range t, a i)+t,by omega,by omega,clock w t hi,?_⟩
    exact endpoint w big (by omega) hi (by omega)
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

#print axioms strict_budget
#print axioms endpoint
#print axioms low_or_drop
#print axioms descent_unscaled
end OrbitMass.MultiExit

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
open Accelerated
private theorem shift (k x u : ℕ) :
    oddCount k (x+2^k*u) = oddCount k x ∧
    TcIter k (x+2^k*u) = TcIter k x + 3^oddCount k x*u := by
  induction k generalizing u with
  | zero => simp [oddCount,TcIter]
  | succ k ih =>
    rw [pow_succ,mul_assoc]
    obtain ⟨a,b⟩ := ih (2*u)
    rw [oddCount_succ,oddCount_succ,TcIter_succ,TcIter_succ,a,b]
    have e : 3^oddCount k x * (2*u) = 2*(3^oddCount k x*u) := by ring
    rw [e,show (TcIter k x+2*(3^oddCount k x*u))%2=TcIter k x%2 by omega]
    refine ⟨rfl,?_⟩
    unfold Tc
    split <;> split <;> simp only [pow_add,pow_one,pow_zero,mul_one] <;>
      try omega
    all_goals rw [mul_comm _ 3,mul_assoc]; omega
private theorem pair (k x d t : ℕ) (hd : d%2=1) :
    (if k+1 < oddCount (k+1) x + (t+1) then 1 else 0) +
    (if k+1 < oddCount (k+1) (x+2^k*d) + (t+1) then 1 else 0) =
    (if k < oddCount k x + (t+1) then 1 else 0) +
    (if k < oddCount k x + t then 1 else 0) := by
  obtain ⟨h,b⟩ := shift k x d
  have o : 3^oddCount k x*d%2=1 := by rw [Nat.mul_mod,Nat.pow_mod,hd];simp
  rw [oddCount_succ,oddCount_succ,h,b]
  split_ifs <;> omega

private theorem pascal (k t : ℕ) :
    (∑ j ∈ range (t+1), (k+1).choose j) =
    (∑ j ∈ range (t+1), k.choose j) + ∑ j ∈ range t, k.choose j := by
  rw [sum_range_succ',sum_range_succ']
  simp only [Nat.choose_zero_right,Nat.choose_succ_succ,sum_add_distrib,Nat.succ_eq_add_one]
  omega

/-- Exact number of prefixes with fewer than t unpaired halvings. -/
theorem short_count (k a d t : ℕ) (hd : d%2=1) :
    (∑ i ∈ range (2^k), if k < oddCount k (a+d*i)+t then 1 else 0) =
    ∑ j ∈ range t, k.choose j := by
  induction k generalizing t with
  | zero =>
    cases t with
    | zero => simp [oddCount]
    | succ t => rw [sum_range_succ']; simp [oddCount]
  | succ k ih =>
    cases t with
    | zero =>
      have le (j x : ℕ) : oddCount j x ≤ j := by
        induction j with
        | zero => simp [oddCount]
        | succ j ih => rw [oddCount_succ];split <;> omega
      simp [not_lt.mpr (le _ _)]
    | succ t =>
      rw [pascal,← ih (t+1),← ih t,pow_succ,mul_two,sum_range_add,
        ← sum_add_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [show a+d*(2^k+i)=a+d*i+2^k*d by ring]
      exact pair k _ _ _ hd

private theorem accel_walk (k x : ℕ) : ∃ s, Walk x (oddCount k x) s (TcIter k x) ∧ oddCount k x+s=k := by
  induction k with
  | zero => exact ⟨0,.done _,rfl⟩
  | succ k ih =>
    obtain ⟨s,w,e⟩ := ih
    rw [oddCount_succ,TcIter_succ,Tc]
    split
    · next h => exact ⟨s+1,joinWalk w (.even h (.done _)),by omega⟩
    · next h => exact ⟨s,joinWalk w (.odd (by omega) (.done _)),by omega⟩

private theorem actual {x k t : ℕ} (big : 1 < x) (ht : 3 ≤ t) (budget : 3*k+3 ≤ 8*t)
    (enough : oddCount k x + t ≤ k) : ∃ j ≤ 2*k-t, citer j x < x := by
  obtain ⟨s,w,e⟩ := accel_walk k x
  by_cases h : 4 < x
  · refine ⟨2*oddCount k x+s,by omega,?_⟩
    rw [w.standard.1]
    exact strict_budget w h (by omega)
  have bound : 3 ≤ 2*k-t := by omega
  interval_cases x
  · exact ⟨1,by omega,by decide⟩
  · by_cases p : 6 ≤ 2*k-t
    · exact ⟨6,p,by decide⟩
    have : k ≤ 5 := by omega
    interval_cases k <;> norm_num [oddCount,TcIter,Tc] at enough <;> omega
  · exact ⟨1,by omega,by decide⟩

open Classical in
/-- The binomial tail bounds actual non-descent, not just growth factors. -/
theorem endpoint_sieve (a d k t : ℕ) (big : 1 < a) (hd : d%2=1)
    (ht : 3 ≤ t) (budget : 3*k+3 ≤ 8*t) :
    ((range (2^k)).filter fun i => ∀ j ∈ range (2*k-t+1), a+d*i ≤ citer j (a+d*i)).card ≤
      ∑ j ∈ range t, k.choose j := by
  rw [← short_count k a d t hd, sum_boole,Nat.cast_id]
  apply card_le_card
  intro i hi
  simp only [mem_filter] at hi
  obtain ⟨small,bad⟩ := hi
  refine mem_filter.mpr ⟨small,?_⟩
  by_contra! h
  obtain ⟨j,bj,dj⟩ := actual (x:=a+d*i) (by omega) ht budget h
  exact (not_le.mpr dj) (bad j (mem_range.mpr (by omega)))
#print axioms short_count
#print axioms endpoint_sieve

/-- A linear-length kernel calculation, avoiding Pascal's full recursion tree. -/
private def scan (k : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | j+1 => let p := scan k j; (p.1*(k-j)/(j+1), p.2+p.1)

private theorem scan_spec (k t : ℕ) :
    scan k t = (k.choose t, ∑ j ∈ range t, k.choose j) := by
  induction t with
  | zero => simp [scan]
  | succ t ih =>
    rw [scan,ih,sum_range_succ,← Nat.choose_succ_right_eq]
    simp

set_option maxRecDepth 4096 in
private theorem bound518 : 10^9 * (∑ j ∈ range 120, Nat.choose 319 j) < 3367*2^319 := by
  have e := congrArg Prod.snd (scan_spec 319 120)
  change (scan 319 120).2 = _ at e
  rw [← show (scan 319 120).2 = ∑ j ∈ range 120, Nat.choose 319 j from e]
  decide +kernel

set_option maxRecDepth 4096 in
open Classical in
theorem sieve518 (a d : ℕ) (big : 1 < a) (hd : d%2=1) :
    10^9 * ((range (2^319)).filter fun i => ∀ j ∈ range (2*319-120+1), a+d*i ≤ citer j (a+d*i)).card <
      3367*2^319 := by
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (endpoint_sieve a d 319 120 big hd (by decide) (by decide))) bound518
#print axioms sieve518

/-- No prefix has yet met the sufficient descent budget. -/
def live : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, x => live k x && decide (5*(k+1) < 8*oddCount (k+1) x+3)

private theorem invariantLive (k x d : ℕ) : live k (x+2^k*d) = live k x := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih => rw [live,live,(shift (k+1) x d).1,pow_succ,mul_assoc,ih]

private theorem retained {x k : ℕ} (big : 4 < x)
    (bad : ∀ j ≤ (13*k)/8, x ≤ citer j x) : live k x = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [live,ih (fun j h => bad j (by omega)),Bool.true_and,decide_eq_true_eq]
    by_contra! h
    obtain ⟨s,w,e⟩ := accel_walk (k+1) x
    have b := bad (2*oddCount (k+1) x+s) (by omega)
    rw [w.standard.1] at b
    exact (not_lt.mpr b) (strict_budget w big (by omega))

/-- Encode surviving counts as base-B digits, truncating at each prefix. -/
def packed (B : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => packed B k * (1+B) % B^((3*(k+1)+10)/8)

def term (B k x : ℕ) := if live k x then B^(k-oddCount k x) else 0

private theorem branch (B k x d : ℕ) (hd : d%2=1) :
    (term B (k+1) x + term B (k+1) (x+2^k*d)) % B^((3*(k+1)+10)/8) =
    (term B k x*(1+B)) % B^((3*(k+1)+10)/8) := by
  have le : oddCount k x ≤ k := by obtain ⟨_,_,e⟩ := accel_walk k x; omega
  obtain ⟨h,b⟩ := shift k x d
  have o : 3^oddCount k x*d%2=1 := by rw [Nat.mul_mod,Nat.pow_mod,hd];simp
  let M := B^((3*(k+1)+10)/8)
  have aux (z : ℕ) : term B (k+1) z % M =
      (if live k z then B^(k+1-oddCount (k+1) z) else 0) % M := by
    unfold term
    rw [live]
    by_cases l : live k z = true
    · simp only [l,Bool.true_and,decide_eq_true_eq,ite_true]
      split
      · rfl
      · rw [Nat.zero_mod,Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow B (by omega : (3*(k+1)+10)/8 ≤ k+1-oddCount (k+1) z))]
    · simp [l]
  change (_ + _) % M = _ % M
  rw [Nat.add_mod,aux,aux,← Nat.add_mod,invariantLive,oddCount_succ,oddCount_succ,h,b]
  unfold term
  by_cases l : live k x = true
  · simp only [l,ite_true]
    split_ifs <;> try omega
    all_goals rw [show k+1-(oddCount k x+0)=k-oddCount k x+1 by omega,
      show k+1-(oddCount k x+1)=k-oddCount k x by omega,pow_succ]; ring_nf
  · simp [l]

private theorem modsum {n : ℕ} {s : Finset ℕ} (f g : ℕ → ℕ)
    (h : ∀ i ∈ s, f i % n = g i % n) : (∑ i ∈ s, f i) % n = (∑ i ∈ s, g i) % n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha,Nat.add_mod,Nat.add_mod (g a),h a (by simp),
      ih (fun i hi => h i (by simp [hi]))]

private theorem smallTerm {B k x : ℕ} (hb : 1 < B) :
    term B k x ≤ B^((3*k+10)/8-1) := by
  unfold term
  split
  · next l =>
      apply Nat.pow_le_pow_right (by omega)
      cases k with
      | zero => simp
      | succ k => simp only [live,Bool.and_eq_true,decide_eq_true_eq] at l;omega
  · omega

theorem packed_sum (k a d B : ℕ) (hd : d%2=1) (hb : 2^k < B) :
    (∑ i ∈ range (2^k), term B k (a+d*i)) = packed B k := by
  induction k with
  | zero => simp [term,live,packed,oddCount]
  | succ k ih =>
    have one : 1 < B := lt_of_le_of_lt (by exact Nat.one_le_pow _ _ (by decide)) hb
    let m := (3*(k+1)+10)/8
    have bound : (∑ i ∈ range (2^(k+1)), term B (k+1) (a+d*i)) < B^m := by
      apply lt_of_le_of_lt (sum_le_sum (fun i _ => smallTerm (k:=k+1) (x:=a+d*i) one))
      rw [sum_const,card_range,smul_eq_mul]
      change 2^(k+1) * B^(m-1) < B^m
      have hm : m-1+1=m := by unfold m; omega
      exact (Nat.mul_lt_mul_of_pos_right hb (by positivity : 0 < B^(m-1))).trans_eq
        (by rw [← pow_succ',hm])
    rw [← Nat.mod_eq_of_lt bound,packed,← ih (by rw [pow_succ] at hb;omega),sum_mul]
    rw [pow_succ 2 k,mul_two,sum_range_add,← sum_add_distrib]
    apply modsum
    intro i _
    rw [show a+d*(2^k+i)=a+d*i+2^k*d by ring]
    exact branch B k _ _ hd
#print axioms packed_sum

theorem path_count (k a d B : ℕ) (hd : d%2=1) (hb : 2^k+1 < B) :
    ((range (2^k)).filter fun i => live k (a+d*i)).card = packed B k % (B-1) := by
  have one : 1 < B-1 := by
    have : 0 < 2^k := by positivity
    omega
  have modB : B % (B-1) = 1 := by
    calc
      _ = (1+(B-1)*1) % (B-1) := by congr 1;omega
      _ = 1 := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt one]
  rw [← packed_sum k a d B hd (by omega)]
  have e : ((range (2^k)).filter fun i => live k (a+d*i)).card < B-1 := by
    apply lt_of_le_of_lt (card_filter_le _ _)
    rw [card_range];omega
  rw [← Nat.mod_eq_of_lt e,← Nat.cast_id ((range (2^k)).filter fun i => live k (a+d*i)).card,
    ← sum_boole]
  apply modsum
  intro i _
  unfold term
  split
  · rw [Nat.pow_mod,modB,one_pow]
  · rfl

set_option maxRecDepth 8192 in
private theorem packed319 : 10^9 * (packed (2^320) 319 % (2^320-1)) < 131*2^319 := by
  decide +kernel
#print axioms path_count
#print axioms packed319

open Classical in
theorem path_sieve (k a d B : ℕ) (big : 1 < a) (hd : d%2=1)
    (hk : 4 ≤ k) (hb : 2^k+1 < B) :
    ((range (2^k)).filter fun i => ∀ j ∈ range (13*k/8+1), a+d*i ≤ citer j (a+d*i)).card ≤
      packed B k % (B-1) := by
  rw [← path_count k a d B hd hb]
  apply card_le_card
  intro i hi
  simp only [mem_filter] at hi ⊢
  refine ⟨hi.1,retained ?_ (fun j hj => hi.2 j (mem_range.mpr (by omega)))⟩
  have small : ∀ x : ℕ, 1 < x → x ≤ 4 → ∃ j ≤ 6, citer j x < x := by
    intro x h h'
    interval_cases x
    · exact ⟨1,by decide,by decide⟩
    · exact ⟨6,by decide,by decide⟩
    · exact ⟨1,by decide,by decide⟩
  by_contra! h
  obtain ⟨j,hj,lt⟩ := small (a+d*i) (by omega) h
  exact (not_le.mpr lt) (hi.2 j (mem_range.mpr (by omega)))

set_option maxRecDepth 4096 in
open Classical in
theorem path518 (a d : ℕ) (big : 1 < a) (hd : d%2=1) :
    10^9 * ((range (2^319)).filter fun i => ∀ j ∈ range (13*319/8+1), a+d*i ≤ citer j (a+d*i)).card <
      131*2^319 := by
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (path_sieve 319 a d (2^320) big hd
    (by decide) (by decide +kernel))) packed319
#print axioms path_sieve
#print axioms path518
end OrbitMass.MultiExit

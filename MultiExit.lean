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


namespace Cut

/-- No prefix has yet met the sufficient descent budget. -/
def live (cut : ℕ → ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, x => live cut k x && decide (k+1-oddCount (k+1) x < cut (k+1))

variable (cut : ℕ → ℕ)

private theorem invariantLive (k x d : ℕ) : live cut k (x+2^k*d) = live cut k x := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih => rw [live,live,(shift (k+1) x d).1,pow_succ,mul_assoc,ih]

/-- Encode surviving counts as base-B digits, truncating at each prefix. -/
def packed (cut : ℕ → ℕ) (B : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => packed cut B k * (1+B) % B^(cut (k+1))

def term (cut : ℕ → ℕ) (B k x : ℕ) := if live cut k x then B^(k-oddCount k x) else 0

private theorem branch (B k x d : ℕ) (hd : d%2=1) :
    (term cut B (k+1) x + term cut B (k+1) (x+2^k*d)) % B^(cut (k+1)) =
    (term cut B k x*(1+B)) % B^(cut (k+1)) := by
  have le : oddCount k x ≤ k := by obtain ⟨_,_,e⟩ := accel_walk k x; omega
  obtain ⟨h,b⟩ := shift k x d
  have o : 3^oddCount k x*d%2=1 := by rw [Nat.mul_mod,Nat.pow_mod,hd];simp
  let M := B^(cut (k+1))
  have aux (z : ℕ) : term cut B (k+1) z % M =
      (if live cut k z then B^(k+1-oddCount (k+1) z) else 0) % M := by
    unfold term
    rw [live]
    by_cases l : live cut k z = true
    · simp only [l,Bool.true_and,decide_eq_true_eq,ite_true]
      split
      · rfl
      · rw [Nat.zero_mod,Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow B (by omega : cut (k+1) ≤ k+1-oddCount (k+1) z))]
    · simp [l]
  change (_ + _) % M = _ % M
  rw [Nat.add_mod,aux,aux,← Nat.add_mod,invariantLive,oddCount_succ,oddCount_succ,h,b]
  unfold term
  by_cases l : live cut k x = true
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
    term cut B k x ≤ B^(cut k-1) := by
  unfold term
  split
  · next l =>
      apply Nat.pow_le_pow_right (by omega)
      cases k with
      | zero => simp
      | succ k => simp only [live,Bool.and_eq_true,decide_eq_true_eq] at l;omega
  · omega

theorem packed_sum (pos : ∀ j, 0 < cut (j+1)) (k a d B : ℕ) (hd : d%2=1) (hb : 2^k < B) :
    (∑ i ∈ range (2^k), term cut B k (a+d*i)) = packed cut B k := by
  induction k with
  | zero => simp [term,live,packed,oddCount]
  | succ k ih =>
    have one : 1 < B := lt_of_le_of_lt (by exact Nat.one_le_pow _ _ (by decide)) hb
    let m := cut (k+1)
    have bound : (∑ i ∈ range (2^(k+1)), term cut B (k+1) (a+d*i)) < B^m := by
      apply lt_of_le_of_lt (sum_le_sum (fun i _ => smallTerm cut (k:=k+1) (x:=a+d*i) one))
      rw [sum_const,card_range,smul_eq_mul]
      change 2^(k+1) * B^(m-1) < B^m
      have hm : m-1+1=m := by unfold m; have := pos k; omega
      exact (Nat.mul_lt_mul_of_pos_right hb (by positivity : 0 < B^(m-1))).trans_eq
        (by rw [← pow_succ',hm])
    rw [← Nat.mod_eq_of_lt bound,packed,← ih (by rw [pow_succ] at hb;omega),sum_mul]
    rw [pow_succ 2 k,mul_two,sum_range_add,← sum_add_distrib]
    apply modsum
    intro i _
    rw [show a+d*(2^k+i)=a+d*i+2^k*d by ring]
    exact branch cut B k _ _ hd
#print axioms packed_sum

theorem path_count (pos : ∀ j, 0 < cut (j+1)) (k a d B : ℕ) (hd : d%2=1) (hb : 2^k+1 < B) :
    ((range (2^k)).filter fun i => live cut k (a+d*i)).card = packed cut B k % (B-1) := by
  have one : 1 < B-1 := by
    have : 0 < 2^k := by positivity
    omega
  have modB : B % (B-1) = 1 := by
    calc
      _ = (1+(B-1)*1) % (B-1) := by congr 1;omega
      _ = 1 := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt one]
  rw [← packed_sum cut pos k a d B hd (by omega)]
  have e : ((range (2^k)).filter fun i => live cut k (a+d*i)).card < B-1 := by
    apply lt_of_le_of_lt (card_filter_le _ _)
    rw [card_range];omega
  rw [← Nat.mod_eq_of_lt e,← Nat.cast_id ((range (2^k)).filter fun i => live cut k (a+d*i)).card,
    ← sum_boole]
  apply modsum
  intro i _
  unfold term
  split
  · rw [Nat.pow_mod,modB,one_pow]
  · rfl


end Cut

def oldCut (k : ℕ) := (3*k+10)/8

private theorem link (k x : ℕ) : live k x = Cut.live oldCut k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [live,Cut.live,ih]
    obtain ⟨s,_,eq⟩ := accel_walk (k+1) x
    unfold oldCut
    by_cases h : 5*(k+1) < 8*oddCount (k+1) x+3
    · simp [h,show k+1-oddCount (k+1) x < (3*(k+1)+10)/8 by omega]
    · simp [h,show ¬ k+1-oddCount (k+1) x < (3*(k+1)+10)/8 by omega]

def packed (B k : ℕ) := Cut.packed oldCut B k

def term (B k x : ℕ) := if live k x then B^(k-oddCount k x) else 0

theorem packed_sum (k a d B : ℕ) (hd : d%2=1) (hb : 2^k < B) :
    (∑ i ∈ range (2^k), term B k (a+d*i)) = packed B k := by
  simp only [term,link]
  exact Cut.packed_sum oldCut (by intro j; unfold oldCut;omega) k a d B hd hb
#print axioms packed_sum

theorem path_count (k a d B : ℕ) (hd : d%2=1) (hb : 2^k+1 < B) :
    ((range (2^k)).filter fun i => live k (a+d*i)).card = packed B k % (B-1) := by
  simp only [link]
  exact Cut.path_count oldCut (by intro j;unfold oldCut;omega) k a d B hd hb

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

namespace Slope

private theorem lower_ratio {x o s y M : ℕ} (w : Walk x o s y)
    (high : ∀ i ≤ 2*o+s, M ≤ citer i x) :
    (2^(o+s)*M^o)*y ≤ (3*M+1)^o*x := by
  induction w with
  | done => simp
  | @even x o s y even _ ih =>
    have e : citer 1 x = x/2 := by rw [citer,show citer 0 x = x by rfl,collatz_even even]
    have r := ih (fun i hi => by rw [← e,Accelerated.citer_add];exact high _ (by omega))
    rw [← Nat.add_assoc,pow_succ']
    calc
      _ = 2*(2^(o+s)*M^o*y) := by ring
      _ ≤ 2*((3*M+1)^o*(x/2)) := Nat.mul_le_mul_left _ r
      _ = _ := by rw [mul_left_comm,show 2*(x/2)=x by omega]
  | @odd x o s y odd _ ih =>
    have e : citer 2 x = (3*x+1)/2 := by simp [citer,collatz,show x%2 ≠ 0 by omega,show (3*x+1)%2=0 by omega]
    have r := ih (fun i hi => by rw [← e,Accelerated.citer_add];exact high _ (by omega))
    have h : M ≤ x := high 0 (by omega)
    have u : 2*M*((3*x+1)/2) ≤ (3*M+1)*x := by
      rw [show 2*M*((3*x+1)/2) = M*(2*((3*x+1)/2)) by ring,show 2*((3*x+1)/2)=3*x+1 by omega]
      nlinarith
    rw [Nat.succ_add,pow_succ 2,pow_succ M,pow_succ (3*M+1)]
    calc
      _ = 2*M*(2^(o+s)*M^o*y) := by ring
      _ ≤ 2*M*((3*M+1)^o*((3*x+1)/2)) := Nat.mul_le_mul_left _ r
      _ = (3*M+1)^o*(2*M*((3*x+1)/2)) := by ring
      _ ≤ _ := by rw [mul_assoc ((3*M+1)^o) (3*M+1) x];exact Nat.mul_le_mul_left _ u

set_option exponentiation.threshold 1024 in
private theorem gap (k o : ℕ) (hk : 0 < k) (h : 317*o ≤ 200*k) :
    60001^o < 2^k * 20000^o := by
  have base : 60001^200 < 2^317*20000^200 := by decide +kernel
  apply (Nat.pow_lt_pow_iff_left (by decide : 317 ≠ 0)).mp
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul]
  apply Nat.lt_of_mul_lt_mul_right (a:=20000^(200*k-o*317))
  calc
    _ ≤ 60001^(o*317) * 60001^(200*k-o*317) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = (60001^200)^k := by rw [← pow_add,show o*317+(200*k-o*317)=200*k by omega,pow_mul]
    _ < (2^317*20000^200)^k := Nat.pow_lt_pow_left base hk.ne'
    _ = _ := by rw [mul_pow,← pow_mul,← pow_mul,mul_assoc,← pow_add,show o*317+(200*k-o*317)=200*k by omega,mul_comm k 317]

def cut (j : ℕ) := (117*j+316)/317

private theorem keep {k x : ℕ} (big : 20000 ≤ x)
    (bad : ∀ j ≤ 517*k/317, x ≤ citer j x) : Cut.live cut k x = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Cut.live,ih (fun j h => bad j (by omega)),Bool.true_and,decide_eq_true_eq]
    unfold cut
    by_contra! h
    obtain ⟨s,w,e⟩ := accel_walk (k+1) x
    have le : 2*oddCount (k+1) x+s ≤ 517*(k+1)/317 := by omega
    have u := lower_ratio w (M:=20000) (fun i hi => big.trans (bad i (hi.trans le)))
    have b := bad _ le
    rw [w.standard.1] at b
    rw [e] at u
    have g := gap (k+1) (oddCount (k+1) x) (by omega) (by omega)
    have v := Nat.mul_lt_mul_of_pos_right g (by omega : 0 < x)
    exact (not_lt.mpr ((Nat.mul_le_mul_left _ b).trans u)) v

set_option maxRecDepth 8192 in
private theorem numeric : 10^9 * (Cut.packed cut (2^318) 317 % (2^318-1) + 20000) < 28*2^317 := by
  decide +kernel

set_option maxRecDepth 4096 in
open Classical in
theorem path517 (a d : ℕ) (hd : d%2=1) :
    10^9 * ((range (2^317)).filter fun i => ∀ j ∈ range (517*317/317+1), a+d*i ≤ citer j (a+d*i)).card <
      28*2^317 := by
  have sub : ((range (2^317)).filter fun i => ∀ j ∈ range (517*317/317+1), a+d*i ≤ citer j (a+d*i)) ⊆
      ((range (2^317)).filter fun i => Cut.live cut 317 (a+d*i)) ∪ range 20000 := by
    intro i hi
    simp only [mem_filter,mem_range] at hi
    by_cases h : i < 20000
    · exact mem_union_right _ (mem_range.mpr h)
    · apply mem_union_left
      have g : i ≤ d*i := by simpa using Nat.mul_le_mul_right i (by omega : 1 ≤ d)
      exact mem_filter.mpr ⟨mem_range.mpr hi.1,keep (by omega) (fun j hj => hi.2 j (by omega))⟩
  have h := (card_le_card sub).trans (card_union_le _ _)
  rw [Cut.path_count cut (by intro j;unfold cut;omega) 317 a d (2^318) hd (by decide +kernel),card_range] at h
  exact (Nat.mul_le_mul_left _ h).trans_lt numeric
#print axioms path517

private theorem accel_high (k x M : ℕ) (all : ∀ j ≤ k, M ≤ TcIter j x) :
    2^k*M^oddCount k x * TcIter k x ≤ (3*M+1)^oddCount k x*x := by
  induction k with
  | zero => simp [TcIter,oddCount]
  | succ k ih =>
    have r := ih (fun j hj => all j (by omega))
    have h := all k (by omega)
    rw [TcIter_succ,oddCount_succ,Tc,pow_succ 2]
    split
    · simp only [add_zero]; nlinarith only [r, Nat.mul_le_mul_left (2^k*M^oddCount k x) (show 2*(TcIter k x/2) ≤ TcIter k x by omega)]
    · rw [pow_succ M,pow_succ (3*M+1)]
      have v : 2*M*((3*TcIter k x+1)/2) ≤ (3*M+1)*TcIter k x := by
        have u := Nat.mul_le_mul_left M (show 2*((3*TcIter k x+1)/2) ≤ 3*TcIter k x+1 by omega)
        nlinarith only [u,h]
      nlinarith only [Nat.mul_le_mul_left (2^k*M^oddCount k x) v,Nat.mul_le_mul_left (3*M+1) r]

private theorem gain {o k : ℕ} (h : 200*k < 317*o) (hk : k ≤ 317) : 2^k < 3^o := by
  have ratio : 53*k ≤ 84*o := by omega
  apply (Nat.pow_lt_pow_iff_left (by decide : 84 ≠ 0)).mp
  rw [← pow_mul,← pow_mul,mul_comm k 84,mul_comm o 84]
  by_cases z : k=0
  · subst k; simp; exact Nat.one_lt_pow (by omega) (by decide)
  calc
    _ = (2^84)^k := pow_mul _ _ _
    _ < (3^53)^k := Nat.pow_lt_pow_left (by decide +kernel) z
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) ratio

private theorem mult {x o s y : ℕ} (w : Walk x o s y) : 3^o*x ≤ 2^(o+s)*y := by
  induction w with
  | done => simp
  | @odd x o s y odd w ih =>
    rw [show o+1+s=o+s+1 by omega,pow_succ,pow_succ]
    have h := Nat.mul_le_mul_left (3^o) (by omega : 3*x ≤ 2*((3*x+1)/2))
    nlinarith only [ih,h]
  | @even x o s y even w ih =>
    rw [← add_assoc,pow_succ]
    have e := congrArg (fun a => 3^o*a) (show x=2*(x/2) by omega)
    nlinarith only [ih,e]

theorem exact_prefix {k x : ℕ} (hk : k ≤ 317) (big : 20000 ≤ x) :
    Cut.live cut k x = true ↔ ∀ j ≤ k, x ≤ TcIter j x := by
  induction k with
  | zero => simp [Cut.live,TcIter]
  | succ k ih =>
    rw [Cut.live,Bool.and_eq_true,decide_eq_true_eq,ih (by omega)]
    unfold cut
    obtain ⟨s,w,e⟩ := accel_walk (k+1) x
    constructor
    · rintro ⟨prev,flag⟩ j hj
      by_cases lo : j ≤ k
      · exact prev j lo
      have g := gain (o:=oddCount (k+1) x) (by omega) hk
      have m := mult w
      rw [e] at m
      have h := (Nat.mul_le_mul_right x g.le).trans m
      rw [show j=k+1 by omega]
      exact Nat.le_of_mul_le_mul_left h (by positivity)
    · intro all
      refine ⟨fun j hj => all j (by omega),?_⟩
      by_contra! h
      have u := accel_high (k+1) x 20000 (fun j hj => big.trans (all j hj))
      have g := gap (k+1) (oddCount (k+1) x) (by omega) (by omega)
      have v := Nat.mul_lt_mul_of_pos_right g (by omega : 0 < x)
      exact (not_lt.mpr ((Nat.mul_le_mul_left _ (all _ le_rfl)).trans u)) v

#print axioms exact_prefix

open Classical in
theorem exact_block (a d k B : ℕ) (big : 20000 ≤ a) (hd : d%2=1)
    (hk : k ≤ 317) (hb : 2^k+1 < B) :
    ((range (2^k)).filter fun i => ∀ j ∈ range (k+1), a+d*i ≤ TcIter j (a+d*i)).card =
      Cut.packed cut B k % (B-1) := by
  rw [← Cut.path_count cut (by intro j;unfold cut;omega) k a d B hd hb]
  congr 1
  ext i
  simp only [mem_filter,mem_range,exact_prefix hk (show 20000 ≤ a+d*i by omega),Nat.lt_succ_iff]
#print axioms exact_block

/-- First number of even steps that forces a coefficient below one. -/
private theorem existsCut (j : ℕ) : ∃ s : ℕ, 3^(j-s) < 2^j ∨ j < s :=
  ⟨j+1, Or.inr (by omega)⟩

def powerCut (j : ℕ) := Nat.find (existsCut j)

private theorem below {j s : ℕ} (h : s ≤ j) :
    s < powerCut j ↔ 2^j ≤ 3^(j-s) := by
  unfold powerCut
  constructor
  · intro lo
    exact le_of_not_gt (fun gap => Nat.find_min (existsCut j) lo (.inl gap))
  · intro e
    by_contra! le
    rcases Nat.find_spec (existsCut j) with g|g
    · have u := Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.sub_le_sub_left le j)
      omega
    · omega

private theorem cut_pos (j : ℕ) : 0 < powerCut (j+1) := by
  apply (below (Nat.zero_le _)).mpr
  rw [Nat.sub_zero]
  exact Nat.pow_le_pow_left (by decide) _

/-- Only the near misses below unit slope need a finite check. -/
def Clears (M K : ℕ) : Prop := ∀ j ≤ K, ∀ o ≤ j,
  3^o < 2^j → (3*M+1)^o < 2^j*M^o

theorem exact_any {M K k x : ℕ} (c : Clears M K) (mp : 0 < M) (big : M ≤ x) (hk : k ≤ K) :
    Cut.live powerCut k x = true ↔ ∀ j ≤ k, x ≤ TcIter j x := by
  induction k with
  | zero => simp [Cut.live,TcIter]
  | succ k ih =>
    rw [Cut.live,Bool.and_eq_true,decide_eq_true_eq,ih (by omega)]
    obtain ⟨s,w,e⟩ := accel_walk (k+1) x
    rw [below (by omega : k+1-oddCount (k+1) x ≤ k+1),
      show k+1-(k+1-oddCount (k+1) x)=oddCount (k+1) x by omega]
    constructor
    · rintro ⟨prev,g⟩ j hj
      by_cases lo : j ≤ k
      · exact prev j lo
      have m := mult w
      rw [e] at m
      rw [show j=k+1 by omega]
      exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right x g).trans m) (by positivity)
    · intro all
      refine ⟨fun j hj => all j (by omega),?_⟩
      by_contra! h
      have u := accel_high (k+1) x M (fun j hj => big.trans (all j hj))
      have g := c _ hk _ (by omega) h
      have v := Nat.mul_lt_mul_of_pos_right g (by omega : 0 < x)
      exact (not_lt.mpr ((Nat.mul_le_mul_left _ (all _ le_rfl)).trans u)) v

open Classical in
theorem count_any {M k a d B : ℕ} (c : Clears M k) (mp : 0 < M) (big : M ≤ a)
    (hd : d%2=1) (hb : 2^k+1 < B) :
    ((range (2^k)).filter fun i => ∀ j ∈ range (k+1), a+d*i ≤ TcIter j (a+d*i)).card =
      Cut.packed powerCut B k % (B-1) := by
  rw [← Cut.path_count powerCut cut_pos k a d B hd hb]
  congr 1
  ext i
  simp only [mem_filter,mem_range,exact_any c mp (show M ≤ a+d*i by omega) le_rfl,Nat.lt_succ_iff]
#print axioms count_any

open Real in
private theorem near {M j o : ℕ} (mp : 0 < M) (gap : 3^o < 2^j)
    (fail : 2^j*M^o ≤ (3*M+1)^o) :
    0 < (j:ℝ)*log 2 - o*log 3 ∧ ((j:ℝ)*log 2 - o*log 3)*(3*M) ≤ o := by
  have h := log_lt_log (by positivity) (show (3:ℝ)^o < 2^j by exact_mod_cast gap)
  rw [log_pow,log_pow] at h
  have f := log_le_log (by positivity)
    (show (2:ℝ)^j*M^o ≤ (3*(M:ℝ)+1)^o by exact_mod_cast fail)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at f
  have u := log_le_sub_one_of_pos (show 0 < (3*(M:ℝ)+1)/(3*M) by positivity)
  rw [log_div (by positivity) (by positivity),log_mul (by norm_num) (by positivity)] at u
  have v : (log (3*(M:ℝ)+1) - (log 3 + log M)) * (3*M) ≤ 1 := by
    have z := mul_le_mul_of_nonneg_right u (by positivity : (0:ℝ) ≤ 3*M)
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ (by positivity)] at z
    linarith
  refine ⟨by linarith,?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg o),
    mul_le_mul_of_nonneg_right f (by positivity : (0:ℝ) ≤ 3*M)]

open Real in
theorem polynomial (bound : LogGap14) {M k : ℕ} (big : 10^13*k^15 < 3*M) : Clears M k := by
  intro j hj o ho gap
  by_contra! fail
  have mp : 0 < M := by omega
  obtain ⟨pos,le⟩ := near mp gap fail
  have op : 0 < o := by
    by_contra! h
    rw [show o=0 by omega,Nat.cast_zero] at le
    exact (not_le.mpr (mul_pos (by simpa [show o=0 by omega] using pos) (by positivity))) le
  have r := bound o j op (by omega) (by linarith)
  have b : (10:ℝ)^13*(o:ℝ)^15 < 3*M := by
    exact_mod_cast (Nat.mul_le_mul_left (10^13) (Nat.pow_le_pow_left (ho.trans hj) 15)).trans_lt big
  rw [pow_succ (o:ℝ)] at b
  nlinarith only [b,mul_le_mul_of_nonneg_right r (by positivity : (0:ℝ) ≤ 3*M),
    mul_le_mul_of_nonneg_right le (by positivity : (0:ℝ) ≤ 10^13*(o:ℝ)^14)]
#print axioms polynomial

open Real in
theorem elementary {M k : ℕ} (big : k*2^k < 3*M) : Clears M k := by
  intro j hj o ho gap
  by_contra! fail
  have mp : 0 < M := by omega
  obtain ⟨pos,le⟩ := near mp gap fail
  have b : (o:ℝ)*2^j < 3*M := by
    exact_mod_cast (Nat.mul_le_mul (ho.trans hj) (Nat.pow_le_pow_right (by decide : 0 < 2) hj)).trans_lt big
  have g : (3:ℝ)^o + 1 ≤ 2^j := by exact_mod_cast gap
  have u := log_le_sub_one_of_pos (show (0:ℝ) < 3^o/2^j by positivity)
  rw [log_div (by positivity) (by positivity),log_pow,log_pow] at u
  have z := mul_le_mul_of_nonneg_right u (by positivity : (0:ℝ) ≤ 2^j)
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ (by positivity)] at z
  have h : 1 ≤ ((j:ℝ)*log 2 - o*log 3)*2^j := by linarith
  nlinarith only [b,mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ 3*M),
    mul_le_mul_of_nonneg_right le (by positivity : (0:ℝ) ≤ 2^j)]
#print axioms elementary

/-- Adjacent fractions p/q and u/v certify a whole range of lengths. -/
theorem farey {p q u v M K : ℕ} (hq : 0 < q) (hv : 0 < v)
    (adj : u*q = p*v+1) (span : K < q+v) (top : 2^v ≤ 3^u)
    (bot : (3*M+1)^p < 2^q*M^p) : Clears M K := by
  intro j hj o ho g
  have jp : 0 < j := by
    by_contra! h
    simp [show j=0 by omega,show o=0 by omega] at g
  have lt : v*o < u*j := by
    by_contra! e
    have a := Nat.pow_lt_pow_left g hv.ne'
    rw [← pow_mul,← pow_mul,mul_comm o v,mul_comm j v] at a
    have b := Nat.pow_le_pow_left top j
    rw [← pow_mul,← pow_mul] at b
    exact (not_lt.mpr (b.trans (Nat.pow_le_pow_right (by decide) e))) a
  have h : q*o ≤ p*j := by
    by_contra! e
    have z : q*(u*j)+v*(q*o) = j+q*(v*o)+v*(p*j) := by
      calc
        _ = (u*q)*j+v*(q*o) := by ring
        _ = _ := by rw [adj];ring
    have a := Nat.mul_le_mul_left q lt
    have b := Nat.mul_le_mul_left v e
    rw [Nat.mul_succ] at a b
    omega
  apply (Nat.pow_lt_pow_iff_left hq.ne').mp
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul]
  apply Nat.lt_of_mul_lt_mul_right (a:=M^(p*j-o*q))
  calc
    _ ≤ (3*M+1)^(o*q)*(3*M+1)^(p*j-o*q) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = ((3*M+1)^p)^j := by rw [← pow_add,show o*q+(p*j-o*q)=p*j by rw [mul_comm o q];omega,pow_mul]
    _ < (2^q*M^p)^j := Nat.pow_lt_pow_left bot jp.ne'
    _ = _ := by rw [mul_pow,← pow_mul,← pow_mul,mul_assoc,← pow_add,show o*q+(p*j-o*q)=p*j by rw [mul_comm o q];omega,mul_comm j q]

set_option exponentiation.threshold 6000 in
theorem clear5754 : Clears 1166400 5754 := by
  apply farey (p:=2966) (q:=4701) (u:=665) (v:=1054) <;> decide +kernel

set_option exponentiation.threshold 6000 in
theorem tight5754 : ¬ Clears 1166399 5754 := by
  intro h
  exact (show ¬ ((3*1166399+1)^2966 < 2^4701*1166399^2966) by decide +kernel)
    (h 4701 (by decide) 2966 (by decide) (by decide +kernel))
#print axioms clear5754
#print axioms tight5754

open Classical in
/-- Unconditional exact count for every finite length, above an explicit threshold. -/
theorem all_lengths (k a d B : ℕ) (big : k*2^k < 3*a) (hd : d%2=1) (hb : 2^k+1 < B) :
    ((range (2^k)).filter fun i => ∀ j ∈ range (k+1), a+d*i ≤ TcIter j (a+d*i)).card =
      Cut.packed powerCut B k % (B-1) := by
  exact count_any (elementary big) (by omega) le_rfl hd hb

theorem exact5754 {k x : ℕ} (hk : k ≤ 5754) (big : 1166400 ≤ x) :
    Cut.live powerCut k x = true ↔ ∀ j ≤ k, x ≤ TcIter j x :=
  exact_any clear5754 (by decide) big hk
#print axioms all_lengths
#print axioms exact5754


private def scanDrop (x : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | n+1, y, p, q =>
    let z := Tc y
    let a := if y%2=0 then p else 3*p
    if a < 2*q then decide (z < x) else scanDrop x n z a (2*q)

private def verify (x : ℕ) := scanDrop x 224 x 1 1

private def scanBatch (a : ℕ) : ℕ → Bool
  | 0 => verify a
  | k+1 => scanBatch a k && verify (a+k+1)

private def scanBlocks (a : ℕ) : ℕ → Bool
  | 0 => scanBatch a 1023
  | k+1 => scanBlocks a k && scanBatch (a+1024*(k+1)) 1023

private theorem scanBatch_ok {a n x : ℕ} (h : scanBatch a n = true) (lo : a ≤ x) (hi : x ≤ a+n) : verify x = true := by
  induction n with
  | zero => rw [show x=a by omega];exact h
  | succ n ih =>
    rw [scanBatch,Bool.and_eq_true] at h
    by_cases e : x=a+n+1
    · rw [e];exact h.2
    exact ih h.1 (by omega)

private theorem scanBlocks_ok {a n x : ℕ} (h : scanBlocks a n = true) (lo : a ≤ x)
    (hi : x < a+1024*(n+1)) : verify x = true := by
  induction n with
  | zero => exact scanBatch_ok (a:=a) (n:=1023) h lo (by omega)
  | succ n ih =>
    rw [scanBlocks,Bool.and_eq_true] at h
    by_cases e : x < a+1024*(n+1)
    · exact ih h.1 e
    exact scanBatch_ok h.2 (by omega) (by omega)

private theorem scan_ok {x k : ℕ} (n i : ℕ)
    (h : scanDrop x n (TcIter i x) (3^oddCount i x) (2^i) = true)
    (all : ∀ j ≤ k, x ≤ TcIter j x) :
    ∀ j, i < j → j ≤ k → 2^j ≤ 3^oddCount j x := by
  induction n generalizing i with
  | zero => simp [scanDrop] at h
  | succ n ih =>
    have e : 3^oddCount (i+1) x = if TcIter i x%2=0 then 3^oddCount i x else 3*3^oddCount i x := by
      rw [oddCount_succ];split <;> simp [pow_succ']
    rw [scanDrop] at h
    rw [← e,← pow_succ',← TcIter_succ] at h
    intro j lo hi
    split at h
    · have r := all (i+1) (by omega)
      exact False.elim ((not_lt.mpr r) (of_decide_eq_true h))
    · next ge =>
      by_cases eq : j=i+1
      · rw [eq];omega
      exact ih (i+1) h j (by omega) hi

private theorem via_scan {k x : ℕ} (ok : verify x = true) :
    Cut.live powerCut k x = true ↔ ∀ j ≤ k, x ≤ TcIter j x := by
  induction k with
  | zero => simp [Cut.live,TcIter]
  | succ k ih =>
    rw [Cut.live,Bool.and_eq_true,decide_eq_true_eq,ih]
    obtain ⟨s,w,e⟩ := accel_walk (k+1) x
    rw [below (by omega : k+1-oddCount (k+1) x ≤ k+1),
      show k+1-(k+1-oddCount (k+1) x)=oddCount (k+1) x by omega]
    constructor
    · rintro ⟨prev,g⟩ j hj
      by_cases lo : j ≤ k
      · exact prev j lo
      have m := mult w
      rw [e] at m
      rw [show j=k+1 by omega]
      exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right x g).trans m) (by positivity)
    · intro all
      exact ⟨fun j hj => all j (by omega),scan_ok 224 0 ok all _ (by omega) le_rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem smallScan : scanBlocks 2 12 = true := by decide +kernel

private theorem clear400 : Clears 12825 400 := by
  apply farey (p:=200) (q:=317) (u:=53) (v:=84) <;> decide +kernel

theorem unconditional400 {k x : ℕ} (hk : k ≤ 400) (big : 1 < x) :
    Cut.live powerCut k x = true ↔ ∀ j ≤ k, x ≤ TcIter j x := by
  by_cases h : 12825 ≤ x
  · exact exact_any clear400 (by decide) h hk
  exact via_scan (scanBlocks_ok smallScan big (by omega))
#print axioms unconditional400


private def halt (x : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | n+1, y => let z := Tc y; decide (z < x) || halt x n z

private def row (x y d : ℕ) : ℕ → Bool
  | 0 => halt x 210 y
  | k+1 => row x y d k && halt (x+16384*(k+1)) 210 (y+d*(k+1))

private def test (x : ℕ) := halt x 14 x || row x (TcIter 14 x) (3^oddCount 14 x) 71
private def batch (a : ℕ) : ℕ → Bool
  | 0 => test a
  | k+1 => batch a k && test (a+k+1)

private def blocks (a : ℕ) : ℕ → Bool
  | 0 => batch a 1023
  | k+1 => blocks a k && batch (a+1024*(k+1)) 1023

private theorem batch_ok {a n x : ℕ} (h : batch a n = true) (lo : a ≤ x) (hi : x ≤ a+n) : test x = true := by
  induction n with
  | zero => rw [show x=a by omega];exact h
  | succ n ih =>
    rw [batch,Bool.and_eq_true] at h
    by_cases e : x=a+n+1
    · rw [e];exact h.2
    exact ih h.1 (by omega)

private theorem blocks_ok {a n x : ℕ} (h : blocks a n = true) (lo : a ≤ x)
    (hi : x < a+1024*(n+1)) : test x = true := by
  induction n with
  | zero => exact batch_ok (a:=a) (n:=1023) h lo (by omega)
  | succ n ih =>
    rw [blocks,Bool.and_eq_true] at h
    by_cases e : x < a+1024*(n+1)
    · exact ih h.1 e
    exact batch_ok h.2 (by omega) (by omega)

private theorem halt_ok {x y n i : ℕ} (e : TcIter i x = y) (h : halt x n y = true) :
    ∃ j ≤ i+n, TcIter j x < x := by
  induction n generalizing y i with
  | zero => simp [halt] at h
  | succ n ih =>
    rw [halt] at h
    have a : TcIter (i+1) x = Tc y := by rw [TcIter_succ,e]
    rcases Bool.or_eq_true_iff.mp h with l|r
    · exact ⟨i+1,by omega,by rw [a]; exact of_decide_eq_true l⟩
    obtain ⟨j,u,v⟩ := ih a r
    exact ⟨j,by omega,v⟩

private theorem row_ok {x y d n i : ℕ} (h : row x y d n = true) (hi : i ≤ n) :
    halt (x+16384*i) 210 (y+d*i) = true := by
  induction n with
  | zero => simpa [row,show i=0 by omega] using h
  | succ n ih =>
    rw [row,Bool.and_eq_true] at h
    by_cases e : i=n+1
    · rw [e];exact h.2
    exact ih h.1 (by omega)

private theorem smallRange (certificate : blocks 2 15 = true) {x : ℕ}
    (lo : 1 < x) (hi : x < 1166400) : ∃ j ≤ 224, TcIter j x < x := by
  let r := (x-2)%16384+2
  let i := (x-2)/16384
  have e : x=r+16384*i := by unfold r i;omega
  have l : 1 < r := by unfold r;omega
  have u : r ≤ 16385 := by unfold r;omega
  have h := blocks_ok certificate l (by omega : r < 2+1024*(15+1))
  rw [test,Bool.or_eq_true] at h
  rcases h with fast|rest
  · obtain ⟨j,hj,d⟩ := halt_ok (i:=0) rfl fast
    have a := (unconditional400 (by omega : j ≤ 400) l).mp
    have no : Cut.live powerCut j r ≠ true := fun g => (not_le.mpr d) (a g j le_rfl)
    have b : 2^j ∣ 16384 := Nat.pow_dvd_pow 2 (by omega : j ≤ 14)
    obtain ⟨m,hm⟩ := b
    have z : Cut.live powerCut j x ≠ true := by
      rw [e,hm,mul_assoc,Cut.invariantLive];exact no
    have f := mt (unconditional400 (by omega : j ≤ 400) lo).mpr z
    push Not at f
    obtain ⟨t,ht,q⟩ := f
    exact ⟨t,by omega,q⟩
  · have b := row_ok rest (by omega : i ≤ 71)
    have z := (shift 14 r i).2
    rw [e]
    exact halt_ok z b

private theorem byCertificate (certificate : blocks 2 15 = true) {k x : ℕ}
    (hk : k ≤ 5754) (big : 1 < x) :
    Cut.live powerCut k x = true ↔ ∀ j ≤ k, x ≤ TcIter j x := by
  by_cases short : k ≤ 400
  · exact unconditional400 short big
  by_cases h : 1166400 ≤ x
  · exact exact5754 hk h
  obtain ⟨j,hj,d⟩ := smallRange certificate big (by omega)
  have no : Cut.live powerCut j x ≠ true := fun g => (not_le.mpr d)
    ((unconditional400 (by omega : j ≤ 400) big).mp g j le_rfl)
  have mono : ∀ i ≥ j, Cut.live powerCut i x ≠ true := by
    intro i h
    induction i,h using Nat.le_induction with
    | base => exact no
    | succ i _ ih => rw [Cut.live];exact fun h => ih (Bool.and_eq_true_iff.mp h).1
  exact iff_of_false (mono _ (by omega)) (fun h => (not_le.mpr d) (h j (by omega)))

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem fullScan : blocks 2 15 = true := by decide +kernel

/-- All starts except 0 and 1, without a height qualification. -/
theorem unconditional5754 {k x : ℕ} (hk : k ≤ 5754) (big : 1 < x) :
    Cut.live powerCut k x = true ↔ ∀ j ≤ k, x ≤ TcIter j x :=
  byCertificate fullScan hk big

open Classical in
theorem full_count {k a d B : ℕ} (hk : k ≤ 5754) (big : 1 < a)
    (hd : d%2=1) (hb : 2^k+1 < B) :
    ((range (2^k)).filter fun i => ∀ j ∈ range (k+1), a+d*i ≤ TcIter j (a+d*i)).card =
      Cut.packed powerCut B k % (B-1) := by
  rw [← Cut.path_count powerCut cut_pos k a d B hd hb]
  congr 1
  ext i
  simp only [mem_filter,mem_range,unconditional5754 hk (show 1 < a+d*i by omega),Nat.lt_succ_iff]
#print axioms unconditional5754
#print axioms full_count

/-- The first strict decrease and the first multiplier below one agree
    through the certified horizon. -/
theorem stopping5754 {k x : ℕ} (hk : k ≤ 5754) (big : 1 < x) :
    (∀ j ≤ k, x ≤ TcIter j x) ↔ ∀ j ≤ k, 2^j ≤ 3^oddCount j x := by
  rw [← unconditional5754 hk big]
  clear hk big
  induction k with
  | zero => simp [Cut.live,oddCount]
  | succ k ih =>
    obtain ⟨s,w,e⟩ := accel_walk (k+1) x
    rw [Cut.live,Bool.and_eq_true,decide_eq_true_eq,ih,
      below (by omega : k+1-oddCount (k+1) x ≤ k+1),
      show k+1-(k+1-oddCount (k+1) x)=oddCount (k+1) x by omega]
    constructor
    · rintro ⟨prev,last⟩ j hj
      by_cases h : j=k+1
      · rw [h];exact last
      exact prev j (by omega)
    · intro h
      exact ⟨fun j hj => h j (by omega),h _ le_rfl⟩
#print axioms stopping5754

/-- No strict drop through the k-th accelerated step. -/
def Holds (k x : ℕ) : Prop := ∀ j ≤ k, x ≤ TcIter j x

/-- Within a fixed binary class, survival is an initial segment. -/
theorem initial {k x u v : ℕ} (le : u ≤ v) (h : Holds k (x+2^k*v)) :
    Holds k (x+2^k*u) := by
  intro j hj
  obtain ⟨m,hm⟩ := Nat.pow_dvd_pow 2 hj
  have r := h j hj
  rw [hm,mul_assoc,(shift j x (m*v)).2] at r
  rw [hm,mul_assoc,(shift j x (m*u)).2]
  by_cases strong : 2^j ≤ 3^oddCount j x
  · obtain ⟨s,w,eq⟩ := accel_walk j x
    have mlt := mult w
    rw [eq] at mlt
    have e := Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right x strong).trans mlt)
      (by positivity : 0 < 2^j)
    exact Nat.add_le_add e (Nat.mul_le_mul_right _ strong)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [mul_add,mul_add,mul_add] at r
  have := Nat.mul_le_mul_right (m*d) (le_of_not_ge strong)
  omega

theorem live_holds {k x : ℕ} (l : Cut.live powerCut k x = true) : Holds k x := by
  let y := x+2^k*(k+1)
  have high : k*2^k < 3*y := by
    unfold y
    rw [mul_comm (2^k),Nat.succ_mul k]
    have : 0 < 2^k := by positivity
    omega
  have hy := (exact_any (elementary high) (by omega) le_rfl le_rfl).mp
    ((Cut.invariantLive powerCut k x (k+1)).trans l)
  simpa using initial (k:=k) (x:=x) (v:=k+1) (u:=0) (by omega) hy

/-- Above this offset all survivors are already accounted for by the coefficient test. -/
theorem stable {k x u : ℕ} (p : 0 < x) (height : k ≤ 3*u) :
    Holds k (x+2^k*u) ↔ Cut.live powerCut k x = true := by
  have big : k*2^k < 3*(x+2^k*u) := by
    have := Nat.mul_le_mul_right (2^k) height
    rw [mul_add,mul_left_comm 3,mul_comm (2^k)]
    omega
  rw [← Cut.invariantLive powerCut k x u]
  exact (exact_any (elementary big) (by omega) le_rfl le_rfl).symm

open Classical in
noncomputable def extra (k x : ℕ) : ℕ :=
  ((range ((k+2)/3)).filter fun u => Holds k (x+2^k*u) ∧ Cut.live powerCut k x = false).card

open Classical in
theorem classify {k x : ℕ} (p : 0 < x) (u : ℕ) :
    Holds k (x+2^k*u) ↔ Cut.live powerCut k x = true ∨ u < extra k x := by
  by_cases l : Cut.live powerCut k x = true
  · exact iff_of_true (live_holds ((Cut.invariantLive powerCut k x u).trans l)) (Or.inl l)
  rw [or_iff_right l]
  have e : Cut.live powerCut k x = false := Bool.eq_false_iff.mpr l
  unfold extra
  constructor
  · intro h
    have small : 3*u < k := by
      by_contra! b
      exact l ((stable p b).mp h)
    apply lt_of_lt_of_le (show u < (range (u+1)).card by simp)
    apply card_le_card
    intro i hi
    have := mem_range.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),initial (by omega : i ≤ u) h,e⟩
  · intro h
    by_contra bad
    apply (not_le.mpr h)
    rw [← card_range u]
    apply card_le_card
    intro i hi
    obtain ⟨_,surv,_⟩ := mem_filter.mp hi
    apply mem_range.mpr
    by_contra! le
    exact bad (initial le surv)
#print axioms classify

private theorem growth {k : ℕ} (hk : 151 ≤ k) : 10^13*k^15 < 3*2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide +kernel
  | succ k hk ih =>
    have le : 151*(k+1) ≤ 152*k := by omega
    have step : (k+1)^15 ≤ 2*k^15 := by
      have r := Nat.pow_le_pow_left le 15
      rw [mul_pow,mul_pow] at r
      have q := Nat.mul_le_mul_right (k^15) (by decide +kernel : 152^15 ≤ 151^15*2)
      rw [mul_assoc] at q
      exact Nat.le_of_mul_le_mul_left (r.trans q) (by positivity)
    calc
      _ ≤ 10^13*(2*k^15) := Nat.mul_le_mul_left _ step
      _ = (10^13*k^15)*2 := by ring
      _ < _ := by rw [pow_succ 2,← mul_assoc];exact Nat.mul_lt_mul_of_pos_right ih (by decide)

/-- With LogGap14, only the first representative can need correction. -/
theorem single (bound : OrbitMass.LogGap14) {k x u : ℕ} (p : 0 < x) (hu : 0 < u) :
    Holds k (x+2^k*u) ↔ Cut.live powerCut k x = true := by
  rw [← Cut.invariantLive powerCut k x u]
  have one : 2^k ≤ 2^k*u := by simpa using Nat.mul_le_mul_left (2^k) hu
  have pos : 0 < 2^k := by positivity
  by_cases low : k ≤ 5754
  · exact (unconditional5754 low (by omega)).symm
  have h := growth (by omega : 151 ≤ k)
  exact (exact_any (polynomial bound (M:=x+2^k*u) (by omega : 10^13*k^15 < 3*(x+2^k*u)))
    (by omega) le_rfl le_rfl).symm

/-- The possible failure of exactness is confined to a single complete block. -/
theorem unique_extra (bound : OrbitMass.LogGap14) {k x : ℕ} (p : 0 < x) : extra k x ≤ 1 := by
  by_contra! h
  have r := (classify p 1).mpr (Or.inr h)
  have l := (single bound p (by decide : 0 < 1)).mp r
  simp [extra,l] at h
#print axioms unique_extra

open Classical in
theorem corrected_count {k a d B : ℕ} (p : 0 < a) (hd : d%2=1) (hb : 2^k+1 < B) (u : ℕ) :
    ((range (2^k)).filter fun i => Holds k (a+d*(i+2^k*u))).card =
      Cut.packed powerCut B k % (B-1) +
      ((range (2^k)).filter fun i => d*u < extra k (a+d*i)).card := by
  rw [← Cut.path_count powerCut cut_pos k a d B hd hb]
  have card (P : ℕ → Prop) [DecidablePred P] :
      ((range (2^k)).filter P).card = ∑ i ∈ range (2^k), if P i then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
  rw [card,card,card,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [show a+d*(i+2^k*u)=a+d*i+2^k*(d*u) by ring]
  have eq := classify (k:=k) (by omega : 0 < a+d*i) (d*u)
  by_cases l : Cut.live powerCut k (a+d*i) = true
  · have e : extra k (a+d*i) = 0 := by simp [extra,l]
    simp [eq,l,e]
  · simp [eq,l]
#print axioms corrected_count

theorem zero_short {k x : ℕ} (p : 1 < x) (h : k ≤ 5754) : extra k x = 0 := by
  by_contra! bad
  have r := (classify (by omega : 0 < x) 0).mpr (Or.inr (by omega : 0 < extra k x))
  simp only [mul_zero,add_zero] at r
  have l := (unconditional5754 h p).mpr r
  simp [extra,l] at bad

theorem genuine_boundary (k : ℕ) (h : 2 ≤ k) : 0 < extra k 1 := by
  have no : Cut.live powerCut k 1 ≠ true := by
    have e : Cut.live powerCut 2 1 ≠ true := by
      intro g
      rw [Cut.live,Bool.and_eq_true,decide_eq_true_eq] at g
      have le : powerCut 2 ≤ 1 := by
        unfold powerCut
        apply Nat.find_min'
        decide
      have f : 2 - oddCount 2 1 < powerCut 2 := g.2
      have u : oddCount 2 1 = 1 := by decide
      omega
    induction k,h using Nat.le_induction with
    | base => exact e
    | succ i _ ih => rw [Cut.live];exact fun g => ih (Bool.and_eq_true_iff.mp g).1
  have a : Holds k (1+2^k*0) := by
    simp only [mul_zero,add_zero]
    intro j hj
    clear hj
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [TcIter_succ,Tc]
      split <;> omega
  exact ((classify (by decide : 0 < 1) 0).mp a).resolve_left no
#print axioms zero_short
theorem one_extra (k : ℕ) (h : 2 ≤ k) : extra k 1 = 1 := by
  have pos := genuine_boundary k h
  by_contra! ne
  have a := (classify (by decide : 0 < 1) 1).mpr (Or.inr (by omega : 1 < extra k 1))
  have b := a 2 h
  have p : 0 < 2^(k-2) := by positivity
  have eq : 2^k = 4*2^(k-2) := by
    rw [show (4:ℕ) = 2^2 by decide,← pow_add,show 2+(k-2)=k by omega]
  rw [eq,mul_one] at b
  norm_num [TcIter,Tc,show (1+4*2^(k-2))%2 ≠ 0 by omega] at b
  split_ifs at b <;> omega
#print axioms one_extra

end Slope
end OrbitMass.MultiExit

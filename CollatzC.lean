import CollatzIterate

/-! # c 的算法：cOf 递归定义 -/

namespace CollatzC

open CollatzIterate

/-- c 的递归定义。 -/
def cOf : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n =>
      if n % 2 = 0 then 2 * cOf k (n / 2)
      else cOf k (3 * n + 1) + 3 ^ countOdd k (3 * n + 1)

/-- 卡点 3（我上一轮用 calc 证的版本）。 -/
theorem two_mul_three_pow_half (c n : Nat) (hd : n / 2 * 2 = n) :
    2 * (3 ^ c * (n / 2)) = 3 ^ c * n := by
  calc 2 * (3 ^ c * (n / 2))
      = 3 ^ c * (n / 2) * 2 := by ac_rfl
    _ = 3 ^ c * ((n / 2) * 2) := by ac_rfl
    _ = 3 ^ c * n := by rw [hd]

/-- 卡点 2 辅助：3^c * (3n+1) 的展开形状。 -/
theorem three_pow_mul_succ (c n : Nat) :
    3 ^ c * (3 * n + 1) = 3 * (3 ^ c * n) + 3 ^ c := by
  rw [Nat.mul_add, Nat.mul_one]
  have : 3 ^ c * (3 * n) = 3 * (3 ^ c * n) := by ac_rfl
  rw [this]

theorem iterate_cOf (n : Nat) : ∀ k,
    2 ^ countEven k n * citer k n = 3 ^ countOdd k n * n + cOf k n
  | 0 => by simp [countEven, countOdd, citer, cOf]
  | k + 1 => by
      rw [show citer (k + 1) n = citer k (collatz n) from citer_comm k n ▸ rfl]
      rw [show cOf (k + 1) n
            = (if n % 2 = 0 then 2 * cOf k (n / 2)
               else cOf k (3 * n + 1) + 3 ^ countOdd k (3 * n + 1)) from rfl]
      by_cases hmod : n % 2 = 0
      · rw [ite_eq_left hmod, collatz_even hmod]
        rw [show countEven (k + 1) n = 1 + countEven k (n / 2) from by
              simp [countEven, hmod, collatz_even hmod]]
        rw [show countOdd (k + 1) n = countOdd k (n / 2) from by
              simp [countOdd, hmod, collatz_even hmod]]
        rw [Nat.pow_add, show (2:Nat) ^ 1 = 2 from by decide]
        have ih := iterate_cOf (n / 2) k
        have hd : n / 2 * 2 = n := Nat.div_mul_cancel (Nat.dvd_iff_mod_eq_zero.mpr hmod)
        rw [Nat.mul_assoc, ih, Nat.mul_add, two_mul_three_pow_half _ _ hd]
      · have hmod1 : n % 2 = 1 := by omega
        rw [ite_eq_right hmod, collatz_odd hmod1]
        rw [show countEven (k + 1) n = countEven k (3 * n + 1) from by
              simp [countEven, hmod, collatz_odd hmod1]]
        rw [show countOdd (k + 1) n = 1 + countOdd k (3 * n + 1) from by
              simp [countOdd, hmod, collatz_odd hmod1]]
        rw [Nat.pow_add, show (3:Nat) ^ 1 = 3 from by decide]
        have ih := iterate_cOf (3 * n + 1) k
        rw [ih]
        -- 两边只差乘法顺序
        have hcomm : (3:Nat) * 3 ^ countOdd k (3*n+1) * n
                   = 3 ^ countOdd k (3*n+1) * (3 * n) := by ac_rfl
        have hexp : (3:Nat) ^ countOdd k (3*n+1) * (3*n+1)
                  = 3 ^ countOdd k (3*n+1) * (3 * n) + 3 ^ countOdd k (3*n+1) := by
          rw [Nat.mul_add, Nat.mul_one]
        rw [hcomm, hexp]
        omega



/-!
## 第四环：环 <=> 具体方程

用 countEven / countOdd / cOf 写出的双向判据。

**反向需要 2^ce > 3^co 前提**：若 `2^ce < 3^co` 则 `2^ce - 3^co = 0`，
方变成 `0 = c`，而 `iterate_cOf` 给 `2^ce * citer = 3^co * n`，那只推 `citer < n`，不推 `citer = n`。
所以必须加 hgt。而第三环说「环 => 存在 2^a > 3^b」，正向时 hgt 可从环得到。
-/

/-- A positive returning orbit of nonzero length has a positive actual count denominator. -/
theorem cycle_count_pow_gt (n p : Nat) (hn : 0 < n) (hp : 0 < p)
    (h : citer p n = n) : 3 ^ countOdd p n < 2 ^ countEven p n := by
  have key := iterate_cOf n p
  rw [h] at key
  rcases Nat.lt_or_ge (3 ^ countOdd p n) (2 ^ countEven p n) with hlt | hge
  · exact hlt
  · exfalso
    have hle := Nat.mul_le_mul_right n hge
    have heq : 2 ^ countEven p n * n = 3 ^ countOdd p n * n := by omega
    have heqpow := Nat.eq_of_mul_eq_mul_right hn heq
    have hz := two_pow_ne_three_pow heqpow
    have hsum := count_add n p
    omega

#print axioms CollatzC.cycle_count_pow_gt

theorem cycle_iff_cOf (n p : Nat)
    (hgt : 3 ^ countOdd p n < 2 ^ countEven p n) :
    citer p n = n ↔ (2 ^ countEven p n - 3 ^ countOdd p n) * n = cOf p n := by
  have key := iterate_cOf n p
  constructor
  · intro h
    rw [h] at key
    -- key : 2^ce * n = 3^co * n + c
    rw [Nat.sub_mul]
    have hmn : 3 ^ countOdd p n * n <= 2 ^ countEven p n * n :=
      Nat.mul_le_mul_right n (Nat.le_of_lt hgt)
    omega
  · intro h
    -- h : (2^ce - 3^co) * n = c
    rw [Nat.sub_mul] at h
    have hpos : 0 < 2 ^ countEven p n := Nat.two_pow_pos _
    have h3 : 3 ^ countOdd p n * n <= 2 ^ countEven p n * n :=
      Nat.mul_le_mul_right n (Nat.le_of_lt hgt)
    have heq : 2 ^ countEven p n * citer p n = 2 ^ countEven p n * n := by omega
    exact Nat.eq_of_mul_eq_mul_left hpos heq

/- ===== cOf 只依赖奇偶模式 ===== -/

/- ===== cOf 只依赖奇偶模式 ===== -/

/-- cOf 的一步：走的就是 collatz，与 pattern 同构。 -/
theorem cOf_succ (k n : Nat) :
    cOf (k + 1) n
      = (if n % 2 = 0 then 2 * cOf k (collatz n)
         else cOf k (collatz n) + 3 ^ countOdd k (collatz n)) := by
  by_cases h : n % 2 = 0
  · rw [collatz_even h]
    simp only [cOf, h, ite_true]
  · have h1 : n % 2 = 1 := by omega
    rw [collatz_odd h1]
    simp only [cOf, h, ite_false]

/-- 模式的头一步（定义即此）。 -/
theorem pattern_succ (k n : Nat) :
    pattern (k + 1) n = (n % 2 == 0) :: pattern k (collatz n) := rfl

/-- 同模式 ⟹ 同奇偶（关键：把 Bool 等式转成 Nat 等式）。 -/
theorem pattern_par {k n m : Nat} (h : pattern (k + 1) n = pattern (k + 1) m) :
    n % 2 = m % 2 := by
  have h' : ((n % 2 == 0) :: pattern k (collatz n))
          = ((m % 2 == 0) :: pattern k (collatz m)) := h
  have hhd : (n % 2 == 0) = (m % 2 == 0) := (List.cons.inj h').1
  have hn : n % 2 < 2 := Nat.mod_lt _ (by omega)
  have hm : m % 2 < 2 := Nat.mod_lt _ (by omega)
  by_cases h1 : n % 2 = 0
  · have hh : (n % 2 == 0) = true := by simp [h1]
    rw [hh] at hhd
    have h2 : m % 2 = 0 := by simpa using hhd
    omega
  · have hh : (n % 2 == 0) = false := by simp [h1]
    rw [hh] at hhd
    have h2 : (m % 2 == 0) = false := hhd.symm
    have h2' : m % 2 ≠ 0 := by
      intro hc
      rw [show (m % 2 == 0) = true from by simp [hc]] at h2
      exact Bool.noConfusion h2
    omega

/-- 同模式 ⟹ 同 tail。 -/
theorem pattern_tail {k n m : Nat} (h : pattern (k + 1) n = pattern (k + 1) m) :
    pattern k (collatz n) = pattern k (collatz m) := by
  have h' : ((n % 2 == 0) :: pattern k (collatz n))
          = ((m % 2 == 0) :: pattern k (collatz m)) := h
  exact (List.cons.inj h').2

/-- **奇数步数只依赖模式**。 -/
theorem countOdd_pattern : ∀ (k : Nat) {n m : Nat},
    pattern k n = pattern k m → countOdd k n = countOdd k m
  | 0, n, m, _ => rfl
  | k + 1, n, m, h => by
    have hpar := pattern_par h
    have htl := pattern_tail h
    show (if n % 2 = 0 then 0 else 1) + countOdd k (collatz n)
       = (if m % 2 = 0 then 0 else 1) + countOdd k (collatz m)
    rw [hpar, countOdd_pattern k htl]

/-- **主定理：同一个模式给同一个 c。** -/
theorem cOf_pattern : ∀ (k : Nat) {n m : Nat},
    pattern k n = pattern k m → cOf k n = cOf k m
  | 0, n, m, _ => rfl
  | k + 1, n, m, h => by
    have hpar := pattern_par h
    have htl := pattern_tail h
    have hc : cOf k (collatz n) = cOf k (collatz m) := cOf_pattern k htl
    have ho : countOdd k (collatz n) = countOdd k (collatz m) := countOdd_pattern k htl
    rw [cOf_succ, cOf_succ, hpar, hc, ho]

#guard (List.range 30).all (fun k =>
  (List.range 30).all (fun n =>
    (List.range 30).all (fun m =>
      (pattern k n == pattern k m) → (cOf k n == cOf k m))))
#print axioms CollatzC.countOdd_pattern
#print axioms CollatzC.cOf_pattern
#print axioms CollatzC.cOf_pattern

/- ===== ① cOf 的显式求和：c 只由模式的一个 fold 给出 ===== -/

/-- 模式的 fold：偶步（true）把已有系数乘 2，奇步（false）加 3^(后面的奇数步数)。

    对应经典式  c = Σ_{i: ε_i=奇} 3^(#{j>i: ε_j=奇}) · 2^(#{j<i: ε_j=偶}) -/
def cSum : List Bool → Nat
  | [] => 0
  | b :: l =>
      if b then 2 * cSum l
      else 3 ^ (l.countP (fun x => !x)) + cSum l

/-- 奇数步数 = 模式里 false 的个数。 -/
theorem countOdd_eq_countP : ∀ (k : Nat) (n : Nat),
    countOdd k n = (pattern k n).countP (fun x => !x)
  | 0, n => rfl
  | k + 1, n => by
    have htl := countOdd_eq_countP k (collatz n)
    have hp : pattern (k + 1) n = (n % 2 == 0) :: pattern k (collatz n) := rfl
    show (if n % 2 = 0 then 0 else 1) + countOdd k (collatz n)
       = ((n % 2 == 0) :: pattern k (collatz n)).countP (fun x => !x)
    rw [List.countP_cons, htl]
    by_cases h : n % 2 = 0
    · have hb : (n % 2 == 0) = true := by simp [h]
      simp [h]
    · have hb : (n % 2 == 0) = false := by simp [h]
      simp only [h, hb, ite_false, Bool.not_false, ite_true]
      omega

/-- **①：cOf 就是模式的 cSum。** -/
theorem cOf_eq_cSum : ∀ (k : Nat) (n : Nat), cOf k n = cSum (pattern k n)
  | 0, n => rfl
  | k + 1, n => by
    have hc := cOf_succ k n
    have hp : pattern (k + 1) n = (n % 2 == 0) :: pattern k (collatz n) := rfl
    rw [hc, hp, cSum, countOdd_eq_countP k (collatz n), cOf_eq_cSum k (collatz n)]
    by_cases h : n % 2 = 0
    · simp [h]
    · have : (n % 2 == 0) = false := by simp [h]
      simp [h, this, Nat.add_comm]

/-- **`cSum = 0` ⟹ 模式全偶**（cSum 的奇步支加 `3^(…) ≥ 1`，所以为 0 只能是全 true）。 -/
theorem cSum_zero (l : List Bool) (h : cSum l = 0) : l.countP (fun x => !x) = 0 := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    cases b with
    | true =>
      have h' : 2 * cSum t = 0 := h
      have ht : cSum t = 0 := by omega
      rw [List.countP_cons, ih ht]
      simp
    | false =>
      have h' : 3 ^ t.countP (fun x => !x) + cSum t = 0 := h
      have hp : 1 ≤ 3 ^ t.countP (fun x => !x) := Nat.one_le_pow (t.countP (fun x => !x)) 3 (by omega : 0 < 3)
      omega

/-- **`cOf = 0` ⟹ 奇步数为 0**（环支 k ≥ 6 里 `2^ce ≤ 3^co` 那支要用）。 -/
theorem cOf_zero (k n : Nat) (h : cOf k n = 0) : countOdd k n = 0 := by
  rw [cOf_eq_cSum] at h
  rw [countOdd_eq_countP]
  exact cSum_zero _ h
#guard (List.range 9).all (fun k =>
  (List.range 60).all (fun n => cOf k (n + 1) == cSum (pattern k (n + 1))))
#print axioms CollatzC.countOdd_eq_countP
#print axioms CollatzC.cOf_eq_cSum

/-- 偶数步数 = 模式里 true 的个数。 -/
theorem countEven_eq_countP : ∀ (k : Nat) (n : Nat),
    countEven k n = (pattern k n).countP (fun x => x)
  | 0, n => rfl
  | k + 1, n => by
    have htl := countEven_eq_countP k (collatz n)
    show (if n % 2 = 0 then 1 else 0) + countEven k (collatz n)
       = ((n % 2 == 0) :: pattern k (collatz n)).countP (fun x => x)
    rw [List.countP_cons, htl]
    by_cases h : n % 2 = 0
    · have hb : (n % 2 == 0) = true := by simp [h]
      simp [h]
      omega
    · have hb : (n % 2 == 0) = false := by simp [h]
      simp only [h, hb, ite_false, Bool.false_eq_true, Bool.not_true, ite_true]
      omega
/- ===== cSum 的界（环支 k >= 6 的前提） ===== -/

/-- **`cSum` 的界**：`cSum l ≤ 3^(l 里 false 的个数) · 2^(l 里 true 的个数)`。

pattern 里 true = 偶步、false = 奇步，所以这就是 `cOf k n ≤ 3^co · 2^ce`。
**两支恰好闭合**：偶步乘 2 正好对上右边 2 的指数 +1；奇步靠 `1 + 2^t ≤ 3·2^t`。

有了它，环方程 `(2^a − 3^b) n = cOf` 在每个 (a,b) 上都只给有限个候选 n。 -/
theorem cSum_le (l : List Bool) :
    cSum l ≤ 3 ^ (l.countP (fun x => !x)) * 2 ^ (l.countP (fun x => x)) := by
  induction l with
  | nil => simp [cSum]
  | cons b t ih =>
    rw [List.countP_cons, List.countP_cons]
    cases b with
    | true =>
      simp only [Bool.not_true, if_true, if_false, Bool.false_eq_true, cSum,
                 Nat.add_zero, Nat.pow_add, Nat.pow_one]
      calc 2 * cSum t ≤ 2 * (3 ^ t.countP (fun x => !x) * 2 ^ t.countP (fun x => x)) :=
            Nat.mul_le_mul_left 2 ih
        _ = 3 ^ t.countP (fun x => !x) * (2 ^ t.countP (fun x => x) * 2) := by ac_rfl
    | false =>
      simp only [Bool.not_false, if_true, if_false, Bool.false_eq_true, cSum,
                 Nat.add_zero, Nat.pow_add, Nat.pow_one]
      have hp : 0 < 2 ^ t.countP (fun x => x) := Nat.two_pow_pos _
      have hkey : 1 + 2 ^ t.countP (fun x => x) ≤ 3 * 2 ^ t.countP (fun x => x) := by omega
      calc 3 ^ t.countP (fun x => !x) + cSum t
          ≤ 3 ^ t.countP (fun x => !x) + 3 ^ t.countP (fun x => !x) * 2 ^ t.countP (fun x => x) :=
            Nat.add_le_add_left ih _
        _ = 3 ^ t.countP (fun x => !x) * (1 + 2 ^ t.countP (fun x => x)) := by
            rw [Nat.mul_add, Nat.mul_one]
        _ ≤ 3 ^ t.countP (fun x => !x) * (3 * 2 ^ t.countP (fun x => x)) :=
            Nat.mul_le_mul_left _ hkey
        _ = 3 ^ t.countP (fun x => !x) * 3 * 2 ^ t.countP (fun x => x) := by ac_rfl

/-- **`cOf` 的界**：`cOf k n ≤ 3^co · 2^ce`。 -/
theorem cOf_le (k n : Nat) :
    cOf k n ≤ 3 ^ countOdd k n * 2 ^ countEven k n := by
  rw [cOf_eq_cSum]
  have h := cSum_le (pattern k n)
  rw [← countOdd_eq_countP, ← countEven_eq_countP] at h
  exact h
#guard (List.range 9).all (fun k =>
  (List.range 60).all (fun n =>
    cOf k (n + 1) <= 3 ^ countOdd k (n + 1) * 2 ^ countEven k (n + 1)))
#print axioms CollatzC.countEven_eq_countP
#print axioms CollatzC.cSum_le
#print axioms CollatzC.cOf_le
#guard (List.range 9).all (fun k =>
  (List.range 60).all (fun n =>
    (cOf k (n + 1) == 0) == (countOdd k (n + 1) == 0)))
#print axioms CollatzC.cSum_zero
#print axioms CollatzC.cOf_zero
/-- **`cSum = 0` ⟸ 模式全偶**（全 true 时每步只乘 2，从 0 出发还是 0）。 -/
theorem cSum_all_true (l : List Bool) (h : l.countP (fun x => !x) = 0) : cSum l = 0 := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    rw [List.countP_cons] at h
    cases b with
    | true =>
      have ht : t.countP (fun x => !x) = 0 := by
        simp only [Bool.not_true, if_true] at h
        omega
      show 2 * cSum t = 0
      rw [ih ht]
    | false =>
      simp only [Bool.not_false, if_true] at h
      omega

/-- **`cOf = 0 ⟺ 奇步数为 0`**（两个方向）。 -/
theorem cOf_eq_zero_iff (k n : Nat) : cOf k n = 0 ↔ countOdd k n = 0 := by
  constructor
  · exact cOf_zero k n
  · intro h
    rw [cOf_eq_cSum, countOdd_eq_countP] at *
    exact cSum_all_true _ h

#guard (List.range 9).all (fun k =>
  (List.range 60).all (fun n => (cOf k (n + 1) == 0) == (countOdd k (n + 1) == 0)))
#print axioms CollatzC.cSum_all_true
#print axioms CollatzC.cOf_eq_zero_iff
end CollatzC

#print axioms CollatzC.iterate_cOf
#print axioms CollatzC.two_mul_three_pow_half
#print axioms CollatzC.three_pow_mul_succ
#print axioms CollatzC.cycle_iff_cOf

#print axioms CollatzC.pattern_succ

import Mathlib.Tactic.Set
import OW

/-!
# J_ow：Odlyzko-Wilf 1991 Section 3.3 的公式，完整证明

    J_q(n) = q*n - D_q(dfind_q((q-1)*n))        （q >= 2, n >= 1，本仓 0-indexed 约定）

## 为什么这个文件存在

`src/OW.lean` 里有 `J_ow_base`（n = 1 的底座）、`Dmul`（D_k - D_j 是 (n+1) 的倍数）、
`arith_qmul`，但缺归纳步的组装。本文件把它接上。

## 归纳步的全貌（三步，每步一条已证的引理）

    J q (m+1) = (J q m + q) % (m+1)                       J 的定义
              = (q*m - D q j + q) % (m+1)                  归纳假设，j = dfind q ((q-1)*m)
              = (q*(m+1) - D q j) % (m+1)                  纯算术
              = (q*(m+1) - D q k + (k-j)*(m+1)) % (m+1)    Dmul: D_k = D_j + (k-j)(m+1)
              = (q*(m+1) - D q k) % (m+1)                  丢弃 (k-j)(m+1) 的倍数
              = q*(m+1) - D q k                            该数 < m+1，取模不变

最后一步需要 `D q k > (q-1)*(m+1)`（dfind_spec）与 `D q k <= q*(m+1)`（D_dfind_le_qmul）。

## 新证的引理

`D_dfind_le_qmul : D q (dfind q ((q-1)*n)) <= q*n`（n >= 1）
这是归纳步需要的上界，`OW.lean` 里没有。
-/

open JosephusStep OW

/-- `D q (dfind q ((q-1)*n)) <= q*n`（n >= 1, q >= 2）。 -/
theorem D_dfind_le_qmul (q n : Nat) (hq : 2 ≤ q) (hn : 1 ≤ n) :
    D q (dfind q ((q - 1) * n)) ≤ q * n := by
  set m := (q - 1) * n with hm
  set k := dfind q m with hk
  have hspec : D q k > m := dfind_spec q m hq
  have hq1 : 0 < q - 1 := by omega
  have hmpos : 0 < m := Nat.mul_pos hq1 hn
  have hkpos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h] at hspec
      simp [D] at hspec
      omega
    · exact h
  obtain ⟨k', hk_eq⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hle : D q k' ≤ m := dfind_min q m k' (by omega)
  have hstep : D q (k' + 1) = D q k' + (D q k' + (q - 2)) / (q - 1) :=
    D_succ_eq q k' hq
  rw [← hk_eq] at hstep
  have hceil : (D q k' + (q - 2)) / (q - 1) ≤ n := by
    rw [Nat.div_le_iff_le_mul_add_pred hq1]
    omega
  have hmul : (q - 1) * n + n = q * n := by
    have hqeq : q - 1 + 1 = q := by omega
    calc (q - 1) * n + n = (q - 1) * n + 1 * n := by rw [Nat.one_mul]
      _ = ((q - 1) + 1) * n := by rw [Nat.add_mul]
      _ = q * n := by rw [hqeq]
  calc D q k = D q k' + (D q k' + (q - 2)) / (q - 1) := hstep
    _ ≤ (q - 1) * n + n := by omega
    _ = q * n := hmul

/-- **主定理**：`J q n = q*n - D q (dfind q ((q-1)*n))`，q >= 2, n >= 1。

这是 OW 1991 Section 3.3 的公式。1-indexed 原文 `J_std(q,n) = q*n + 1 - D_k`，
本仓 0-indexed 所以差 1（见 `OW.lean` 文件头）。 -/
theorem J_ow (q : Nat) (hq : 2 ≤ q) :
    ∀ n, 1 ≤ n → J q n = q * n - D q (dfind q ((q - 1) * n)) := by
  intro n
  induction n with
  | zero => omega
  | succ m ih =>
    intro _
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simpa using J_ow_base q hq
    · have ihv : J q m = q * m - D q (dfind q ((q - 1) * m)) := ih hm
      set j := dfind q ((q - 1) * m) with hj
      set k := dfind q ((q - 1) * (m + 1)) with hk
      have hjle : D q j ≤ q * m := D_dfind_le_qmul q m hq hm
      have hdm0 := Dmul q m hq hm
      have hdm : D q k = D q j + (k - j) * (m + 1) := by
        rw [hk, hj]
        exact hdm0
      show J q (m + 1) = q * (m + 1) - D q k
      rw [show J q (m + 1) = (J q m + q) % (m + 1) from rfl, ihv]
      have hmul : q * (m + 1) = q * m + q := by rw [Nat.mul_succ]
      have hnum : (q * m - D q j) + q = q * (m + 1) - D q j := by omega
      rw [hnum]
      have hk_le : D q k ≤ q * (m + 1) := D_dfind_le_qmul q (m + 1) hq (by omega)
      have hdj : D q j = D q k - (k - j) * (m + 1) :=
        by omega
      have hmod : q * (m + 1) - D q j
          = (q * (m + 1) - D q k) + (k - j) * (m + 1) := by
        rw [hdj]
        have hle : D q k - (k - j) * (m + 1) ≤ q * (m + 1) := by
          rw [← hdj]; exact Nat.le_trans hjle (Nat.mul_le_mul_left _ (by omega))
        omega
      have hspec_k : D q k > (q - 1) * (m + 1) :=
        dfind_spec q ((q - 1) * (m + 1)) hq
      have hlt : q * (m + 1) - D q k < m + 1 := by
        have hsplit : q * (m + 1) = (q - 1) * (m + 1) + (m + 1) := by
          have hqeq : q - 1 + 1 = q := by omega
          calc q * (m + 1) = ((q - 1) + 1) * (m + 1) := by rw [hqeq]
            _ = (q - 1) * (m + 1) + 1 * (m + 1) := by rw [Nat.add_mul]
            _ = (q - 1) * (m + 1) + (m + 1) := by rw [Nat.one_mul]
        omega
      rw [hmod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

#print axioms D_dfind_le_qmul
#print axioms J_ow
/-- **不动点刻划**：`J 3 n = n - 1`（即 1-indexed 下的不动点）当且仅当
`D 3 (dfind 3 (2n)) = 2n + 1`。

以下为取整递推的等价表述：
以前它只有数值验（17 项逐项相同），现在两边等价。 -/
theorem fixed_iff_D_odd (n : Nat) (hn : 1 ≤ n) :
    J 3 n = n - 1 ↔ D 3 (dfind 3 (2 * n)) = 2 * n + 1 := by
  have h0 := J_ow 3 (by decide) n hn
  have h : J 3 n = 3 * n - D 3 (dfind 3 (2 * n)) := by
    simpa using h0
  constructor
  · intro hj
    rw [hj] at h
    -- h : n - 1 = 3*n - D,  n >= 1  =>  D = 2*n + 1
    have hDle : D 3 (dfind 3 (2 * n)) ≤ 3 * n := D_dfind_le_qmul 3 n (by decide) hn
    have h1 : (n - 1) + D 3 (dfind 3 (2 * n)) = 3 * n := by
      rw [h]
      exact Nat.sub_add_cancel hDle
    omega
  · intro hD
    rw [h, hD]
    omega

/-- **反过来**：若存在 k 使 `D 3 k = 2n+1`，则 `k = dfind 3 (2n)`，
所以「存在 k」与「在 k = dfind 处成立」是同一件事。 -/
theorem exists_D_odd_iff (n : Nat) :
    (∃ k, D 3 k = 2 * n + 1) ↔ D 3 (dfind 3 (2 * n)) = 2 * n + 1 := by
  constructor
  · intro ⟨k, hk⟩
    -- D 3 严格递增，所以 k 是唯一使 D = 2n+1 的下标
    have hmono : ∀ a b, a ≤ b → D 3 a ≤ D 3 b := by
      intro a b hab
      induction b with
      | zero =>
        have : a = 0 := by omega
        subst this; exact Nat.le.refl
      | succ c ih =>
        rcases Nat.eq_or_lt_of_le hab with heq | hlt
        · subst heq; exact Nat.le.refl
        · have hac : a ≤ c := by omega
          have h1 : D 3 a ≤ D 3 c := ih hac
          have h2 : D 3 c + 1 ≤ D 3 (c + 1) := D_succ_ge 3 (by decide) c
          omega
    have hspec : D 3 (dfind 3 (2 * n)) > 2 * n := dfind_spec 3 (2 * n) (by decide)
    have hmin : ∀ j, j < dfind 3 (2 * n) → D 3 j ≤ 2 * n := dfind_min 3 (2 * n)
    -- k 必等于 dfind：若 k < dfind，则 D 3 k ≤ 2n，与 hk 矛盾
    rcases Nat.lt_trichotomy k (dfind 3 (2 * n)) with hlt | heq | hgt
    · have := hmin k hlt
      omega
    · rw [← heq]; exact hk
    · -- k > dfind：则 D 3 (dfind) < D 3 k = 2n+1，而 D 3 (dfind) > 2n，矛盾
      -- D 3 严格递增（D_succ_ge 每步至少 +1），所以 dfind < k 给严格不等式
      have hstrict : ∀ a b, a < b → D 3 a < D 3 b := by
        intro a b hab
        induction b with
        | zero => omega
        | succ c ih =>
          rcases Nat.lt_succ_iff_lt_or_eq.mp hab with h1 | h1
          · have hrec := ih h1
            have hstep : D 3 c + 1 ≤ D 3 (c + 1) := D_succ_ge 3 (by decide) c
            omega
          · have hae : a = c := h1
            rw [hae]
            have hstep : D 3 c + 1 ≤ D 3 (c + 1) := D_succ_ge 3 (by decide) c
            omega
      have hlt2 : D 3 (dfind 3 (2 * n)) < D 3 k := hstrict _ _ hgt
      have h1 : D 3 (dfind 3 (2 * n)) < 2 * n + 1 := by omega
      have h2 : 2 * n < D 3 (dfind 3 (2 * n)) := hspec
      omega
  · intro h; exact ⟨_, h⟩

#print axioms fixed_iff_D_odd
#print axioms exists_D_odd_iff

/-- **公式版**：若 `D 3 k` 是奇数（且 `k` 使 `D 3 k >= 3`），则 `(D 3 k - 1)/2` 是不动点。

以下是同一公式的直接改写：
  不动点集 ⊇ { (D_k - 1)/2 : D_k 奇 } -/
theorem half_D_minus_one_fixed (k : Nat) (hk : 3 ≤ D 3 k) (hodd : D 3 k % 2 = 1) :
    J 3 ((D 3 k - 1) / 2) = (D 3 k - 1) / 2 - 1 := by
  set n := (D 3 k - 1) / 2 with hn
  have hn1 : 1 ≤ n := by omega
  have hD : D 3 k = 2 * n + 1 := by omega
  -- 用 fixed_iff_D_odd 的反方向：只要 D 3 (dfind 3 (2n)) = 2n+1 就行
  -- 而 exists_D_odd_iff 说「存在 k」就够了
  rw [fixed_iff_D_odd n hn1]
  rw [← exists_D_odd_iff n]
  exact ⟨k, hD⟩

#print axioms half_D_minus_one_fixed

/-- **反向**：每个不动点都是某个 `D_k` 的 `(D_k - 1)/2`。

所以「不动点集」与「奇数 D_k 的 (D_k-1)/2」是**相等**，不只是包含。 -/
theorem fixed_eq_exists_odd_D (n : Nat) (hn : 1 ≤ n)
    (hf : J 3 n = n - 1) :
    ∃ k, D 3 k = 2 * n + 1 ∧ n = (D 3 k - 1) / 2 := by
  have hD : D 3 (dfind 3 (2 * n)) = 2 * n + 1 := (fixed_iff_D_odd n hn).mp hf
  refine ⟨dfind 3 (2 * n), hD, ?_⟩
  omega

#print axioms fixed_eq_exists_odd_D

/-- 常数递推命中 2n 当且仅当第 n 位是最后的幸存者。 -/
theorem fixed_iff_shift_hit (a : Nat → Nat) (start : a 1 = 1)
    (step : ∀ k, 1 ≤ k → a (k+1) = (3*a k+2)/2) (n : Nat) (hn : 1 ≤ n) :
    J 3 n = n-1 ↔ ∃ k, a (k+1) = 2*n := by
  rw [fixed_iff_D_odd n hn, ← exists_D_odd_iff n]
  constructor
  · rintro ⟨k,h⟩
    cases k with
    | zero => change 1 = 2*n+1 at h; omega
    | succ k => rw [D_three_shift a start step k] at h; exact ⟨k, by omega⟩
  · rintro ⟨k,h⟩
    exact ⟨k+1, by rw [D_three_shift a start step k,h]⟩
#print axioms fixed_iff_shift_hit

open CollatzIterate in
/-- 首段后再折半两次，直接从起点判定报三游戏的末位是否获胜。 -/
theorem fixed_after_two_halves_iff (n h q : Nat) (fac : n+1 = 2^(h+1)*q)
    (odd : q%2 = 1) (div : 4 ∣ 3^(h+1)*q-1) :
    let m := citer (2*(h+1)+2) n
    J 3 m = m-1 ↔ ∃ k, D 3 k = (n+1)/2 := by
  dsimp only
  have hm : 1 ≤ citer (2*(h+1)+2) n := by
    have e := citer_odd_blocks (h+1) 0 q (by omega)
    simp only [Nat.zero_add, Nat.pow_zero, Nat.one_mul, ← fac, Nat.add_sub_cancel] at e
    obtain ⟨z,hz⟩ := div
    rw [citer_even_suffix n (2*(h+1)) 2 z (e.trans hz)]
    have pos : 0 < 3^h*q := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    rw [Nat.pow_succ, Nat.mul_comm (3^h), Nat.mul_assoc] at hz
    omega
  rw [fixed_iff_D_odd _ hm, ← exists_D_odd_iff]
  exact D_three_after_two_halves n h q fac odd div
#print axioms fixed_after_two_halves_iff

open CollatzIterate in
/-- 至少两轮后，第三次折半可用起点判定，第四次折半必不命中。 -/
theorem fixed_third_fourth (n h q : Nat) (fac : n+1 = 2^(h+2)*q)
    (odd : q%2 = 1) (div : 8 ∣ 3^(h+2)*q-1) :
    let m := citer (2*(h+2)+3) n
    (J 3 m = m-1 ↔ ∃ k, D 3 k = (n+1)/4) ∧
    (m%2 = 0 → J 3 (m/2) ≠ m/2-1) := by
  dsimp only
  have e := citer_odd_blocks (h+2) 0 q (by omega)
  simp only [Nat.zero_add, Nat.pow_zero, Nat.one_mul, ← fac, Nat.add_sub_cancel] at e
  obtain ⟨z,hz⟩ := div
  rw [citer_even_suffix n (2*(h+2)) 3 z (e.trans hz)]
  have pos : 0 < 3^h*q := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  rw [Nat.pow_add, Nat.mul_comm (3^h), Nat.mul_assoc] at hz
  change 9*(3^h*q)-1 = 8*z at hz
  have quarter : (n+1)/4 = 2^h*q := by
    rw [fac, Nat.pow_add, Nat.mul_comm (2^h), Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  constructor
  · rw [fixed_iff_D_odd _ (by omega), ← exists_D_odd_iff, quarter, ← D_three_strip]
    constructor
    · rintro ⟨_ | _ | k,hk⟩
      · change 1 = _ at hk; omega
      · change 2 = _ at hk; omega
      · change (3*((3*D 3 k+1)/2)+1)/2 = _ at hk
        exact ⟨k,by omega⟩
    · rintro ⟨k,hk⟩
      refine ⟨k+2,?_⟩
      change (3*((3*D 3 k+1)/2)+1)/2 = _
      omega
  · intro even win
    rw [fixed_iff_D_odd _ (by omega), ← exists_D_odd_iff] at win
    obtain ⟨_ | _ | k,hk⟩ := win
    · change 1 = _ at hk; omega
    · change 2 = _ at hk; omega
    · change (3*((3*D 3 k+1)/2)+1)/2 = _ at hk
      omega
#print axioms fixed_third_fourth

/-- 首段终点是 9 的倍数减一时，每六次折半排除两种末位获胜情况。 -/
theorem fixed_exclude_six (m s : Nat) (hm : 1 ≤ m)
    (phase : s%6 = 4 ∨ s%6 = 5) (h : (2^s*m+1)%9 = 0) :
    J 3 m ≠ m-1 := by
  have cyc : 2^s%9 = 7 ∨ 2^s%9 = 5 := by
    have one : (2^6)^(s/6)%9 = 1 := by
      rw [Nat.pow_mod]; change 1^(s/6)%9 = 1; simp
    have eq : 2^s%9 = 2^(s%6)%9 := by
      conv => lhs; rw [← Nat.mod_add_div s 6, Nat.pow_add, Nat.pow_mul, Nat.mul_mod, one, Nat.mul_one, Nat.mod_mod]
    rw [eq]
    rcases phase with e|e <;> rw [e] <;> decide
  rw [Nat.add_mod, Nat.mul_mod] at h
  have bad : m%9 = 5 ∨ m%9 = 7 := by
    rcases cyc with e|e <;> rw [e] at h <;> omega
  intro win
  rw [fixed_iff_D_odd _ hm, ← exists_D_odd_iff] at win
  obtain ⟨_ | _ | k,hk⟩ := win
  · change 1 = _ at hk; omega
  · change 2 = _ at hk; omega
  · change (3*((3*D 3 k+1)/2)+1)/2 = _ at hk
    omega
#print axioms fixed_exclude_six

/-- 首段至少三轮时，超过一人的末位获胜只可能落在十八个位置中的八个。 -/
theorem fixed_phase_eighteen (m s : Nat) (hm : 1 < m) (h : (2^s*m+1)%27 = 0)
    (win : J 3 m = m-1) : s%18 ∈ [0,1,2,3,8,12,13,15] := by
  rw [fixed_iff_D_odd _ (by omega), ← exists_D_odd_iff] at win
  obtain ⟨_ | _ | _ | k,hk⟩ := win
  · change 1 = _ at hk; omega
  · change 2 = _ at hk; omega
  · change 3 = _ at hk; omega
  change (3*((3*((3*D 3 k+1)/2)+1)/2)+1)/2 = _ at hk
  have one : (2^18)^(s/18)%27 = 1 := by
    rw [Nat.pow_mod]; change 1^(s/18)%27 = 1; simp
  have eq : 2^s%27 = 2^(s%18)%27 := by
    conv => lhs; rw [← Nat.mod_add_div s 18, Nat.pow_add, Nat.pow_mul, Nat.mul_mod, one, Nat.mul_one, Nat.mod_mod]
  rw [Nat.add_mod, Nat.mul_mod, eq] at h
  have tab : ∀ i : Fin 18, ∀ r : Fin 27,
      (2^i.val%27*r.val%27+1%27)%27 = 0 →
      (2*r.val+1)%27 ∈ [0,5,8,12,14,18,21,26] →
      i.val ∈ [0,1,2,3,8,12,13,15] := by decide +kernel
  apply tab ⟨s%18, by omega⟩ ⟨m%27, by omega⟩ h
  change (2*(m%27)+1)%27 ∈ _
  have shift (a : Nat) : (3*((3*((3*a+1)/2)+1)/2)+1)/2 =
      (3*((3*((3*(a%8)+1)/2)+1)/2)+1)/2 + 27*(a/8) := by
    have step (x y : Nat) : (3*(x+2*y)+1)/2 = (3*x+1)/2 + 3*y := by
      rw [show 3*(x+2*y)+1 = 3*x+1+2*(3*y) by omega, Nat.add_mul_div_left _ _ (by decide)]
    have de : a = a%8+2*(4*(a/8)) := by omega
    conv => lhs; rw [de, step, show 3*(4*(a/8)) = 2*(6*(a/8)) by omega, step, show 3*(6*(a/8)) = 2*(9*(a/8)) by omega, step]
    rw [Nat.mul_assoc 3 9 _ |>.symm]
  have small : ∀ a : Fin 8, (3*((3*((3*a.val+1)/2)+1)/2)+1)/2%27 ∈ [0,5,8,12,14,18,21,26] := by decide
  have same : (2*(m%27)+1)%27 = (2*m+1)%27 := by omega
  rw [same, ← hk, shift, Nat.add_mul_mod_self_left]
  exact small ⟨_, Nat.mod_lt _ (by decide)⟩
#print axioms fixed_phase_eighteen

/-- 每个允许的折半次数都有实例，获胜人数在 228 步内到达 1。 -/
theorem fixed_phase_realize (s : Nat) (hs : 0 < s) (hit : s%18 ∈ [0,1,2,3,8,12,13,15]) :
    ∃ q m : Nat, q%2 = 1 ∧ 27*q = 2^s*m+1 ∧ 1 < m ∧ J 3 m = m-1 ∧ ∃ u ≤ 228, CollatzIterate.citer u m = 1 := by
  have one : (2^18)^(s/18)%27 = 1 := by
    rw [Nat.pow_mod]; change 1^(s/18)%27 = 1; simp
  have eq : 2^s%27 = 2^(s%18)%27 := by
    conv => lhs; rw [← Nat.mod_add_div s 18, Nat.pow_add, Nat.pow_mul, Nat.mul_mod, one, Nat.mul_one, Nat.mod_mod]
  have cert : ∃ m k u : Nat, u ≤ 228 ∧ CollatzIterate.citer u m = 1 ∧ 1 < m ∧ D 3 k = 2*m+1 ∧ (2^(s%18)*m+1)%27 = 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with e|e|e|e|e|e|e|e <;> rw [e]
    · exact ⟨775795913,51,226,by decide +kernel⟩
    · exact ⟨13,7,9,by decide +kernel⟩
    · exact ⟨20,8,7,by decide +kernel⟩
    · exact ⟨1198,18,119,by decide +kernel⟩
    · exact ⟨2,3,1,by decide +kernel⟩
    · exact ⟨517197275,50,228,by decide +kernel⟩
    · exact ⟨157,13,36,by decide +kernel⟩
    · exact ⟨46,10,16,by decide +kernel⟩
  obtain ⟨m,k,u,hu,done1,hm,hk,ht⟩ := cert
  have dv : 27 ∣ 2^s*m+1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,Nat.mul_mod,eq]; rw [Nat.add_mod,Nat.mul_mod] at ht; exact ht
  obtain ⟨q,hq⟩ := dv
  refine ⟨q,m,?_,hq.symm,hm,?_,u,hu,done1⟩
  · cases s with
    | zero => omega
    | succ t => rw [Nat.pow_succ, Nat.mul_comm (2^t), Nat.mul_assoc] at hq; omega
  · rw [fixed_iff_D_odd _ (by omega), ← exists_D_odd_iff]; exact ⟨k,hk⟩
#print axioms fixed_phase_realize

open CollatzIterate in
/-- 在首段恰为三轮的实际轨道上，完整刻画可命中末位获胜人数的折半次数。 -/
theorem fixed_phase_orbit_iff (s : Nat) (hs : 0 < s) :
    (∃ q m : Nat, q%2 = 1 ∧ citer 6 (8*q-1) = 2^s*m ∧
      citer (6+s) (8*q-1) = m ∧ 1 < m ∧ J 3 m = m-1) ↔
    s%18 ∈ [0,1,2,3,8,12,13,15] := by
  have first (q : Nat) (odd : q%2 = 1) : citer 6 (8*q-1) = 27*q-1 := by
    exact citer_odd_blocks 3 0 q (by omega)
  constructor
  · rintro ⟨q,m,odd,e,_,hm,win⟩
    rw [first q odd] at e
    exact fixed_phase_eighteen m s hm (by omega) win
  · intro hit
    obtain ⟨q,m,odd,e,hm,win,_⟩ := fixed_phase_realize s hs hit
    have a : citer 6 (8*q-1) = 2^s*m := by rw [first q odd,e]; omega
    exact ⟨q,m,odd,a,citer_even_suffix _ _ _ _ a,hm,win⟩
#print axioms fixed_phase_orbit_iff

/-- 首段至少四轮时，第 26、80、134……次折半后，只有两人局能命中。 -/
theorem fixed_phase_two_only (m s : Nat) (hm : 1 ≤ m) (phase : s%54 = 26)
    (h : (2^s*m+1)%81 = 0) : J 3 m = m-1 ↔ m = 2 := by
  have one : (2^54)^(s/54)%81 = 1 := by
    rw [Nat.pow_mod]; change 1^(s/54)%81 = 1; simp
  have eq : 2^s%81 = 40 := by
    conv => lhs; rw [← Nat.mod_add_div s 54, Nat.pow_add, Nat.pow_mul, Nat.mul_mod, one, phase]
  rw [Nat.add_mod, Nat.mul_mod, eq] at h
  have res : m%81 = 2 := by omega
  constructor
  · intro win
    rw [fixed_iff_D_odd _ hm, ← exists_D_odd_iff] at win
    obtain ⟨_ | _ | _ | _ | k,hk⟩ := win
    · change 1 = _ at hk; omega
    · change 2 = _ at hk; omega
    · change 3 = _ at hk; omega
    · change 5 = _ at hk; omega
    · change (3*((3*((3*((3*D 3 k+1)/2)+1)/2)+1)/2)+1)/2 = _ at hk
      omega
  · rintro rfl; decide
#print axioms fixed_phase_two_only

open CollatzIterate in
/-- 首段恰为三轮时，同时实现下降与末位获胜的次数。 -/
theorem fixed_phase_descent_iff (s : Nat) (hs : 0 < s) :
    (∃ q m : Nat, q%2 = 1 ∧ citer 6 (8*q-1) = 2^s*m ∧
      citer (6+s) (8*q-1) = m ∧ 1 < m ∧ J 3 m = m-1 ∧ m < 8*q-1) ↔
    2 ≤ s ∧ s%18 ∈ [0,1,2,3,8,12,13,15] := by
  have first (q : Nat) (odd : q%2 = 1) : citer 6 (8*q-1) = 27*q-1 := by
    exact citer_odd_blocks 3 0 q (by omega)
  rw [← fixed_phase_orbit_iff s hs]
  constructor
  · rintro ⟨q,m,o,e,a,b,w,lt⟩
    refine ⟨?_,q,m,o,e,a,b,w⟩
    rw [first q o] at e
    by_cases h : s = 1
    · subst s; change 27*q-1 = 2*m at e; omega
    · omega
  · rintro ⟨h,q,m,o,e,a,b,w⟩
    refine ⟨q,m,o,e,a,b,w,?_⟩
    rw [first q o] at e
    have bound : 4*m ≤ 2^s*m := Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    omega
#print axioms fixed_phase_descent_iff

open CollatzIterate in
/-- 每个允许位置都可固定一个获胜人数，并从任意大的起点降到它。 -/
theorem fixed_phase_unbounded (s : Nat) (hs : 0 < s)
    (hit : s%18 ∈ [0,1,2,3,8,12,13,15]) :
    ∃ m u : Nat, 1 < m ∧ J 3 m = m-1 ∧ u ≤ 228 ∧ ∀ B : Nat, ∃ q t : Nat,
      q%2 = 1 ∧ B < 8*q-1 ∧ m < 8*q-1 ∧ citer 6 (8*q-1) = 2^(s+18*t)*m ∧
      citer (6+(s+18*t)) (8*q-1) = m ∧
      citer (6+(s+18*t)+u) (8*q-1) = 1 := by
  obtain ⟨a,m,_,e,hm,w,u,hu,done1⟩ := fixed_phase_realize s hs hit
  refine ⟨m,u,hm,w,hu,?_⟩
  intro B
  let t := 2*(B+m+1)
  have one : (2^18)^t%27 = 1 := by
    rw [Nat.pow_mod]; change 1^t%27 = 1; simp
  have dv : 27 ∣ 2^(s+18*t)*m+1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.pow_add, Nat.pow_mul, Nat.mul_right_comm, Nat.add_mod, Nat.mul_mod, one, Nat.mul_one, Nat.mod_mod]
    omega
  obtain ⟨q,hq⟩ := dv
  have odd : q%2 = 1 := by
    obtain ⟨k,hk⟩ : ∃ k, s+18*t = k+1 := ⟨s+18*t-1,by omega⟩
    rw [hk,Nat.pow_succ,Nat.mul_comm (2^k),Nat.mul_assoc] at hq
    omega
  have b := Nat.lt_two_pow_self (n := s+18*t)
  have l := Nat.mul_le_mul_left (2^(s+18*t)) (show 1 ≤ m by omega)
  rw [Nat.mul_one] at l
  have r : citer 6 (8*q-1) = 2^(s+18*t)*m := by
    have a' : citer 6 (8*q-1) = 27*q-1 := citer_odd_blocks 3 0 q (by omega)
    omega
  have join (i x v : Nat) : citer (i+v) x = citer v (citer i x) := by
    induction v with
    | zero => rfl
    | succ v ih => rw [← Nat.add_assoc, citer, ih]; rfl
  have reach := citer_even_suffix _ _ _ _ r
  refine ⟨q,t,odd,by unfold t at *; omega,by unfold t at *; omega,r,reach,?_⟩
  rw [join, reach, done1]
#print axioms fixed_phase_unbounded

open CollatzIterate in
/-- 三轮后恰能再折半一次，等价于起点落在模 32 的 7 分支。 -/
theorem three_round_filter (q : Nat) (odd : q%2 = 1) :
    ((8*q-1)%32 = 7 ↔ citer 6 (8*q-1)%4 = 2) ∧
    ((8*q-1)%32 = 23 ↔ citer 6 (8*q-1)%4 = 0) := by
  have h : citer 6 (8*q-1) = 27*q-1 := citer_odd_blocks 3 0 q (by omega)
  rw [h]
  omega
#print axioms three_round_filter

open CollatzIterate in
/-- 未被模 32 排除的三轮起点与第七步奇数一一对应。 -/
theorem three_round_seven_iff (n m : Nat) :
    (n%32 = 7 ∧ citer 7 n = m) ↔ ∃ k : Nat, n = 32*k+7 ∧ m = 54*k+13 := by
  have step (k : Nat) : citer 7 (32*k+7) = 54*k+13 := by
    have h : citer 6 (32*k+7) = 2^1*(54*k+13) := by
      have e : citer 6 (8*(4*k+1)-1) = 27*(4*k+1)-1 :=
        citer_odd_blocks 3 0 (4*k+1) (by omega)
      rw [show 8*(4*k+1)-1 = 32*k+7 by omega] at e
      omega
    exact citer_even_suffix _ 6 1 _ h
  constructor
  · rintro ⟨r,rfl⟩
    have e : n = 32*(n/32)+7 := by omega
    exact ⟨n/32,e,congrArg (citer 7) e |>.trans (step _)⟩
  · rintro ⟨k,rfl,rfl⟩
    exact ⟨by omega,step k⟩
#print axioms three_round_seven_iff

open CollatzIterate in
private def firstCheck (m r u v : Nat) : Nat → Nat → Nat → Bool
  | 0, a, b => decide (a = u ∧ b = v ∧ a ≤ m ∧ b < r)
  | k+1, a, b => decide (m ≤ a ∧ r ≤ b ∧ a%2 = 0) &&
      if b%2 = 0 then firstCheck m r u v k (a/2) (b/2)
      else firstCheck m r u v k (3*a) (3*b+1)

open CollatzIterate in
private theorem firstCheck_sound (m r u v k a b i t : Nat)
    (ok : firstCheck m r u v k a b = true)
    (e : citer i (m*t+r) = a*t+b) :
    citer (i+k) (m*t+r) = u*t+v ∧ u*t+v < m*t+r ∧
    ∀ j, i ≤ j → j < i+k → m*t+r ≤ citer j (m*t+r) := by
  induction k generalizing i a b with
  | zero =>
    simp only [firstCheck, decide_eq_true_eq] at ok
    obtain ⟨rfl,rfl,le,lt⟩ := ok
    exact ⟨e,Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right t le) lt,by intros; omega⟩
  | succ k ih =>
    simp only [firstCheck, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨ha,hb,even⟩,h⟩ := ok
    have next : ∃ c d, firstCheck m r u v k c d = true ∧ citer (i+1) (m*t+r) = c*t+d := by
      rw [citer,e]
      have he : a*t = 2*((a/2)*t) := by rw [← Nat.mul_assoc,show 2*(a/2) = a by omega]
      split at h
      · refine ⟨_,_,h,?_⟩
        rw [collatz_even (by omega)]
        omega
      · refine ⟨_,_,h,?_⟩
        rw [collatz_odd (by omega),Nat.mul_add,Nat.mul_assoc 3 a]
        omega
    obtain ⟨c,d,hc,hd⟩ := next
    obtain ⟨endp,lt,prior⟩ := ih c d (i+1) hc hd
    rw [show i+(k+1) = i+1+k by omega]
    refine ⟨endp,lt,?_⟩
    intro j lo hi
    by_cases eq : j = i
    · rw [eq,e]; exact Nat.add_le_add (Nat.mul_le_mul_right t ha) hb
    exact prior j (by omega) hi

open CollatzIterate in
/-- 由第七步反推的一整支在第 32 步首次低于起点。 -/
theorem three_round_first32 (t : Nat) :
    let n := 1048576*t+643943
    citer 32 n = 531441*t+326365 ∧ 531441*t+326365 < n ∧
    ∀ j, j < 32 → n ≤ citer j n := by
  obtain ⟨e,h,p⟩ := firstCheck_sound 1048576 643943 531441 326365 32 1048576 643943 0 t
    (by decide) rfl
  exact ⟨e,h,fun j hj => p j (Nat.zero_le _) hj⟩
#print axioms three_round_first32

set_option maxRecDepth 4096 in
open CollatzIterate in
/-- 通过初筛且第七步为末位获胜人数的实例。 -/
theorem filtered_winner_example :
    let n := 402222482235394645458224272731919207
    let m := 678750438772228464210753460235113663
    n%1048576 = 643943 ∧ n%1024 = 871 ∧ n%3 = 1 ∧ n%9 = 7 ∧ n%81 = 61 ∧
    citer 7 n = m ∧ J 3 m = m-1 := by
  dsimp only
  have hd : D 3 204 = 2*678750438772228464210753460235113663+1 := by decide
  have hwin := half_D_minus_one_fixed 204 (by rw [hd]; decide) (by rw [hd])
  rw [hd] at hwin
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_,hwin⟩
  have e := three_round_seven_iff 402222482235394645458224272731919207 678750438772228464210753460235113663
  apply And.right (e.mpr ?_)
  exact ⟨12569452569856082670569508522872475,by decide,by decide⟩
#print axioms filtered_winner_example

namespace Branch871
open CollatzIterate

def seeds : Nat → List Nat
  | 24 => [22]
  | 26 => [6,14,36,50,61]
  | 29 => [23,24,26,29,30,38,76,77,82,130,132,177,180,229,238]
  | 32 => [7,8,10,12,13,18,143,144,145,148,151,152,154,157,158,166,211,213,215,216,
      218,221,222,230,354,357,366,417,421,430,553,556,557,561,564,625,628,759,760,
      762,766,770,772,828,834,836,965,972,973,978]
  | _ => []

def width : Nat → Nat
  | 24 => 32
  | 26 => 64
  | 29 => 256
  | _ => 1024

def indices (k : Nat) := (List.range 1024).filter fun i => seeds k |>.contains (i % width k)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem counts : [24,26,29,32].map (fun k => (indices k).length) = [32,80,60,50] := by decide +kernel

private def check (k i : Nat) : Bool :=
  let m := 1024 * width k
  let r := 1024*i+871
  firstCheck m r (citer k (m+r) - citer k r) (citer k r) k m r

set_option maxHeartbeats 1000000 in
private theorem verified : [24,26,29,32].all (fun k => (seeds k).all (check k)) = true := by decide +kernel

theorem first (k i t : Nat) (hk : k ∈ [24,26,29,32]) (hi : i ∈ indices k) :
    let n := 1048576*t + 1024*i + 871
    citer k n < n ∧ ∀ j, j < k → n ≤ citer j n := by
  have hs := List.mem_filter.mp hi
  have hc := List.all_eq_true.mp (List.all_eq_true.mp verified k hk) _ (List.contains_iff_mem.mp hs.2)
  unfold check at hc
  let x := (1024 / width k)*t + i / width k
  have eq : 1048576*t + 1024*i + 871 = 1024*width k*x + (1024*(i%width k)+871) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl <;> unfold x <;> simp only [width] <;> omega
  obtain ⟨e,lt,prior⟩ := firstCheck_sound _ _ _ _ _ _ _ 0 x hc rfl
  dsimp only
  rw [eq]
  rw [Nat.zero_add] at e prior
  exact ⟨by rw [e]; exact lt, fun j hj => prior j (Nat.zero_le _) hj⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem distinct : (([24,26,29,32].flatMap indices).Nodup ∧
    ([24,26,29,32].flatMap indices).length = 222) := by decide +kernel
#print axioms distinct
#print axioms counts
#print axioms first

/-- 模 2^21 的新子类，编号 i 对应余数 1024*i+871。 -/
def lifts34 : List Nat :=
  [33,37,41,45,49,56,58,60,62,66,68,116,121,167,169,173,
   204,210,244,248,250,254,258,260,261,263,269,303,328,330,376,378,
   382,399,401,407,413,453,461,464,468,472,474,478,486,520,522,524,
   530,531,533,577,581,610,622,648,650,652,656,658,660,664,666,670,
   673,677,678,713,723,725,727,733,736,784,788,803,809,813,817,851,
   853,855,861,869,876,884,942,1016,1018,1022,1026,1028,1068,1070,1076,1079,
   1137,1148,1192,1194,1196,1221,1229,1265,1271,1288,1290,1292,1298,1328,1340,1346,
   1348,1351,1395,1397,1399,1424,1428,1432,1434,1438,1446,1468,1474,1476,1484,1487,
   1489,1490,1491,1493,1495,1501,1531,1543,1549,1637,1671,1677,1679,1681,1687,1693,
   1698,1710,1752,1754,1758,1759,1761,1766,1807,1809,1836,1844,1880,1882,1886,1890,
   1894,1897,1901,1902,1905,1953,1957,2012,2018,2039]

set_option maxRecDepth 4096 in
theorem lift_count : lifts34.length = 170 ∧ (lifts34.map (· % 1024)).Nodup := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem cert34 : lifts34.all (fun i =>
    let r := 1024*i+871
    decide (i < 2048) && firstCheck 2097152 r 1594323 (citer 34 r) 34 2097152 r) = true := by
  decide +kernel

theorem first34 (i t : Nat) (hi : i ∈ lifts34) :
    let n := 2097152*t + (1024*i+871)
    i < 2048 ∧ citer 34 n < n ∧ ∀ j, j < 34 → n ≤ citer j n := by
  have h := List.all_eq_true.mp cert34 i hi
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨e,lt,p⟩ := firstCheck_sound _ _ _ _ _ _ _ 0 t h.2 rfl
  exact ⟨h.1,by rw [show 34 = 0+34 from rfl,e]; exact lt,fun j hj => p j (Nat.zero_le _) hj⟩

/-- 第七步的反查公式，不预设该人数在报三中获胜。 -/
theorem seventh (i m : Nat) :
    (∃ t, citer 7 (2097152*t+(1024*i+871)) = m) ↔
    ∃ t : Nat, m = 3538944*t+1728*i+1471 := by
  have step (t : Nat) := (three_round_seven_iff (2097152*t+(1024*i+871))
    (3538944*t+1728*i+1471)).mpr ⟨65536*t+32*i+27,by omega,by omega⟩
  constructor
  · rintro ⟨t,rfl⟩; exact ⟨t,(step t).2⟩
  · rintro ⟨t,rfl⟩; exact ⟨t,(step t).2⟩
/-- 新子类所在的旧类别均未被上一批首次下降证书覆盖。 -/
theorem fresh34 (i k : Nat) (hi : i ∈ lifts34) (hk : k ∈ [24,26,29,32]) :
    i%1024 ∉ indices k := by
  intro old
  have lt := (first k (i%1024) (i/1024) hk old).1
  have le := (first34 i 0 hi).2.2 k (by simp at hk; omega)
  rw [show 1048576*(i/1024)+1024*(i%1024)+871 = 2097152*0+(1024*i+871) by omega] at lt
  exact Nat.not_lt_of_ge le lt
#print axioms fresh34
#print axioms lift_count
#print axioms first34
#print axioms seventh
end Branch871

namespace HalfBridge
open CollatzIterate

/-- 通过两条前驱筛选后，沿报三递推倒走两步，得到一个更小的末位获胜人数。 -/
theorem reverse_two (n : Nat) (hn : 1 < n) (h3 : n%3 ≠ 2) (h9 : n%9 ≠ 4) :
    (∃ k, D 3 k = n+1) ↔ ∃ a : Nat, n = 9*a+7 ∧ J 3 (2*a+1) = 2*a := by
  constructor
  · rintro ⟨k,hk⟩
    cases k with
    | zero => change 1 = n+1 at hk; omega
    | succ k =>
      cases k with
      | zero => change 2 = n+1 at hk; omega
      | succ j =>
        change (3*((3*D 3 j+1)/2)+1)/2 = n+1 at hk
        have e₁ : 3*((3*D 3 j+1)/2) = 2*n+1 := by omega
        have e₂ : 9*D 3 j = 4*n-1 := by omega
        refine ⟨n/9, by omega, ?_⟩
        change J 3 (2*(n/9)+1) = 2*(n/9)+1-1
        exact (fixed_iff_D_odd _ (by omega)).mpr ((exists_D_odd_iff _).mp ⟨j,by omega⟩)
  · rintro ⟨a,rfl,win⟩
    obtain ⟨j,hj,_⟩ := fixed_eq_exists_odd_D (2*a+1) (by omega) win
    exact ⟨j+2, by rw [D,D,hj]; omega⟩

private theorem endpoint (n h q : Nat) (hn : 1 < n) (fac : n+1 = 2^h*q) (odd : q%2 = 1) :
    1 ≤ citer (2*h+1) n ∧ citer (2*h+1) n = (3^h*q-1)/2 := by
  have e := citer_odd_blocks h 0 q (by omega)
  simp only [Nat.zero_add, Nat.pow_zero, Nat.one_mul, ← fac, Nat.add_sub_cancel] at e
  have ho : (3^h*q)%2 = 1 := by rw [Nat.mul_mod, odd, Nat.pow_mod]; simp
  have le := Nat.mul_le_mul_right q (Nat.pow_le_pow_left (show 2 ≤ 3 by decide) h)
  change 1 ≤ collatz (citer (2*h) n) ∧ collatz (citer (2*h) n) = _
  rw [e, collatz_even (by omega)]
  exact ⟨by omega,rfl⟩

/-- 首段结束后再折半一次。命中等价于起点为 9a+7 且 2a+1 人时末位获胜。 -/
theorem winner_iff (n h q : Nat) (hn : 1 < n) (h3 : n%3 ≠ 2) (h9 : n%9 ≠ 4)
    (fac : n+1 = 2^h*q) (odd : q%2 = 1) :
    let m := citer (2*h+1) n
    J 3 m = m-1 ↔ ∃ a : Nat, n = 9*a+7 ∧ J 3 (2*a+1) = 2*a := by
  dsimp only
  rw [fixed_iff_D_odd _ (endpoint n h q hn fac odd).1, ← exists_D_odd_iff,
    D_three_after_half n h q fac odd, reverse_two n hn h3 h9]

/-- 从任一奇数获胜人数反向构造起点。两端之间恰好再有一个获胜人数。 -/
theorem consecutive (a h q : Nat) (win : J 3 (2*a+1) = 2*a)
    (fac : 9*a+7+1 = 2^h*q) (odd : q%2 = 1) :
    let m := citer (2*h+1) (9*a+7)
    2*a+1 < 3*a+2 ∧ 3*a+2 < m ∧ J 3 m = m-1 ∧
      ∀ u, 2*a+1 < u → u < m → (J 3 u = u-1 ↔ u = 3*a+2) := by
  obtain ⟨j,hj,_⟩ := fixed_eq_exists_odd_D (2*a+1) (by omega) win
  have hp : D 3 (j+1) = 2*(3*a+2)+1 := by rw [D,hj]; omega
  have next := D_three_least_next (j+1) (3*a+2) h q hp (by omega) odd
  dsimp only at next ⊢
  rw [(endpoint _ _ _ (by omega) fac odd).2]
  refine ⟨by omega,next.1,?_,?_⟩
  · rw [fixed_iff_D_odd _ (by omega), ← exists_D_odd_iff]
    exact ⟨_,next.2.1⟩
  intro u lo hi
  rw [fixed_iff_D_odd _ (by omega), ← exists_D_odd_iff]
  constructor
  · rintro ⟨k,hk⟩
    have ge := (D_three_next_hit j _ (by omega) hj).2 k u hk lo
    by_cases e : 3*a+2 < u
    · exact False.elim (Nat.not_lt_of_ge (next.2.2 k u hk e) hi)
    · omega
  · rintro rfl; exact ⟨j+1,hp⟩

/-- 对首段恰好三轮且只多折半一次的分支，反查只需看模 64 余 1 的人数。 -/
theorem seventh_winner_iff (n : Nat) (branch : n%32 = 7)
    (h3 : n%3 ≠ 2) (h9 : n%9 ≠ 4) :
    J 3 (citer 7 n) = citer 7 n - 1 ↔
      ∃ b : Nat, n = 288*b+7 ∧ J 3 (64*b+1) = 64*b := by
  refine (winner_iff n 3 (n/8+1) (by omega) h3 h9 (by omega) (by omega)).trans ?_
  constructor
  · rintro ⟨a,rfl,win⟩
    have e : a = 32*(a/32) := by omega
    refine ⟨a/32, by omega, ?_⟩
    rwa [show 64*(a/32) = 2*a by omega]
  · rintro ⟨b,rfl,win⟩
    exact ⟨32*b,by omega,by rwa [show 2*(32*b) = 64*b by omega]⟩

/-- 起点除以 1024 余 871 时，两个前驱条件和第七步获胜能一起反查。 -/
theorem residue871_iff (v : Nat) :
    let n := 1024*v+871
    n%3 ≠ 2 ∧ n%9 ≠ 4 ∧ J 3 (citer 7 n) = citer 7 n-1 ↔
      ∃ u : Nat, v = 9*u ∧ J 3 (2048*u+193) = 2048*u+192 := by
  dsimp only
  constructor
  · rintro ⟨h3,h9,hit⟩
    obtain ⟨b,hb,hw⟩ := (seventh_winner_iff _ (by omega) h3 h9).mp hit
    refine ⟨v/9, by omega, ?_⟩
    rw [show 2048*(v/9)+193 = 64*b+1 by omega, show 2048*(v/9)+192 = 64*b by omega]
    exact hw
  · rintro ⟨u,rfl,hw⟩
    refine ⟨by omega,by omega,(seventh_winner_iff _ (by omega) (by omega) (by omega)).mpr ?_⟩
    refine ⟨32*u+3,by omega,?_⟩
    rw [show 64*(32*u+3) = 2048*u+192 by omega, show 2048*u+192+1 = 2048*u+193 by omega]
    exact hw

#print axioms residue871_iff
#print axioms reverse_two
#print axioms winner_iff
#print axioms consecutive
#print axioms seventh_winner_iff
end HalfBridge

namespace WinnerGap

private theorem exponent_bound {h s : Nat} (lt : 3^h < (2:Nat)^(s+h)) : h < 2*s := by
  apply Nat.lt_of_not_ge
  intro le
  have high : (2:Nat)^(s+2*s) ≤ 3^(2*s) := by
    rw [show s+2*s = 3*s by omega, Nat.pow_mul,Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have ll := Nat.mul_le_mul_right (2^(h-2*s)) high
  have rr := Nat.mul_le_mul_left (3^(2*s)) (Nat.pow_le_pow_left (by decide : 2 ≤ 3) (h-2*s))
  have fin := Nat.le_trans ll rr
  rw [← Nat.pow_add,← Nat.pow_add,show s+2*s+(h-2*s) = s+h by omega,show 2*s+(h-2*s) = h by omega] at fin
  omega

/-- 报三递推中两项的下标差为 h。若人数相差 2^s 倍，折半次数 s 由 h 唯一决定。 -/
theorem constraints (n s k h : Nat) (hn : 0 < n) (hs : 0 < s)
    (small : D 3 k = 2*n+1) (big : D 3 (k+h) = 2*(2^s*n)+1) :
    s+h = (3^h : Nat).log2+1 ∧ h < 2*s ∧ n*(2^(s+h)-3^h) < 3^h := by
  have pos : 0 < (3:Nat)^h := Nat.pow_pos (by decide)
  have eq := D_three_recover k h
  rw [big,small] at eq
  have lo := (Nat.le_div_iff_mul_le pos).mp (Nat.le_of_eq eq.symm)
  have hi := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_of_le (Nat.le_of_eq eq))
  have mul : (2*(2^s*n)+1)*2^h = 2*(n*2^(s+h))+2^h := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_comm (2^s) n,Nat.mul_assoc,Nat.pow_add]
  rw [mul,Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at lo
  rw [mul,show (2*n+1).succ = 2*(n+1) by omega,Nat.mul_assoc,Nat.add_mul,Nat.one_mul] at hi
  clear mul eq small big
  have positiveTwo : 0 < (2:Nat)^h := Nat.pow_pos (by decide)
  have cut : n*2^(s+h) < n*3^h+3^h := by omega
  have lt : 3^h < (2:Nat)^(s+h) := by
    apply Nat.lt_of_not_ge
    intro le
    have a := Nat.mul_le_mul_left n le
    have b : (2:Nat)^h < 2^(s+h) := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (by omega)
    omega
  have near : (2:Nat)^(s+h) < 2*3^h := by
    have c := Nat.le_mul_of_pos_left (3^h) hn
    apply Nat.lt_of_mul_lt_mul_left (a := n)
    rw [Nat.mul_left_comm n 2]
    omega
  have exactLog : s+h = (3^h : Nat).log2+1 := by
    have x := (Nat.log2_lt (Nat.ne_of_gt pos)).mpr lt
    have b : (2:Nat)^(s+h-1) ≤ 3^h := by
      rw [show s+h = s+h-1+1 by omega, Nat.pow_succ] at near
      omega
    have y := (Nat.le_log2 (Nat.ne_of_gt pos)).mpr b
    omega
  exact ⟨exactLog,exponent_bound lt,by rw [Nat.mul_sub]; omega⟩

/-- 下标差 h 只允许一个二次幂倍数。 -/
def shift (h : Nat) := (3^h : Nat).log2+1-h

private def Row (h : Nat) : Prop :=
  let a := 3^h
  let gap := 2^(a.log2+1)-a
  a ≤ 322*gap ∧ ∀ k : Fin 15,
    let x := D 3 k.val
    3 ≤ x → x%2 = 1 → (x/2)*gap < a →
      D 3 (k.val+h) = 2^(shift h)*(x-1)+1 → x = 3 ∧ shift h = 1

private instance (h : Nat) : Decidable (Row h) := by unfold Row; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 18000000 in
private theorem rows : ∀ h : Fin 256, Row h.val := by decide +kernel
#print axioms rows

/-- 一对末位获胜人数相差 2^s 倍时，较小者受到与起点无关的严格上界。 -/
theorem gap (n s : Nat) (hn : 0 < n) (hs : 0 < s)
    (small : J 3 n = n-1) (large : J 3 (2^s*n) = 2^s*n-1) :
    ∃ k h, D 3 k = 2*n+1 ∧ D 3 (k+h) = 2*(2^s*n)+1 ∧
      s+h = (3^h : Nat).log2+1 ∧ h < 2*s ∧ n*(2^(s+h)-3^h) < 3^h := by
  obtain ⟨k,hk,_⟩ := fixed_eq_exists_odd_D n hn small
  obtain ⟨j,hj,_⟩ := fixed_eq_exists_odd_D (2^s*n) (Nat.mul_pos (Nat.pow_pos (by decide)) hn) large
  have order : k < j := by
    apply Nat.lt_of_not_ge
    intro le
    have d := D_mono_iter 3 (by decide) j (k-j)
    rw [Nat.add_sub_of_le le] at d
    have f : 1 < (2:Nat)^s := Nat.one_lt_two_pow (by omega)
    have g := Nat.mul_lt_mul_of_pos_right f hn
    omega
  have e : D 3 (k+(j-k)) = 2*(2^s*n)+1 := by rw [Nat.add_sub_of_le (Nat.le_of_lt order),hj]
  exact ⟨k,j-k,hk,e,constraints n s k _ hn hs hk e⟩

/-- 不限制折半次数。较小的获胜人数若至少为 8^s，折半 s 次就不能重复命中。 -/
theorem size_bound (n s : Nat) (hn : 0 < n) (hs : 0 < s)
    (small : J 3 n = n-1) (large : J 3 (2^s*n) = 2^s*n-1) : n < 8^s := by
  obtain ⟨k,h,_,_,log,lt,ineq⟩ := gap n s hn hs small large
  have p : 3^h < (2:Nat)^(s+h) := by rw [log]; exact Nat.lt_log2_self
  have g := Nat.le_mul_of_pos_right n (Nat.sub_pos_of_lt p)
  have upper := Nat.pow_le_pow_right (show 0 < 2 by decide) (show s+h ≤ 3*s by omega)
  rw [Nat.pow_mul] at upper
  change 2^(s+h) ≤ (8:Nat)^s at upper
  omega

/-- 连续折半 1 到 128 次，两端同时是末位获胜人数的唯一情形是 2 到 1。 -/
theorem both_iff (n s : Nat) (hn : 0 < n) (hs : 0 < s) (cap : s ≤ 128) :
    (J 3 n = n-1 ∧ J 3 (2^s*n) = 2^s*n-1) ↔ n = 1 ∧ s = 1 := by
  constructor
  · rintro ⟨small,large⟩
    obtain ⟨k,h,hk,hj,log,lt,ineq⟩ := gap n s hn hs small large
    have p := rows ⟨h,by omega⟩
    change Row h at p
    unfold Row at p
    dsimp only at p
    rw [log] at ineq
    have bn : n < 322 := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le ineq p.1)
    have lim : k < 15 := by
      apply Nat.lt_of_not_ge
      intro le
      have d := D_mono_iter 3 (by decide) 15 (k-15)
      rw [Nat.add_sub_of_le le,show D 3 15 = 710 by decide] at d
      omega
    have ex : shift h = s := by unfold shift; omega
    have target := p.2 ⟨k,lim⟩
    dsimp only at target
    rw [hk,ex] at target
    have ok := target (by omega) (by omega) (by rw [show (2*n+1)/2 = n by omega]; exact ineq)
      (by rw [hj,show 2*n+1-1 = 2*n by omega,Nat.mul_left_comm (2^s) 2])
    omega
  · rintro ⟨rfl,rfl⟩; decide
#print axioms constraints
#print axioms gap
#print axioms size_bound
#print axioms both_iff

open CollatzIterate in
/-- 连续折半段内任意两次命中都受间隔约束，与之前走过多少步无关。 -/
theorem segment (n b r z i j : Nat) (fac : citer b n = 2^r*z) (pos : 0 < z)
    (lt : i < j) (bound : j ≤ r)
    (first : J 3 (citer (b+i) n) = citer (b+i) n - 1)
    (last : J 3 (citer (b+j) n) = citer (b+j) n - 1) :
    citer (b+j) n < 8^(j-i) ∧
      (j-i ≤ 128 → citer (b+i) n = 2 ∧ citer (b+j) n = 1 ∧ j = i+1) := by
  have atIndex (k : Nat) (le : k ≤ r) : citer (b+k) n = 2^(r-k)*z := by
    apply citer_even_suffix
    rw [fac, ← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le le]
  have between : citer (b+i) n = 2^(j-i)*citer (b+j) n := by
    rw [atIndex i (by omega),atIndex j bound,← Nat.mul_assoc,← Nat.pow_add,
      show j-i+(r-j) = r-i by omega]
  have hn : 0 < citer (b+j) n := by
    rw [atIndex j bound]; exact Nat.mul_pos (Nat.pow_pos (by decide)) pos
  rw [between] at first
  refine ⟨size_bound _ _ hn (by omega) last first, ?_⟩
  intro cap
  obtain ⟨one,step⟩ := (both_iff _ _ hn (by omega) cap).mp ⟨last,first⟩
  exact ⟨by rw [between,one,step], one, by omega⟩
#print axioms segment
end WinnerGap

namespace MixedGap
open CollatzIterate

/-- 逐轮记录标准轨道。o 数“乘三加一再折半”，s 数单独折半。 -/
inductive Walk : Nat → Nat → Nat → Nat → Prop where
  | done (x : Nat) : Walk x 0 0 x
  | odd {x o s y} : x%2 = 1 → Walk ((3*x+1)/2) o s y → Walk x (o+1) s y
  | even {x o s y} : x%2 = 0 → Walk (x/2) o s y → Walk x o (s+1) y

theorem Walk.standard {x o s y : Nat} (p : Walk x o s y) :
    citer (2*o+s) x = y ∧ countOdd (2*o+s) x = o := by
  induction p with
  | done => exact ⟨rfl,rfl⟩
  | @even x o s y he _ ih =>
    rw [← Nat.add_assoc, citer, citer_comm, countOdd, ite_eq_left he, Nat.zero_add, collatz_even he]
    exact ih
  | @odd x o s y ho _ ih =>
    rw [show 2*(o+1)+s = 2*o+s+1+1 by omega, citer, citer_comm, citer, citer_comm,
      countOdd, ite_eq_right (by omega), countOdd, collatz_odd ho,
      ite_eq_left (by omega), Nat.zero_add, collatz_even (by omega), ih.1, ih.2, Nat.add_comm 1]
    exact ⟨rfl,rfl⟩

/-- 每个自然数都可以按此规则走任意指定轮数。 -/
theorem walk_exists (x rounds : Nat) : ∃ o s y, o+s = rounds ∧ Walk x o s y := by
  induction rounds generalizing x with
  | zero => exact ⟨0,0,x,rfl,.done _⟩
  | succ r ih =>
    by_cases h : x%2 = 0
    · obtain ⟨o,s,y,e,p⟩ := ih (x/2)
      exact ⟨o,s+1,y,by omega,.even h p⟩
    · obtain ⟨o,s,y,e,p⟩ := ih ((3*x+1)/2)
      exact ⟨o+1,s,y,by omega,.odd (by omega) p⟩

/-- 同时控制报三递推的上下界及考拉兹终点的偏移量。 -/
private def Bounds (n k o s x : Nat) :=
  2*x+1 ≤ D 3 (k+o) ∧ D 3 (k+o) ≤ 2^s*(2*x+1) ∧
    2^o*2^s*(x+1) ≤ 3^o*(n+2^s)

private theorem pair {n k o s x : Nat} (b : Bounds n k o s x) (odd : x%2 = 1) :
    Bounds n k (o+1) s ((3*x+1)/2) := by
  obtain ⟨lo,hi,z⟩ := b
  have y := Nat.mul_le_mul_left (2^s) (show 3*(2*x+1) ≤ 2*(2*((3*x+1)/2)+1) by omega)
  rw [Nat.mul_left_comm (2^s) 3, Nat.mul_left_comm (2^s) 2] at y
  unfold Bounds
  rw [← Nat.add_assoc, show D 3 (k+o+1) = (3*D 3 (k+o)+1)/2 by rfl]
  refine ⟨by omega,by omega,?_⟩
  have eq : 2^o.succ*2^s*((3*x+1)/2+1) = 3*(2^o*2^s*(x+1)) := by
    rw [Nat.pow_succ, Nat.mul_comm (2^o) 2, Nat.mul_assoc 2, Nat.mul_assoc 2,
        Nat.mul_left_comm 2, show 2*((3*x+1)/2+1) = 3*(x+1) by omega]
    ac_rfl
  rw [eq, Nat.pow_succ, Nat.mul_comm (3^o) 3, Nat.mul_assoc 3 (3^o)]
  exact Nat.mul_le_mul_left 3 z

private theorem half {n k o s x : Nat} (b : Bounds n k o s x) (even : x%2 = 0) :
    Bounds n k o (s+1) (x/2) := by
  obtain ⟨lo,hi,z⟩ := b
  have a := Nat.mul_le_mul_left (2^s) (show 2*x+1 ≤ 2*(2*(x/2)+1) by omega)
  unfold Bounds
  rw [Nat.pow_succ, Nat.mul_assoc (2^s) 2]
  refine ⟨by omega, Nat.le_trans hi a, ?_⟩
  have up := Nat.mul_le_mul_right (2^s) (Nat.pow_le_pow_left (by decide : 2 ≤ 3) o)
  have eq : 2^o*(2^s*2)*(x/2+1) = 2^o*2^s*(x+1) + 2^o*2^s := by
    rw [← Nat.mul_assoc, Nat.mul_assoc _ 2, show 2*(x/2+1) = (x+1)+1 by omega, Nat.mul_add _ (x+1),Nat.mul_one]
  rw [eq, show n+2^s*2 = n+2^s+2^s by omega, Nat.mul_add (3^o) (n+2^s)]
  exact Nat.add_le_add z up


private theorem track {x o s y n k a b : Nat} (p : Walk x o s y) (hx : 0 < x)
    (inv : Bounds n k a b x) : 0 < y ∧ Bounds n k (a+o) (b+s) y := by
  induction p generalizing a b with
  | done => exact ⟨hx,inv⟩
  | odd h _ ih =>
    rw [show ∀ o : Nat, a+(o+1) = a+1+o from fun _ => by omega]
    exact ih (by omega) (pair inv h)
  | even h _ ih =>
    rw [show ∀ s : Nat, b+(s+1) = b+1+s from fun _ => by omega]
    exact ih (by omega) (half inv h)

private theorem stretch (k h : Nat) :
    D 3 k * 3^h ≤ D 3 (k+h) * 2^h ∧ D 3 (k+h) * 2^h < (D 3 k+1)*3^h := by
  have e := D_three_recover k h
  exact ⟨(Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mp (Nat.le_of_eq e.symm),
    (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mp (Nat.lt_succ_of_le (Nat.le_of_eq e))⟩


/-- 只要两端都命中，任意长度的混合路径也受单独折半次数限制。 -/
theorem mixed_bound {n o s y : Nat} (p : Walk n o s y) (hn : 0 < n) (hs : 0 < s)
    (start : J 3 n = n-1) (finish : J 3 y = y-1) :
    ∃ h < 2*s, 3^h < (2:Nat)^(s+h) ∧ (2*n+1)*2^(s+h) < 2*3^h*(n+2^s) := by
  obtain ⟨k,hk,_⟩ := fixed_eq_exists_odd_D n hn start
  have init : Bounds n k 0 0 n := by simp [Bounds,hk]
  obtain ⟨hy,b⟩ := track p hn init
  rw [Nat.zero_add,Nat.zero_add] at b
  obtain ⟨blo,bhi,c⟩ := b
  obtain ⟨j,hj,_⟩ := fixed_eq_exists_odd_D y hy finish
  have le : j ≤ k+o := by
    apply Nat.le_of_not_gt
    intro lt
    have d := D_mono_iter 3 (by decide) (k+o+1) (j-(k+o+1))
    rw [Nat.add_sub_of_le lt] at d
    have := D_succ_ge 3 (by decide) (k+o)
    omega
  let h := k+o-j
  have step := stretch j h
  rw [show j+h = k+o by unfold h; omega, hj] at step
  have lo : 3^h < (2:Nat)^(s+h) := by
    have g := Nat.le_trans step.1 (Nat.mul_le_mul_right (2^h) bhi)
    rw [Nat.mul_comm (2^s),Nat.mul_assoc,← Nat.pow_add] at g
    apply Nat.lt_of_le_of_ne (Nat.le_of_mul_le_mul_left g (by omega))
    intro eq
    have odd : (3^h)%2 = 1 := by rw [Nat.pow_mod]; simp
    rw [eq, show s+h = (s+h-1)+1 by omega, Nat.pow_succ] at odd
    omega
  have cap := WinnerGap.exponent_bound lo
  refine ⟨h,cap,lo,?_⟩
  have a := (stretch k o).1
  rw [hk] at a
  have hi := step.2
  rw [show 2*y+1+1 = 2*(y+1) by omega] at hi
  apply Nat.lt_of_mul_lt_mul_right (a := 3^o)
  calc
    (2*n+1)*2^(s+h)*3^o = (2*n+1)*3^o*2^(s+h) := by ac_rfl
    _ ≤ D 3 (k+o)*2^o*2^(s+h) := Nat.mul_le_mul_right (2^(s+h)) a
    _ = D 3 (k+o)*2^h*(2^o*2^s) := by rw [Nat.pow_add]; ac_rfl
    _ < 2*(y+1)*3^h*(2^o*2^s) := Nat.mul_lt_mul_of_pos_right hi (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    _ = 2*3^h*(2^o*2^s*(y+1)) := by ac_rfl
    _ ≤ 2*3^h*(3^o*(n+2^s)) := Nat.mul_le_mul_left _ c
    _ = 2*3^h*(n+2^s)*3^o := by ac_rfl


private theorem small_candidates {n o s y : Nat} (p : Walk n o s y) (hn : 2 < n)
    (hs : 0 < s) (cap : s ≤ 3) (start : J 3 n = n-1) (finish : J 3 y = y-1) :
    n = 13 ∨ n = 20 ∨ n = 46 := by
  obtain ⟨h,hb,lo,hi⟩ := mixed_bound p (by omega) hs start finish
  have lim : n < 140 := by
    have cases : s = 1 ∨ s = 2 ∨ s = 3 := by omega
    have hc : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 := by omega
    rcases cases with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.pow_succ,Nat.pow_zero] at lo hi <;> omega
  obtain ⟨k,hk,_⟩ := fixed_eq_exists_odd_D n (by omega) start
  have small : k < 13 := by
    apply Nat.lt_of_not_ge
    intro le
    have x := D_mono_iter 3 (by decide) 13 (k-13)
    rw [Nat.add_sub_of_le le,show D 3 13 = 315 by decide] at x
    omega
  have tab : ∀ i : Fin 13, 5 < D 3 i.val → D 3 i.val%2 = 1 →
      D 3 i.val = 27 ∨ D 3 i.val = 41 ∨ D 3 i.val = 93 := by decide +kernel
  have hz := tab ⟨k,small⟩ (by dsimp only; omega) (by dsimp only; omega)
  dsimp only at hz
  omega


/-- 起点大于 2 且末位获胜时，任意多轮奇数操作夹着一至三次单独折半，只有 46 到 20 能再获胜。 -/
theorem three_halves_iff {n o s y : Nat} (p : Walk n o s y) (hn : 2 < n)
    (hs : 0 < s) (cap : s ≤ 3) (start : J 3 n = n-1) :
    J 3 y = y-1 ↔ n = 46 ∧ o = 3 ∧ s = 3 ∧ y = 20 := by
  constructor
  · intro finish
    rcases small_candidates p hn hs cap start finish with rfl | rfl | rfl
    all_goals clear hn start
    all_goals repeat' first
      | omega
      | contradiction
      | cases ‹Walk _ _ _ _›
  · rintro ⟨_,_,_,rfl⟩; decide

/-- 等价条件确有对应的标准九步轨道，避免只有必要条件。 -/
theorem realized : Walk 46 3 3 20 ∧ J 3 46 = 45 ∧ J 3 20 = 19 ∧
    citer 9 46 = 20 ∧ (∀ i : Fin 8, J 3 (citer (i.val+1) 46) ≠ citer (i.val+1) 46-1) := by
  refine ⟨?_,by decide,by decide,by decide,by decide +kernel⟩
  exact .even (by decide) (.odd (by decide) (.odd (by decide) (.odd (by decide)
    (.even (by decide) (.even (by decide) (.done _))))))
#print axioms Walk.standard
#print axioms walk_exists
#print axioms mixed_bound
#print axioms three_halves_iff
#print axioms realized

end MixedGap

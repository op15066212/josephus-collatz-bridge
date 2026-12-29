import CollatzC
import Mathlib.Data.List.Rotate
import JnextC

/-! # 加速奇偶词的系数与轮转最小值

论文位 1 是加速奇步，展开为经典奇步加偶步；论文位 0 只展开为经典偶步。
经典词沿用 CollatzC 的布尔约定：偶为 true，奇为 false。
-/
namespace CollatzShortcut

open CollatzIterate
/-- 将论文奇偶词展开为经典奇偶词。 -/
def expand : List Bool → List Bool
  | [] => []
  | false :: w => true :: expand w
  | true :: w => false :: true :: expand w

/-- 加速奇步数等于展开后的经典奇步数。 -/
theorem countOdd_expand (w : List Bool) :
    (expand w).countP (fun b => !b) = w.countP id := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [expand, ih]

/-- 每个加速位恰好贡献一个经典偶步。 -/
theorem countEven_expand (w : List Bool) :
    (expand w).countP id = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [expand, ih]

/-- 论文位置和式 C 的递推：每走一位，尾部各项的 2 指数增加 1。 -/
def coefficient : List Bool → Nat
  | [] => 0
  | false :: w => 2 * coefficient w
  | true :: w => 3 ^ w.countP id + 2 * coefficient w


/-- 拼接加速词时，前缀系数乘后缀奇步因子，后缀系数乘前缀长度因子。 -/
theorem coefficient_append (u v : List Bool) :
    coefficient (u ++ v) =
      3 ^ v.countP id * coefficient u + 2 ^ u.length * coefficient v := by
  induction u with
  | nil => simp [coefficient]
  | cons b u ih =>
      cases b <;> simp [coefficient, List.countP_append, ih, Nat.pow_succ,
        Nat.pow_add, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      ac_rfl

/-- 将相邻的 `01` 换为 `10`，论文位置和严格增加前缀长度与后缀重量确定的正量。 -/
theorem coefficient_swap (u v : List Bool) :
    coefficient (u ++ [false, true] ++ v) =
      coefficient (u ++ [true, false] ++ v) +
        2 ^ u.length * 3 ^ v.countP id := by
  simp only [coefficient_append, List.length_append]
  simp [coefficient, Nat.pow_succ, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm,
    Nat.add_comm, Nat.add_left_comm]
  omega

/-- 同一加速词的系数等于展开后用现有经典公式算出的系数。 -/
theorem coefficient_eq_cSum (w : List Bool) : coefficient w = CollatzC.cSum (expand w) := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [coefficient, expand, CollatzC.cSum, countOdd_expand, ih]

/-- `10 → 01` 保持长度。 -/
theorem swap_length (u v : List Bool) :
    (u ++ [true, false] ++ v).length = (u ++ [false, true] ++ v).length := by simp
/-- `10 → 01` 保持 true 的数量。 -/
theorem swap_count (u v : List Bool) :
    (u ++ [true, false] ++ v).countP id =
      (u ++ [false, true] ++ v).countP id := by simp [List.countP_append]

/-- `10 → 01` 严格增加系数。 -/
theorem coefficient_swap_strict (u v : List Bool) :
    coefficient (u ++ [true, false] ++ v) <
      coefficient (u ++ [false, true] ++ v) := by
  rw [coefficient_swap]
  have hp : 0 < 2 ^ u.length := Nat.pow_pos (by decide)
  have hq : 0 < 3 ^ v.countP id := Nat.pow_pos (by decide)
  exact Nat.lt_add_of_pos_right (Nat.mul_pos hp hq)

/-- 错误方向 `01 → 10` 的系数损失至少为前缀因子 `2^|u|`。 -/
theorem coefficient_swap_loss_lower_bound (u v : List Bool) :
    2 ^ u.length ≤
      coefficient (u ++ [false, true] ++ v) - coefficient (u ++ [true, false] ++ v) := by
  rw [coefficient_swap]
  apply Nat.le_sub_of_add_le
  have hp : 0 < 3 ^ v.countP id := Nat.pow_pos (by decide)
  have hmul : 2 ^ u.length ≤ 2 ^ u.length * 3 ^ v.countP id :=
    Nat.le_mul_of_pos_right _ hp
  simpa [Nat.add_comm] using
    Nat.add_le_add_right hmul (coefficient (u ++ [true, false] ++ v))




private theorem scores_ne_nil (w : List Bool) :
    w.cyclicPermutations.map coefficient ≠ [] := by
  intro h
  have hm : coefficient w ∈ w.cyclicPermutations.map coefficient :=
    List.mem_map.mpr ⟨w, List.mem_cyclicPermutations_self w, rfl⟩
  rw [h] at hm
  exact List.not_mem_nil hm

/-- 全 `false` 词的系数为零。 -/
theorem coefficient_replicate_false (a : Nat) :
    coefficient (List.replicate a false) = 0 := by
  induction a with
  | zero => rfl
  | succ a ih => simp [List.replicate_succ, coefficient, ih]

/-- 全 `true` 词的递推闭式：系数加上 `2^b` 等于 `3^b`。 -/
theorem coefficient_replicate_true_add (b : Nat) :
    coefficient (List.replicate b true) + 2 ^ b = 3 ^ b := by
  induction b with
  | zero => simp [coefficient]
  | succ b ih =>
      simp [List.replicate_succ, coefficient, List.countP_replicate, Nat.pow_succ] at *
      omega

/-- 全 `true` 词的系数闭式。 -/
theorem coefficient_replicate_true (b : Nat) :
    coefficient (List.replicate b true) = 3 ^ b - 2 ^ b := by
  have h := coefficient_replicate_true_add b
  omega

/-- 线性排序词 `0^a1^b` 的系数闭式。 -/
theorem coefficient_sorted_word (a b : Nat) :
    coefficient (List.replicate a false ++ List.replicate b true) =
      2 ^ a * (3 ^ b - 2 ^ b) := by
  rw [coefficient_append, coefficient_replicate_true, coefficient_replicate_false]
  simp [List.countP_replicate]

/-- 加速词的轮转最小值；空词的唯一轮转是自身，故取 0。 -/
def minCoefficient (w : List Bool) : Nat :=
  (w.cyclicPermutations.map coefficient).min (scores_ne_nil w)

/-- 最小值由某一轮转达到，且不大于任一轮转。 -/
theorem minCoefficient_spec (w : List Bool) :
    (∃ v, v ~r w ∧ coefficient v = minCoefficient w) ∧
      (∀ v, v ~r w → minCoefficient w ≤ coefficient v) := by
  have h := List.min?_eq_some_iff.mp (List.min?_eq_some_min (scores_ne_nil w))
  obtain ⟨v, hv, he⟩ := List.mem_map.mp h.1
  exact ⟨⟨v, List.mem_cyclicPermutations_iff.mp hv, he⟩,
    fun u hu => h.2 _ (List.mem_map.mpr ⟨u, List.mem_cyclicPermutations_iff.mpr hu, rfl⟩)⟩

/-- 同一个轮转类给出同一个最小值。 -/
theorem minCoefficient_eq_of_rotated {u w : List Bool} (h : u ~r w) :
    minCoefficient u = minCoefficient w := by
  obtain ⟨⟨v, hv, he⟩, hl⟩ := minCoefficient_spec u
  obtain ⟨⟨z, hz, he'⟩, hl'⟩ := minCoefficient_spec w
  exact Nat.le_antisymm (he' ▸ hl z (hz.trans h.symm)) (he ▸ hl' v (hv.trans h))

/-- 同长同重量不足以决定轮转最小值：`0101` 与 `1100` 的值不同。 -/
theorem minCoefficient_same_shape_counterexample :
    [false, true, false, true].length = [true, true, false, false].length ∧
    [false, true, false, true].countP id = [true, true, false, false].countP id ∧
    minCoefficient [false, true, false, true] ≠
      minCoefficient [true, true, false, false] := by
  decide

example : minCoefficient [false, true, false, true] = 7 := by decide
example : minCoefficient [true, true, false, false] = 5 := by decide
-- 逐位取反不是展开。
example : coefficient [true, false, true, false] ≠
    CollatzC.cSum [false, true, false, true] := by decide

/-- 加速编码可由其标准奇偶展开唯一解码。 -/
theorem expand_injective : Function.Injective expand := by
  intro u v h
  induction u generalizing v with
  | nil =>
      cases v with
      | nil => rfl
      | cons b v => cases b <;> simp [expand] at h
  | cons b u ih =>
      cases b with
      | false =>
          cases v with
          | nil => simp [expand] at h
          | cons c v =>
              cases c with
              | false =>
                  simp only [expand, List.cons.injEq] at h
                  exact congrArg (List.cons false) (ih h.2)
              | true => simp [expand] at h
      | true =>
          cases v with
          | nil => simp [expand] at h
          | cons c v =>
              cases c with
              | false => simp [expand] at h
              | true =>
                  simp only [expand, List.cons.injEq] at h
                  exact congrArg (List.cons true) (ih h.2.2)

/-- 标准奇偶模式匹配时，
  修正系数等于加速字的系数。模式相等仍是显式前提。 -/
theorem cOf_eq_coefficient_of_expanded_pattern (w : List Bool) (n : Nat)
    (h : CollatzIterate.pattern (expand w).length n = expand w) :
    CollatzC.cOf (expand w).length n = coefficient w := by
  rw [CollatzC.cOf_eq_cSum, h, ← coefficient_eq_cSum]

/-- 对每个奇数起点，
  一个约瑟夫步恰等于两个考拉兹步；这两位奇偶信息是一个加速奇数步的展开。 -/
theorem odd_step_accelerated_block (x : Nat) (h : x % 2 = 1) :
    JnextC.jiter 1 x = CollatzIterate.citer 2 x ∧
    CollatzIterate.pattern 2 x = expand [true] ∧
    CollatzC.cOf 2 x = coefficient [true] := by
  have hj : JnextC.jiter 1 x = CollatzIterate.citer 2 x := by
    change JosephusW.jnext x = CollatzIterate.collatz (CollatzIterate.collatz x)
    exact JnextC.jnext_odd x h
  have hnext : (3 * x + 1) % 2 = 0 := by omega
  have hp : CollatzIterate.pattern 2 x = expand [true] := by
    simp [CollatzIterate.pattern, CollatzIterate.collatz_odd h, hnext,
      show (x % 2 == 0) = false by simp [h], expand]
  have hc := cOf_eq_coefficient_of_expanded_pattern [true] x hp
  exact ⟨hj, hp, hc⟩


private theorem jiter_shift_local (i x : Nat) :
    JnextC.jiter i (JosephusW.jnext x) = JnextC.jiter (i + 1) x := by
  induction i with
  | zero => rfl
  | succ i ih =>
      change JosephusW.jnext (JnextC.jiter i (JosephusW.jnext x)) =
        JosephusW.jnext (JnextC.jiter (i + 1) x)
      rw [ih]

private theorem pattern_two_step (n x : Nat) :
    CollatzIterate.pattern (n + 2) x =
      (x % 2 == 0) :: ((CollatzIterate.collatz x) % 2 == 0) ::
        CollatzIterate.pattern n (CollatzIterate.collatz (CollatzIterate.collatz x)) := by
  cases n <;> rfl

/-- 含 k 个奇数状态的约瑟夫前缀展开为 k 个标准考拉兹奇偶步块。 -/
theorem collatz_pattern_odd_prefix (k x : Nat) (h : 2 ^ k ∣ x + 1) :
    CollatzIterate.pattern (2 * k) x = expand (List.replicate k true) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
      have hp := (JnextC.jiter_odd_prefix_iff (k + 1) x).mpr h
      have ho : x % 2 = 1 := hp 0 (by omega)
      have htail : ∀ i < k, JnextC.jiter i (JosephusW.jnext x) % 2 = 1 := by
        intro i hi
        rw [jiter_shift_local]
        exact hp (i + 1) (by omega)
      have hj : 2 ^ k ∣ JosephusW.jnext x + 1 :=
        (JnextC.jiter_odd_prefix_iff k (JosephusW.jnext x)).mp htail
      have htwo : CollatzIterate.collatz (CollatzIterate.collatz x) = JosephusW.jnext x :=
        (JnextC.jnext_odd x ho).symm
      have he : (CollatzIterate.collatz x) % 2 = 0 := by
        rw [CollatzIterate.collatz_odd ho]
        omega
      rw [show 2 * (k + 1) = (2 * k) + 2 by omega]
      rw [pattern_two_step, show (x % 2 == 0) = false by simp [ho],
        show (CollatzIterate.collatz x % 2 == 0) = true by simp [he], htwo]
      rw [ih (JosephusW.jnext x) hj]
      simp [expand, List.replicate_succ]

/-- 全奇约瑟夫前缀的修正项就是加速字的系数。 -/
theorem cOf_odd_prefix (k x : Nat) (h : 2 ^ k ∣ x + 1) :
    CollatzC.cOf (2 * k) x = coefficient (List.replicate k true) := by
  have hpat := collatz_pattern_odd_prefix k x h
  have hlen : (expand (List.replicate k true)).length = 2 * k := by
    rw [← hpat]
    exact CollatzIterate.pattern_length x (2 * k)
  have hc := cOf_eq_coefficient_of_expanded_pattern (List.replicate k true) x (by
    rw [hlen]
    exact hpat)
  simpa [hlen] using hc

/-- 在全奇前缀上，约瑟夫字、轨道值和考拉兹字相符。 -/
theorem odd_prefix_exchange (k x : Nat) (h : 2 ^ k ∣ x + 1) :
    JnextC.josephusPattern k x = List.replicate k true ∧
      JnextC.jiter k x = CollatzIterate.citer (2 * k) x ∧
      CollatzIterate.pattern (2 * k) x = expand (List.replicate k true) := by
  exact ⟨(JnextC.josephusPattern_odd_prefix_iff k x).mpr h,
    JnextC.jiter_eq_citer_two_mul_of_dvd k x h,
    collatz_pattern_odd_prefix k x h⟩

section ParityObstruction

open JnextC CollatzIterate JosephusW

/-- 奇数输入走两步考拉兹，偶数输入走一步。 -/
def step (x : Nat) : Nat :=
  if x % 2 = 1 then citer 2 x else citer 1 x



/-- 一步的整数化（奇数分支）：`2 * step n = 3 * n + 1`。

奇数输入走两步 Collatz 得 `(3n+1)/2`，把 2 提出来就是它。
这条与下面偶数分支一起，是「step 在余数类上仿射」的归纳地基（2026-12-06）。 -/
theorem two_mul_step_odd (n : Nat) (h : n % 2 = 1) : 2 * step n = 3 * n + 1 := by
  have h1 : collatz n = 3 * n + 1 := collatz_odd h
  have h2 : (3 * n + 1) % 2 = 0 := by omega
  have hstep : citer 2 n = (3 * n + 1) / 2 := by
    show collatz (collatz n) = (3 * n + 1) / 2
    rw [h1]
    exact collatz_even h2
  rw [step, ite_eq_left h, hstep]
  have hdm := Nat.div_add_mod (3 * n + 1) 2
  omega

/-- 一步的整数化（偶数分支）：`2 * step n = n`。 -/
theorem two_mul_step_even (n : Nat) (h : n % 2 = 0) : 2 * step n = n := by
  have hstep : citer 1 n = n / 2 := by
    show collatz n = n / 2
    exact collatz_even h
  rw [step, ite_eq_right (by omega), hstep]
  have hdm := Nat.div_add_mod n 2
  omega


/-- 前 k 步里奇数输入的次数。 -/
def stepOddCount : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => stepOddCount k n + (if (step^[k]) n % 2 = 1 then 1 else 0)

/-- 前 k 步里偶数输入的次数。 -/
def stepEvenCount : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => stepEvenCount k n + (if (step^[k]) n % 2 = 1 then 0 else 1)

/-- 次数不超过步数。 -/
theorem stepOddCount_le (k n : Nat) : stepOddCount k n ≤ k := by
  induction k with
  | zero => simp [stepOddCount]
  | succ k ih =>
    simp only [stepOddCount]
    split <;> omega

/-- 奇偶次数互补：加起来正好是步数。 -/
theorem stepOddCount_add_evenCount (k n : Nat) :
    stepOddCount k n + stepEvenCount k n = k := by
  induction k with
  | zero => simp [stepOddCount, stepEvenCount]
  | succ k ih =>
    simp only [stepOddCount, stepEvenCount]
    split <;> omega

/-- 让 `2^k * step^k n = 3^o * n + stepLift k n` 成立的修正项。 -/
def stepLift : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => if (step^[k]) n % 2 = 1 then 3 * stepLift k n + 2 ^ k else stepLift k n

/-- **step 的类内仿射地基**：`2^k * step^[k] n = 3^(奇数次数) * n + 修正项`。 -/
theorem step_pow_affine (k n : Nat) :
    2 ^ k * (step^[k]) n = 3 ^ (stepOddCount k n) * n + stepLift k n := by
  induction k with
  | zero => simp [stepOddCount, stepLift]
  | succ k ih =>
    have hstep : (step^[k + 1]) n = step ((step^[k]) n) := Function.iterate_succ_apply' step k n
    by_cases h : (step^[k]) n % 2 = 1
    · have hs : 2 * step ((step^[k]) n) = 3 * ((step^[k]) n) + 1 := two_mul_step_odd _ h
      have ho : stepOddCount (k + 1) n = stepOddCount k n + 1 := by simp [stepOddCount, h]
      have hl : stepLift (k + 1) n = 3 * stepLift k n + 2 ^ k := by simp [stepLift, h]
      rw [hstep, ho, hl, Nat.pow_succ, Nat.mul_assoc, hs, Nat.mul_add]
      rw [show 2 ^ k * (3 * ((step^[k]) n)) = 3 * (2 ^ k * ((step^[k]) n)) by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ k) 3, Nat.mul_assoc]]
      rw [ih, Nat.pow_succ]
      rw [show 3 ^ stepOddCount k n * 3 * n = 3 * (3 ^ stepOddCount k n * n) by
        rw [← Nat.mul_assoc, Nat.mul_comm (3 ^ stepOddCount k n) 3, Nat.mul_assoc]]
      omega
    · have h0 : (step^[k]) n % 2 = 0 := by omega
      have hs : 2 * step ((step^[k]) n) = (step^[k]) n := two_mul_step_even _ h0
      have ho : stepOddCount (k + 1) n = stepOddCount k n := by simp [stepOddCount, h]
      have hl : stepLift (k + 1) n = stepLift k n := by simp [stepLift, h]
      rw [hstep, ho, hl, Nat.pow_succ, Nat.mul_assoc, hs, ih]

/-- 高出 `2^k` 的块不改变奇偶（k ≥ 1）。 -/
theorem mod_two_add_mul_pow (k q x : Nat) (hk : 0 < k) :
    (2 ^ k * q + x) % 2 = x % 2 := by
  have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rcases k with _ | k
    · omega
    · simp [Nat.pow_succ']
  have hA : 2 * 2 ^ (k - 1) * q = (2 ^ (k - 1) * q) * 2 := by
    rw [Nat.mul_assoc, Nat.mul_comm]
  rw [h2, hA, Nat.add_comm, Nat.add_mul_mod_self_right]

/-- **模减半一步**（2026-12-06）：高出 `2^k` 的块被折半，斜率由 x 的奇偶决定。

`step (2^k * q + x) = 2^(k-1) * (x 奇则 3，偶则 1) * q + step x`（k ≥ 1）。
这是「前 k 步奇偶模式由 x mod 2^k 决定」的核心：奇偶不变由 `mod_two_add_mul_pow` 给，仿射部分在这里。 -/
theorem step_add_mul_pow (k q x : Nat) (hk : 0 < k) :
    step (2 ^ k * q + x) = 2 ^ (k - 1) * (if x % 2 = 1 then 3 else 1) * q + step x := by
  have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rcases k with _ | k
    · omega
    · simp [Nat.pow_succ']
  have hpar : (2 ^ k * q + x) % 2 = x % 2 := mod_two_add_mul_pow k q x hk
  by_cases hx : x % 2 = 1
  · have hodd : (2 ^ k * q + x) % 2 = 1 := by rw [hpar, hx]
    have e1 := two_mul_step_odd _ hodd
    have e2 := two_mul_step_odd x hx
    have hcore : 3 * (2 * 2 ^ (k - 1) * q) = 2 * (2 ^ (k - 1) * 3 * q) := by
      rw [Nat.mul_assoc 2 (2 ^ (k - 1)) q, Nat.mul_comm (2 ^ (k - 1)) 3,
          Nat.mul_assoc 3 (2 ^ (k - 1)) q]
      omega
    rw [ite_eq_left hx]
    refine Nat.mul_left_cancel (by decide : (0 : Nat) < 2) ?_
    have hL : 3 * (2 * 2 ^ (k - 1) * q + x) = 3 * (2 * 2 ^ (k - 1) * q) + 3 * x := Nat.mul_add _ _ _
    have hR : 2 * (2 ^ (k - 1) * 3 * q + step x) = 2 * (2 ^ (k - 1) * 3 * q) + 2 * step x := Nat.mul_add _ _ _
    rw [e1, h2, hL, hR, e2, hcore]
    omega
  · have h0 : x % 2 = 0 := by omega
    have heven : (2 ^ k * q + x) % 2 = 0 := by rw [hpar, h0]
    have e1 := two_mul_step_even _ heven
    have e2 := two_mul_step_even x h0
    rw [ite_eq_right hx]
    refine Nat.mul_left_cancel (by decide : (0 : Nat) < 2) ?_
    rw [e1, h2, Nat.mul_assoc 2 (2 ^ (k - 1)) q, Nat.mul_one (2 ^ (k - 1))]
    have hR : 2 * (2 ^ (k - 1) * q + step x) = 2 * (2 ^ (k - 1) * q) + 2 * step x := Nat.mul_add _ _ _
    rw [hR, e2]

/-- 奇偶计数的移位一致：从 n 起数 k+1 步 = 先记 n 的奇偶，再从 step n 起数 k 步。 -/
theorem stepOddCount_succ_shift (k n : Nat) :
    stepOddCount (k + 1) n = (if n % 2 = 1 then 1 else 0) + stepOddCount k (step n) := by
  induction k generalizing n with
  | zero =>
    rw [Nat.zero_add]
    simp [stepOddCount]
    rfl
  | succ k ih =>
    have hiter : (step^[k + 1]) n = (step^[k]) (step n) := by
      rw [Function.iterate_succ_apply]
    rw [show stepOddCount (k + 1 + 1) n = stepOddCount (k + 1) n + (if (step^[k + 1]) n % 2 = 1 then 1 else 0) from rfl]
    rw [show stepOddCount (k + 1) (step n) = stepOddCount k (step n) + (if (step^[k]) (step n) % 2 = 1 then 1 else 0) from rfl]
    rw [ih n, hiter]
    ac_rfl
/-- 只要每次输入都是奇数，加速考拉兹迭代与约瑟夫迭代就一致。 -/
theorem step_iterate_eq_jiter_of_odd_prefix (k x : Nat)
    (h : ∀ i < k, jiter i x % 2 = 1) : (step^[k]) x = jiter k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (fun i hi => h i (by omega))]
    change step (jiter k x) = jnext (jiter k x)
    have ho := h k (by omega)
    rw [step, ite_eq_left ho, jnext_odd _ ho]
    rfl

/-- 从同一个正整数出发，首个偶数状态终止一致性。
  分叉下标由 `x + 1` 的二进赋值确定。
  下一项约瑟夫值是加速考拉兹值的三倍。 -/
theorem exists_first_orbit_split {x : Nat} (hx : 0 < x) :
    ∃ k, (2 ^ k ∣ x + 1) ∧ ¬(2 ^ (k + 1) ∣ x + 1) ∧
      (∀ i < k, jiter i x % 2 = 1) ∧ jiter k x % 2 = 0 ∧
      (∀ i ≤ k, (step^[i]) x = jiter i x) ∧
      jiter (k + 1) x = 3 * (step^[k + 1]) x ∧
      (step^[k + 1]) x < jiter (k + 1) x := by
  have scan (b : Nat) :
      (∃ k < b, jiter k x % 2 = 0 ∧ ∀ i < k, jiter i x % 2 = 1) ∨
        (∀ i < b, jiter i x % 2 = 1) := by
    induction b with
    | zero => exact Or.inr (fun i hi => (Nat.not_lt_zero i hi).elim)
    | succ b ih =>
      rcases ih with ⟨k, hkb, he, ho⟩ | ho
      · exact Or.inl ⟨k, Nat.lt_succ_of_lt hkb, he, ho⟩
      · rcases Nat.mod_two_eq_zero_or_one (jiter b x) with he | hb
        · exact Or.inl ⟨b, Nat.lt_succ_self b, he, ho⟩
        · exact Or.inr (fun i hi => by
            rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h | h
            · exact h.symm ▸ hb
            · exact ho i h)
  have hex : ∃ k < x + 1, jiter k x % 2 = 0 ∧ ∀ i < k, jiter i x % 2 = 1 := by
    rcases scan (x + 1) with h | h
    · exact h
    · have hd := (jiter_odd_prefix_iff (x + 1) x).mp h
      have hle := Nat.le_of_dvd (Nat.succ_pos x) hd
      exact (Nat.not_le_of_gt (Nat.lt_two_pow_self (n := x + 1)) hle).elim
  obtain ⟨k, _, he, ho⟩ := hex
  have hagree (i : Nat) (hi : i ≤ k) : (step^[i]) x = jiter i x :=
    step_iterate_eq_jiter_of_odd_prefix i x (fun j hj => ho j (by omega))
  have hpos (i : Nat) : 0 < jiter i x := by
    induction i with
    | zero => exact hx
    | succ i ih =>
      have hs := two_jnext (jiter i x)
      change 0 < jnext (jiter i x)
      omega
  have hstep : (step^[k + 1]) x = jiter k x / 2 := by
    rw [Function.iterate_succ_apply', hagree k le_rfl, step, ite_eq_right (by omega)]
    change collatz (jiter k x) = _
    exact collatz_even he
  have hscale : jiter (k + 1) x = 3 * (step^[k + 1]) x := by
    change jnext (jiter k x) = _
    rw [jnext_even _ he, hstep, collatz_even he]
  have hd := (jiter_odd_prefix_iff k x).mp ho
  have hnext : ¬(2 ^ (k + 1) ∣ x + 1) := by
    intro h
    have hk := (jiter_odd_prefix_iff (k + 1) x).mpr h k (Nat.lt_succ_self k)
    omega
  refine ⟨k, hd, hnext, ho, he, hagree, hscale, ?_⟩
  have hp := hpos k
  omega

/-- Every positive start has exactly one first even Jnext state. Its
index is the unique k whose prefix is all odd and whose k-th Jnext state is even. -/
theorem unique_first_even_split_index {x : Nat} (hx : 0 < x) :
    ∃! k, 2 ^ k ∣ x + 1 ∧ JnextC.jiter k x % 2 = 0 := by
  obtain ⟨k, hdiv, _, _, heven, _, _, _⟩ := exists_first_orbit_split hx
  refine ⟨k, ⟨hdiv, heven⟩, ?_⟩
  intro l hl
  exact (JnextC.first_even_split_index_unique hdiv heven hl.1 hl.2).symm

/-- The unique first-even split also has a unique exact affine endpoint:
2^k*(jiter k x+1)=3^k*(x+1). -/
theorem unique_first_even_split_affine_endpoint {x : Nat} (hx : 0 < x) :
    ∃! k, 2 ^ k ∣ x + 1 ∧ JnextC.jiter k x % 2 = 0 ∧
      2 ^ k * (JnextC.jiter k x + 1) = 3 ^ k * (x + 1) := by
  obtain ⟨k, hdiv, _, _, heven, _, _, _⟩ := exists_first_orbit_split hx
  have hodd := (JnextC.jiter_odd_prefix_iff k x).2 hdiv
  have hend := JnextC.jiter_add_one_of_odd_prefix hodd
  refine ⟨k, ⟨hdiv, heven, hend⟩, ?_⟩
  intro l hl
  have heq := (JnextC.first_even_split_index_unique hdiv heven hl.1 hl.2.1).symm
  subst l
  rfl
/-- The unique first-even split gives the exact quotient state, affine endpoint,
and successor relation in the standard Collatz clock. -/
theorem unique_first_even_split_affine_and_successor {x : Nat} (hx : 0 < x) :
    ∃! k, 2 ^ k ∣ x + 1 ∧ JnextC.jiter k x % 2 = 0 ∧
      2 ^ k * (JnextC.jiter k x + 1) = 3 ^ k * (x + 1) ∧
      JnextC.jiter k x = (3 ^ k * (x + 1)) / 2 ^ k - 1 ∧
      JnextC.jiter (k + 1) x = 3 * CollatzIterate.citer (2 * k + 1) x := by
  obtain ⟨k, ⟨hdiv, heven, hend⟩, _⟩ :=
    unique_first_even_split_affine_endpoint hx
  have hodd := (JnextC.jiter_odd_prefix_iff k x).2 hdiv
  have hquot := JnextC.jiter_prefix_as_exact_quotient hodd
  have hnext := JnextC.jiter_even_split_next_eq_three_citer k x hdiv heven
  refine ⟨k, ⟨hdiv, heven, hend, hquot, hnext⟩, ?_⟩
  intro l hl
  have heq := JnextC.first_even_split_index_unique hdiv heven hl.1 hl.2.1
  subst l
  rfl

/-- Every positive start has a unique odd-quotient coordinate (k,q):
x+1=2^k*q, and its first-even Jnext endpoint satisfies jiter k x+1=3^k*q. -/
theorem unique_positive_split_coordinates {x : Nat} (hx : 0 < x) :
    ∃! c : Nat × Nat,
      c.2 % 2 = 1 ∧ x + 1 = 2 ^ c.1 * c.2 ∧
        JnextC.jiter c.1 x + 1 = 3 ^ c.1 * c.2 := by
  obtain ⟨k, hprop⟩ := exists_first_orbit_split hx
  rcases hprop with ⟨hdiv, hprop⟩
  rcases hprop with ⟨hnot, hprop⟩
  rcases hprop with ⟨hprefix, hprop⟩
  rcases hprop with ⟨heven, hrest⟩
  have hdivk := hdiv
  obtain ⟨q, hq⟩ := hdiv
  have hqodd : q % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one q with hz | ho
    · have hqdiv : 2 ∣ q := (Nat.dvd_iff_mod_eq_zero).2 hz
      obtain ⟨r, hr⟩ := hqdiv
      exfalso
      apply hnot
      refine ⟨r, ?_⟩
      calc
        x + 1 = 2 ^ k * q := hq
        _ = 2 ^ k * (2 * r) := by rw [hr]
        _ = 2 ^ (k + 1) * r := by simp [Nat.pow_succ, Nat.mul_assoc]
    · exact ho
  have hodd := (JnextC.jiter_odd_prefix_iff k x).2 hdivk
  have hend := JnextC.jiter_add_one_of_odd_prefix hodd
  have hcancel := Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < (2 : Nat)))
    (calc
      2 ^ k * (JnextC.jiter k x + 1) = 3 ^ k * (x + 1) := hend
      _ = 3 ^ k * (2 ^ k * q) := by rw [hq]
      _ = 2 ^ k * (3 ^ k * q) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm])
  refine ⟨(k,q), ⟨hqodd,hq,hcancel⟩, ?_⟩
  intro c hc
  rcases c with ⟨l,r⟩
  rcases hc with ⟨hrodd, hrx, hro⟩
  simp at hrodd hrx hro
  have hdiv' : 2 ^ l ∣ x + 1 := ⟨r, hrx⟩
  have hnot' : ¬ 2 ^ (l + 1) ∣ x + 1 := by
    intro h
    obtain ⟨s, hs⟩ := h
    have hrs : r = 2 * s := by
      apply Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < (2 : Nat)))
      calc
        2 ^ l * r = x + 1 := hrx.symm
        _ = 2 ^ (l + 1) * s := hs
        _ = 2 ^ l * (2 * s) := by simp [Nat.pow_succ, Nat.mul_assoc]
    rw [hrs] at hrodd
    simp at hrodd
  have hprefix' := (JnextC.jiter_odd_prefix_iff l x).2 hdiv'
  have heven' : JnextC.jiter l x % 2 = 0 := by
    by_contra hn
    have ho : JnextC.jiter l x % 2 = 1 := by omega
    have hlong : ∀ i < l + 1, JnextC.jiter i x % 2 = 1 := by
      intro i hi
      by_cases hlt : i < l
      · exact hprefix' i hlt
      · have eq : i = l := by omega
        subst i
        exact ho
    exact hnot' ((JnextC.jiter_odd_prefix_iff (l + 1) x).1 hlong)
  have heqk := JnextC.first_even_split_index_unique hdivk heven hdiv' heven'
  subst l
  have heqr : q = r := by
    apply Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < (2 : Nat)))
    calc
      2 ^ k * q = x + 1 := hq.symm
      _ = 2 ^ k * r := hrx
  subst r
  rfl

/-- Every odd quotient coordinate with 2^k*q>1 reconstructs a positive
start whose first-even split is exactly k and whose endpoint has quotient q. -/
theorem positive_start_of_split_coordinates (k q : Nat)
    (hqodd : q % 2 = 1) (hlarge : 1 < 2 ^ k * q) :
    ∃ x, 0 < x ∧ x + 1 = 2 ^ k * q ∧
      ¬ 2 ^ (k + 1) ∣ x + 1 ∧
      JnextC.jiter k x + 1 = 3 ^ k * q := by
  let x := 2 ^ k * q - 1
  have hxp : x + 1 = 2 ^ k * q := by dsimp [x]; omega
  have hx : 0 < x := by dsimp [x]; omega
  have hdiv : 2 ^ k ∣ x + 1 := ⟨q, hxp⟩
  have hnot : ¬ 2 ^ (k + 1) ∣ x + 1 := by
    intro hd
    obtain ⟨r, hr⟩ := hd
    have hqeq : q = 2 * r := by
      apply Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < (2 : Nat)))
      calc
        2 ^ k * q = x + 1 := hxp.symm
        _ = 2 ^ (k + 1) * r := hr
        _ = 2 ^ k * (2 * r) := by simp [Nat.pow_succ, Nat.mul_assoc]
    rw [hqeq] at hqodd
    simp at hqodd
  have hprefix := (JnextC.jiter_odd_prefix_iff k x).2 hdiv
  have he := JnextC.jiter_add_one_of_odd_prefix hprefix
  have hcancel := Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < (2 : Nat)))
    (calc
      2 ^ k * (JnextC.jiter k x + 1) = 3 ^ k * (x + 1) := he
      _ = 3 ^ k * (2 ^ k * q) := by rw [hxp]
      _ = 2 ^ k * (3 ^ k * q) := by
        simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm])
  exact ⟨x, hx, hxp, hnot, hcancel⟩

/-- One split-coordinate step induces an exact recurrence to the next
coordinate: 2^(k'+1)*q'+1 = 3^(k+1)*q. -/
theorem split_coordinate_transition {x : Nat} (hx : 0 < x) :
    ∃ k q k' q', q % 2 = 1 ∧ x + 1 = 2 ^ k * q ∧
      JnextC.jiter k x + 1 = 3 ^ k * q ∧ q' % 2 = 1 ∧
      JnextC.jiter (k + 1) x + 1 = 2 ^ k' * q' ∧
      2 ^ (k' + 1) * q' + 1 = 3 ^ (k + 1) * q := by
  obtain ⟨c, hc, _⟩ := unique_positive_split_coordinates hx
  rcases c with ⟨k,q⟩
  rcases hc with ⟨hqodd,hxq,hyq⟩
  have hdiv : 2 ^ k ∣ x+1 := ⟨q,hxq⟩
  have hnot : ¬ 2^(k+1) ∣ x+1 := by
    intro hd
    obtain ⟨r,hr⟩ := hd
    have hqr : q=2*r := by
      apply Nat.mul_left_cancel (Nat.pow_pos (by decide : 0<(2:Nat)))
      calc
        2^k*q = x+1 := hxq.symm
        _ = 2^(k+1)*r := hr
        _ = 2^k*(2*r) := by simp [Nat.pow_succ,Nat.mul_assoc]
    rw [hqr] at hqodd
    simp at hqodd
  have heven : JnextC.jiter k x % 2 = 0 := by
    by_contra hn
    have ho : JnextC.jiter k x % 2 = 1 := by omega
    have hpref : ∀ i<k+1, JnextC.jiter i x%2=1 := by
      intro i hi
      by_cases lt : i<k
      · exact (JnextC.jiter_odd_prefix_iff k x).2 hdiv i lt
      · have eq : i=k := by omega
        subst i
        exact ho
    exact hnot ((JnextC.jiter_odd_prefix_iff (k+1) x).1 hpref)
  let w := JnextC.jiter (k+1) x
  have hwpos : 0<w := by
    have hge := JnextC.jiter_ge_start (k+1) x
    dsimp [w]
    omega
  obtain ⟨c',hc',_⟩ := unique_positive_split_coordinates hwpos
  rcases c' with ⟨k',q'⟩
  rcases hc' with ⟨hqodd',hwq,hout⟩
  have hstate := JnextC.jiter_eq_citer_two_mul_of_dvd k x hdiv
  have hnext := JnextC.jiter_even_split_next_eq_three_citer k x hdiv heven
  have hstep : CollatzIterate.citer (2*k+1) x = JnextC.jiter k x / 2 := by
    change CollatzIterate.collatz (CollatzIterate.citer (2*k) x) = _
    rw [← hstate, CollatzIterate.collatz_even heven]
  have hwcalc : 2*(w+1)+1 = 3*(JnextC.jiter k x+1) := by
    dsimp [w]
    rw [hnext,hstep]
    omega
  have hrel : 2 * (2 ^ k' * q') + 1 = 3 * (3 ^ k * q) := by
    rw [hwq,hyq] at hwcalc
    exact hwcalc
  refine ⟨k,q,k',q',hqodd,hxq,hyq,hqodd',hwq,?_⟩
  simpa [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hrel

/-- The coordinate recurrence strictly increases the encoded input size
from 3^k*q to 2^k'*q'. -/
theorem split_coordinate_transition_growth {x : Nat} (hx : 0 < x) :
    ∃ k q k' q', q % 2 = 1 ∧ x + 1 = 2 ^ k * q ∧
      JnextC.jiter k x + 1 = 3 ^ k * q ∧ q' % 2 = 1 ∧
      JnextC.jiter (k + 1) x + 1 = 2 ^ k' * q' ∧
      2 ^ (k' + 1) * q' + 1 = 3 ^ (k + 1) * q ∧
      3 ^ k * q < 2 ^ k' * q' := by
  obtain ⟨k,q,k',q',hqodd,hxq,hyq,hqodd',hwq,hrec⟩ :=
    split_coordinate_transition hx
  have hpos : 0 < JnextC.jiter k x := by
    exact lt_of_lt_of_le hx (JnextC.jiter_ge_start k x)
  have htwo := JnextC.two_jnext (JnextC.jiter k x)
  have hlt : JnextC.jiter k x < JnextC.jiter (k+1) x := by
    change JnextC.jiter k x < JosephusW.jnext (JnextC.jiter k x)
    omega
  refine ⟨k,q,k',q',hqodd,hxq,hyq,hqodd',hwq,hrec,?_⟩
  omega


/-- 全奇约瑟夫前缀的每个提升上，标准考拉兹迭代的斜率为 `3^k`。 -/
theorem collatz_iterate_add_odd_prefix_lift (k x q : Nat)
    (h : 2 ^ k ∣ x + 1) :
    CollatzIterate.citer (2 * k) (2 ^ k * q + x) =
      3 ^ k * q + CollatzIterate.citer (2 * k) x := by
  have h' : 2 ^ k ∣ (2 ^ k * q + x) + 1 := by
    obtain ⟨t, ht⟩ := h
    refine ⟨q + t, ?_⟩
    rw [Nat.mul_add]
    omega
  rw [← JnextC.jiter_eq_citer_two_mul_of_dvd k (2 ^ k * q + x) h']
  rw [← JnextC.jiter_eq_citer_two_mul_of_dvd k x h]
  exact JnextC.jiter_add_modulus_mul k x q

/-- 相同的考拉兹奇偶字决定相同的仿射修正项和提升斜率。 -/
theorem collatz_same_pattern_affine_lift (k n q : Nat)
    (hpat : CollatzIterate.pattern k (n + 2 ^ CollatzIterate.countEven k n * q) =
      CollatzIterate.pattern k n) :
    CollatzIterate.citer k (n + 2 ^ CollatzIterate.countEven k n * q) =
      CollatzIterate.citer k n + 3 ^ CollatzIterate.countOdd k n * q := by
  let m := n + 2 ^ CollatzIterate.countEven k n * q
  have he : CollatzIterate.countEven k m = CollatzIterate.countEven k n := by
    rw [CollatzC.countEven_eq_countP, CollatzC.countEven_eq_countP, hpat]
  have ho : CollatzIterate.countOdd k m = CollatzIterate.countOdd k n := by
    rw [CollatzC.countOdd_eq_countP, CollatzC.countOdd_eq_countP, hpat]
  have hc : CollatzC.cOf k m = CollatzC.cOf k n := CollatzC.cOf_pattern k hpat
  have hn := CollatzC.iterate_cOf n k
  have hm := CollatzC.iterate_cOf m k
  dsimp [m] at hn hm
  rw [he, ho, hc] at hm
  have hdis : 3 ^ CollatzIterate.countOdd k n *
      (n + 2 ^ CollatzIterate.countEven k n * q) =
      3 ^ CollatzIterate.countOdd k n * n +
        2 ^ CollatzIterate.countEven k n * (3 ^ CollatzIterate.countOdd k n * q) := by
    rw [Nat.mul_add]
    ac_rfl
  have hmul : 2 ^ CollatzIterate.countEven k n * CollatzIterate.citer k
      (n + 2 ^ CollatzIterate.countEven k n * q) =
      2 ^ CollatzIterate.countEven k n *
      (CollatzIterate.citer k n + 3 ^ CollatzIterate.countOdd k n * q) := by
    calc
      2 ^ CollatzIterate.countEven k n * CollatzIterate.citer k
          (n + 2 ^ CollatzIterate.countEven k n * q) =
          3 ^ CollatzIterate.countOdd k n *
            (n + 2 ^ CollatzIterate.countEven k n * q) + CollatzC.cOf k n := hm
      _ = 3 ^ CollatzIterate.countOdd k n * n + CollatzC.cOf k n +
          2 ^ CollatzIterate.countEven k n *
            (3 ^ CollatzIterate.countOdd k n * q) := by rw [hdis]; ac_rfl
      _ = 2 ^ CollatzIterate.countEven k n *
          (CollatzIterate.citer k n +
            3 ^ CollatzIterate.countOdd k n * q) := by
            rw [Nat.mul_add, hn]
  exact Nat.mul_left_cancel (Nat.two_pow_pos _) hmul

/-- 按 `2^k` 整体提升输入时，考拉兹迭代呈仿射形式，并保留偶数步数对应的因子。 -/
theorem collatz_same_pattern_power_lift (k n q : Nat) :
    CollatzIterate.citer k (n + 2 ^ k * q) =
      CollatzIterate.citer k n +
        3 ^ CollatzIterate.countOdd k n *
          (2 ^ (k - CollatzIterate.countEven k n) * q) := by
  have hek := CollatzIterate.count_add n k
  have he : CollatzIterate.countEven k n ≤ k := by omega
  have hpow : 2 ^ CollatzIterate.countEven k n *
      (2 ^ (k - CollatzIterate.countEven k n) * q) = 2 ^ k * q := by
    calc
      2 ^ CollatzIterate.countEven k n *
          (2 ^ (k - CollatzIterate.countEven k n) * q) =
          (2 ^ CollatzIterate.countEven k n *
            2 ^ (k - CollatzIterate.countEven k n)) * q := by ac_rfl
      _ = 2 ^ (CollatzIterate.countEven k n +
          (k - CollatzIterate.countEven k n)) * q := by
            rw [← Nat.pow_add]
      _ = 2 ^ k * q := by rw [Nat.add_sub_of_le he]
  have hp := collatz_same_pattern_affine_lift k n
      (2 ^ (k - CollatzIterate.countEven k n) * q) (by
        simpa [hpow] using CollatzIterate.pattern_eq_of_add_pow_lift k n q)
  simpa [hpow, Nat.mul_assoc] using hp

/-- 系数界可将一次有限下降推广到所有二的幂次提升。 -/
theorem citer_lt_of_power_lift (k r : Nat)
    (hbase : CollatzIterate.citer k r < r)
    (hcoef : 3 ^ CollatzIterate.countOdd k r *
        2 ^ (k - CollatzIterate.countEven k r) < 2 ^ k) :
    ∀ t, CollatzIterate.citer k (2 ^ k * t + r) < 2 ^ k * t + r := by
  intro t
  have hlift := collatz_same_pattern_power_lift k r t
  rw [Nat.add_comm (2 ^ k * t) r, hlift]
  by_cases ht : t = 0
  · simp [ht]
    exact hbase
  · have htpos : 0 < t := Nat.pos_of_ne_zero ht
    have hcoef' := Nat.mul_lt_mul_of_pos_right hcoef htpos
    have hcoef'' :
        3 ^ CollatzIterate.countOdd k r *
            (2 ^ (k - CollatzIterate.countEven k r) * t) <
          2 ^ k * t := by
      simpa [Nat.mul_assoc] using hcoef'
    omega
/-- 首次偶数分叉后，缩放的约瑟夫状态按奇偶性精确分成两类。 -/
theorem jnext_scaled_state (y : Nat) :
    jnext (3 * y) =
      if y % 2 = 0 then 9 * (y / 2) else (9 * y + 1) / 2 := by
  by_cases he : y % 2 = 0
  · rw [ite_eq_left he, jnext_even _ (by omega), collatz_even (by omega)]
    omega
  · have ho : y % 2 = 1 := by omega
    rw [ite_eq_right he, jnext_odd _ (by omega)]
    have hodd : collatz (3 * y) = 9 * y + 1 := by
      rw [collatz_odd (by omega)]
      omega
    rw [hodd, collatz_even (by omega)]

/-- 相对于加速映射，
  首次缩放转移有一位偏差。偶数乘子保留三倍关系，奇数乘子少一个单位。 -/
theorem scaled_step_defect (y : Nat) :
    jnext (3 * y) + (y % 2) =
      if y % 2 = 0 then 9 * step y else 3 * step y := by
  by_cases he : y % 2 = 0
  · have hs := jnext_scaled_state y
    rw [ite_eq_left he] at hs
    have hstep : citer 1 y = y / 2 := by
      change collatz y = y / 2
      exact collatz_even he
    rw [hs]
    simp [he, step, hstep]
  · have ho : y % 2 = 1 := by omega
    have hs := jnext_scaled_state y
    rw [ite_eq_right he] at hs
    have hstep : citer 2 y = (3 * y + 1) / 2 := by
      change collatz (collatz y) = (3 * y + 1) / 2
      rw [collatz_odd ho]
      have h2 : (3 * y + 1) % 2 = 0 := by omega
      rw [collatz_even h2]
    rw [hs]
    simp [ho, step, hstep]
    omega

/-- 从加速考拉兹状态到约瑟夫状态的映射不能同时保持下一状态及其奇偶性，
  正周期 1 → 2 → 1 已足以说明。 -/
theorem no_parity_preserving_semiconj (f : Nat → Nat)
    (hstep : Function.Semiconj f step jnext)
    (hparity : ∀ x, f x % 2 = x % 2) : False := by
  have h₁ : jnext (f 1) = f 2 := (hstep 1).symm
  have h₂ : jnext (f 2) = f 1 := (hstep 2).symm
  have hcycle : jiter 2 (f 1) = f 1 := by
    change jnext (jnext (f 1)) = f 1
    rw [h₁, h₂]
  have hodd : f 1 % 2 = 1 := hparity 1
  have hpos : 0 < f 1 := by omega
  exact jiter_parity_not_periodic_after hpos 0 2 (by decide) (fun i => by
    simp only [Nat.zero_add]
    rw [← jiter_add_steps, hcycle])

/-- 从 `1` 出发的加速考拉兹奇偶序列
  不会出现在任何正整数约瑟夫轨道上。 -/
theorem no_matching_parity_from_one {x : Nat} (hx : 0 < x) :
    ¬ ∀ i, jiter i x % 2 = (step^[i]) 1 % 2 := by
  intro h
  have hcycle : (step^[2]) 1 = 1 := by decide
  apply jiter_parity_not_periodic_after hx 0 2 (by decide)
  intro i
  simp only [Nat.zero_add]
  rw [h i, h (2 + i), Nat.add_comm 2 i, Function.iterate_add_apply, hcycle]

end ParityObstruction
private theorem shortcut_le_jnext (x : Nat) : step x ≤ JosephusW.jnext x := by
  rcases Nat.mod_two_eq_zero_or_one x with he | ho
  · have hs := two_mul_step_even x he
    unfold JosephusW.jnext
    omega
  · have hs := two_mul_step_odd x ho
    unfold JosephusW.jnext
    omega

/-- 每步都用加速考拉兹规则时，轨道值始终不超过同起点的约瑟夫轨道。 -/
theorem shortcut_iterate_le_jiter (k x : Nat) : (step^[k]) x ≤ JnextC.jiter k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change step ((step^[k]) x) ≤ JosephusW.jnext (JnextC.jiter k x)
    apply (shortcut_le_jnext _).trans
    unfold JosephusW.jnext
    omega

/-- 正起点的加速考拉兹轨道和约瑟夫轨道同终点的充要条件。 -/
theorem shortcut_iterate_eq_iff (k x : Nat) (hx : 0 < x) :
    (step^[k]) x = JnextC.jiter k x ↔ 2 ^ k ∣ x + 1 := by
  constructor
  · intro heq
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply'] at heq
      change step ((step^[k]) x) = JosephusW.jnext (JnextC.jiter k x) at heq
      have hle := shortcut_iterate_le_jiter k x
      have heqk : (step^[k]) x = JnextC.jiter k x := by
        by_contra hne
        have hlt : (step^[k]) x < JnextC.jiter k x := lt_of_le_of_ne hle hne
        have h := shortcut_le_jnext ((step^[k]) x)
        unfold JosephusW.jnext at h heq
        omega
      have hjp : 0 < JnextC.jiter k x := lt_of_lt_of_le hx (JnextC.jiter_ge_start k x)
      rw [heqk] at heq
      have ho : JnextC.jiter k x % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one (JnextC.jiter k x) with he | ho
        · have hs := two_mul_step_even _ he
          unfold JosephusW.jnext at heq
          omega
        · exact ho
      have hp := (JnextC.jiter_odd_prefix_iff k x).2 (ih heqk)
      apply (JnextC.jiter_odd_prefix_iff (k + 1) x).1
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hil | rfl
      · exact hp i hil
      · exact ho
  · intro hd
    exact step_iterate_eq_jiter_of_odd_prefix k x ((JnextC.jiter_odd_prefix_iff k x).2 hd)

/-- Once a Josephus iterate is even, the accelerated Collatz iterate from the same start is strictly smaller at every later time. Equality holds exactly on the initial all-odd prefix. -/
theorem shortcut_iterate_strict_after_even {x : Nat} (hx : 0 < x) (k : Nat)
    (heven : JnextC.jiter k x % 2 = 0) :
    ∀ m, k < m → (step^[m]) x < JnextC.jiter m x := by
  intro m hkm
  have hnot : ¬ 2 ^ (k + 1) ∣ x + 1 := by
    intro hd
    have hprefix := (JnextC.jiter_odd_prefix_iff (k + 1) x).2 hd
    have hkodd := hprefix k (by omega)
    omega
  have hnotm : ¬ 2 ^ m ∣ x + 1 := by
    intro hm
    apply hnot
    exact dvd_trans (Nat.pow_dvd_pow 2 (by omega : k + 1 ≤ m)) hm
  have hne : (step^[m]) x ≠ JnextC.jiter m x := by
    intro heq
    exact hnotm ((shortcut_iterate_eq_iff m x hx).1 heq)
  exact lt_of_le_of_ne (shortcut_iterate_le_jiter m x) hne
/-- The first even split provides both an exact cross-layer coordinate transition and a permanent strict orbit gap. -/
theorem split_coordinate_transition_permanent_gap {x : Nat} (hx : 0 < x) :
    ∃ k q k' q', q % 2 = 1 ∧ x + 1 = 2 ^ k * q ∧
      JnextC.jiter k x + 1 = 3 ^ k * q ∧ q' % 2 = 1 ∧
      JnextC.jiter (k + 1) x + 1 = 2 ^ k' * q' ∧
      2 ^ (k' + 1) * q' + 1 = 3 ^ (k + 1) * q ∧
      ∀ m, k < m → (step^[m]) x < JnextC.jiter m x := by
  obtain ⟨k,q,k',q',hqodd,hxq,hyq,hqodd',hwq,hrec⟩ :=
    split_coordinate_transition hx
  have heven : JnextC.jiter k x % 2 = 0 := by
    have hodd : (JnextC.jiter k x + 1) % 2 = 1 := by
      rw [hyq]
      rw [Nat.mul_mod, Nat.pow_mod]
      simp [hqodd]
    omega
  refine ⟨k,q,k',q',hqodd,hxq,hyq,hqodd',hwq,hrec,?_⟩
  intro m hkm
  exact shortcut_iterate_strict_after_even hx k heven m hkm

/-- 非负常数无法掩盖斜率未严格收缩的事实。 -/
theorem nat_mul_coeff_lt {a b r c : Nat} (_hr : 0 < r) (_hc : 0 ≤ c)
    (h : 3 ^ b * r + c < 2 ^ a * r) : 3 ^ b < 2 ^ a := by
  by_contra hnot
  have hle : 2 ^ a ≤ 3 ^ b := by omega
  have hmul := Nat.mul_le_mul_right r hle
  omega

theorem descent_implies_power_contract (k r : Nat) (h : citer k r < r) :
    3 ^ countOdd k r < 2 ^ countEven k r := by
  have hform := CollatzC.iterate_cOf r k
  have hr : 0 < r := by omega
  have hp : 0 < 2 ^ countEven k r := Nat.pow_pos (by decide)
  have hmul := Nat.mul_lt_mul_of_pos_left h hp
  rw [hform] at hmul
  have hc : 0 ≤ CollatzC.cOf k r := Nat.zero_le _
  exact nat_mul_coeff_lt hr hc hmul

/-- 最小代表元的下降在完全相同的时刻传递到提升。 -/
theorem descent_of_power_residue {n K k : Nat} (hk : k ≤ K)
    (h : citer k (n % 2 ^ K) < n % 2 ^ K) : citer k n < n := by
  let r := n % 2 ^ K
  have hsum := CollatzIterate.count_add r k
  have hp : 0 < 2 ^ (k - countEven k r) := Nat.pow_pos (by decide)
  have ht := Nat.mul_lt_mul_of_pos_right (descent_implies_power_contract k r h) hp
  rw [← Nat.pow_add, show countEven k r + (k - countEven k r) = k by omega] at ht
  have he : n = 2 ^ k * (2 ^ (K - k) * (n / 2 ^ K)) + r := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hk]
    exact (Nat.div_add_mod n (2 ^ K)).symm
  have hl := citer_lt_of_power_lift k r h ht (2 ^ (K - k) * (n / 2 ^ K))
  rw [he]
  exact hl

/-- 有界证书带有条件：K ≥ 2 时，最后一个剩余类不满足该条件。 -/
theorem finite_power_residue_descent_lift_of_drop (K : Nat) (_hK : 0 < K)
    (H : ∀ r, 1 < r → r < 2 ^ K → ∃ k, k ≤ K ∧ citer k r < r) :
    ∀ n, n > 0 →
      n % 2 ^ K = 0 ∨ n % 2 ^ K = 1 ∨ ∃ k, citer k n < n := by
  intro n _
  by_cases h0 : n % 2 ^ K = 0
  · exact Or.inl h0
  by_cases h1 : n % 2 ^ K = 1
  · exact Or.inr (Or.inl h1)
  obtain ⟨k, hk, hd⟩ := H (n % 2 ^ K) (by omega) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  exact Or.inr (Or.inr ⟨k, descent_of_power_residue hk hd⟩)

/-- 与含显式斜率界的证书兼容。 -/
theorem finite_power_residue_descent_lift (K : Nat) (_hK : 0 < K)
    (H : ∀ r, 1 < r → r < 2 ^ K → ∃ k, k ≤ K ∧ citer k r < r ∧
      3 ^ countOdd k r * 2 ^ (k - countEven k r) < 2 ^ k) :
    ∀ n, n > 0 →
      n % 2 ^ K = 0 ∨ n % 2 ^ K = 1 ∨ ∃ k, citer k n < n := by
  apply finite_power_residue_descent_lift_of_drop K _hK
  intro r hr hK
  obtain ⟨k, hk, hd, _⟩ := H r hr hK
  exact ⟨k, hk, hd⟩

#print axioms CollatzShortcut.descent_implies_power_contract
#print axioms CollatzShortcut.descent_of_power_residue
#print axioms CollatzShortcut.finite_power_residue_descent_lift_of_drop



end CollatzShortcut
#print axioms CollatzShortcut.finite_power_residue_descent_lift

#print axioms CollatzShortcut.shortcut_iterate_eq_iff
#print axioms CollatzShortcut.step_pow_affine

-- 数值自检（2026-12-06）：定理不是空的，小值上能算出对。
-- 若 step_pow_affine 的陈述或 stepOddCount/stepLift 的定义被改错，这里会编译失败。
#guard ((CollatzShortcut.step)^[4]) 1 = 1
#guard ((CollatzShortcut.step)^[4]) 17 = 10
#guard ((CollatzShortcut.step)^[5]) 7 = 20
#guard CollatzShortcut.stepOddCount 4 1 = 2
#guard CollatzShortcut.stepOddCount 5 7 = 4
#guard CollatzShortcut.stepEvenCount 5 7 = 1
#guard CollatzShortcut.stepLift 4 1 = 7
#guard CollatzShortcut.stepLift 4 3 = 5
#guard 2 ^ 4 * ((CollatzShortcut.step)^[4]) 17 = 3 ^ (CollatzShortcut.stepOddCount 4 17) * 17 + CollatzShortcut.stepLift 4 17
#guard 2 ^ 5 * ((CollatzShortcut.step)^[5]) 7 = 3 ^ (CollatzShortcut.stepOddCount 5 7) * 7 + CollatzShortcut.stepLift 5 7
#guard (2 ^ 4 * 7 + 3) % 2 = 3 % 2
#guard (2 ^ 6 * 11 + 4) % 2 = 4 % 2
#guard (CollatzShortcut.step) (2 ^ 4 * 3 + 5) = 80
#guard (CollatzShortcut.step) (2 ^ 4 * 3 + 4) = 26
#guard (CollatzShortcut.step) (2 ^ 5 * 1 + 7) = 2 ^ 4 * 3 * 1 + (CollatzShortcut.step) 7
#guard CollatzShortcut.stepOddCount 3 5 = 1 + CollatzShortcut.stepOddCount 2 ((CollatzShortcut.step) 5)
#guard CollatzShortcut.stepOddCount 4 6 = 0 + CollatzShortcut.stepOddCount 3 ((CollatzShortcut.step) 6)
#print axioms CollatzShortcut.mod_two_add_mul_pow
#print axioms CollatzShortcut.step_add_mul_pow
#print axioms CollatzShortcut.stepOddCount_succ_shift

#print axioms CollatzShortcut.exists_first_orbit_split

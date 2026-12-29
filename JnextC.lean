import EvenLoss
import JosephusBridge
import CollatzIterate
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.ModEq

/-!
# jnext 与 collatz 的精确关系

**本文件只证 jnext 与主线 `collatz` 的关系，且必须桥到主线那个 `collatz`。**

## 为什么必须 import CollatzIterate

初版自带一个 `def collatz`（与 `CollatzIterate.collatz` 同义），于是

    JnextC.jnext_odd : jnext x = JnextC.collatz (JnextC.collatz x)

**桥到的是私有的那个**，而主线 `citer` / `cycle_iff_cOf` 用的是
`CollatzIterate.collatz`。两个常量不同名不同命，那两条定理对主线没有效力——
正是「同一个词指两个量」，本仓已犯过九次。

判据：`#check @JnextC.jnext_odd` 的输出里出现 `CollatzIterate.collatz`。

## 定理表

| 定理 | 内容 |
| --- | --- |
| `jnext_two_mul` | `jnext (2m) = 3m`：jnext 在偶数上乘 3 |
| `jnext_odd` | `x` 奇 ⟹ `jnext x = C(C(x))`：两步 Collatz |
| `jnext_even` | `x` 偶 ⟹ `jnext x = 3·C(x)`：一步 Collatz 再乘 3 |
| `two_jnext` | `2·jnext x = 3x + x % 2` |
| `three_mul_collatz` | `3·C(y) = C(3y) + 2·(y % 2)` |
| `jiter_expand` | **k 任意**：`2^k · jiter k x = 3^k · x + lost k x` |

## 桥走到哪一步了

待检验的乘法表示如下：

    M^k(x) = 3^{f(k)} * C^{g(k)}(x)，f, g 显式。

**那个形式是假的。** 反例 `k = 2, x = 2`：`M²(2) = 5`，而
`3^{f}·C^{g}(2) = 3·C³(2) = 3·2 = 6`。差 1。
原因：偶步的 `3·` 乘在**中间值**上，那个中间值还要继续被 Collatz 作用，
而 `3·C(y) ≠ C(3y)`——因子 3 不能自由穿过 Collatz，穿一次要付 `2·(y%2)`
（`three_mul_collatz`）。

**正确的形状是「3 的幂 + 修正项」**：

    2^k · jiter k x = 3^k · x + lost k x
    lost 0 x = 0
    lost (k+1) x = 3 · lost k x + 2^k · (jiter k x % 2)

修正项的每一项是 `2^i · (第 i 步的奇偶位)`。`jiter` 每步乘 3 除 2，
**整数化损失的那一位**累计成 `lost`。这是本文件能说的全部——
`lost` 是否就是文件名里的「偶数步损耗」，定义不在本仓，本文件不给定论。

公理：全部 `[propext, Quot.sound]`。
-/

namespace JnextC

open JosephusW CollatzIterate

/-- 关键引理：jnext (2m) = 3m。jnext 在偶数上乘 3，不是除 2。 -/
theorem jnext_two_mul (m : Nat) : jnext (2 * m) = 3 * m := by
  unfold jnext; omega

/-- x 奇：jnext = collatz 两步。 -/
theorem jnext_odd (x : Nat) (h : x % 2 = 1) :
    jnext x = collatz (collatz x) := by
  unfold jnext
  rw [collatz_odd h]
  have h2 : (3 * x + 1) % 2 = 0 := by omega
  rw [collatz_even h2]

/-- x 偶：jnext = 3 * collatz 一步。 -/
theorem jnext_even (x : Nat) (h : x % 2 = 0) :
    jnext x = 3 * collatz x := by
  unfold jnext
  rw [collatz_even h]
  omega

/-- Josephus 压缩步恰好左逆 3/2 膨胀步 `jnext`。 -/
theorem josephus_step_jnext (n : Nat) : Josephus32.step (jnext n) = n := by
  unfold Josephus32.step jnext
  omega

/-- Josephus 压缩步作为左逆，推出膨胀映射 jnext 单射。 -/
theorem jnext_injective : Function.Injective jnext := by
  intro a b h
  calc
    a = Josephus32.step (jnext a) := (josephus_step_jnext a).symm
    _ = Josephus32.step (jnext b) := by rw [h]
    _ = b := josephus_step_jnext b
/-- 奇数输入时，两步 Collatz 复合后由 Josephus 压缩步还原原数。 -/
theorem josephus_step_collatz_two_odd (n : Nat) (h : n % 2 = 1) :
    Josephus32.step (collatz (collatz n)) = n := by
  rw [← jnext_odd n h]
  exact josephus_step_jnext n
/-- 偶数输入时，压缩两步 Collatz 的结果按模 4 精确分段。 -/
theorem josephus_step_collatz_two_even (n : Nat) (h : n % 2 = 0) :
    Josephus32.step (collatz (collatz n)) =
      if n % 4 = 0 then n / 6 else n := by
  have hmod : n % 4 = 0 ∨ n % 4 = 2 := by omega
  rcases hmod with h0 | h2
  · have he : n % 2 = 0 := by omega
    have hq : (n / 2) % 2 = 0 := by omega
    rw [CollatzIterate.collatz_even he, CollatzIterate.collatz_even hq]
    unfold Josephus32.step
    have hform : n / 2 = 2 * (n / 4) := by omega
    rw [hform]
    let k := n / 4
    have hk : 2 * k / 2 = k := by dsimp [k]; omega
    rw [hk]
    have hdiv : 2 * k / 3 = n / 6 := by dsimp [k]; omega
    simpa [h0] using hdiv
  · have he : n % 2 = 0 := by omega
    have ho : (n / 2) % 2 = 1 := by omega
    rw [CollatzIterate.collatz_even he, CollatzIterate.collatz_odd ho]
    unfold Josephus32.step
    have hform : n / 2 = 2 * (n / 4) + 1 := by omega
    rw [hform]
    simp [h2]
    omega

/-- 压缩两步 Collatz 对所有自然数都不增。 -/
theorem josephus_step_collatz_two_le (n : Nat) :
    Josephus32.step (collatz (collatz n)) ≤ n := by
  by_cases ho : n % 2 = 1
  · rw [josephus_step_collatz_two_odd n ho]
  · have he : n % 2 = 0 := by omega
    rw [josephus_step_collatz_two_even n he]
    by_cases h4 : n % 4 = 0
    · simp only [ite_eq_left h4]
      exact Nat.div_le_self n 6
    · simp only [ite_eq_right h4]
      exact Nat.le_refl n

/-- 压缩两步 Collatz 保持输入，当且仅当 n=0 或 4 不整除 n。 -/
theorem josephus_step_collatz_two_eq_self_iff (n : Nat) :
    Josephus32.step (collatz (collatz n)) = n ↔
      n = 0 ∨ n % 4 ≠ 0 := by
  have hdiv : n / 6 = n ↔ n = 0 := by
    constructor
    · intro h
      by_cases hn : n = 0
      · exact hn
      · have hpos : 0 < n := Nat.pos_of_ne_zero hn
        have hlt : n / 6 < n := Nat.div_lt_self hpos (by decide : 1 < 6)
        omega
    · intro hn
      subst n
      decide
  by_cases ho : n % 2 = 1
  · rw [josephus_step_collatz_two_odd n ho]
    constructor
    · intro _
      exact Or.inr (by omega)
    · intro _
      rfl
  · have he : n % 2 = 0 := by omega
    rw [josephus_step_collatz_two_even n he]
    by_cases h4 : n % 4 = 0
    · simp only [ite_eq_left h4]
      rw [hdiv]
      simp [h4]
    · simp only [ite_eq_right h4]
      constructor
      · intro _
        exact Or.inr h4
      · intro _
        trivial

/-- 严格下降恰发生在正的 4 的倍数上。 -/
theorem josephus_step_collatz_two_lt_iff (n : Nat) :
    Josephus32.step (collatz (collatz n)) < n ↔ n > 0 ∧ n % 4 = 0 := by
  have hle := josephus_step_collatz_two_le n
  have heq := josephus_step_collatz_two_eq_self_iff n
  constructor
  · intro h
    constructor
    · omega
    · by_cases h4 : n % 4 = 0
      · exact h4
      · have hself := heq.mpr (Or.inr h4)
        omega
  · rintro ⟨hnpos, hn4⟩
    have hneq : Josephus32.step (collatz (collatz n)) ≠ n := by
      intro hself
      have hcond := heq.mp hself
      omega
    omega

/-- Josephus 压缩后两步 Collatz 的下降量有精确分段式。 -/
theorem josephus_step_collatz_two_drop (n : Nat) :
    n - Josephus32.step (collatz (collatz n)) =
      if n % 4 = 0 then n - n / 6 else 0 := by
  by_cases ho : n % 2 = 1
  · rw [josephus_step_collatz_two_odd n ho]
    have h4 : n % 4 ≠ 0 := by omega
    simp [h4]
  · have he : n % 2 = 0 := by omega
    rw [josephus_step_collatz_two_even n he]
    by_cases h4 : n % 4 = 0
    · simp [h4]
    · simp [h4]
/-- `J(C²)` 的按步迭代。 -/
def josephus_step_collatz_two_iterate : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => Josephus32.step (collatz (collatz (josephus_step_collatz_two_iterate k n)))

/-- 从左端展开压缩映射的迭代，等价于从第一次映射的结果继续迭代。 -/
theorem josephus_step_collatz_two_iterate_succ_right (k n : Nat) :
    josephus_step_collatz_two_iterate (k + 1) n =
      josephus_step_collatz_two_iterate k
        (Josephus32.step (collatz (collatz n))) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [josephus_step_collatz_two_iterate]
    exact congrArg (fun x => Josephus32.step (collatz (collatz x))) ih

/-- 每条压缩轨道都会到达零或一个模四非零的值。 -/
theorem josephus_step_collatz_two_iterate_reaches_stable (n : Nat) :
    ∃ k, josephus_step_collatz_two_iterate k n = 0 ∨
      josephus_step_collatz_two_iterate k n % 4 ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn0 : n = 0
    · exact ⟨0, Or.inl (by simp [josephus_step_collatz_two_iterate, hn0])⟩
    by_cases hstable : n % 4 ≠ 0
    · exact ⟨0, Or.inr (by
        simpa [josephus_step_collatz_two_iterate] using hstable)⟩
    · have h4 : n % 4 = 0 := by omega
      have hpos : 0 < n := by omega
      have hlt : Josephus32.step (collatz (collatz n)) < n :=
        (josephus_step_collatz_two_lt_iff n).mpr ⟨hpos, h4⟩
      obtain ⟨k, hk⟩ := ih _ hlt
      refine ⟨k + 1, ?_⟩
      rw [josephus_step_collatz_two_iterate_succ_right]
      exact hk
/-- 若输入为 `4 * 6^k * q`，前 `k` 步恰好缩放到 `4 * q`。 -/
theorem josephus_step_collatz_two_iterate_scaled (k q : Nat) :
    josephus_step_collatz_two_iterate k (4 * 6^k * q) = 4 * q := by
  induction k generalizing q with
  | zero => simp [josephus_step_collatz_two_iterate]
  | succ k ih =>
    simp only [josephus_step_collatz_two_iterate]
    have hin : 4 * 6^(k + 1) * q = 4 * 6^k * (6 * q) := by
      rw [Nat.pow_succ]
      simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [hin, ih (6 * q)]
    have he : (4 * (6 * q)) % 2 = 0 := by omega
    rw [josephus_step_collatz_two_even (4 * (6 * q)) he]
    have h4 : (4 * (6 * q)) % 4 = 0 := by omega
    simp only [ite_eq_left h4]
    omega

/-- 连续缩放族的商式接口：同一轨道也可写成初值除以 `6^k`。 -/
theorem josephus_step_collatz_two_iterate_scaled_div (k q : Nat) :
    josephus_step_collatz_two_iterate k (4 * 6^k * q) =
      (4 * 6^k * q) / 6^k := by
  rw [josephus_step_collatz_two_iterate_scaled]
  have hp : 0 < 6^k := Nat.pow_pos (a := 6) (n := k) (by decide)
  calc
    4 * q = (4 * q) * 6^k / 6^k := by
      symm
      exact Nat.mul_div_left (4 * q) hp
    _ = (4 * 6^k * q) / 6^k := by
      simp [Nat.mul_assoc, Nat.mul_comm]

/-- 压缩后的两步 Collatz 映射满射，原像由目标的模 2、模 4 分支构造。 -/
theorem josephus_step_collatz_two_surjective :
    Function.Surjective (fun n => Josephus32.step (collatz (collatz n))) := by
  intro y
  by_cases hy : y % 2 = 1
  · refine ⟨y, ?_⟩
    exact josephus_step_collatz_two_odd y hy
  · have hy2 : y % 2 = 0 := by omega
    by_cases h4 : y % 4 = 0
    · refine ⟨6 * y, ?_⟩
      change Josephus32.step (collatz (collatz (6 * y))) = y
      have h6 : (6 * y) % 2 = 0 := by omega
      have h6mod : (6 * y) % 4 = 0 := by omega
      rw [josephus_step_collatz_two_even (6 * y) h6, ite_eq_left h6mod]
      omega
    · refine ⟨y, ?_⟩
      change Josephus32.step (collatz (collatz y)) = y
      rw [josephus_step_collatz_two_even y hy2, ite_eq_right h4]
/-- 任意输出值的完整纤维：恒等输入支，加上 0 mod 4 的缩放原像支。 -/
theorem josephus_step_collatz_two_fiber (n y : Nat) :
    Josephus32.step (collatz (collatz n)) = y ↔
      (n % 2 = 1 ∧ n = y) ∨
      (n % 4 = 0 ∧ n / 6 = y) ∨
      (n % 4 = 2 ∧ n = y) := by
  by_cases ho : n % 2 = 1
  · rw [josephus_step_collatz_two_odd n ho]
    constructor
    · intro h
      exact Or.inl ⟨ho, h⟩
    · rintro (⟨_, h⟩ | ⟨h4, h⟩ | ⟨h2, h⟩)
      · exact h
      · omega
      · exact h
  · have he : n % 2 = 0 := by omega
    rw [josephus_step_collatz_two_even n he]
    by_cases h4 : n % 4 = 0
    · simp only [ite_eq_left h4]
      constructor
      · intro h
        exact Or.inr (Or.inl ⟨h4, h⟩)
      · rintro (⟨ho, hn⟩ | ⟨_, h⟩ | ⟨h2, hn⟩)
        · omega
        · exact h
        · omega
    · have h2 : n % 4 = 2 := by omega
      simp only [ite_eq_right h4]
      constructor
      · intro h
        exact Or.inr (Or.inr ⟨h2, h⟩)
      · rintro (⟨ho, hn⟩ | ⟨h4', hdiv⟩ | ⟨_, hn⟩)
        · omega
        · omega
        · exact hn

/-- 按输出模 4 分类，给出每个目标的全部显式原像。 -/
theorem josephus_step_collatz_two_fiber_explicit (n y : Nat) :
    Josephus32.step (collatz (collatz n)) = y ↔
      (y % 2 = 1 ∧ (n = y ∨ n = 6 * y + 2)) ∨
      (y % 4 = 0 ∧ (n = 6 * y ∨ n = 6 * y + 4)) ∨
      (y % 4 = 2 ∧ (n = y ∨ n = 6 * y ∨ n = 6 * y + 4)) := by
  rw [josephus_step_collatz_two_fiber]
  constructor
  · rintro (⟨hnOdd, rfl⟩ | ⟨hn4, hdiv⟩ | ⟨hn2, rfl⟩)
    · exact Or.inl ⟨by omega, Or.inl rfl⟩
    · rcases Nat.mod_two_eq_zero_or_one y with hy0 | hy1
      · have hy4 : y % 4 = 0 ∨ y % 4 = 2 := by omega
        rcases hy4 with h0 | h2
        · rcases Nat.div_add_mod y 6 with h
          have hr : y % 6 < 6 := Nat.mod_lt _ (by decide)
          have hrem : y % 6 % 4 = 0 ∨ y % 6 % 4 = 2 := by omega
          rcases hrem with hrem | hrem
          · exact Or.inr (Or.inl ⟨h0, by omega⟩)
          · exact Or.inr (Or.inl ⟨h0, by omega⟩)
        · exact Or.inr (Or.inr ⟨h2, by omega⟩)
      · omega
    · exact Or.inr (Or.inr ⟨by omega, Or.inl rfl⟩)
  · rintro (⟨hy1, hn⟩ | ⟨hy0, hn⟩ | ⟨hy2, hn⟩)
    · rcases hn with rfl | rfl
      · exact Or.inl ⟨by omega, rfl⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · rcases hn with rfl | rfl
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · rcases hn with rfl | rfl | rfl
      · exact Or.inr (Or.inr ⟨hy2, rfl⟩)
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)

/-- 显式逆像公式给出统一的有限截断界。 -/
theorem josephus_step_collatz_two_fiber_bound (n y : Nat)
    (h : Josephus32.step (collatz (collatz n)) = y) :
    n ≤ 6 * y + 4 := by
  rcases (josephus_step_collatz_two_fiber_explicit n y).mp h with ⟨_, hn⟩ | ⟨_, hn⟩ | ⟨_, hn⟩
  · rcases hn with rfl | rfl <;> omega
  · rcases hn with rfl | rfl <;> omega
  · rcases hn with rfl | rfl | rfl <;> omega



/-- 输出为 0 的原像恰为 0 与 4。 -/
theorem josephus_step_collatz_two_zero_fiber (n : Nat) :
    Josephus32.step (collatz (collatz n)) = 0 ↔ n = 0 ∨ n = 4 := by
  constructor
  · intro h
    by_cases ho : n % 2 = 1
    · rw [josephus_step_collatz_two_odd n ho] at h
      omega
    · have he : n % 2 = 0 := by omega
      rw [josephus_step_collatz_two_even n he] at h
      by_cases h4 : n % 4 = 0
      · simp [h4] at h
        omega
      · simp [h4] at h
        omega
  · intro h
    rcases h with rfl | rfl
    · simp [CollatzIterate.collatz, Josephus32.step]
    · have he : (4 : Nat) % 2 = 0 := by decide
      rw [josephus_step_collatz_two_even 4 he]
      decide

/-- 满射桥接映射不是单射：0 与 4 都映到 0。 -/
theorem josephus_step_collatz_two_not_injective :
    ¬ Function.Injective (fun n => Josephus32.step (collatz (collatz n))) := by
  intro hinj
  have h0 : (fun n => Josephus32.step (collatz (collatz n))) 0 = 0 := by
    simp [CollatzIterate.collatz, Josephus32.step]
  have h4 : (fun n => Josephus32.step (collatz (collatz n))) 4 = 0 := by
    have h := josephus_step_collatz_two_even 4 (by decide : 4 % 2 = 0)
    simpa using h
  have h04 : (0 : Nat) = 4 := hinj (h0.trans h4.symm)
  omega


/-- Josephus 压缩步的奇偶分支由输入模 3 的余数唯一决定。 -/
theorem josephus_step_odd_iff_mod_three_two (n : Nat) :
    Josephus32.step n % 2 = 1 ↔ n % 3 = 2 := by
  unfold Josephus32.step
  omega

/-- Josephus 压缩步为偶数恰当输入模 3 余数为 0 或 1。 -/
theorem josephus_step_even_iff_mod_three_zero_or_one (n : Nat) :
    Josephus32.step n % 2 = 0 ↔ n % 3 = 0 ∨ n % 3 = 1 := by
  unfold Josephus32.step
  omega

/-- Collatz 接在 Josephus 压缩步之后，得到由输入模 3 决定的精确分段式。 -/
theorem collatz_after_josephus_step (n : Nat) :
    collatz (Josephus32.step n) = if n % 3 = 2 then 2 * n else n / 3 := by
  let k := n / 3
  have hd : n = 3 * k + n % 3 := by dsimp [k]; omega
  have hm : n % 3 < 3 := Nat.mod_lt _ (by decide)
  unfold Josephus32.step CollatzIterate.collatz
  by_cases h2 : n % 3 = 2
  · have hs : 2 * n / 3 = 2 * k + 1 := by omega
    have hn : (2 * n / 3) % 2 = 1 := by omega
    simp [h2, hn]
    omega
  · have hc : (2 * n / 3) % 2 = 0 := by omega
    simp [h2, hc]
    omega
/-- 两步 Collatz 接在 Josephus 压缩步后：模 3 余数 2 支回到 n，其余支继续到 C(n/3)。 -/
theorem collatz_two_after_josephus_step (n : Nat) :
    collatz (collatz (Josephus32.step n)) =
      if n % 3 = 2 then n else collatz (n / 3) := by
  rw [collatz_after_josephus_step]
  by_cases h : n % 3 = 2
  · simp [h, CollatzIterate.collatz_even (by omega : (2 * n) % 2 = 0)]
  · simp [h]
/-- 模 6 展开二次复合；余数 2、4、5 三支精确回到输入。 -/
theorem collatz_two_after_josephus_step_mod_six (n : Nat) :
    collatz (collatz (Josephus32.step n)) =
      if n % 6 = 0 then n / 6 else
      if n % 6 = 1 then (n - 1) / 6 else
      if n % 6 = 2 then n else
      if n % 6 = 3 then n + 1 else n := by
  rw [collatz_two_after_josephus_step]
  by_cases h0 : n % 6 = 0
  · have h3 : n % 3 = 0 := by omega
    have he : (n / 3) % 2 = 0 := by omega
    simp [h0, h3, CollatzIterate.collatz_even he]
    omega
  · by_cases h1 : n % 6 = 1
    · have h3 : n % 3 = 1 := by omega
      have he : (n / 3) % 2 = 0 := by omega
      simp [h1, h3, CollatzIterate.collatz_even he]
      omega
    · by_cases h2 : n % 6 = 2
      · have h3 : n % 3 = 2 := by omega
        simp [h2, h3]
      · by_cases h3 : n % 6 = 3
        · have hm : n % 3 = 0 := by omega
          have ho : (n / 3) % 2 = 1 := by omega
          simp [h3, hm, CollatzIterate.collatz_odd ho]
          omega
        · have hmod : n % 6 = 4 ∨ n % 6 = 5 := by omega
          rcases hmod with h4 | h5
          · have hm : n % 3 = 1 := by omega
            have ho : (n / 3) % 2 = 1 := by omega
            simp [h4, hm, CollatzIterate.collatz_odd ho]
            omega
          · have hm : n % 3 = 2 := by omega
            simp [h5, hm]


/-- 二次复合回到输入，当且仅当 n=0 或模 6 余数属于 2、4、5。 -/
theorem collatz_two_after_josephus_step_fixed_iff (n : Nat) :
    collatz (collatz (Josephus32.step n)) = n ↔
      n = 0 ∨ n % 6 = 2 ∨ n % 6 = 4 ∨ n % 6 = 5 := by
  rw [collatz_two_after_josephus_step_mod_six]
  have hn : n = 6 * (n / 6) + n % 6 := by omega
  constructor
  · intro h
    by_cases h0 : n % 6 = 0
    · simp [h0] at h
      have hdiv : n / 6 = n := h
      rw [hn] at hdiv
      omega
    · by_cases h1 : n % 6 = 1
      · simp [h1] at h
        left
        omega
      · by_cases h2 : n % 6 = 2
        · exact Or.inr (Or.inl h2)
        · by_cases h3 : n % 6 = 3
          · simp [h3] at h
          · have h45 : n % 6 = 4 ∨ n % 6 = 5 := by omega
            rcases h45 with h4 | h5
            · exact Or.inr (Or.inr (Or.inl h4))
            · exact Or.inr (Or.inr (Or.inr h5))
  · rintro (hn0 | h2 | h4 | h5)
    · subst n
      rfl
    · simp [h2]
    · simp [h4]
    · simp [h5]

/-- 二次复合相对输入至多增加 1。 -/
theorem collatz_two_after_josephus_step_le (n : Nat) :
    collatz (collatz (Josephus32.step n)) ≤ n + 1 := by
  rw [collatz_two_after_josephus_step_mod_six]
  have hd : n = 6 * (n / 6) + n % 6 := by omega
  have hm : n % 6 < 6 := Nat.mod_lt _ (by omega)
  by_cases h0 : n % 6 = 0
  · simp [h0]
    omega
  · by_cases h1 : n % 6 = 1
    · simp [h1]
      omega
    · by_cases h2 : n % 6 = 2
      · simp [h2]
      · by_cases h3 : n % 6 = 3
        · simp [h3]
        · have h45 : n % 6 = 4 ∨ n % 6 = 5 := by omega
          rcases h45 with h4 | h5
          · simp [h4]
          · simp [h5]

/-- 二次复合恰在输入模 6 余 3 时上涨 1。 -/
theorem collatz_two_after_josephus_step_eq_succ_iff (n : Nat) :
    collatz (collatz (Josephus32.step n)) = n + 1 ↔ n % 6 = 3 := by
  rw [collatz_two_after_josephus_step_mod_six]
  have hd : n = 6 * (n / 6) + n % 6 := by omega
  have hm : n % 6 < 6 := Nat.mod_lt _ (by omega)
  constructor
  · intro h
    by_cases h0 : n % 6 = 0
    · simp [h0] at h
      omega
    · by_cases h1 : n % 6 = 1
      · simp [h1] at h
        omega
      · by_cases h2 : n % 6 = 2
        · simp [h2] at h
        · by_cases h3 : n % 6 = 3
          · exact h3
          · have h45 : n % 6 = 4 ∨ n % 6 = 5 := by omega
            rcases h45 with h4 | h5
            · simp [h4] at h
            · simp [h5] at h
  · intro h
    simp [h]

/-- 非唯一上涨余数支均不增加输入。 -/
theorem collatz_two_after_josephus_step_le_self_iff (n : Nat) :
    collatz (collatz (Josephus32.step n)) ≤ n ↔ n % 6 ≠ 3 := by
  constructor
  · intro h h3
    have heq := (collatz_two_after_josephus_step_eq_succ_iff n).mpr h3
    omega
  · intro h
    have hle := collatz_two_after_josephus_step_le n
    have hneq : collatz (collatz (Josephus32.step n)) ≠ n + 1 := by
      intro heq
      exact h ((collatz_two_after_josephus_step_eq_succ_iff n).mp heq)
    omega

/-- F(n) 落入模 6 余数 3，当且仅当原输入落入两个模 36 类。 -/
theorem collatz_two_after_josephus_step_mod_six_three_iff (n : Nat) :
    collatz (collatz (Josephus32.step n)) % 6 = 3 ↔ n % 36 = 18 ∨ n % 36 = 19 := by
  rw [collatz_two_after_josephus_step_mod_six]
  have hm : n % 6 < 6 := Nat.mod_lt _ (by omega)
  constructor
  · intro h
    by_cases h0 : n % 6 = 0
    · simp [h0] at h
      omega
    · by_cases h1 : n % 6 = 1
      · simp [h1] at h
        omega
      · by_cases h2 : n % 6 = 2
        · simp [h2] at h
        · by_cases h3 : n % 6 = 3
          · simp [h3] at h
            omega
          · have h45 : n % 6 = 4 ∨ n % 6 = 5 := by omega
            rcases h45 with h4 | h5
            · simp [h4] at h
            · simp [h5] at h
  · intro h
    rcases h with h18 | h19
    · have h0 : n % 6 = 0 := by omega
      have hq : n / 6 % 6 = 3 := by omega
      simp [h0, hq]
    · have h1 : n % 6 = 1 := by omega
      have hq : (n - 1) / 6 % 6 = 3 := by omega
      simp [h1, hq]

/-- 模 36 的两类商余数拉回到原输入后对应四个模 216 类。 -/
theorem collatz_after_josephus_step_mod36_pullback (n : Nat) :
    collatz (collatz (Josephus32.step n)) % 36 = 18 ∨
      collatz (collatz (Josephus32.step n)) % 36 = 19 ↔
      n % 216 = 108 ∨ n % 216 = 109 ∨ n % 216 = 114 ∨ n % 216 = 115 := by
  rw [collatz_two_after_josephus_step_mod_six]
  have hm : n % 6 < 6 := Nat.mod_lt _ (by omega)
  constructor
  · intro h
    by_cases h0 : n % 6 = 0
    · simp [h0] at h
      omega
    · by_cases h1 : n % 6 = 1
      · simp [h1] at h
        omega
      · by_cases h2 : n % 6 = 2
        · simp [h2] at h
          omega
        · by_cases h3 : n % 6 = 3
          · simp [h3] at h
            omega
          · have h45 : n % 6 = 4 ∨ n % 6 = 5 := by omega
            rcases h45 with h4 | h5
            · simp [h4] at h
              omega
            · simp [h5] at h
              omega
  · intro h
    rcases h with h108 | h109 | h114 | h115
    · have h0 : n % 6 = 0 := by omega
      have hq : n / 6 % 36 = 18 := by omega
      simp [h0, hq]
    · have h1 : n % 6 = 1 := by omega
      have hq : (n - 1) / 6 % 36 = 18 := by omega
      simp [h1, hq]
    · have h0 : n % 6 = 0 := by omega
      have hq : n / 6 % 36 = 19 := by omega
      simp [h0, hq]
    · have h1 : n % 6 = 1 := by omega
      have hq : (n - 1) / 6 % 36 = 19 := by omega
      simp [h1, hq]

/-- 模 216 四类再拉回一次，得到八个模 1296 原像类。 -/
theorem collatz_after_josephus_step_mod216_pullback (n : Nat) :
    collatz (collatz (Josephus32.step n)) % 216 = 108 ∨
      collatz (collatz (Josephus32.step n)) % 216 = 109 ∨
      collatz (collatz (Josephus32.step n)) % 216 = 114 ∨
      collatz (collatz (Josephus32.step n)) % 216 = 115 ↔
      n % 1296 = 648 ∨ n % 1296 = 649 ∨ n % 1296 = 654 ∨ n % 1296 = 655 ∨
      n % 1296 = 684 ∨ n % 1296 = 685 ∨ n % 1296 = 690 ∨ n % 1296 = 691 := by
  rw [collatz_two_after_josephus_step_mod_six]
  have hm : n % 6 < 6 := Nat.mod_lt _ (by omega)
  constructor
  · intro h
    by_cases h0 : n % 6 = 0
    · simp [h0] at h
      omega
    · by_cases h1 : n % 6 = 1
      · simp [h1] at h
        omega
      · by_cases h2 : n % 6 = 2
        · simp [h2] at h
          omega
        · by_cases h3 : n % 6 = 3
          · simp [h3] at h
            omega
          · by_cases h4 : n % 6 = 4
            · simp [h4] at h
              omega
            · have h5 : n % 6 = 5 := by omega
              simp [h5] at h
              omega
  · intro h
    rcases h with h648 | h649 | h654 | h655 | h684 | h685 | h690 | h691
    · have h0 : n % 6 = 0 := by omega
      have hq : n / 6 % 216 = 108 := by omega
      simp [h0, hq]
    · have h1 : n % 6 = 1 := by omega
      have hq : (n - 1) / 6 % 216 = 108 := by omega
      simp [h1, hq]
    · have h0 : n % 6 = 0 := by omega
      have hq : n / 6 % 216 = 109 := by omega
      simp [h0, hq]
    · have h1 : n % 6 = 1 := by omega
      have hq : (n - 1) / 6 % 216 = 109 := by omega
      simp [h1, hq]
    · have h0 : n % 6 = 0 := by omega
      have hq : n / 6 % 216 = 114 := by omega
      simp [h0, hq]
    · have h1 : n % 6 = 1 := by omega
      have hq : (n - 1) / 6 % 216 = 114 := by omega
      simp [h1, hq]
    · have h0 : n % 6 = 0 := by omega
      have hq : n / 6 % 216 = 115 := by omega
      simp [h0, hq]
    · have h1 : n % 6 = 1 := by omega
      have hq : (n - 1) / 6 % 216 = 115 := by omega
      simp [h1, hq]

/-- 第三次二次复合上涨，恰对应模 216 的四个输入余数类。 -/
theorem collatz_two_after_josephus_step_iterate_three_growth_iff (n : Nat) :
    collatz (collatz (Josephus32.step (collatz (collatz (Josephus32.step (collatz (collatz (Josephus32.step n)))))))) =
      collatz (collatz (Josephus32.step (collatz (collatz (Josephus32.step n))))) + 1 ↔
      n % 216 = 108 ∨ n % 216 = 109 ∨ n % 216 = 114 ∨ n % 216 = 115 := by
  let f : Nat → Nat := fun x => collatz (collatz (Josephus32.step x))
  change f (f (f n)) = f (f n) + 1 ↔ _
  calc
    f (f (f n)) = f (f n) + 1 ↔ f (f n) % 6 = 3 :=
      collatz_two_after_josephus_step_eq_succ_iff (f (f n))
    _ ↔ f n % 36 = 18 ∨ f n % 36 = 19 :=
      collatz_two_after_josephus_step_mod_six_three_iff (f n)
    _ ↔ n % 216 = 108 ∨ n % 216 = 109 ∨ n % 216 = 114 ∨ n % 216 = 115 :=
      collatz_after_josephus_step_mod36_pullback n


/-- 第四次二次复合上涨，恰对应模 1296 的八个输入余数类。 -/
theorem collatz_two_after_josephus_step_iterate_four_growth_iff (n : Nat) :
    collatz (collatz (Josephus32.step
      (collatz (collatz (Josephus32.step
        (collatz (collatz (Josephus32.step
          (collatz (collatz (Josephus32.step n))))))))))) =
      collatz (collatz (Josephus32.step
        (collatz (collatz (Josephus32.step
          (collatz (collatz (Josephus32.step n)))))))) + 1 ↔
      n % 1296 = 648 ∨ n % 1296 = 649 ∨ n % 1296 = 654 ∨ n % 1296 = 655 ∨
      n % 1296 = 684 ∨ n % 1296 = 685 ∨ n % 1296 = 690 ∨ n % 1296 = 691 := by
  let f : Nat → Nat := fun x => collatz (collatz (Josephus32.step x))
  change f (f (f (f n))) = f (f (f n)) + 1 ↔ _
  calc
    f (f (f (f n))) = f (f (f n)) + 1 ↔ f (f (f n)) % 6 = 3 :=
      collatz_two_after_josephus_step_eq_succ_iff (f (f (f n)))
    _ ↔ f (f n) % 36 = 18 ∨ f (f n) % 36 = 19 :=
      collatz_two_after_josephus_step_mod_six_three_iff (f (f n))
    _ ↔ f n % 216 = 108 ∨ f n % 216 = 109 ∨ f n % 216 = 114 ∨ f n % 216 = 115 :=
      collatz_after_josephus_step_mod36_pullback (f n)
    _ ↔ n % 1296 = 648 ∨ n % 1296 = 649 ∨ n % 1296 = 654 ∨ n % 1296 = 655 ∨
      n % 1296 = 684 ∨ n % 1296 = 685 ∨ n % 1296 = 690 ∨ n % 1296 = 691 :=
      collatz_after_josephus_step_mod216_pullback n

/-- 再复合后上涨恰对应原输入模 36 余数 18 或 19。 -/
theorem collatz_two_after_josephus_step_iterate_two_growth_iff (n : Nat) :
    collatz (collatz (Josephus32.step (collatz (collatz (Josephus32.step n))))) =
      collatz (collatz (Josephus32.step n)) + 1 ↔ n % 36 = 18 ∨ n % 36 = 19 := by
  rw [collatz_two_after_josephus_step_eq_succ_iff]
  rw [collatz_two_after_josephus_step_mod_six]
  have hm : n % 6 < 6 := Nat.mod_lt _ (by omega)
  constructor
  · intro h
    by_cases h0 : n % 6 = 0
    · simp [h0] at h
      omega
    · by_cases h1 : n % 6 = 1
      · simp [h1] at h
        omega
      · by_cases h2 : n % 6 = 2
        · simp [h2] at h
        · by_cases h3 : n % 6 = 3
          · simp [h3] at h
            omega
          · have h45 : n % 6 = 4 ∨ n % 6 = 5 := by omega
            rcases h45 with h4 | h5
            · simp [h4] at h
            · simp [h5] at h
  · intro h
    rcases h with h18 | h19
    · have h0 : n % 6 = 0 := by omega
      have hq : n / 6 % 6 = 3 := by omega
      simp [h0, hq]
    · have h1 : n % 6 = 1 := by omega
      have hq : (n - 1) / 6 % 6 = 3 := by omega
      simp [h1, hq]

/-- 唯一上涨分支只上涨一次：模 6 余数 3 到 n+1，随后余数 4 固定于 n+1。 -/
theorem collatz_two_after_josephus_step_growth_then_fixed (n : Nat)
    (h : n % 6 = 3) :
    collatz (collatz (Josephus32.step n)) = n + 1 ∧
      collatz (collatz (Josephus32.step (n + 1))) = n + 1 := by
  constructor
  · rw [collatz_two_after_josephus_step_mod_six]
    simp [h]
  · rw [collatz_two_after_josephus_step_mod_six]
    have h4 : (n + 1) % 6 = 4 := by omega
    simp [h4]

/-- 两次二次复合迭代后，输入至多增加 1。 -/
theorem collatz_two_after_josephus_step_iterate_two_le (n : Nat) :
    collatz (collatz (Josephus32.step (collatz (collatz (Josephus32.step n))))) ≤ n + 1 := by
  let f : Nat → Nat := fun x => collatz (collatz (Josephus32.step x))
  by_cases hg : f n = n + 1
  · have hm : n % 6 = 3 :=
      (collatz_two_after_josephus_step_eq_succ_iff n).mp (by simpa [f] using hg)
    have hp := (collatz_two_after_josephus_step_growth_then_fixed n hm).2
    change f (f n) ≤ n + 1
    rw [hg]
    dsimp [f]
    omega
  · have hle := collatz_two_after_josephus_step_le n
    have hn : f n ≤ n := by dsimp [f] at *; omega
    have hnext := collatz_two_after_josephus_step_le (f n)
    change f (f n) ≤ n + 1
    have hbound : f (f n) ≤ f n + 1 := hnext
    omega

/-- 二次复合的迭代，按步数递归定义。 -/
def collatz_two_after_josephus_step_iterate : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => collatz (collatz (Josephus32.step (collatz_two_after_josephus_step_iterate k n)))

/-- 任意 k 步迭代至多比初值增加 k。 -/
theorem collatz_two_after_josephus_step_iterate_le (k n : Nat) :
    collatz_two_after_josephus_step_iterate k n ≤ n + k := by
  induction k with
  | zero => simp [collatz_two_after_josephus_step_iterate]
  | succ k ih =>
    simp [collatz_two_after_josephus_step_iterate]
    have h := collatz_two_after_josephus_step_le (collatz_two_after_josephus_step_iterate k n)
    omega
/-- 每个偶数步子列按两次二次复合递归。 -/
def collatz_two_after_josephus_step_even_iterate : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => collatz (collatz (Josephus32.step (collatz (collatz (Josephus32.step (collatz_two_after_josephus_step_even_iterate k n))))))

/-- 偶数步迭代至多比初值增加一半步数。 -/
theorem collatz_two_after_josephus_step_even_iterate_le (k n : Nat) :
    collatz_two_after_josephus_step_even_iterate k n ≤ n + k := by
  induction k with
  | zero => simp [collatz_two_after_josephus_step_even_iterate]
  | succ k ih =>
    simp [collatz_two_after_josephus_step_even_iterate]
    have h := collatz_two_after_josephus_step_iterate_two_le (collatz_two_after_josephus_step_even_iterate k n)
    omega


/-- 反向复合的精确缺损：仅当输入余数为 1 时少 1；因此 `jnext` 不是 `Josephus32.step` 的双向逆。 -/
theorem jnext_after_step (n : Nat) :
    jnext (Josephus32.step n) = n - (if n % 3 = 1 then 1 else 0) := by
  let k := n / 3
  have hdecomp : n = 3 * k + n % 3 := by dsimp [k]; omega
  have hr : n % 3 < 3 := Nat.mod_lt _ (by decide)
  by_cases h0 : n % 3 = 0
  · have hn : n = 3 * k := by omega
    have hs : 2 * (3 * k) / 3 = 2 * k := by omega
    rw [hn]
    simp only [Josephus32.step, hs]
    unfold jnext
    rw [show 3 * (2 * k) + 1 = 2 * (3 * k) + 1 by omega]
    rw [Nat.mul_add_div (by decide : 0 < 2) (3 * k) 1]
    simp
  · by_cases h1 : n % 3 = 1
    · have hn : n = 3 * k + 1 := by omega
      have hs : 2 * (3 * k + 1) / 3 = 2 * k := by omega
      rw [hn]
      simp only [Josephus32.step, hs]
      unfold jnext
      rw [show 3 * (2 * k) + 1 = 2 * (3 * k) + 1 by omega]
      rw [Nat.mul_add_div (by decide : 0 < 2) (3 * k) 1]
      simp
    · have hn : n = 3 * k + 2 := by omega
      have hs : 2 * (3 * k + 2) / 3 = 2 * k + 1 := by omega
      rw [hn]
      simp only [Josephus32.step, hs]
      unfold jnext
      rw [show 3 * (2 * k + 1) + 1 = 2 * (3 * k + 2) by omega]
      rw [show 2 * (3 * k + 2) = (3 * k + 2) * 2 by omega]
      rw [Nat.mul_div_left _ (by decide : 0 < 2)]
      simp

/-- **单步展开**：`2·jnext x = 3x + (x % 2)`。 -/
theorem two_jnext (x : Nat) : 2 * jnext x = 3 * x + x % 2 := by
  unfold jnext
  have hdm := Nat.div_add_mod (3 * x + 1) 2
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · have hm : (3 * x + 1) % 2 = 1 := by omega
    omega
  · have hm : (3 * x + 1) % 2 = 0 := by omega
    omega

/-- **因子 3 穿过 Collatz 的代价**：`3·C(y) = C(3y) + 2·(y % 2)`。

- `y` 偶：`3·(y/2) = (3y)/2`，精确，代价 0
- `y` 奇：`3·(3y+1) = 9y+3 = (9y+1) + 2`，多 2

**反例形状**：漏掉 `2·(y%2)` 时 `y = 1` 给 `12 ≠ 10`（坏样本 `JnextC_three.lean.bad`）。 -/
theorem three_mul_collatz (y : Nat) :
    3 * collatz y = collatz (3 * y) + 2 * (y % 2) := by
  rcases Nat.mod_two_eq_zero_or_one y with h | h
  · rw [collatz_even h, h]
    obtain ⟨k, hk⟩ : ∃ k, y = 2 * k := ⟨y / 2, by omega⟩
    subst hk
    have : (3 * (2 * k)) % 2 = 0 := by omega
    rw [collatz_even this]
    omega
  · rw [collatz_odd h, h]
    have h3 : (3 * y) % 2 = 1 := by omega
    rw [collatz_odd h3]
    omega

/-- 判据：两条单步律在 x = 1..20 上对拍。 -/
def checkSteps : Bool :=
  (List.range 20).all (fun i =>
    let x := i + 1
    (2 * jnext x == 3 * x + x % 2) &&
    (3 * collatz x == collatz (3 * x) + 2 * (x % 2)))

end JnextC

-- 判据：签名里必须是 CollatzIterate.collatz，不是 JnextC.collatz
#check @JnextC.jnext_odd
#check @JnextC.jnext_even

#guard JnextC.checkSteps

#print axioms JnextC.jnext_two_mul
#print axioms JnextC.jnext_odd
#print axioms JnextC.jnext_even
#print axioms JnextC.two_jnext
#print axioms JnextC.three_mul_collatz

/-!
## k 任意：`2^k · jiter k x = 3^k · x + lost k x`

`jiter` 定义为**向外累积**（`jnext (jiter k x)`），与 `lost` 的递归方向对齐。
-/

namespace JnextC

open JosephusW CollatzIterate

/-- `jnext` 的迭代，向外累积。 -/
def jiter : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => jnext (jiter k x)

/-- 修正项：`lost (k+1) x = 3·lost k x + 2^k·(jiter k x % 2)`。 -/
def lost : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => 3 * lost k x + 2 ^ k * (jiter k x % 2)

/-- **k 任意**：`2^k · jiter k x = 3^k · x + lost k x`。 -/
theorem jiter_expand (k x : Nat) : 2 ^ k * jiter k x = 3 ^ k * x + lost k x := by
  induction k with
  | zero => simp [jiter, lost]
  | succ k ih =>
    have h1 : jiter (k + 1) x = jnext (jiter k x) := rfl
    rw [h1]
    have h2 : 2 * jnext (jiter k x) = 3 * jiter k x + jiter k x % 2 :=
      two_jnext (jiter k x)
    have h3 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have h4 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have h5 : lost (k + 1) x = 3 * lost k x + 2 ^ k * (jiter k x % 2) := rfl
    rw [h3, h4, h5]
    have hm : 2 * 2 ^ k * jnext (jiter k x) = 2 ^ k * (2 * jnext (jiter k x)) := by
      ac_rfl
    rw [hm, h2]
    have he : 2 ^ k * (3 * jiter k x + jiter k x % 2)
        = 3 * (2 ^ k * jiter k x) + 2 ^ k * (jiter k x % 2) := by
      rw [Nat.mul_add]
      congr 1
      ac_rfl
    rw [he, ih]
    rw [Nat.mul_add 3 (3 ^ k * x) (lost k x)]
    ac_rfl

/-- At k=2, x=2, the concrete guess jiter 2 2 = 3 * citer 3 2 fails;
the exact loss correction cannot be discarded. -/
theorem jiter_two_two_factor_counterexample :
    jiter 2 2 = 5 ∧ CollatzIterate.citer 3 2 = 2 ∧
      jiter 2 2 ≠ 3 * CollatzIterate.citer 3 2 := by
  decide


/-- Along an all-odd Jnext prefix, the exact correction is 3^k - 2^k. -/
theorem lost_eq_three_pow_sub_two_pow_of_odd_prefix {k x : Nat}
    (h : ∀ i < k, jiter i x % 2 = 1) :
    lost k x = 3 ^ k - 2 ^ k := by
  induction k generalizing x with
  | zero => simp [lost]
  | succ k ih =>
    have hlast : jiter k x % 2 = 1 := h k (by omega)
    have hprefix : ∀ i < k, jiter i x % 2 = 1 := fun i hi => h i (by omega)
    have hpow : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
    rw [lost, ih hprefix, hlast, Nat.pow_succ, Nat.pow_succ]
    omega

/-- The all-odd prefix has the exact affine endpoint relation. -/
theorem jiter_add_one_of_odd_prefix {k x : Nat}
    (h : ∀ i < k, jiter i x % 2 = 1) :
    2 ^ k * (jiter k x + 1) = 3 ^ k * (x + 1) := by
  have hlost := lost_eq_three_pow_sub_two_pow_of_odd_prefix h
  have hpow : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
  rw [Nat.mul_add, jiter_expand, hlost, Nat.mul_add]
  omega

/-- Every all-odd Jnext prefix ends at a state whose successor is
divisible by the corresponding power of three. -/
theorem jiter_prefix_endpoint_add_one_dvd_three_pow {k x : Nat}
    (h : ∀ i < k, jiter i x % 2 = 1) :
    3 ^ k ∣ jiter k x + 1 := by
  have he := jiter_add_one_of_odd_prefix h
  have hmul : 3 ^ k ∣ 2 ^ k * (jiter k x + 1) := by
    rw [he]
    exact ⟨x + 1, rfl⟩
  have hc : Nat.Coprime (3 ^ k) (2 ^ k) :=
    (Nat.Coprime.pow_left k (by decide : Nat.Coprime 3 2)).pow_right k
  exact hc.dvd_of_dvd_mul_left hmul

/-- The all-odd prefix state is the exact quotient of 3^k*(x+1) by 2^k. -/
theorem jiter_prefix_as_exact_quotient {k x : Nat}
    (h : ∀ i < k, jiter i x % 2 = 1) :
    jiter k x = (3 ^ k * (x + 1)) / 2 ^ k - 1 := by
  have he := jiter_add_one_of_odd_prefix h
  have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hquot : (2 ^ k * (jiter k x + 1)) / 2 ^ k = jiter k x + 1 :=
    Nat.mul_div_cancel_left _ hp
  have hdiv : (3 ^ k * (x + 1)) / 2 ^ k = jiter k x + 1 := by
    rw [← he]
    exact hquot
  omega

/-- 每个约瑟夫迭代步都可构造出对应的考拉兹奇偶分支。 -/
theorem jiter_succ_branch (k x : Nat) :
    jiter (k + 1) x =
      if jiter k x % 2 = 1 then collatz (collatz (jiter k x))
      else 3 * collatz (jiter k x) := by
  change jnext (jiter k x) = _
  by_cases ho : jiter k x % 2 = 1
  · simp [ho, jnext_odd]
  · have he : jiter k x % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one (jiter k x) with h | h
      · exact h
      · exact (ho h).elim
    simp [jnext_even, he]
private theorem jiter_shift (i x : Nat) : jiter i (jnext x) = jiter (i + 1) x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change jnext (jiter i (jnext x)) = jnext (jiter (i + 1) x)
    rw [ih]

/-- 前 k 个约瑟夫输入全为奇数，当且仅当起点模 2^k 余 −1。 -/
theorem jiter_odd_prefix_iff (k x : Nat) :
    (∀ i < k, jiter i x % 2 = 1) ↔ 2 ^ k ∣ x + 1 := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hsplit : (∀ i < k + 1, jiter i x % 2 = 1) ↔
        x % 2 = 1 ∧ ∀ i < k, jiter i (jnext x) % 2 = 1 := by
      constructor
      · intro h
        exact ⟨h 0 (by omega), fun i hi => by rw [jiter_shift]; exact h (i + 1) (by omega)⟩
      · rintro ⟨h0, hs⟩ (i | i) hi
        · exact h0
        · rw [← jiter_shift]
          exact hs i (by omega)
    rw [hsplit, ih]
    have heq (ho : x % 2 = 1) : 2 * (jnext x + 1) = 3 * (x + 1) := by
      have h := two_jnext x
      omega
    have hc : (2 ^ (k + 1)).Coprime 3 := (show Nat.Coprime 2 3 by decide).pow_left _
    constructor
    · rintro ⟨ho, hy⟩
      have h : 2 ^ (k + 1) ∣ 3 * (x + 1) := by
        rw [← heq ho, pow_succ']
        exact Nat.mul_dvd_mul_left 2 hy
      exact hc.dvd_of_dvd_mul_left h
    · intro hx
      have h2 : 2 ∣ x + 1 := dvd_trans (by simp [Nat.pow_dvd_pow 2 (show 1 ≤ k + 1 by omega)]) hx
      have ho : x % 2 = 1 := by rw [Nat.dvd_iff_mod_eq_zero] at h2; omega
      refine ⟨ho, Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) ?_⟩
      rw [heq ho, ← pow_succ']
      exact dvd_trans hx (Nat.dvd_mul_left _ _)
/-- For a fixed all-odd prefix length, the Jnext endpoint map has exact image:
its outputs are precisely the states whose successor is divisible by 3^k. -/
theorem jiter_prefix_endpoint_range (k y : Nat) :
    (∃ x, 2 ^ k ∣ x + 1 ∧ jiter k x = y) ↔ 3 ^ k ∣ y + 1 := by
  constructor
  · rintro ⟨x, hd, hxy⟩
    have hodd := (jiter_odd_prefix_iff k x).2 hd
    have he := jiter_add_one_of_odd_prefix hodd
    rw [hxy] at he
    have hmul : 3 ^ k ∣ 2 ^ k * (y + 1) := by
      rw [he]
      exact ⟨x + 1, rfl⟩
    have hc : Nat.Coprime (3 ^ k) (2 ^ k) :=
      (Nat.Coprime.pow_left k (by decide : Nat.Coprime 3 2)).pow_right k
    exact hc.dvd_of_dvd_mul_left hmul
  · intro hd
    obtain ⟨q, hq⟩ := hd
    have hqprod : 0 < 3 ^ k * q := by
      rw [← hq]
      exact Nat.succ_pos y
    have hqpos : 0 < q := Nat.pos_of_mul_pos_left hqprod
    let x := 2 ^ k * q - 1
    have hxprod : 0 < 2 ^ k * q :=
      Nat.mul_pos (Nat.pow_pos (by decide : 0 < (2 : Nat))) hqpos
    have hxp : x + 1 = 2 ^ k * q := by
      dsimp [x]
      omega
    have hdiv : 2 ^ k ∣ x + 1 := ⟨q, hxp⟩
    have hodd := (jiter_odd_prefix_iff k x).2 hdiv
    have he := jiter_add_one_of_odd_prefix hodd
    have hmul : 2 ^ k * (jiter k x + 1) = 2 ^ k * (3 ^ k * q) := by
      calc
        2 ^ k * (jiter k x + 1) = 3 ^ k * (x + 1) := he
        _ = 3 ^ k * (2 ^ k * q) := by rw [hxp]
        _ = 2 ^ k * (3 ^ k * q) := by
          calc
            3 ^ k * (2 ^ k * q) = (3 ^ k * 2 ^ k) * q :=
              (Nat.mul_assoc _ _ _).symm
            _ = (2 ^ k * 3 ^ k) * q := by rw [Nat.mul_comm (3 ^ k) (2 ^ k)]
            _ = 2 ^ k * (3 ^ k * q) := Nat.mul_assoc _ _ _
    have hcancel := Nat.mul_left_cancel
      (Nat.pow_pos (by decide : 0 < (2 : Nat))) hmul
    refine ⟨x, hdiv, ?_⟩
    omega

/-- On the exact first-even layer, the same odd quotient parameter is preserved:
x+1=2^k*q iff jiter k x+1=3^k*q, with q odd. -/
theorem first_even_endpoint_odd_quotient_range (k y : Nat) :
    (∃ q, q % 2 = 1 ∧ ∃ x, x + 1 = 2 ^ k * q ∧ jiter k x = y) ↔
      ∃ q, q % 2 = 1 ∧ y + 1 = 3 ^ k * q := by
  constructor
  · rintro ⟨q, hqodd, x, hxp, hxy⟩
    have hdiv : 2 ^ k ∣ x + 1 := ⟨q, hxp⟩
    have hodd := (jiter_odd_prefix_iff k x).2 hdiv
    have he := jiter_add_one_of_odd_prefix hodd
    rw [hxy] at he
    have hcancel := Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < (2 : Nat)))
      (calc
        2 ^ k * (y + 1) = 3 ^ k * (x + 1) := he
        _ = 3 ^ k * (2 ^ k * q) := by rw [hxp]
        _ = 2 ^ k * (3 ^ k * q) := by
          simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm])
    exact ⟨q, hqodd, hcancel⟩
  · rintro ⟨q, hqodd, hqy⟩
    let x := 2 ^ k * q - 1
    have hqpos : 1 ≤ q := by omega
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hprod : 1 ≤ 2 ^ k * q := Nat.mul_le_mul hpow hqpos
    have hxp : x + 1 = 2 ^ k * q := by
      dsimp [x]
      exact Nat.sub_add_cancel hprod
    have hdiv : 2 ^ k ∣ x + 1 := ⟨q, hxp⟩
    have hodd := (jiter_odd_prefix_iff k x).2 hdiv
    have he := jiter_add_one_of_odd_prefix hodd
    have hcancel := Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < (2 : Nat)))
      (calc
        2 ^ k * (jiter k x + 1) = 3 ^ k * (x + 1) := he
        _ = 3 ^ k * (2 ^ k * q) := by rw [hxp]
        _ = 2 ^ k * (3 ^ k * q) := by
          simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm])
    have hend : jiter k x + 1 = y + 1 := by
      calc
        jiter k x + 1 = 3 ^ k * q := hcancel
        _ = y + 1 := hqy.symm
    exact ⟨q, hqodd, x, hxp, by omega⟩


/-- A divisor split index at which the Jnext state is even is unique:
it is exactly the first even state after the odd prefix. -/
theorem first_even_split_index_unique {x k l : Nat}
    (hk : 2 ^ k ∣ x + 1) (hek : jiter k x % 2 = 0)
    (hl : 2 ^ l ∣ x + 1) (hel : jiter l x % 2 = 0) :
    k = l := by
  by_contra hne
  have hkl : k < l ∨ l < k := by omega
  rcases hkl with hkl | hlk
  · have hodd := (jiter_odd_prefix_iff l x).2 hl k hkl
    omega
  · have hodd := (jiter_odd_prefix_iff k x).2 hk l hlk
    omega

/-- 在全奇前缀对应的剩余类上，每个约瑟夫步对应两个标准考拉兹步。 -/
theorem jiter_eq_citer_two_mul_of_dvd (k x : Nat) (h : 2 ^ k ∣ x + 1) :
    jiter k x = citer (2 * k) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hs : 2 ^ k ∣ x + 1 := dvd_trans (Nat.pow_dvd_pow 2 (by omega)) h
    have he : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [he]
    change jnext (jiter k x) = collatz (collatz (citer (2 * k) x))
    have ho := (jiter_odd_prefix_iff (k + 1) x).mpr h k (by omega)
    rw [jnext_odd _ ho, ih hs]
/-- At an even split after an all-odd prefix, the next Josephus state is
exactly three times the corresponding next standard Collatz state. -/
theorem jiter_even_split_next_eq_three_citer (k x : Nat)
    (hdiv : 2 ^ k ∣ x + 1) (he : jiter k x % 2 = 0) :
    jiter (k + 1) x = 3 * CollatzIterate.citer (2 * k + 1) x := by
  have hstate := jiter_eq_citer_two_mul_of_dvd k x hdiv
  have hodd : ¬ jiter k x % 2 = 1 := by omega
  rw [jiter_succ_branch]
  simp only [hodd, ite_false]
  rw [hstate]
  congr 1


/-- 按时间排列的约瑟夫奇偶字。与 `pattern` 不同，`true` 表示奇数。 -/
def josephusPattern : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, x => josephusPattern k x ++ [jiter k x % 2 == 1]

theorem josephusPattern_length (k x : Nat) :
    (josephusPattern k x).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [josephusPattern, ih]

private theorem josephusPattern_cons (k x : Nat) : josephusPattern (k + 1) x =
    (x % 2 == 1) :: josephusPattern k (jnext x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [josephusPattern, ih, josephusPattern, jiter_shift, List.cons_append]


/-- 模 2^k 余 −1 的整个剩余类都产生全奇约瑟夫字。 -/
theorem josephusPattern_odd_prefix_iff (k x : Nat) :
    josephusPattern k x = List.replicate k true ↔ 2 ^ k ∣ x + 1 := by
  induction k generalizing x with
  | zero => simp [josephusPattern]
  | succ k ih =>
    rw [josephusPattern_cons, List.replicate_succ, List.cons.injEq]
    constructor
    · rintro ⟨ht, hs⟩
      have ho : x % 2 = 1 := by
        rw [beq_iff_eq] at ht
        exact ht
      have hd : 2 ^ k ∣ jnext x + 1 := (ih (jnext x)).mp hs
      have htwo := two_jnext x
      have heq : 2 * (jnext x + 1) = 3 * (x + 1) := by omega
      have hmul : 2 ^ (k + 1) ∣ 3 * (x + 1) := by
        rw [← heq, pow_succ']
        exact Nat.mul_dvd_mul_left 2 hd
      exact (show (2 ^ (k + 1)).Coprime 3 by exact (show Nat.Coprime 2 3 by decide).pow_left _).dvd_of_dvd_mul_left hmul
    · intro hd
      have ho : x % 2 = 1 := by
        have h2 : 2 ∣ x + 1 := dvd_trans (by simp [Nat.pow_dvd_pow 2 (show 1 ≤ k + 1 by omega)]) hd
        rw [Nat.dvd_iff_mod_eq_zero] at h2
        omega
      have htwo := two_jnext x
      have hnext : 2 ^ k ∣ jnext x + 1 := by
        have heq : 2 * (jnext x + 1) = 3 * (x + 1) := by omega
        apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
        rw [heq, ← pow_succ']
        exact dvd_trans hd (Nat.dvd_mul_left _ _)
      exact ⟨by rw [beq_iff_eq]; exact ho, (ih (jnext x)).mpr hnext⟩

private theorem jnext_modEq_step (k x y : Nat) (hp : x % 2 = y % 2) :
    (jnext x ≡ jnext y [MOD 2 ^ k]) ↔ (x ≡ y [MOD 2 ^ (k + 1)]) := by
  have hc : (2 ^ (k + 1)).Coprime 3 := (show Nat.Coprime 2 3 by decide).pow_left _
  have factor : (2 * jnext x ≡ 2 * jnext y [MOD 2 ^ (k + 1)]) ↔
      (jnext x ≡ jnext y [MOD 2 ^ k]) := by
    rw [pow_succ']
    exact Nat.ModEq.mul_left_cancel_iff' (by decide)
  rw [← factor, two_jnext, two_jnext, hp]
  constructor
  · intro h
    have hsub : 3 * x ≡ 3 * y [MOD 2 ^ (k + 1)] :=
      Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) h
    apply Nat.modEq_iff_dvd.mpr
    have hd := Nat.modEq_iff_dvd.mp hsub
    simp only [Int.natCast_mul, ← Int.mul_sub] at hd
    refine Int.dvd_of_dvd_mul_right_of_gcd_one hd ?_
    change Nat.gcd ((↑(2 ^ (k + 1) : Nat) : Int).natAbs) 3 = 1
    rw [Int.natAbs_natCast]
    exact hc
  · intro h
    exact (h.mul_left 3).add_right _

/-- 标准考拉兹奇偶字不能确定模 `2^k` 的余数：`1` 和 `3` 的前两位相同，模 `4` 却不同。 -/
theorem collatzPattern_not_modEq (_k : Nat) :
    CollatzIterate.pattern 2 1 = CollatzIterate.pattern 2 3 ∧
      ¬ (1 ≡ 3 [MOD 4]) ∧
      josephusPattern 2 1 ≠ josephusPattern 2 3 := by
  decide

/-- 两起点的 k 位约瑟夫奇偶字相同，当且仅当它们模 2^k 同余。 -/
theorem josephusPattern_eq_iff_modEq (k x y : Nat) :
    josephusPattern k x = josephusPattern k y ↔ x ≡ y [MOD 2 ^ k] := by
  induction k generalizing x y with
  | zero =>
    constructor
    · intro _
      change x % 1 = y % 1
      rw [Nat.mod_one, Nat.mod_one]
    · intro _
      rfl
  | succ k ih =>
    rw [josephusPattern_cons, josephusPattern_cons, List.cons.injEq, ih]
    constructor
    · rintro ⟨hb, hs⟩
      have hp : x % 2 = y % 2 := by
        have hb' : (x % 2 = 1) ↔ (y % 2 = 1) := by
          rw [← beq_iff_eq (a := x % 2) (b := 1), ← beq_iff_eq (a := y % 2) (b := 1), hb]
        rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
          rcases Nat.mod_two_eq_zero_or_one y with hy | hy
        · exact hx.trans hy.symm
        · exact False.elim (by have h := hb'.mpr hy; rw [hx] at h; contradiction)
        · exact False.elim (by have h := hb'.mp hx; rw [hy] at h; contradiction)
        · exact hx.trans hy.symm
      exact (jnext_modEq_step k x y hp).mp hs
    · intro h
      have hp : x % 2 = y % 2 := Nat.ModEq.of_dvd
        (by rw [pow_succ']; exact Nat.dvd_mul_right 2 _) h
      exact ⟨by rw [hp], (jnext_modEq_step k x y hp).mpr h⟩


/-- 前 `k` 次迭代逐位奇偶性相同，就得到相同的有限字。 -/
private theorem josephusPattern_eq_of_parity (k x y : Nat)
    (h : ∀ i < k, jiter i x % 2 = jiter i y % 2) :
    josephusPattern k x = josephusPattern k y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [josephusPattern, josephusPattern, ih (fun i hi => h i (by omega)), h k (by omega)]

/-- 全部约瑟夫奇偶位唯一确定自然数起点。 -/
theorem eq_of_forall_jiter_parity_eq {x y : Nat}
    (h : ∀ i, jiter i x % 2 = jiter i y % 2) : x = y := by
  let k := max x y
  have hx : x < 2 ^ k := lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_two_pow_self)
  have hy : y < 2 ^ k := lt_of_le_of_lt (Nat.le_max_right _ _) (Nat.lt_two_pow_self)
  have hmod := (josephusPattern_eq_iff_modEq k x y).mp
    (josephusPattern_eq_of_parity k x y (fun i _ => h i))
  change x % (2 ^ k) = y % (2 ^ k) at hmod
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hmod

/-- 先走 `d` 步再走 `i` 步，总步数相加。 -/
theorem jiter_add_steps (i d x : Nat) : jiter i (jiter d x) = jiter (d + i) x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change jnext (jiter i (jiter d x)) = jnext (jiter (d + i) x)
    rw [ih]

private theorem lt_jnext_of_positive {x : Nat} (hx : 0 < x) : x < jnext x := by
  have h := two_jnext x
  omega

theorem jiter_ge_start (i x : Nat) : x ≤ jiter i x := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    have h := two_jnext (jiter i x)
    change x ≤ jnext (jiter i x)
    omega

/-- 正整数约瑟夫轨道的任何尾部都不存在正的奇偶周期。 -/
theorem jiter_parity_not_periodic_after {x : Nat} (hx : 0 < x) (s d : Nat) (hd : 0 < d) :
    ¬ ∀ i, jiter (s + i) x % 2 = jiter (s + d + i) x % 2 := by
  intro h
  let y := jiter s x
  have hy : 0 < y := lt_of_lt_of_le hx (jiter_ge_start s x)
  have hfix : y = jiter d y := eq_of_forall_jiter_parity_eq (fun i => by
    simpa only [y, jiter_add_steps] using h i)
  cases d with
  | zero => omega
  | succ n =>
    have hlt := lt_jnext_of_positive (lt_of_lt_of_le hy (jiter_ge_start n y))
    change jiter n y < jiter (n + 1) y at hlt
    have hmono := jiter_ge_start n y
    omega


/-- 用一个精确的有限考拉兹步块表示一位约瑟夫奇偶信息。 -/
def mixedCollatzStep (b : Bool) (x : Nat) : Nat :=
  if b then citer 2 x else 3 * citer 1 x

/-- 从左到右执行有限约瑟夫奇偶字。 -/
def mixedCollatzWord (w : List Bool) (x : Nat) : Nat :=
  w.foldl (fun y b => mixedCollatzStep b y) x

/-- 由当前约瑟夫状态选出的位恰好复现该步。 -/
theorem mixedCollatzStep_eq_jnext (b : Bool) (x : Nat)
    (h : b = (x % 2 == 1)) : mixedCollatzStep b x = jnext x := by
  by_cases ho : x % 2 = 1
  · have hb : b = true := by simpa [ho] using h
    rw [jnext_odd x ho]
    simp [mixedCollatzStep, hb, citer]
  · have he : x % 2 = 0 := by omega
    have hb : b = false := by simpa [he] using h
    rw [jnext_even x he]
    simp [mixedCollatzStep, hb, citer]

/-- 拼接字 `v` 意味着在前缀 `u` 之后执行它。 -/
theorem mixedCollatzWord_append (u v : List Bool) (x : Nat) :
    mixedCollatzWord (u ++ v) x = mixedCollatzWord v (mixedCollatzWord u x) := by
  simp [mixedCollatzWord, List.foldl_append]

/-- 每个有限约瑟夫奇偶字都能由对应的考拉兹步块精确解释。 -/
theorem jiter_eq_mixedCollatzWord (k x : Nat) :
    jiter k x = mixedCollatzWord (josephusPattern k x) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [josephusPattern, mixedCollatzWord_append]
    simp only [mixedCollatzWord, List.foldl_cons, List.foldl_nil, jiter]
    rw [ih]
    exact (mixedCollatzStep_eq_jnext _ _ rfl).symm

/-- 修正项满足精确的前后缀上循环恒等式。 -/
theorem lost_add_cocycle (k d x : Nat) :
    lost (k + d) x = 3 ^ d * lost k x + 2 ^ k * lost d (jiter k x) := by
  have hkd := jiter_expand (k + d) x
  have hk := jiter_expand k x
  have hd := jiter_expand d (jiter k x)
  rw [← jiter_add_steps d k x] at hkd
  rw [pow_add, pow_add] at hkd
  have hmain :
      2 ^ k * (2 ^ d * jiter d (jiter k x)) =
        3 ^ k * 3 ^ d * x +
          (3 ^ d * lost k x + 2 ^ k * lost d (jiter k x)) := by
    calc
      2 ^ k * (2 ^ d * jiter d (jiter k x)) =
          2 ^ k * (3 ^ d * jiter k x + lost d (jiter k x)) := by rw [hd]
      _ = 3 ^ d * (2 ^ k * jiter k x) +
          2 ^ k * lost d (jiter k x) := by
            rw [Nat.mul_add]
            ac_rfl
      _ = 3 ^ k * 3 ^ d * x +
          (3 ^ d * lost k x + 2 ^ k * lost d (jiter k x)) := by
            rw [hk, Nat.mul_add]
            ac_rfl
  have hleft : 2 ^ k * (2 ^ d * jiter d (jiter k x)) =
      2 ^ k * 2 ^ d * jiter d (jiter k x) := by ac_rfl
  rw [hleft] at hmain
  omega



/-- 约瑟夫奇偶字可拆成前缀和从前缀终点出发的字。 -/
theorem josephusPattern_add (k d x : Nat) :
    josephusPattern (k + d) x =
      josephusPattern k x ++ josephusPattern d (jiter k x) := by
  induction d with
  | zero => simp [josephusPattern]
  | succ d ih =>
    rw [Nat.add_succ, josephusPattern, ih]
    rw [josephusPattern]
    rw [jiter_add_steps]
    simp

/-- 后缀对应的混合考拉兹步块从约瑟夫前缀的终点开始。 -/
theorem mixedCollatzWord_jiter_add (k d x : Nat) :
    jiter (k + d) x =
      mixedCollatzWord (josephusPattern d (jiter k x)) (jiter k x) := by
  rw [jiter_eq_mixedCollatzWord, josephusPattern_add]
  rw [mixedCollatzWord_append]
  rw [jiter_eq_mixedCollatzWord]

/-- 有限约瑟夫与考拉兹桥的状态精确记录一个区段。 -/
structure BridgeState (steps start : Nat) where
  endpoint : Nat
  correction : Nat
  word : List Bool
  endpoint_eq : endpoint = jiter steps start
  correction_eq : correction = lost steps start
  word_eq : word = josephusPattern steps start
  affine_eq : 2 ^ steps * endpoint = 3 ^ steps * start + correction

/-- 有限区段的标准精确桥状态。 -/
def bridgeState (steps start : Nat) : BridgeState steps start :=
  { endpoint := jiter steps start
    correction := lost steps start
    word := josephusPattern steps start
    endpoint_eq := rfl
    correction_eq := rfl
    word_eq := rfl
    affine_eq := jiter_expand steps start }

/-- 前后缀在桥的四个坐标上均可复合。 -/
theorem bridgeState_composition (k d x : Nat) :
    (bridgeState (k + d) x).endpoint =
        (bridgeState d (jiter k x)).endpoint ∧
    (bridgeState (k + d) x).correction =
        3 ^ d * (bridgeState k x).correction +
          2 ^ k * (bridgeState d (jiter k x)).correction ∧
    (bridgeState (k + d) x).word =
        (bridgeState k x).word ++
          (bridgeState d (jiter k x)).word ∧
    2 ^ (k + d) * (bridgeState (k + d) x).endpoint =
        3 ^ (k + d) * x + (bridgeState (k + d) x).correction := by
  simp only [bridgeState]
  constructor
  · rw [jiter_add_steps]
  constructor
  · exact lost_add_cocycle k d x
  constructor
  · exact josephusPattern_add k d x
  · exact jiter_expand (k + d) x

/-- 前 k 次约瑟夫迭代中的奇数位置集合。 -/
def josephusOddPositions (k x : Nat) : Finset Nat :=
  (Finset.range k).filter fun t => jiter t x % 2 = 1

/-- 奇数位置集合相同，则约瑟夫奇偶字相同。 -/
private theorem josephusPattern_eq_of_oddPositions (k x y : Nat)
    (h : josephusOddPositions k x = josephusOddPositions k y) :
    josephusPattern k x = josephusPattern k y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
      have hbit : x % 2 = y % 2 := by
        have hm : (0 ∈ josephusOddPositions (k + 1) x) ↔
            (0 ∈ josephusOddPositions (k + 1) y) := by rw [h]
        have hm' : x % 2 = 1 ↔ y % 2 = 1 := by
          simpa [josephusOddPositions, jiter] using hm
        rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
          rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;> omega
      have htail : josephusOddPositions k (jnext x) = josephusOddPositions k (jnext y) := by
        ext i
        simp only [josephusOddPositions, Finset.mem_filter, Finset.mem_range]
        constructor
        · intro hi
          have hmem : (i + 1 ∈ josephusOddPositions (k + 1) x) ↔
              (i + 1 ∈ josephusOddPositions (k + 1) y) := by rw [h]
          have hpos : i + 1 < k + 1 := by omega
          have hodd : jiter (i + 1) x % 2 = 1 ↔
              jiter (i + 1) y % 2 = 1 := by
            have hmem' := hmem
            simp only [josephusOddPositions, Finset.mem_filter, Finset.mem_range] at hmem'
            constructor
            · intro hx
              exact (hmem'.mp ⟨hpos, hx⟩).2
            · intro hy
              exact (hmem'.mpr ⟨hpos, hy⟩).2
          refine ⟨hi.1, ?_⟩
          rw [jiter_shift]
          apply hodd.mp
          simpa [jiter_shift] using hi.2
        · intro hi
          have hmem : (i + 1 ∈ josephusOddPositions (k + 1) x) ↔
              (i + 1 ∈ josephusOddPositions (k + 1) y) := by rw [h]
          have hpos : i + 1 < k + 1 := by omega
          have hodd : jiter (i + 1) x % 2 = 1 ↔
              jiter (i + 1) y % 2 = 1 := by
            have hmem' := hmem
            simp only [josephusOddPositions, Finset.mem_filter, Finset.mem_range] at hmem'
            constructor
            · intro hx
              exact (hmem'.mp ⟨hpos, hx⟩).2
            · intro hy
              exact (hmem'.mpr ⟨hpos, hy⟩).2
          refine ⟨hi.1, ?_⟩
          rw [jiter_shift]
          apply hodd.mpr
          simpa [jiter_shift] using hi.2
      rw [josephusPattern_cons, josephusPattern_cons, hbit, ih _ _ htail]

/-- 小于 k 的任意奇数位置集合都能由有界范围内的约瑟夫起点实现。 -/
theorem josephus_parity_pattern_realized (k : Nat) (S : Finset Nat)
    (hS : S ⊆ Finset.range k) : ∃ r < 2 ^ k, josephusOddPositions k r = S := by
  have hsurj : Set.SurjOn (josephusOddPositions k)
      (↑(Finset.range (2 ^ k)) : Set Nat)
      (↑((Finset.range k).powerset) : Set (Finset Nat)) := by
    apply Finset.surjOn_of_injOn_of_card_le
    · intro r hr
      exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    · intro r hr s hs heq
      have hword := josephusPattern_eq_of_oddPositions k r s heq
      have hmod := (josephusPattern_eq_iff_modEq k r s).mp hword
      exact Nat.ModEq.eq_of_lt_of_lt hmod (Finset.mem_range.mp hr) (Finset.mem_range.mp hs)
    · simp [Finset.card_powerset, Finset.card_range]
  have hSmem : S ∈ (Finset.range k).powerset := Finset.mem_powerset.mpr hS
  obtain ⟨r, hr, hEq⟩ := hsurj hSmem
  exact ⟨r, Finset.mem_range.mp hr, hEq⟩
/-- 给定范围内的起点由其奇数位置集合唯一确定。 -/
theorem josephus_parity_pattern_unique (k r s : Nat)
    (hr : r < 2 ^ k) (hs : s < 2 ^ k)
    (h : josephusOddPositions k r = josephusOddPositions k s) : r = s := by
  have hword := josephusPattern_eq_of_oddPositions k r s h
  have hmod := (josephusPattern_eq_iff_modEq k r s).mp hword
  exact Nat.ModEq.eq_of_lt_of_lt hmod hr hs


/-- 把布尔奇偶位解释为自然数。 -/
def boolWeight (b : Bool) : Nat := if b then 1 else 0

/-- 从位置 `i` 开始按二的幂为奇偶字加权。 -/
def weightedParityFrom : Nat → List Bool → List Nat
  | _, [] => []
  | i, b :: bs => 2 ^ i * boolWeight b :: weightedParityFrom (i + 1) bs

/-- 追加一位奇偶信息会加上它在下一位置的贡献。 -/
theorem weightedParityFrom_append (i : Nat) (xs : List Bool) (b : Bool) :
    weightedParityFrom i (xs ++ [b]) =
      weightedParityFrom i xs ++ [2 ^ (i + xs.length) * boolWeight b] := by
  induction xs generalizing i with
  | nil => simp [weightedParityFrom]
  | cons a xs ih =>
      simp only [List.cons_append, weightedParityFrom, List.length_cons]
      rw [ih]
      congr 2
      simp [Nat.add_assoc, Nat.add_comm 1 xs.length]

theorem boolWeight_parity (n : Nat) :
    boolWeight (n % 2 == 1) = n % 2 := by
  simp only [boolWeight, beq_iff_eq]
  split <;> omega


def parityTerms : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, x => parityTerms k x ++ [2 ^ k * (jiter k x % 2)]

theorem parityTerms_eq_weighted (k x : Nat) :
    parityTerms k x = weightedParityFrom 0 (josephusPattern k x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [parityTerms, josephusPattern, weightedParityFrom_append, ih]
      rw [josephusPattern_length]
      simp [boolWeight_parity]

/-- 按 `lost` 的递推式计算有限贡献字的值。 -/
def horner3 (xs : List Nat) : Nat :=
  xs.foldl (fun acc bit => 3 * acc + bit) 0

theorem horner3_append (xs : List Nat) (y : Nat) :
    horner3 (xs ++ [y]) = 3 * horner3 xs + y := by
  simp [horner3, List.foldl_append]

theorem parityTerms_succ (k x : Nat) :
    parityTerms (k + 1) x = parityTerms k x ++ [2 ^ k * (jiter k x % 2)] := rfl

theorem parityTerms_length (k x : Nat) :
    (parityTerms k x).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [parityTerms, ih]

theorem weightedParityFrom_length (i : Nat) (xs : List Bool) :
    (weightedParityFrom i xs).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons b xs ih => simp [weightedParityFrom, ih]

theorem bool_counts_add (xs : List Bool) :
    xs.countP (fun b => b) + xs.countP (fun b => !b) = xs.length := by
  have h := List.length_eq_countP_add_countP (l := xs) (fun b : Bool => b)
  simp at h ⊢
  omega

def josephusOddCount (k x : Nat) : Nat :=
  (josephusPattern k x).countP (fun b => b)

def josephusEvenCount (k x : Nat) : Nat :=
  (josephusPattern k x).countP (fun b => !b)

theorem josephusOddEvenCount_add (k x : Nat) :
    josephusOddCount k x + josephusEvenCount k x = k := by
  rw [show josephusOddCount k x + josephusEvenCount k x =
      (josephusPattern k x).countP (fun b => b) +
        (josephusPattern k x).countP (fun b => !b) by rfl]
  rw [bool_counts_add, josephusPattern_length]


/-- 约瑟夫前后缀的奇数分支次数相加。 -/
theorem josephusOddCount_add (k d x : Nat) :
    josephusOddCount (k + d) x =
      josephusOddCount k x + josephusOddCount d (jiter k x) := by
  unfold josephusOddCount
  rw [josephusPattern_add, List.countP_append]

/-- 约瑟夫前后缀的偶数分支次数相加。 -/
theorem josephusEvenCount_add (k d x : Nat) :
    josephusEvenCount (k + d) x =
      josephusEvenCount k x + josephusEvenCount d (jiter k x) := by
  unfold josephusEvenCount
  rw [josephusPattern_add, List.countP_append]

/-- `lost` 恰等于加权奇偶字按霍纳法计算的值。 -/
theorem lost_eq_horner3 (k x : Nat) : lost k x = horner3 (parityTerms k x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [parityTerms_succ, horner3_append]
    rw [show lost (k + 1) x = 3 * lost k x + 2 ^ k * (jiter k x % 2) by rfl, ih]

/-- 任意步数的约瑟夫展开式，其中修正项由奇偶字计算。 -/
theorem jiter_expand_parityWord (k x : Nat) :
    2 ^ k * jiter k x = 3 ^ k * x + horner3 (parityTerms k x) := by
  rw [← lost_eq_horner3 k x]
  exact jiter_expand k x

/-- 修正项在模 `2^k` 的每个剩余类上为常数。 -/
theorem lost_eq_of_modEq (k x y : Nat) (h : x ≡ y [MOD 2 ^ k]) : lost k x = lost k y := by
  rw [lost_eq_horner3, lost_eq_horner3, parityTerms_eq_weighted, parityTerms_eq_weighted,
    (josephusPattern_eq_iff_modEq k x y).mpr h]

/-- 固定剩余类内的每个提升都具有相同的修正项和已知斜率。 -/
theorem jiter_add_modulus_mul (k x q : Nat) :
    jiter k (2 ^ k * q + x) = 3 ^ k * q + jiter k x := by
  have hl := lost_eq_of_modEq k (2 ^ k * q + x) x Nat.ModEq.modulus_mul_add
  have hp : 0 < (2 : Nat) ^ k := Nat.pow_pos (by decide)
  apply Nat.eq_of_mul_eq_mul_left hp
  calc
    _ = 3 ^ k * (2 ^ k * q + x) + lost k x := by rw [jiter_expand, hl]
    _ = 2 ^ k * (3 ^ k * q) + (3 ^ k * x + lost k x) := by rw [Nat.mul_add]; ac_rfl
    _ = _ := by rw [← jiter_expand k x, Nat.mul_add]

/-- 判据：`k = 0..12`、`x = 1..6` 上展开式数值对拍。 -/
def checkExpand : Bool :=
  (List.range 13).all (fun k =>
    (List.range 6).all (fun i =>
      let x := i + 1
      2 ^ k * jiter k x == 3 ^ k * x + lost k x))

/-- 判据：k=2, x=2 是四点四那个形式的反例（`M²(2)=5`，而 `3·C³(2)=6`）。 -/
def checkCounterexample : Bool :=
  jiter 2 2 == 5 && 3 * collatz (collatz (collatz 2)) == 6


/-- **`lost` 的精确上界**：`lost k x + 2^k ≤ 3^k`。

每一项是 `3^{k−1−i}·2^i·w_i`，`w_i ∈ {0,1}`，所以
`lost k x ≤ Σ_{i<k} 3^{k−1−i}2^i = 3^k − 2^k`。

**这个界与 x 无关**——纯是「每步最多付 1」的几何和。
`k = 2, x = 3` 时取等（`lost = 3 + 2 = 5 = 9 − 4`），所以不可再紧。 -/
theorem lost_add_pow_two (k x : Nat) : lost k x + 2 ^ k <= 3 ^ k := by
  induction k with
  | zero => simp [lost]
  | succ k ih =>
    have h1 : lost (k + 1) x = 3 * lost k x + 2 ^ k * (jiter k x % 2) := rfl
    have hw1 : jiter k x % 2 <= 1 := by omega
    have hw : 2 ^ k * (jiter k x % 2) <= 2 ^ k := by
      calc 2 ^ k * (jiter k x % 2) <= 2 ^ k * 1 := Nat.mul_le_mul_left _ hw1
        _ = 2 ^ k := Nat.mul_one _
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hkey : 3 * lost k x + 2 ^ k * (jiter k x % 2) <= 3 * 3 ^ k - 2 * 2 ^ k := by
      have ha : 3 * lost k x <= 3 * 3 ^ k - 3 * 2 ^ k := by
        have hm := Nat.mul_le_mul_left 3 ih
        omega
      omega
    rw [h1, h2, h3]
    omega

/-- **发散支的逐点界**：`2^k · jiter k x < 3^k · (x + 1)`。

即 `jiter k x < (3/2)^k · (x+1)`——无条件、纯整数、无实数。 -/
theorem jiter_lt (k x : Nat) : 2 ^ k * jiter k x < 3 ^ k * (x + 1) := by
  have hexp := jiter_expand k x
  have hb := lost_add_pow_two k x
  have hp : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
  have hlt : lost k x < 3 ^ k := by omega
  have h3 : 3 ^ k * (x + 1) = 3 ^ k * x + 3 ^ k := by
    rw [Nat.mul_add, Nat.mul_one]
  rw [hexp, h3]
  exact Nat.add_lt_add_left hlt _


/-- 全奇约瑟夫前缀达到有限损失的精确上界。 -/
theorem lost_max_of_odd_prefix (k x : Nat)
    (h : ∀ i < k, jiter i x % 2 = 1) :
    lost k x + 2 ^ k = 3 ^ k := by
  induction k generalizing x with
  | zero => simp [lost]
  | succ k ih =>
    have hprev : ∀ i < k, jiter i x % 2 = 1 := by
      intro i hi
      exact h i (by omega)
    have hi := ih x hprev
    have hb := h k (by omega)
    rw [show lost (k + 1) x = 3 * lost k x + 2 ^ k * (jiter k x % 2) by rfl,
      show 2 ^ (k + 1) = 2 * 2 ^ k by rw [Nat.pow_succ, Nat.mul_comm],
      show 3 ^ (k + 1) = 3 * 3 ^ k by rw [Nat.pow_succ, Nat.mul_comm],
      hb] at *
    omega

/-- 因此全奇剩余类达到损失上界。 -/
theorem lost_max_of_modulus (k x : Nat) (h : 2 ^ k ∣ x + 1) :
    lost k x + 2 ^ k = 3 ^ k := by
  apply lost_max_of_odd_prefix k x
  exact (jiter_odd_prefix_iff k x).mpr h


/-- 有限损失界恰在全奇剩余类上取等。 -/
theorem lost_max_iff_odd_prefix (k x : Nat) :
    lost k x + 2 ^ k = 3 ^ k ↔ ∀ i < k, jiter i x % 2 = 1 := by
  induction k generalizing x with
  | zero => simp [lost]
  | succ k ih =>
    constructor
    · intro h
      have hbound := lost_add_pow_two k x
      have hmul := Nat.mul_le_mul_left 3 hbound
      have hB : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
      have hrec : lost k x + 2 ^ k = 3 ^ k := by
        rcases Nat.mod_two_eq_zero_or_one (jiter k x) with hz | ho
        · rw [show lost (k + 1) x = 3 * lost k x + 2 ^ k * (jiter k x % 2) by rfl,
            show 2 ^ (k + 1) = 2 * 2 ^ k by rw [Nat.pow_succ, Nat.mul_comm],
            show 3 ^ (k + 1) = 3 * 3 ^ k by rw [Nat.pow_succ, Nat.mul_comm], hz] at h
          omega
        · rw [show lost (k + 1) x = 3 * lost k x + 2 ^ k * (jiter k x % 2) by rfl,
            show 2 ^ (k + 1) = 2 * 2 ^ k by rw [Nat.pow_succ, Nat.mul_comm],
            show 3 ^ (k + 1) = 3 * 3 ^ k by rw [Nat.pow_succ, Nat.mul_comm], ho] at h
          omega
      intro i hi
      by_cases hik : i = k
      · subst i
        rcases Nat.mod_two_eq_zero_or_one (jiter k x) with hz | ho
        · rw [show lost (k + 1) x = 3 * lost k x + 2 ^ k * (jiter k x % 2) by rfl,
            show 2 ^ (k + 1) = 2 * 2 ^ k by rw [Nat.pow_succ, Nat.mul_comm],
            show 3 ^ (k + 1) = 3 * 3 ^ k by rw [Nat.pow_succ, Nat.mul_comm], hz] at h
          omega
        · exact ho
      · exact (ih x).mp hrec i (by omega)
    · intro h
      exact lost_max_of_odd_prefix (k + 1) x (by
        intro i hi
        exact h i (by omega))

/-- 损失界取等刻画模 2^k 余 −1 的剩余类。 -/
theorem lost_max_iff_modulus (k x : Nat) :
    lost k x + 2 ^ k = 3 ^ k ↔ 2 ^ k ∣ x + 1 := by
  rw [lost_max_iff_odd_prefix, jiter_odd_prefix_iff]

/-- 在取等的全奇剩余类上，约瑟夫迭代具有精确的仿射形式。 -/
theorem odd_residue_affine (k x : Nat) (h : 2 ^ k ∣ x + 1) :
    2 ^ k * (jiter k x + 1) = 3 ^ k * (x + 1) := by
  have he := jiter_expand k x
  have hm := (lost_max_iff_modulus k x).mpr h
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one]
  omega


/-- 用取等剩余类对应的商表示 `x+1` 时，可显式写出迭代值。 -/
theorem odd_residue_quotient (k x q : Nat)
    (hdiv : 2 ^ k ∣ x + 1) (hq : x + 1 = 2 ^ k * q) :
    jiter k x + 1 = 3 ^ k * q := by
  have ha := odd_residue_affine k x hdiv
  have hp : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
  apply Nat.eq_of_mul_eq_mul_left hp
  calc
    2 ^ k * (jiter k x + 1) = 3 ^ k * (x + 1) := ha
    _ = 2 ^ k * (3 ^ k * q) := by rw [hq]; ac_rfl

/-- 在取等剩余类上，标准考拉兹迭代有精确的终点公式。 -/
theorem citer_two_mul_odd_residue_quotient (k x q : Nat)
    (hdiv : 2 ^ k ∣ x + 1) (hq : x + 1 = 2 ^ k * q) :
    citer (2 * k) x + 1 = 3 ^ k * q := by
  rw [← jiter_eq_citer_two_mul_of_dvd k x hdiv]
  exact odd_residue_quotient k x q hdiv hq

/-- 判据：界在 `k = 0..12, x = 1..6` 上成立，且 `k=2,x=3` 取等。 -/
def checkBounds : Bool :=
  (List.range 13).all (fun k =>
    (List.range 6).all (fun i =>
      let x := i + 1
      lost k x + 2 ^ k <= 3 ^ k && 2 ^ k * jiter k x < 3 ^ k * (x + 1)))
  && (lost 2 3 + 2 ^ 2 == 3 ^ 2)


/-- **损耗率单调递增**：`3 · lost k x ≤ lost (k+1) x`。

因为 `lost (k+1) x = 3·lost k x + 2^k·w_k`，第二步只加不减。
**这是「`lost k x / 3^k` 不下降」的整数形式**——不需要实数。 -/
theorem lost_step_mono (k x : Nat) : 3 * lost k x <= lost (k + 1) x := by
  have h : lost (k + 1) x = 3 * lost k x + 2 ^ k * (jiter k x % 2) := rfl
  rw [h]
  omega

/-- **比值单调**：`lost k x · 3^{k+1} ≤ lost (k+1) x · 3^k`。

即 `lost k x / 3^k ≤ lost (k+1) x / 3^{k+1}`（交叉乘形式，无除法）。 -/
theorem lost_ratio_mono (k x : Nat) :
    lost k x * 3 ^ (k + 1) <= lost (k + 1) x * 3 ^ k := by
  have hm := lost_step_mono k x
  have he : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [he]
  have h1 : lost k x * (3 * 3 ^ k) = 3 * (lost k x * 3 ^ k) := by ac_rfl
  rw [h1]
  have h3 := Nat.mul_le_mul_right (3 ^ k) hm
  calc 3 * (lost k x * 3 ^ k) = 3 * lost k x * 3 ^ k := by ac_rfl
    _ <= lost (k + 1) x * 3 ^ k := h3

/-- **比值有上界**：`lost k x < 3^k`。

配 `lost_ratio_mono` 即「单调有界」——极限存在性是本仓没有的分析装备，不给。 -/
theorem lost_ratio_bounded (k x : Nat) : lost k x < 3 ^ k := by
  have hb := lost_add_pow_two k x
  have hp : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
  omega

/-- 判据：单调与有界在 `k = 0..11, x = 1..6` 上对拍。 -/
def checkMono : Bool :=
  (List.range 12).all (fun k =>
    (List.range 6).all (fun i =>
      let x := i + 1
      3 * lost k x <= lost (k + 1) x
        && lost k x * 3 ^ (k + 1) <= lost (k + 1) x * 3 ^ k
        && lost k x < 3 ^ k))


/-! ### 判据升成命题（vibe-types-lean：prefer types over tests）

下面每条把上面的 Bool 判据升成定理。判据从「#guard 通过」变成「这里住着一个居民」。
`decide` 会展开定义，所以它们**不依赖任何公理**——比 #guard 强一层：
#guard 只是 elaboration 时的检查，不是可以被引用的定理。 -/

theorem checkSteps_spec : checkSteps = true := by decide
theorem checkExpand_spec : checkExpand = true := by decide
theorem checkCounterexample_spec : checkCounterexample = true := by decide
theorem checkBounds_spec : checkBounds = true := by decide
theorem checkMono_spec : checkMono = true := by decide

/-- 有限截断纤维；上界由显式逆像定理保证不漏项。 -/
def finitePreimageFiber (y : Nat) : Finset Nat :=
  (Finset.range (6 * y + 5)).filter
    (fun n => Josephus32.step (collatz (collatz n)) = y)

/-- 任意目标的纤维重数：模 4 为 2 时三项，其余两项。 -/
theorem finitePreimageFiber_card (y : Nat) :
    (finitePreimageFiber y).card = if y % 4 = 2 then 3 else 2 := by
  by_cases hy1 : y % 2 = 1
  · have hy4 : y % 4 = 1 ∨ y % 4 = 3 := by omega
    rcases hy4 with hy4 | hy4
    · have hset : finitePreimageFiber y = {y, 6 * y + 2} := by
        ext n
        simp only [finitePreimageFiber, Finset.mem_filter, Finset.mem_range,
          Finset.mem_insert, Finset.mem_singleton]
        rw [josephus_step_collatz_two_fiber_explicit]
        omega
      rw [hset]
      have hn : y ∉ ({6 * y + 2} : Finset Nat) := by
        simp only [Finset.mem_singleton]
        omega
      rw [Finset.card_insert_of_notMem hn]
      simp [hy4]
    · have hset : finitePreimageFiber y = {y, 6 * y + 2} := by
        ext n
        simp only [finitePreimageFiber, Finset.mem_filter, Finset.mem_range,
          Finset.mem_insert, Finset.mem_singleton]
        rw [josephus_step_collatz_two_fiber_explicit]
        omega
      rw [hset]
      have hn : y ∉ ({6 * y + 2} : Finset Nat) := by
        simp only [Finset.mem_singleton]
        omega
      rw [Finset.card_insert_of_notMem hn]
      simp [hy4]
  · have hy2 : y % 2 = 0 := by omega
    by_cases hy4 : y % 4 = 0
    · have hset : finitePreimageFiber y = {6 * y, 6 * y + 4} := by
        ext n
        simp only [finitePreimageFiber, Finset.mem_filter, Finset.mem_range,
          Finset.mem_insert, Finset.mem_singleton]
        rw [josephus_step_collatz_two_fiber_explicit]
        omega
      rw [hset]
      have hn : 6 * y ∉ ({6 * y + 4} : Finset Nat) := by
        simp only [Finset.mem_singleton]
        omega
      rw [Finset.card_insert_of_notMem hn]
      simp [hy4]
    · have hy42 : y % 4 = 2 := by omega
      have hset : finitePreimageFiber y = {y, 6 * y, 6 * y + 4} := by
        ext n
        simp only [finitePreimageFiber, Finset.mem_filter, Finset.mem_range,
          Finset.mem_insert, Finset.mem_singleton]
        rw [josephus_step_collatz_two_fiber_explicit]
        omega
      rw [hset]
      have hn1 : y ∉ ({6 * y, 6 * y + 4} : Finset Nat) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hn2 : 6 * y ∉ ({6 * y + 4} : Finset Nat) := by
        simp only [Finset.mem_singleton]
        omega
      rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2]
      simp [hy42]


/-- 一维布尔格的额外纤维贡献：仅模 4 为 2 的目标有额外原像。 -/
def fiberExtraContribution (y : Nat) : Int := if y % 4 = 2 then 1 else 0

/-- 两个布尔顶点的逐项贡献：底点恒为 2，顶点承载额外项。 -/
def fiberBooleanContribution (y : Nat) (top : Bool) : Int :=
  if top then fiberExtraContribution y else 2

/-- 一维布尔格 ζ 累积：底顶点见底项，顶点见两项之和。 -/
def fiberBooleanZeta (y : Nat) (top : Bool) : Int :=
  if top then fiberBooleanContribution y false + fiberBooleanContribution y true
  else fiberBooleanContribution y false

/-- 一维布尔格 μ 反演：底顶点取 ζ，顶点取顶 ζ 与底 ζ 之差。 -/
def fiberBooleanMobius (y : Nat) (top : Bool) : Int :=
  if top then fiberBooleanZeta y true - fiberBooleanZeta y false
  else fiberBooleanZeta y false

/-- 两点布尔格上的 μζ 互逆，逐项恢复纤维贡献。 -/
theorem fiberBooleanMobius_recovers (y : Nat) (top : Bool) :
    fiberBooleanMobius y top = fiberBooleanContribution y top := by
  cases top <;> simp [fiberBooleanMobius, fiberBooleanZeta, fiberBooleanContribution]

/-- Josephus–Collatz 纤维基数正是布尔格顶点的 ζ 累积。 -/
theorem finitePreimageFiber_card_eq_fiberBooleanZeta (y : Nat) :
    (finitePreimageFiber y).card = fiberBooleanZeta y true := by
  rw [finitePreimageFiber_card]
  by_cases h : y % 4 = 2 <;>
    simp [fiberBooleanZeta, fiberBooleanContribution, fiberExtraContribution, h]

/-- 修正项的模结构（2026-12-06）：`lost k x + 3^k * x = 2^k * jiter k x`。

这是 `jiter_expand` 的换向写法，把 `lost` 与 `3^k x` 放在同一边，便于谈整除。 -/
theorem lost_add_pow_three (k x : Nat) : lost k x + 3 ^ k * x = 2 ^ k * jiter k x := by
  rw [jiter_expand k x, Nat.add_comm]

/-- 于是 `2^k ∣ lost k x + 3^k * x`。 -/
theorem pow_two_dvd_lost_add (k x : Nat) : 2 ^ k ∣ lost k x + 3 ^ k * x :=
  ⟨jiter k x, lost_add_pow_three k x⟩

/-- 等价说法：`lost k x ≡ -3^k x (mod 2^k)`，用无负号形式写。 -/
theorem lost_modeq_pow_two (k x : Nat) : (lost k x + 3 ^ k * x) % 2 ^ k = 0 :=
  Nat.mod_eq_zero_of_dvd (pow_two_dvd_lost_add k x)
end JnextC

#guard JnextC.checkExpand
#guard JnextC.checkCounterexample
#guard JnextC.checkBounds
#guard JnextC.checkMono

#print axioms JnextC.jiter_expand
#print axioms JnextC.lost_modeq_pow_two
#print axioms JnextC.lost_add_pow_two
#print axioms JnextC.jiter_lt
#print axioms JnextC.lost_step_mono
#print axioms JnextC.lost_ratio_mono
#print axioms JnextC.lost_ratio_bounded
#print axioms JnextC.checkBounds_spec
#print axioms JnextC.checkCounterexample_spec

#print axioms JnextC.jiter_add_modulus_mul
#print axioms JnextC.jiter_odd_prefix_iff

-- 台账按定理全名核对公理依赖。
#print axioms JnextC.josephus_step_jnext
#print axioms JnextC.jnext_after_step

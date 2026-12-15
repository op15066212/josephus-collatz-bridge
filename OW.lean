import JosephusStep

/-!
# Odlyzko-Wilf 1991 的 D_k：定义与基本性质

Odlyzko–Wilf 原文 Section 3.3 给的是

    D_0^(q) = 1,  D_k^(q) = ceil( q/(q-1) * D_{k-1}^(q) )
    k = 最小的使 D_k > (q-1)*n
    J_std(n) = q*n + 1 - D_k

## 那个「差 1」是 index 约定，不是原文错误（math3 判的，我复核了）

标准约瑟夫是 1-indexed：n 个人从 1 数到 q，J_q(n) 落在 [1, n]。
本仓 JosephusStep.J 是 0-indexed：J q 0 = 0，J q n 落在 [0, n-1]。

    J_std(n) = J_ours(n) + 1
    J_std(n) = q*n + 1 - D_k          （原文）
    J_ours(n) = q*n - D_k             （等价，只是 index 差一）

**所以原文没错，我先前写的「原文差 1」是措辞错。已改。**
另外 n = 0 时公式给 -1（不是环上的值），所以公式的适用条件是 n >= 1。

## 引理的顺序（math3 建议，我先做 1-3）

    1  D_pos       : 2 <= q -> 0 < D q k
    2  D_succ_ge   : 2 <= q -> D q k + 1 <= D q (k+1)
    3  D_ge_succ   : 2 <= q -> k + 1 <= D q k
    4  D_unbounded : 由 3 直接得（下一步）
    5  Nat.find    : 谓词可判 + 有存在性（第三步）

## 整数形式

    ceil(q*D/(q-1)) = (q*D + (q-1) - 1) / (q-1) = (q*D + q - 2) / (q-1)

Q = q - 1 时，(q*D + q-2)/Q = D + (D + q-2)/Q，所以 D_{k+1} >= D_k + 1（D_k >= 1）。

## 怎么红

tests/bad/OW_D_wrong.lean.bad：把 D 的公式写成 q*D/(q-1)（floor 而不是 ceil）。
-/

namespace OW

open JosephusStep

/-- D_k：D_0 = 1，D_{k+1} = ceil(q*D_k/(q-1))，整数写法 (q*D + q-2)/(q-1)。 -/
def D (q : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => (q * D q k + (q - 2)) / (q - 1)

/-- 引理一：D_k 恒正（q >= 2）。 -/
theorem D_pos (q : Nat) (hq : 2 ≤ q) : ∀ k, 0 < D q k := by
  intro k
  induction k with
  | zero => show 0 < 1; decide
  | succ k ih =>
      have hq1 : 0 < q - 1 := by omega
      show 0 < (q * D q k + (q - 2)) / (q - 1)
      rw [Nat.lt_div_iff_mul_lt hq1]
      have : (q - 1) * 1 ≤ q * D q k + (q - 2) := by
        have : 1 ≤ D q k := ih
        have : q ≤ q * D q k := Nat.le_mul_of_pos_right q ih
        omega
      omega

/-- 恒等式：q*D = (q-1)*D + D。后面两条引理都用它。 -/
theorem mul_eq (q D : Nat) (hq : 2 ≤ q) : q * D = (q - 1) * D + D := by
  have hqeq : q = (q - 1) + 1 := (Nat.succ_pred_eq_of_pos (by omega)).symm
  calc q * D = ((q - 1) + 1) * D := congrArg (fun x => x * D) hqeq
    _ = (q - 1) * D + 1 * D := Nat.add_mul _ _ _
    _ = (q - 1) * D + D := congrArg (fun x => (q - 1) * D + x) (Nat.one_mul D)

/-- 引理二：D 严格增（至少 +1）。

    D_{k+1} = (q*D + q-2)/(q-1) = D + (D + q-2)/(q-1) >= D + 1，因 D >= 1。 -/
theorem D_succ_ge (q : Nat) (hq : 2 ≤ q) (k : Nat) : D q k + 1 ≤ D q (k + 1) := by
  have hq1 : 0 < q - 1 := by omega
  have hpos : 1 ≤ D q k := D_pos q hq k
  show D q k + 1 ≤ (q * D q k + (q - 2)) / (q - 1)
  rw [Nat.le_div_iff_mul_le hq1]
  have hid : q * D q k = (q - 1) * D q k + D q k := mul_eq q (D q k) hq
  have hexp : (D q k + 1) * (q - 1) = (q - 1) * D q k + (q - 1) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (D q k) (q - 1)]
  omega

/-- 引理三：D_k >= k + 1。由引理二归纳。 -/
theorem D_ge_succ (q : Nat) (hq : 2 ≤ q) : ∀ k, k + 1 ≤ D q k := by
  intro k
  induction k with
  | zero => show 1 <= 1; decide
  | succ k ih =>
      have h := D_succ_ge q hq k
      omega

/-- D 单调不减（引理二的推论，math3 的 D_mono）。 -/
theorem D_mono (q : Nat) (hq : 2 ≤ q) (k : Nat) : D q k ≤ D q (k + 1) := by
  have := D_succ_ge q hq k
  omega

/-- 前几项与 python 对拍（q=3: 1,2,3,5,8,12）。 -/
theorem D_three_values :
    D 3 0 = 1 ∧ D 3 1 = 2 ∧ D 3 2 = 3 ∧ D 3 3 = 5 ∧ D 3 4 = 8 ∧ D 3 5 = 12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide


/-- q=2 时 D_k = 2^k。 -/
theorem D_two_values :
    D 2 0 = 1 ∧ D 2 1 = 2 ∧ D 2 2 = 4 ∧ D 2 3 = 8 ∧ D 2 4 = 16 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- 从 lo 往上找，fuel 决定最多走几步。**lo 与 fuel 一起递归**，
    所以「还没命中的区间是 [lo0, lo)」天然成立（math3 的 FindGo 模板）。 -/
def dfindGo (q m : Nat) : Nat → Nat → Nat
  | 0, lo => lo
  | fuel + 1, lo => if D q lo > m then lo else dfindGo q m fuel (lo + 1)

/-- 最小 k 使 D q k > m。fuel = m+1 够（D_ge_succ 给 D q (m+1) >= m+2 > m）。 -/
def dfind (q m : Nat) : Nat := dfindGo q m (m + 1) 0

/-- **补全性**：返回值要么是 fuel 用尽时的位置，要么是命中的位置。 -/
theorem dfindGo_complete (q m : Nat) :
    ∀ fuel lo, dfindGo q m fuel lo = lo + fuel ∨ D q (dfindGo q m fuel lo) > m := by
  intro fuel
  induction fuel with
  | zero => intro lo; exact Or.inl (by simp [dfindGo])
  | succ f ih =>
      intro lo
      unfold dfindGo
      split
      · next h => exact Or.inr h
      · next h =>
          rcases ih (lo + 1) with h' | h'
          · left; rw [h']; omega
          · exact Or.inr h'

/-- **最小性**：结果之前的位置都不命中。这是 DfindMin 的全部内容。 -/
theorem dfindGo_first (q m : Nat) :
    ∀ fuel lo j, lo ≤ j → j < dfindGo q m fuel lo → D q j ≤ m := by
  intro fuel
  induction fuel with
  | zero =>
      intro lo j h1 h2
      simp [dfindGo] at h2
      omega
  | succ f ih =>
      intro lo j h1 h2
      unfold dfindGo at h2
      split at h2
      · next h => omega
      · next h =>
          rcases Nat.eq_or_lt_of_le h1 with heq | hlt
          · subst heq; omega
          · exact ih (lo + 1) j (by omega) h2

/-- **dfind 返回的 k 满足 D q k > m**。这是 Nat.find 的存在性替代。 -/
theorem dfind_spec (q m : Nat) (hq : 2 ≤ q) : D q (dfind q m) > m := by
  unfold dfind
  rcases dfindGo_complete q m (m + 1) 0 with h | h
  · rw [h, Nat.zero_add]
    have := D_ge_succ q hq (m + 1)
    omega
  · exact h

/-- **dfind 的最小性**（作为命题）。J_ow 需要的唯一事实。 -/
def DfindMin (q : Nat) : Prop := ∀ m j, j < dfind q m → D q j ≤ m

/-- **DfindMin 有居民**。math3 的模板让这条一行就过：
    区间 [0, dfind) 上每个 j 都不命中，正是 dfindGo_first 在 fuel = m+1, lo = 0 的特例。 -/
theorem dfind_min (q : Nat) : DfindMin q := by
  intro m j hj
  exact dfindGo_first q m (m + 1) 0 j (Nat.zero_le j) hj


/-- **D 的分解式**：D_{k+1} = D_k + ceil(D_k/(q-1))。

    (q*D + q-2)/(q-1) = ((D + q-2) + D*(q-1))/(q-1) = (D+q-2)/(q-1) + D

这条是 J_ow 主定理的核心：它把 D 的增量写成 ceil(D/(q-1))，
而 J_q(n) 的公式正好需要 D_k - D_{k-1} = ceil(D_{k-1}/(q-1)) 的那一格。 -/
theorem D_succ_eq (q k : Nat) (hq : 2 ≤ q) :
    D q (k + 1) = D q k + (D q k + (q - 2)) / (q - 1) := by
  have hq1 : 0 < q - 1 := by omega
  show (q * D q k + (q - 2)) / (q - 1) = D q k + (D q k + (q - 2)) / (q - 1)
  have hre : q * D q k + (q - 2) = (D q k + (q - 2)) + D q k * (q - 1) := by
    have h := mul_eq q (D q k) hq
    have hc : (q - 1) * D q k = D q k * (q - 1) := Nat.mul_comm _ _
    omega
  rw [hre, Nat.add_mul_div_right _ _ hq1]
  omega
/-- D 3 在偶数块上的一步递推：先去掉一个 2，再乘以 3。 -/
theorem D_step_even (k m A : Nat) (hD : D 3 k = 2 ^ (m + 1) * A) :
    D 3 (k + 1) = 2 ^ m * (3 * A) := by
  rw [D_succ_eq 3 k (by decide), hD]
  change 2 ^ (m + 1) * A + (2 ^ (m + 1) * A + 1) / 2 = 2 ^ m * (3 * A)
  have hpow : 2 ^ (m + 1) * A = 2 * (2 ^ m * A) := by
    simp [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm]
  rw [hpow]
  have hdiv : (2 * (2 ^ m * A) + 1) / 2 = 2 ^ m * A := by
    apply Nat.div_eq_of_lt_le
    · omega
    · omega
  rw [hdiv]
  calc
    2 * (2 ^ m * A) + 2 ^ m * A = (2 ^ m * A) * 2 + (2 ^ m * A) * 1 := by
      simp [Nat.mul_comm]
    _ = (2 ^ m * A) * (2 + 1) := by rw [Nat.mul_add]
    _ = 2 ^ m * (3 * A) := by
      simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- D 3 从 2^m * A 连续走 m 步，得到 3^m * A。 -/
theorem D_even_iter (k m A : Nat)
    (hD : D 3 k = 2 ^ m * A) : D 3 (k + m) = 3 ^ m * A := by
  induction m generalizing k A with
  | zero => simpa using hD
  | succ m ih =>
      have hstep : D 3 (k + 1) = 2 ^ m * (3 * A) := by
        apply D_step_even k m A
        simpa [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hD
      rw [show k + (m + 1) = (k + 1) + m by omega]
      rw [ih (k + 1) (3 * A) hstep]
      rw [Nat.pow_succ]
      simp [Nat.mul_assoc, Nat.mul_comm]
theorem D_odd_even_block (k n m A : Nat)
    (hD : D 3 k = 2 * n + 1)
    (hfactor : 3 * n + 2 = 2 ^ m * A) :
    D 3 (k + 1 + m) = 3 ^ m * A := by
  have hnext : D 3 (k + 1) = 2 ^ m * A := by
    rw [D_succ_eq 3 k (by decide), hD]
    change 2 * n + 1 + (2 * n + 2) / 2 = 2 ^ m * A
    have hdiv : (2 * n + 2) / 2 = n + 1 := by
      rw [show 2 * n + 2 = 2 * (n + 1) by omega]
      exact Nat.mul_div_cancel_left (n + 1) (by decide)
    rw [hdiv]
    omega
  exact D_even_iter (k + 1) m A hnext

theorem ceil_div_eq (q D n : Nat) (hq : 2 ≤ q) (hn : 1 ≤ n)
    (h1 : (q - 1) * (n - 1) < D) (h2 : D ≤ (q - 1) * n) :
    (D + (q - 2)) / (q - 1) = n := by
  have hq1 : 0 < q - 1 := by omega
  have hn1 : 0 < n := by omega
  have hmul : (q - 1) * (n - 1) = (q - 1) * n - (q - 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have hdist : (n + 1) * (q - 1) = (q - 1) * n + (q - 1) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm n (q - 1)]
  have hge : q - 1 ≤ (q - 1) * n := Nat.le_mul_of_pos_right (q - 1) hn1
  -- 两个不等式，手工拼，不交给 omega 的乘积推理
  have low : (q - 1) * n ≤ D + (q - 2) := by
    rw [hmul] at h1
    omega
  have high : D + (q - 2) < (n + 1) * (q - 1) := by
    rw [hdist]
    omega
  have low' : n * (q - 1) ≤ D + (q - 2) := by rw [Nat.mul_comm]; exact low
  exact Nat.div_eq_of_lt_le (k := n) (n := q - 1) low' high

/-- ceil(m/(q-1)) = 1，当 1 <= m <= q-1。这是初始段的全部内容。 -/
theorem ceil_one (q m : Nat) (hq : 2 ≤ q) (h1 : 1 ≤ m) (h2 : m ≤ q - 1) :
    (m + (q - 2)) / (q - 1) = 1 := by
  have hq1 : 0 < q - 1 := by omega
  have low : 1 * (q - 1) ≤ m + (q - 2) := by omega
  have high : m + (q - 2) < (1 + 1) * (q - 1) := by omega
  exact Nat.div_eq_of_lt_le (k := 1) (n := q - 1) low high

/-- **初始段的闭式**：k <= q-1 时 D q k = k + 1。
    即 D 前 q 项是 1, 2, 3, ..., q —— 每步加 1，因为 ceil(m/(q-1)) = 1。 -/
theorem D_eq_succ_of_le (q : Nat) (hq : 2 ≤ q) : ∀ k, k ≤ q - 1 → D q k = k + 1 := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
      intro hk
      have hk' : k ≤ q - 1 := by omega
      have hDk : D q k = k + 1 := ih hk'
      have hceil : (D q k + (q - 2)) / (q - 1) = 1 := by
        rw [hDk]
        exact ceil_one q (k + 1) hq (by omega) (by omega)
      rw [hDk] at hceil
      rw [D_succ_eq q k hq, hDk, hceil]

/-
## 底座 D(dfind q (q-1)) = q：数值全对，形式化差一步

python 验 q=2..39：D(dfind q (q-1)) = q 全部成立。

推导：
    D_eq_succ_of_le 给 D q k = k+1 对 k <= q-1
    dfind_spec 给 D q (dfind q (q-1)) > q-1
    若 dfind q (q-1) <= q-1，则 D = k+1，于是 k+1 > q-1 且 k+1 <= q，故 k+1 = q

**差的那一步是 dfind q (q-1) <= q-1。**
dfindGo 的 base case 返回 m+1，所以只能直接得 dfind <= m+1 = q。
要收紧到 <= q-1，需要证「在 f=1（k=q-1）那一格就已经命中」，
即 D q (q-1) > q-1，那由 D_eq_succ_of_le 直接得（D = q > q-1）。
但把「某个 f 上命中」转成「dfind 的值就是那个 f」，需要对 dfindGo 做一次归纳，
我没在本次做完。

按「不写 sorry」，D_dfind_pos 不留，推导写在这里。
-/


/-
## dfindGo 的最小性：J_ow 必需，但需要双重归纳（本轮没做完）

**我上一轮判断错了，先撤回。** 我说过「J_ow 可以改成 exists k 的形式，
因为 dfind_spec 已经给了存在性，底座那步就不需要了」。

**这个判断是错的。** 反例：

    q=3, n=14: (q-1)n = 28，J = 1
    k=8:  D_8 = 41 > 28，q*n - D_8 = 42 - 41 = 1   <- 成立
    k=9:  D_9 = 62 > 28，q*n - D_9 = 42 - 62 = -20  <- 不成立

**所以 exists k 不够，k 必须是「最小的那个」。** 非最小的 k 也满足 D_k > (q-1)n，
但 q*n - D_k 不再是 J_q(n)。

### 最小性要证什么

    dfindGo_min : 2 <= q -> dfindGo q m f <= m
                  -> D q (dfindGo q m f) > m
                     /\ forall j, j < dfindGo q m f -> D q j <= m

**第一个合取项已经有了（dfindGo_spec）。第二个（forall j < k, D j <= m）是新的。**

证法要对 f 与 j 双重归纳：
    f 这一层：走到 f+1 时，若命中则返回 m+1-f，需要证 m+1-f 之前的 j 都不命中
    j 这一层：m+1-f 之前的 j 对应更大的 f，用 f 的归纳假设

也就是说「第一项命中」与「前面都不命中」必须一起归纳，不能分两次。

### 为什么没做完

我第一版写成 f 单独归纳，命中分支里需要「j < m+1-f 时 D j <= m」，
那不成立（f 的归纳假设只覆盖 f 以下的递归，不覆盖 j）。
要改成「D 在 [m+1-f, m] 上第一个超过 m 的位置」这种带区间的陈述，
那是另一个工作量。

按「不写 sorry」，dfindGo_min 不留，推导写在这里。
-/


/-- **底座**：n = 1 时 J q 1 = q * 1 - D q (dfind q (q-1))，即 D(dfind q (q-1)) = q。

    用 DfindMin 得 D q (k-1) <= q-1（k >= 1 时），
    再由 D_succ_eq 得 D q k = D q (k-1) + ceil(D q (k-1)/(q-1)) <= (q-1) + 1 = q。 -/
theorem J_ow_base (q : Nat) (hq : 2 ≤ q) :
    J q 1 = q * 1 - D q (dfind q (q - 1)) := by
  have hspec : D q (dfind q (q - 1)) > q - 1 := dfind_spec q (q - 1) hq
  -- k = dfind q (q-1) >= 1
  have hk : 1 ≤ dfind q (q - 1) := by
    rcases Nat.eq_zero_or_pos (dfind q (q - 1)) with h | h
    · rw [h] at hspec
      -- D q 0 = 1，所以 1 > q-1，即 q <= 2
      have h1 : D q 0 = 1 := rfl
      rw [h1] at hspec
      omega
    · exact h
  obtain ⟨k, hk_eq⟩ : ∃ k, dfind q (q - 1) = k + 1 := ⟨dfind q (q - 1) - 1, by omega⟩
  -- D q k <= q-1（k < dfind）
  have hDk : D q k ≤ q - 1 := by
    have := dfind_min q (q - 1) k (by omega)
    exact this
  -- D q (k+1) = D q k + ceil(D q k/(q-1))
  have hceil : (D q k + (q - 2)) / (q - 1) ≤ 1 := by
    have hq1 : 0 < q - 1 := by omega
    rw [Nat.div_le_iff_le_mul_add_pred hq1]
    omega
  have hsum : D q k + (D q k + (q - 2)) / (q - 1) = q := by
    have hupper : D q k + (D q k + (q - 2)) / (q - 1) <= q := by omega
    rw [hk_eq] at hspec
    rw [D_succ_eq q k hq] at hspec
    omega
  rw [hk_eq, D_succ_eq q k hq, hsum]
  have hJ : J q 1 = 0 := by
    show (J q 0 + q) % 1 = 0
    rw [Nat.mod_one]
  rw [hJ]
  omega

/-
## J_ow 归纳步的核心：D_k - D_j 是 (n+1) 的倍数

归纳步要证：J q (n+1) = q(n+1) - D q k，其中 k = dfind q ((q-1)(n+1))。
由归纳假设 J q n = q*n - D q j，得

    J q (n+1) = (q(n+1) - D q j) % (n+1)

**关键：k - j 可以很大**（q=10, n=1 时 k-j = 5），所以不能指望一步 mod。
但**公式始终成立**，原因是一条数值上稳定的恒等式：

    D q k - D q j  ≡  0  (mod n+1)          q=2..14, n=1..59, 0 个不符

于是 q(n+1) - D q j ≡ q(n+1) - D q k (mod n+1)，
而 0 <= q(n+1) - D q k < n+1（由 D q k > (q-1)(n+1)），
故 mod 的结果就是 q(n+1) - D q k。

### 倍数 t 是什么（q=10, n=1 时 t=5）

    q= 3 n=1: k-j=1, D_k-D_j = 1 * 2
    q= 5 n=1: k-j=2, D_k-D_j = 2 * 2
    q=10 n=1: k-j=5, D_k-D_j = 5 * 2

n=1 时 t = floor(q/2)。而 t 就是 mod 减了几次，即 q - 1 - floor(D_j/(n+1)) 量级。

### 这条还差什么

要形式化，需要：

    Dmul : D q (dfind q ((q-1)(n+1))) - D q (dfind q ((q-1)n)) ≡ 0 (mod (n+1))

它的证明要用 D_succ_eq 的「每步增 ceil(D/(q-1))」与 ceil_div_eq 的区间判定：
**在区间 [D_j/(q-1), D_k/(q-1)) 跨 (n+1) 的整数倍时，每步的增量恰好把差补成 (n+1) 的倍数。**

这条是下一步的全部工作量。我没有在本轮做完。
-/

/-- **Dmul 的单步版**：若 D q i 落在 ((q-1)n, (q-1)(n+1)] 里，则下一步恰好加 n+1。

    这是 Dmul 的全部内容：D 在这段区间里每步加 n+1，
    所以从 D q j 走到 D q k 的总增量是 (k-j)*(n+1)，自动是 (n+1) 的倍数。

    两句话接起来：
      D_succ_eq  给 D q (i+1) = D q i + ceil(D q i/(q-1))
      ceil_div_eq 给 ceil(D q i/(q-1)) = n+1（正是那两条区间条件） -/
theorem Dmul_step (q n i : Nat) (hq : 2 ≤ q) (hn : 1 ≤ n)
    (hlo : (q - 1) * n < D q i) (hhi : D q i ≤ (q - 1) * (n + 1)) :
    D q (i + 1) = D q i + (n + 1) := by
  rw [D_succ_eq q i hq]
  have hceil : (D q i + (q - 2)) / (q - 1) = n + 1 :=
    ceil_div_eq q (D q i) (n + 1) hq (by omega) hlo hhi
  rw [hceil]

/-- D 单调的迭代版：D q j <= D q (j+t)。 -/
theorem D_mono_iter (q : Nat) (hq : 2 <= q) (j : Nat) : forall t, D q j <= D q (j + t) := by
  intro t
  induction t with
  | zero => exact Nat.le.refl
  | succ t ih =>
      have hle : D q (j + t) <= D q (j + t + 1) := D_mono q hq (j + t)
      have heq : j + (t + 1) = j + t + 1 := (Nat.add_succ j t).symm
      rw [heq]
      exact Nat.le_trans ih hle

/-- **D 在区间里每步加 n+1**：从 j 走 t 步（t <= k-j），D 恰好增加 t*(n+1)。

    条件只有两条：
      hlo : D q j > (q-1)*n          （j 是第一个超过的，dfind_spec）
      hhi : i < k -> D q i <= (q-1)(n+1)   （k 是最小的超过 (q-1)(n+1) 的，dfind_min）

    中间用 D_mono 把「起点超过」传到每一步。 -/
theorem Dmul_aux (q n : Nat) (hq : 2 ≤ q) (hn : 1 ≤ n)
    (j k : Nat) (hj : (q - 1) * n < D q j)
    (hk : ∀ i, i < k → D q i ≤ (q - 1) * (n + 1)) :
    ∀ t, t ≤ k - j → D q (j + t) = D q j + t * (n + 1) := by
  intro t
  induction t with
  | zero => intro _; rw [Nat.add_zero, Nat.zero_mul, Nat.add_zero]
  | succ t ih =>
      intro ht
      have ht' : t ≤ k - j := by omega
      have hstep : D q (j + t) = D q j + t * (n + 1) := ih ht'
      have hjk : j + t < k := by omega
      have hlo : (q - 1) * n < D q (j + t) := by
        have hmono : D q j ≤ D q (j + t) := D_mono_iter q hq j t
        omega
      have hhi : D q (j + t) ≤ (q - 1) * (n + 1) := hk (j + t) hjk
      have h1 : D q (j + t + 1) = D q (j + t) + (n + 1) := Dmul_step q n (j + t) hq hn hlo hhi
      have heq : j + (t + 1) = j + t + 1 := (Nat.add_succ j t).symm
      have hmul : (t + 1) * (n + 1) = t * (n + 1) + (n + 1) := Nat.succ_mul t (n + 1)
      rw [heq, h1, hstep, hmul, Nat.add_assoc]

/-- **dfind 单调**：阈值小的先命中，所以 k 也小。 -/
theorem dfind_mono (q m1 m2 : Nat) (hq : 2 ≤ q) (h : m1 ≤ m2) :
    dfind q m1 ≤ dfind q m2 := by
  by_cases hle : dfind q m1 ≤ dfind q m2
  · exact hle
  · exfalso
    have hlt : dfind q m2 < dfind q m1 := by omega
    have h1 : D q (dfind q m2) ≤ m1 := dfind_min q m1 (dfind q m2) hlt
    have h2 : m2 < D q (dfind q m2) := dfind_spec q m2 hq
    omega

/-- **Dmul**：从 dfind q ((q-1)n) 走到 dfind q ((q-1)(n+1))，
    D 的总增量恰好是 (k-j)*(n+1)。

    **这就是 J_ow 归纳步的核心**：跨区间时 D 的差是 (n+1) 的整数倍，
    所以 q(n+1) - D_j 与 q(n+1) - D_k 同余 mod (n+1)，
    而后者落在 [0, n+1)，故 mod 的结果就是它。 -/
theorem Dmul (q n : Nat) (hq : 2 ≤ q) (hn : 1 ≤ n) :
    D q (dfind q ((q - 1) * (n + 1)))
      = D q (dfind q ((q - 1) * n))
        + (dfind q ((q - 1) * (n + 1)) - dfind q ((q - 1) * n)) * (n + 1) := by
  have hmle : (q - 1) * n ≤ (q - 1) * (n + 1) := Nat.mul_le_mul_left _ (by omega)
  have hjm : dfind q ((q - 1) * n) ≤ dfind q ((q - 1) * (n + 1)) :=
    dfind_mono q ((q - 1) * n) ((q - 1) * (n + 1)) hq hmle
  have hj : (q - 1) * n < D q (dfind q ((q - 1) * n)) := dfind_spec q ((q - 1) * n) hq
  have hk : ∀ i, i < dfind q ((q - 1) * (n + 1)) → D q i ≤ (q - 1) * (n + 1) :=
    fun i hi => dfind_min q ((q - 1) * (n + 1)) i hi
  have h := Dmul_aux q n hq hn (dfind q ((q - 1) * n)) (dfind q ((q - 1) * (n + 1))) hj hk
    (dfind q ((q - 1) * (n + 1)) - dfind q ((q - 1) * n)) (Nat.le.refl)
  rw [Nat.add_sub_of_le hjm] at h
  exact h

/-- 纯算术：(q-1)*n + n = q*n，对 q >= 1。

    单独成定理的原因是 omega 把 (q-1)*n + n 与 q*n 当两个无关原子
    （math3 2026-11-23 的诊断：omega 不做项归一，遇到这类先拆成独立引理）。 -/
theorem arith_qmul (q n : Nat) (hq : 1 ≤ q) : (q - 1) * n + n = q * n := by
  calc (q - 1) * n + n = (q - 1) * n + 1 * n := by rw [Nat.one_mul]
    _ = ((q - 1) + 1) * n := (Nat.add_mul _ _ _).symm
    _ = q * n := by rw [Nat.sub_one_add_one_eq_of_pos (by omega : 0 < q)]

/-- 从任意后项一次整除恢复前项，保留判定不动点所需的奇偶性。 -/
theorem D_three_recover (k h : Nat) : D 3 (k+h) * 2^h / 3^h = D 3 k := by
  have bounds : D 3 k * 3^h ≤ D 3 (k+h) * 2^h ∧
      (D 3 (k+h)+1) * 2^h ≤ (D 3 k+1) * 3^h := by
    induction h with
    | zero => simp
    | succ h ih =>
      have step : D 3 (k+h+1) = (3*D 3 (k+h)+1)/2 := rfl
      have lo := Nat.mul_le_mul_right (2^h) (show 3*D 3 (k+h) ≤ 2*D 3 (k+h+1) by omega)
      have hi := Nat.mul_le_mul_right (2^h) (show 2*(D 3 (k+h+1)+1) ≤ 3*(D 3 (k+h)+1) by omega)
      simp only [Nat.mul_assoc] at lo hi
      rw [← Nat.add_assoc, Nat.pow_succ, Nat.pow_succ]
      simp only [← Nat.mul_assoc]
      omega
  apply Nat.div_eq_of_lt_le bounds.1
  have pos : 0 < 2^h := Nat.pow_pos (by decide)
  rw [Nat.add_mul, Nat.one_mul] at bounds
  omega
#print axioms D_three_recover

/-- 常数递推从第 1 项开始，逐项加一即为 D 3。 -/
theorem D_three_shift (n : Nat → Nat) (start : n 1 = 1)
    (step : ∀ k, 1 ≤ k → n (k+1) = (3*n k+2)/2) (k : Nat) :
    D 3 (k+1) = n (k+1)+1 := by
  induction k with
  | zero => rw [start]; rfl
  | succ k ih =>
    rw [D, ih, step (k+1) (by omega)]
    change (3 * (n (k+1)+1)+1)/2 = (3*n (k+1)+2)/2 + 1
    omega
#print axioms D_three_shift

/-- 已命中 2n+1 时，下一个候选 m 是下界；恰在 n 为奇数时取到。 -/
theorem D_three_next_hit (k n : Nat) (hn : 0 < n) (hit : D 3 k = 2*n+1) :
    let m := (3*n+1)/2
    ((∃ j, D 3 j = 2*m+1) ↔ n%2 = 1) ∧
    (∀ j t, D 3 j = 2*t+1 → n < t → m ≤ t) := by
  have e : D 3 (k+1) = 3*n+2 := by rw [D,hit]; omega
  have gap (j t : Nat) (h : D 3 j = 2*t+1) (lt : n < t) : 3*n+2 ≤ 2*t+1 := by
    by_cases hj : j ≤ k
    · have a := D_mono_iter 3 (by decide) j (k-j)
      rw [show j+(k-j) = k by omega] at a
      omega
    · have a := D_mono_iter 3 (by decide) (k+1) (j-(k+1))
      rw [show k+1+(j-(k+1)) = j by omega] at a
      omega
  dsimp only
  refine ⟨⟨?_,fun ho => ⟨k+1,by omega⟩⟩,fun j t h lt => ?_⟩
  · rintro ⟨j,h⟩
    have g := gap j ((3*n+1)/2) h (by omega)
    omega
  · have := gap j t h lt
    omega
#print axioms D_three_next_hit

/-- 把 3n+2 中的因子 2 全部换成 3，得到下一奇数项，且中间全是偶数。 -/
theorem D_three_next_block (k n m A : Nat) (hit : D 3 k = 2*n+1)
    (fac : 3*n+2 = 2^m*A) (odd : A%2 = 1) :
    D 3 (k+1+m) = 3^m*A ∧ (3^m*A)%2 = 1 ∧
    ∀ j, k < j → j < k+1+m → D 3 j % 2 = 0 := by
  refine ⟨D_odd_even_block k n m A hit fac, ?_, ?_⟩
  · rw [Nat.mul_mod, odd, Nat.pow_mod]; simp
  · intro j lo hi
    let i := j-(k+1)
    have ei : j = k+1+i := by unfold i; omega
    have em : m = i+((m-i-1)+1) := by omega
    rw [em, Nat.pow_add, Nat.pow_succ, Nat.mul_assoc] at fac
    rw [ei, D_odd_even_block k n i _ hit fac, Nat.mul_mod]
    simp [Nat.mul_mod]
#print axioms D_three_next_block

/-- 在全部大于 n 的奇数项对应人数中，换因子公式给出最小者。 -/
theorem D_three_least_next (k n m A : Nat) (hit : D 3 k = 2*n+1)
    (fac : 3*n+2 = 2^m*A) (odd : A%2 = 1) :
    let t := (3^m*A-1)/2
    n < t ∧ D 3 (k+1+m) = 2*t+1 ∧
    ∀ j u, D 3 j = 2*u+1 → n < u → t ≤ u := by
  obtain ⟨e,o,gap⟩ := D_three_next_block k n m A hit fac odd
  have := D_succ_ge 3 (by decide) k
  have h := D_mono_iter 3 (by decide) (k+1) m
  dsimp only
  refine ⟨by omega, by omega, ?_⟩
  intro j u hu gt
  by_cases low : j ≤ k
  · have a := D_mono_iter 3 (by decide) j (k-j)
    rw [show j+(k-j) = k by omega] at a
    omega
  by_cases mid : j < k+1+m
  · have := gap j (by omega) mid
    omega
  have a := D_mono_iter 3 (by decide) (k+1+m) (j-(k+1+m))
  rw [show k+1+m+(j-(k+1+m)) = j by omega] at a
  omega
#print axioms D_three_least_next

/-- 3n+2 与 3 互素，因此换入的因子 3 可全部识别并换回。 -/
theorem D_three_reverse (n t m A : Nat) (fac : 3*n+2 = 2^m*A)
    (next : 2*t+1 = 3^m*A) :
    3^m ∣ 2*t+1 ∧ ¬ 3^(m+1) ∣ 2*t+1 ∧
    (2^m*((2*t+1)/3^m)-2)/3 = n := by
  rw [next, Nat.pow_succ, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide)), ← fac]
  refine ⟨Nat.dvd_mul_right _ _, ?_, by omega⟩
  intro h
  obtain ⟨b,hb⟩ := (Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by decide))).mp h
  rw [hb, Nat.mul_left_comm] at fac
  omega
#print axioms D_three_reverse

/-- 正的末位获胜人数不是 3 的倍数，余数还判定前一项的奇偶性。 -/
theorem D_three_hit_residue (k n : Nat) (hn : 0 < n) (hit : D 3 k = 2*n+1) :
    n%3 ≠ 0 ∧ (n%3 = 2 ↔ D 3 (k-1)%2 = 1) := by
  cases k with
  | zero => change 1 = 2*n+1 at hit; omega
  | succ k =>
    change (3*D 3 k+1)/2 = 2*n+1 at hit
    change n%3 ≠ 0 ∧ (n%3 = 2 ↔ D 3 k%2 = 1)
    omega
#print axioms D_three_hit_residue

open CollatzIterate in
/-- 奇数乘三加一再折半，末位获胜判据前后等价。 -/
theorem D_three_odd_round (n : Nat) (odd : n%2 = 1) :
    (∃ j, D 3 j = 2*citer 2 n+1) ↔ ∃ k, D 3 k = 2*n+1 := by
  have e : citer 2 n = (3*n+1)/2 := by
    change collatz (collatz n) = _
    rw [collatz_odd odd, collatz_even (by omega)]
  rw [e]
  constructor
  · rintro ⟨j,h⟩
    cases j with
    | zero => change 1 = _ at h; omega
    | succ k =>
      change (3*D 3 k+1)/2 = _ at h
      exact ⟨k, by omega⟩
  · rintro ⟨k,h⟩
    exact (D_three_next_hit k n (by omega) h).1.mpr odd
#print axioms D_three_odd_round

theorem D_three_strip (h q : Nat) :
    (∃ j, D 3 j = 3^h*q) ↔ ∃ k, D 3 k = 2^h*q := by
  constructor
  · induction h generalizing q with
    | zero => simp
    | succ h ih =>
      rintro ⟨j,hj⟩
      rw [Nat.pow_succ, Nat.mul_comm (3^h), Nat.mul_assoc] at hj
      cases j with
      | zero => change 1 = _ at hj; omega
      | succ j =>
        change (3*D 3 j+1)/2 = _ at hj
        rw [Nat.pow_succ, Nat.mul_assoc]
        apply ih (2*q)
        rw [Nat.mul_left_comm]
        exact ⟨j,by omega⟩
  · rintro ⟨k,hk⟩
    exact ⟨k+h,D_even_iter k h q hk⟩
#print axioms D_three_strip

open CollatzIterate in
/-- n+1 的全部因子 2 换成 3 后，再折半一次的获胜判据。 -/
theorem D_three_after_half (n h q : Nat) (fac : n+1 = 2^h*q) (odd : q%2 = 1) :
    (∃ j, D 3 j = 2*citer (2*h+1) n+1) ↔ ∃ k, D 3 k = n+1 := by
  have pos : 0 < q := by omega
  have e := citer_odd_blocks h 0 q pos
  simp only [Nat.zero_add, Nat.pow_zero, Nat.one_mul, ← fac, Nat.add_sub_cancel] at e
  have o : (3^h*q)%2 = 1 := by rw [Nat.mul_mod, odd, Nat.pow_mod]; simp
  have eq : 2*citer (2*h+1) n+1 = 3^h*q := by
    change 2*collatz (citer (2*h) n)+1 = _
    rw [e, collatz_even (by omega)]
    omega
  rw [eq, D_three_strip, fac]
#print axioms D_three_after_half

open CollatzIterate in
/-- 3 的正倍数走完首段并额外折半一次，仍不能命中末位获胜判据。 -/
theorem D_three_after_half_exclusion (n h q : Nat) (pos : 0 < n) (mult : n%3 = 0)
    (fac : n+1 = 2^h*q) (odd : q%2 = 1) :
    ¬ ∃ j, D 3 j = 2*citer (2*h+1) n+1 := by
  rw [D_three_after_half n h q fac odd]
  rintro ⟨k,hk⟩
  cases k with
  | zero => change 1 = n+1 at hk; omega
  | succ k => change (3*D 3 k+1)/2 = n+1 at hk; omega
#print axioms D_three_after_half_exclusion

open CollatzIterate in
theorem D_three_half_sharp :
    citer 8 15 = 80 ∧ citer 9 15 = 40 ∧ citer 10 15 = 20 ∧
    (¬ ∃ j, D 3 j = 2*citer 9 15+1) ∧ D 3 8 = 2*citer 10 15+1 := by
  exact ⟨rfl,rfl,rfl,D_three_after_half_exclusion 15 4 1 (by decide) (by decide) (by decide) (by decide),rfl⟩
#print axioms D_three_half_sharp

open CollatzIterate in
/-- 首段后再折半两次，命中条件只需检查起点的一半向上取整。 -/
theorem D_three_after_two_halves (n h q : Nat) (fac : n+1 = 2^(h+1)*q)
    (odd : q%2 = 1) (div : 4 ∣ 3^(h+1)*q-1) :
    (∃ j, D 3 j = 2*citer (2*(h+1)+2) n+1) ↔ ∃ k, D 3 k = (n+1)/2 := by
  have e := citer_odd_blocks (h+1) 0 q (by omega)
  simp only [Nat.zero_add, Nat.pow_zero, Nat.one_mul, ← fac, Nat.add_sub_cancel] at e
  obtain ⟨z,hz⟩ := div
  have endpt := citer_even_suffix n (2*(h+1)) 2 z (e.trans hz)
  have pos := Nat.mul_pos (Nat.pow_pos (show 0 < 3 by decide) (n := h+1)) (show 0 < q by omega)
  rw [Nat.pow_succ, Nat.mul_comm (3^h), Nat.mul_assoc] at hz pos
  have half : (n+1)/2 = 2^h*q := by
    rw [fac, Nat.pow_succ, Nat.mul_comm (2^h), Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  rw [endpt, half, ← D_three_strip]
  constructor
  · rintro ⟨j,hj⟩
    cases j with
    | zero => change 1 = 2*z+1 at hj; omega
    | succ k => change (3*D 3 k+1)/2 = 2*z+1 at hj; exact ⟨k,by omega⟩
  · rintro ⟨k,hk⟩
    exact ⟨k+1,by rw [D,hk]; omega⟩
#print axioms D_three_after_two_halves

open CollatzIterate in
/-- 首段之后能再折半两次时，是否低于起点只取决于首段轮数。 -/
theorem two_halves_descent (n h q : Nat) (hn : 0 < n) (fac : n+1 = 2^h*q)
    (odd : q%2 = 1) (div : 4 ∣ 3^h*q-1) :
    citer (2*h+2) n < n ↔ h ≤ 3 := by
  have e := citer_odd_blocks h 0 q (by omega)
  simp only [Nat.zero_add, Nat.pow_zero, Nat.one_mul, ← fac, Nat.add_sub_cancel] at e
  obtain ⟨z,hz⟩ := div
  rw [citer_even_suffix n (2*h) 2 z (e.trans hz)]
  by_cases small : h ≤ 3
  · have : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> simp only [Nat.reducePow, Nat.one_mul, Nat.pow_zero, Nat.pow_one] at fac hz <;> omega
  · have bound (i : Nat) : 4*2^(i+4) ≤ 3^(i+4) := by
      induction i with
      | zero => decide
      | succ i ih =>
        rw [show i+1+4 = i+4+1 by omega, Nat.pow_succ 2 (i+4), Nat.pow_succ 3 (i+4), ← Nat.mul_assoc]
        omega
    have b := Nat.mul_le_mul_right q (bound (h-4))
    rw [Nat.sub_add_cancel (by omega : 4 ≤ h), Nat.mul_assoc, ← fac] at b
    omega
#print axioms two_halves_descent

open CollatzIterate in
/-- 先走 h 个奇数轮，再连续折半 s 次。比较时保留加一造成的误差。 -/
theorem halves_descent_iff (n h q s : Nat) (fac : n+1 = 2^h*q)
    (odd : q%2 = 1) (div : 2^s ∣ 3^h*q-1) :
    citer (2*h+s) n < n ↔ 3^h*q ≤ 2^s*n := by
  have pos : 0 < q := by omega
  have zpos : 0 < 3^h*q := Nat.mul_pos (Nat.pow_pos (by decide)) pos
  have e := citer_odd_blocks h 0 q pos
  simp only [Nat.zero_add, Nat.pow_zero, Nat.one_mul, ← fac, Nat.add_sub_cancel] at e
  obtain ⟨z,hz⟩ := div
  rw [citer_even_suffix n (2*h) s z (e.trans hz)]
  constructor
  · intro lt
    have := Nat.mul_lt_mul_of_pos_left lt (Nat.pow_pos (show 0 < 2 by decide) (n := s))
    omega
  · intro le
    exact Nat.lt_of_mul_lt_mul_left (show 2^s*z < 2^s*n by omega)
#print axioms halves_descent_iff

open CollatzIterate in
/-- 奇数起点是 3 的倍数时，首段后只需比较轮数对应的幂。 -/
theorem three_multiple_halves_descent (n h q s : Nat) (hh : 0 < h)
    (mult : n%3 = 0) (fac : n+1 = 2^h*q) (odd : q%2 = 1)
    (div : 2^s ∣ 3^h*q-1) :
    citer (2*h+s) n < n ↔ 3^h < 2^(h+s) := by
  rw [halves_descent_iff n h q s fac odd div]
  have pos : 0 < q := by omega
  have sp : 0 < 2^s := Nat.pow_pos (by decide)
  have eq : 2^(h+s)*q = 2^s*n + 2^s := by
    rw [Nat.add_comm h s, Nat.pow_add, Nat.mul_assoc, ← fac, Nat.mul_succ]
  constructor
  · intro a
    exact Nat.lt_of_mul_lt_mul_right (show 3^h*q < 2^(h+s)*q by omega)
  · intro a
    have b := Nat.mul_lt_mul_of_pos_right a pos
    obtain ⟨z,hz⟩ := div
    have lt : z < n+1 := by
      apply Nat.lt_of_mul_lt_mul_left (a := 2^s)
      rw [Nat.mul_succ]
      omega
    have ne : z ≠ n := by
      intro he
      subst z
      cases h with
      | zero => omega
      | succ k =>
        have positive : 0 < 3^k*q := Nat.mul_pos (Nat.pow_pos (by decide)) pos
        rw [Nat.pow_succ, Nat.mul_comm (3^k), Nat.mul_assoc] at hz
        have m : 2^s*n%3 = 0 := by rw [Nat.mul_mod, mult]; simp
        omega
    have l := Nat.mul_lt_mul_of_pos_left (show z < n by omega) sp
    omega
#print axioms three_multiple_halves_descent

end OW

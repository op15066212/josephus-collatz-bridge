/- 偶数步损耗（3/2 基）：n 偶时 d(n) = |⟨n⟩| − |⟨n/2⟩| ≥ 1。

本文件研究偶数步的长度变化。
基础：Akiyama–Frougny–Sakarovitch 2008 有理基数系（2N_j = 3N_{j+1} + d_j）。
判据：lean EvenLoss.lean → rc=0，0 sorry；两条主定理的 #print axioms 都只出标准三公理。
-/

namespace Josephus32

def step (n : Nat) : Nat := 2 * n / 3

def iter : Nat → Nat → Nat
  | 0, n => n
  | j + 1, n => iter j (step n)

@[simp] theorem iter_zero (n : Nat) : iter 0 n = n := rfl
@[simp] theorem iter_succ (j n : Nat) : iter (j + 1) n = iter j (step n) := rfl

theorem iter_step (j n : Nat) : iter j (step n) = step (iter j n) := by
  induction j generalizing n with
  | zero => rfl
  | succ k ih => simp only [iter_succ]; rw [ih]

theorem step_zero : step 0 = 0 := rfl

theorem iter_zero_zero (j : Nat) : iter j 0 = 0 := by
  induction j with
  | zero => rfl
  | succ k ih => simp only [iter_succ]; rw [step_zero]; exact ih

theorem iter_add (a b n : Nat) : iter (a + b) n = iter a (iter b n) := by
  induction a generalizing n with
  | zero => simp
  | succ k ih => rw [Nat.succ_add, iter_succ, ih, iter_step, ← iter_succ]

theorem step_lt_self {n : Nat} (h : 0 < n) : step n < n := by
  unfold step
  rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 3)]
  omega

theorem step_mono {a b : Nat} (h : a ≤ b) : step a ≤ step b :=
  Nat.div_le_div_right (Nat.mul_le_mul_left 2 h)

/-- 关键算术：2·floor(2M/3) ≤ floor(4M/3)。 -/
theorem two_mul_step_le (M : Nat) : 2 * step M ≤ step (2 * M) := by
  unfold step
  have h2 : 2 * M = M + M := by omega
  rw [h2, Nat.le_div_iff_mul_le (by decide : 0 < 3)]
  have hd : (M + M) / 3 * 3 ≤ M + M := Nat.div_mul_le_self (M + M) 3
  omega

theorem iter_mono : ∀ (j : Nat) {a b : Nat}, a ≤ b → iter j a ≤ iter j b := by
  intro j
  induction j with
  | zero => intro a b h; simpa using h
  | succ k ih => intro a b h; simp only [iter_succ]; exact ih (step_mono h)

/-- 核心下界：iter j (2m) ≥ 2 · iter j m。 -/
theorem iter_two_mul_ge : ∀ (j m : Nat), 2 * iter j m ≤ iter j (2 * m) := by
  intro j
  induction j with
  | zero => intro m; simp
  | succ k ih =>
    intro m
    simp only [iter_succ]
    calc 2 * iter k (step m) ≤ iter k (2 * (step m)) := ih (step m)
      _ ≤ iter k (step (2 * m)) := iter_mono k (two_mul_step_le m)

/-- 3/2 基表示的位数。 -/
def len : Nat → Nat
  | 0 => 0
  | n + 1 => 1 + len (step (n + 1))
termination_by n => n
decreasing_by
  show step (n + 1) < n + 1
  exact step_lt_self (by omega)

theorem len_pos {n : Nat} (h : 0 < n) : 0 < len n := by
  match n with
  | k + 1 => rw [len.eq_2]; omega

/-- len 刻画：走 len n 步到 0。 -/
theorem len_iter (n : Nat) : iter (len n) n = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rw [len.eq_1]; rfl
    | k + 1 =>
      rw [len.eq_2, Nat.add_comm 1 (len (step (k + 1))), iter_succ]
      exact ih (step (k + 1)) (step_lt_self (by omega))

theorem iter_len_add (n j : Nat) : iter (j + len n) n = 0 := by
  rw [iter_add, len_iter n, iter_zero_zero]

theorem lt_len_of_pos {n j : Nat} (h : iter j n ≠ 0) : j < len n := by
  rcases Nat.lt_or_ge j (len n) with hlt | hge
  · exact hlt
  · exfalso
    obtain ⟨d, hd⟩ : ∃ d, j = d + len n := ⟨j - len n, by omega⟩
    rw [hd, iter_len_add] at h
    exact h rfl

theorem len_min : ∀ (n j : Nat), iter j n = 0 → len n ≤ j := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro j h
    match n with
    | 0 => rw [len.eq_1]; omega
    | k + 1 =>
      cases j with
      | zero => rw [iter_zero] at h; omega
      | succ j' =>
        rw [len.eq_2]
        have hstep : iter j' (step (k + 1)) = 0 := by
          rw [← iter_succ]
          exact h
        have := ih (step (k + 1)) (step_lt_self (by omega)) j' hstep
        omega

theorem step_eq_zero_imp {x : Nat} (h : step x = 0) : x ≤ 1 := by
  unfold step at h
  rcases Nat.lt_or_ge x 2 with hx | hx
  · omega
  · exfalso
    have hpos : 0 < 2 * x / 3 := Nat.div_pos (by omega) (by omega)
    omega

theorem step_two : step 2 = 1 := by decide

/-- m 的序列最后一步之前必为 1。 -/
theorem len_pred_eq_one (n : Nat) (hn : 0 < n) : iter (len n - 1) n = 1 := by
  have hne : len n ≠ 0 := by
    intro h
    have h0 := len_iter n
    rw [h, iter_zero] at h0
    omega
  obtain ⟨k, hk⟩ : ∃ k, len n = k + 1 := ⟨len n - 1, by omega⟩
  have hpos : iter k n ≠ 0 := by
    intro hz
    have := len_min n k hz
    omega
  have hstep : step (iter k n) = 0 := by
    have h0 := len_iter n
    rw [hk, iter_succ, iter_step] at h0
    exact h0
  have hle : iter k n ≤ 1 := step_eq_zero_imp hstep
  have hk' : len n - 1 = k := by omega
  rw [hk']
  omega

/-- **主结论**：偶数步至少掉 1 位。 -/
theorem even_step_loss (m : Nat) (hm : 0 < m) : len m + 1 ≤ len (2 * m) := by
  have hk : iter (len m - 1) m = 1 := len_pred_eq_one m hm
  have hge : 2 * iter (len m - 1) m ≤ iter (len m - 1) (2 * m) :=
    iter_two_mul_ge (len m - 1) m
  rw [hk] at hge
  have h2 : 2 ≤ iter (len m - 1) (2 * m) := by simpa using hge
  have hmpos : 0 < len m := len_pos hm
  obtain ⟨k, hklen⟩ : ∃ k, len m = k + 1 := ⟨len m - 1, by omega⟩
  have hk' : len m - 1 = k := by omega
  have h2' : 2 ≤ iter k (2 * m) := by rw [hk'] at h2; exact h2
  have hlt1 : k < len (2 * m) := by
    apply lt_len_of_pos
    omega
  have hlt2 : k + 1 < len (2 * m) := by
    apply lt_len_of_pos
    rw [iter_succ, iter_step]
    intro hzero
    have hle : iter k (2 * m) ≤ 1 := step_eq_zero_imp hzero
    omega
  omega

/- 自检（判据，不删） -/
#print axioms even_step_loss
example : len 4 = 3 := by decide +kernel
example : len 6 = 4 := by decide +kernel
example : len 6 - len 3 = 1 := by decide +kernel
example : len 14 - len 7 = 2 := by decide +kernel
example : len 100 - len 50 = 2 := by decide +kernel

/- ===== 长度 = Josephus 下标 ===== -/
/-- 上界函数：iter j n ≤ c  ⟺  n < Ec j c -/
def Ec : Nat → Nat → Nat
  | 0, c => c + 1
  | j + 1, c => Ec j ((3 * c + 2) / 2)

/-- D_j = Ec j 0 = 「长度 j+1 的最小数」。 -/
def D (j : Nat) : Nat := Ec j 0

theorem D_zero : D 0 = 1 := rfl

/-- Ec 恒正（Ec 0 c = c+1；后继步是同一个函数）。 -/
theorem Ec_pos : ∀ (j c : Nat), 0 < Ec j c
  | 0, c => by simp [Ec]
  | j + 1, c => Ec_pos j ((3 * c + 2) / 2)

theorem D_pos (j : Nat) : 0 < D j := Ec_pos j 0

/-- 关键对偶：step x ≤ c ⟺ x ≤ (3c+2)/2。-/
theorem step_le_iff {x c : Nat} : step x ≤ c ↔ x ≤ (3 * c + 2) / 2 := by
  unfold step
  rw [Nat.div_le_iff_le_mul (by decide : 0 < 3)]
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  omega

/-- 带参数的推广：iter j n ≤ c ⟺ n < Ec j c。-/
theorem iter_le_iff_Ec : ∀ (j c n : Nat), iter j n ≤ c ↔ n < Ec j c
  | 0, c, n => by
    show n ≤ c ↔ n < c + 1
    omega
  | j + 1, c, n => by
    rw [iter_succ, iter_step]
    show step (iter j n) ≤ c ↔ n < Ec j ((3 * c + 2) / 2)
    rw [step_le_iff, iter_le_iff_Ec j ((3 * c + 2) / 2) n]

/-- 走 j 步到 0 ⟺ 长度不超过 j。-/
theorem len_le_iff_iter (n j : Nat) : len n ≤ j ↔ iter j n = 0 := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ : ∃ d, j = len n + d := ⟨j - len n, by omega⟩
    rw [hd, Nat.add_comm, iter_len_add]
  · intro h
    exact len_min n j h

/-- **主定理**：L(n) ≤ j ⟺ n < D_j。-/
theorem len_le_iff_D (n j : Nat) : len n ≤ j ↔ n < D j := by
  rw [len_le_iff_iter]
  show iter j n = 0 ↔ n < Ec j 0
  rw [← iter_le_iff_Ec j 0 n, Nat.le_zero]

/-- 推论：长度 j 的最大数是 D_j − 1（两侧都成立）。 -/
theorem max_len_eq (j : Nat) : len (D j - 1) ≤ j ∧ j < len (D j) := by
  constructor
  · rw [len_le_iff_D]
    have := D_pos j
    omega
  · have h : ¬ (len (D j) ≤ j) := by rw [len_le_iff_D]; omega
    omega

/- 数值自检：D 的前几项，以及它与 ⌈3x/2⌉ 递推一致（只到具体值，不是一般证明） -/
example : D 0 = 1 := by decide
example : D 1 = 2 := by decide
example : D 2 = 3 := by decide
example : D 3 = 5 := by decide
example : D 4 = 8 := by decide
example : D 5 = 12 := by decide
example : D 10 = 93 := by decide
example : D 12 = 210 := by decide
example : len 210 = 13 := by decide +kernel
example : len 209 = 12 := by decide +kernel
example : len 92 = 10 := by decide +kernel

#print axioms len_le_iff_D

end Josephus32

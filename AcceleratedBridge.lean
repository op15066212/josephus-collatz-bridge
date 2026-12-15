import CollatzIterate

/-!
# 加速 Collatz 映射与本仓 collatz 的桥

Rozier–Terracol, "Paradoxical behavior in Collatz sequences",
Discrete Mathematics 349 (2026) 115167（arXiv:2502.00948v5）用的是**加速**映射

    T(n) = (3n+1)/2  若 n 奇
    T(n) = n/2       若 n 偶

本仓 `CollatzIterate.collatz` 是标准映射 `3n+1`（奇数步不除 2）。
两者差一次「奇数步后立刻除 2」：

    T n = collatz n            若 n 偶
    T n = collatz (collatz n)  若 n 奇

本文件给出换算，作为与 2026 年文献对接的接头。
-/

namespace Accelerated

open CollatzIterate

/-- 加速 Collatz 映射（RT 2026 的 T）。 -/
def Tc (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- 奇数时 `3n+1` 是偶数。 -/
theorem three_mul_add_one_even {n : Nat} (h : n % 2 = 1) : (3 * n + 1) % 2 = 0 := by omega

/-- 偶数分支：两者相同。 -/
theorem Tc_eq_collatz_of_even {n : Nat} (h : n % 2 = 0) : Tc n = collatz n := by
  unfold Tc collatz
  rw [ite_eq_left h, ite_eq_left h]

/-- 奇数分支：`Tc n = collatz (collatz n)`。 -/
theorem Tc_eq_collatz_collatz_of_odd {n : Nat} (h : n % 2 = 1) :
    Tc n = collatz (collatz n) := by
  have h1 : ¬ (n % 2 = 0) := by omega
  have h2 : (3 * n + 1) % 2 = 0 := three_mul_add_one_even h
  unfold Tc
  rw [ite_eq_right h1, collatz_odd h, collatz_even h2]

/-- 统一形式。 -/
theorem Tc_eq (n : Nat) :
    Tc n = if n % 2 = 0 then collatz n else collatz (collatz n) := by
  by_cases h : n % 2 = 0
  · rw [ite_eq_left h, Tc_eq_collatz_of_even h]
  · have h1 : n % 2 = 1 := by omega
    rw [ite_eq_right h, Tc_eq_collatz_collatz_of_odd h1]

/-- 用本仓 `citer` 表达：偶数走 1 步，奇数走 2 步。 -/
theorem Tc_eq_citer (n : Nat) :
    Tc n = if n % 2 = 0 then citer 1 n else citer 2 n := by
  rw [Tc_eq]
  by_cases h : n % 2 = 0
  · rw [ite_eq_left h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h]; rfl

end Accelerated

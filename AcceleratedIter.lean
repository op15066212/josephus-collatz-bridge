import AcceleratedBridge

/-!
# 加速迭代与标准迭代的精确换算

RT（arXiv:2502.00948v5）与 Niu（arXiv:2605.13886v1）都用 **j 步加速迭代** `T^j`，
本仓 `citer` 是标准映射的迭代。`AcceleratedBridge` 只做了一步的换算，不够用。

本文件证明：走 j 步加速迭代，等于走 `j + q_j(n)` 步标准迭代，
其中 `q_j(n)` 是前 j 步中奇数出现的次数。
-/

namespace Accelerated

open CollatzIterate

/-- j 步加速迭代。 -/
def TcIter : Nat → Nat → Nat
  | 0, n => n
  | j + 1, n => Tc (TcIter j n)

/-- 前 j 步（`TcIter i n`，i = 0..j-1）中奇数出现的次数。 -/
def oddCount : Nat → Nat → Nat
  | 0, _ => 0
  | j + 1, n => oddCount j n + (if TcIter j n % 2 = 0 then 0 else 1)

theorem TcIter_succ (j n : Nat) : TcIter (j + 1) n = Tc (TcIter j n) := rfl

theorem oddCount_succ (j n : Nat) :
    oddCount (j + 1) n = oddCount j n + (if TcIter j n % 2 = 0 then 0 else 1) := rfl

/-- `citer` 一步就是 `collatz`。 -/
theorem citer_one (n : Nat) : citer 1 n = collatz n := rfl

/-- `citer` 两步就是 `collatz` 的复合。 -/
theorem citer_two (n : Nat) : citer 2 n = collatz (collatz n) := rfl

/-- 标准迭代的拼接：先走 b 步再走 a 步 = 走 a+b 步。 -/
theorem citer_add (a b n : Nat) : citer a (citer b n) = citer (a + b) n := by
  induction a with
  | zero => simp [citer]
  | succ a ih =>
      show collatz (citer a (citer b n)) = citer (Nat.succ a + b) n
      rw [ih, Nat.succ_add]
      rfl

/-- 加速 j 步 = 标准 `j + q_j` 步。 -/
theorem TcIter_eq_citer (j n : Nat) :
    TcIter j n = citer (j + oddCount j n) n := by
  induction j with
  | zero => simp [TcIter, oddCount, citer]
  | succ j ih =>
      rw [TcIter_succ, ih, oddCount_succ, ih]
      by_cases he : (citer (j + oddCount j n) n) % 2 = 0
      · rw [ite_eq_left he, Tc_eq_collatz_of_even he,
            ← citer_one (citer (j + oddCount j n) n), citer_add]
        congr 1
        omega
      · have ho : (citer (j + oddCount j n) n) % 2 = 1 := by omega
        rw [ite_eq_right he, Tc_eq_collatz_collatz_of_odd ho,
            ← citer_two (citer (j + oddCount j n) n), citer_add]
        congr 1
        omega

end Accelerated

#print axioms Accelerated.citer_add

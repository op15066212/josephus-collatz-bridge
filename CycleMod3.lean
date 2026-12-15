import CollatzIterate

/-! # mod 3 规则：`{1,2,4}` 是否被 `citer p` 固定，由 `p mod 3` 决定

1-4-2 是 Collatz 的唯一已知环，周期 3：

    1 -> 4 -> 2 -> 1

所以 `citer p 1` 的值只由 `p mod 3` 决定：

    p mod 3 = 0  ->  citer p 1 = 1   （因此 1 是不动点，2 和 4 也是）
    p mod 3 = 1  ->  citer p 1 = 4
    p mod 3 = 2  ->  citer p 1 = 2

这条规则决定各 `p` 的 `checkRange` 要不要跳过 `{1,2,4}`：
`p = 3,6,9,12` 要跳，`p = 4,5,7,8,10,11,13` 不用。

这里把它写成**定理**，不是 `#guard`——`checkRange` 里的 `m == 4 ||` 从此有依据。 -/

namespace CycleMod3

open CollatzIterate

/-- `citer` 可加：走 `a + b` 步 = 先走 `a` 步再走 `b` 步。 -/
theorem citer_add (a b n : Nat) : citer (a + b) n = citer b (citer a n) := by
  induction b generalizing n with
  | zero => rfl
  | succ j ih =>
      have h1 : a + (j + 1) = a + j + 1 := by omega
      rw [h1]
      show collatz (citer (a + j) n) = collatz (citer j (citer a n))
      rw [ih]

/-- 1-4-2 走三步回原位。 -/
theorem citer_three_one : citer 3 1 = 1 := by decide

/-- 走过一次 3 步环的点，走 `3 * k` 步也回原位。 -/
theorem citer_mul_three (n : Nat) (h : citer 3 n = n) : ∀ k : Nat, citer (3 * k) n = n
  | 0 => rfl
  | k + 1 => by
      have hk : 3 * (k + 1) = 3 * k + 3 := by omega
      rw [hk, citer_add, citer_mul_three n h k, h]

/-- **`p mod 3 = 0` 时 `citer p 1 = 1`**：1 被固定。 -/
theorem citer_mod3_zero (k : Nat) : citer (3 * k) 1 = 1 :=
  citer_mul_three 1 citer_three_one k

/-- **`p mod 3 = 1` 时 `citer p 1 = 4`**。 -/
theorem citer_mod3_one (k : Nat) : citer (3 * k + 1) 1 = 4 := by
  have h : 3 * k + 1 = 3 * k + 1 := rfl
  rw [h, citer_add, citer_mod3_zero k]
  decide

/-- **`p mod 3 = 2` 时 `citer p 1 = 2`**。 -/
theorem citer_mod3_two (k : Nat) : citer (3 * k + 2) 1 = 2 := by
  have h : 3 * k + 2 = 3 * k + 2 := rfl
  have h2 : 3 * k + 2 = (3 * k + 1) + 1 := by omega
  rw [h2, citer_add, citer_mod3_one k]
  decide

/-- `p mod 3 = 0` 时 2 与 4 也被固定（同一个 3 步环）。 -/
theorem citer_mod3_zero_two (k : Nat) : citer (3 * k) 2 = 2 := by
  have h : citer 3 2 = 2 := by decide
  exact citer_mul_three 2 h k

theorem citer_mod3_zero_four (k : Nat) : citer (3 * k) 4 = 4 := by
  have h : citer 3 4 = 4 := by decide
  exact citer_mul_three 4 h k

#print axioms CycleMod3.citer_add
#print axioms CycleMod3.citer_mod3_zero
#print axioms CycleMod3.citer_mod3_one
#print axioms CycleMod3.citer_mod3_two
#print axioms CycleMod3.citer_mod3_zero_two
#print axioms CycleMod3.citer_mod3_zero_four

end CycleMod3
import CollatzIterate

/-!
# mod 4 下降：4m + 1 三步降到 3m + 1

Rajzoner-Terracol 与 Zenodo 预印本都有加速映射下的 mod4 下降。本文件用本仓的
**标准映射**给出对应陈述：

    citer 3 (4m + 1) = 3m + 1 < 4m + 1

标准映射的三步是：奇（3n+1）、偶（/2）、偶（/2）——与加速映射的三步
不是同一件事，所以两边数值不同，不能直接比对，需要 `AcceleratedIter`
的换算才可互换。
-/

namespace CollatzIterate

theorem four_mul_add_one_odd (m : Nat) : (4 * m + 1) % 2 = 1 := by omega

theorem twelve_mul_add_four_even (m : Nat) : (12 * m + 4) % 2 = 0 := by omega

theorem six_mul_add_two_even (m : Nat) : (6 * m + 2) % 2 = 0 := by omega

/-- 4m + 1 三步后到 3m + 1。 -/
theorem citer_three_four_mul_add_one (m : Nat) :
    citer 3 (4 * m + 1) = 3 * m + 1 := by
  show collatz (collatz (collatz (4 * m + 1))) = 3 * m + 1
  have hs : 3 * (4 * m + 1) + 1 = 12 * m + 4 := by
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc 3 4 m]
  have hd1 : (12 * m + 4) / 2 = 6 * m + 2 := by omega
  have hd2 : (6 * m + 2) / 2 = 3 * m + 1 := by omega
  rw [collatz_odd (four_mul_add_one_odd m), hs]
  rw [collatz_even (twelve_mul_add_four_even m), hd1]
  rw [collatz_even (six_mul_add_two_even m), hd2]

/-- 并且是严格下降。 -/
theorem citer_three_four_mul_add_one_lt (m : Nat) (hm : 1 <= m) :
    citer 3 (4 * m + 1) < 4 * m + 1 := by
  calc citer 3 (4 * m + 1) = 3 * m + 1 := citer_three_four_mul_add_one m
    _ < 4 * m + 1 := by omega

end CollatzIterate

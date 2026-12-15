import CollatzIterate

/-!
# mod 16 下降：16m + 3 六步降到 9m + 2

标准映射的六步（奇、偶、奇、偶、偶、偶）：

    16m+3 → 48m+10 → 24m+5 → 72m+16 → 36m+8 → 18m+4 → 9m+2

严格下降 9m+2 < 16m+3 对**所有** m 成立（差 7m+1 > 0），所以不需要 m >= 1。
这与 mod 4 那条（需要的 m >= 1）不同。
-/

namespace CollatzIterate

theorem sixteen_mul_add_three_odd (m : Nat) : (16 * m + 3) % 2 = 1 := by omega
theorem forty_eight_mul_add_ten_even (m : Nat) : (48 * m + 10) % 2 = 0 := by omega
theorem twenty_four_mul_add_five_odd (m : Nat) : (24 * m + 5) % 2 = 1 := by omega
theorem seventy_two_mul_add_sixteen_even (m : Nat) : (72 * m + 16) % 2 = 0 := by omega
theorem thirty_six_mul_add_eight_even (m : Nat) : (36 * m + 8) % 2 = 0 := by omega
theorem eighteen_mul_add_four_even (m : Nat) : (18 * m + 4) % 2 = 0 := by omega

/-- 16m + 3 六步后到 9m + 2。 -/
theorem citer_six_sixteen_mul_add_three (m : Nat) :
    citer 6 (16 * m + 3) = 9 * m + 2 := by
  show collatz (collatz (collatz (collatz (collatz (collatz (16 * m + 3)))))) = 9 * m + 2
  have hs1 : 3 * (16 * m + 3) + 1 = 48 * m + 10 := by
    rw [Nat.mul_add, ← Nat.mul_assoc 3 16 m]
  have hd1 : (48 * m + 10) / 2 = 24 * m + 5 := by omega
  have hs2 : 3 * (24 * m + 5) + 1 = 72 * m + 16 := by
    rw [Nat.mul_add, ← Nat.mul_assoc 3 24 m]
  have hd2 : (72 * m + 16) / 2 = 36 * m + 8 := by omega
  have hd3 : (36 * m + 8) / 2 = 18 * m + 4 := by omega
  have hd4 : (18 * m + 4) / 2 = 9 * m + 2 := by omega
  rw [collatz_odd (sixteen_mul_add_three_odd m), hs1]
  rw [collatz_even (forty_eight_mul_add_ten_even m), hd1]
  rw [collatz_odd (twenty_four_mul_add_five_odd m), hs2]
  rw [collatz_even (seventy_two_mul_add_sixteen_even m), hd2]
  rw [collatz_even (thirty_six_mul_add_eight_even m), hd3]
  rw [collatz_even (eighteen_mul_add_four_even m), hd4]

/-- 并且严格下降，对任意 m。 -/
theorem citer_six_sixteen_mul_add_three_lt (m : Nat) :
    citer 6 (16 * m + 3) < 16 * m + 3 := by
  calc citer 6 (16 * m + 3) = 9 * m + 2 := citer_six_sixteen_mul_add_three m
    _ < 16 * m + 3 := by omega

end CollatzIterate

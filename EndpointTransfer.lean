import OW

/-! 首降终点的反查：穿过 d 层报三取整递推，把 3^d 的步长还原为 2^d。 -/
namespace EndpointTransfer

/-- a 向前走 d 步恰到 b 的反查条件，不预设 a 在从 1 开始的轨道上。 -/
def Back : Nat → Nat → Nat → Prop
  | 0, b, a => a = b
  | d + 1, b, a => b % 3 ≠ 1 ∧ Back d (2 * b / 3) a

/-- 单层逆像：余 1 的端点缺失，其余两类各有唯一候选。 -/
theorem one (x b u : Nat) :
    (3 * x + 1) / 2 = b + 3 * u ↔ b % 3 ≠ 1 ∧ x = 2 * b / 3 + 2 * u := by
  omega

/-- 报三轨道命中整列中某一项，当且仅当早 d 步命中相应逆像列的同一项。 -/
theorem transfer (d i b t : Nat) :
    OW.D 3 (i + d) = b + 3 ^ d * t ↔
      ∃ a, Back d b a ∧ OW.D 3 i = a + 2 ^ d * t := by
  induction d generalizing b t <;> simp [Back]
  rename_i d ih
  rw [Nat.add_succ, OW.D, Nat.pow_succ', Nat.mul_assoc, one, Nat.mul_left_comm, ih,
    Nat.pow_succ, Nat.mul_assoc]
  simp only [and_assoc, exists_and_left]

end EndpointTransfer

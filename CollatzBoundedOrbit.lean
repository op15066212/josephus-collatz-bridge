import CollatzIterate
import CollatzLeastCounterexample
import Mathlib.Tactic

/-! # 有界 ⇒ 周期：纲领第一段骨架的可证部分

Collatz 的经典形式是「有界 + 唯一周期 ⇒ 到达 1」。本文件把它拆成可独立检验的几块：

| 定理 | 内容 |
| --- | --- |
| `pigeon` | 鸽笼：`Fin (m+2) → Fin (m+1)` 必有两点同值 |
| `bounded_orbit_periodic` | 有界轨道必有两点重合 |
| `period_at_repeat` | 重合点即周期点，周期为 `j - i` |
| `bounded_orbit_has_cycle` | 有界 ⇒ 轨道上存在周期点 |
| `bounded_and_unique_cycle` | 再加「周期点只有 1/2/4」，得到轨道进入 `{1,2,4}` |

最后一条的前提 `hcyc` 是对**所有**周期长度成立的假设，本仓库只证了长度 3 的
情形（`ThreeStepCycleOnly.three_step_cycle_only`）。所以这不是猜想的证明，
而是把「骨架缺哪一块」写成了精确的 Lean 命题。 -/

namespace CollatzBoundedOrbit

open CollatzIterate
open CollatzLeastCounterexample

/-- 鸽笼：`Fin (m+2) → Fin (m+1)` 必有 `a < b` 且值相同。 -/
theorem pigeon (m : Nat) (f : Fin (m + 2) → Fin (m + 1)) :
    ∃ a b : Fin (m + 2), a < b ∧ f a = f b := by
  by_contra h
  push_neg at h
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (Fin.val_injective.ne hne) with hl | hl
    · exact absurd hab (h a b hl)
    · exact absurd hab.symm (h b a hl)
  have := Fintype.card_le_of_injective f hinj
  simp [Fintype.card_fin] at this

/-- **有界轨道必周期**：若 `citer · n` 有上界 `B`，则轨道上必有两点重合。 -/
theorem bounded_orbit_periodic (n B : Nat) (h : ∀ k, citer k n ≤ B) :
    ∃ i j, i < j ∧ citer i n = citer j n := by
  let f : Fin (B + 2) → Fin (B + 1) := fun k =>
    ⟨citer k.val n, by have := h k.val; omega⟩
  obtain ⟨a, b, hlt, heq⟩ := pigeon B f
  have hval : citer a.val n = citer b.val n := by
    have := congrArg Fin.val heq
    simpa using this
  exact ⟨a.val, b.val, hlt, hval⟩

/-- **推论：有界则最终周期**。重合之后整条轨道循环。 -/
theorem bounded_orbit_eventually_periodic (n B : Nat) (h : ∀ k, citer k n ≤ B) :
    ∃ i j, i < j ∧ citer i n = citer j n ∧ ∀ m, citer (j + m) n = citer (i + m) n := by
  obtain ⟨i, j, hlt, heq⟩ := bounded_orbit_periodic n B h
  refine ⟨i, j, hlt, heq, ?_⟩
  intro m
  rw [citer_add, citer_add, heq]



/-- 重合点即周期点：`citer i n = citer j n`（`i < j`）推出 `citer (j-i) (citer i n) = citer i n`。 -/
theorem period_at_repeat (n i j : Nat) (hlt : i < j)
    (heq : citer i n = citer j n) :
    citer (j - i) (citer i n) = citer i n := by
  have hsplit : j = i + (j - i) := by omega
  rw [hsplit, citer_add] at heq
  rw [← heq]

/-- **有界 ⇒ 轨道上存在周期点**。 -/
theorem bounded_orbit_has_cycle (n B : Nat) (h : ∀ k, citer k n ≤ B) :
    ∃ i d, 0 < d ∧ citer d (citer i n) = citer i n := by
  obtain ⟨i, j, hlt, heq⟩ := bounded_orbit_periodic n B h
  exact ⟨i, j - i, by omega, period_at_repeat n i j hlt heq⟩


/-- **有界 + 周期点只有 1/2/4 ⇒ 轨道进入 {1,2,4}**。

这是纲领第一段骨架的可证形式：把「唯一周期」写成「任何周期点都在 {1,2,4}」，
再交给有界性提供周期点，就得到「轨道某点落在 1、2 或 4」。

注意 `hcyc` 是对**所有**周期长度成立的前提，不是免费得到的；
本仓库只证了周期长度 3 的情形（`ThreeStepCycleOnly`）。 -/
theorem bounded_and_unique_cycle (n B : Nat) (h : ∀ k, citer k n ≤ B)
    (hcyc : ∀ m d, 0 < d → citer d m = m → m = 1 ∨ m = 2 ∨ m = 4) :
    ∃ k, citer k n = 1 ∨ citer k n = 2 ∨ citer k n = 4 := by
  obtain ⟨i, d, hd, hper⟩ := bounded_orbit_has_cycle n B h
  exact ⟨i, hcyc (citer i n) d hd hper⟩

end CollatzBoundedOrbit

#print axioms CollatzBoundedOrbit.bounded_orbit_periodic

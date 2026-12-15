import JnextC
import CollatzIterate
import CollatzLeastCounterexample
import Mathlib.Tactic

/-!
# 桥的必要方向：偶数处必然分歧

充分方向已由 JnextC.jiter_eq_citer_two_mul_of_dvd 给出：2^k 整除 x+1 时两轨完全重合。

本文件补上反向的机制：只要某一步的 jiter i x 是偶数，那一步之后两条轨道就分开。

jnext 在偶分支走 3 * collatz（JnextC.jnext_even），而 citer 2 走 collatz 复合两步。
两者在 y >= 2 的偶数处取值不同，所以桥只能覆盖「前 k 步全奇」这一个 2-adic 类。

注意 jnext 的定义是 (3*x+1)/2，对偶数同样乘 3，不是除 2（见 JosephusBridge.jnext）。
按此定义，JnextC.jiter_eq_citer_two_mul_of_dvd 的充分方向无条件成立，
而必要方向（等式成立是否必有 2^k 整除 x+1）本文件只给出机制，未给完整证明。 -/

namespace CollatzBridgeNecessity

open CollatzIterate CollatzLeastCounterexample

theorem even_branch_differs (y : Nat) (hy : y % 2 = 0) (hpos : 2 <= y) :
    3 * collatz y ≠ collatz (collatz y) := by
  rw [collatz_even hy]
  have hhalf : 2 * (y / 2) = y := by omega
  have hp : 0 < y / 2 := by omega
  intro heq
  have h1 : collatz (y / 2) = 3 * (y / 2) := heq.symm
  by_cases h2 : (y / 2) % 2 = 0
  · rw [collatz_even h2] at h1
    have hlt : (y / 2) / 2 < y / 2 := Nat.div_lt_self hp (by decide)
    omega
  · have h2o : (y / 2) % 2 = 1 := by omega
    rw [collatz_odd h2o] at h1
    omega

theorem step_ne_of_even (i x : Nat)
    (hci : citer (2 * i) x = JnextC.jiter i x)
    (hev : JnextC.jiter i x % 2 = 0)
    (hpos : 2 <= JnextC.jiter i x) :
    JnextC.jiter (i + 1) x ≠ citer (2 * (i + 1)) x := by
  rw [JnextC.jiter_succ_branch]
  have hnot : ¬ (JnextC.jiter i x % 2 = 1) := by omega
  simp only [hnot, if_false]
  have h2i : 2 * (i + 1) = 2 * i + 2 := by omega
  rw [h2i, citer_add (2 * i) 2]
  rw [hci]
  show 3 * collatz (JnextC.jiter i x) ≠ collatz (collatz (JnextC.jiter i x))
  exact even_branch_differs (JnextC.jiter i x) hev hpos

theorem odd_of_step_eq (i x : Nat)
    (heq : JnextC.jiter i x = citer (2 * i) x)
    (hnext : JnextC.jiter (i + 1) x = citer (2 * (i + 1)) x)
    (hpos : 2 <= JnextC.jiter i x) :
    JnextC.jiter i x % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one (JnextC.jiter i x) with hev | hod
  · exfalso
    exact step_ne_of_even i x heq.symm hev hpos hnext
  · exact hod


#print axioms CollatzBridgeNecessity.even_branch_differs
#print axioms CollatzBridgeNecessity.step_ne_of_even
/-- **`jnext` 严格递增**（`y >= 1`）：这是「两轨一旦分歧就不重合」的基础，
    因为 `jnext` 全程增，而 `collatz` 两步在偶处会减。 -/
theorem jnext_strict_mono (y : Nat) (hy : 1 <= y) : y < JosephusW.jnext y := by
  unfold JosephusW.jnext
  omega

end CollatzBridgeNecessity
#print axioms CollatzBridgeNecessity.odd_of_step_eq

#print axioms CollatzBridgeNecessity.jnext_strict_mono

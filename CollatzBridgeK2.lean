import JnextC
import CollatzIterate
import CollatzBridgeK1
import CollatzBridgeNecessity
import Mathlib.Tactic

/-!
# 桥的必要方向：k = 2 的完整刻画（x 奇情形）

`CollatzBridgeK1` 给出 `k = 1`：`jiter 1 x = citer 2 x` 且 `x > 0` 推出 `x % 2 = 1`。

本文件给出 `k = 2` 的两个方向：

```
x % 4 = 3               =>  jiter 2 x = citer 4 x      (充分)
jiter 2 x = citer 4 x   =>  x % 4 = 3   （x 奇时，必要）
```

两者都无范围限制、无 `decide`。合起来在 `x` 为奇时给出双向刻画。

正向用 `step_ne_of_even`：`x` 奇时 `jiter 1 x = jnext x = citer 2 x` 自动成立；
若 `jnext x` 为偶，该引理给出 `jiter 2 x != citer 4 x`，与假设矛盾，故 `jnext x` 奇，
而对奇的 `x` 有 `jnext x` 奇 <=> `x % 4 = 3`。

反向只用 `jnext_odd`：`x % 4 = 3` 使 `x` 与 `jnext x` 都为奇，
于是 `jnext` 两步都等于 `collatz` 两步。 -/

namespace CollatzBridgeK2

open CollatzIterate CollatzBridgeK1 CollatzBridgeNecessity

/-- `x` 奇时，`jnext x` 为奇恰好等价于 `x % 4 = 3`。 -/
theorem jnext_odd_iff_mod4 (x : Nat) (hx : x % 2 = 1) :
    JosephusW.jnext x % 2 = 1 <-> x % 4 = 3 := by
  unfold JosephusW.jnext
  omega

/-- **充分方向**：`x % 4 = 3` 时 `jnext` 两步恰是 `collatz` 四步。 -/
theorem two_step_suff (x : Nat) (hx : x % 4 = 3) : JnextC.jiter 2 x = citer 4 x := by
  have hodd : x % 2 = 1 := by omega
  have h1 : JosephusW.jnext x = citer 2 x := by
    rw [JnextC.jnext_odd x hodd]
    rfl
  have hy : JosephusW.jnext x % 2 = 1 := by
    unfold JosephusW.jnext
    omega
  show JosephusW.jnext (JosephusW.jnext x) = citer 4 x
  rw [JnextC.jnext_odd (JosephusW.jnext x) hy]
  rw [h1]
  rfl

/-- **必要方向（`x` 奇）**：两步重合推出 `x % 4 = 3`。 -/
theorem two_step_necessary_odd (x : Nat) (hx : 0 < x) (hodd : x % 2 = 1)
    (h : JnextC.jiter 2 x = citer 4 x) : x % 4 = 3 := by
  have h1 : JnextC.jiter 1 x = citer 2 x := by
    show JosephusW.jnext x = citer 2 x
    rw [JnextC.jnext_odd x hodd]
    rfl
  have hpos : 2 <= JnextC.jiter 1 x := by
    show 2 <= JosephusW.jnext x
    unfold JosephusW.jnext
    omega
  have hne : JnextC.jiter 1 x % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one (JnextC.jiter 1 x) with hev | hod
    · exfalso
      exact step_ne_of_even 1 x h1.symm hev hpos h
    · exact hod
  exact (jnext_odd_iff_mod4 x hodd).mp hne

/-- **双向刻画（`x` 奇）**：两轨两步重合与 `x % 4 = 3` 等价。 -/
theorem two_step_iff_odd (x : Nat) (hx : 0 < x) (hodd : x % 2 = 1) :
    (JnextC.jiter 2 x = citer 4 x) <-> x % 4 = 3 := by
  exact ⟨two_step_necessary_odd x hx hodd, two_step_suff x⟩

/-- 整除形式：`4` 整除 `x + 1`。 -/
theorem two_step_dvd_odd (x : Nat) (hx : 0 < x) (hodd : x % 2 = 1)
    (h : JnextC.jiter 2 x = citer 4 x) : 4 ∣ x + 1 := by
  have hm := two_step_necessary_odd x hx hodd h
  omega

end CollatzBridgeK2

#print axioms CollatzBridgeK2.jnext_odd_iff_mod4
#print axioms CollatzBridgeK2.two_step_suff
#print axioms CollatzBridgeK2.two_step_necessary_odd
#print axioms CollatzBridgeK2.two_step_iff_odd
#print axioms CollatzBridgeK2.two_step_dvd_odd
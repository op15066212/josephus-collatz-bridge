import JnextC
import CollatzIterate
import CollatzBridgeNecessity
import Mathlib.Tactic

/-!
# 桥的必要方向：k = 1 的完整证明

`CollatzBridgeCheck` 把必要方向在 `k <= 9, x <= 3000` 内做成了 `decide` 核验。
本文件给出 `k = 1` 的**完整证明**（无范围限制、无额外前提）：

```
jiter 1 x = citer 2 x   (x > 0)  =>  x % 2 = 1
```

证明只用 `even_branch_differs`：`x` 偶时 `jnext x = 3 * collatz x`，
而 `citer 2 x = collatz (collatz x)`，两者不等。

`x = 0` 是真反例（`jiter 1 0 = 0 = citer 2 0`，但 `0` 是偶数），所以 `x > 0` 不能去掉。 -/

namespace CollatzBridgeK1

open CollatzIterate CollatzBridgeNecessity

/-- **k = 1 的必要方向**：`jiter 1 x = citer 2 x` 且 `x > 0` 推出 `x` 为奇数。 -/
theorem one_step_necessary (x : Nat) (hx : 0 < x)
    (h : JnextC.jiter 1 x = citer 2 x) : x % 2 = 1 := by
  by_contra hodd
  have hev : x % 2 = 0 := by omega
  have hpos : 2 <= x := by omega
  have hj : JnextC.jiter 1 x = 3 * collatz x := JnextC.jnext_even x hev
  have hc : citer 2 x = collatz (collatz x) := rfl
  rw [hj, hc] at h
  exact even_branch_differs x hev hpos h

/-- 由 `one_step_necessary` 直接得 `2 | x + 1`。 -/
theorem one_step_dvd (x : Nat) (hx : 0 < x)
    (h : JnextC.jiter 1 x = citer 2 x) : 2 ∣ x + 1 := by
  have ho := one_step_necessary x hx h
  omega

end CollatzBridgeK1

#print axioms CollatzBridgeK1.one_step_necessary
#print axioms CollatzBridgeK1.one_step_dvd
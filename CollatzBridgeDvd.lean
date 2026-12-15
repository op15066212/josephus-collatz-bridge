import JnextC
import CollatzIterate
import CollatzBridgeSuff
import CollatzBridgeNecessity
import Mathlib.Tactic

/-!
# 桥的整除刻画：`2 ^ k | x + 1` 与「前 k 步全在奇数上」等价

`CollatzBridgeSuff` 证了充分方向：`2 ^ k | x + 1` 时 `jiter k x = citer (2k) x`。

本文件给出更基本的一层：`2 ^ k | x + 1` 完全等价于**前 k 步都落在奇数上**。

```
2 ^ k | x + 1   <=>   对所有 j < k，jiter j x 为奇
```

## 为什么这条比「两轨重合」更基本

`jnext` 在奇数上恰等于 `collatz` 两步，在偶数上等于 `3 * collatz` 一步。
所以「前 k 步全奇」正是「jnext 的 k 步 = collatz 的 2k 步」的充要条件，
而 `2 ^ k | x + 1` 是它的算术刻画。

## 反向为什么需要互素

`x = 2m - 1` 时 `jnext x = 3m - 1`，所以 `2 ^ (k-1) | jnext x + 1` 就是 `2 ^ (k-1) | 3m`。
因为 `3` 与 `2 ^ (k-1)` 互素，才能约掉 3 得到 `2 ^ (k-1) | m`，从而 `2 ^ k | 2m = x + 1`。

## 两个层次

单步：`2 ^ k | x + 1 <=> x 奇 且 2 ^ (k-1) | jnext x + 1`。
迭代：`2 ^ k | x + 1 <=> 前 k 步全奇`。
两者由 `step_iff` 与 `all_odd_iff` 分别给出。 -/

namespace CollatzBridgeDvd

open CollatzIterate CollatzBridgeSuff CollatzBridgeNecessity

/-- 奇数输入时 `jnext` 的闭式：`x = 2m - 1` 给 `jnext x = 3m - 1`。 -/
theorem jnext_odd_form (m : Nat) : JosephusW.jnext (2 * m - 1) = 3 * m - 1 := by
  unfold JosephusW.jnext
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · subst h0; simp
  · omega

/-- `3` 与任何 `2 ^ n` 互素。反向约 3 靠这一条。 -/
theorem three_coprime (n : Nat) : Nat.Coprime 3 (2 ^ n) := by
  have h : Nat.Coprime 3 2 := by decide
  exact h.pow_right n

/-- `2 ^ k = 2 ^ (k - 1) * 2`（`k >= 1`）。 -/
theorem pow_split (k : Nat) (hk : 1 <= k) : 2 ^ k = 2 ^ (k - 1) * 2 := by
  obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [hj, Nat.pow_succ]
  norm_num

/-- **正向降幂**：`2 ^ k | x + 1` 推出 `x` 为奇且 `2 ^ (k - 1) | jnext x + 1`。 -/
theorem fwd (k x : Nat) (hk : 1 <= k) (hdvd : 2 ^ k ∣ x + 1) :
    x % 2 = 1 ∧ 2 ^ (k - 1) ∣ JosephusW.jnext x + 1 := by
  rcases Nat.eq_or_lt_of_le hk with heq | hlt
  · subst heq
    refine ⟨odd_of_pow_dvd 1 x (by omega) (by simpa using hdvd), ?_⟩
    simp
  · obtain ⟨hd, _⟩ := step_preserves k x (by omega) hdvd
    exact ⟨odd_of_pow_dvd k x hk hdvd, hd⟩

/-- **反向升幂**：`x` 奇且 `2 ^ (k - 1) | jnext x + 1` 推出 `2 ^ k | x + 1`。 -/
theorem rev (k x : Nat) (hk : 1 <= k) (hx : 0 < x) (hodd : x % 2 = 1)
    (hdvd : 2 ^ (k - 1) ∣ JosephusW.jnext x + 1) : 2 ^ k ∣ x + 1 := by
  have hex : ∃ m, 1 <= m ∧ x = 2 * m - 1 := ⟨x / 2 + 1, by omega, by omega⟩
  obtain ⟨m, hmpos, hxform⟩ := hex
  have hone : 1 <= 3 * m := by omega
  have hstep : JosephusW.jnext x = 3 * m - 1 := by
    rw [hxform]
    exact jnext_odd_form m
  have h3m : 2 ^ (k - 1) ∣ 3 * m := by
    have hsub : 3 * m - 1 + 1 = 3 * m := Nat.sub_add_cancel hone
    rw [hstep] at hdvd
    rwa [hsub] at hdvd
  have hcop : Nat.Coprime (2 ^ (k - 1)) 3 := (three_coprime (k - 1)).symm
  have hmul : 2 ^ (k - 1) ∣ m * 3 := by rwa [Nat.mul_comm 3 m] at h3m
  have hm2 : 2 ^ (k - 1) ∣ m := hcop.dvd_of_dvd_mul_right hmul
  obtain ⟨t, ht⟩ := hm2
  refine ⟨t, ?_⟩
  rw [hxform, ht, pow_split k hk]
  have key : 2 * (2 ^ (k - 1) * t) - 1 + 1 = 2 * (2 ^ (k - 1) * t) := by omega
  rw [key]
  ring

/-- **单步等价**：`2 ^ k | x + 1` 与「`x` 奇且 `2 ^ (k-1) | jnext x + 1`」等价。 -/
theorem step_iff (k x : Nat) (hk : 1 <= k) (hx : 0 < x) :
    (2 ^ k ∣ x + 1) ↔ (x % 2 = 1 ∧ 2 ^ (k - 1) ∣ JosephusW.jnext x + 1) := by
  constructor
  · exact fwd k x hk
  · intro ⟨hodd, hd⟩
    exact rev k x hk hx hodd hd

end CollatzBridgeDvd

#print axioms CollatzBridgeDvd.fwd
#print axioms CollatzBridgeDvd.rev
#print axioms CollatzBridgeDvd.step_iff

/-! ## 迭代层次：前 k 步全奇 等价于 2^k 整除 x+1 -/

namespace CollatzBridgeDvd

theorem jiter_zero (x : Nat) : JnextC.jiter 0 x = x := rfl

theorem shift_all (n x : Nat) :
    (∀ j, j < n -> JnextC.jiter (j + 1) x % 2 = 1) ↔
    (∀ j, j < n -> JnextC.jiter j (JosephusW.jnext x) % 2 = 1) := by
  constructor <;> intro h j hj
  · rw [← CollatzBridgeSuff.jiter_shift j x]; exact h j hj
  · rw [CollatzBridgeSuff.jiter_shift j x]; exact h j hj

theorem jnext_pos (x : Nat) (hx : 0 < x) : 0 < JosephusW.jnext x := by
  unfold JosephusW.jnext; omega

theorem all_odd_iff : ∀ k x : Nat, 0 < x ->
    ((∀ j, j < k -> JnextC.jiter j x % 2 = 1) ↔ (2 ^ k ∣ x + 1)) := by
  intro k
  induction k with
  | zero =>
    intro x hx
    rw [Nat.pow_zero]
    constructor
    · intro _; exact Nat.one_dvd _
    · intro _ j hj; omega
  | succ n ih =>
    intro x hx
    have hsplit : (∀ j, j < n + 1 -> JnextC.jiter j x % 2 = 1) ↔
        (x % 2 = 1 ∧ (∀ j, j < n -> JnextC.jiter j (JosephusW.jnext x) % 2 = 1)) := by
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · have h0 := h 0 (by omega)
          rw [jiter_zero] at h0
          exact h0
        · exact (shift_all n x).mp (fun j hj => h (j + 1) (by omega))
      · intro ⟨h0, h⟩ j hj
        rcases Nat.eq_zero_or_pos j with hz | hpos
        · subst hz
          rw [jiter_zero]
          exact h0
        · obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
          subst hi
          exact (shift_all n x).mpr h i (by omega)
    rw [hsplit]
    rw [step_iff (n + 1) x (by omega) hx]
    rw [show n + 1 - 1 = n from by omega]
    exact and_congr Iff.rfl (ih (JosephusW.jnext x) (jnext_pos x hx))

end CollatzBridgeDvd

#print axioms CollatzBridgeDvd.all_odd_iff

/-! ## jnext 的增量与 jiter 的增长下界 -/

namespace CollatzBridgeDvd

theorem jnext_sub (x : Nat) : JosephusW.jnext x - x = (x + 1) / 2 := by
  unfold JosephusW.jnext
  omega

theorem jiter_ge (k x : Nat) (hx : 1 <= x) : x + k <= JnextC.jiter k x := by
  induction k with
  | zero => simp [JnextC.jiter]
  | succ n ih =>
    have h1 : JnextC.jiter (n + 1) x = JosephusW.jnext (JnextC.jiter n x) := rfl
    rw [h1]
    have hd : JosephusW.jnext (JnextC.jiter n x) - JnextC.jiter n x =
        (JnextC.jiter n x + 1) / 2 := jnext_sub _
    have hpos : 1 <= (JnextC.jiter n x + 1) / 2 := by omega
    omega

end CollatzBridgeDvd

#print axioms CollatzBridgeDvd.jnext_sub
#print axioms CollatzBridgeDvd.jiter_ge

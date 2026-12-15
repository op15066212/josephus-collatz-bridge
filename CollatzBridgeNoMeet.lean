import JnextC
import CollatzIterate
import CollatzBridgeSuff
import CollatzBridgeDvd
import CycleMinimal
import CollatzShortcut
import Mathlib.Tactic

/-!
# 两轨永不重合：一个可证的不变量

`jnext` 严格增，而 `collatz` 两步在偶处会大幅下降。把这个不对称量出来，就得到：

```
jiter t (3 * m)  >=  citer (2 * t) m + 2      (m >= 1)
```

左边每步至少加 (`a + 1) / 2`，右边两步最多加 `3 * b / 2 + 1`。
只要左边领先 2，右边就永远追不上。

## 这是拿来干什么的

`x = 2m` 时，约瑟夫迭代一步到 `3m`，考拉兹迭代一步到 `m`。
比较 `k` 步与 `2k` 步的终点因此涉及从 `m` 出发的奇数次考拉兹迭代。
模 3 的限制补上这一情形，并给出两轨终点重合的充要条件。

## 边界

`m = 0` 时不等式不成立（`3 * 0 = 0`，右边 `0 + 2`）。所以 `m >= 1` 不能去掉。
`t = 0` 时左右各是 `3m` 与 `m + 2`，`m = 1` 时是 `3 >= 3`，成立但不严格。 -/

namespace CollatzBridgeNoMeet

open CollatzIterate CollatzBridgeSuff CollatzBridgeDvd

/-! ## 上界：`collatz` 两步不超过 `3b/2 + 1` -/

/-- `collatz` 两步的上界。这是「右边追不上」的那一半。 -/
theorem cit2_le (b : Nat) : collatz (collatz b) <= 3 * b / 2 + 1 := by
  rcases Nat.mod_two_eq_zero_or_one b with hev | hod
  · rw [collatz_even hev]
    rcases Nat.mod_two_eq_zero_or_one (b / 2) with h2 | h2
    · rw [collatz_even h2]; omega
    · rw [collatz_odd h2]; omega
  · rw [collatz_odd hod]
    have he : (3 * b + 1) % 2 = 0 := by omega
    rw [collatz_even he]; omega

/-! ## 单步：领先 2 就永久领先 -/

/-- 若右边落后至少 2，走一步后仍然严格落后。 -/
theorem step_gt2 (a b : Nat) (h : b + 2 <= a) :
    collatz (collatz b) + 2 <= JosephusW.jnext a := by
  have h1 := cit2_le b
  unfold JosephusW.jnext
  omega

/-! ## 主不变量 -/

/-- **两轨永不重合的不变量**：从 `3m` 与 `m` 出发，`t` 步后左边仍领先至少 2。 -/
theorem inv (t m : Nat) (hm : 1 <= m) :
    citer (2 * t) m + 2 <= JnextC.jiter t (3 * m) := by
  induction t with
  | zero =>
    simp only [JnextC.jiter, citer]
    show m + 2 <= 3 * m
    omega
  | succ n ih =>
    have h2 : citer (2 * (n + 1)) m = collatz (collatz (citer (2 * n) m)) := by
      rw [show 2 * (n + 1) = 2 * n + 2 from by omega]
      rw [cadd (2 * n) 2]
      show citer (2 * n) (citer 2 m) = collatz (collatz (citer (2 * n) m))
      rw [show citer (2 * n) (citer 2 m) = citer 2 (citer (2 * n) m) from by
        rw [<- cadd 2 (2 * n) m, <- cadd (2 * n) 2 m]; congr 1; omega]
      rfl
    have h1 : JnextC.jiter (n + 1) (3 * m) = JosephusW.jnext (JnextC.jiter n (3 * m)) := rfl
    rw [h2, h1]
    exact step_gt2 (JnextC.jiter n (3 * m)) (citer (2 * n) m) ih

/-- 直接推论：从 `3m` 与 `m` 出发，两轨永不相等。 -/
theorem never_eq (t m : Nat) (hm : 1 <= m) :
    JnextC.jiter t (3 * m) ≠ citer (2 * t) m := by
  have h := inv t m hm
  omega

/-! ## 偶数起点与奇数次考拉兹迭代 -/

/-- 从 `2m` 出发，第一次考拉兹迭代得到 `m`。 -/
theorem odd_half (m : Nat) (hm : m % 2 = 1) : collatz (2 * m) = m := by
  have h : (2 * m) % 2 = 0 := by omega
  rw [collatz_even h]
  exact Nat.mul_div_cancel_left m (by decide)

/-- 从 3 的倍数出发，约瑟夫迭代的值模 3 始终不等于 1。 -/
theorem jiter_three_mul_mod_three_ne_one (t m : Nat) :
    JnextC.jiter t (3 * m) % 3 ≠ 1 := by
  cases t with
  | zero =>
    change (3 * m) % 3 ≠ 1
    omega
  | succ t =>
    change JosephusW.jnext (JnextC.jiter t (3 * m)) % 3 ≠ 1
    unfold JosephusW.jnext
    omega

/-- 奇数步的比较。考拉兹的末步为除以 2 时用下界，为乘 3 加 1 时用模 3。 -/
theorem never_eq_odd_steps (t m : Nat) (hm : 1 ≤ m) :
    JnextC.jiter t (3 * m) ≠ citer (2 * t + 1) m := by
  change JnextC.jiter t (3 * m) ≠ collatz (citer (2 * t) m)
  rcases Nat.mod_two_eq_zero_or_one (citer (2 * t) m) with he | ho
  · rw [collatz_even he]
    have h := inv t m hm
    omega
  · rw [collatz_odd ho]
    intro heq
    apply jiter_three_mul_mod_three_ne_one t m
    rw [heq]
    omega

/-- 正偶数起点的两轨在任意正步数的对应终点都不同。 -/
theorem even_start_ne (t m : Nat) (hm : 1 ≤ m) :
    JnextC.jiter (t + 1) (2 * m) ≠ citer (2 * (t + 1)) (2 * m) := by
  have he : (2 * m) % 2 = 0 := by omega
  have hc : collatz (2 * m) = m := by rw [collatz_even he]; omega
  rw [jiter_shift, JnextC.jnext_even _ he, hc,
    show 2 * (t + 1) = (2 * t + 1) + 1 by omega, cadd (2 * t + 1) 1]
  change JnextC.jiter t (3 * m) ≠ citer (2 * t + 1) (collatz (2 * m))
  rw [hc]
  exact never_eq_odd_steps t m hm

/-- 用奇偶性逐次消去 3，不用互素的经典引理。 -/
private theorem pow_two_dvd_of_dvd_three_mul (n m : Nat) (h : 2 ^ n ∣ 3 * m) : 2 ^ n ∣ m := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    obtain ⟨q, hq⟩ := h
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, Nat.mul_assoc] at hq
    have hm : m = 2 * (m / 2) := by omega
    have hh : 2 ^ n ∣ 3 * (m / 2) := ⟨q, by omega⟩
    obtain ⟨u, hu⟩ := ih (m / 2) hh
    refine ⟨u, ?_⟩
    calc
      m = 2 * (m / 2) := hm
      _ = 2 * (2 ^ n * u) := congrArg (2 * ·) hu
      _ = 2 ^ (n + 1) * u := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, Nat.mul_assoc]

/-- 由后继的整除见证构造奇起点的整除见证。 -/
private theorem odd_lift_dvd (n x : Nat) (ho : x % 2 = 1)
    (hd : 2 ^ n ∣ JosephusW.jnext x + 1) : 2 ^ (n + 1) ∣ x + 1 := by
  let m := x / 2 + 1
  have hx : x + 1 = 2 * m := by dsimp [m]; omega
  have hj : JosephusW.jnext x + 1 = 3 * m := by
    unfold JosephusW.jnext
    dsimp [m]
    omega
  rw [hj] at hd
  obtain ⟨u, hu⟩ := pow_two_dvd_of_dvd_three_mul n m hd
  refine ⟨u, ?_⟩
  rw [hx, hu, Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, Nat.mul_assoc]

/-- 正整数起点的桥接充要条件。 -/
theorem bridge_iff (k x : Nat) (hx : 0 < x) :
    JnextC.jiter k x = citer (2 * k) x ↔ 2 ^ k ∣ x + 1 := by
  refine ⟨?_, JnextC.jiter_eq_citer_two_mul_of_dvd k x⟩
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    intro heq
    rcases Nat.mod_two_eq_zero_or_one x with he | ho
    · have hshape : x = 2 * (x / 2) := by omega
      have hm : 1 ≤ x / 2 := by omega
      rw [hshape] at heq
      exact (even_start_ne k (x / 2) hm heq).elim
    · have hy : 0 < JosephusW.jnext x := by
        unfold JosephusW.jnext
        omega
      have hstep : citer 2 x = JosephusW.jnext x := (JnextC.jnext_odd x ho).symm
      rw [jiter_shift, show 2 * (k + 1) = 2 * k + 2 by omega,
        cadd (2 * k) 2, hstep] at heq
      exact odd_lift_dvd k x ho (ih _ hy heq)


/-- 两轨重合的正步数内，考拉兹对应终点严格高于正起点。 -/
theorem lt_of_bridge_eq (k x : Nat) (hk : 0 < k) (hx : 0 < x)
    (heq : JnextC.jiter k x = citer (2 * k) x) : x < citer (2 * k) x := by
  have h := CollatzBridgeDvd.jiter_ge k x hx
  rw [heq] at h
  omega


/-- 在完整的奇偶配对前缀中，每个普通考拉兹状态都不低于起点。 -/
theorem prefix_ge (k x t : Nat) (hx : 0 < x) (hd : 2 ^ k ∣ x + 1)
    (ht : t ≤ 2 * k) : x ≤ citer t x := by
  let i := t / 2
  have hik : i ≤ k := by dsimp [i]; omega
  have hdi : 2 ^ i ∣ x + 1 := dvd_trans (Nat.pow_dvd_pow 2 hik) hd
  have heq := JnextC.jiter_eq_citer_two_mul_of_dvd i x hdi
  have hge := CollatzBridgeDvd.jiter_ge i x hx
  rcases Nat.mod_two_eq_zero_or_one t with he | ho
  · rw [show t = 2 * i by dsimp [i]; omega, ← heq]
    omega
  · have hik' : i < k := by dsimp [i]; omega
    have hodd := (JnextC.jiter_odd_prefix_iff k x).2 hd i hik'
    rw [heq] at hodd hge
    rw [show t = 2 * i + 1 by dsimp [i]; omega]
    change x ≤ collatz (citer (2 * i) x)
    rw [collatz_odd hodd]
    omega

/-- 下降可从共享前缀末端继续寻找，但阈值仍为原起点。 -/
theorem descent_iff_from_end_of_prefix (k x : Nat) (hx : 0 < x)
    (hd : 2 ^ k ∣ x + 1) :
    (∃ t, citer t x < x) ↔ (∃ s, citer (s + 1) (JnextC.jiter k x) < x) := by
  have h := JnextC.jiter_eq_citer_two_mul_of_dvd k x hd
  constructor
  · rintro ⟨t, ht⟩
    have hk : 2 * k < t := by
      by_contra hn
      exact (Nat.not_lt_of_ge (prefix_ge k x t hx hd (by omega))) ht
    refine ⟨t - (2 * k + 1), ?_⟩
    rw [h, ← cadd, show t - (2 * k + 1) + 1 + 2 * k = t by omega]
    exact ht
  · rintro ⟨s, hs⟩
    exact ⟨s + 1 + 2 * k, by rwa [cadd, ← h]⟩

/-- 第一个偶状态后走一步，把剩余的下降问题移到减半后的状态。 -/
theorem descent_iff_from_split (k x : Nat) (hx : 0 < x) (hd : 2 ^ k ∣ x + 1)
    (he : JnextC.jiter k x % 2 = 0) :
    (∃ t, citer t x < x) ↔ (∃ s, citer s (JnextC.jiter k x / 2) < x) := by
  rw [descent_iff_from_end_of_prefix k x hx hd]
  constructor <;> rintro ⟨s, hs⟩ <;> refine ⟨s, ?_⟩
  · rw [cadd s 1] at hs
    change citer s (collatz (JnextC.jiter k x)) < x at hs
    rwa [collatz_even he] at hs
  · rw [cadd s 1]
    change citer s (collatz (JnextC.jiter k x)) < x
    rwa [collatz_even he]

/-- 分岔后的逐点下降条件与考拉兹猜想等价，下降阈值仍是原起点。 -/
theorem reaches_one_iff_split_descent :
    (∀ x : Nat, 0 < x → ∃ t, citer t x = 1) ↔
    (∀ x : Nat, 1 < x → ∀ k : Nat, 2 ^ k ∣ x + 1 → JnextC.jiter k x % 2 = 0 →
      ∃ s, citer s (JnextC.jiter k x / 2) < x) := by
  constructor
  · intro h x hx k hd he
    obtain ⟨t, ht⟩ := h x (by omega)
    exact (descent_iff_from_split k x (by omega) hd he).mp ⟨t, by omega⟩
  · intro h x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro hx
      by_cases hx1 : x = 1
      · exact ⟨0, hx1⟩
      · obtain ⟨k, hd, _, _, he, _, _, _⟩ := CollatzShortcut.exists_first_orbit_split hx
        obtain ⟨t, ht⟩ := (descent_iff_from_split k x hx hd he).mpr (h x (by omega) k hd he)
        obtain ⟨s, hs⟩ := ih (citer t x) ht (CycleMinimal.citer_pos x hx t)
        exact ⟨s + t, (cadd s t x).trans hs⟩

private theorem ge_of_pow_mul_le (t x y : Nat) (h : 2 ^ t * x ≤ y) :
    x ≤ citer t y := by
  induction t generalizing x with
  | zero => simpa [citer] using h
  | succ t ih =>
    rw [pow_succ, show 2 ^ t * 2 * x = 2 ^ t * (2 * x) by ac_rfl] at h
    have h₂ := ih (2 * x) h
    change x ≤ collatz (citer t y)
    rcases Nat.mod_two_eq_zero_or_one (citer t y) with he | ho
    · rw [collatz_even he]; omega
    · rw [collatz_odd ho]; omega

/-- 分岔后的降落时间也没有对所有起点通用的有限上界。 -/
theorem no_uniform_split_descent (B : Nat) :
    ∃ x k : Nat, 1 < x ∧ (2 ^ k ∣ x + 1) ∧ JnextC.jiter k x % 2 = 0 ∧
      ∀ s ≤ B, x ≤ citer s (JnextC.jiter k x / 2) := by
  let m := B + 1
  let k := 2 * m
  let x := 2 ^ k - 1
  have hk : 2 ≤ k := by dsimp [k, m]; omega
  have hp : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hk
  have hx : 1 < x := by dsimp [x]; omega
  have hd : 2 ^ k ∣ x + 1 := by rw [show x + 1 = 2 ^ k by dsimp [x]; omega]
  have he := odd_prefix_exit k 1 (by decide)
  simp only [Nat.mul_one] at he
  have hj : JnextC.jiter k x = 3 ^ k - 1 :=
    (JnextC.jiter_eq_citer_two_mul_of_dvd k x hd).trans he.1
  refine ⟨x, k, hx, hd, ?_, ?_⟩
  · rw [JnextC.jiter_eq_citer_two_mul_of_dvd k x hd]; exact he.2.1
  · intro s hs
    have hpow : 2 ^ (B + 1 + k) ≤ 3 ^ k := by
      change 2 ^ (m + 2 * m) ≤ 3 ^ (2 * m)
      rw [show m + 2 * m = 3 * m by omega, pow_mul, pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    rw [show B + 1 + k = B + k + 1 by omega, pow_succ, pow_add] at hpow
    have hB : 2 ^ B * x ≤ (3 ^ k - 1) / 2 := by
      have hbpos : 0 < 2 ^ B := Nat.pow_pos (by decide)
      have heq : 2 ^ B * x + 2 ^ B = 2 ^ B * 2 ^ k := by
        rw [← Nat.mul_succ]
        change 2 ^ B * (x + 1) = 2 ^ B * 2 ^ k
        rw [show x + 1 = 2 ^ k by dsimp [x]; omega]
      omega
    rw [hj]
    exact ge_of_pow_mul_le s x _ ((Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hs)).trans hB)

private theorem exists_lift_power (B : Nat) : ∃ t, 2 ^ B ∣ 9 * t + 5 := by
  induction B with
  | zero => exact ⟨0, by simp⟩
  | succ B ih =>
    obtain ⟨t, u, hu⟩ := ih
    refine ⟨64 * t + 35, 32 * u, ?_⟩
    calc
      9 * (64 * t + 35) + 5 = 64 * (9 * t + 5) := by omega
      _ = 2 ^ (B + 1) * (32 * u) := by rw [hu, pow_succ]; ring

/-- 即使首次分岔固定在两个共同约瑟夫步之后，也无法统一限定下降步数。 -/
theorem no_uniform_split_descent_at_two (B : Nat) :
    ∃ x : Nat, 1 < x ∧ (4 ∣ x + 1) ∧ JnextC.jiter 2 x % 2 = 0 ∧
      ∀ s ≤ B, x ≤ citer s (JnextC.jiter 2 x / 2) := by
  obtain ⟨t, ht⟩ := exists_lift_power B
  let x := 8 * t + 3
  have hx : 1 < x := by dsimp [x]; omega
  have hd : 4 ∣ x + 1 := ⟨2 * t + 1, by dsimp [x]; omega⟩
  have hj : JnextC.jiter 2 x = 18 * t + 8 := by
    change JosephusW.jnext (JosephusW.jnext x) = _
    have hx' : JosephusW.jnext x = 12 * t + 5 := by
      unfold JosephusW.jnext
      dsimp [x]
      omega
    rw [hx']
    unfold JosephusW.jnext
    omega
  have hy : JnextC.jiter 2 x / 2 = 9 * t + 4 := by rw [hj]; omega
  refine ⟨x, hx, hd, by rw [hj]; omega, ?_⟩
  intro s hs
  rw [hy]
  have ht' : 2 ^ B ∣ (9 * t + 4) + 1 := ht
  have hge := prefix_ge B (9 * t + 4) s (by omega) ht' (by omega)
  exact (show x ≤ 9 * t + 4 by dsimp [x]; omega).trans hge

private theorem odd_multiplier_lift (a : Nat) (ha : a % 2 = 1) (b : Nat) :
    ∃ q, q % 2 = 1 ∧ 2 ^ (b + 1) ∣ a * q + 1 := by
  induction b with
  | zero =>
      refine ⟨1, by decide, ?_⟩
      rw [Nat.dvd_iff_mod_eq_zero]
      omega
  | succ b ih =>
      obtain ⟨q, hq, hd⟩ := ih
      obtain ⟨u, hu⟩ := hd
      have hpoweven : 2 ^ (b + 1) % 2 = 0 := by rw [pow_succ]; simp
      by_cases he : u % 2 = 0
      · refine ⟨q, hq, u / 2, ?_⟩
        have hquot : 2 * (u / 2) = u := by omega
        calc
          a * q + 1 = 2 ^ (b + 1) * u := hu
          _ = 2 ^ (b + 1) * (2 * (u / 2)) := by rw [hquot]
          _ = 2 ^ (b + 2) * (u / 2) := by rw [pow_succ]; ring
      · refine ⟨q + 2 ^ (b + 1), ?_, (u + a) / 2, ?_⟩
        · have hpowpos : 0 < 2 ^ (b + 1) := by positivity
          omega
        · have hquot : 2 * ((u + a) / 2) = u + a := by omega
          calc
            a * (q + 2 ^ (b + 1)) + 1 = (a * q + 1) + 2 ^ (b + 1) * a := by ring
            _ = 2 ^ (b + 1) * u + 2 ^ (b + 1) * a := by rw [hu]
            _ = 2 ^ (b + 1) * (u + a) := by ring
            _ = 2 ^ (b + 2) * ((u + a) / 2) := by
              rw [pow_succ]
              calc
                2 ^ (b + 1) * (u + a) = 2 ^ (b + 1) * (2 * ((u + a) / 2)) := by rw [hquot]
                _ = 2 ^ (b + 1) * 2 * ((u + a) / 2) := by ring
                _ = 2 ^ (b + 2) * ((u + a) / 2) := by ring
/-- 从任意固定的第 k ≥ 2 个配对步分岔，仍没有统一的下降时限。 -/
theorem no_uniform_split_descent_at (k B : Nat) (hk : 2 ≤ k) :
    ∃ x : Nat, 1 < x ∧ (2 ^ k ∣ x + 1) ∧ JnextC.jiter k x % 2 = 0 ∧
      ∀ s ≤ B, x ≤ citer s (JnextC.jiter k x / 2) := by
  have ha : ∀ i : Nat, (3 ^ i : Nat) % 2 = 1 := by
    intro i
    induction i with
    | zero => decide
    | succ i ih => rw [pow_succ, Nat.mul_mod, ih]
  obtain ⟨q, hq, hdq⟩ := odd_multiplier_lift (3 ^ k) (ha k) B
  let z := 3 ^ k * q
  have hzodd : z % 2 = 1 := by dsimp [z]; rw [Nat.mul_mod, ha k, hq]
  let x := 2 ^ k * q - 1
  have hp : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hk
  have hqpos : 1 ≤ q := by omega
  have hprod : 4 ≤ 2 ^ k * q := hp.trans (Nat.le_mul_of_pos_right _ hqpos)
  have hx : 1 < x := by dsimp [x]; omega
  have hd : 2 ^ k ∣ x + 1 := ⟨q, by dsimp [x]; omega⟩
  have hbridge := JnextC.jiter_eq_citer_two_mul_of_dvd k x hd
  have he := CollatzIterate.odd_prefix_exit k q hq
  have hj : JnextC.jiter k x = 3 ^ k * q - 1 := hbridge.trans he.1
  let y := JnextC.jiter k x / 2
  have hy : x ≤ y := by
    dsimp [y]
    rw [hj, ← he.2.2]
    exact CollatzIterate.odd_prefix_first_even_step_no_descent k q hk hq
  have hyd : 2 ^ B ∣ y + 1 := by
    obtain ⟨v, hv⟩ := hdq
    refine ⟨v, ?_⟩
    have hyval : y = (z - 1) / 2 := by dsimp [y, z]; rw [hj]
    have hhalf : 2 * ((z - 1) / 2) = z - 1 := by omega
    have htwice : 2 * (2 ^ B * v) = z + 1 := by
      calc
        2 * (2 ^ B * v) = 2 ^ (B + 1) * v := by rw [pow_succ]; ring
        _ = z + 1 := hv.symm
    have hquot : 2 * (((z - 1) / 2) + 1) = z + 1 := by omega
    rw [hyval]
    omega
  refine ⟨x, hx, hd, ?_, ?_⟩
  · rw [hj, ← he.1]
    exact he.2.1
  · intro s hs
    exact hy.trans (prefix_ge B y s (by omega) hyd (by omega))


/-- 已有严格下降证明的起点可从分岔归约的待证范围中剔除。 -/
theorem reaches_one_iff_split_descent_of_cover (P : Nat → Prop)
    (cover : ∀ x, 1 < x → ¬ P x → ∃ t, citer t x < x) :
    (∀ x : Nat, 0 < x → ∃ t, citer t x = 1) ↔
    (∀ x : Nat, 1 < x → P x → ∀ k : Nat, 2 ^ k ∣ x + 1 →
      JnextC.jiter k x % 2 = 0 → ∃ s, citer s (JnextC.jiter k x / 2) < x) := by
  rw [reaches_one_iff_split_descent]
  constructor
  · intro h x hx _ k hd he
    exact h x hx k hd he
  · intro h x hx k hd he
    by_cases hp : P x
    · exact h x hx hp k hd he
    · exact (descent_iff_from_split k x (by omega) hd he).mp (cover x hx hp)

/-- 余数类检查成功时已有严格下降见证；分岔证明只需覆盖检查未成功的余数类。 -/
theorem reaches_one_iff_split_descent_unchecked (m fuel : Nat) :
    (∀ x : Nat, 0 < x → ∃ t, citer t x = 1) ↔
    (∀ x : Nat, 1 < x → wordCheck m (x % m) fuel = false → ∀ k : Nat,
      2 ^ k ∣ x + 1 → JnextC.jiter k x % 2 = 0 →
      ∃ s, citer s (JnextC.jiter k x / 2) < x) := by
  apply reaches_one_iff_split_descent_of_cover
  intro x _ hx
  have hc : wordCheck m (x % m) fuel = true := by
    cases h : wordCheck m (x % m) fuel <;> simp_all
  exact wordCheck_descent m (x % m) fuel hc x rfl

/-- 固定模数的最后一个余数类没有统一的下降时限。 -/
theorem no_uniform_descent_last_residue (m B : Nat) (hm : 0 < m) :
    ∃ x : Nat, 1 < x ∧ x % m = m - 1 ∧ ∀ s ≤ B, x ≤ citer s x := by
  let q := 2 ^ (B + 2) - 1
  let x := m * q + (m - 1)
  have hpow : 4 ≤ (2 : Nat) ^ (B + 2) :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : 2 ≤ B + 2)
  have hq : 3 ≤ q := by dsimp [q]; omega
  have hmq : q ≤ m * q := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right q (show 1 ≤ m by omega)
  have hx : 1 < x := by dsimp [x]; omega
  have hxval : x + 1 = m * 2 ^ (B + 2) := by
    have hh : q + 1 = 2 ^ (B + 2) := by dsimp [q]; omega
    calc
      x + 1 = m * q + m := by dsimp [x]; omega
      _ = m * (q + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = m * 2 ^ (B + 2) := by rw [hh]
  have hd : 2 ^ (B + 2) ∣ x + 1 := ⟨m, by rw [hxval, Nat.mul_comm]⟩
  have hr : x % m = m - 1 := by
    dsimp [x]
    rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
  exact ⟨x, hx, hr, fun s hs => prefix_ge (B + 2) x s (by omega) hd (by omega)⟩

/-- The entire last dyadic class stays above or at its start through time 2K. -/
theorem last_dyadic_prefix (K x t : Nat) (hx : 0 < x)
    (hr : x % 2 ^ K = 2 ^ K - 1) (ht : t ≤ 2 * K) : x ≤ citer t x := by
  apply prefix_ge K x t hx _ ht
  have hm : 0 < 2 ^ K := Nat.pow_pos (by decide)
  have he := Nat.div_add_mod x (2 ^ K)
  refine ⟨x / 2 ^ K + 1, ?_⟩
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Even doubling the time allowance cannot make the finite cover exhaustive. -/
theorem no_finite_dyadic_cover (K : Nat) (hK : 2 ≤ K) :
    ¬ (∀ r, 1 < r → r < 2 ^ K → ∃ t, t ≤ 2 * K ∧ citer t r < r) := by
  intro H
  have hm : 4 ≤ (2 : Nat) ^ K := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hK
  have hr : 2 ^ K - 1 < 2 ^ K := by omega
  obtain ⟨t, ht, hd⟩ := H (2 ^ K - 1) (by omega) hr
  exact (Nat.not_lt_of_ge (last_dyadic_prefix K (2 ^ K - 1) t (by omega)
    (Nat.mod_eq_of_lt hr) ht)) hd

#print axioms last_dyadic_prefix
#print axioms no_finite_dyadic_cover

/-- 最后一个余数类不可能有统一的下降证书。 -/
theorem wordCheck_last_residue_false (m fuel : Nat) (hm : 0 < m) :
    wordCheck m (m - 1) fuel = false := by
  cases hc : affineDescentCheck m (m - 1) fuel 0 m (m - 1) with
  | none => simp [wordCheck, hc]
  | some j =>
      obtain ⟨x, _, hr, hn⟩ := no_uniform_descent_last_residue m j hm
      have hd := citer_word_class_lt m (m - 1) fuel j hc (x / m)
      have hx := Nat.div_add_mod x m
      rw [hr] at hx
      rw [hx] at hd
      exact False.elim (Nat.not_lt_of_ge (hn j (Nat.le_refl j)) hd)

/-- 模 3 余 2 的起点可由更小的正整数在两步内到达。 -/
theorem smaller_predecessor_mod_three (x : Nat) (hr : x % 3 = 2) :
    ∃ y : Nat, 0 < y ∧ y < x ∧ citer 2 y = x := by
  let y := 2 * (x / 3) + 1
  have hy : y % 2 = 1 := by dsimp [y]; omega
  have he : (3 * y + 1) % 2 = 0 := by dsimp [y]; omega
  refine ⟨y, by dsimp [y]; omega, by dsimp [y]; omega, ?_⟩
  change collatz (collatz y) = x
  rw [collatz_odd hy, collatz_even he]
  dsimp [y]
  omega

/-- 在强归纳中，由更小的正整数到达可替代从当前起点出发的下降见证。 -/
theorem reaches_one_iff_split_descent_unchecked_mod_three (m fuel : Nat) :
    (∀ x : Nat, 0 < x → ∃ t, citer t x = 1) ↔
    (∀ x : Nat, 1 < x → x % 3 ≠ 2 → wordCheck m (x % m) fuel = false → ∀ k : Nat,
      2 ^ k ∣ x + 1 → JnextC.jiter k x % 2 = 0 →
      ∃ s, citer s (JnextC.jiter k x / 2) < x) := by
  constructor
  · intro h x hx _ hcheck k hd he
    exact (reaches_one_iff_split_descent_unchecked m fuel).mp h x hx hcheck k hd he
  · intro h x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro hx
      by_cases hx1 : x = 1
      · exact ⟨0, hx1⟩
      by_cases hr : x % 3 = 2
      · obtain ⟨y, hy, hyx, hyiter⟩ := smaller_predecessor_mod_three x hr
        obtain ⟨t, ht⟩ := ih y hyx hy
        have hcycle : citer 3 1 = 1 := by decide
        have hyend : citer (3 + t) y = 1 := (CollatzBridgeSuff.cadd 3 t y).trans (ht ▸ hcycle)
        refine ⟨t + 1, ?_⟩
        rw [← hyiter, ← CollatzBridgeSuff.cadd, show t + 1 + 2 = 3 + t by omega]
        exact hyend
      · have hdesc : ∃ t, citer t x < x := by
          cases hc : wordCheck m (x % m) fuel with
          | true => exact wordCheck_descent m (x % m) fuel hc x rfl
          | false =>
            obtain ⟨k, hd, _, _, he, _, _, _⟩ := CollatzShortcut.exists_first_orbit_split hx
            exact (descent_iff_from_split k x hx hd he).mpr (h x (by omega) hr hc k hd he)
        obtain ⟨t, ht⟩ := hdesc
        obtain ⟨s, hs⟩ := ih (citer t x) ht (CycleMinimal.citer_pos x hx t)
        exact ⟨s + t, (CollatzBridgeSuff.cadd s t x).trans hs⟩

/-- 模 9 余 4 的起点可由更小的正整数在五步内到达。 -/
theorem smaller_predecessor_mod_nine (x : Nat) (hr : x % 9 = 4) :
    ∃ y : Nat, 0 < y ∧ y < x ∧ citer 5 y = x := by
  let t := x / 9
  have hx : x = 9 * t + 4 := by dsimp [t]; omega
  have h₀ : (8 * t + 3) % 2 = 1 := by omega
  have h₁ : (3 * (8 * t + 3) + 1) % 2 = 0 := by omega
  have hf : (3 * (8 * t + 3) + 1) / 2 = 12 * t + 5 := by omega
  have h₂ : (12 * t + 5) % 2 = 1 := by omega
  have h₃ : (3 * (12 * t + 5) + 1) % 2 = 0 := by omega
  have hg : (3 * (12 * t + 5) + 1) / 2 = 2 * x := by omega
  have h₄ : (2 * x) % 2 = 0 := by omega
  refine ⟨8 * t + 3, by omega, by omega, ?_⟩
  change collatz (collatz (collatz (collatz (collatz (8 * t + 3))))) = x
  rw [collatz_odd h₀, collatz_even h₁, hf, collatz_odd h₂, collatz_even h₃, hg, collatz_even h₄]
  omega

/-- 排除可由更小起点到达的两类数，以及已有下降证书的余数类。 -/
theorem reaches_one_iff_split_descent_unchecked_mod_nine (m fuel : Nat) :
    (∀ x : Nat, 0 < x → ∃ t, citer t x = 1) ↔
    (∀ x : Nat, 1 < x → x % 3 ≠ 2 → x % 9 ≠ 4 →
      wordCheck m (x % m) fuel = false → ∀ k : Nat,
      2 ^ k ∣ x + 1 → JnextC.jiter k x % 2 = 0 →
      ∃ s, citer s (JnextC.jiter k x / 2) < x) := by
  constructor
  · intro h x hx h3 _ hc k hd he
    exact (reaches_one_iff_split_descent_unchecked_mod_three m fuel).mp h x hx h3 hc k hd he
  · intro h x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro hx
      by_cases h1 : x = 1
      · exact ⟨0, h1⟩
      have fromSmaller (y d e : Nat) (hy : 0 < y) (hlt : y < x) (hxy : citer d y = x)
          (hloop : citer (e + d) 1 = 1) : ∃ s, citer s x = 1 := by
        obtain ⟨s, hs⟩ := ih y hlt hy
        refine ⟨s + e, ?_⟩
        rw [← hxy, ← cadd, show s + e + d = (e + d) + s by omega, cadd, hs, hloop]
      by_cases h3 : x % 3 = 2
      · obtain ⟨y, hy, hlt, hxy⟩ := smaller_predecessor_mod_three x h3
        exact fromSmaller y 2 1 hy hlt hxy (by decide)
      by_cases h9 : x % 9 = 4
      · obtain ⟨y, hy, hlt, hxy⟩ := smaller_predecessor_mod_nine x h9
        exact fromSmaller y 5 1 hy hlt hxy (by decide)
      have hdesc : ∃ t, citer t x < x := by
        cases hc : wordCheck m (x % m) fuel with
        | true => exact wordCheck_descent m (x % m) fuel hc x rfl
        | false =>
          obtain ⟨k, hd, _, _, he, _, _, _⟩ := CollatzShortcut.exists_first_orbit_split hx
          exact (descent_iff_from_split k x hx hd he).mpr (h x (by omega) h3 h9 hc k hd he)
      obtain ⟨t, ht⟩ := hdesc
      obtain ⟨s, hs⟩ := ih (citer t x) ht (CycleMinimal.citer_pos x hx t)
      exact ⟨s + t, (cadd s t x).trans hs⟩

/-- 已到达 1 的轨道，可以在任意给定时刻之后再次到达 1。 -/
theorem reaches_one_after_bound (y t B : Nat) (ht : citer t y = 1) :
    ∃ u, B ≤ u ∧ citer u y = 1 := by
  have hperiod : ∀ b : Nat, citer (3 * b) 1 = 1 := by
    intro b
    induction b with
    | zero => rfl
    | succ b ih =>
      rw [show 3 * (b + 1) = 3 + 3 * b by omega, cadd, ih]
      decide
  exact ⟨3 * B + t, by omega, (cadd (3 * B) t y).trans (ht ▸ hperiod B)⟩

/-- 共同后继传递到达 1 的见证，不要求两条轨道同时到达共同后继。 -/
theorem reaches_one_of_common_iterate (x y a b : Nat) (h : citer a x = citer b y)
    (hy : ∃ t, citer t y = 1) : ∃ t, citer t x = 1 := by
  obtain ⟨t, ht⟩ := hy
  obtain ⟨u, hbu, hu⟩ := reaches_one_after_bound y t b ht
  refine ⟨u - b + a, ?_⟩
  rw [cadd, h, ← cadd, show u - b + b = u by omega]
  exact hu

/-- 为每个起点提供可核验的二选一：与更小起点有共同后继，或分岔后下降。 -/
theorem reaches_one_iff_common_iterate_or_split_descent :
    (∀ x : Nat, 0 < x → ∃ t, citer t x = 1) ↔
    (∀ x : Nat, 1 < x →
      (∃ y a b : Nat, 0 < y ∧ y < x ∧ citer a x = citer b y) ∨
      (∀ k : Nat, 2 ^ k ∣ x + 1 → JnextC.jiter k x % 2 = 0 →
        ∃ s, citer s (JnextC.jiter k x / 2) < x)) := by
  constructor
  · intro h x hx
    obtain ⟨t, ht⟩ := h x (by omega)
    exact Or.inl ⟨1, t, 0, by decide, hx, ht⟩
  · intro h x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro hx
      by_cases h1 : x = 1
      · exact ⟨0, h1⟩
      rcases h x (by omega) with ⟨y, a, b, hy, hlt, heq⟩ | hd
      · exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      · obtain ⟨k, hk, _, _, he, _, _, _⟩ := CollatzShortcut.exists_first_orbit_split hx
        obtain ⟨s, hs⟩ := (descent_iff_from_split k x hx hk he).mpr (hd k hk he)
        obtain ⟨t, ht⟩ := ih (citer s x) hs (CycleMinimal.citer_pos x hx s)
        exact ⟨t + s, (cadd t s x).trans ht⟩
/-- 模 48 余 3 的起点，与较小起点有共同后继；不必先等其正向下降。 -/
theorem common_iterate_mod_fortyEight_three (x : Nat) (hr : x % 48 = 3) :
    ∃ y a b : Nat, 0 < y ∧ y < x ∧ citer a x = citer b y := by
  let t := x / 48
  have hx : x = 48 * t + 3 := by dsimp [t]; omega
  refine ⟨18 * t + 1, 5, 1, by omega, by omega, ?_⟩
  change collatz (collatz (collatz (collatz (collatz x)))) = collatz (18 * t + 1)
  have h₀ : x % 2 = 1 := by omega
  have h₁ : (3 * x + 1) % 2 = 0 := by omega
  have h₂ : (3 * x + 1) / 2 = 72 * t + 5 := by omega
  have h₃ : (72 * t + 5) % 2 = 1 := by omega
  have h₄ : (3 * (72 * t + 5) + 1) % 2 = 0 := by omega
  have h₅ : (3 * (72 * t + 5) + 1) / 2 = 108 * t + 8 := by omega
  have h₆ : (108 * t + 8) % 2 = 0 := by omega
  have hy : (18 * t + 1) % 2 = 1 := by omega
  rw [collatz_odd h₀, collatz_even h₁, h₂, collatz_odd h₃, collatz_even h₄, h₅,
    collatz_even h₆, collatz_odd hy]
  omega

example : citer 5 51 = citer 1 19 := by decide

/-- 除以 144 余 63 的起点仍无统一下降时限。 -/
theorem no_uniform_descent_mod144_sixtyThree (B : Nat) :
    ∃ x : Nat, 1 < x ∧ x % 144 = 63 ∧ ∀ s ≤ B, x ≤ citer s x := by
  have hpow : ∀ b : Nat, 64 ^ (b + 1) % 144 = 63 + 1 := by
    intro b
    induction b with
    | zero => decide
    | succ b ih =>
      rw [pow_succ, Nat.mul_mod, ih]
  let k := 6 * (B + 1)
  have hk : 6 ≤ k := by dsimp [k]; omega
  have hval : 2 ^ k = 64 ^ (B + 1) := by
    rw [show k = 6 * (B + 1) by rfl, pow_mul]
    rfl
  have hge : 64 ≤ (2 : Nat) ^ k :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hk
  let x := 2 ^ k - 1
  have hx : x + 1 = 2 ^ k := by dsimp [x]; omega
  have hm := hpow B
  rw [← hval, ← hx] at hm
  have hm' : x % 144 = 63 := by omega
  exact ⟨x, by omega, hm', fun s hs => prefix_ge k x s (by omega) (hx ▸ dvd_refl _) (by dsimp [k]; omega)⟩
/-- 该类避开三条已证归约，并且任何预算都不给出整类下降证书。 -/
theorem residual_class_mod144_sixtyThree (fuel x : Nat) (hr : x % 144 = 63) :
    x % 3 ≠ 2 ∧ x % 9 ≠ 4 ∧ x % 48 ≠ 3 ∧ wordCheck 144 (x % 144) fuel = false := by
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [hr]
  cases hc : affineDescentCheck 144 63 fuel 0 144 63 with
  | none => simp [wordCheck, hc]
  | some j =>
      obtain ⟨y, _, hmod, hn⟩ := no_uniform_descent_mod144_sixtyThree j
      have hd := citer_word_class_lt 144 63 fuel j hc (y / 144)
      have hy := Nat.div_add_mod y 144
      rw [hmod] at hy
      rw [hy] at hd
      exact False.elim (Nat.not_lt_of_ge (hn j (Nat.le_refl j)) hd)

/-- 模 576 余 207 的起点能与更小的正起点相遇。 -/
theorem common_iterate_mod576_207 (x : Nat) (hr : x % 576 = 207) :
    ∃ y a b : Nat, 0 < y ∧ y < x ∧ citer a x = citer b y := by
  let t := x / 576
  have hx : x = 576 * t + 207 := by dsimp [t]; omega
  refine ⟨486 * t + 175, 9, 1, by omega, by omega, ?_⟩
  have h0 : collatz (576 * t + 207) = 1728 * t + 622 := by
    rw [collatz_odd (by omega)] <;> omega
  have h1 : collatz (1728 * t + 622) = 864 * t + 311 := by
    rw [collatz_even (by omega)] <;> omega
  have h2 : collatz (864 * t + 311) = 2592 * t + 934 := by
    rw [collatz_odd (by omega)] <;> omega
  have h3 : collatz (2592 * t + 934) = 1296 * t + 467 := by
    rw [collatz_even (by omega)] <;> omega
  have h4 : collatz (1296 * t + 467) = 3888 * t + 1402 := by
    rw [collatz_odd (by omega)] <;> omega
  have h5 : collatz (3888 * t + 1402) = 1944 * t + 701 := by
    rw [collatz_even (by omega)] <;> omega
  have h6 : collatz (1944 * t + 701) = 5832 * t + 2104 := by
    rw [collatz_odd (by omega)] <;> omega
  have h7 : collatz (5832 * t + 2104) = 2916 * t + 1052 := by
    rw [collatz_even (by omega)] <;> omega
  have h8 : collatz (2916 * t + 1052) = 1458 * t + 526 := by
    rw [collatz_even (by omega)] <;> omega
  change collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (x))))))))) = collatz (486 * t + 175)
  rw [hx, h0, h1, h2, h3, h4, h5, h6, h7, h8, collatz_odd (by omega)] <;> omega

/-- 3 的倍数没有奇数前驱；唯一的一步前驱是它的两倍。 -/
theorem collatz_preimage_mod_three (x y : Nat) (hx : x % 3 = 0) :
    collatz y = x ↔ y = 2 * x := by
  constructor
  · intro h
    rcases Nat.mod_two_eq_zero_or_one y with he | ho
    · rw [collatz_even he] at h
      omega
    · rw [collatz_odd ho] at h
      omega
  · rintro rfl
    rw [collatz_even (by omega)]
    omega

/-- 到达 3 的倍数的所有定长路径只能由减半步组成。 -/
theorem citer_preimage_mod_three (k x y : Nat) (hx : x % 3 = 0) :
    citer k y = x ↔ y = 2 ^ k * x := by
  induction k generalizing x y with
  | zero => simp [citer]
  | succ k ih =>
      change collatz (citer k y) = x ↔ y = 2 ^ (k + 1) * x
      rw [collatz_preimage_mod_three x (citer k y) hx, ih (2 * x) y (by omega),
        Nat.pow_succ, Nat.mul_assoc]

/-- 正的 3 的倍数不可能从更小的正起点直接到达。 -/
theorem no_smaller_preimage_mod_three (x y k : Nat) (hx : x % 3 = 0) (hy : y < x) :
    citer k y ≠ x := by
  intro h
  have hyx := (citer_preimage_mod_three k x y hx).mp h
  have hp : 1 ≤ (2 : Nat) ^ k :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (Nat.zero_le k)
  have hle : x ≤ 2 ^ k * x := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right x hp
  omega

theorem citer_preserves_not_mod_three (k x : Nat) (hx : x % 3 ≠ 0) :
    citer k x % 3 ≠ 0 := by
  intro h
  apply hx
  rw [(citer_preimage_mod_three k (citer k x) x h).mp rfl, Nat.mul_mod, h, Nat.mul_zero, Nat.zero_mod]

theorem exists_citer_not_mod_three (x : Nat) (hx : 0 < x) :
    ∃ t, citer t x % 3 ≠ 0 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rcases Nat.mod_two_eq_zero_or_one x with he | ho
    · obtain ⟨t, ht⟩ := ih (x / 2) (by omega) (by omega)
      refine ⟨t + 1, ?_⟩
      rw [cadd, show citer 1 x = collatz x by rfl, collatz_even he]
      exact ht
    · refine ⟨1, ?_⟩
      change collatz x % 3 ≠ 0
      rw [collatz_odd ho]
      omega

/-- 只须证明不被 3 整除的起点在分岔后下降。 -/
theorem reaches_one_iff_split_descent_not_mod_three :
    (∀ x : Nat, 0 < x → ∃ t, citer t x = 1) ↔
    (∀ x : Nat, 1 < x → x % 3 ≠ 0 → ∀ k : Nat,
      2 ^ k ∣ x + 1 → JnextC.jiter k x % 2 = 0 →
      ∃ s, citer s (JnextC.jiter k x / 2) < x) := by
  constructor
  · intro h x hx _ k hd he
    exact (reaches_one_iff_split_descent.mp h) x hx k hd he
  · intro h
    have core (x : Nat) (hx : 0 < x) (hm : x % 3 ≠ 0) : ∃ t, citer t x = 1 := by
      induction x using Nat.strongRecOn with
      | ind x ih =>
        by_cases h1 : x = 1
        · exact ⟨0, h1⟩
        obtain ⟨k, hd, _, _, he, _, _, _⟩ := CollatzShortcut.exists_first_orbit_split hx
        obtain ⟨t, ht⟩ := (descent_iff_from_split k x hx hd he).mpr (h x (by omega) hm k hd he)
        obtain ⟨s, hs⟩ := ih (citer t x) ht (CycleMinimal.citer_pos x hx t)
          (citer_preserves_not_mod_three t x hm)
        exact ⟨s + t, (cadd s t x).trans hs⟩
    intro x hx
    obtain ⟨t, ht⟩ := exists_citer_not_mod_three x hx
    obtain ⟨s, hs⟩ := core (citer t x) (CycleMinimal.citer_pos x hx t) ht
    exact ⟨s + t, (cadd s t x).trans hs⟩

/-- 不被 3 整除的剩余起点仍无统一下降时限。 -/
theorem no_uniform_descent_mod144_127 (B : Nat) :
    ∃ x : Nat, 1 < x ∧ x % 144 = 127 ∧ ∀ s ≤ B, x ≤ citer s x := by
  have hpow : ∀ b : Nat, (2 : Nat) ^ (6 * b + 7) % 144 = 128 := by
    intro b
    induction b with
    | zero => decide
    | succ b ih =>
      rw [show 6 * (b + 1) + 7 = (6 * b + 7) + 6 by omega, pow_add, Nat.mul_mod, ih]
      decide
  let k := 6 * B + 7
  have hk : 7 ≤ k := by dsimp [k]; omega
  have hge : 128 ≤ (2 : Nat) ^ k :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hk
  let x := 2 ^ k - 1
  have hx : x + 1 = 2 ^ k := by dsimp [x]; omega
  have hm : 2 ^ k % 144 = 128 := hpow B
  rw [← hx] at hm
  have hm' : x % 144 = 127 := by omega
  exact ⟨x, by omega, hm', fun s hs => prefix_ge k x s (by omega) (hx ▸ dvd_refl _) (by dsimp [k]; omega)⟩

/-- 该类保留在非 3 倍数归约中，且避开当前列举的共同后继证书。 -/
theorem coprime_residual_class_mod144_127 (x fuel : Nat) (hr : x % 144 = 127) :
    x % 3 = 1 ∧ x % 9 ≠ 4 ∧ x % 48 ≠ 3 ∧ x % 576 ≠ 207 ∧
      wordCheck 144 (x % 144) fuel = false := by
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  rw [hr]
  cases hc : affineDescentCheck 144 127 fuel 0 144 127 with
  | none => simp [wordCheck, hc]
  | some j =>
      obtain ⟨y, _, hmod, hn⟩ := no_uniform_descent_mod144_127 j
      have hd := citer_word_class_lt 144 127 fuel j hc (y / 144)
      have hy := Nat.div_add_mod y 144
      rw [hmod] at hy
      rw [hy] at hd
      exact False.elim (Nat.not_lt_of_ge (hn j (Nat.le_refl j)) hd)

/-- 在非 3 倍数中作强归纳；共同后继证书的较小起点须留在归纳域内。 -/
theorem reaches_one_iff_restricted_merge_or_split (P : Nat → Bool)
    (cert : ∀ x : Nat, 1 < x → x % 3 ≠ 0 → P x = true →
      ∃ y a b : Nat, 0 < y ∧ y < x ∧ y % 3 ≠ 0 ∧ citer a x = citer b y) :
    (∀ x : Nat, 0 < x → ∃ t, citer t x = 1) ↔
    (∀ x : Nat, 1 < x → x % 3 ≠ 0 → P x = false → ∀ k : Nat,
      2 ^ k ∣ x + 1 → JnextC.jiter k x % 2 = 0 →
      ∃ s, citer s (JnextC.jiter k x / 2) < x) := by
  constructor
  · intro h x hx hm _ k hd he
    exact (reaches_one_iff_split_descent_not_mod_three.mp h) x hx hm k hd he
  · intro h
    have core (x : Nat) (hx : 0 < x) (hm : x % 3 ≠ 0) : ∃ t, citer t x = 1 := by
      induction x using Nat.strongRecOn with
      | ind x ih =>
        by_cases h1 : x = 1
        · exact ⟨0, h1⟩
        cases hc : P x with
        | true =>
          obtain ⟨y, a, b, hy, hlt, hy3, heq⟩ := cert x (by omega) hm hc
          exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy hy3)
        | false =>
          obtain ⟨k, hd, _, _, he, _, _, _⟩ := CollatzShortcut.exists_first_orbit_split hx
          obtain ⟨t, ht⟩ := (descent_iff_from_split k x hx hd he).mpr (h x (by omega) hm hc k hd he)
          obtain ⟨s, hs⟩ := ih (citer t x) ht (CycleMinimal.citer_pos x hx t)
            (citer_preserves_not_mod_three t x hm)
          exact ⟨s + t, (cadd s t x).trans hs⟩
    intro x hx
    obtain ⟨t, ht⟩ := exists_citer_not_mod_three x hx
    obtain ⟨s, hs⟩ := core (citer t x) (CycleMinimal.citer_pos x hx t) ht
    exact ⟨s + t, (cadd s t x).trans hs⟩

/-- 模 9 余 2 或 8 的数，两步前驱不被 3 整除。 -/
theorem restricted_merge_mod_nine (x : Nat) (hr : x % 9 = 2 ∨ x % 9 = 8) :
    ∃ y a b : Nat, 0 < y ∧ y < x ∧ y % 3 ≠ 0 ∧ citer a x = citer b y := by
  let y := 2 * (x / 3) + 1
  have hy : y % 2 = 1 := by dsimp [y]; omega
  have he : (3 * y + 1) % 2 = 0 := by dsimp [y]; omega
  refine ⟨y, 0, 2, by dsimp [y]; omega, by dsimp [y]; omega, by dsimp [y]; omega, ?_⟩
  change x = collatz (collatz y)
  rw [collatz_odd hy, collatz_even he]
  dsimp [y]
  omega

/-- 模 27 余 13 或 22 时，五步前驱仍在非 3 倍数的归纳域内。 -/
theorem restricted_merge_mod_twentySeven (x : Nat) (hr : x % 27 = 13 ∨ x % 27 = 22) :
    ∃ y a b : Nat, 0 < y ∧ y < x ∧ y % 3 ≠ 0 ∧ citer a x = citer b y := by
  let t := x / 9
  have hx : x = 9 * t + 4 := by dsimp [t]; omega
  have h₀ : (8 * t + 3) % 2 = 1 := by omega
  have h₁ : (3 * (8 * t + 3) + 1) % 2 = 0 := by omega
  have hf : (3 * (8 * t + 3) + 1) / 2 = 12 * t + 5 := by omega
  have h₂ : (12 * t + 5) % 2 = 1 := by omega
  have h₃ : (3 * (12 * t + 5) + 1) % 2 = 0 := by omega
  have hg : (3 * (12 * t + 5) + 1) / 2 = 2 * x := by omega
  have h₄ : (2 * x) % 2 = 0 := by omega
  refine ⟨8 * t + 3, 0, 5, by omega, by omega, by omega, ?_⟩
  change x = collatz (collatz (collatz (collatz (collatz (8 * t + 3)))))
  rw [collatz_odd h₀, collatz_even h₁, hf, collatz_odd h₂, collatz_even h₃, hg, collatz_even h₄]
  omega

private theorem reaches_one_iff_extend_combined_residue_filter (m fuel : Nat) (Q : Nat → Bool)
    (extra : ∀ x, Q x = true →
      ∃ y a b : Nat, 0 < y ∧ y < x ∧ y % 3 ≠ 0 ∧ citer a x = citer b y) :
    (∀ x : Nat, 0 < x → ∃ t, citer t x = 1) ↔
    (∀ x : Nat, 1 < x → x % 3 ≠ 0 → wordCheck m (x % m) fuel = false →
      x % 9 ≠ 2 → x % 9 ≠ 8 → x % 27 ≠ 13 → x % 27 ≠ 22 → Q x = false → ∀ k : Nat,
      2 ^ k ∣ x + 1 → JnextC.jiter k x % 2 = 0 →
      ∃ s, citer s (JnextC.jiter k x / 2) < x) := by
  let P (x : Nat) := wordCheck m (x % m) fuel || decide
    (x % 9 = 2 ∨ x % 9 = 8 ∨ x % 27 = 13 ∨ x % 27 = 22)
  have cert (x : Nat) (_ : 1 < x) (hm : x % 3 ≠ 0) (hp : P x = true) :
      ∃ y a b : Nat, 0 < y ∧ y < x ∧ y % 3 ≠ 0 ∧ citer a x = citer b y := by
    cases hc : wordCheck m (x % m) fuel with
    | true =>
      obtain ⟨t, ht⟩ := wordCheck_descent m (x % m) fuel hc x rfl
      exact ⟨citer t x, t, 0, CycleMinimal.citer_pos x (by omega) t, ht,
        citer_preserves_not_mod_three t x hm, rfl⟩
    | false =>
      have hr : decide (x % 9 = 2 ∨ x % 9 = 8 ∨ x % 27 = 13 ∨ x % 27 = 22) = true := by
        simpa only [P, hc, Bool.false_or] using hp
      have hcases : x % 9 = 2 ∨ x % 9 = 8 ∨ x % 27 = 13 ∨ x % 27 = 22 :=
        of_decide_eq_true hr
      rcases hcases with h | h | h | h
      · exact restricted_merge_mod_nine x (Or.inl h)
      · exact restricted_merge_mod_nine x (Or.inr h)
      · exact restricted_merge_mod_twentySeven x (Or.inl h)
      · exact restricted_merge_mod_twentySeven x (Or.inr h)
  have cert' (x : Nat) (hx : 1 < x) (hm : x % 3 ≠ 0) (hp : (P x || Q x) = true) :
      ∃ y a b : Nat, 0 < y ∧ y < x ∧ y % 3 ≠ 0 ∧ citer a x = citer b y := by
    have hcases : P x = true ∨ Q x = true := by simpa using hp
    rcases hcases with h | h
    · exact cert x hx hm h
    · exact extra x h
  constructor
  · intro h x hx hm _ _ _ _ _ _ k hd he
    exact reaches_one_iff_split_descent_not_mod_three.mp h x hx hm k hd he
  · intro h
    apply (reaches_one_iff_restricted_merge_or_split (fun x => P x || Q x) cert').mpr
    intro x hx hm hp k hd he
    have ⟨hp, hq⟩ := Bool.or_eq_false_iff.mp hp
    have hh : wordCheck m (x % m) fuel = false ∧
        ¬ (x % 9 = 2 ∨ x % 9 = 8 ∨ x % 27 = 13 ∨ x % 27 = 22) := by
      simpa only [P, Bool.or_eq_false_iff, decide_eq_false_iff_not] using hp
    exact h x hx hm hh.1 (fun h => hh.2 (Or.inl h))
      (fun h => hh.2 (Or.inr (Or.inl h))) (fun h => hh.2 (Or.inr (Or.inr (Or.inl h))))
      (fun h => hh.2 (Or.inr (Or.inr (Or.inr h)))) hq k hd he

/-- 同时利用已有正向下降证书与四类非 3 倍数的较小前驱。 -/
theorem reaches_one_iff_combined_residue_filter (m fuel : Nat) :
    (∀ x : Nat, 0 < x → ∃ t, citer t x = 1) ↔
    (∀ x : Nat, 1 < x → x % 3 ≠ 0 → wordCheck m (x % m) fuel = false →
      x % 9 ≠ 2 → x % 9 ≠ 8 → x % 27 ≠ 13 → x % 27 ≠ 22 → ∀ k : Nat,
      2 ^ k ∣ x + 1 → JnextC.jiter k x % 2 = 0 →
      ∃ s, citer s (JnextC.jiter k x / 2) < x) := by
  have h := reaches_one_iff_extend_combined_residue_filter m fuel (fun _ => false)
    (by intro x hx; contradiction)
  simpa using h

private theorem restricted_merge_mod64_15 (x : Nat) (hx : x % 64 = 15) :
    ∃ y a b : Nat, 0 < y ∧ y < x ∧ y % 3 ≠ 0 ∧ citer a x = citer b y := by
  have hx' : x = 64 * (x / 64) + 15 := by omega
  let u := x / 64
  refine ⟨54 * u + 13, 9, 1, by omega, by dsimp [u]; omega, by omega, ?_⟩
  conv_lhs => rw [hx']
  change citer 9 (64 * u + 15) = citer 1 (54 * u + 13)
  have h0 : citer 4 (64 * u + 15) = 144 * u + 35 := by
    simp (disch := omega) only [citer, collatz_even, collatz_odd]
    omega
  conv_lhs => rw [show 9 = 5 + 4 by decide, cadd, h0]
  have h1 : citer 4 (144 * u + 35) = 324 * u + 80 := by
    simp (disch := omega) only [citer, collatz_even, collatz_odd]
    omega
  conv_lhs => rw [show 5 = 1 + 4 by decide, cadd, h1]
  have h2 : citer 1 (324 * u + 80) = 162 * u + 40 := by
    simp (disch := omega) only [citer, collatz_even]
    omega
  conv_lhs => rw [h2]
  have j0 : citer 1 (54 * u + 13) = 162 * u + 40 := by
    simp (disch := omega) only [citer, collatz_odd]
    omega
  conv_rhs => rw [j0]

private theorem restricted_merge_mod128_95 (x : Nat) (hx : x % 128 = 95) :
    ∃ y a b : Nat, 0 < y ∧ y < x ∧ y % 3 ≠ 0 ∧ citer a x = citer b y := by
  have hx' : x = 128 * (x / 128) + 95 := by omega
  let u := x / 128
  refine ⟨96 * u + 71, 11, 8, by omega, by dsimp [u]; omega, by omega, ?_⟩
  conv_lhs => rw [hx']
  change citer 11 (128 * u + 95) = citer 8 (96 * u + 71)
  have h0 : citer 4 (128 * u + 95) = 288 * u + 215 := by
    simp (disch := omega) only [citer, collatz_even, collatz_odd]
    omega
  conv_lhs => rw [show 11 = 7 + 4 by decide, cadd, h0]
  have h1 : citer 4 (288 * u + 215) = 648 * u + 485 := by
    simp (disch := omega) only [citer, collatz_even, collatz_odd]
    omega
  conv_lhs => rw [show 7 = 3 + 4 by decide, cadd, h1]
  have h2 : citer 3 (648 * u + 485) = 486 * u + 364 := by
    simp (disch := omega) only [citer, collatz_even, collatz_odd]
    omega
  conv_lhs => rw [h2]
  have j0 : citer 4 (96 * u + 71) = 216 * u + 161 := by
    simp (disch := omega) only [citer, collatz_even, collatz_odd]
    omega
  conv_rhs => rw [show 8 = 4 + 4 by decide, cadd, j0]
  have j1 : citer 4 (216 * u + 161) = 486 * u + 364 := by
    simp (disch := omega) only [citer, collatz_even, collatz_odd]
    omega
  conv_rhs => rw [j1]

private theorem restricted_merge_mod256_63 (x : Nat) (hx : x % 256 = 63) :
    ∃ y a b : Nat, 0 < y ∧ y < x ∧ y % 3 ≠ 0 ∧ citer a x = citer b y := by
  have hx' : x = 256 * (x / 256) + 63 := by omega
  let u := x / 256
  refine ⟨192 * u + 47, 13, 10, by omega, by dsimp [u]; omega, by omega, ?_⟩
  conv_lhs => rw [hx']
  change citer 13 (256 * u + 63) = citer 10 (192 * u + 47)
  have h0 : citer 4 (256 * u + 63) = 576 * u + 143 := by
    simp (disch := omega) only [citer, collatz_even, collatz_odd]
    omega
  conv_lhs => rw [show 13 = 9 + 4 by decide, cadd, h0]
  have h1 : citer 4 (576 * u + 143) = 1296 * u + 323 := by
    simp (disch := omega) only [citer, collatz_even, collatz_odd]
    omega
  conv_lhs => rw [show 9 = 5 + 4 by decide, cadd, h1]
  have h2 : citer 4 (1296 * u + 323) = 2916 * u + 728 := by
    simp (disch := omega) only [citer, collatz_even, collatz_odd]
    omega
  conv_lhs => rw [show 5 = 1 + 4 by decide, cadd, h2]
  have h3 : citer 1 (2916 * u + 728) = 1458 * u + 364 := by
    simp (disch := omega) only [citer, collatz_even]
    omega
  conv_lhs => rw [h3]
  have j0 : citer 4 (192 * u + 47) = 432 * u + 107 := by
    simp (disch := omega) only [citer, collatz_even, collatz_odd]
    omega
  conv_rhs => rw [show 10 = 6 + 4 by decide, cadd, j0]
  have j1 : citer 4 (432 * u + 107) = 972 * u + 242 := by
    simp (disch := omega) only [citer, collatz_even, collatz_odd]
    omega
  conv_rhs => rw [show 6 = 2 + 4 by decide, cadd, j1]
  have j2 : citer 2 (972 * u + 242) = 1458 * u + 364 := by
    simp (disch := omega) only [citer, collatz_even, collatz_odd]
    omega
  conv_rhs => rw [j2]

/-- 三类起点与更小的不被 3 整除的起点汇合。 -/
theorem reaches_one_iff_combined_residue_filter_with_merges (m fuel : Nat) :
    (∀ x : Nat, 0 < x → ∃ t, citer t x = 1) ↔
    (∀ x : Nat, 1 < x → x % 3 ≠ 0 → wordCheck m (x % m) fuel = false →
      x % 9 ≠ 2 → x % 9 ≠ 8 → x % 27 ≠ 13 → x % 27 ≠ 22 →
      x % 64 ≠ 15 → x % 128 ≠ 95 → x % 256 ≠ 63 → ∀ k : Nat,
      2 ^ k ∣ x + 1 → JnextC.jiter k x % 2 = 0 →
      ∃ s, citer s (JnextC.jiter k x / 2) < x) := by
  let Q (x : Nat) := decide (x % 64 = 15 ∨ x % 128 = 95 ∨ x % 256 = 63)
  have h := reaches_one_iff_extend_combined_residue_filter m fuel Q (by
    intro x hx
    have hr : x % 64 = 15 ∨ x % 128 = 95 ∨ x % 256 = 63 := of_decide_eq_true hx
    rcases hr with h | h | h
    · exact restricted_merge_mod64_15 x h
    · exact restricted_merge_mod128_95 x h
    · exact restricted_merge_mod256_63 x h)
  simpa only [Q, decide_eq_false_iff_not, not_or, and_imp] using h

/-- The class 511 modulo 6912 can delay its first strict descent past any bound. -/
theorem no_uniform_descent_mod6912_511 (B : Nat) :
    ∃ x : Nat, 1 < x ∧ x % 6912 = 511 ∧ ∀ t ≤ B, x ≤ citer t x := by
  have hpow : ∀ b : Nat, (2 : Nat) ^ (18 * b + 9) % 6912 = 512 := by
    intro b
    induction b with
    | zero => decide
    | succ b ih =>
      rw [show 18 * (b + 1) + 9 = (18 * b + 9) + 18 by omega, pow_add, Nat.mul_mod, ih]
      decide
  let k := 18 * B + 9
  let x := 2 ^ k - 1
  have hge : 512 ≤ (2 : Nat) ^ k :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 9 ≤ k by dsimp [k]; omega)
  have hx : x + 1 = 2 ^ k := by dsimp [x]; omega
  have hmod : (x + 1) % 6912 = 512 := hx ▸ hpow B
  exact ⟨x, by omega, by omega,
    fun t ht => prefix_ge k x t (by omega) (hx ▸ dvd_refl _) (by dsimp [k]; omega)⟩

/-- All lifts of this class survive the combined filter at any descent budget. -/
theorem combined_filter_residual_mod6912_511 (x fuel : Nat) (hr : x % 6912 = 511) :
    x % 3 ≠ 0 ∧ wordCheck 6912 (x % 6912) fuel = false ∧
      x % 9 ≠ 2 ∧ x % 9 ≠ 8 ∧ x % 27 ≠ 13 ∧ x % 27 ≠ 22 ∧
      x % 64 ≠ 15 ∧ x % 128 ≠ 95 ∧ x % 256 ≠ 63 := by
  refine ⟨by omega, ?_, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  cases hc : wordCheck 6912 (x % 6912) fuel with
  | false => rfl
  | true =>
    rw [hr] at hc
    obtain ⟨j, hj⟩ : ∃ j, affineDescentCheck 6912 511 fuel 0 6912 511 = some j := by
      cases hcheck : affineDescentCheck 6912 511 fuel 0 6912 511 with
      | none => simp [wordCheck, hcheck] at hc
      | some j => exact ⟨j, rfl⟩
    obtain ⟨y, _, hy, hbound⟩ := no_uniform_descent_mod6912_511 j
    have hd := citer_word_class_lt 6912 511 fuel j hj (y / 6912)
    have hdecomp := Nat.div_add_mod y 6912
    rw [hy] at hdecomp
    rw [hdecomp] at hd
    exact False.elim (Nat.not_lt_of_ge (hbound j (Nat.le_refl j)) hd)

/-- 模 144 余 127 的起点也避开合并筛选（取模数 144）。 -/
theorem combined_filter_residual_mod144_127 (x fuel : Nat) (hr : x % 144 = 127) :
    x % 3 ≠ 0 ∧ wordCheck 144 (x % 144) fuel = false ∧
      x % 9 ≠ 2 ∧ x % 9 ≠ 8 ∧ x % 27 ≠ 13 ∧ x % 27 ≠ 22 := by
  have hc := (coprime_residual_class_mod144_127 x fuel hr).2.2.2.2
  exact ⟨by omega, hc, by omega, by omega, by omega, by omega⟩

private theorem exists_odd_citer_for_mod12 (x : Nat) (hx : 0 < x) :
    ∃ t, citer t x % 2 = 1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rcases Nat.mod_two_eq_zero_or_one x with he | ho
    · obtain ⟨t, ht⟩ := ih (x / 2) (by omega) (by omega)
      refine ⟨t + 1, ?_⟩
      rw [cadd, show citer 1 x = collatz x by rfl, collatz_even he]
      exact ht
    · exact ⟨0, ho⟩

/-- 每条正轨道都到达模 12 余 1 或 5 的状态。 -/
theorem exists_citer_mod_twelve (x : Nat) (hx : 0 < x) :
    ∃ t, (citer t x % 12 = 1 ∨ citer t x % 12 = 5) := by
  obtain ⟨a, ha⟩ := exists_citer_not_mod_three x hx
  let y := citer a x
  have hy := CycleMinimal.citer_pos x hx a
  obtain ⟨b, hb⟩ := exists_odd_citer_for_mod12 y hy
  let z := citer b y
  have hz := CycleMinimal.citer_pos y hy b
  have hz3 := citer_preserves_not_mod_three b y ha
  obtain ⟨k, hd, _, ho, he, _, _, _⟩ := CollatzShortcut.exists_first_orbit_split hz
  have hk : 0 < k := by
    by_cases h : k = 0
    · subst k
      change z % 2 = 0 at he
      change z % 2 = 1 at hb
      omega
    · omega
  let j := k - 1
  have hj : j < k := by dsimp [j]; omega
  have hsucc : j + 1 = k := by dsimp [j]; omega
  have hjd : 2 ^ j ∣ z + 1 := dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_of_lt hj)) hd
  have hj_eq := JnextC.jiter_eq_citer_two_mul_of_dvd j z hjd
  have hj_o := ho j hj
  have hj_e : JosephusW.jnext (JnextC.jiter j z) % 2 = 0 := by
    change JnextC.jiter (j + 1) z % 2 = 0
    rwa [hsucc]
  have hj_four : JnextC.jiter j z % 4 = 1 := by
    generalize JnextC.jiter j z = u at hj_o hj_e ⊢
    unfold JosephusW.jnext at hj_e
    omega
  rw [hj_eq] at hj_four
  have hj3 := citer_preserves_not_mod_three (2*j) z hz3
  refine ⟨2*j + b + a, ?_⟩
  rw [cadd, cadd]
  change citer (2*j) z % 12 = 1 ∨ citer (2*j) z % 12 = 5
  omega

/-- 充分性只要求从必经余数类出发的轨道到达 1。 -/
theorem reaches_one_iff_mod_twelve :
    (∀ x : Nat, 0 < x → ∃ t, citer t x = 1) ↔
    (∀ x : Nat, x % 12 = 1 ∨ x % 12 = 5 → ∃ t, citer t x = 1) := by
  constructor
  · intro h x hx
    exact h x (by rcases hx with h1 | h5 <;> omega)
  · intro h x hx
    obtain ⟨t, ht⟩ := exists_citer_mod_twelve x hx
    obtain ⟨s, hs⟩ := h (citer t x) ht
    exact ⟨s + t, (cadd s t x).trans hs⟩

/-- 从 25 出发，首次正步数返回目标集合时到达 29，而非下降。 -/
theorem mod_twelve_first_return_rises :
    (25 % 12 = 1 ∨ 25 % 12 = 5) ∧
      (∀ t : Nat, 0 < t → t < 5 → ¬ (citer t 25 % 12 = 1 ∨ citer t 25 % 12 = 5)) ∧
      citer 5 25 = 29 ∧ (29 % 12 = 1 ∨ 29 % 12 = 5) ∧ 25 < 29 := by
  refine ⟨by decide, ?_, by decide, by decide, by decide⟩
  intro t ht hb
  have ht' : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  rcases ht' with rfl | rfl | rfl | rfl <;> decide

/-- 连续 n 次首次返回模 12 余 1 或 5 的集合，且每次返回都上升。 -/
def risingModTwelveReturns : Nat → Nat → Prop
  | 0, x => x % 12 = 5
  | n + 1, x => x % 12 = 5 ∧
      (∀ t : Nat, 0 < t → t < 5 → ¬ (citer t x % 12 = 1 ∨ citer t x % 12 = 5)) ∧
      x < citer 5 x ∧ risingModTwelveReturns n (citer 5 x)

private theorem mod12_return_block (u : Nat) :
    (96*u+89) % 12 = 5 ∧
    (∀ t : Nat, 0 < t → t < 5 → ¬ (citer t (96*u+89) % 12 = 1 ∨ citer t (96*u+89) % 12 = 5)) ∧
    citer 5 (96*u+89) = 108*u+101 := by
  have h1 : citer 1 (96*u+89) = 288*u+268 := by
    change collatz (96*u+89) = _
    rw [collatz_odd (by omega)]
    omega
  have h2 : citer 2 (96*u+89) = 144*u+134 := by
    change collatz (citer 1 (96*u+89)) = _
    rw [h1, collatz_even (by omega)]
    omega
  have h3 : citer 3 (96*u+89) = 72*u+67 := by
    change collatz (citer 2 (96*u+89)) = _
    rw [h2, collatz_even (by omega)]
    omega
  have h4 : citer 4 (96*u+89) = 216*u+202 := by
    change collatz (citer 3 (96*u+89)) = _
    rw [h3, collatz_odd (by omega)]
    omega
  have h5 : citer 5 (96*u+89) = 108*u+101 := by
    change collatz (citer 4 (96*u+89)) = _
    rw [h4, collatz_even (by omega)]
    omega
  refine ⟨by omega, ?_, h5⟩
  intro t ht hb
  have ht' : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  rcases ht' with rfl | rfl | rfl | rfl
  · rw [h1]; omega
  · rw [h2]; omega
  · rw [h3]; omega
  · rw [h4]; omega

/-- 任给有限次数，显式构造连续上升的返回；并不排除中间下降。 -/
theorem rising_mod_twelve_returns_unbounded (n : Nat) :
    risingModTwelveReturns n (96 * 8^n - 7) := by
  suffices aux : ∀ n q : Nat, 0 < q → risingModTwelveReturns n (96 * (8^n*q) - 7) by
    simpa only [Nat.mul_one] using aux n 1 (by decide)
  intro n
  induction n with
  | zero =>
    intro q hq
    change (96 * (8^0*q) - 7) % 12 = 5
    simp only [pow_zero, Nat.one_mul]
    omega
  | succ n ih =>
    intro q hq
    let v := 8^n*q
    have hv : 0 < v := Nat.mul_pos (pow_pos (by decide) _) hq
    have hx : 96 * (8^(n+1)*q) - 7 = 96*(8*v-1)+89 := by
      rw [pow_succ, Nat.mul_right_comm (8^n) 8 q]
      change 96 * (v * 8) - 7 = _
      omega
    rw [hx]
    obtain ⟨hmod, hmid, hend⟩ := mod12_return_block (8*v-1)
    change _ ∧ _ ∧ _ ∧ _
    refine ⟨hmod, hmid, by rw [hend]; omega, ?_⟩
    rw [hend, show 108*(8*v-1)+101 = 96*(8^n*(9*q))-7 by
      have hmul : 8^n * (9*q) = v*9 := by dsimp [v]; ac_rfl
      rw [hmul]
      omega]
    exact ih (9*q) (by omega)

/-- 连续任意多次返回上升，与三步内跌破原值可以同时发生。 -/
theorem rising_mod_twelve_returns_with_descent (n : Nat) :
    let x := 96 * 8^n - 7
    0 < x ∧ citer 3 x < x ∧ risingModTwelveReturns n x := by
  dsimp only
  have hp : 0 < (8 : Nat)^n := pow_pos (by decide) _
  refine ⟨by omega, ?_, rising_mod_twelve_returns_unbounded n⟩
  generalize (8 : Nat)^n = z at hp ⊢
  let x := 96 * z - 7
  change collatz (collatz (collatz x)) < x
  have ho : x % 2 = 1 := by dsimp [x]; omega
  have he : (3*x+1) % 2 = 0 := by omega
  have he' : ((3*x+1)/2) % 2 = 0 := by dsimp [x]; omega
  rw [collatz_odd ho, collatz_even he, collatz_even he']
  dsimp [x]
  omega

/-- 猜想等价于每个大于 1 的必经点最终到达一个更小的必经点。 -/
theorem reaches_one_iff_lower_return_mod_twelve :
    (∀ x : Nat, 0 < x → ∃ t, citer t x = 1) ↔
    (∀ x : Nat, 1 < x → (x % 12 = 1 ∨ x % 12 = 5) →
      ∃ t, citer t x < x ∧ (citer t x % 12 = 1 ∨ citer t x % 12 = 5)) := by
  constructor
  · intro h x hx _
    obtain ⟨t, ht⟩ := h x (by omega)
    refine ⟨t, ?_, ?_⟩
    · simpa only [ht] using hx
    · rw [ht]
      decide
  · intro h
    apply reaches_one_iff_mod_twelve.mpr
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro hx
      by_cases h1 : x = 1
      · exact ⟨0, h1⟩
      have hxpos : 1 < x := by rcases hx with h | h <;> omega
      obtain ⟨t, htlt, ht⟩ := h x hxpos hx
      obtain ⟨s, hs⟩ := ih (citer t x) htlt ht
      exact ⟨s + t, (cadd s t x).trans hs⟩

/-- 模 16 余 1 的起点三步后到达模 12 余 1 的更小状态。 -/
theorem lower_return_mod_sixteen (x : Nat) (hx : 1 < x) (hr : x % 16 = 1) :
    citer 3 x < x ∧ citer 3 x % 12 = 1 := by
  have ho : x % 2 = 1 := by omega
  have he : (3*x+1) % 2 = 0 := by omega
  have he' : ((3*x+1)/2) % 2 = 0 := by omega
  change collatz (collatz (collatz x)) < x ∧
    collatz (collatz (collatz x)) % 12 = 1
  rw [collatz_odd ho, collatz_even he, collatz_even he']
  omega

/-- 只需为模 16 不余 1 的必经起点证明更小返回。 -/
theorem reaches_one_iff_lower_return_outside_mod_sixteen :
    (∀ x : Nat, 0 < x → ∃ t, citer t x = 1) ↔
    (∀ x : Nat, 1 < x → (x % 12 = 1 ∨ x % 12 = 5) → x % 16 ≠ 1 →
      ∃ t, citer t x < x ∧ (citer t x % 12 = 1 ∨ citer t x % 12 = 5)) := by
  rw [reaches_one_iff_lower_return_mod_twelve]
  constructor
  · intro h x hx hm _
    exact h x hx hm
  · intro h x hx hm
    by_cases hr : x % 16 = 1
    · obtain ⟨hlt, hmod⟩ := lower_return_mod_sixteen x hx hr
      exact ⟨3, hlt, Or.inl hmod⟩
    · exact h x hx hm hr

private theorem no_lower_during_rising_returns (n : Nat) : ∀ x : Nat,
    risingModTwelveReturns n x → ∀ t ≤ 5 * n,
      (citer t x % 12 = 1 ∨ citer t x % 12 = 5) → x ≤ citer t x := by
  induction n with
  | zero =>
    intro x _ t ht _
    have ht0 : t = 0 := by omega
    subst t
    exact Nat.le_refl x
  | succ n ih =>
    intro x h t ht hm
    change _ ∧ _ ∧ _ ∧ _ at h
    rcases h with ⟨_, hmid, hlt, htail⟩
    by_cases hzero : t = 0
    · subst t
      exact Nat.le_refl x
    by_cases hsmall : t < 5
    · exact (hmid t (by omega) hsmall hm).elim
    · have he : citer (t - 5) (citer 5 x) = citer t x := by
        rw [← cadd, show t - 5 + 5 = t by omega]
      have hh := ih (citer 5 x) htail (t - 5) (by omega) (by rwa [he])
      rw [he] at hh
      exact Nat.le_trans (Nat.le_of_lt hlt) hh

/-- 模 48 余 41 的起点没有统一的更小必经点到达时限。 -/
theorem no_uniform_lower_return_mod48 (B : Nat) : ∃ x : Nat, 1 < x ∧ x % 48 = 41 ∧
    ∀ t ≤ B, (citer t x % 12 = 1 ∨ citer t x % 12 = 5) → x ≤ citer t x := by
  let x := 96 * 8 ^ B - 7
  have hpow : 0 < (8 : Nat) ^ B := pow_pos (by decide) _
  refine ⟨x, by dsimp [x]; omega, by dsimp [x]; omega, ?_⟩
  intro t ht hm
  exact no_lower_during_rising_returns B x (rising_mod_twelve_returns_unbounded B)
    t (by omega) hm

end CollatzBridgeNoMeet

#print axioms CollatzBridgeNoMeet.bridge_iff
#print axioms CollatzBridgeNoMeet.reaches_one_iff_split_descent
#print axioms CollatzBridgeNoMeet.no_uniform_split_descent_at_two
#print axioms CollatzBridgeNoMeet.no_uniform_split_descent_at
#print axioms CollatzBridgeNoMeet.reaches_one_iff_split_descent_unchecked
#print axioms CollatzBridgeNoMeet.wordCheck_last_residue_false
#print axioms CollatzBridgeNoMeet.reaches_one_iff_split_descent_unchecked_mod_three
#print axioms CollatzBridgeNoMeet.reaches_one_iff_split_descent_unchecked_mod_nine
#print axioms CollatzBridgeNoMeet.reaches_one_iff_common_iterate_or_split_descent
#print axioms CollatzBridgeNoMeet.common_iterate_mod_fortyEight_three
#print axioms CollatzBridgeNoMeet.no_uniform_descent_mod144_sixtyThree
#print axioms CollatzBridgeNoMeet.residual_class_mod144_sixtyThree
#print axioms CollatzBridgeNoMeet.common_iterate_mod576_207
#print axioms CollatzBridgeNoMeet.citer_preimage_mod_three
#print axioms CollatzBridgeNoMeet.no_smaller_preimage_mod_three
#print axioms CollatzBridgeNoMeet.reaches_one_iff_split_descent_not_mod_three
#print axioms CollatzBridgeNoMeet.coprime_residual_class_mod144_127
#print axioms CollatzBridgeNoMeet.reaches_one_iff_restricted_merge_or_split
#print axioms CollatzBridgeNoMeet.restricted_merge_mod_nine
#print axioms CollatzBridgeNoMeet.reaches_one_iff_combined_residue_filter
#print axioms CollatzBridgeNoMeet.combined_filter_residual_mod144_127
#print axioms CollatzBridgeNoMeet.reaches_one_iff_combined_residue_filter_with_merges
#print axioms CollatzBridgeNoMeet.no_uniform_descent_mod6912_511
#print axioms CollatzBridgeNoMeet.combined_filter_residual_mod6912_511
#print axioms CollatzBridgeNoMeet.cit2_le
#print axioms CollatzBridgeNoMeet.step_gt2
#print axioms CollatzBridgeNoMeet.inv
#print axioms CollatzBridgeNoMeet.never_eq
#print axioms CollatzBridgeNoMeet.reaches_one_iff_mod_twelve
#print axioms CollatzBridgeNoMeet.mod_twelve_first_return_rises
#print axioms CollatzBridgeNoMeet.rising_mod_twelve_returns_unbounded
#print axioms CollatzBridgeNoMeet.rising_mod_twelve_returns_with_descent
#print axioms CollatzBridgeNoMeet.reaches_one_iff_lower_return_mod_twelve
#print axioms CollatzBridgeNoMeet.reaches_one_iff_lower_return_outside_mod_sixteen
#print axioms CollatzBridgeNoMeet.no_uniform_lower_return_mod48



namespace CollatzBridgeNoMeet
open CollatzIterate CollatzBridgeSuff

/-- 模 48 余 5 的起点与较小的模 12 余 1 起点有共同后继。 -/
theorem smaller_marked_common_iterate_mod48_five (x : Nat) (hr : x % 48 = 5) :
    ∃ y : Nat, y < x ∧ y % 12 = 1 ∧ citer 3 x = citer 1 y := by
  let u := x / 48
  have h : x = 48 * u + 5 := by dsimp [u]; omega
  refine ⟨12 * u + 1, by omega, by omega, ?_⟩
  have ho : x % 2 = 1 := by omega
  have he : (3 * x + 1) % 2 = 0 := by omega
  have he' : ((3 * x + 1) / 2) % 2 = 0 := by omega
  have hy : (12 * u + 1) % 2 = 1 := by omega
  change collatz (collatz (collatz x)) = collatz (12 * u + 1)
  rw [collatz_odd ho, collatz_even he, collatz_even he', collatz_odd hy]
  omega

/-- 同时剔除三步到更小必经点的类，以及与更小必经点相遇的类。 -/
theorem reaches_one_iff_lower_return_outside_mod16_and_mod48 :
    (∀ x : Nat, 0 < x → ∃ t, citer t x = 1) ↔
    (∀ x : Nat, 1 < x → (x % 12 = 1 ∨ x % 12 = 5) → x % 16 ≠ 1 → x % 48 ≠ 5 →
      ∃ t, citer t x < x ∧ (citer t x % 12 = 1 ∨ citer t x % 12 = 5)) := by
  constructor
  · intro h x hx hm _ _
    exact reaches_one_iff_lower_return_mod_twelve.mp h x hx hm
  · intro h
    apply reaches_one_iff_mod_twelve.mpr
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro hm
      by_cases h1 : x = 1
      · exact ⟨0, h1⟩
      have hx : 1 < x := by rcases hm with h | h <;> omega
      by_cases h16 : x % 16 = 1
      · obtain ⟨hlt, hr⟩ := lower_return_mod_sixteen x hx h16
        obtain ⟨s, hs⟩ := ih _ hlt (Or.inl hr)
        exact ⟨s + 3, (cadd s 3 x).trans hs⟩
      by_cases h48 : x % 48 = 5
      · obtain ⟨y, hlt, hy, heq⟩ := smaller_marked_common_iterate_mod48_five x h48
        exact reaches_one_of_common_iterate x y 3 1 heq (ih y hlt (Or.inl hy))
      obtain ⟨t, hlt, hr⟩ := h x hx hm h16 h48
      obtain ⟨s, hs⟩ := ih _ hlt hr
      exact ⟨s + t, (cadd s t x).trans hs⟩

end CollatzBridgeNoMeet
#print axioms CollatzBridgeNoMeet.smaller_marked_common_iterate_mod48_five
#print axioms CollatzBridgeNoMeet.reaches_one_iff_lower_return_outside_mod16_and_mod48


namespace CollatzBridgeNoMeet
open CollatzIterate

theorem smaller_marked_common_iterate_mod384_89 (x : Nat) (hr : x % 384 = 89) :
    ∃ y : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer 8 x = citer 1 y := by
  let t := x / 384
  have hx : x = 384 * t + 89 := by dsimp [t]; omega
  refine ⟨108 * t + 25, by omega, Or.inl (by omega), ?_⟩
  have h0 : collatz (384 * t + 89) = 1152 * t + 268 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (1152 * t + 268) = 576 * t + 134 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (576 * t + 134) = 288 * t + 67 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (288 * t + 67) = 864 * t + 202 := by
    rw [collatz_odd (by omega)]
    omega
  have h4 : collatz (864 * t + 202) = 432 * t + 101 := by
    rw [collatz_even (by omega)]
    omega
  have h5 : collatz (432 * t + 101) = 1296 * t + 304 := by
    rw [collatz_odd (by omega)]
    omega
  have h6 : collatz (1296 * t + 304) = 648 * t + 152 := by
    rw [collatz_even (by omega)]
    omega
  have h7 : collatz (648 * t + 152) = 324 * t + 76 := by
    rw [collatz_even (by omega)]
    omega
  have h8 : collatz (108 * t + 25) = 324 * t + 76 := by
    rw [collatz_odd (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (x)))))))) = collatz (108 * t + 25)
  rw [hx, h0, h1, h2, h3, h4, h5, h6, h7, h8]

theorem smaller_marked_common_iterate_mod384_185 (x : Nat) (hr : x % 384 = 185) :
    ∃ y : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer 8 x = citer 0 y := by
  let t := x / 384
  have hx : x = 384 * t + 185 := by dsimp [t]; omega
  refine ⟨324 * t + 157, by omega, Or.inl (by omega), ?_⟩
  have h0 : collatz (384 * t + 185) = 1152 * t + 556 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (1152 * t + 556) = 576 * t + 278 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (576 * t + 278) = 288 * t + 139 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (288 * t + 139) = 864 * t + 418 := by
    rw [collatz_odd (by omega)]
    omega
  have h4 : collatz (864 * t + 418) = 432 * t + 209 := by
    rw [collatz_even (by omega)]
    omega
  have h5 : collatz (432 * t + 209) = 1296 * t + 628 := by
    rw [collatz_odd (by omega)]
    omega
  have h6 : collatz (1296 * t + 628) = 648 * t + 314 := by
    rw [collatz_even (by omega)]
    omega
  have h7 : collatz (648 * t + 314) = 324 * t + 157 := by
    rw [collatz_even (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (x)))))))) = 324 * t + 157
  rw [hx, h0, h1, h2, h3, h4, h5, h6, h7]

theorem smaller_marked_common_iterate_mod384_329 (x : Nat) (hr : x % 384 = 329) :
    ∃ y : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer 10 x = citer 4 y := by
  let t := x / 384
  have hx : x = 384 * t + 329 := by dsimp [t]; omega
  refine ⟨216 * t + 185, by omega, Or.inr (by omega), ?_⟩
  have h0 : collatz (384 * t + 329) = 1152 * t + 988 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (1152 * t + 988) = 576 * t + 494 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (576 * t + 494) = 288 * t + 247 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (288 * t + 247) = 864 * t + 742 := by
    rw [collatz_odd (by omega)]
    omega
  have h4 : collatz (864 * t + 742) = 432 * t + 371 := by
    rw [collatz_even (by omega)]
    omega
  have h5 : collatz (432 * t + 371) = 1296 * t + 1114 := by
    rw [collatz_odd (by omega)]
    omega
  have h6 : collatz (1296 * t + 1114) = 648 * t + 557 := by
    rw [collatz_even (by omega)]
    omega
  have h7 : collatz (648 * t + 557) = 1944 * t + 1672 := by
    rw [collatz_odd (by omega)]
    omega
  have h8 : collatz (1944 * t + 1672) = 972 * t + 836 := by
    rw [collatz_even (by omega)]
    omega
  have h9 : collatz (972 * t + 836) = 486 * t + 418 := by
    rw [collatz_even (by omega)]
    omega
  have h10 : collatz (216 * t + 185) = 648 * t + 556 := by
    rw [collatz_odd (by omega)]
    omega
  have h11 : collatz (648 * t + 556) = 324 * t + 278 := by
    rw [collatz_even (by omega)]
    omega
  have h12 : collatz (324 * t + 278) = 162 * t + 139 := by
    rw [collatz_even (by omega)]
    omega
  have h13 : collatz (162 * t + 139) = 486 * t + 418 := by
    rw [collatz_odd (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (x)))))))))) = collatz (collatz (collatz (collatz (216 * t + 185))))
  rw [hx, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]

end CollatzBridgeNoMeet
#print axioms CollatzBridgeNoMeet.smaller_marked_common_iterate_mod384_89
#print axioms CollatzBridgeNoMeet.smaller_marked_common_iterate_mod384_185
#print axioms CollatzBridgeNoMeet.smaller_marked_common_iterate_mod384_329

namespace CollatzBridgeNoMeet
open CollatzIterate CollatzBridgeSuff

private def gap48Param : Nat → Nat
  | 0 => 0
  | b+1 => 64 * gap48Param b + 56

private theorem gap48Param_spec (b : Nat) : 36 * gap48Param b + 32 = 2^(6*b+5) := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [show 6*(b+1)+5 = (6*b+5)+6 by omega, pow_add, ← ih]
    change 36 * (64 * gap48Param b + 56) + 32 = (36 * gap48Param b + 32) * 64
    omega

private theorem gap48_unmarked_prefix (k z s : Nat) (hd : 2^k ∣ z+1)
    (hs : s/2 + 1 < k) : ¬ (citer s z % 12 = 1 ∨ citer s z % 12 = 5) := by
  let i := s/2
  have hi : i + 1 < k := hs
  have he := (JnextC.jiter_odd_prefix_iff k z).mpr hd i (by omega)
  have hn := (JnextC.jiter_odd_prefix_iff k z).mpr hd (i+1) hi
  have hn' : JosephusW.jnext (JnextC.jiter i z) % 2 = 1 := hn
  have hj := JnextC.jiter_eq_citer_two_mul_of_dvd i z
    (dvd_trans (Nat.pow_dvd_pow 2 (show i ≤ k by omega)) hd)
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · have hfour : JnextC.jiter i z % 4 = 3 := by
      generalize JnextC.jiter i z = u at he hn' ⊢
      unfold JosephusW.jnext at hn'
      omega
    rw [hj] at hfour
    rw [show s = 2*i by dsimp [i]; omega]
    omega
  · rw [hj] at he
    rw [show s = 2*i+1 by dsimp [i]; omega]
    change ¬ (collatz (citer (2*i) z) % 12 = 1 ∨ collatz (citer (2*i) z) % 12 = 5)
    rw [collatz_odd he]
    omega

/-- 模 48 余 41 的起点可恰在 12B+11 步首次返回必经集合。 -/
theorem first_return_mod48_exact (B : Nat) : ∃ x : Nat, x % 384 = 41 ∧
    (citer (12*B+11) x % 12 = 1 ∨ citer (12*B+11) x % 12 = 5) ∧
    ∀ t : Nat, 0 < t → t < 12*B+11 → ¬ (citer t x % 12 = 1 ∨ citer t x % 12 = 5) := by
  let u := gap48Param B
  let x := 48*u+41
  let z := 36*u+31
  have hxo : x % 2 = 1 := by dsimp [x]; omega
  have h1 : citer 1 x = 144*u+124 := by
    change collatz x = _
    rw [collatz_odd hxo]
    dsimp [x]
    omega
  have h2 : citer 2 x = 72*u+62 := by
    change collatz (citer 1 x) = _
    rw [h1, collatz_even (by omega)]
    omega
  have h3 : citer 3 x = z := by
    change collatz (citer 2 x) = _
    rw [h2, collatz_even (by omega)]
    dsimp [z]
    omega
  have hd : 2^(6*B+5) ∣ z+1 := by
    have hv : z+1 = 2^(6*B+5) := gap48Param_spec B
    rw [hv]
  have hu : u % 8 = 0 := by
    dsimp [u]
    cases B with
    | zero => decide
    | succ b => change (64 * gap48Param b + 56) % 8 = 0; omega
  refine ⟨x, by dsimp [x]; omega, ?_, ?_⟩
  · let j := 6*B+4
    have hjd : 2^j ∣ z+1 := dvd_trans (Nat.pow_dvd_pow 2 (by dsimp [j]; omega)) hd
    have hjodd := (JnextC.jiter_odd_prefix_iff (6*B+5) z).mpr hd j (by dsimp [j]; omega)
    have hjeven : JnextC.jiter (6*B+5) z % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one (JnextC.jiter (6*B+5) z) with he | ho
      · exact he
      · have hall (i : Nat) (hi : i < 6*B+6) : JnextC.jiter i z % 2 = 1 := by
          by_cases h : i = 6*B+5
          · rwa [h]
          · exact (JnextC.jiter_odd_prefix_iff (6*B+5) z).mpr hd i (by omega)
        have hbad := (JnextC.jiter_odd_prefix_iff (6*B+6) z).mp hall
        have hv : z+1 = 2^(6*B+5) := gap48Param_spec B
        have hle := Nat.le_of_dvd (show 0 < z+1 by omega) hbad
        rw [hv, show 6*B+6 = (6*B+5)+1 by omega, Nat.pow_succ] at hle
        have hpos : 0 < (2 : Nat)^(6*B+5) := Nat.two_pow_pos _
        omega
    have hn : JosephusW.jnext (JnextC.jiter j z) % 2 = 0 := hjeven
    have hfour : JnextC.jiter j z % 4 = 1 := by
      generalize JnextC.jiter j z = v at hjodd hn ⊢
      unfold JosephusW.jnext at hn
      omega
    rw [JnextC.jiter_eq_citer_two_mul_of_dvd j z hjd] at hfour
    have hz3 : z % 3 ≠ 0 := by dsimp [z]; omega
    have h3n := citer_preserves_not_mod_three (2*j) z hz3
    rw [show 12*B+11 = (2*j)+3 by dsimp [j]; omega, cadd, h3]
    omega
  · intro t ht hB
    by_cases h : t < 3
    · have ht' : t = 1 ∨ t = 2 := by omega
      rcases ht' with rfl | rfl
      · rw [h1]; omega
      · rw [h2]; omega
    · rw [show t = (t-3)+3 by omega, cadd, h3]
      exact gap48_unmarked_prefix (6*B+5) z (t-3) hd (by omega)
end CollatzBridgeNoMeet
#print axioms CollatzBridgeNoMeet.first_return_mod48_exact


namespace CollatzBridgeNoMeet
open CollatzIterate CollatzBridgeSuff

/-- 共用更小必经点和直接下降两种证书。 -/
theorem reaches_one_iff_lower_return_after_marked_filters :
    (∀ x : Nat, 0 < x → ∃ t, citer t x = 1) ↔
    (∀ x : Nat, 1 < x → (x % 12 = 1 ∨ x % 12 = 5) →
      x % 16 ≠ 1 → x % 48 ≠ 5 → x % 384 ≠ 89 → x % 384 ≠ 185 → x % 384 ≠ 329 →
      ∃ t, citer t x < x ∧ (citer t x % 12 = 1 ∨ citer t x % 12 = 5)) := by
  constructor
  · intro h x hx hm _ _ _ _ _
    exact reaches_one_iff_lower_return_mod_twelve.mp h x hx hm
  · intro h
    apply reaches_one_iff_mod_twelve.mpr
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro hm
      by_cases h1 : x = 1
      · exact ⟨0, h1⟩
      have hx : 1 < x := by rcases hm with h | h <;> omega
      by_cases h16 : x % 16 = 1
      · obtain ⟨hlt, hr⟩ := lower_return_mod_sixteen x hx h16
        obtain ⟨s, hs⟩ := ih _ hlt (Or.inl hr)
        exact ⟨s + 3, (cadd s 3 x).trans hs⟩
      by_cases h48 : x % 48 = 5
      · obtain ⟨y, hlt, hy, heq⟩ := smaller_marked_common_iterate_mod48_five x h48
        exact reaches_one_of_common_iterate x y 3 1 heq (ih y hlt (Or.inl hy))
      by_cases h89 : x % 384 = 89
      · obtain ⟨y, hlt, hy, heq⟩ := smaller_marked_common_iterate_mod384_89 x h89
        exact reaches_one_of_common_iterate x y 8 1 heq (ih y hlt hy)
      by_cases h185 : x % 384 = 185
      · obtain ⟨y, hlt, hy, heq⟩ := smaller_marked_common_iterate_mod384_185 x h185
        exact reaches_one_of_common_iterate x y 8 0 heq (ih y hlt hy)
      by_cases h329 : x % 384 = 329
      · obtain ⟨y, hlt, hy, heq⟩ := smaller_marked_common_iterate_mod384_329 x h329
        exact reaches_one_of_common_iterate x y 10 4 heq (ih y hlt hy)
      obtain ⟨t, hlt, hr⟩ := h x hx hm h16 h48 h89 h185 h329
      obtain ⟨s, hs⟩ := ih _ hlt hr
      exact ⟨s + t, (cadd s t x).trans hs⟩

end CollatzBridgeNoMeet
#print axioms CollatzBridgeNoMeet.reaches_one_iff_lower_return_after_marked_filters


namespace CollatzBridgeNoMeet
open CollatzIterate

theorem markedMerge13 (x : Nat) (hx : x % 384 = 13) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 384
  have he : x = 384 * u + 13 := by dsimp [u]; omega
  refine ⟨144 * u + 5, 4, 0, by omega, Or.inr (by omega), ?_⟩
  have h0 : collatz (384 * u + 13) = 1152 * u + 40 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (1152 * u + 40) = 576 * u + 20 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (576 * u + 20) = 288 * u + 10 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (288 * u + 10) = 144 * u + 5 := by
    rw [collatz_even (by omega)]
    omega
  change collatz (collatz (collatz (collatz (x)))) = 144 * u + 5
  rw [he, h0, h1, h2, h3]

theorem markedMerge29 (x : Nat) (hx : x % 384 = 29) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 384
  have he : x = 384 * u + 29 := by dsimp [u]; omega
  refine ⟨216 * u + 17, 6, 0, by omega, Or.inr (by omega), ?_⟩
  have h0 : collatz (384 * u + 29) = 1152 * u + 88 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (1152 * u + 88) = 576 * u + 44 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (576 * u + 44) = 288 * u + 22 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (288 * u + 22) = 144 * u + 11 := by
    rw [collatz_even (by omega)]
    omega
  have h4 : collatz (144 * u + 11) = 432 * u + 34 := by
    rw [collatz_odd (by omega)]
    omega
  have h5 : collatz (432 * u + 34) = 216 * u + 17 := by
    rw [collatz_even (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (x)))))) = 216 * u + 17
  rw [he, h0, h1, h2, h3, h4, h5]

theorem markedMerge37 (x : Nat) (hx : x % 384 = 37) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 384
  have he : x = 384 * u + 37 := by dsimp [u]; omega
  refine ⟨288 * u + 29, 6, 3, by omega, Or.inr (by omega), ?_⟩
  have h0 : collatz (384 * u + 37) = 1152 * u + 112 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (1152 * u + 112) = 576 * u + 56 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (576 * u + 56) = 288 * u + 28 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (288 * u + 28) = 144 * u + 14 := by
    rw [collatz_even (by omega)]
    omega
  have h4 : collatz (144 * u + 14) = 72 * u + 7 := by
    rw [collatz_even (by omega)]
    omega
  have h5 : collatz (72 * u + 7) = 216 * u + 22 := by
    rw [collatz_odd (by omega)]
    omega
  have h6 : collatz (288 * u + 29) = 864 * u + 88 := by
    rw [collatz_odd (by omega)]
    omega
  have h7 : collatz (864 * u + 88) = 432 * u + 44 := by
    rw [collatz_even (by omega)]
    omega
  have h8 : collatz (432 * u + 44) = 216 * u + 22 := by
    rw [collatz_even (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (x)))))) = collatz (collatz (collatz (288 * u + 29)))
  rw [he, h0, h1, h2, h3, h4, h5, h6, h7, h8]

theorem markedMerge61 (x : Nat) (hx : x % 384 = 61) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 384
  have he : x = 384 * u + 61 := by dsimp [u]; omega
  refine ⟨324 * u + 53, 8, 0, by omega, Or.inr (by omega), ?_⟩
  have h0 : collatz (384 * u + 61) = 1152 * u + 184 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (1152 * u + 184) = 576 * u + 92 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (576 * u + 92) = 288 * u + 46 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (288 * u + 46) = 144 * u + 23 := by
    rw [collatz_even (by omega)]
    omega
  have h4 : collatz (144 * u + 23) = 432 * u + 70 := by
    rw [collatz_odd (by omega)]
    omega
  have h5 : collatz (432 * u + 70) = 216 * u + 35 := by
    rw [collatz_even (by omega)]
    omega
  have h6 : collatz (216 * u + 35) = 648 * u + 106 := by
    rw [collatz_odd (by omega)]
    omega
  have h7 : collatz (648 * u + 106) = 324 * u + 53 := by
    rw [collatz_even (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (x)))))))) = 324 * u + 53
  rw [he, h0, h1, h2, h3, h4, h5, h6, h7]

theorem markedMerge73 (x : Nat) (hx : x % 384 = 73) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 384
  have he : x = 384 * u + 73 := by dsimp [u]; omega
  refine ⟨216 * u + 41, 10, 4, by omega, Or.inr (by omega), ?_⟩
  have h0 : collatz (384 * u + 73) = 1152 * u + 220 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (1152 * u + 220) = 576 * u + 110 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (576 * u + 110) = 288 * u + 55 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (288 * u + 55) = 864 * u + 166 := by
    rw [collatz_odd (by omega)]
    omega
  have h4 : collatz (864 * u + 166) = 432 * u + 83 := by
    rw [collatz_even (by omega)]
    omega
  have h5 : collatz (432 * u + 83) = 1296 * u + 250 := by
    rw [collatz_odd (by omega)]
    omega
  have h6 : collatz (1296 * u + 250) = 648 * u + 125 := by
    rw [collatz_even (by omega)]
    omega
  have h7 : collatz (648 * u + 125) = 1944 * u + 376 := by
    rw [collatz_odd (by omega)]
    omega
  have h8 : collatz (1944 * u + 376) = 972 * u + 188 := by
    rw [collatz_even (by omega)]
    omega
  have h9 : collatz (972 * u + 188) = 486 * u + 94 := by
    rw [collatz_even (by omega)]
    omega
  have h10 : collatz (216 * u + 41) = 648 * u + 124 := by
    rw [collatz_odd (by omega)]
    omega
  have h11 : collatz (648 * u + 124) = 324 * u + 62 := by
    rw [collatz_even (by omega)]
    omega
  have h12 : collatz (324 * u + 62) = 162 * u + 31 := by
    rw [collatz_even (by omega)]
    omega
  have h13 : collatz (162 * u + 31) = 486 * u + 94 := by
    rw [collatz_odd (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (x)))))))))) = collatz (collatz (collatz (collatz (216 * u + 41))))
  rw [he, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]

theorem markedMerge77 (x : Nat) (hx : x % 384 = 77) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 384
  have he : x = 384 * u + 77 := by dsimp [u]; omega
  refine ⟨144 * u + 29, 4, 0, by omega, Or.inr (by omega), ?_⟩
  have h0 : collatz (384 * u + 77) = 1152 * u + 232 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (1152 * u + 232) = 576 * u + 116 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (576 * u + 116) = 288 * u + 58 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (288 * u + 58) = 144 * u + 29 := by
    rw [collatz_even (by omega)]
    omega
  change collatz (collatz (collatz (collatz (x)))) = 144 * u + 29
  rw [he, h0, h1, h2, h3]

theorem markedMerge85 (x : Nat) (hx : x % 384 = 85) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 384
  have he : x = 384 * u + 85 := by dsimp [u]; omega
  refine ⟨24 * u + 5, 5, 1, by omega, Or.inr (by omega), ?_⟩
  have h0 : collatz (384 * u + 85) = 1152 * u + 256 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (1152 * u + 256) = 576 * u + 128 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (576 * u + 128) = 288 * u + 64 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (288 * u + 64) = 144 * u + 32 := by
    rw [collatz_even (by omega)]
    omega
  have h4 : collatz (144 * u + 32) = 72 * u + 16 := by
    rw [collatz_even (by omega)]
    omega
  have h5 : collatz (24 * u + 5) = 72 * u + 16 := by
    rw [collatz_odd (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (x))))) = collatz (24 * u + 5)
  rw [he, h0, h1, h2, h3, h4, h5]

theorem markedMerge109 (x : Nat) (hx : x % 384 = 109) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 384
  have he : x = 384 * u + 109 := by dsimp [u]; omega
  refine ⟨144 * u + 41, 4, 0, by omega, Or.inr (by omega), ?_⟩
  have h0 : collatz (384 * u + 109) = 1152 * u + 328 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (1152 * u + 328) = 576 * u + 164 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (576 * u + 164) = 288 * u + 82 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (288 * u + 82) = 144 * u + 41 := by
    rw [collatz_even (by omega)]
    omega
  change collatz (collatz (collatz (collatz (x)))) = 144 * u + 41
  rw [he, h0, h1, h2, h3]

theorem markedMerge133 (x : Nat) (hx : x % 384 = 133) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 384
  have he : x = 384 * u + 133 := by dsimp [u]; omega
  refine ⟨72 * u + 25, 5, 0, by omega, Or.inl (by omega), ?_⟩
  have h0 : collatz (384 * u + 133) = 1152 * u + 400 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (1152 * u + 400) = 576 * u + 200 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (576 * u + 200) = 288 * u + 100 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (288 * u + 100) = 144 * u + 50 := by
    rw [collatz_even (by omega)]
    omega
  have h4 : collatz (144 * u + 50) = 72 * u + 25 := by
    rw [collatz_even (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (x))))) = 72 * u + 25
  rw [he, h0, h1, h2, h3, h4]

theorem markedMerge157 (x : Nat) (hx : x % 384 = 157) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 384
  have he : x = 384 * u + 157 := by dsimp [u]; omega
  refine ⟨216 * u + 89, 6, 0, by omega, Or.inr (by omega), ?_⟩
  have h0 : collatz (384 * u + 157) = 1152 * u + 472 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (1152 * u + 472) = 576 * u + 236 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (576 * u + 236) = 288 * u + 118 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (288 * u + 118) = 144 * u + 59 := by
    rw [collatz_even (by omega)]
    omega
  have h4 : collatz (144 * u + 59) = 432 * u + 178 := by
    rw [collatz_odd (by omega)]
    omega
  have h5 : collatz (432 * u + 178) = 216 * u + 89 := by
    rw [collatz_even (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (x)))))) = 216 * u + 89
  rw [he, h0, h1, h2, h3, h4, h5]

theorem markedMerge173 (x : Nat) (hx : x % 384 = 173) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 384
  have he : x = 384 * u + 173 := by dsimp [u]; omega
  refine ⟨144 * u + 65, 4, 0, by omega, Or.inr (by omega), ?_⟩
  have h0 : collatz (384 * u + 173) = 1152 * u + 520 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (1152 * u + 520) = 576 * u + 260 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (576 * u + 260) = 288 * u + 130 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (288 * u + 130) = 144 * u + 65 := by
    rw [collatz_even (by omega)]
    omega
  change collatz (collatz (collatz (collatz (x)))) = 144 * u + 65
  rw [he, h0, h1, h2, h3]

theorem markedMerge181 (x : Nat) (hx : x % 384 = 181) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 384
  have he : x = 384 * u + 181 := by dsimp [u]; omega
  refine ⟨36 * u + 17, 6, 0, by omega, Or.inr (by omega), ?_⟩
  have h0 : collatz (384 * u + 181) = 1152 * u + 544 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (1152 * u + 544) = 576 * u + 272 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (576 * u + 272) = 288 * u + 136 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (288 * u + 136) = 144 * u + 68 := by
    rw [collatz_even (by omega)]
    omega
  have h4 : collatz (144 * u + 68) = 72 * u + 34 := by
    rw [collatz_even (by omega)]
    omega
  have h5 : collatz (72 * u + 34) = 36 * u + 17 := by
    rw [collatz_even (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (x)))))) = 36 * u + 17
  rw [he, h0, h1, h2, h3, h4, h5]

theorem markedMerge205 (x : Nat) (hx : x % 384 = 205) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 384
  have he : x = 384 * u + 205 := by dsimp [u]; omega
  refine ⟨144 * u + 77, 4, 0, by omega, Or.inr (by omega), ?_⟩
  have h0 : collatz (384 * u + 205) = 1152 * u + 616 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (1152 * u + 616) = 576 * u + 308 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (576 * u + 308) = 288 * u + 154 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (288 * u + 154) = 144 * u + 77 := by
    rw [collatz_even (by omega)]
    omega
  change collatz (collatz (collatz (collatz (x)))) = 144 * u + 77
  rw [he, h0, h1, h2, h3]

theorem markedMerge217 (x : Nat) (hx : x % 384 = 217) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 384
  have he : x = 384 * u + 217 := by dsimp [u]; omega
  refine ⟨108 * u + 61, 8, 1, by omega, Or.inl (by omega), ?_⟩
  have h0 : collatz (384 * u + 217) = 1152 * u + 652 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (1152 * u + 652) = 576 * u + 326 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (576 * u + 326) = 288 * u + 163 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (288 * u + 163) = 864 * u + 490 := by
    rw [collatz_odd (by omega)]
    omega
  have h4 : collatz (864 * u + 490) = 432 * u + 245 := by
    rw [collatz_even (by omega)]
    omega
  have h5 : collatz (432 * u + 245) = 1296 * u + 736 := by
    rw [collatz_odd (by omega)]
    omega
  have h6 : collatz (1296 * u + 736) = 648 * u + 368 := by
    rw [collatz_even (by omega)]
    omega
  have h7 : collatz (648 * u + 368) = 324 * u + 184 := by
    rw [collatz_even (by omega)]
    omega
  have h8 : collatz (108 * u + 61) = 324 * u + 184 := by
    rw [collatz_odd (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (x)))))))) = collatz (108 * u + 61)
  rw [he, h0, h1, h2, h3, h4, h5, h6, h7, h8]

theorem markedMerge221 (x : Nat) (hx : x % 384 = 221) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 384
  have he : x = 384 * u + 221 := by dsimp [u]; omega
  refine ⟨216 * u + 125, 6, 0, by omega, Or.inr (by omega), ?_⟩
  have h0 : collatz (384 * u + 221) = 1152 * u + 664 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (1152 * u + 664) = 576 * u + 332 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (576 * u + 332) = 288 * u + 166 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (288 * u + 166) = 144 * u + 83 := by
    rw [collatz_even (by omega)]
    omega
  have h4 : collatz (144 * u + 83) = 432 * u + 250 := by
    rw [collatz_odd (by omega)]
    omega
  have h5 : collatz (432 * u + 250) = 216 * u + 125 := by
    rw [collatz_even (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (x)))))) = 216 * u + 125
  rw [he, h0, h1, h2, h3, h4, h5]

theorem markedMerge229 (x : Nat) (hx : x % 384 = 229) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 384
  have he : x = 384 * u + 229 := by dsimp [u]; omega
  refine ⟨288 * u + 173, 6, 3, by omega, Or.inr (by omega), ?_⟩
  have h0 : collatz (384 * u + 229) = 1152 * u + 688 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (1152 * u + 688) = 576 * u + 344 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (576 * u + 344) = 288 * u + 172 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (288 * u + 172) = 144 * u + 86 := by
    rw [collatz_even (by omega)]
    omega
  have h4 : collatz (144 * u + 86) = 72 * u + 43 := by
    rw [collatz_even (by omega)]
    omega
  have h5 : collatz (72 * u + 43) = 216 * u + 130 := by
    rw [collatz_odd (by omega)]
    omega
  have h6 : collatz (288 * u + 173) = 864 * u + 520 := by
    rw [collatz_odd (by omega)]
    omega
  have h7 : collatz (864 * u + 520) = 432 * u + 260 := by
    rw [collatz_even (by omega)]
    omega
  have h8 : collatz (432 * u + 260) = 216 * u + 130 := by
    rw [collatz_even (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (x)))))) = collatz (collatz (collatz (288 * u + 173)))
  rw [he, h0, h1, h2, h3, h4, h5, h6, h7, h8]

theorem markedMerge269 (x : Nat) (hx : x % 384 = 269) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 384
  have he : x = 384 * u + 269 := by dsimp [u]; omega
  refine ⟨144 * u + 101, 4, 0, by omega, Or.inr (by omega), ?_⟩
  have h0 : collatz (384 * u + 269) = 1152 * u + 808 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (1152 * u + 808) = 576 * u + 404 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (576 * u + 404) = 288 * u + 202 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (288 * u + 202) = 144 * u + 101 := by
    rw [collatz_even (by omega)]
    omega
  change collatz (collatz (collatz (collatz (x)))) = 144 * u + 101
  rw [he, h0, h1, h2, h3]

theorem markedMerge277 (x : Nat) (hx : x % 384 = 277) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 384
  have he : x = 384 * u + 277 := by dsimp [u]; omega
  refine ⟨24 * u + 17, 5, 1, by omega, Or.inr (by omega), ?_⟩
  have h0 : collatz (384 * u + 277) = 1152 * u + 832 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (1152 * u + 832) = 576 * u + 416 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (576 * u + 416) = 288 * u + 208 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (288 * u + 208) = 144 * u + 104 := by
    rw [collatz_even (by omega)]
    omega
  have h4 : collatz (144 * u + 104) = 72 * u + 52 := by
    rw [collatz_even (by omega)]
    omega
  have h5 : collatz (24 * u + 17) = 72 * u + 52 := by
    rw [collatz_odd (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (x))))) = collatz (24 * u + 17)
  rw [he, h0, h1, h2, h3, h4, h5]

theorem markedMerge301 (x : Nat) (hx : x % 384 = 301) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 384
  have he : x = 384 * u + 301 := by dsimp [u]; omega
  refine ⟨144 * u + 113, 4, 0, by omega, Or.inr (by omega), ?_⟩
  have h0 : collatz (384 * u + 301) = 1152 * u + 904 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (1152 * u + 904) = 576 * u + 452 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (576 * u + 452) = 288 * u + 226 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (288 * u + 226) = 144 * u + 113 := by
    rw [collatz_even (by omega)]
    omega
  change collatz (collatz (collatz (collatz (x)))) = 144 * u + 113
  rw [he, h0, h1, h2, h3]

theorem markedMerge313 (x : Nat) (hx : x % 384 = 313) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 384
  have he : x = 384 * u + 313 := by dsimp [u]; omega
  refine ⟨324 * u + 265, 8, 0, by omega, Or.inl (by omega), ?_⟩
  have h0 : collatz (384 * u + 313) = 1152 * u + 940 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (1152 * u + 940) = 576 * u + 470 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (576 * u + 470) = 288 * u + 235 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (288 * u + 235) = 864 * u + 706 := by
    rw [collatz_odd (by omega)]
    omega
  have h4 : collatz (864 * u + 706) = 432 * u + 353 := by
    rw [collatz_even (by omega)]
    omega
  have h5 : collatz (432 * u + 353) = 1296 * u + 1060 := by
    rw [collatz_odd (by omega)]
    omega
  have h6 : collatz (1296 * u + 1060) = 648 * u + 530 := by
    rw [collatz_even (by omega)]
    omega
  have h7 : collatz (648 * u + 530) = 324 * u + 265 := by
    rw [collatz_even (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (x)))))))) = 324 * u + 265
  rw [he, h0, h1, h2, h3, h4, h5, h6, h7]

theorem markedMerge317 (x : Nat) (hx : x % 384 = 317) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 384
  have he : x = 384 * u + 317 := by dsimp [u]; omega
  refine ⟨324 * u + 269, 8, 0, by omega, Or.inr (by omega), ?_⟩
  have h0 : collatz (384 * u + 317) = 1152 * u + 952 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (1152 * u + 952) = 576 * u + 476 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (576 * u + 476) = 288 * u + 238 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (288 * u + 238) = 144 * u + 119 := by
    rw [collatz_even (by omega)]
    omega
  have h4 : collatz (144 * u + 119) = 432 * u + 358 := by
    rw [collatz_odd (by omega)]
    omega
  have h5 : collatz (432 * u + 358) = 216 * u + 179 := by
    rw [collatz_even (by omega)]
    omega
  have h6 : collatz (216 * u + 179) = 648 * u + 538 := by
    rw [collatz_odd (by omega)]
    omega
  have h7 : collatz (648 * u + 538) = 324 * u + 269 := by
    rw [collatz_even (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (x)))))))) = 324 * u + 269
  rw [he, h0, h1, h2, h3, h4, h5, h6, h7]

theorem markedMerge325 (x : Nat) (hx : x % 384 = 325) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 384
  have he : x = 384 * u + 325 := by dsimp [u]; omega
  refine ⟨72 * u + 61, 5, 0, by omega, Or.inl (by omega), ?_⟩
  have h0 : collatz (384 * u + 325) = 1152 * u + 976 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (1152 * u + 976) = 576 * u + 488 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (576 * u + 488) = 288 * u + 244 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (288 * u + 244) = 144 * u + 122 := by
    rw [collatz_even (by omega)]
    omega
  have h4 : collatz (144 * u + 122) = 72 * u + 61 := by
    rw [collatz_even (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (x))))) = 72 * u + 61
  rw [he, h0, h1, h2, h3, h4]

theorem markedMerge349 (x : Nat) (hx : x % 384 = 349) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 384
  have he : x = 384 * u + 349 := by dsimp [u]; omega
  refine ⟨216 * u + 197, 6, 0, by omega, Or.inr (by omega), ?_⟩
  have h0 : collatz (384 * u + 349) = 1152 * u + 1048 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (1152 * u + 1048) = 576 * u + 524 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (576 * u + 524) = 288 * u + 262 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (288 * u + 262) = 144 * u + 131 := by
    rw [collatz_even (by omega)]
    omega
  have h4 : collatz (144 * u + 131) = 432 * u + 394 := by
    rw [collatz_odd (by omega)]
    omega
  have h5 : collatz (432 * u + 394) = 216 * u + 197 := by
    rw [collatz_even (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (x)))))) = 216 * u + 197
  rw [he, h0, h1, h2, h3, h4, h5]

theorem markedMerge365 (x : Nat) (hx : x % 384 = 365) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 384
  have he : x = 384 * u + 365 := by dsimp [u]; omega
  refine ⟨144 * u + 137, 4, 0, by omega, Or.inr (by omega), ?_⟩
  have h0 : collatz (384 * u + 365) = 1152 * u + 1096 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (1152 * u + 1096) = 576 * u + 548 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (576 * u + 548) = 288 * u + 274 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (288 * u + 274) = 144 * u + 137 := by
    rw [collatz_even (by omega)]
    omega
  change collatz (collatz (collatz (collatz (x)))) = 144 * u + 137
  rw [he, h0, h1, h2, h3]

end CollatzBridgeNoMeet
#print axioms CollatzBridgeNoMeet.markedMerge13
#print axioms CollatzBridgeNoMeet.markedMerge29
#print axioms CollatzBridgeNoMeet.markedMerge37
#print axioms CollatzBridgeNoMeet.markedMerge61
#print axioms CollatzBridgeNoMeet.markedMerge73
#print axioms CollatzBridgeNoMeet.markedMerge77
#print axioms CollatzBridgeNoMeet.markedMerge85
#print axioms CollatzBridgeNoMeet.markedMerge109
#print axioms CollatzBridgeNoMeet.markedMerge133
#print axioms CollatzBridgeNoMeet.markedMerge157
#print axioms CollatzBridgeNoMeet.markedMerge173
#print axioms CollatzBridgeNoMeet.markedMerge181
#print axioms CollatzBridgeNoMeet.markedMerge205
#print axioms CollatzBridgeNoMeet.markedMerge217
#print axioms CollatzBridgeNoMeet.markedMerge221
#print axioms CollatzBridgeNoMeet.markedMerge229
#print axioms CollatzBridgeNoMeet.markedMerge269
#print axioms CollatzBridgeNoMeet.markedMerge277
#print axioms CollatzBridgeNoMeet.markedMerge301
#print axioms CollatzBridgeNoMeet.markedMerge313
#print axioms CollatzBridgeNoMeet.markedMerge317
#print axioms CollatzBridgeNoMeet.markedMerge325
#print axioms CollatzBridgeNoMeet.markedMerge349
#print axioms CollatzBridgeNoMeet.markedMerge365

namespace CollatzBridgeNoMeet
open CollatzIterate CollatzBridgeSuff

def remainingMarkedMod384 : List Nat := [25, 41, 121, 125, 137, 169, 233, 253, 265, 281, 361, 373, 377]

private def coveredMarkedMod384 : List Nat := [89, 185, 329, 13, 29, 37, 61, 73, 77, 85, 109, 133, 157, 173, 181, 205, 217, 221, 229, 269, 277, 301, 313, 317, 325, 349, 365]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem remaining_mod384_table : ∀ r : Fin 384,
    (r.val % 12 = 1 ∨ r.val % 12 = 5) → r.val % 16 ≠ 1 → r.val % 48 ≠ 5 →
    r.val ∉ coveredMarkedMod384 → r.val ∈ remainingMarkedMod384 := by decide

/-- 猜想等价于为剩下的十三个余数类构造更小必经点。 -/
theorem reaches_one_iff_lower_return_remaining_mod384 :
    (∀ x : Nat, 0 < x → ∃ t, citer t x = 1) ↔
    (∀ x : Nat, 1 < x → (x % 12 = 1 ∨ x % 12 = 5) →
      x % 384 ∈ remainingMarkedMod384 →
      ∃ t, citer t x < x ∧ (citer t x % 12 = 1 ∨ citer t x % 12 = 5)) := by
  constructor
  · intro h x hx hm _
    exact reaches_one_iff_lower_return_mod_twelve.mp h x hx hm
  · intro h
    apply reaches_one_iff_mod_twelve.mpr
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro hm
      by_cases h1 : x = 1
      · exact ⟨0, h1⟩
      have hx : 1 < x := by rcases hm with h | h <;> omega
      by_cases h16 : x % 16 = 1
      · obtain ⟨hlt, hr⟩ := lower_return_mod_sixteen x hx h16
        obtain ⟨s, hs⟩ := ih _ hlt (Or.inl hr)
        exact ⟨s + 3, (cadd s 3 x).trans hs⟩
      by_cases h48 : x % 48 = 5
      · obtain ⟨y, hlt, hy, heq⟩ := smaller_marked_common_iterate_mod48_five x h48
        exact reaches_one_of_common_iterate x y 3 1 heq (ih y hlt (Or.inl hy))
      by_cases h89 : x % 384 = 89
      · obtain ⟨y, hlt, hy, heq⟩ := smaller_marked_common_iterate_mod384_89 x h89
        exact reaches_one_of_common_iterate x y 8 1 heq (ih y hlt hy)
      by_cases h185 : x % 384 = 185
      · obtain ⟨y, hlt, hy, heq⟩ := smaller_marked_common_iterate_mod384_185 x h185
        exact reaches_one_of_common_iterate x y 8 0 heq (ih y hlt hy)
      by_cases h329 : x % 384 = 329
      · obtain ⟨y, hlt, hy, heq⟩ := smaller_marked_common_iterate_mod384_329 x h329
        exact reaches_one_of_common_iterate x y 10 4 heq (ih y hlt hy)
      by_cases h13 : x % 384 = 13
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge13 x h13
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h29 : x % 384 = 29
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge29 x h29
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h37 : x % 384 = 37
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge37 x h37
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h61 : x % 384 = 61
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge61 x h61
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h73 : x % 384 = 73
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge73 x h73
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h77 : x % 384 = 77
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge77 x h77
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h85 : x % 384 = 85
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge85 x h85
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h109 : x % 384 = 109
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge109 x h109
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h133 : x % 384 = 133
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge133 x h133
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h157 : x % 384 = 157
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge157 x h157
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h173 : x % 384 = 173
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge173 x h173
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h181 : x % 384 = 181
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge181 x h181
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h205 : x % 384 = 205
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge205 x h205
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h217 : x % 384 = 217
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge217 x h217
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h221 : x % 384 = 221
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge221 x h221
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h229 : x % 384 = 229
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge229 x h229
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h269 : x % 384 = 269
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge269 x h269
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h277 : x % 384 = 277
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge277 x h277
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h301 : x % 384 = 301
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge301 x h301
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h313 : x % 384 = 313
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge313 x h313
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h317 : x % 384 = 317
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge317 x h317
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h325 : x % 384 = 325
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge325 x h325
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h349 : x % 384 = 349
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge349 x h349
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h365 : x % 384 = 365
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge365 x h365
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      have hx12 : (x % 384) % 12 = x % 12 := Nat.mod_mod_of_dvd x (by decide)
      have hx16 : (x % 384) % 16 = x % 16 := Nat.mod_mod_of_dvd x (by decide)
      have hx48 : (x % 384) % 48 = x % 48 := Nat.mod_mod_of_dvd x (by decide)
      have hr0 := remaining_mod384_table ⟨x % 384, Nat.mod_lt x (by decide)⟩
      simp only [hx12, hx16, hx48] at hr0
      have hcovered : x % 384 ∉ coveredMarkedMod384 := by
        simp [coveredMarkedMod384, h89, h185, h329, h13, h29, h37, h61, h73, h77, h85, h109, h133, h157, h173, h181, h205, h217, h221, h229, h269, h277, h301, h313, h317, h325, h349, h365]
      have hr : x % 384 ∈ remainingMarkedMod384 := hr0 hm h16 h48 hcovered
      obtain ⟨t, hlt, hr⟩ := h x hx hm hr
      obtain ⟨s, hs⟩ := ih _ hlt hr
      exact ⟨s + t, (cadd s t x).trans hs⟩

end CollatzBridgeNoMeet
#print axioms CollatzBridgeNoMeet.reaches_one_iff_lower_return_remaining_mod384

namespace CollatzBridgeNoMeet
open CollatzIterate CollatzBridgeSuff

private theorem markedMerge768_409 (x : Nat) (hx : x % 768 = 409) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 768
  have he : x = 768 * u + 409 := by dsimp [u]; omega
  refine ⟨324 * u + 173, 9, 0, by omega, Or.inr (by omega), ?_⟩
  have h0 : collatz (768 * u + 409) = 2304 * u + 1228 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (2304 * u + 1228) = 1152 * u + 614 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (1152 * u + 614) = 576 * u + 307 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (576 * u + 307) = 1728 * u + 922 := by
    rw [collatz_odd (by omega)]
    omega
  have h4 : collatz (1728 * u + 922) = 864 * u + 461 := by
    rw [collatz_even (by omega)]
    omega
  have h5 : collatz (864 * u + 461) = 2592 * u + 1384 := by
    rw [collatz_odd (by omega)]
    omega
  have h6 : collatz (2592 * u + 1384) = 1296 * u + 692 := by
    rw [collatz_even (by omega)]
    omega
  have h7 : collatz (1296 * u + 692) = 648 * u + 346 := by
    rw [collatz_even (by omega)]
    omega
  have h8 : collatz (648 * u + 346) = 324 * u + 173 := by
    rw [collatz_even (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (x))))))))) = 324 * u + 173
  rw [he, h0, h1, h2, h3, h4, h5, h6, h7, h8]

private theorem markedMerge768_617 (x : Nat) (hx : x % 768 = 617) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 768
  have he : x = 768 * u + 617 := by dsimp [u]; omega
  refine ⟨648 * u + 521, 12, 4, by omega, Or.inr (by omega), ?_⟩
  have h0 : collatz (768 * u + 617) = 2304 * u + 1852 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (2304 * u + 1852) = 1152 * u + 926 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (1152 * u + 926) = 576 * u + 463 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (576 * u + 463) = 1728 * u + 1390 := by
    rw [collatz_odd (by omega)]
    omega
  have h4 : collatz (1728 * u + 1390) = 864 * u + 695 := by
    rw [collatz_even (by omega)]
    omega
  have h5 : collatz (864 * u + 695) = 2592 * u + 2086 := by
    rw [collatz_odd (by omega)]
    omega
  have h6 : collatz (2592 * u + 2086) = 1296 * u + 1043 := by
    rw [collatz_even (by omega)]
    omega
  have h7 : collatz (1296 * u + 1043) = 3888 * u + 3130 := by
    rw [collatz_odd (by omega)]
    omega
  have h8 : collatz (3888 * u + 3130) = 1944 * u + 1565 := by
    rw [collatz_even (by omega)]
    omega
  have h9 : collatz (1944 * u + 1565) = 5832 * u + 4696 := by
    rw [collatz_odd (by omega)]
    omega
  have h10 : collatz (5832 * u + 4696) = 2916 * u + 2348 := by
    rw [collatz_even (by omega)]
    omega
  have h11 : collatz (2916 * u + 2348) = 1458 * u + 1174 := by
    rw [collatz_even (by omega)]
    omega
  have h12 : collatz (648 * u + 521) = 1944 * u + 1564 := by
    rw [collatz_odd (by omega)]
    omega
  have h13 : collatz (1944 * u + 1564) = 972 * u + 782 := by
    rw [collatz_even (by omega)]
    omega
  have h14 : collatz (972 * u + 782) = 486 * u + 391 := by
    rw [collatz_even (by omega)]
    omega
  have h15 : collatz (486 * u + 391) = 1458 * u + 1174 := by
    rw [collatz_odd (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (x)))))))))))) = collatz (collatz (collatz (collatz (648 * u + 521))))
  rw [he, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

private theorem markedMerge768_665 (x : Nat) (hx : x % 768 = 665) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 768
  have he : x = 768 * u + 665 := by dsimp [u]; omega
  refine ⟨324 * u + 281, 9, 0, by omega, Or.inr (by omega), ?_⟩
  have h0 : collatz (768 * u + 665) = 2304 * u + 1996 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (2304 * u + 1996) = 1152 * u + 998 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (1152 * u + 998) = 576 * u + 499 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (576 * u + 499) = 1728 * u + 1498 := by
    rw [collatz_odd (by omega)]
    omega
  have h4 : collatz (1728 * u + 1498) = 864 * u + 749 := by
    rw [collatz_even (by omega)]
    omega
  have h5 : collatz (864 * u + 749) = 2592 * u + 2248 := by
    rw [collatz_odd (by omega)]
    omega
  have h6 : collatz (2592 * u + 2248) = 1296 * u + 1124 := by
    rw [collatz_even (by omega)]
    omega
  have h7 : collatz (1296 * u + 1124) = 648 * u + 562 := by
    rw [collatz_even (by omega)]
    omega
  have h8 : collatz (648 * u + 562) = 324 * u + 281 := by
    rw [collatz_even (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (x))))))))) = 324 * u + 281
  rw [he, h0, h1, h2, h3, h4, h5, h6, h7, h8]

private theorem markedMerge768_361 (x : Nat) (hx : x % 768 = 361) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 768
  have he : x = 768 * u + 361 := by dsimp [u]; omega
  refine ⟨648 * u + 305, 12, 4, by omega, Or.inr (by omega), ?_⟩
  have h0 : collatz (768 * u + 361) = 2304 * u + 1084 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (2304 * u + 1084) = 1152 * u + 542 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (1152 * u + 542) = 576 * u + 271 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (576 * u + 271) = 1728 * u + 814 := by
    rw [collatz_odd (by omega)]
    omega
  have h4 : collatz (1728 * u + 814) = 864 * u + 407 := by
    rw [collatz_even (by omega)]
    omega
  have h5 : collatz (864 * u + 407) = 2592 * u + 1222 := by
    rw [collatz_odd (by omega)]
    omega
  have h6 : collatz (2592 * u + 1222) = 1296 * u + 611 := by
    rw [collatz_even (by omega)]
    omega
  have h7 : collatz (1296 * u + 611) = 3888 * u + 1834 := by
    rw [collatz_odd (by omega)]
    omega
  have h8 : collatz (3888 * u + 1834) = 1944 * u + 917 := by
    rw [collatz_even (by omega)]
    omega
  have h9 : collatz (1944 * u + 917) = 5832 * u + 2752 := by
    rw [collatz_odd (by omega)]
    omega
  have h10 : collatz (5832 * u + 2752) = 2916 * u + 1376 := by
    rw [collatz_even (by omega)]
    omega
  have h11 : collatz (2916 * u + 1376) = 1458 * u + 688 := by
    rw [collatz_even (by omega)]
    omega
  have h12 : collatz (648 * u + 305) = 1944 * u + 916 := by
    rw [collatz_odd (by omega)]
    omega
  have h13 : collatz (1944 * u + 916) = 972 * u + 458 := by
    rw [collatz_even (by omega)]
    omega
  have h14 : collatz (972 * u + 458) = 486 * u + 229 := by
    rw [collatz_even (by omega)]
    omega
  have h15 : collatz (486 * u + 229) = 1458 * u + 688 := by
    rw [collatz_odd (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (x)))))))))))) = collatz (collatz (collatz (collatz (648 * u + 305))))
  rw [he, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

private theorem markedMerge768_373 (x : Nat) (hx : x % 768 = 373) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 768
  have he : x = 768 * u + 373 := by dsimp [u]; omega
  refine ⟨108 * u + 53, 8, 0, by omega, Or.inr (by omega), ?_⟩
  have h0 : collatz (768 * u + 373) = 2304 * u + 1120 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (2304 * u + 1120) = 1152 * u + 560 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (1152 * u + 560) = 576 * u + 280 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (576 * u + 280) = 288 * u + 140 := by
    rw [collatz_even (by omega)]
    omega
  have h4 : collatz (288 * u + 140) = 144 * u + 70 := by
    rw [collatz_even (by omega)]
    omega
  have h5 : collatz (144 * u + 70) = 72 * u + 35 := by
    rw [collatz_even (by omega)]
    omega
  have h6 : collatz (72 * u + 35) = 216 * u + 106 := by
    rw [collatz_odd (by omega)]
    omega
  have h7 : collatz (216 * u + 106) = 108 * u + 53 := by
    rw [collatz_even (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (x)))))))) = 108 * u + 53
  rw [he, h0, h1, h2, h3, h4, h5, h6, h7]

def remainingMarkedMod768 : List Nat := [25, 41, 425, 121, 505, 125, 509, 137, 521, 169, 553, 233, 253, 637, 265, 649, 281, 745, 757, 377, 761]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem remaining_mod768_table : ∀ r : Fin 768,
    r.val % 384 ∈ remainingMarkedMod384 →
    r.val ≠ 409 →
    r.val ≠ 617 →
    r.val ≠ 665 →
    r.val ≠ 361 →
    r.val ≠ 373 →
    r.val ∈ remainingMarkedMod768 := by decide

theorem reaches_one_iff_lower_return_remaining_mod768 :
    (∀ x : Nat, 0 < x → ∃ t, citer t x = 1) ↔
    (∀ x : Nat, 1 < x → (x % 12 = 1 ∨ x % 12 = 5) →
      x % 768 ∈ remainingMarkedMod768 →
      ∃ t, citer t x < x ∧ (citer t x % 12 = 1 ∨ citer t x % 12 = 5)) := by
  constructor
  · intro h x hx hm _
    exact reaches_one_iff_lower_return_mod_twelve.mp h x hx hm
  · intro h
    apply reaches_one_iff_mod_twelve.mpr
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro hm
      by_cases h1 : x = 1
      · exact ⟨0, h1⟩
      have hx : 1 < x := by rcases hm with h | h <;> omega
      by_cases h16 : x % 16 = 1
      · obtain ⟨hlt, hr⟩ := lower_return_mod_sixteen x hx h16
        obtain ⟨s, hs⟩ := ih _ hlt (Or.inl hr)
        exact ⟨s + 3, (cadd s 3 x).trans hs⟩
      by_cases h48 : x % 48 = 5
      · obtain ⟨y, hlt, hy, heq⟩ := smaller_marked_common_iterate_mod48_five x h48
        exact reaches_one_of_common_iterate x y 3 1 heq (ih y hlt (Or.inl hy))
      by_cases h89 : x % 384 = 89
      · obtain ⟨y, hlt, hy, heq⟩ := smaller_marked_common_iterate_mod384_89 x h89
        exact reaches_one_of_common_iterate x y 8 1 heq (ih y hlt hy)
      by_cases h185 : x % 384 = 185
      · obtain ⟨y, hlt, hy, heq⟩ := smaller_marked_common_iterate_mod384_185 x h185
        exact reaches_one_of_common_iterate x y 8 0 heq (ih y hlt hy)
      by_cases h329 : x % 384 = 329
      · obtain ⟨y, hlt, hy, heq⟩ := smaller_marked_common_iterate_mod384_329 x h329
        exact reaches_one_of_common_iterate x y 10 4 heq (ih y hlt hy)
      by_cases h13 : x % 384 = 13
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge13 x h13
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h29 : x % 384 = 29
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge29 x h29
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h37 : x % 384 = 37
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge37 x h37
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h61 : x % 384 = 61
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge61 x h61
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h73 : x % 384 = 73
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge73 x h73
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h77 : x % 384 = 77
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge77 x h77
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h85 : x % 384 = 85
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge85 x h85
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h109 : x % 384 = 109
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge109 x h109
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h133 : x % 384 = 133
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge133 x h133
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h157 : x % 384 = 157
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge157 x h157
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h173 : x % 384 = 173
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge173 x h173
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h181 : x % 384 = 181
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge181 x h181
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h205 : x % 384 = 205
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge205 x h205
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h217 : x % 384 = 217
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge217 x h217
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h221 : x % 384 = 221
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge221 x h221
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h229 : x % 384 = 229
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge229 x h229
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h269 : x % 384 = 269
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge269 x h269
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h277 : x % 384 = 277
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge277 x h277
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h301 : x % 384 = 301
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge301 x h301
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h313 : x % 384 = 313
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge313 x h313
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h317 : x % 384 = 317
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge317 x h317
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h325 : x % 384 = 325
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge325 x h325
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h349 : x % 384 = 349
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge349 x h349
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h365 : x % 384 = 365
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge365 x h365
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      have hx12 : (x % 384) % 12 = x % 12 := Nat.mod_mod_of_dvd x (by decide)
      have hx16 : (x % 384) % 16 = x % 16 := Nat.mod_mod_of_dvd x (by decide)
      have hx48 : (x % 384) % 48 = x % 48 := Nat.mod_mod_of_dvd x (by decide)
      have hr0 := remaining_mod384_table ⟨x % 384, Nat.mod_lt x (by decide)⟩
      simp only [hx12, hx16, hx48] at hr0
      have hcovered : x % 384 ∉ coveredMarkedMod384 := by
        simp [coveredMarkedMod384, h89, h185, h329, h13, h29, h37, h61, h73, h77, h85, h109, h133, h157, h173, h181, h205, h217, h221, h229, h269, h277, h301, h313, h317, h325, h349, h365]
      have hr : x % 384 ∈ remainingMarkedMod384 := hr0 hm h16 h48 hcovered
      by_cases hd409 : x % 768 = 409
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge768_409 x hd409
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hd617 : x % 768 = 617
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge768_617 x hd617
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hd665 : x % 768 = 665
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge768_665 x hd665
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hd361 : x % 768 = 361
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge768_361 x hd361
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hd373 : x % 768 = 373
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge768_373 x hd373
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      have hx384 : (x % 768) % 384 = x % 384 := Nat.mod_mod_of_dvd x (by decide)
      have hr768 := remaining_mod768_table ⟨x % 768, Nat.mod_lt x (by decide)⟩
      simp only [hx384] at hr768
      have hleft := hr768 hr hd409 hd617 hd665 hd361 hd373
      obtain ⟨t, hlt, hy⟩ := h x hx hm hleft
      obtain ⟨s, hs⟩ := ih _ hlt hy
      exact ⟨s + t, (cadd s t x).trans hs⟩

end CollatzBridgeNoMeet
#print axioms CollatzBridgeNoMeet.reaches_one_iff_lower_return_remaining_mod768

namespace CollatzBridgeNoMeet
open CollatzIterate CollatzBridgeSuff

private theorem markedMerge1536_25 (x : Nat) (hx : x % 1536 = 25) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 1536
  have he : x = 1536 * u + 25 := by dsimp [u]; omega
  refine ⟨972 * u + 17, 11, 0, by omega, Or.inr (by omega), ?_⟩
  have h0 : collatz (1536 * u + 25) = 4608 * u + 76 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (4608 * u + 76) = 2304 * u + 38 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (2304 * u + 38) = 1152 * u + 19 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (1152 * u + 19) = 3456 * u + 58 := by
    rw [collatz_odd (by omega)]
    omega
  have h4 : collatz (3456 * u + 58) = 1728 * u + 29 := by
    rw [collatz_even (by omega)]
    omega
  have h5 : collatz (1728 * u + 29) = 5184 * u + 88 := by
    rw [collatz_odd (by omega)]
    omega
  have h6 : collatz (5184 * u + 88) = 2592 * u + 44 := by
    rw [collatz_even (by omega)]
    omega
  have h7 : collatz (2592 * u + 44) = 1296 * u + 22 := by
    rw [collatz_even (by omega)]
    omega
  have h8 : collatz (1296 * u + 22) = 648 * u + 11 := by
    rw [collatz_even (by omega)]
    omega
  have h9 : collatz (648 * u + 11) = 1944 * u + 34 := by
    rw [collatz_odd (by omega)]
    omega
  have h10 : collatz (1944 * u + 34) = 972 * u + 17 := by
    rw [collatz_even (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (x))))))))))) = 972 * u + 17
  rw [he, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

private theorem markedMerge1536_893 (x : Nat) (hx : x % 1536 = 893) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 1536
  have he : x = 1536 * u + 893 := by dsimp [u]; omega
  refine ⟨648 * u + 377, 13, 4, by omega, Or.inr (by omega), ?_⟩
  have h0 : collatz (1536 * u + 893) = 4608 * u + 2680 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (4608 * u + 2680) = 2304 * u + 1340 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (2304 * u + 1340) = 1152 * u + 670 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (1152 * u + 670) = 576 * u + 335 := by
    rw [collatz_even (by omega)]
    omega
  have h4 : collatz (576 * u + 335) = 1728 * u + 1006 := by
    rw [collatz_odd (by omega)]
    omega
  have h5 : collatz (1728 * u + 1006) = 864 * u + 503 := by
    rw [collatz_even (by omega)]
    omega
  have h6 : collatz (864 * u + 503) = 2592 * u + 1510 := by
    rw [collatz_odd (by omega)]
    omega
  have h7 : collatz (2592 * u + 1510) = 1296 * u + 755 := by
    rw [collatz_even (by omega)]
    omega
  have h8 : collatz (1296 * u + 755) = 3888 * u + 2266 := by
    rw [collatz_odd (by omega)]
    omega
  have h9 : collatz (3888 * u + 2266) = 1944 * u + 1133 := by
    rw [collatz_even (by omega)]
    omega
  have h10 : collatz (1944 * u + 1133) = 5832 * u + 3400 := by
    rw [collatz_odd (by omega)]
    omega
  have h11 : collatz (5832 * u + 3400) = 2916 * u + 1700 := by
    rw [collatz_even (by omega)]
    omega
  have h12 : collatz (2916 * u + 1700) = 1458 * u + 850 := by
    rw [collatz_even (by omega)]
    omega
  have h13 : collatz (648 * u + 377) = 1944 * u + 1132 := by
    rw [collatz_odd (by omega)]
    omega
  have h14 : collatz (1944 * u + 1132) = 972 * u + 566 := by
    rw [collatz_even (by omega)]
    omega
  have h15 : collatz (972 * u + 566) = 486 * u + 283 := by
    rw [collatz_even (by omega)]
    omega
  have h16 : collatz (486 * u + 283) = 1458 * u + 850 := by
    rw [collatz_odd (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (x))))))))))))) = collatz (collatz (collatz (collatz (648 * u + 377))))
  rw [he, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]

private theorem markedMerge1536_1405 (x : Nat) (hx : x % 1536 = 1405) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 1536
  have he : x = 1536 * u + 1405 := by dsimp [u]; omega
  refine ⟨648 * u + 593, 13, 4, by omega, Or.inr (by omega), ?_⟩
  have h0 : collatz (1536 * u + 1405) = 4608 * u + 4216 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (4608 * u + 4216) = 2304 * u + 2108 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (2304 * u + 2108) = 1152 * u + 1054 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (1152 * u + 1054) = 576 * u + 527 := by
    rw [collatz_even (by omega)]
    omega
  have h4 : collatz (576 * u + 527) = 1728 * u + 1582 := by
    rw [collatz_odd (by omega)]
    omega
  have h5 : collatz (1728 * u + 1582) = 864 * u + 791 := by
    rw [collatz_even (by omega)]
    omega
  have h6 : collatz (864 * u + 791) = 2592 * u + 2374 := by
    rw [collatz_odd (by omega)]
    omega
  have h7 : collatz (2592 * u + 2374) = 1296 * u + 1187 := by
    rw [collatz_even (by omega)]
    omega
  have h8 : collatz (1296 * u + 1187) = 3888 * u + 3562 := by
    rw [collatz_odd (by omega)]
    omega
  have h9 : collatz (3888 * u + 3562) = 1944 * u + 1781 := by
    rw [collatz_even (by omega)]
    omega
  have h10 : collatz (1944 * u + 1781) = 5832 * u + 5344 := by
    rw [collatz_odd (by omega)]
    omega
  have h11 : collatz (5832 * u + 5344) = 2916 * u + 2672 := by
    rw [collatz_even (by omega)]
    omega
  have h12 : collatz (2916 * u + 2672) = 1458 * u + 1336 := by
    rw [collatz_even (by omega)]
    omega
  have h13 : collatz (648 * u + 593) = 1944 * u + 1780 := by
    rw [collatz_odd (by omega)]
    omega
  have h14 : collatz (1944 * u + 1780) = 972 * u + 890 := by
    rw [collatz_even (by omega)]
    omega
  have h15 : collatz (972 * u + 890) = 486 * u + 445 := by
    rw [collatz_even (by omega)]
    omega
  have h16 : collatz (486 * u + 445) = 1458 * u + 1336 := by
    rw [collatz_odd (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (x))))))))))))) = collatz (collatz (collatz (collatz (648 * u + 593))))
  rw [he, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]

private theorem markedMerge1536_1049 (x : Nat) (hx : x % 1536 = 1049) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 1536
  have he : x = 1536 * u + 1049 := by dsimp [u]; omega
  refine ⟨972 * u + 665, 11, 0, by omega, Or.inr (by omega), ?_⟩
  have h0 : collatz (1536 * u + 1049) = 4608 * u + 3148 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (4608 * u + 3148) = 2304 * u + 1574 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (2304 * u + 1574) = 1152 * u + 787 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (1152 * u + 787) = 3456 * u + 2362 := by
    rw [collatz_odd (by omega)]
    omega
  have h4 : collatz (3456 * u + 2362) = 1728 * u + 1181 := by
    rw [collatz_even (by omega)]
    omega
  have h5 : collatz (1728 * u + 1181) = 5184 * u + 3544 := by
    rw [collatz_odd (by omega)]
    omega
  have h6 : collatz (5184 * u + 3544) = 2592 * u + 1772 := by
    rw [collatz_even (by omega)]
    omega
  have h7 : collatz (2592 * u + 1772) = 1296 * u + 886 := by
    rw [collatz_even (by omega)]
    omega
  have h8 : collatz (1296 * u + 886) = 648 * u + 443 := by
    rw [collatz_even (by omega)]
    omega
  have h9 : collatz (648 * u + 443) = 1944 * u + 1330 := by
    rw [collatz_odd (by omega)]
    omega
  have h10 : collatz (1944 * u + 1330) = 972 * u + 665 := by
    rw [collatz_even (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (x))))))))))) = 972 * u + 665
  rw [he, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

private theorem markedMerge1536_757 (x : Nat) (hx : x % 1536 = 757) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 1536
  have he : x = 1536 * u + 757 := by dsimp [u]; omega
  refine ⟨324 * u + 161, 10, 0, by omega, Or.inr (by omega), ?_⟩
  have h0 : collatz (1536 * u + 757) = 4608 * u + 2272 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (4608 * u + 2272) = 2304 * u + 1136 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (2304 * u + 1136) = 1152 * u + 568 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (1152 * u + 568) = 576 * u + 284 := by
    rw [collatz_even (by omega)]
    omega
  have h4 : collatz (576 * u + 284) = 288 * u + 142 := by
    rw [collatz_even (by omega)]
    omega
  have h5 : collatz (288 * u + 142) = 144 * u + 71 := by
    rw [collatz_even (by omega)]
    omega
  have h6 : collatz (144 * u + 71) = 432 * u + 214 := by
    rw [collatz_odd (by omega)]
    omega
  have h7 : collatz (432 * u + 214) = 216 * u + 107 := by
    rw [collatz_even (by omega)]
    omega
  have h8 : collatz (216 * u + 107) = 648 * u + 322 := by
    rw [collatz_odd (by omega)]
    omega
  have h9 : collatz (648 * u + 322) = 324 * u + 161 := by
    rw [collatz_even (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (x)))))))))) = 324 * u + 161
  rw [he, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

def remainingMarkedMod1536 : List Nat := [41, 121, 125, 137, 169, 233, 253, 265, 281, 377, 425, 505, 509, 521, 553, 637, 649, 745, 761, 793, 809, 889, 905, 937, 1001, 1021, 1033, 1145, 1193, 1273, 1277, 1289, 1321, 1417, 1513, 1525, 1529]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private theorem remaining_mod1536_table : ∀ r : Fin 1536,
    r.val % 768 ∈ remainingMarkedMod768 →
    r.val ≠ 25 →
    r.val ≠ 893 →
    r.val ≠ 1405 →
    r.val ≠ 1049 →
    r.val ≠ 757 →
    r.val ∈ remainingMarkedMod1536 := by decide

/-- 考拉兹猜想等价于为筛选后剩余的模 1536 起点构造更小的必经点。 -/
theorem reaches_one_iff_lower_return_remaining_mod1536 :
    (∀ x : Nat, 0 < x → ∃ t, citer t x = 1) ↔
    (∀ x : Nat, 1 < x → (x % 12 = 1 ∨ x % 12 = 5) →
      x % 1536 ∈ remainingMarkedMod1536 →
      ∃ t, citer t x < x ∧ (citer t x % 12 = 1 ∨ citer t x % 12 = 5)) := by
  constructor
  · intro h x hx hm _
    exact reaches_one_iff_lower_return_mod_twelve.mp h x hx hm
  · intro h
    apply reaches_one_iff_mod_twelve.mpr
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro hm
      by_cases h1 : x = 1
      · exact ⟨0, h1⟩
      have hx : 1 < x := by rcases hm with h | h <;> omega
      by_cases h16 : x % 16 = 1
      · obtain ⟨hlt, hr⟩ := lower_return_mod_sixteen x hx h16
        obtain ⟨s, hs⟩ := ih _ hlt (Or.inl hr)
        exact ⟨s + 3, (cadd s 3 x).trans hs⟩
      by_cases h48 : x % 48 = 5
      · obtain ⟨y, hlt, hy, heq⟩ := smaller_marked_common_iterate_mod48_five x h48
        exact reaches_one_of_common_iterate x y 3 1 heq (ih y hlt (Or.inl hy))
      by_cases h89 : x % 384 = 89
      · obtain ⟨y, hlt, hy, heq⟩ := smaller_marked_common_iterate_mod384_89 x h89
        exact reaches_one_of_common_iterate x y 8 1 heq (ih y hlt hy)
      by_cases h185 : x % 384 = 185
      · obtain ⟨y, hlt, hy, heq⟩ := smaller_marked_common_iterate_mod384_185 x h185
        exact reaches_one_of_common_iterate x y 8 0 heq (ih y hlt hy)
      by_cases h329 : x % 384 = 329
      · obtain ⟨y, hlt, hy, heq⟩ := smaller_marked_common_iterate_mod384_329 x h329
        exact reaches_one_of_common_iterate x y 10 4 heq (ih y hlt hy)
      by_cases h13 : x % 384 = 13
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge13 x h13
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h29 : x % 384 = 29
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge29 x h29
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h37 : x % 384 = 37
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge37 x h37
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h61 : x % 384 = 61
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge61 x h61
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h73 : x % 384 = 73
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge73 x h73
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h77 : x % 384 = 77
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge77 x h77
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h85 : x % 384 = 85
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge85 x h85
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h109 : x % 384 = 109
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge109 x h109
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h133 : x % 384 = 133
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge133 x h133
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h157 : x % 384 = 157
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge157 x h157
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h173 : x % 384 = 173
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge173 x h173
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h181 : x % 384 = 181
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge181 x h181
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h205 : x % 384 = 205
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge205 x h205
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h217 : x % 384 = 217
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge217 x h217
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h221 : x % 384 = 221
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge221 x h221
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h229 : x % 384 = 229
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge229 x h229
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h269 : x % 384 = 269
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge269 x h269
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h277 : x % 384 = 277
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge277 x h277
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h301 : x % 384 = 301
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge301 x h301
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h313 : x % 384 = 313
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge313 x h313
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h317 : x % 384 = 317
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge317 x h317
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h325 : x % 384 = 325
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge325 x h325
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h349 : x % 384 = 349
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge349 x h349
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h365 : x % 384 = 365
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge365 x h365
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      have hx12 : (x % 384) % 12 = x % 12 := Nat.mod_mod_of_dvd x (by decide)
      have hx16 : (x % 384) % 16 = x % 16 := Nat.mod_mod_of_dvd x (by decide)
      have hx48 : (x % 384) % 48 = x % 48 := Nat.mod_mod_of_dvd x (by decide)
      have hr0 := remaining_mod384_table ⟨x % 384, Nat.mod_lt x (by decide)⟩
      simp only [hx12, hx16, hx48] at hr0
      have hcovered : x % 384 ∉ coveredMarkedMod384 := by
        simp [coveredMarkedMod384, h89, h185, h329, h13, h29, h37, h61, h73, h77, h85, h109, h133, h157, h173, h181, h205, h217, h221, h229, h269, h277, h301, h313, h317, h325, h349, h365]
      have hr : x % 384 ∈ remainingMarkedMod384 := hr0 hm h16 h48 hcovered
      by_cases hd409 : x % 768 = 409
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge768_409 x hd409
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hd617 : x % 768 = 617
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge768_617 x hd617
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hd665 : x % 768 = 665
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge768_665 x hd665
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hd361 : x % 768 = 361
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge768_361 x hd361
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hd373 : x % 768 = 373
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge768_373 x hd373
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      have hx384 : (x % 768) % 384 = x % 384 := Nat.mod_mod_of_dvd x (by decide)
      have hr768 := remaining_mod768_table ⟨x % 768, Nat.mod_lt x (by decide)⟩
      simp only [hx384] at hr768
      have hleft := hr768 hr hd409 hd617 hd665 hd361 hd373
      by_cases hnew25 : x % 1536 = 25
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge1536_25 x hnew25
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hnew893 : x % 1536 = 893
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge1536_893 x hnew893
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hnew1405 : x % 1536 = 1405
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge1536_1405 x hnew1405
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hnew1049 : x % 1536 = 1049
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge1536_1049 x hnew1049
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hnew757 : x % 1536 = 757
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge1536_757 x hnew757
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      have hx768 : (x % 1536) % 768 = x % 768 := Nat.mod_mod_of_dvd x (by decide)
      have hr1536 := remaining_mod1536_table ⟨x % 1536, Nat.mod_lt x (by decide)⟩
      simp only [hx768] at hr1536
      have hlast := hr1536 hleft hnew25 hnew893 hnew1405 hnew1049 hnew757
      obtain ⟨t, hlt, hy⟩ := h x hx hm hlast
      obtain ⟨s, hs⟩ := ih _ hlt hy
      exact ⟨s + t, (cadd s t x).trans hs⟩

end CollatzBridgeNoMeet
#print axioms CollatzBridgeNoMeet.reaches_one_iff_lower_return_remaining_mod1536

namespace CollatzBridgeNoMeet
open CollatzIterate CollatzBridgeSuff

private theorem markedMerge3072_1657 (x : Nat) (hx : x % 3072 = 1657) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 3072
  have he : x = 3072 * u + 1657 := by dsimp [u]; omega
  refine ⟨1944 * u + 1049, 15, 4, by omega, Or.inr (by omega), ?_⟩
  have h0 : collatz (3072 * u + 1657) = 9216 * u + 4972 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (9216 * u + 4972) = 4608 * u + 2486 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (4608 * u + 2486) = 2304 * u + 1243 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (2304 * u + 1243) = 6912 * u + 3730 := by
    rw [collatz_odd (by omega)]
    omega
  have h4 : collatz (6912 * u + 3730) = 3456 * u + 1865 := by
    rw [collatz_even (by omega)]
    omega
  have h5 : collatz (3456 * u + 1865) = 10368 * u + 5596 := by
    rw [collatz_odd (by omega)]
    omega
  have h6 : collatz (10368 * u + 5596) = 5184 * u + 2798 := by
    rw [collatz_even (by omega)]
    omega
  have h7 : collatz (5184 * u + 2798) = 2592 * u + 1399 := by
    rw [collatz_even (by omega)]
    omega
  have h8 : collatz (2592 * u + 1399) = 7776 * u + 4198 := by
    rw [collatz_odd (by omega)]
    omega
  have h9 : collatz (7776 * u + 4198) = 3888 * u + 2099 := by
    rw [collatz_even (by omega)]
    omega
  have h10 : collatz (3888 * u + 2099) = 11664 * u + 6298 := by
    rw [collatz_odd (by omega)]
    omega
  have h11 : collatz (11664 * u + 6298) = 5832 * u + 3149 := by
    rw [collatz_even (by omega)]
    omega
  have h12 : collatz (5832 * u + 3149) = 17496 * u + 9448 := by
    rw [collatz_odd (by omega)]
    omega
  have h13 : collatz (17496 * u + 9448) = 8748 * u + 4724 := by
    rw [collatz_even (by omega)]
    omega
  have h14 : collatz (8748 * u + 4724) = 4374 * u + 2362 := by
    rw [collatz_even (by omega)]
    omega
  have h15 : collatz (1944 * u + 1049) = 5832 * u + 3148 := by
    rw [collatz_odd (by omega)]
    omega
  have h16 : collatz (5832 * u + 3148) = 2916 * u + 1574 := by
    rw [collatz_even (by omega)]
    omega
  have h17 : collatz (2916 * u + 1574) = 1458 * u + 787 := by
    rw [collatz_even (by omega)]
    omega
  have h18 : collatz (1458 * u + 787) = 4374 * u + 2362 := by
    rw [collatz_odd (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (x))))))))))))))) = collatz (collatz (collatz (collatz (1944 * u + 1049))))
  rw [he, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]

private theorem markedMerge3072_125 (x : Nat) (hx : x % 3072 = 125) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 3072
  have he : x = 3072 * u + 125 := by dsimp [u]; omega
  refine ⟨2916 * u + 121, 13, 0, by omega, Or.inl (by omega), ?_⟩
  have h0 : collatz (3072 * u + 125) = 9216 * u + 376 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (9216 * u + 376) = 4608 * u + 188 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (4608 * u + 188) = 2304 * u + 94 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (2304 * u + 94) = 1152 * u + 47 := by
    rw [collatz_even (by omega)]
    omega
  have h4 : collatz (1152 * u + 47) = 3456 * u + 142 := by
    rw [collatz_odd (by omega)]
    omega
  have h5 : collatz (3456 * u + 142) = 1728 * u + 71 := by
    rw [collatz_even (by omega)]
    omega
  have h6 : collatz (1728 * u + 71) = 5184 * u + 214 := by
    rw [collatz_odd (by omega)]
    omega
  have h7 : collatz (5184 * u + 214) = 2592 * u + 107 := by
    rw [collatz_even (by omega)]
    omega
  have h8 : collatz (2592 * u + 107) = 7776 * u + 322 := by
    rw [collatz_odd (by omega)]
    omega
  have h9 : collatz (7776 * u + 322) = 3888 * u + 161 := by
    rw [collatz_even (by omega)]
    omega
  have h10 : collatz (3888 * u + 161) = 11664 * u + 484 := by
    rw [collatz_odd (by omega)]
    omega
  have h11 : collatz (11664 * u + 484) = 5832 * u + 242 := by
    rw [collatz_even (by omega)]
    omega
  have h12 : collatz (5832 * u + 242) = 2916 * u + 121 := by
    rw [collatz_even (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (x))))))))))))) = 2916 * u + 121
  rw [he, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

private theorem markedMerge3072_253 (x : Nat) (hx : x % 3072 = 253) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 3072
  have he : x = 3072 * u + 253 := by dsimp [u]; omega
  refine ⟨1944 * u + 161, 15, 4, by omega, Or.inr (by omega), ?_⟩
  have h0 : collatz (3072 * u + 253) = 9216 * u + 760 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (9216 * u + 760) = 4608 * u + 380 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (4608 * u + 380) = 2304 * u + 190 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (2304 * u + 190) = 1152 * u + 95 := by
    rw [collatz_even (by omega)]
    omega
  have h4 : collatz (1152 * u + 95) = 3456 * u + 286 := by
    rw [collatz_odd (by omega)]
    omega
  have h5 : collatz (3456 * u + 286) = 1728 * u + 143 := by
    rw [collatz_even (by omega)]
    omega
  have h6 : collatz (1728 * u + 143) = 5184 * u + 430 := by
    rw [collatz_odd (by omega)]
    omega
  have h7 : collatz (5184 * u + 430) = 2592 * u + 215 := by
    rw [collatz_even (by omega)]
    omega
  have h8 : collatz (2592 * u + 215) = 7776 * u + 646 := by
    rw [collatz_odd (by omega)]
    omega
  have h9 : collatz (7776 * u + 646) = 3888 * u + 323 := by
    rw [collatz_even (by omega)]
    omega
  have h10 : collatz (3888 * u + 323) = 11664 * u + 970 := by
    rw [collatz_odd (by omega)]
    omega
  have h11 : collatz (11664 * u + 970) = 5832 * u + 485 := by
    rw [collatz_even (by omega)]
    omega
  have h12 : collatz (5832 * u + 485) = 17496 * u + 1456 := by
    rw [collatz_odd (by omega)]
    omega
  have h13 : collatz (17496 * u + 1456) = 8748 * u + 728 := by
    rw [collatz_even (by omega)]
    omega
  have h14 : collatz (8748 * u + 728) = 4374 * u + 364 := by
    rw [collatz_even (by omega)]
    omega
  have h15 : collatz (1944 * u + 161) = 5832 * u + 484 := by
    rw [collatz_odd (by omega)]
    omega
  have h16 : collatz (5832 * u + 484) = 2916 * u + 242 := by
    rw [collatz_even (by omega)]
    omega
  have h17 : collatz (2916 * u + 242) = 1458 * u + 121 := by
    rw [collatz_even (by omega)]
    omega
  have h18 : collatz (1458 * u + 121) = 4374 * u + 364 := by
    rw [collatz_odd (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (x))))))))))))))) = collatz (collatz (collatz (collatz (1944 * u + 161))))
  rw [he, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]

private theorem markedMerge3072_265 (x : Nat) (hx : x % 3072 = 265) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 3072
  have he : x = 3072 * u + 265 := by dsimp [u]; omega
  refine ⟨2916 * u + 253, 13, 0, by omega, Or.inl (by omega), ?_⟩
  have h0 : collatz (3072 * u + 265) = 9216 * u + 796 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (9216 * u + 796) = 4608 * u + 398 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (4608 * u + 398) = 2304 * u + 199 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (2304 * u + 199) = 6912 * u + 598 := by
    rw [collatz_odd (by omega)]
    omega
  have h4 : collatz (6912 * u + 598) = 3456 * u + 299 := by
    rw [collatz_even (by omega)]
    omega
  have h5 : collatz (3456 * u + 299) = 10368 * u + 898 := by
    rw [collatz_odd (by omega)]
    omega
  have h6 : collatz (10368 * u + 898) = 5184 * u + 449 := by
    rw [collatz_even (by omega)]
    omega
  have h7 : collatz (5184 * u + 449) = 15552 * u + 1348 := by
    rw [collatz_odd (by omega)]
    omega
  have h8 : collatz (15552 * u + 1348) = 7776 * u + 674 := by
    rw [collatz_even (by omega)]
    omega
  have h9 : collatz (7776 * u + 674) = 3888 * u + 337 := by
    rw [collatz_even (by omega)]
    omega
  have h10 : collatz (3888 * u + 337) = 11664 * u + 1012 := by
    rw [collatz_odd (by omega)]
    omega
  have h11 : collatz (11664 * u + 1012) = 5832 * u + 506 := by
    rw [collatz_even (by omega)]
    omega
  have h12 : collatz (5832 * u + 506) = 2916 * u + 253 := by
    rw [collatz_even (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (x))))))))))))) = 2916 * u + 253
  rw [he, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

private theorem markedMerge3072_281 (x : Nat) (hx : x % 3072 = 281) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 3072
  have he : x = 3072 * u + 281 := by dsimp [u]; omega
  refine ⟨2916 * u + 269, 13, 0, by omega, Or.inr (by omega), ?_⟩
  have h0 : collatz (3072 * u + 281) = 9216 * u + 844 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (9216 * u + 844) = 4608 * u + 422 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (4608 * u + 422) = 2304 * u + 211 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (2304 * u + 211) = 6912 * u + 634 := by
    rw [collatz_odd (by omega)]
    omega
  have h4 : collatz (6912 * u + 634) = 3456 * u + 317 := by
    rw [collatz_even (by omega)]
    omega
  have h5 : collatz (3456 * u + 317) = 10368 * u + 952 := by
    rw [collatz_odd (by omega)]
    omega
  have h6 : collatz (10368 * u + 952) = 5184 * u + 476 := by
    rw [collatz_even (by omega)]
    omega
  have h7 : collatz (5184 * u + 476) = 2592 * u + 238 := by
    rw [collatz_even (by omega)]
    omega
  have h8 : collatz (2592 * u + 238) = 1296 * u + 119 := by
    rw [collatz_even (by omega)]
    omega
  have h9 : collatz (1296 * u + 119) = 3888 * u + 358 := by
    rw [collatz_odd (by omega)]
    omega
  have h10 : collatz (3888 * u + 358) = 1944 * u + 179 := by
    rw [collatz_even (by omega)]
    omega
  have h11 : collatz (1944 * u + 179) = 5832 * u + 538 := by
    rw [collatz_odd (by omega)]
    omega
  have h12 : collatz (5832 * u + 538) = 2916 * u + 269 := by
    rw [collatz_even (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (x))))))))))))) = 2916 * u + 269
  rw [he, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

private theorem markedMerge3072_505 (x : Nat) (hx : x % 3072 = 505) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 3072
  have he : x = 3072 * u + 505 := by dsimp [u]; omega
  refine ⟨2916 * u + 481, 13, 0, by omega, Or.inl (by omega), ?_⟩
  have h0 : collatz (3072 * u + 505) = 9216 * u + 1516 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (9216 * u + 1516) = 4608 * u + 758 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (4608 * u + 758) = 2304 * u + 379 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (2304 * u + 379) = 6912 * u + 1138 := by
    rw [collatz_odd (by omega)]
    omega
  have h4 : collatz (6912 * u + 1138) = 3456 * u + 569 := by
    rw [collatz_even (by omega)]
    omega
  have h5 : collatz (3456 * u + 569) = 10368 * u + 1708 := by
    rw [collatz_odd (by omega)]
    omega
  have h6 : collatz (10368 * u + 1708) = 5184 * u + 854 := by
    rw [collatz_even (by omega)]
    omega
  have h7 : collatz (5184 * u + 854) = 2592 * u + 427 := by
    rw [collatz_even (by omega)]
    omega
  have h8 : collatz (2592 * u + 427) = 7776 * u + 1282 := by
    rw [collatz_odd (by omega)]
    omega
  have h9 : collatz (7776 * u + 1282) = 3888 * u + 641 := by
    rw [collatz_even (by omega)]
    omega
  have h10 : collatz (3888 * u + 641) = 11664 * u + 1924 := by
    rw [collatz_odd (by omega)]
    omega
  have h11 : collatz (11664 * u + 1924) = 5832 * u + 962 := by
    rw [collatz_even (by omega)]
    omega
  have h12 : collatz (5832 * u + 962) = 2916 * u + 481 := by
    rw [collatz_even (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (x))))))))))))) = 2916 * u + 481
  rw [he, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

private theorem markedMerge3072_2173 (x : Nat) (hx : x % 3072 = 2173) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 3072
  have he : x = 3072 * u + 2173 := by dsimp [u]; omega
  refine ⟨2916 * u + 2065, 13, 0, by omega, Or.inl (by omega), ?_⟩
  have h0 : collatz (3072 * u + 2173) = 9216 * u + 6520 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (9216 * u + 6520) = 4608 * u + 3260 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (4608 * u + 3260) = 2304 * u + 1630 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (2304 * u + 1630) = 1152 * u + 815 := by
    rw [collatz_even (by omega)]
    omega
  have h4 : collatz (1152 * u + 815) = 3456 * u + 2446 := by
    rw [collatz_odd (by omega)]
    omega
  have h5 : collatz (3456 * u + 2446) = 1728 * u + 1223 := by
    rw [collatz_even (by omega)]
    omega
  have h6 : collatz (1728 * u + 1223) = 5184 * u + 3670 := by
    rw [collatz_odd (by omega)]
    omega
  have h7 : collatz (5184 * u + 3670) = 2592 * u + 1835 := by
    rw [collatz_even (by omega)]
    omega
  have h8 : collatz (2592 * u + 1835) = 7776 * u + 5506 := by
    rw [collatz_odd (by omega)]
    omega
  have h9 : collatz (7776 * u + 5506) = 3888 * u + 2753 := by
    rw [collatz_even (by omega)]
    omega
  have h10 : collatz (3888 * u + 2753) = 11664 * u + 8260 := by
    rw [collatz_odd (by omega)]
    omega
  have h11 : collatz (11664 * u + 8260) = 5832 * u + 4130 := by
    rw [collatz_even (by omega)]
    omega
  have h12 : collatz (5832 * u + 4130) = 2916 * u + 2065 := by
    rw [collatz_even (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (x))))))))))))) = 2916 * u + 2065
  rw [he, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

private theorem markedMerge3072_761 (x : Nat) (hx : x % 3072 = 761) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 3072
  have he : x = 3072 * u + 761 := by dsimp [u]; omega
  refine ⟨972 * u + 241, 13, 1, by omega, Or.inl (by omega), ?_⟩
  have h0 : collatz (3072 * u + 761) = 9216 * u + 2284 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (9216 * u + 2284) = 4608 * u + 1142 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (4608 * u + 1142) = 2304 * u + 571 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (2304 * u + 571) = 6912 * u + 1714 := by
    rw [collatz_odd (by omega)]
    omega
  have h4 : collatz (6912 * u + 1714) = 3456 * u + 857 := by
    rw [collatz_even (by omega)]
    omega
  have h5 : collatz (3456 * u + 857) = 10368 * u + 2572 := by
    rw [collatz_odd (by omega)]
    omega
  have h6 : collatz (10368 * u + 2572) = 5184 * u + 1286 := by
    rw [collatz_even (by omega)]
    omega
  have h7 : collatz (5184 * u + 1286) = 2592 * u + 643 := by
    rw [collatz_even (by omega)]
    omega
  have h8 : collatz (2592 * u + 643) = 7776 * u + 1930 := by
    rw [collatz_odd (by omega)]
    omega
  have h9 : collatz (7776 * u + 1930) = 3888 * u + 965 := by
    rw [collatz_even (by omega)]
    omega
  have h10 : collatz (3888 * u + 965) = 11664 * u + 2896 := by
    rw [collatz_odd (by omega)]
    omega
  have h11 : collatz (11664 * u + 2896) = 5832 * u + 1448 := by
    rw [collatz_even (by omega)]
    omega
  have h12 : collatz (5832 * u + 1448) = 2916 * u + 724 := by
    rw [collatz_even (by omega)]
    omega
  have h13 : collatz (972 * u + 241) = 2916 * u + 724 := by
    rw [collatz_odd (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (x))))))))))))) = collatz (972 * u + 241)
  rw [he, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]

private theorem markedMerge3072_2329 (x : Nat) (hx : x % 3072 = 2329) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 3072
  have he : x = 3072 * u + 2329 := by dsimp [u]; omega
  refine ⟨2916 * u + 2213, 13, 0, by omega, Or.inr (by omega), ?_⟩
  have h0 : collatz (3072 * u + 2329) = 9216 * u + 6988 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (9216 * u + 6988) = 4608 * u + 3494 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (4608 * u + 3494) = 2304 * u + 1747 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (2304 * u + 1747) = 6912 * u + 5242 := by
    rw [collatz_odd (by omega)]
    omega
  have h4 : collatz (6912 * u + 5242) = 3456 * u + 2621 := by
    rw [collatz_even (by omega)]
    omega
  have h5 : collatz (3456 * u + 2621) = 10368 * u + 7864 := by
    rw [collatz_odd (by omega)]
    omega
  have h6 : collatz (10368 * u + 7864) = 5184 * u + 3932 := by
    rw [collatz_even (by omega)]
    omega
  have h7 : collatz (5184 * u + 3932) = 2592 * u + 1966 := by
    rw [collatz_even (by omega)]
    omega
  have h8 : collatz (2592 * u + 1966) = 1296 * u + 983 := by
    rw [collatz_even (by omega)]
    omega
  have h9 : collatz (1296 * u + 983) = 3888 * u + 2950 := by
    rw [collatz_odd (by omega)]
    omega
  have h10 : collatz (3888 * u + 2950) = 1944 * u + 1475 := by
    rw [collatz_even (by omega)]
    omega
  have h11 : collatz (1944 * u + 1475) = 5832 * u + 4426 := by
    rw [collatz_odd (by omega)]
    omega
  have h12 : collatz (5832 * u + 4426) = 2916 * u + 2213 := by
    rw [collatz_even (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (x))))))))))))) = 2916 * u + 2213
  rw [he, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

private theorem markedMerge3072_809 (x : Nat) (hx : x % 3072 = 809) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 3072
  have he : x = 3072 * u + 809 := by dsimp [u]; omega
  refine ⟨2916 * u + 769, 14, 1, by omega, Or.inl (by omega), ?_⟩
  have h0 : collatz (3072 * u + 809) = 9216 * u + 2428 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (9216 * u + 2428) = 4608 * u + 1214 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (4608 * u + 1214) = 2304 * u + 607 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (2304 * u + 607) = 6912 * u + 1822 := by
    rw [collatz_odd (by omega)]
    omega
  have h4 : collatz (6912 * u + 1822) = 3456 * u + 911 := by
    rw [collatz_even (by omega)]
    omega
  have h5 : collatz (3456 * u + 911) = 10368 * u + 2734 := by
    rw [collatz_odd (by omega)]
    omega
  have h6 : collatz (10368 * u + 2734) = 5184 * u + 1367 := by
    rw [collatz_even (by omega)]
    omega
  have h7 : collatz (5184 * u + 1367) = 15552 * u + 4102 := by
    rw [collatz_odd (by omega)]
    omega
  have h8 : collatz (15552 * u + 4102) = 7776 * u + 2051 := by
    rw [collatz_even (by omega)]
    omega
  have h9 : collatz (7776 * u + 2051) = 23328 * u + 6154 := by
    rw [collatz_odd (by omega)]
    omega
  have h10 : collatz (23328 * u + 6154) = 11664 * u + 3077 := by
    rw [collatz_even (by omega)]
    omega
  have h11 : collatz (11664 * u + 3077) = 34992 * u + 9232 := by
    rw [collatz_odd (by omega)]
    omega
  have h12 : collatz (34992 * u + 9232) = 17496 * u + 4616 := by
    rw [collatz_even (by omega)]
    omega
  have h13 : collatz (17496 * u + 4616) = 8748 * u + 2308 := by
    rw [collatz_even (by omega)]
    omega
  have h14 : collatz (2916 * u + 769) = 8748 * u + 2308 := by
    rw [collatz_odd (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (x)))))))))))))) = collatz (2916 * u + 769)
  rw [he, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

private theorem markedMerge3072_2681 (x : Nat) (hx : x % 3072 = 2681) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 3072
  have he : x = 3072 * u + 2681 := by dsimp [u]; omega
  refine ⟨1944 * u + 1697, 15, 4, by omega, Or.inr (by omega), ?_⟩
  have h0 : collatz (3072 * u + 2681) = 9216 * u + 8044 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (9216 * u + 8044) = 4608 * u + 4022 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (4608 * u + 4022) = 2304 * u + 2011 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (2304 * u + 2011) = 6912 * u + 6034 := by
    rw [collatz_odd (by omega)]
    omega
  have h4 : collatz (6912 * u + 6034) = 3456 * u + 3017 := by
    rw [collatz_even (by omega)]
    omega
  have h5 : collatz (3456 * u + 3017) = 10368 * u + 9052 := by
    rw [collatz_odd (by omega)]
    omega
  have h6 : collatz (10368 * u + 9052) = 5184 * u + 4526 := by
    rw [collatz_even (by omega)]
    omega
  have h7 : collatz (5184 * u + 4526) = 2592 * u + 2263 := by
    rw [collatz_even (by omega)]
    omega
  have h8 : collatz (2592 * u + 2263) = 7776 * u + 6790 := by
    rw [collatz_odd (by omega)]
    omega
  have h9 : collatz (7776 * u + 6790) = 3888 * u + 3395 := by
    rw [collatz_even (by omega)]
    omega
  have h10 : collatz (3888 * u + 3395) = 11664 * u + 10186 := by
    rw [collatz_odd (by omega)]
    omega
  have h11 : collatz (11664 * u + 10186) = 5832 * u + 5093 := by
    rw [collatz_even (by omega)]
    omega
  have h12 : collatz (5832 * u + 5093) = 17496 * u + 15280 := by
    rw [collatz_odd (by omega)]
    omega
  have h13 : collatz (17496 * u + 15280) = 8748 * u + 7640 := by
    rw [collatz_even (by omega)]
    omega
  have h14 : collatz (8748 * u + 7640) = 4374 * u + 3820 := by
    rw [collatz_even (by omega)]
    omega
  have h15 : collatz (1944 * u + 1697) = 5832 * u + 5092 := by
    rw [collatz_odd (by omega)]
    omega
  have h16 : collatz (5832 * u + 5092) = 2916 * u + 2546 := by
    rw [collatz_even (by omega)]
    omega
  have h17 : collatz (2916 * u + 2546) = 1458 * u + 1273 := by
    rw [collatz_even (by omega)]
    omega
  have h18 : collatz (1458 * u + 1273) = 4374 * u + 3820 := by
    rw [collatz_odd (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (x))))))))))))))) = collatz (collatz (collatz (collatz (1944 * u + 1697))))
  rw [he, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]

private theorem markedMerge3072_2809 (x : Nat) (hx : x % 3072 = 2809) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 3072
  have he : x = 3072 * u + 2809 := by dsimp [u]; omega
  refine ⟨972 * u + 889, 13, 1, by omega, Or.inl (by omega), ?_⟩
  have h0 : collatz (3072 * u + 2809) = 9216 * u + 8428 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (9216 * u + 8428) = 4608 * u + 4214 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (4608 * u + 4214) = 2304 * u + 2107 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (2304 * u + 2107) = 6912 * u + 6322 := by
    rw [collatz_odd (by omega)]
    omega
  have h4 : collatz (6912 * u + 6322) = 3456 * u + 3161 := by
    rw [collatz_even (by omega)]
    omega
  have h5 : collatz (3456 * u + 3161) = 10368 * u + 9484 := by
    rw [collatz_odd (by omega)]
    omega
  have h6 : collatz (10368 * u + 9484) = 5184 * u + 4742 := by
    rw [collatz_even (by omega)]
    omega
  have h7 : collatz (5184 * u + 4742) = 2592 * u + 2371 := by
    rw [collatz_even (by omega)]
    omega
  have h8 : collatz (2592 * u + 2371) = 7776 * u + 7114 := by
    rw [collatz_odd (by omega)]
    omega
  have h9 : collatz (7776 * u + 7114) = 3888 * u + 3557 := by
    rw [collatz_even (by omega)]
    omega
  have h10 : collatz (3888 * u + 3557) = 11664 * u + 10672 := by
    rw [collatz_odd (by omega)]
    omega
  have h11 : collatz (11664 * u + 10672) = 5832 * u + 5336 := by
    rw [collatz_even (by omega)]
    omega
  have h12 : collatz (5832 * u + 5336) = 2916 * u + 2668 := by
    rw [collatz_even (by omega)]
    omega
  have h13 : collatz (972 * u + 889) = 2916 * u + 2668 := by
    rw [collatz_odd (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (x))))))))))))) = collatz (972 * u + 889)
  rw [he, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]

private theorem markedMerge3072_1277 (x : Nat) (hx : x % 3072 = 1277) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 3072
  have he : x = 3072 * u + 1277 := by dsimp [u]; omega
  refine ⟨1944 * u + 809, 15, 4, by omega, Or.inr (by omega), ?_⟩
  have h0 : collatz (3072 * u + 1277) = 9216 * u + 3832 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (9216 * u + 3832) = 4608 * u + 1916 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (4608 * u + 1916) = 2304 * u + 958 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (2304 * u + 958) = 1152 * u + 479 := by
    rw [collatz_even (by omega)]
    omega
  have h4 : collatz (1152 * u + 479) = 3456 * u + 1438 := by
    rw [collatz_odd (by omega)]
    omega
  have h5 : collatz (3456 * u + 1438) = 1728 * u + 719 := by
    rw [collatz_even (by omega)]
    omega
  have h6 : collatz (1728 * u + 719) = 5184 * u + 2158 := by
    rw [collatz_odd (by omega)]
    omega
  have h7 : collatz (5184 * u + 2158) = 2592 * u + 1079 := by
    rw [collatz_even (by omega)]
    omega
  have h8 : collatz (2592 * u + 1079) = 7776 * u + 3238 := by
    rw [collatz_odd (by omega)]
    omega
  have h9 : collatz (7776 * u + 3238) = 3888 * u + 1619 := by
    rw [collatz_even (by omega)]
    omega
  have h10 : collatz (3888 * u + 1619) = 11664 * u + 4858 := by
    rw [collatz_odd (by omega)]
    omega
  have h11 : collatz (11664 * u + 4858) = 5832 * u + 2429 := by
    rw [collatz_even (by omega)]
    omega
  have h12 : collatz (5832 * u + 2429) = 17496 * u + 7288 := by
    rw [collatz_odd (by omega)]
    omega
  have h13 : collatz (17496 * u + 7288) = 8748 * u + 3644 := by
    rw [collatz_even (by omega)]
    omega
  have h14 : collatz (8748 * u + 3644) = 4374 * u + 1822 := by
    rw [collatz_even (by omega)]
    omega
  have h15 : collatz (1944 * u + 809) = 5832 * u + 2428 := by
    rw [collatz_odd (by omega)]
    omega
  have h16 : collatz (5832 * u + 2428) = 2916 * u + 1214 := by
    rw [collatz_even (by omega)]
    omega
  have h17 : collatz (2916 * u + 1214) = 1458 * u + 607 := by
    rw [collatz_even (by omega)]
    omega
  have h18 : collatz (1458 * u + 607) = 4374 * u + 1822 := by
    rw [collatz_odd (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (x))))))))))))))) = collatz (collatz (collatz (collatz (1944 * u + 809))))
  rw [he, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]

private theorem markedMerge3072_1289 (x : Nat) (hx : x % 3072 = 1289) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 3072
  have he : x = 3072 * u + 1289 := by dsimp [u]; omega
  refine ⟨2916 * u + 1225, 13, 0, by omega, Or.inl (by omega), ?_⟩
  have h0 : collatz (3072 * u + 1289) = 9216 * u + 3868 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (9216 * u + 3868) = 4608 * u + 1934 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (4608 * u + 1934) = 2304 * u + 967 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (2304 * u + 967) = 6912 * u + 2902 := by
    rw [collatz_odd (by omega)]
    omega
  have h4 : collatz (6912 * u + 2902) = 3456 * u + 1451 := by
    rw [collatz_even (by omega)]
    omega
  have h5 : collatz (3456 * u + 1451) = 10368 * u + 4354 := by
    rw [collatz_odd (by omega)]
    omega
  have h6 : collatz (10368 * u + 4354) = 5184 * u + 2177 := by
    rw [collatz_even (by omega)]
    omega
  have h7 : collatz (5184 * u + 2177) = 15552 * u + 6532 := by
    rw [collatz_odd (by omega)]
    omega
  have h8 : collatz (15552 * u + 6532) = 7776 * u + 3266 := by
    rw [collatz_even (by omega)]
    omega
  have h9 : collatz (7776 * u + 3266) = 3888 * u + 1633 := by
    rw [collatz_even (by omega)]
    omega
  have h10 : collatz (3888 * u + 1633) = 11664 * u + 4900 := by
    rw [collatz_odd (by omega)]
    omega
  have h11 : collatz (11664 * u + 4900) = 5832 * u + 2450 := by
    rw [collatz_even (by omega)]
    omega
  have h12 : collatz (5832 * u + 2450) = 2916 * u + 1225 := by
    rw [collatz_even (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (x))))))))))))) = 2916 * u + 1225
  rw [he, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

private theorem markedMerge3072_2857 (x : Nat) (hx : x % 3072 = 2857) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 3072
  have he : x = 3072 * u + 2857 := by dsimp [u]; omega
  refine ⟨2916 * u + 2713, 14, 1, by omega, Or.inl (by omega), ?_⟩
  have h0 : collatz (3072 * u + 2857) = 9216 * u + 8572 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (9216 * u + 8572) = 4608 * u + 4286 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (4608 * u + 4286) = 2304 * u + 2143 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (2304 * u + 2143) = 6912 * u + 6430 := by
    rw [collatz_odd (by omega)]
    omega
  have h4 : collatz (6912 * u + 6430) = 3456 * u + 3215 := by
    rw [collatz_even (by omega)]
    omega
  have h5 : collatz (3456 * u + 3215) = 10368 * u + 9646 := by
    rw [collatz_odd (by omega)]
    omega
  have h6 : collatz (10368 * u + 9646) = 5184 * u + 4823 := by
    rw [collatz_even (by omega)]
    omega
  have h7 : collatz (5184 * u + 4823) = 15552 * u + 14470 := by
    rw [collatz_odd (by omega)]
    omega
  have h8 : collatz (15552 * u + 14470) = 7776 * u + 7235 := by
    rw [collatz_even (by omega)]
    omega
  have h9 : collatz (7776 * u + 7235) = 23328 * u + 21706 := by
    rw [collatz_odd (by omega)]
    omega
  have h10 : collatz (23328 * u + 21706) = 11664 * u + 10853 := by
    rw [collatz_even (by omega)]
    omega
  have h11 : collatz (11664 * u + 10853) = 34992 * u + 32560 := by
    rw [collatz_odd (by omega)]
    omega
  have h12 : collatz (34992 * u + 32560) = 17496 * u + 16280 := by
    rw [collatz_even (by omega)]
    omega
  have h13 : collatz (17496 * u + 16280) = 8748 * u + 8140 := by
    rw [collatz_even (by omega)]
    omega
  have h14 : collatz (2916 * u + 2713) = 8748 * u + 8140 := by
    rw [collatz_odd (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (x)))))))))))))) = collatz (2916 * u + 2713)
  rw [he, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

private theorem markedMerge3072_1525 (x : Nat) (hx : x % 3072 = 1525) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 3072
  have he : x = 3072 * u + 1525 := by dsimp [u]; omega
  refine ⟨972 * u + 485, 12, 0, by omega, Or.inr (by omega), ?_⟩
  have h0 : collatz (3072 * u + 1525) = 9216 * u + 4576 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (9216 * u + 4576) = 4608 * u + 2288 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (4608 * u + 2288) = 2304 * u + 1144 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (2304 * u + 1144) = 1152 * u + 572 := by
    rw [collatz_even (by omega)]
    omega
  have h4 : collatz (1152 * u + 572) = 576 * u + 286 := by
    rw [collatz_even (by omega)]
    omega
  have h5 : collatz (576 * u + 286) = 288 * u + 143 := by
    rw [collatz_even (by omega)]
    omega
  have h6 : collatz (288 * u + 143) = 864 * u + 430 := by
    rw [collatz_odd (by omega)]
    omega
  have h7 : collatz (864 * u + 430) = 432 * u + 215 := by
    rw [collatz_even (by omega)]
    omega
  have h8 : collatz (432 * u + 215) = 1296 * u + 646 := by
    rw [collatz_odd (by omega)]
    omega
  have h9 : collatz (1296 * u + 646) = 648 * u + 323 := by
    rw [collatz_even (by omega)]
    omega
  have h10 : collatz (648 * u + 323) = 1944 * u + 970 := by
    rw [collatz_odd (by omega)]
    omega
  have h11 : collatz (1944 * u + 970) = 972 * u + 485 := by
    rw [collatz_even (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (x)))))))))))) = 972 * u + 485
  rw [he, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem markedMerge3072_1529 (x : Nat) (hx : x % 3072 = 1529) :
    ∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y := by
  let u := x / 3072
  have he : x = 3072 * u + 1529 := by dsimp [u]; omega
  refine ⟨2916 * u + 1453, 13, 0, by omega, Or.inl (by omega), ?_⟩
  have h0 : collatz (3072 * u + 1529) = 9216 * u + 4588 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (9216 * u + 4588) = 4608 * u + 2294 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (4608 * u + 2294) = 2304 * u + 1147 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (2304 * u + 1147) = 6912 * u + 3442 := by
    rw [collatz_odd (by omega)]
    omega
  have h4 : collatz (6912 * u + 3442) = 3456 * u + 1721 := by
    rw [collatz_even (by omega)]
    omega
  have h5 : collatz (3456 * u + 1721) = 10368 * u + 5164 := by
    rw [collatz_odd (by omega)]
    omega
  have h6 : collatz (10368 * u + 5164) = 5184 * u + 2582 := by
    rw [collatz_even (by omega)]
    omega
  have h7 : collatz (5184 * u + 2582) = 2592 * u + 1291 := by
    rw [collatz_even (by omega)]
    omega
  have h8 : collatz (2592 * u + 1291) = 7776 * u + 3874 := by
    rw [collatz_odd (by omega)]
    omega
  have h9 : collatz (7776 * u + 3874) = 3888 * u + 1937 := by
    rw [collatz_even (by omega)]
    omega
  have h10 : collatz (3888 * u + 1937) = 11664 * u + 5812 := by
    rw [collatz_odd (by omega)]
    omega
  have h11 : collatz (11664 * u + 5812) = 5832 * u + 2906 := by
    rw [collatz_even (by omega)]
    omega
  have h12 : collatz (5832 * u + 2906) = 2916 * u + 1453 := by
    rw [collatz_even (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (x))))))))))))) = 2916 * u + 1453
  rw [he, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

def remainingMarkedMod3072 : List Nat := [41, 121, 137, 169, 233, 377, 425, 509, 521, 553, 637, 649, 745, 793, 889, 905, 937, 1001, 1021, 1033, 1145, 1193, 1273, 1321, 1417, 1513, 1577, 1661, 1673, 1705, 1769, 1789, 1801, 1817, 1913, 1961, 2041, 2045, 2057, 2089, 2185, 2281, 2297, 2345, 2425, 2441, 2473, 2537, 2557, 2569, 2729, 2813, 2825, 2953, 3049, 3061, 3065]
private def coveredMarkedMod3072 : List Nat := [125, 253, 265, 281, 505, 761, 809, 1277, 1289, 1525, 1529, 1657, 2173, 2329, 2681, 2809, 2857]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem remaining_mod3072_table : ∀ r : Fin 3072,
    r.val % 1536 ∈ remainingMarkedMod1536 → r.val ∉ coveredMarkedMod3072 →
    r.val ∈ remainingMarkedMod3072 := by decide

theorem reaches_one_iff_lower_return_remaining_mod3072 :
    (∀ x : Nat, 0 < x → ∃ t, citer t x = 1) ↔
    (∀ x : Nat, 1 < x → (x % 12 = 1 ∨ x % 12 = 5) →
      x % 3072 ∈ remainingMarkedMod3072 →
      ∃ t, citer t x < x ∧ (citer t x % 12 = 1 ∨ citer t x % 12 = 5)) := by
  constructor
  · intro h x hx hm _
    exact reaches_one_iff_lower_return_mod_twelve.mp h x hx hm
  · intro h
    apply reaches_one_iff_mod_twelve.mpr
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro hm
      by_cases h1 : x = 1
      · exact ⟨0, h1⟩
      have hx : 1 < x := by rcases hm with h | h <;> omega
      by_cases h16 : x % 16 = 1
      · obtain ⟨hlt, hr⟩ := lower_return_mod_sixteen x hx h16
        obtain ⟨s, hs⟩ := ih _ hlt (Or.inl hr)
        exact ⟨s + 3, (cadd s 3 x).trans hs⟩
      by_cases h48 : x % 48 = 5
      · obtain ⟨y, hlt, hy, heq⟩ := smaller_marked_common_iterate_mod48_five x h48
        exact reaches_one_of_common_iterate x y 3 1 heq (ih y hlt (Or.inl hy))
      by_cases h89 : x % 384 = 89
      · obtain ⟨y, hlt, hy, heq⟩ := smaller_marked_common_iterate_mod384_89 x h89
        exact reaches_one_of_common_iterate x y 8 1 heq (ih y hlt hy)
      by_cases h185 : x % 384 = 185
      · obtain ⟨y, hlt, hy, heq⟩ := smaller_marked_common_iterate_mod384_185 x h185
        exact reaches_one_of_common_iterate x y 8 0 heq (ih y hlt hy)
      by_cases h329 : x % 384 = 329
      · obtain ⟨y, hlt, hy, heq⟩ := smaller_marked_common_iterate_mod384_329 x h329
        exact reaches_one_of_common_iterate x y 10 4 heq (ih y hlt hy)
      by_cases h13 : x % 384 = 13
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge13 x h13
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h29 : x % 384 = 29
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge29 x h29
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h37 : x % 384 = 37
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge37 x h37
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h61 : x % 384 = 61
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge61 x h61
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h73 : x % 384 = 73
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge73 x h73
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h77 : x % 384 = 77
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge77 x h77
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h85 : x % 384 = 85
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge85 x h85
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h109 : x % 384 = 109
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge109 x h109
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h133 : x % 384 = 133
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge133 x h133
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h157 : x % 384 = 157
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge157 x h157
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h173 : x % 384 = 173
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge173 x h173
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h181 : x % 384 = 181
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge181 x h181
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h205 : x % 384 = 205
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge205 x h205
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h217 : x % 384 = 217
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge217 x h217
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h221 : x % 384 = 221
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge221 x h221
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h229 : x % 384 = 229
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge229 x h229
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h269 : x % 384 = 269
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge269 x h269
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h277 : x % 384 = 277
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge277 x h277
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h301 : x % 384 = 301
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge301 x h301
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h313 : x % 384 = 313
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge313 x h313
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h317 : x % 384 = 317
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge317 x h317
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h325 : x % 384 = 325
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge325 x h325
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h349 : x % 384 = 349
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge349 x h349
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h365 : x % 384 = 365
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge365 x h365
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      have hx12 : (x % 384) % 12 = x % 12 := Nat.mod_mod_of_dvd x (by decide)
      have hx16 : (x % 384) % 16 = x % 16 := Nat.mod_mod_of_dvd x (by decide)
      have hx48 : (x % 384) % 48 = x % 48 := Nat.mod_mod_of_dvd x (by decide)
      have hr0 := remaining_mod384_table ⟨x % 384, Nat.mod_lt x (by decide)⟩
      simp only [hx12, hx16, hx48] at hr0
      have hcovered : x % 384 ∉ coveredMarkedMod384 := by
        simp [coveredMarkedMod384, h89, h185, h329, h13, h29, h37, h61, h73, h77, h85, h109, h133, h157, h173, h181, h205, h217, h221, h229, h269, h277, h301, h313, h317, h325, h349, h365]
      have hr : x % 384 ∈ remainingMarkedMod384 := hr0 hm h16 h48 hcovered
      by_cases hd409 : x % 768 = 409
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge768_409 x hd409
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hd617 : x % 768 = 617
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge768_617 x hd617
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hd665 : x % 768 = 665
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge768_665 x hd665
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hd361 : x % 768 = 361
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge768_361 x hd361
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hd373 : x % 768 = 373
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge768_373 x hd373
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      have hx384 : (x % 768) % 384 = x % 384 := Nat.mod_mod_of_dvd x (by decide)
      have hr768 := remaining_mod768_table ⟨x % 768, Nat.mod_lt x (by decide)⟩
      simp only [hx384] at hr768
      have hleft := hr768 hr hd409 hd617 hd665 hd361 hd373
      by_cases hnew25 : x % 1536 = 25
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge1536_25 x hnew25
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hnew893 : x % 1536 = 893
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge1536_893 x hnew893
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hnew1405 : x % 1536 = 1405
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge1536_1405 x hnew1405
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hnew1049 : x % 1536 = 1049
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge1536_1049 x hnew1049
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hnew757 : x % 1536 = 757
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge1536_757 x hnew757
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      have hx768 : (x % 1536) % 768 = x % 768 := Nat.mod_mod_of_dvd x (by decide)
      have hr1536 := remaining_mod1536_table ⟨x % 1536, Nat.mod_lt x (by decide)⟩
      simp only [hx768] at hr1536
      have hlast := hr1536 hleft hnew25 hnew893 hnew1405 hnew1049 hnew757
      by_cases hcap1657 : x % 3072 = 1657
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge3072_1657 x hcap1657
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hcap125 : x % 3072 = 125
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge3072_125 x hcap125
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hcap253 : x % 3072 = 253
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge3072_253 x hcap253
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hcap265 : x % 3072 = 265
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge3072_265 x hcap265
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hcap281 : x % 3072 = 281
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge3072_281 x hcap281
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hcap505 : x % 3072 = 505
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge3072_505 x hcap505
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hcap2173 : x % 3072 = 2173
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge3072_2173 x hcap2173
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hcap761 : x % 3072 = 761
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge3072_761 x hcap761
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hcap2329 : x % 3072 = 2329
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge3072_2329 x hcap2329
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hcap809 : x % 3072 = 809
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge3072_809 x hcap809
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hcap2681 : x % 3072 = 2681
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge3072_2681 x hcap2681
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hcap2809 : x % 3072 = 2809
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge3072_2809 x hcap2809
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hcap1277 : x % 3072 = 1277
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge3072_1277 x hcap1277
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hcap1289 : x % 3072 = 1289
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge3072_1289 x hcap1289
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hcap2857 : x % 3072 = 2857
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge3072_2857 x hcap2857
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hcap1525 : x % 3072 = 1525
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge3072_1525 x hcap1525
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hcap1529 : x % 3072 = 1529
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge3072_1529 x hcap1529
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      have hx1536 : (x % 3072) % 1536 = x % 1536 := Nat.mod_mod_of_dvd x (by decide)
      have ht := remaining_mod3072_table ⟨x % 3072, Nat.mod_lt x (by decide)⟩
      simp only [hx1536] at ht
      have hnot : x % 3072 ∉ coveredMarkedMod3072 := by
        simp [coveredMarkedMod3072, hcap125, hcap253, hcap265, hcap281, hcap505, hcap761, hcap809, hcap1277, hcap1289, hcap1525, hcap1529, hcap1657, hcap2173, hcap2329, hcap2681, hcap2809, hcap2857]
      obtain ⟨t, hlt, hy⟩ := h x hx hm (ht hlast hnot)
      obtain ⟨s, hs⟩ := ih _ hlt hy
      exact ⟨s + t, (cadd s t x).trans hs⟩

end CollatzBridgeNoMeet
#print axioms CollatzBridgeNoMeet.reaches_one_iff_lower_return_remaining_mod3072

namespace CollatzBridgeNoMeet
open CollatzIterate CollatzBridgeSuff

theorem smaller_marked_preimage_mod108 (x : Nat) (hr : x % 108 = 29) :
    ∃ y, y < x ∧ y % 12 = 1 ∧ citer 5 y = x := by
  let u := x / 108
  have hx : x = 108*u+29 := by dsimp [u]; omega
  let y := 96*u+25
  have h1 : citer 1 y = 288*u+76 := by
    change collatz y = _
    rw [collatz_odd (by dsimp [y]; omega)]
    dsimp [y]
    omega
  have h2 : citer 2 y = 144*u+38 := by
    change collatz (citer 1 y) = _
    rw [h1, collatz_even (by omega)]
    omega
  have h3 : citer 3 y = 72*u+19 := by
    change collatz (citer 2 y) = _
    rw [h2, collatz_even (by omega)]
    omega
  have h4 : citer 4 y = 216*u+58 := by
    change collatz (citer 3 y) = _
    rw [h3, collatz_odd (by omega)]
    omega
  have h5 : citer 5 y = x := by
    change collatz (citer 4 y) = _
    rw [h4, collatz_even (by omega)]
    omega
  exact ⟨y, by dsimp [y]; omega, by dsimp [y]; omega, h5⟩

theorem smaller_marked_preimage_mod324 (x : Nat) (hr : x % 324 = 125) :
    ∃ y : Nat, y < x ∧ y % 12 = 1 ∧ citer 7 y = x := by
  let u := x / 324
  have hx : x = 324 * u + 125 := by dsimp [u]; omega
  refine ⟨192 * u + 73, by omega, by omega, ?_⟩
  have h0 : collatz (192 * u + 73) = 576 * u + 220 := by
    rw [collatz_odd (by omega)]
    omega
  have h1 : collatz (576 * u + 220) = 288 * u + 110 := by
    rw [collatz_even (by omega)]
    omega
  have h2 : collatz (288 * u + 110) = 144 * u + 55 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (144 * u + 55) = 432 * u + 166 := by
    rw [collatz_odd (by omega)]
    omega
  have h4 : collatz (432 * u + 166) = 216 * u + 83 := by
    rw [collatz_even (by omega)]
    omega
  have h5 : collatz (216 * u + 83) = 648 * u + 250 := by
    rw [collatz_odd (by omega)]
    omega
  have h6 : collatz (648 * u + 250) = 324 * u + 125 := by
    rw [collatz_even (by omega)]
    omega
  change collatz (collatz (collatz (collatz (collatz (collatz (collatz (192 * u + 73))))))) = x
  rw [h0, h1, h2, h3, h4, h5, h6]
  exact hx.symm

private theorem reaches_one_of_remaining_descent_or_merge
    (h : ∀ x : Nat, 1 < x → (x % 12 = 1 ∨ x % 12 = 5) →
      x % 3072 ∈ remainingMarkedMod3072 → x % 108 ≠ 29 → x % 324 ≠ 125 →
      (∃ t, citer t x < x ∧ (citer t x % 12 = 1 ∨ citer t x % 12 = 5)) ∨
      (∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y)) :
    (∀ x : Nat, 0 < x → ∃ t, citer t x = 1) := by
    apply reaches_one_iff_mod_twelve.mpr
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro hm
      by_cases h1 : x = 1
      · exact ⟨0, h1⟩
      have hx : 1 < x := by rcases hm with h | h <;> omega
      by_cases h16 : x % 16 = 1
      · obtain ⟨hlt, hr⟩ := lower_return_mod_sixteen x hx h16
        obtain ⟨s, hs⟩ := ih _ hlt (Or.inl hr)
        exact ⟨s + 3, (cadd s 3 x).trans hs⟩
      by_cases h48 : x % 48 = 5
      · obtain ⟨y, hlt, hy, heq⟩ := smaller_marked_common_iterate_mod48_five x h48
        exact reaches_one_of_common_iterate x y 3 1 heq (ih y hlt (Or.inl hy))
      by_cases h89 : x % 384 = 89
      · obtain ⟨y, hlt, hy, heq⟩ := smaller_marked_common_iterate_mod384_89 x h89
        exact reaches_one_of_common_iterate x y 8 1 heq (ih y hlt hy)
      by_cases h185 : x % 384 = 185
      · obtain ⟨y, hlt, hy, heq⟩ := smaller_marked_common_iterate_mod384_185 x h185
        exact reaches_one_of_common_iterate x y 8 0 heq (ih y hlt hy)
      by_cases h329 : x % 384 = 329
      · obtain ⟨y, hlt, hy, heq⟩ := smaller_marked_common_iterate_mod384_329 x h329
        exact reaches_one_of_common_iterate x y 10 4 heq (ih y hlt hy)
      by_cases h13 : x % 384 = 13
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge13 x h13
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h29 : x % 384 = 29
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge29 x h29
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h37 : x % 384 = 37
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge37 x h37
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h61 : x % 384 = 61
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge61 x h61
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h73 : x % 384 = 73
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge73 x h73
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h77 : x % 384 = 77
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge77 x h77
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h85 : x % 384 = 85
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge85 x h85
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h109 : x % 384 = 109
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge109 x h109
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h133 : x % 384 = 133
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge133 x h133
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h157 : x % 384 = 157
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge157 x h157
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h173 : x % 384 = 173
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge173 x h173
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h181 : x % 384 = 181
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge181 x h181
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h205 : x % 384 = 205
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge205 x h205
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h217 : x % 384 = 217
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge217 x h217
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h221 : x % 384 = 221
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge221 x h221
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h229 : x % 384 = 229
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge229 x h229
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h269 : x % 384 = 269
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge269 x h269
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h277 : x % 384 = 277
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge277 x h277
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h301 : x % 384 = 301
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge301 x h301
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h313 : x % 384 = 313
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge313 x h313
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h317 : x % 384 = 317
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge317 x h317
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h325 : x % 384 = 325
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge325 x h325
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h349 : x % 384 = 349
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge349 x h349
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases h365 : x % 384 = 365
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge365 x h365
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      have hx12 : (x % 384) % 12 = x % 12 := Nat.mod_mod_of_dvd x (by decide)
      have hx16 : (x % 384) % 16 = x % 16 := Nat.mod_mod_of_dvd x (by decide)
      have hx48 : (x % 384) % 48 = x % 48 := Nat.mod_mod_of_dvd x (by decide)
      have hr0 := remaining_mod384_table ⟨x % 384, Nat.mod_lt x (by decide)⟩
      simp only [hx12, hx16, hx48] at hr0
      have hcovered : x % 384 ∉ coveredMarkedMod384 := by
        simp [coveredMarkedMod384, h89, h185, h329, h13, h29, h37, h61, h73, h77, h85, h109, h133, h157, h173, h181, h205, h217, h221, h229, h269, h277, h301, h313, h317, h325, h349, h365]
      have hr : x % 384 ∈ remainingMarkedMod384 := hr0 hm h16 h48 hcovered
      by_cases hd409 : x % 768 = 409
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge768_409 x hd409
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hd617 : x % 768 = 617
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge768_617 x hd617
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hd665 : x % 768 = 665
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge768_665 x hd665
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hd361 : x % 768 = 361
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge768_361 x hd361
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hd373 : x % 768 = 373
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge768_373 x hd373
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      have hx384 : (x % 768) % 384 = x % 384 := Nat.mod_mod_of_dvd x (by decide)
      have hr768 := remaining_mod768_table ⟨x % 768, Nat.mod_lt x (by decide)⟩
      simp only [hx384] at hr768
      have hleft := hr768 hr hd409 hd617 hd665 hd361 hd373
      by_cases hnew25 : x % 1536 = 25
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge1536_25 x hnew25
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hnew893 : x % 1536 = 893
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge1536_893 x hnew893
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hnew1405 : x % 1536 = 1405
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge1536_1405 x hnew1405
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hnew1049 : x % 1536 = 1049
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge1536_1049 x hnew1049
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hnew757 : x % 1536 = 757
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge1536_757 x hnew757
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      have hx768 : (x % 1536) % 768 = x % 768 := Nat.mod_mod_of_dvd x (by decide)
      have hr1536 := remaining_mod1536_table ⟨x % 1536, Nat.mod_lt x (by decide)⟩
      simp only [hx768] at hr1536
      have hlast := hr1536 hleft hnew25 hnew893 hnew1405 hnew1049 hnew757
      by_cases hcap1657 : x % 3072 = 1657
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge3072_1657 x hcap1657
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hcap125 : x % 3072 = 125
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge3072_125 x hcap125
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hcap253 : x % 3072 = 253
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge3072_253 x hcap253
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hcap265 : x % 3072 = 265
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge3072_265 x hcap265
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hcap281 : x % 3072 = 281
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge3072_281 x hcap281
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hcap505 : x % 3072 = 505
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge3072_505 x hcap505
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hcap2173 : x % 3072 = 2173
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge3072_2173 x hcap2173
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hcap761 : x % 3072 = 761
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge3072_761 x hcap761
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hcap2329 : x % 3072 = 2329
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge3072_2329 x hcap2329
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hcap809 : x % 3072 = 809
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge3072_809 x hcap809
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hcap2681 : x % 3072 = 2681
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge3072_2681 x hcap2681
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hcap2809 : x % 3072 = 2809
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge3072_2809 x hcap2809
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hcap1277 : x % 3072 = 1277
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge3072_1277 x hcap1277
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hcap1289 : x % 3072 = 1289
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge3072_1289 x hcap1289
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hcap2857 : x % 3072 = 2857
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge3072_2857 x hcap2857
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hcap1525 : x % 3072 = 1525
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge3072_1525 x hcap1525
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      by_cases hcap1529 : x % 3072 = 1529
      · obtain ⟨y, a, b, hlt, hy, heq⟩ := markedMerge3072_1529 x hcap1529
        exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)
      have hx1536 : (x % 3072) % 1536 = x % 1536 := Nat.mod_mod_of_dvd x (by decide)
      have ht := remaining_mod3072_table ⟨x % 3072, Nat.mod_lt x (by decide)⟩
      simp only [hx1536] at ht
      have hnot : x % 3072 ∉ coveredMarkedMod3072 := by
        simp [coveredMarkedMod3072, hcap125, hcap253, hcap265, hcap281, hcap505, hcap761, hcap809, hcap1277, hcap1289, hcap1525, hcap1529, hcap1657, hcap2173, hcap2329, hcap2681, hcap2809, hcap2857]
      by_cases h108 : x % 108 = 29
      · obtain ⟨y, hlt, hy, heq⟩ := smaller_marked_preimage_mod108 x h108
        exact reaches_one_of_common_iterate x y 0 5 heq.symm (ih y hlt (Or.inl hy))
      by_cases h324 : x % 324 = 125
      · obtain ⟨y, hlt, hy, heq⟩ := smaller_marked_preimage_mod324 x h324
        exact reaches_one_of_common_iterate x y 0 7 heq.symm (ih y hlt (Or.inl hy))
      rcases h x hx hm (ht hlast hnot) h108 h324 with ⟨t, hlt, hy⟩ | ⟨y, a, b, hlt, hy, heq⟩
      · obtain ⟨s, hs⟩ := ih _ hlt hy
        exact ⟨s + t, (cadd s t x).trans hs⟩
      · exact reaches_one_of_common_iterate x y a b heq (ih y hlt hy)

theorem reaches_one_iff_lower_return_remaining_with_preimages :
    (∀ x : Nat, 0 < x → ∃ t, citer t x = 1) ↔
    (∀ x : Nat, 1 < x → (x % 12 = 1 ∨ x % 12 = 5) →
      x % 3072 ∈ remainingMarkedMod3072 → x % 108 ≠ 29 → x % 324 ≠ 125 →
      ∃ t, citer t x < x ∧ (citer t x % 12 = 1 ∨ citer t x % 12 = 5)) := by
  constructor
  · intro h x hx hm _ _ _
    exact reaches_one_iff_lower_return_mod_twelve.mp h x hx hm
  · intro h
    apply reaches_one_of_remaining_descent_or_merge
    intro x hx hm hr h108 h324
    exact Or.inl (h x hx hm hr h108 h324)

private theorem same_72_5 (u : Nat) :
    citer 4 (72 * u + 5) = citer 5 (24 * u + 1) := by
  simp (disch := omega) only [citer, collatz_even, collatz_odd] <;> omega

private theorem same_108_101 (u : Nat) :
    citer 0 (108 * u + 101) = citer 5 (96 * u + 89) := by
  simp (disch := omega) only [citer, collatz_even, collatz_odd] <;> omega

private theorem same_324_233 (u : Nat) :
    citer 0 (324 * u + 233) = citer 7 (192 * u + 137) := by
  simp (disch := omega) only [citer, collatz_even, collatz_odd] <;> omega

private theorem same_288_181 (u : Nat) :
    citer 6 (288 * u + 181) = citer 6 (48 * u + 29) := by
  simp (disch := omega) only [citer, collatz_even, collatz_odd] <;> omega

private theorem reaches_one_of_remaining_after_merges
    (h : ∀ x : Nat, 1 < x → (x % 12 = 1 ∨ x % 12 = 5) →
      x % 3072 ∈ remainingMarkedMod3072 → x % 108 ≠ 29 → x % 324 ≠ 125 →
      x % 72 ≠ 5 → x % 108 ≠ 101 → x % 324 ≠ 233 → x % 288 ≠ 181 →
      (∃ t, citer t x < x ∧ (citer t x % 12 = 1 ∨ citer t x % 12 = 5)) ∨
      (∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y)) :
    ∀ x : Nat, 0 < x → ∃ t, citer t x = 1 := by
  apply reaches_one_of_remaining_descent_or_merge
  intro x hx hm hr h108 h324
  by_cases hr72 : x % 72 = 5
  · have hx' : x = 72 * (x / 72) + 5 := by omega
    apply Or.inr
    refine ⟨24 * (x / 72) + 1, 4, 5, by omega, Or.inl (by omega), ?_⟩
    conv_lhs => rw [hx']
    exact same_72_5 (x / 72)
  by_cases hr108 : x % 108 = 101
  · have hx' : x = 108 * (x / 108) + 101 := by omega
    apply Or.inr
    refine ⟨96 * (x / 108) + 89, 0, 5, by omega, Or.inr (by omega), ?_⟩
    conv_lhs => rw [hx']
    exact same_108_101 (x / 108)
  by_cases hr324 : x % 324 = 233
  · have hx' : x = 324 * (x / 324) + 233 := by omega
    apply Or.inr
    refine ⟨192 * (x / 324) + 137, 0, 7, by omega, Or.inr (by omega), ?_⟩
    conv_lhs => rw [hx']
    exact same_324_233 (x / 324)
  by_cases hr288 : x % 288 = 181
  · have hx' : x = 288 * (x / 288) + 181 := by omega
    apply Or.inr
    refine ⟨48 * (x / 288) + 29, 6, 6, by omega, Or.inr (by omega), ?_⟩
    conv_lhs => rw [hx']
    exact same_288_181 (x / 288)
  exact h x hx hm hr h108 h324 hr72 hr108 hr324 hr288

/-- Four further residue classes reach a common iterate with a smaller marked start. -/
theorem reaches_one_iff_lower_return_remaining_with_merges :
    (∀ x : Nat, 0 < x → ∃ t, citer t x = 1) ↔
    (∀ x : Nat, 1 < x → (x % 12 = 1 ∨ x % 12 = 5) →
      x % 3072 ∈ remainingMarkedMod3072 → x % 108 ≠ 29 → x % 324 ≠ 125 →
      x % 72 ≠ 5 → x % 108 ≠ 101 → x % 324 ≠ 233 → x % 288 ≠ 181 →
      ∃ t, citer t x < x ∧ (citer t x % 12 = 1 ∨ citer t x % 12 = 5)) := by
  constructor
  · intro h x hx hm _ _ _ _ _ _ _
    exact reaches_one_iff_lower_return_mod_twelve.mp h x hx hm
  · intro h
    apply reaches_one_of_remaining_after_merges
    intro x hx hm hr h108 h324 hr72 hr108 hr324 hr288
    exact Or.inl (h x hx hm hr h108 h324 hr72 hr108 hr324 hr288)

private theorem same_72_53 (u : Nat) :
    citer 3 (72 * u + 53) = citer 4 (24 * u + 17) := by
  simp (disch := omega) only [citer, collatz_even, collatz_odd] <;> omega

private theorem same_288_85 (u : Nat) :
    citer 5 (288 * u + 85) = citer 5 (48 * u + 13) := by
  simp (disch := omega) only [citer, collatz_even, collatz_odd] <;> omega

private theorem same_288_277 (u : Nat) :
    citer 5 (288 * u + 277) = citer 7 (192 * u + 181) := by
  simp (disch := omega) only [citer, collatz_even, collatz_odd] <;> omega

private theorem reaches_one_of_remaining_after_more_merges
    (h : ∀ x : Nat, 1 < x → (x % 12 = 1 ∨ x % 12 = 5) →
      x % 3072 ∈ remainingMarkedMod3072 → x % 108 ≠ 29 → x % 324 ≠ 125 →
      x % 72 ≠ 5 → x % 108 ≠ 101 → x % 324 ≠ 233 → x % 288 ≠ 181 →
      x % 72 ≠ 53 → x % 288 ≠ 85 → x % 288 ≠ 277 →
      (∃ t, citer t x < x ∧ (citer t x % 12 = 1 ∨ citer t x % 12 = 5)) ∨
      (∃ y a b : Nat, y < x ∧ (y % 12 = 1 ∨ y % 12 = 5) ∧ citer a x = citer b y)) :
    ∀ x : Nat, 0 < x → ∃ t, citer t x = 1 := by
  apply reaches_one_of_remaining_after_merges
  intro x hx hm hr h108 h324 hr72 hr108 hr324 hr288
  by_cases hr53 : x % 72 = 53
  · have hx' : x = 72 * (x / 72) + 53 := by omega
    apply Or.inr
    refine ⟨24 * (x / 72) + 17, 3, 4, by omega, Or.inr (by omega), ?_⟩
    conv_lhs => rw [hx']
    exact same_72_53 (x / 72)
  by_cases hr85 : x % 288 = 85
  · have hx' : x = 288 * (x / 288) + 85 := by omega
    apply Or.inr
    refine ⟨48 * (x / 288) + 13, 5, 5, by omega, Or.inl (by omega), ?_⟩
    conv_lhs => rw [hx']
    exact same_288_85 (x / 288)
  by_cases hr277 : x % 288 = 277
  · have hx' : x = 288 * (x / 288) + 277 := by omega
    apply Or.inr
    refine ⟨192 * (x / 288) + 181, 5, 7, by omega, Or.inl (by omega), ?_⟩
    conv_lhs => rw [hx']
    exact same_288_277 (x / 288)
  exact h x hx hm hr h108 h324 hr72 hr108 hr324 hr288 hr53 hr85 hr277

/-- Three further classes have a common iterate with a smaller marked start. -/
theorem reaches_one_iff_lower_return_remaining_with_more_merges :
    (∀ x : Nat, 0 < x → ∃ t, citer t x = 1) ↔
    (∀ x : Nat, 1 < x → (x % 12 = 1 ∨ x % 12 = 5) →
      x % 3072 ∈ remainingMarkedMod3072 → x % 108 ≠ 29 → x % 324 ≠ 125 →
      x % 72 ≠ 5 → x % 108 ≠ 101 → x % 324 ≠ 233 → x % 288 ≠ 181 →
      x % 72 ≠ 53 → x % 288 ≠ 85 → x % 288 ≠ 277 →
      ∃ t, citer t x < x ∧ (citer t x % 12 = 1 ∨ citer t x % 12 = 5)) := by
  constructor
  · intro h x hx hm _ _ _ _ _ _ _ _ _ _
    exact reaches_one_iff_lower_return_mod_twelve.mp h x hx hm
  · intro h
    apply reaches_one_of_remaining_after_more_merges
    intro x hx hm hr h108 h324 hr72 hr108 hr324 hr288 hr53 hr85 hr277
    exact Or.inl (h x hx hm hr h108 h324 hr72 hr108 hr324 hr288 hr53 hr85 hr277)

private theorem same_2048_521 (u : Nat) :
    citer 15 (2048 * u + 521) = citer 5 (432 * u + 109) := by
  have h0 : citer 4 (2048 * u + 521) = 4608 * u + 1174 := by
    simp (disch := omega) only [citer, collatz_even, collatz_odd]
    omega
  rw [show 15 = 11 + 4 by decide, cadd, h0]
  have h1 : citer 4 (4608 * u + 1174) = 10368 * u + 2644 := by
    simp (disch := omega) only [citer, collatz_even, collatz_odd]
    omega
  rw [show 11 = 7 + 4 by decide, cadd, h1]
  have h2 : citer 4 (10368 * u + 2644) = 3888 * u + 992 := by
    simp (disch := omega) only [citer, collatz_even, collatz_odd]
    omega
  rw [show 7 = 3 + 4 by decide, cadd, h2]
  have h3 : citer 3 (3888 * u + 992) = 486 * u + 124 := by
    simp (disch := omega) only [citer, collatz_even]
    omega
  rw [h3]
  simp (disch := omega) only [citer, collatz_even, collatz_odd]
  omega

private theorem same_2048_1545 (u : Nat) :
    citer 16 (2048 * u + 1545) = citer 3 (1944 * u + 1469) := by
  have h0 : citer 4 (2048 * u + 1545) = 4608 * u + 3478 := by
    simp (disch := omega) only [citer, collatz_even, collatz_odd]
    omega
  rw [show 16 = 12 + 4 by decide, cadd, h0]
  have h1 : citer 4 (4608 * u + 3478) = 10368 * u + 7828 := by
    simp (disch := omega) only [citer, collatz_even, collatz_odd]
    omega
  rw [show 12 = 8 + 4 by decide, cadd, h1]
  have h2 : citer 4 (10368 * u + 7828) = 3888 * u + 2936 := by
    simp (disch := omega) only [citer, collatz_even, collatz_odd]
    omega
  rw [show 8 = 4 + 4 by decide, cadd, h2]
  have h3 : citer 4 (3888 * u + 2936) = 1458 * u + 1102 := by
    simp (disch := omega) only [citer, collatz_even, collatz_odd]
    omega
  rw [h3]
  simp (disch := omega) only [citer, collatz_even, collatz_odd]
  omega

/-- Splitting modulo 2048 eliminates the entire class 521 modulo 1024. -/
theorem reaches_one_iff_lower_return_remaining_with_mod1024_521 :
    (∀ x : Nat, 0 < x → ∃ t, citer t x = 1) ↔
    (∀ x : Nat, 1 < x → (x % 12 = 1 ∨ x % 12 = 5) →
      x % 3072 ∈ remainingMarkedMod3072 → x % 108 ≠ 29 → x % 324 ≠ 125 →
      x % 72 ≠ 5 → x % 108 ≠ 101 → x % 324 ≠ 233 → x % 288 ≠ 181 →
      x % 72 ≠ 53 → x % 288 ≠ 85 → x % 288 ≠ 277 →
      x % 1024 ≠ 521 →
      ∃ t, citer t x < x ∧ (citer t x % 12 = 1 ∨ citer t x % 12 = 5)) := by
  constructor
  · intro h x hx hm _ _ _ _ _ _ _ _ _ _ _
    exact reaches_one_iff_lower_return_mod_twelve.mp h x hx hm
  · intro h
    apply reaches_one_of_remaining_after_more_merges
    intro x hx hm hr h108 h324 hr72 hr108 hr324 hr288 hr53 hr85 hr277
    by_cases h521 : x % 1024 = 521
    · have hs : x % 2048 = 521 ∨ x % 2048 = 1545 := by omega
      rcases hs with hsmall | hlarge
      · have hx' : x = 2048 * (x / 2048) + 521 := by omega
        apply Or.inr
        refine ⟨432 * (x / 2048) + 109, 15, 5, by omega, Or.inl (by omega), ?_⟩
        conv_lhs => rw [hx']
        exact same_2048_521 (x / 2048)
      · have hx' : x = 2048 * (x / 2048) + 1545 := by omega
        apply Or.inr
        refine ⟨1944 * (x / 2048) + 1469, 16, 3, by omega, Or.inr (by omega), ?_⟩
        conv_lhs => rw [hx']
        exact same_2048_1545 (x / 2048)
    exact Or.inl (h x hx hm hr h108 h324 hr72 hr108 hr324 hr288 hr53 hr85 hr277 h521)

end CollatzBridgeNoMeet
#print axioms CollatzBridgeNoMeet.reaches_one_iff_lower_return_remaining_with_preimages
#print axioms CollatzBridgeNoMeet.reaches_one_iff_lower_return_remaining_with_merges
#print axioms CollatzBridgeNoMeet.reaches_one_iff_lower_return_remaining_with_more_merges
#print axioms CollatzBridgeNoMeet.reaches_one_iff_lower_return_remaining_with_mod1024_521

namespace CollatzBridgeNoMeet
open CollatzIterate CollatzBridgeSuff
theorem slow_first_return_rises_mod1536 (B : Nat) : ∃ x : Nat, (x % 1536 = 41 ∨ x % 1536 = 1193) ∧
    x < citer (12*B+11) x ∧
    (citer (12*B+11) x % 12 = 1 ∨ citer (12*B+11) x % 12 = 5) ∧
    ∀ t : Nat, 0 < t → t < 12*B+11 → ¬ (citer t x % 12 = 1 ∨ citer t x % 12 = 5) := by
  let u := gap48Param B
  let x := 48*u+41
  let z := 36*u+31
  have hxo : x % 2 = 1 := by dsimp [x]; omega
  have h1 : citer 1 x = 144*u+124 := by
    change collatz x = _
    rw [collatz_odd hxo]
    dsimp [x]
    omega
  have h2 : citer 2 x = 72*u+62 := by
    change collatz (citer 1 x) = _
    rw [h1, collatz_even (by omega)]
    omega
  have h3 : citer 3 x = z := by
    change collatz (citer 2 x) = _
    rw [h2, collatz_even (by omega)]
    dsimp [z]
    omega
  have hd : 2^(6*B+5) ∣ z+1 := by
    have hv : z+1 = 2^(6*B+5) := gap48Param_spec B
    rw [hv]
  have hres : x % 1536 = 41 ∨ x % 1536 = 1193 := by
    dsimp [x, u]
    cases B with
    | zero => decide
    | succ b =>
      change (48 * (64 * gap48Param b + 56) + 41) % 1536 = 41 ∨
        (48 * (64 * gap48Param b + 56) + 41) % 1536 = 1193
      omega
  refine ⟨x, hres, ?_, ?_, ?_⟩
  · let j := 6*B+4
    have hjd : 2^j ∣ z+1 := dvd_trans (Nat.pow_dvd_pow 2 (by dsimp [j]; omega)) hd
    have hstep : JosephusW.jnext z = 54*u+47 := by
      unfold JosephusW.jnext
      dsimp [z]
      omega
    have hge := CollatzBridgeDvd.jiter_ge (j-1) (JosephusW.jnext z) (by rw [hstep]; omega)
    rw [← jiter_shift, show j-1+1 = j by dsimp [j], hstep,
      JnextC.jiter_eq_citer_two_mul_of_dvd j z hjd] at hge
    rw [show 12*B+11 = (2*j)+3 by dsimp [j]; omega, cadd, h3]
    dsimp [x]
    omega
  · let j := 6*B+4
    have hjd : 2^j ∣ z+1 := dvd_trans (Nat.pow_dvd_pow 2 (by dsimp [j]; omega)) hd
    have hjodd := (JnextC.jiter_odd_prefix_iff (6*B+5) z).mpr hd j (by dsimp [j]; omega)
    have hjeven : JnextC.jiter (6*B+5) z % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one (JnextC.jiter (6*B+5) z) with he | ho
      · exact he
      · have hall (i : Nat) (hi : i < 6*B+6) : JnextC.jiter i z % 2 = 1 := by
          by_cases h : i = 6*B+5
          · rwa [h]
          · exact (JnextC.jiter_odd_prefix_iff (6*B+5) z).mpr hd i (by omega)
        have hbad := (JnextC.jiter_odd_prefix_iff (6*B+6) z).mp hall
        have hv : z+1 = 2^(6*B+5) := gap48Param_spec B
        have hle := Nat.le_of_dvd (show 0 < z+1 by omega) hbad
        rw [hv, show 6*B+6 = (6*B+5)+1 by omega, Nat.pow_succ] at hle
        have hpos : 0 < (2 : Nat)^(6*B+5) := Nat.two_pow_pos _
        omega
    have hn : JosephusW.jnext (JnextC.jiter j z) % 2 = 0 := hjeven
    have hfour : JnextC.jiter j z % 4 = 1 := by
      generalize JnextC.jiter j z = v at hjodd hn ⊢
      unfold JosephusW.jnext at hn
      omega
    rw [JnextC.jiter_eq_citer_two_mul_of_dvd j z hjd] at hfour
    have hz3 : z % 3 ≠ 0 := by dsimp [z]; omega
    have h3n := citer_preserves_not_mod_three (2*j) z hz3
    rw [show 12*B+11 = (2*j)+3 by dsimp [j]; omega, cadd, h3]
    omega
  · intro t ht hB
    by_cases h : t < 3
    · have ht' : t = 1 ∨ t = 2 := by omega
      rcases ht' with rfl | rfl
      · rw [h1]; omega
      · rw [h2]; omega
    · rw [show t = (t-3)+3 by omega, cadd, h3]
      exact gap48_unmarked_prefix (6*B+5) z (t-3) hd (by omega)
end CollatzBridgeNoMeet
#print axioms CollatzBridgeNoMeet.slow_first_return_rises_mod1536

namespace CollatzBridgeNoMeet
open CollatzIterate CollatzBridgeSuff

private theorem odd_prefix_scale_for_return (j z : Nat)
    (h : ∀ i < j, JnextC.jiter i z % 2 = 1) :
    2^j * (JnextC.jiter j z + 1) = 3^j * (z+1) := by
  induction j with
  | zero => simp [JnextC.jiter]
  | succ j ih =>
    have ho := h j (by omega)
    have hrec := ih (fun i hi => h i (by omega))
    have hs : 2 * (JnextC.jiter (j+1) z + 1) = 3 * (JnextC.jiter j z + 1) := by
      change 2 * (JosephusW.jnext (JnextC.jiter j z) + 1) = _
      have he := JnextC.two_jnext (JnextC.jiter j z)
      omega
    calc
      2^(j+1) * (JnextC.jiter (j+1) z + 1) =
          2^j * (2 * (JnextC.jiter (j+1) z + 1)) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ = 3 * (2^j * (JnextC.jiter j z + 1)) := by rw [hs]; ac_rfl
      _ = 3^(j+1) * (z+1) := by rw [hrec, Nat.pow_succ]; ac_rfl

/-- 慢返回构造的首次返回值加一恰为两倍的三的幂。 -/
theorem slow_first_return_exact_value (B : Nat) :
    citer (12*B+11) (48*gap48Param B+41) + 1 = 2 * 3^(6*B+4) := by
  let u := gap48Param B
  let x := 48*u+41
  let z := 36*u+31
  let j := 6*B+4
  have h3 : citer 3 x = z := by
    have ho : x % 2 = 1 := by dsimp [x]; omega
    have he : (3*x+1) % 2 = 0 := by omega
    have he' : ((3*x+1)/2) % 2 = 0 := by dsimp [x]; omega
    change collatz (collatz (collatz x)) = z
    rw [collatz_odd ho, collatz_even he, collatz_even he']
    dsimp [x,z]
    omega
  have hz : z+1 = 2^(j+1) := by
    simpa only [z,j,u,show 6*B+4+1 = 6*B+5 by omega] using gap48Param_spec B
  have hd : 2^j ∣ z+1 := by rw [hz]; exact Nat.pow_dvd_pow 2 (by omega)
  have h := odd_prefix_scale_for_return j z ((JnextC.jiter_odd_prefix_iff j z).mpr hd)
  rw [hz, show (2 : Nat)^(j+1) = 2^j * 2 from Nat.pow_succ 2 j] at h
  have h' : 2^j * (JnextC.jiter j z + 1) = 2^j * (2 * 3^j) := by
    rw [h]
    ac_rfl
  have hh := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos j) h'
  change citer (12*B+11) x + 1 = 2 * 3^j
  rw [show 12*B+11 = (2*j)+3 by dsimp [j]; omega, cadd, h3,
    ← JnextC.jiter_eq_citer_two_mul_of_dvd j z hd]
  exact hh

end CollatzBridgeNoMeet
#print axioms CollatzBridgeNoMeet.slow_first_return_exact_value

namespace CollatzBridgeNoMeet
open CollatzIterate

/-- The exact first return value grows at least exponentially relative to its start. -/
theorem slow_first_return_height_bound (B : Nat) :
    2^B * (48*gap48Param B+41) < citer (12*B+11) (48*gap48Param B+41) := by
  have hmain (b : Nat) : 2^(b+1) * (48*gap48Param b+41) ≤ 2 * 3^(6*b+4) := by
    induction b with
    | zero => decide
    | succ b ih =>
      let x := 48*gap48Param b+41
      have hx : 48*gap48Param (b+1)+41 ≤ 67*x := by
        change 48*(64*gap48Param b+56)+41 ≤ 67*x
        dsimp [x]
        omega
      calc
        2^(b+1+1) * (48*gap48Param (b+1)+41) ≤ 2^(b+1+1) * (67*x) :=
          Nat.mul_le_mul_left _ hx
        _ = 134 * (2^(b+1)*x) := by rw [Nat.pow_succ]; ring
        _ ≤ 134 * (2 * 3^(6*b+4)) := Nat.mul_le_mul_left _ ih
        _ ≤ 729 * (2 * 3^(6*b+4)) := Nat.mul_le_mul_right _ (by decide)
        _ = 2 * 3^(6*(b+1)+4) := by
          rw [show 6*(b+1)+4 = (6*b+4)+6 by omega, pow_add]
          ring
  have hh := hmain B
  rw [← slow_first_return_exact_value B, Nat.pow_succ, Nat.mul_comm (2^B) 2,
    Nat.mul_assoc] at hh
  have hp : 0 < 2^B * (48*gap48Param B+41) := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  have hx : 2 ≤ 48*gap48Param B+41 := by omega
  have hm := Nat.mul_le_mul_left (2^B) hx
  rw [Nat.mul_comm (2^B) 2] at hm
  have h2 : 2 ≤ 2*(2^B) := by have := Nat.two_pow_pos B; omega
  omega

end CollatzBridgeNoMeet
#print axioms CollatzBridgeNoMeet.slow_first_return_height_bound

namespace CollatzBridgeNoMeet
open CollatzIterate CollatzBridgeSuff

private theorem slow_return_witness (B : Nat) :
    let x := 48*gap48Param B+41
    (x % 1536 = 41 ∨ x % 1536 = 1193) ∧
    x < citer (12*B+11) x ∧
    (citer (12*B+11) x % 12 = 1 ∨ citer (12*B+11) x % 12 = 5) ∧
    ∀ t : Nat, 0 < t → t < 12*B+11 → ¬ (citer t x % 12 = 1 ∨ citer t x % 12 = 5) := by
  dsimp only
  let u := gap48Param B
  let x := 48*u+41
  let z := 36*u+31
  have hxo : x % 2 = 1 := by dsimp [x]; omega
  have h1 : citer 1 x = 144*u+124 := by
    change collatz x = _
    rw [collatz_odd hxo]
    dsimp [x]
    omega
  have h2 : citer 2 x = 72*u+62 := by
    change collatz (citer 1 x) = _
    rw [h1, collatz_even (by omega)]
    omega
  have h3 : citer 3 x = z := by
    change collatz (citer 2 x) = _
    rw [h2, collatz_even (by omega)]
    dsimp [z]
    omega
  have hd : 2^(6*B+5) ∣ z+1 := by
    have hv : z+1 = 2^(6*B+5) := gap48Param_spec B
    rw [hv]
  have hres : x % 1536 = 41 ∨ x % 1536 = 1193 := by
    dsimp [x, u]
    cases B with
    | zero => decide
    | succ b =>
      change (48 * (64 * gap48Param b + 56) + 41) % 1536 = 41 ∨
        (48 * (64 * gap48Param b + 56) + 41) % 1536 = 1193
      omega
  refine ⟨hres, ?_, ?_, ?_⟩
  · let j := 6*B+4
    have hjd : 2^j ∣ z+1 := dvd_trans (Nat.pow_dvd_pow 2 (by dsimp [j]; omega)) hd
    have hstep : JosephusW.jnext z = 54*u+47 := by
      unfold JosephusW.jnext
      dsimp [z]
      omega
    have hge := CollatzBridgeDvd.jiter_ge (j-1) (JosephusW.jnext z) (by rw [hstep]; omega)
    rw [← jiter_shift, show j-1+1 = j by dsimp [j], hstep,
      JnextC.jiter_eq_citer_two_mul_of_dvd j z hjd] at hge
    rw [show 12*B+11 = (2*j)+3 by dsimp [j]; omega, cadd, h3]
    omega
  · let j := 6*B+4
    have hjd : 2^j ∣ z+1 := dvd_trans (Nat.pow_dvd_pow 2 (by dsimp [j]; omega)) hd
    have hjodd := (JnextC.jiter_odd_prefix_iff (6*B+5) z).mpr hd j (by dsimp [j]; omega)
    have hjeven : JnextC.jiter (6*B+5) z % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one (JnextC.jiter (6*B+5) z) with he | ho
      · exact he
      · have hall (i : Nat) (hi : i < 6*B+6) : JnextC.jiter i z % 2 = 1 := by
          by_cases h : i = 6*B+5
          · rwa [h]
          · exact (JnextC.jiter_odd_prefix_iff (6*B+5) z).mpr hd i (by omega)
        have hbad := (JnextC.jiter_odd_prefix_iff (6*B+6) z).mp hall
        have hv : z+1 = 2^(6*B+5) := gap48Param_spec B
        have hle := Nat.le_of_dvd (show 0 < z+1 by omega) hbad
        rw [hv, show 6*B+6 = (6*B+5)+1 by omega, Nat.pow_succ] at hle
        have hpos : 0 < (2 : Nat)^(6*B+5) := Nat.two_pow_pos _
        omega
    have hn : JosephusW.jnext (JnextC.jiter j z) % 2 = 0 := hjeven
    have hfour : JnextC.jiter j z % 4 = 1 := by
      generalize JnextC.jiter j z = v at hjodd hn ⊢
      unfold JosephusW.jnext at hn
      omega
    rw [JnextC.jiter_eq_citer_two_mul_of_dvd j z hjd] at hfour
    have hz3 : z % 3 ≠ 0 := by dsimp [z]; omega
    have h3n := citer_preserves_not_mod_three (2*j) z hz3
    rw [show 12*B+11 = (2*j)+3 by dsimp [j]; omega, cadd, h3]
    omega
  · intro t ht hB
    by_cases h : t < 3
    · have ht' : t = 1 ∨ t = 2 := by omega
      rcases ht' with rfl | rfl
      · rw [h1]; omega
      · rw [h2]; omega
    · rw [show t = (t-3)+3 by omega, cadd, h3]
      exact gap48_unmarked_prefix (6*B+5) z (t-3) hd (by omega)

/-- 任给等待时限和高度倍数，同一条轨道的首次返回同时超过二者。 -/
theorem fixed_residue_late_high_return (W H : Nat) :
    ∃ x t : Nat, x % 1536 = 1193 ∧ W < t ∧ H * x < citer t x ∧
      (citer t x % 12 = 1 ∨ citer t x % 12 = 5) ∧
      ∀ i : Nat, 0 < i → i < t → ¬ (citer i x % 12 = 1 ∨ citer i x % 12 = 5) := by
  let B := W + H + 1
  let x := 48*gap48Param B+41
  let t := 12*B+11
  have hm : x % 1536 = 1193 := by
    change (48 * (64 * gap48Param (W+H) + 56) + 41) % 1536 = 1193
    omega
  have hp : H ≤ (2 : Nat)^B := by
    have hb := Nat.lt_two_pow_self (n := B)
    dsimp [B] at hb
    change H ≤ (2 : Nat)^(W+H+1)
    omega
  have hg : H*x < citer t x :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right x hp) (slow_first_return_height_bound B)
  obtain ⟨_, _, hmark, hno⟩ := slow_return_witness B
  exact ⟨x, t, hm, by dsimp [t, B]; omega, hg, hmark, hno⟩
end CollatzBridgeNoMeet
#print axioms CollatzBridgeNoMeet.fixed_residue_late_high_return

namespace CollatzBridgeNoMeet
open CollatzIterate CollatzBridgeSuff

private theorem slow_return_pow_residue (B : Nat) : (2 * 3^(6*B+4) : Nat) % 16 = 2 := by
  induction B with
  | zero => decide
  | succ b ih =>
    rw [show 6*(b+1)+4 = (6*b+4)+6 by omega, pow_add, ← Nat.mul_assoc, Nat.mul_mod, ih]
    decide

/-- The arbitrarily late and high first return itself lands in the three-step descent class. -/
theorem fixed_residue_late_high_return_hits_easy_class (W H : Nat) :
    ∃ x t : Nat, x % 1536 = 1193 ∧ W < t ∧ H*x < citer t x ∧
      (citer t x % 12 = 1 ∨ citer t x % 12 = 5) ∧ citer t x % 16 = 1 ∧
      citer (t+3) x < citer t x ∧ citer (t+3) x % 12 = 1 ∧
      ∀ i : Nat, 0 < i → i < t → ¬ (citer i x % 12 = 1 ∨ citer i x % 12 = 5) := by
  let B := W+H+1
  let x := 48*gap48Param B+41
  let t := 12*B+11
  have hm : x % 1536 = 1193 := by
    change (48 * (64 * gap48Param (W+H) + 56) + 41) % 1536 = 1193
    omega
  have hp : H ≤ (2 : Nat)^B := by
    have hb := Nat.lt_two_pow_self (n := B)
    dsimp [B] at hb
    change H ≤ (2 : Nat)^(W+H+1)
    omega
  have hg : H*x < citer t x :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right x hp) (slow_first_return_height_bound B)
  obtain ⟨_, hrise, hmark, hno⟩ := slow_return_witness B
  have hv : citer t x + 1 = 2 * 3^(6*B+4) := slow_first_return_exact_value B
  have hm16 : citer t x % 16 = 1 := by
    have hh := slow_return_pow_residue B
    rw [← hv] at hh
    omega
  have hx : 1 < x := by dsimp [x]; omega
  have hr : x < citer t x := hrise
  obtain ⟨hlt,hmod⟩ := lower_return_mod_sixteen (citer t x) (by omega) hm16
  have happ := cadd 3 t x
  refine ⟨x,t,hm,by dsimp [t,B]; omega,hg,hmark,hm16,?_,?_,hno⟩
  · simpa only [Nat.add_comm t 3, happ] using hlt
  · simpa only [Nat.add_comm t 3, happ] using hmod

end CollatzBridgeNoMeet
#print axioms CollatzBridgeNoMeet.fixed_residue_late_high_return_hits_easy_class


namespace CollatzBridgeNoMeet
open CollatzIterate CollatzBridgeSuff

/-- 首次返回后三步已有局部下降，但任给步数，仍可使该段轨道不跌破原起点。 -/
theorem easy_first_return_no_uniform_original_descent (W N : Nat) :
    ∃ x t : Nat, x % 1536 = 1193 ∧ W < t ∧
      (citer t x % 12 = 1 ∨ citer t x % 12 = 5) ∧
      citer (t+3) x < citer t x ∧
      (∀ i : Nat, 0 < i → i < t → ¬ (citer i x % 12 = 1 ∨ citer i x % 12 = 5)) ∧
      ∀ s ≤ N, x ≤ citer (t+s) x := by
  obtain ⟨x,t,hr,ht,hh,hm,_,hlt,_,hfirst⟩ :=
    fixed_residue_late_high_return_hits_easy_class W (2^N)
  refine ⟨x,t,hr,ht,hm,hlt,hfirst,?_⟩
  intro s hs
  have hp : 2^s ≤ (2 : Nat)^N := Nat.pow_le_pow_right (by decide) hs
  have hbound := Nat.le_trans (Nat.mul_le_mul_right x hp) (Nat.le_of_lt hh)
  rw [Nat.add_comm t s, cadd s t x]
  exact ge_of_pow_mul_le s x (citer t x) hbound

end CollatzBridgeNoMeet
#print axioms CollatzBridgeNoMeet.easy_first_return_no_uniform_original_descent

namespace CollatzBridgeNoMeet
open CollatzIterate

private theorem gap48_period_step (b : Nat) :
    gap48Param (b+27) % 1728 = (1216 * gap48Param b + 1080) % 1728 := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [show b+1+27 = (b+27)+1 by omega]
    change (64 * gap48Param (b+27) + 56) % 1728 =
      (1216 * (64 * gap48Param b + 56) + 1080) % 1728
    omega

private theorem gap48_period (n : Nat) : gap48Param (27*(n+1)) % 1728 = 1080 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 27*(n+1+1) = 27*(n+1)+27 by omega, gap48_period_step]
    omega

/-- 混合余数筛选留下的同一类起点，首次返回的时间和高度倍数都无统一上界。 -/
theorem remaining_residue_late_high_return (W H : Nat) :
    ∃ x t : Nat, x % 82944 = 51881 ∧ 1 < x ∧ (x % 12 = 1 ∨ x % 12 = 5) ∧
      x % 3072 ∈ remainingMarkedMod3072 ∧ x % 108 ≠ 29 ∧ x % 324 ≠ 125 ∧
      W < t ∧ H * x < citer t x ∧ (citer t x % 12 = 1 ∨ citer t x % 12 = 5) ∧
      ∀ i : Nat, 0 < i → i < t → ¬ (citer i x % 12 = 1 ∨ citer i x % 12 = 5) := by
  let B := 27*(W+H+1)
  let x := 48*gap48Param B+41
  let t := 12*B+11
  have hu : gap48Param B % 1728 = 1080 := gap48_period (W+H)
  have hx : x % 82944 = 51881 := by dsimp only [x]; omega
  have h3072 : x % 3072 = 2729 := by
    rw [← Nat.mod_mod_of_dvd x (by decide : 3072 ∣ 82944), hx]
  have h108 : x % 108 = 41 := by
    rw [← Nat.mod_mod_of_dvd x (by decide : 108 ∣ 82944), hx]
  have h324 : x % 324 = 41 := by
    rw [← Nat.mod_mod_of_dvd x (by decide : 324 ∣ 82944), hx]
  have hp : H ≤ (2 : Nat)^B := by
    have hb := Nat.lt_two_pow_self (n := B)
    dsimp only [B] at hb ⊢
    omega
  have hg : H*x < citer t x :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right x hp) (slow_first_return_height_bound B)
  obtain ⟨_, _, hmark, hno⟩ := slow_return_witness B
  exact ⟨x, t, hx, by omega, Or.inr (by omega), by rw [h3072]; decide,
    by omega, by omega, by dsimp [t,B]; omega, hg, hmark, hno⟩

end CollatzBridgeNoMeet
#print axioms CollatzBridgeNoMeet.remaining_residue_late_high_return

import AcceleratedIter
import JnextC
import CollatzBoundedOrbit

/-! 报三取整链在单独折半前的读数。约瑟夫递推和加速考拉兹轮均复用原定义。 -/
namespace ChainReading

open Accelerated JosephusW Finset

/-- 模三余一处停；其余正数沿唯一的取整前驱下降。零只作全函数的边界。 -/
def root (n : ℕ) : ℕ :=
  if n = 0 ∨ n % 3 = 1 then n else root (2 * n / 3)
termination_by n
decreasing_by omega

/-- 取整链不会改变根。 -/
theorem root_jnext (n : ℕ) : root (jnext n) = root n := by
  by_cases h : n = 0
  · subst n; rfl
  have h₀ : ¬ (jnext n = 0 ∨ jnext n % 3 = 1) := by unfold jnext; omega
  have h₁ : 2 * jnext n / 3 = n := by unfold jnext; omega
  rw [root.eq_1 (jnext n), ite_eq_right h₀, h₁]

/-- 链根不超过输入。 -/
theorem root_le (n : ℕ) : root n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [root.eq_1]
    split
    · exact Nat.le_refl _
    · exact (ih _ (show 2 * n / 3 < n by omega)).trans (by omega)

/-- 反查真的到达模三余一的根，并可从该根用报三取整走回输入。 -/
theorem root_spec (n : ℕ) (pos : 0 < n) :
    root n % 3 = 1 ∧ ∃ k : ℕ, jnext^[k] (root n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n % 3 = 1
    · rw [root.eq_1, ite_eq_left (Or.inr h)]
      exact ⟨h, 0, rfl⟩
    · have e : root n = root (2*n/3) := by rw [root.eq_1, ite_eq_right (by omega)]
      obtain ⟨hr, k, hk⟩ := ih (2*n/3) (by omega) (by omega)
      rw [e]
      refine ⟨hr, k+1, ?_⟩
      rw [Function.iterate_succ_apply', hk]
      unfold jnext
      omega

/-- 从 x 先走偶轮，再走 k 个奇轮，正好在 y 再次遇到偶数。 -/
def Next (x y : ℕ) : Prop :=
  0 < x ∧ x % 2 = 0 ∧ y % 2 = 0 ∧ ∃ k : ℕ,
    y = TcIter k (Tc x) ∧ ∀ i < k, TcIter i (Tc x) % 2 = 1

/-- 每个起点沿奇轮必遇偶数；递减参数是输入加一所含的二因子数的上界。 -/
private theorem reaches_even (n : ℕ) :
    ∃ k : ℕ, TcIter k n % 2 = 0 ∧ ∀ i < k, TcIter i n % 2 = 1 := by
  have aux : ∀ b x : ℕ, ¬ 2^b ∣ x+1 →
      ∃ k : ℕ, TcIter k x % 2 = 0 ∧ ∀ i < k, TcIter i x % 2 = 1 := by
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
      intro x hx
      by_cases he : x % 2 = 0
      · exact ⟨0, he, by simp⟩
      have hn : ¬ 2^b ∣ Tc x + 1 := by
        intro hd
        have h₁ : 2^(b+1) ∣ 3*(x+1) := by
          rw [Nat.pow_succ, show 3*(x+1) = (Tc x + 1)*2 by rw [Tc, ite_eq_right he]; omega]
          exact Nat.mul_dvd_mul_right hd 2
        exact hx ((show Nat.Coprime (2^(b+1)) 3 from
          (show Nat.Coprime 2 3 by decide).pow_left _).dvd_of_dvd_mul_left h₁)
      have shift : ∀ i, TcIter (i+1) x = TcIter i (Tc x) := by
        intro i
        induction i with
        | zero => rfl
        | succ i hi => rw [TcIter_succ (i+1), hi, TcIter_succ]
      obtain ⟨k, h, ho⟩ := ih (Tc x) hn
      refine ⟨k+1, by rw [shift, h], ?_⟩
      intro i hi
      cases i with
      | zero => change x % 2 = 1; omega
      | succ i => rw [shift]; exact ho _ (by omega)
  exact aux (n+1) n (Nat.not_dvd_of_pos_of_lt (by omega) (Nat.lt_two_pow_self))

/-- 相邻记录条件对任何正偶数都可实现。 -/
theorem next_exists {x : ℕ} (pos : 0 < x) (he : x % 2 = 0) : ∃ y, Next x y := by
  obtain ⟨k, h, ho⟩ := reaches_even (Tc x)
  exact ⟨_, pos, he, h, k, rfl, ho⟩

/-- 两个不同的首次命中时刻会让同一次输入既是奇数又是偶数。 -/
theorem next_unique {x y z : ℕ} (hy : Next x y) (hz : Next x z) : y = z := by
  obtain ⟨_, _, ey, i, rfl, oy⟩ := hy
  obtain ⟨_, _, ez, j, rfl, oz⟩ := hz
  rcases lt_trichotomy i j with lt | eq | gt
  · have := oz i lt; omega
  · rw [eq]
  · have := oy j gt; omega

/-- 对每个正偶数给出唯一的下一条记录，不要求轨道先回到 1。 -/
theorem next_total {x : ℕ} (pos : 0 < x) (he : x % 2 = 0) : ∃! y, Next x y := by
  obtain ⟨y, h⟩ := next_exists pos he
  exact ⟨y, h, fun _ h' => next_unique h' h⟩

/-- 两次折半之间不必知道奇轮数；它不影响右根。 -/
theorem next_root {x y : ℕ} (h : Next x y) : root y = root (x / 2) := by
  obtain ⟨_, he, hy, k, rfl, ho⟩ := h
  clear hy
  induction k with
  | zero => simp [TcIter, Tc, he]
  | succ k ih =>
    rw [TcIter_succ]
    have step : ∀ v, v % 2 = 1 → Tc v = jnext v := by
      intro v hv
      exact (Tc_eq_collatz_collatz_of_odd hv).trans (JnextC.jnext_odd v hv).symm
    rw [step _ (ho k (by omega)), root_jnext]
    exact ih (fun i hi => ho i (by omega))

/-- 两根恢复：不被三整除的折半输入由两次观测唯一决定。 -/
theorem recover {x y : ℕ} (h : Next x y) (hu : x % 3 ≠ 0) :
    x = max (root x) (2 * root y) := by
  rw [next_root h]
  have he := h.2.1
  have hx := root_le x
  have hy := root_le (x / 2)
  by_cases hr : x % 3 = 1
  · have e : root x = x := by rw [root.eq_1, ite_eq_left (Or.inr hr)]
    omega
  · have hq : x / 2 % 3 = 1 := by omega
    have e : root (x / 2) = x / 2 := by rw [root.eq_1, ite_eq_left (Or.inr hq)]
    omega

/-- 从一项模三非零的记录到下一项，余类不会变回零。 -/
theorem next_unit {x y : ℕ} (h : Next x y) (hu : x % 3 ≠ 0) : y % 3 ≠ 0 := by
  obtain ⟨_, he, _, k, rfl, ho⟩ := h
  cases k with
  | zero => simp [TcIter, Tc, he]; omega
  | succ k =>
    rw [TcIter_succ]
    have hodd := ho k (by omega)
    rw [Tc, ite_eq_right (by omega)]
    omega

private theorem rounding_agrees (k n : ℕ)
    (h : (∀ i < k, TcIter i n % 2 = 1) ∨
         (∀ i < k, JnextC.jiter i n % 2 = 1)) : TcIter k n = JnextC.jiter k n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e := ih (h.imp (fun ht i hi => ht i (by omega)) (fun hj i hi => hj i (by omega)))
    have ho : TcIter k n % 2 = 1 := by
      rcases h with ht | hj
      · exact ht k (by omega)
      · rw [e]; exact hj k (by omega)
    rw [TcIter_succ, JnextC.jiter, (Tc_eq_collatz_collatz_of_odd ho).trans (JnextC.jnext_odd _ ho).symm, e]

/-- 一条折半记录边，保留其后连续奇轮的确切次数。 -/
def NextWithOddCount (x y k : ℕ) : Prop :=
  0 < x ∧ x % 2 = 0 ∧ y % 2 = 0 ∧
    y = TcIter k (Tc x) ∧ ∀ i < k, TcIter i (Tc x) % 2 = 1

/-- 忘掉奇轮次数即得原有折半边。 -/
theorem next_iff_exists_odd_count {x y : ℕ} : Next x y ↔ ∃ k, NextWithOddCount x y k := by
  constructor
  · rintro ⟨pos, even, target, k, e, odds⟩
    exact ⟨k, pos, even, target, e, odds⟩
  · rintro ⟨k, pos, even, target, e, odds⟩
    exact ⟨pos, even, target, k, e, odds⟩

/-- 仿射等式不只证明边存在，还给出同一个奇轮次数。 -/
theorem nextWithOddCount_iff_affine {x y k : ℕ} : NextWithOddCount x y k ↔
    0 < x ∧ x % 2 = 0 ∧ y % 2 = 0 ∧
      2 ^ k * (y + 1) = 3 ^ k * (x / 2 + 1) := by
  constructor
  · rintro ⟨hp, he, hy, h, ho⟩
    have hx : Tc x = x / 2 := by simp [Tc, he]
    rw [hx] at h ho
    have hj : ∀ i < k, JnextC.jiter i (x / 2) % 2 = 1 := by
      intro i hi
      rw [← rounding_agrees i (x / 2) (Or.inl fun j hj => ho j (lt_trans hj hi))]
      exact ho i hi
    exact ⟨hp, he, hy, by
      rw [h, rounding_agrees k (x / 2) (Or.inl ho)]
      exact JnextC.odd_residue_affine _ _ ((JnextC.jiter_odd_prefix_iff _ _).mp hj)⟩
  · rintro ⟨hp, he, hy, h⟩
    have hc : (2 ^ k).Coprime (3 ^ k) := ((by decide : Nat.Coprime 2 3).pow_left k).pow_right k
    have hd : 2 ^ k ∣ x / 2 + 1 := hc.dvd_of_dvd_mul_left ⟨y+1, h.symm⟩
    have hj := (JnextC.jiter_odd_prefix_iff k (x / 2)).mpr hd
    have ey : y = JnextC.jiter k (x / 2) := by
      have e := h.trans (JnextC.odd_residue_affine k (x / 2) hd).symm
      have e' := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) e
      omega
    refine ⟨hp, he, hy, ?_, ?_⟩
    · simpa only [Tc, ite_eq_left he, rounding_agrees k (x / 2) (Or.inr hj)] using ey
    · intro i hi
      simpa only [Tc, ite_eq_left he, rounding_agrees i (x / 2) (Or.inr fun j hj' => hj j (lt_trans hj' hi))] using hj i hi

/-- 保留原来的无标签边接口。 -/
theorem next_iff_affine {x y : ℕ} : Next x y ↔
    0 < x ∧ x % 2 = 0 ∧ y % 2 = 0 ∧
      ∃ k : ℕ, 2 ^ k * (y + 1) = 3 ^ k * (x / 2 + 1) := by
  rw [next_iff_exists_odd_count]
  constructor
  · rintro ⟨k, edge⟩
    obtain ⟨pos, even, target, eq⟩ := nextWithOddCount_iff_affine.mp edge
    exact ⟨pos, even, target, k, eq⟩
  · rintro ⟨pos, even, target, k, eq⟩
    exact ⟨k, nextWithOddCount_iff_affine.mpr ⟨pos, even, target, eq⟩⟩

/-- 末点先重回偶数时，奇轮次数可以从起点直接读出。 -/
theorem nextWithOddCount_eq_factorization {x y k : ℕ} (h : NextWithOddCount x y k) :
    k = (x / 2 + 1).factorization 2 := by
  obtain ⟨_, _, even, eq⟩ := nextWithOddCount_iff_affine.mp h
  have hc : (2 ^ k).Coprime (3 ^ k) := ((by decide : Nat.Coprime 2 3).pow_left k).pow_right k
  obtain ⟨q, e⟩ := hc.dvd_of_dvd_mul_left ⟨y+1, eq.symm⟩
  have cancel : y+1 = 3^k*q := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2))
    rw [eq, e, mul_left_comm]
  have qodd : ¬ 2 ∣ q := by
    intro hd
    have hh := dvd_mul_of_dvd_right hd (3^k)
    rw [← cancel, Nat.dvd_iff_mod_eq_zero] at hh
    omega
  have posq : 0 < q := by
    by_contra! hz
    have hzero : q = 0 := by omega
    simp [hzero] at cancel
  rw [e, Nat.factorization_mul (Nat.pow_pos (by decide : 0 < 2)).ne' posq.ne',
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd qodd, add_zero,
    Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization_self (by decide : Nat.Prime 2)]
  simp

/-- 相同的奇轮标签对应同一斜率；起点的差按该斜率传递到末点。 -/
theorem same_odd_count_affine_difference {x y u v k : ℕ}
    (a : NextWithOddCount x y k) (b : NextWithOddCount u v k) :
    (2 : ℤ)^(k+1) * ((v : ℤ) - y) = (3 : ℤ)^k * ((u : ℤ) - x) := by
  obtain ⟨_, xe, _, h⟩ := nextWithOddCount_iff_affine.mp a
  obtain ⟨_, ue, _, g⟩ := nextWithOddCount_iff_affine.mp b
  have lift (s t : ℕ) (even : s % 2 = 0)
      (eq : 2^k * (t+1) = 3^k * (s/2+1)) :
      (2 : ℤ)^(k+1) * ((t : ℤ)+1) = (3 : ℤ)^k * ((s : ℤ)+2) := by
    have he : 2*(s/2+1) = s+2 := by omega
    have hh : 2^(k+1) * (t+1) = 3^k*(s+2) := by
      calc
        2^(k+1)*(t+1) = 2*(2^k*(t+1)) := by rw [Nat.pow_succ']; ring
        _ = 3^k*(2*(s/2+1)) := by rw [eq]; ring
        _ = _ := by rw [he]
    exact_mod_cast hh
  calc
    _ = (2 : ℤ)^(k+1)*((v : ℤ)+1) - 2^(k+1)*((y : ℤ)+1) := by ring
    _ = _ := by rw [lift u v ue g, lift x y xe h]; ring

/-- n 条相同标签且共含 k 次奇轮，起点差与末点差之间保留整条路径的斜率。 -/
theorem same_odd_labels_difference (u v : ℕ → ℕ) (label : ℕ → ℕ) (n : ℕ)
    (hu : ∀ i < n, NextWithOddCount (u i) (u (i+1)) (label i))
    (hv : ∀ i < n, NextWithOddCount (v i) (v (i+1)) (label i)) :
    let k := ∑ i ∈ Finset.range n, label i
    (2 : ℤ)^(n+k) * ((v n : ℤ) - u n) = (3 : ℤ)^k * ((v 0 : ℤ) - u 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (fun i hi ↦ hu i (by omega)) (fun i hi ↦ hv i (by omega))
    let k := ∑ i ∈ Finset.range n, label i
    change (2 : ℤ)^(n+k) * ((v n : ℤ) - u n) = _ at h
    simp only [Finset.sum_range_succ]
    change (2 : ℤ)^(n+1+(k+label n)) * ((v (n+1) : ℤ) - u (n+1)) = _
    have edge := same_odd_count_affine_difference (hu n (by omega)) (hv n (by omega))
    rw [show n+1+(k+label n) = (n+k)+(label n+1) by omega, pow_add, mul_assoc, edge]
    rw [← mul_left_comm, h, pow_add]
    ring

/-- 同标签的两条有限路径，其起点之差必为 2^(n+k) 的倍数。 -/
theorem same_odd_labels_start_gap (u v : ℕ → ℕ) (label : ℕ → ℕ) (n : ℕ)
    (hu : ∀ i < n, NextWithOddCount (u i) (u (i+1)) (label i))
    (hv : ∀ i < n, NextWithOddCount (v i) (v (i+1)) (label i)) :
    let k := ∑ i ∈ Finset.range n, label i
    2^(n+k) ∣ ((v 0 : ℤ) - u 0).natAbs := by
  let k := ∑ i ∈ Finset.range n, label i
  have h := congrArg Int.natAbs (same_odd_labels_difference u v label n hu hv)
  have h₂ : (2 : ℤ).natAbs = 2 := rfl
  have h₃ : (3 : ℤ).natAbs = 3 := rfl
  simp only [Int.natAbs_mul, Int.natAbs_pow, h₂, h₃] at h
  have cop : Nat.Coprime (2^(n+k)) (3^k) :=
    ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  exact cop.dvd_of_dvd_mul_left ⟨_, h.symm⟩

/-- 若两条无限折半路径的奇轮标签逐项相同，则起点相同。 -/
theorem same_infinite_odd_labels_start (u v : ℕ → ℕ) (label : ℕ → ℕ)
    (hu : ∀ i, NextWithOddCount (u i) (u (i+1)) (label i))
    (hv : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i)) : u 0 = v 0 := by
  by_contra ne
  let d := ((v 0 : ℤ) - u 0).natAbs
  have hd : 0 < d := Int.natAbs_pos.mpr (by omega)
  let k := ∑ i ∈ Finset.range d, label i
  have divides : 2^(d+k) ∣ d :=
    same_odd_labels_start_gap u v label d (fun i _ ↦ hu i) (fun i _ ↦ hv i)
  have lower : d < (2 : ℕ)^d := by
    induction d with
    | zero => decide
    | succ d ih => rw [Nat.pow_succ]; omega
  have le : (2 : ℕ)^d ≤ 2^(d+k) := Nat.pow_le_pow_right (by decide) (by omega)
  exact (not_le_of_gt lower) (le.trans (Nat.le_of_dvd hd divides))

/-- 奇轮标签最终周期，当且仅当折半状态最终周期；周期和起始时刻保持不变。 -/
theorem eventually_periodic_odd_labels_iff (v label : ℕ → ℕ)
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i)) (a p : ℕ) :
    (∀ i ≥ a, label (i+p) = label i) ↔ ∀ i ≥ a, v (i+p) = v i := by
  constructor
  · intro hp i hi
    let u (j : ℕ) := v ((i+j)+p)
    let w (j : ℕ) := v (i+j)
    let l (j : ℕ) := label (i+j)
    have hu (j : ℕ) : NextWithOddCount (u j) (u (j+1)) (l j) := by
      dsimp [u, l]
      rw [← hp (i+j) (by omega)]
      simpa only [show i+(j+1)+p = (i+j+p)+1 by omega] using h (i+j+p)
    have hw (j : ℕ) : NextWithOddCount (w j) (w (j+1)) (l j) := by
      dsimp [w, l]
      simpa only [show i+(j+1) = i+j+1 by omega] using h (i+j)
    simpa only [u, w, Nat.add_zero] using same_infinite_odd_labels_start u w l hu hw
  · intro hp i hi
    rw [nextWithOddCount_eq_factorization (h (i+p)), nextWithOddCount_eq_factorization (h i),
      hp i hi]

/-- 从偶数折半记录 y 反查：每个前驱由 y+1 的一个 3 的幂因子给出。 -/
theorem next_iff_predecessor {x y : ℕ} : Next x y ↔
    y % 2 = 0 ∧ ∃ k q : ℕ, 1 < 2^k * q ∧ y+1 = 3^k * q ∧
      x = 2 * (2^k * q - 1) := by
  rw [next_iff_affine]
  constructor
  · rintro ⟨hx, he, hy, k, hk⟩
    have cop : (3^k).Coprime (2^k) := ((by decide : Nat.Coprime 3 2).pow_left k).pow_right k
    obtain ⟨q, hq⟩ := cop.dvd_of_dvd_mul_left (show 3^k ∣ 2^k * (y+1) from ⟨_, hk⟩)
    rw [hq, mul_left_comm] at hk
    have eq := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 3)) hk
    exact ⟨hy, k, q, by omega, hq, by omega⟩
  · rintro ⟨hy, k, q, hp, hq, rfl⟩
    refine ⟨by omega, by omega, hy, k, ?_⟩
    have e : 2 * (2^k * q - 1) / 2 + 1 = 2^k * q := by omega
    rw [e, hq, mul_left_comm]

/-- 每个正偶末点的折半前驱，按整除 y+1 的 3 的幂一一编号。 -/
theorem predecessor_finset_card {y : ℕ} (pos : 0 < y) (even : y % 2 = 0) :
    ∃ s : Finset ℕ, (∀ x, x ∈ s ↔ Next x y) ∧
      s.card = (y + 1).factorization 3 + 1 := by
  let K := range ((y + 1).factorization 3 + 1)
  let q (k : ℕ) := (y+1) / 3^k
  let f (k : ℕ) := 2 * (2^k * q k - 1)
  have pow3 (k : ℕ) : 0 < 3^k := Nat.pow_pos (by decide)
  have div_iff (k : ℕ) : 3^k ∣ y+1 ↔ k ∈ K := by
    rw [Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 3) (by omega)]
    change _ ↔ k ∈ range ((y+1).factorization 3 + 1)
    rw [mem_range]
    omega
  have spec {k : ℕ} (hk : k ∈ K) : y+1 = 3^k * q k :=
    (Nat.mul_div_cancel' ((div_iff k).mpr hk)).symm
  have qpos {k : ℕ} (hk : k ∈ K) : 0 < q k := by
    have e := spec hk
    by_contra! h
    have z : q k = 0 := by omega
    simp [z] at e
  have big {k : ℕ} (hk : k ∈ K) : 1 < 2^k * q k := by
    cases k with
    | zero => simpa [q] using (show 1 < y + 1 by omega)
    | succ k =>
      have h := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k+1 by omega))
        (qpos hk)
      have h₂ : 2 ≤ 2 ^ (k+1) * q (k+1) := by simpa using h
      omega
  have fnext {k : ℕ} (hk : k ∈ K) : Next (f k) y :=
    next_iff_predecessor.mpr ⟨even, k, q k, big hk, spec hk, rfl⟩
  have label {k : ℕ} (hk : k ∈ K) : (f k / 2 + 1).factorization 2 = k := by
    have qt : ¬ 2 ∣ q k := by
      intro h
      have h' := dvd_mul_of_dvd_right h (3^k)
      rw [← spec hk, Nat.dvd_iff_mod_eq_zero] at h'
      omega
    have e : f k / 2 + 1 = 2^k * q k := by
      dsimp [f]
      have := big hk
      omega
    rw [e, Nat.factorization_mul (Nat.pow_pos (by decide : 0 < 2)).ne' (qpos hk).ne',
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd qt, add_zero,
      Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization_self (by decide : Nat.Prime 2)]
    simp
  refine ⟨K.image f, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
      exact fnext hk
    · intro hx
      obtain ⟨_, k, t, _, hy, he⟩ := next_iff_predecessor.mp hx
      have hk : k ∈ K := (div_iff k).mp ⟨t, hy⟩
      have e : q k = t := Nat.div_eq_of_eq_mul_right (pow3 k) hy
      exact mem_image.mpr ⟨k, hk, by simpa only [f, e] using he.symm⟩
  · rw [card_image_iff.mpr ?_, card_range]
    intro a ha b hb eq
    exact (label ha).symm.trans ((congrArg (fun x : ℕ => (x / 2 + 1).factorization 2) eq).trans (label hb))

/-- 恰在模 27 余 17 或 26 时，偶数记录有更小的模三非零折半前驱。 -/
theorem smaller_unit_next_iff {y : ℕ} (even : y % 2 = 0) :
    (∃ x, Next x y ∧ x < y ∧ x % 3 ≠ 0) ↔ y % 27 = 17 ∨ y % 27 = 26 := by
  constructor
  · rintro ⟨x, step, lt, unit⟩
    obtain ⟨_, k, q, _, hq, hx⟩ := next_iff_predecessor.mp step
    rcases k with _ | _ | _ | k
    · simp at hq hx; omega
    · norm_num at hq hx; omega
    · norm_num at hq hx; omega
    · have e : y + 1 = 27 * (3^k * q) := by
        rw [hq]
        simp only [Nat.pow_succ]
        ring
      omega
  · intro h
    let q := (y+1) / 9
    have hq : y+1 = 9*q := by dsimp [q]; omega
    have hu : q % 3 ≠ 1 := by dsimp [q]; omega
    refine ⟨2*(4*q-1), ?_, by omega, by omega⟩
    apply next_iff_predecessor.mpr
    exact ⟨even, 2, q, by norm_num; omega, by simpa using hq, by norm_num⟩

/-- 倍增总是正偶折半状态的一条反向边。 -/
theorem double_next {y : ℕ} (pos : 0 < y) (even : y % 2 = 0) :
    Next (2*y) y := by
  apply next_iff_predecessor.mpr
  exact ⟨even, 0, y+1, by simp; omega, by simp, by simp⟩

/-- 固定余类的障碍也发生在模三非零的折半图中，不依赖外域射线。 -/
theorem unit_next_mod_not_deterministic (m : ℕ) (hm : 2 < m) :
    ∃ x x' y y' : ℕ, Next x y ∧ Next x' y' ∧ x % 3 ≠ 0 ∧ x' % 3 ≠ 0 ∧
      x % m = x' % m ∧ y % m ≠ y' % m := by
  have two : Next 2 2 := next_iff_affine.mpr ⟨by decide, by decide, by decide, 1, by decide⟩
  by_cases h4 : m % 4 = 0
  · let r := if (m / 2) % 3 = 1 then 4 else 2
    have hr : 0 < r ∧ r % 2 = 0 ∧ r % 3 ≠ 0 ∧ r ≤ m ∧ (r + m/2) % 3 ≠ 0 := by
      dsimp [r]
      split <;> omega
    have u : Next (2 * (r + m/2)) (r + m/2) := double_next (by omega) (by omega)
    refine ⟨2*r, 2*(r + m/2), r, r + m/2, double_next hr.1 hr.2.1, u,
      by omega, by omega, ?_, ?_⟩
    · rw [show 2*(r + m/2) = 2*r + m by omega, Nat.add_mod_right]
    · intro eq
      by_cases h : r + m/2 < m
      · rw [Nat.mod_eq_of_lt (by omega : r < m), Nat.mod_eq_of_lt h] at eq
        omega
      · have ht : r + m/2 - m < m := by omega
        have e : r + m/2 = (r + m/2 - m) + m := by omega
        rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt ht] at eq
        rcases Nat.lt_or_eq_of_le hr.2.2.2.1 with lt | eqr
        · rw [Nat.mod_eq_of_lt lt] at eq
          omega
        · rw [eqr, Nat.mod_self] at eq
          omega
  · by_cases he : m % 2 = 0
    · let y := 1 + 3*(m/2)
      have hy : 2*(y) = 2+3*m := by dsimp [y]; omega
      refine ⟨2, 2+3*m, 2, y, two, ?_, by decide, by omega, by simp, ?_⟩
      · rw [← hy]
        exact double_next (by dsimp [y]; omega) (by dsimp [y]; omega)
      · have e : y = (1+m/2) + m := by dsimp [y]; omega
        rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hm,
          Nat.mod_eq_of_lt (show 1+m/2 < m by omega)]
        omega
    · refine ⟨2, 2+6*m, 2, 1+3*m, two, ?_, by decide, by omega, by simp, ?_⟩
      · rw [show 2+6*m = 2*(1+3*m) by omega]
        exact double_next (by omega) (by omega)
      · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt (show 1 < m by omega)]
        decide

/-- 任何大于二的固定模数都不能仅用余类确定全折半图的后继余类。 -/
theorem next_mod_not_deterministic (m : ℕ) (hm : 2 < m) :
    ∃ x x' y y' : ℕ, Next x y ∧ Next x' y' ∧ x % m = x' % m ∧ y % m ≠ y' % m := by
  obtain ⟨x, x', y, y', h, h', _, _, eq, ne⟩ := unit_next_mod_not_deterministic m hm
  exact ⟨x, x', y, y', h, h', eq, ne⟩

/-- 任意长的有限严格上升前缀。初值依赖长度；不主张有无限上升轨道。 -/
theorem arbitrarily_long_increasing_unit_folded_prefix (N : ℕ) :
    ∃ v : ℕ → ℕ, v 0 % 3 ≠ 0 ∧ 0 < v 0 ∧ v 0 % 2 = 0 ∧
      ∀ i < N, Next (v i) (v (i+1)) ∧ v i < v (i+1) ∧
        8 * (v (i+1) + 10) = 9 * (v i + 10) := by
  let t := 2 * 8^N
  let v (i : ℕ) := 16 * (9^i * 8^(N-i) * t) - 10
  have ht : 0 < t := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · have e : ∀ n : ℕ, (8^n * (2 * 8^n) : ℕ) % 3 = 2 := by
      intro n
      induction n with
      | zero => decide
      | succ n ih =>
        rw [show (8^(n+1)*(2*8^(n+1)) : ℕ) = 64*(8^n*(2*8^n)) by rw [Nat.pow_succ]; ring]
        rw [Nat.mul_mod, ih]
    have a : 0 < (8^N : ℕ)*t := Nat.mul_pos (Nat.pow_pos (by decide)) ht
    have m := e N
    simp only [v, Nat.pow_zero, one_mul, Nat.sub_zero, t] at *
    omega
  · have a : 0 < (9^0 : ℕ)*8^(N-0)*t := Nat.mul_pos
      (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) ht
    change 0 < 16 * (9^0 * 8^(N-0) * t) - 10
    omega
  · have a : 0 < (9^0 : ℕ)*8^(N-0)*t := Nat.mul_pos
      (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) ht
    change (16 * (9^0 * 8^(N-0) * t) - 10) % 2 = 0
    omega
  · intro i hi
    let q := 9^i * 8^(N-(i+1)) * t
    have qp : 0 < q := Nat.mul_pos
      (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) ht
    have h₀ : v i = 128*q-10 := by
      dsimp only [v, q]
      rw [show N-i = (N-(i+1))+1 by omega, Nat.pow_succ]
      ring_nf
    have h₁ : v (i+1) = 144*q-10 := by
      dsimp only [v, q]
      rw [Nat.pow_succ]
      ring_nf
    rw [h₀, h₁]
    refine ⟨next_iff_affine.mpr ⟨by omega, by omega, by omega, 2, ?_⟩, by omega, by omega⟩
    norm_num
    omega

/-- 重复两次奇轮的折半边，平移十以后满足 8(z+10)=9(x+10)。 -/
theorem twice_odd_folded_prefix_divisibility (v : ℕ → ℕ)
    (n : ℕ) (h : ∀ i < n, 8 * (v (i+1) + 10) = 9 * (v i + 10)) :
    8^n ∣ v 0 + 10 := by
  have affine (k : ℕ) (hk : k ≤ n) : 8^k * (v k + 10) = 9^k * (v 0 + 10) := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        8^(k+1) * (v (k+1) + 10) = 8^k * (8 * (v (k+1) + 10)) := by
          rw [Nat.pow_succ, mul_assoc]
        _ = 9 * (8^k * (v k + 10)) := by rw [h k (by omega)]; ring
        _ = 9^(k+1) * (v 0 + 10) := by rw [ih (by omega), Nat.pow_succ']; ring
  have cop : Nat.Coprime (8^n) (9^n) := ((by decide : Nat.Coprime 8 9).pow_left _).pow_right _
  apply cop.dvd_of_dvd_mul_left
  rw [← affine n le_rfl]
  exact dvd_mul_right _ _

/-- 偶数起点连续走 n 条「折半、奇轮、奇轮」边的精确判据。 -/
theorem twice_odd_folded_prefix_iff {x n : ℕ} (even : x % 2 = 0) :
    (∃ v : ℕ → ℕ, v 0 = x ∧ ∀ i < n, Next (v i) (v (i+1)) ∧
        8 * (v (i+1) + 10) = 9 * (v i + 10)) ↔ 2 * 8^n ∣ x + 10 := by
  constructor
  · rintro ⟨v, start, h⟩
    have ve (i : ℕ) (hi : i ≤ n) : v i % 2 = 0 := by
      cases i with
      | zero => simpa only [start] using even
      | succ i => exact (h i (by omega)).1.2.2.1
    let w (i : ℕ) := (v i + 10) / 2
    have recurrence' : ∀ i < n,
        8 * ((v (i+1) + 10) / 2) = 9 * ((v i + 10) / 2) := by
      intro i hi
      have g := (h i hi).2
      have a := ve i (by omega)
      have b := ve (i+1) (by omega)
      omega
    have closed (i : ℕ) (hi : i ≤ n) : 8^i * (w i) = 9^i * (w 0) := by
      induction i with
      | zero => simp
      | succ i ih =>
        calc
          8^(i+1) * w (i+1) = 8^i * (8 * w (i+1)) := by rw [Nat.pow_succ, mul_assoc]
          _ = 9 * (8^i * w i) := by rw [show 8 * w (i+1) = 9 * w i from recurrence' i (by omega)]; ring
          _ = 9^(i+1) * w 0 := by rw [ih (by omega), Nat.pow_succ']; ring
    have cop : Nat.Coprime (8^n) (9^n) := ((by decide : Nat.Coprime 8 9).pow_left _).pow_right _
    obtain ⟨q, eq⟩ := cop.dvd_of_dvd_mul_left (show 8^n ∣ 9^n * w 0 from ⟨w n, (closed n le_rfl).symm⟩)
    refine ⟨q, ?_⟩
    have e : x+10 = 2*w 0 := by dsimp [w]; omega
    rw [e, eq, mul_assoc]
  · rintro ⟨q, eq⟩
    have qp : 0 < q := by
      apply Nat.pos_of_ne_zero
      intro h
      simp [h] at eq
    let a (i : ℕ) := 2 * (9^i * 8^(n-i) * q)
    let v (i : ℕ) := a i - 10
    have start : v 0 = x := by
      simp only [v, a, pow_zero, one_mul, Nat.sub_zero]
      rw [← mul_assoc, ← eq, Nat.add_sub_cancel]
    refine ⟨v, start, ?_⟩
    intro i hi
    let b := 9^i * 8^(n-(i+1)) * q
    have bp : 0 < b := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) qp
    have h₀ : a i = 16*b := by
      dsimp only [a, b]
      rw [show n-i = (n-(i+1))+1 by omega, Nat.pow_succ]; ring
    have h₁ : a (i+1) = 18*b := by
      dsimp only [a, b]
      rw [Nat.pow_succ]; ring
    simp only [v, h₀, h₁]
    refine ⟨next_iff_affine.mpr ⟨by omega, by omega, by omega, 2, ?_⟩, by omega⟩
    norm_num
    omega

/-- 任意长的有限上升段不能拼成一个永远重复这同一仿射模板的正整数轨道。 -/
theorem no_infinite_twice_odd_folded_template (v : ℕ → ℕ) :
    ¬ ∀ i, 8 * (v (i+1) + 10) = 9 * (v i + 10) := by
  intro h
  let n := v 0 + 10
  have lower : n < (8 : ℕ)^n := by
    induction n with
    | zero => decide
    | succ k ih =>
      rw [Nat.pow_succ]
      omega
  have upper : (8 : ℕ)^n ≤ n := Nat.le_of_dvd (by dsimp [n]; omega)
    (twice_odd_folded_prefix_divisibility v n (fun i _ ↦ h i))
  omega

/-- 模三非零的折半图恰在两个模九余类有非倍增前驱。 -/
theorem unit_branch_iff {y : ℕ} (pos : 0 < y) (even : y % 2 = 0) :
    (∃ x, Next x y ∧ x % 3 ≠ 0 ∧ x ≠ 2*y) ↔ y % 9 = 2 ∨ y % 9 = 8 := by
  constructor
  · rintro ⟨x, h, unit, other⟩
    obtain ⟨_, k, q, _, hq, hx⟩ := next_iff_predecessor.mp h
    rcases k with _ | _ | k
    · simp at hq hx
      omega
    · norm_num at hq hx
      omega
    · have h9 : y + 1 = 9 * (3^k * q) := by
        rw [hq]
        simp only [Nat.pow_succ]
        ring
      omega
  · intro h
    let q := (y+1)/3
    have hq : y+1 = 3*q := by dsimp [q]; omega
    have hu : q % 3 ≠ 2 := by dsimp [q]; omega
    refine ⟨2*(2*q-1), ?_, by omega, by omega⟩
    apply next_iff_predecessor.mpr
    exact ⟨even, 1, q, by norm_num; omega, by simpa using hq, by norm_num⟩

/-- 沿逆向倍增走至多三步，必到达有非倍增的模三非零前驱的状态。 -/
theorem unit_branch_within_three {y : ℕ} (pos : 0 < y) (even : y % 2 = 0)
    (unit : y % 3 ≠ 0) :
    ∃ k ≤ 3, ∃ x, Next x (2^k*y) ∧ x % 3 ≠ 0 ∧ x ≠ 2*(2^k*y) := by
  have h (k : ℕ) (hk : k ≤ 3) (hr : (2^k*y) % 9 = 2 ∨ (2^k*y) % 9 = 8) :
      ∃ k ≤ 3, ∃ x, Next x (2^k*y) ∧ x % 3 ≠ 0 ∧ x ≠ 2*(2^k*y) := by
    have hp : 0 < 2^k*y := Nat.mul_pos (Nat.pow_pos (by decide)) pos
    have he : (2^k*y) % 2 = 0 := by rw [Nat.mul_mod, even, Nat.mul_zero, Nat.zero_mod]
    exact ⟨k, hk, (unit_branch_iff hp he).mpr hr⟩
  have hm : y % 9 % 3 = y % 3 := Nat.mod_mod_of_dvd y (by decide)
  have hr : y % 9 = 1 ∨ y % 9 = 2 ∨ y % 9 = 4 ∨
      y % 9 = 5 ∨ y % 9 = 7 ∨ y % 9 = 8 := by omega
  rcases hr with r | r | r | r | r | r
  · apply h 1 (by decide); rw [Nat.mul_mod, r]; decide
  · apply h 0 (by decide); rw [Nat.mul_mod, r]; decide
  · apply h 1 (by decide); rw [Nat.mul_mod, r]; decide
  · apply h 2 (by decide); rw [Nat.mul_mod, r]; decide
  · apply h 3 (by decide); rw [Nat.mul_mod, r]; decide
  · apply h 0 (by decide); rw [Nat.mul_mod, r]; decide

/-- 恰走 n 条折半记录边；零步保留原状态。 -/
def NextN : ℕ → ℕ → ℕ → Prop
  | 0, x, y => x = y
  | n+1, x, y => ∃ z, Next x z ∧ NextN n z y

private theorem nextN_unique (n : ℕ) {x y z : ℕ}
    (a : NextN n x y) (b : NextN n x z) : y = z := by
  induction n generalizing x y z with
  | zero => exact a.symm.trans b
  | succ n ih =>
    obtain ⟨u, hxu, huy⟩ := a
    obtain ⟨v, hxv, hvz⟩ := b
    rw [next_unique hxu hxv] at huy
    exact ih huy hvz

private theorem nextN_join {a b x y z : ℕ}
    (h : NextN a x y) (g : NextN b y z) : NextN (a+b) x z := by
  induction a generalizing x with
  | zero =>
    change x = y at h
    subst x
    simpa only [Nat.zero_add] using g
  | succ a ih =>
    obtain ⟨u, e, f⟩ := h
    rw [Nat.succ_add]
    exact ⟨u, e, ih f⟩

private theorem doubled_nextN {y : ℕ} (pos : 0 < y) (even : y % 2 = 0) (k : ℕ) :
    NextN k (2^k*y) y := by
  induction k with
  | zero => simp [NextN]
  | succ k ih =>
    have hp : 0 < 2^k*y := Nat.mul_pos (Nat.pow_pos (by decide)) pos
    have he : (2^k*y) % 2 = 0 := by rw [Nat.mul_mod, even, Nat.mul_zero, Nat.zero_mod]
    have h : 2^(k+1)*y = 2*(2^k*y) := by rw [Nat.pow_succ]; ring
    rw [h]
    exact ⟨_, double_next hp he, ih⟩

private theorem doubled_unit {y : ℕ} (unit : y % 3 ≠ 0) (n : ℕ) :
    (2^n*y) % 3 ≠ 0 := by
  induction n with
  | zero => simpa using unit
  | succ n ih =>
    rw [show 2^(n+1)*y = 2*(2^n*y) by rw [Nat.pow_succ]; ring]
    omega

/-- 精确识别折半状态 2 的确定性编码，在模三非零域内也必须有无限多个状态。 -/
theorem finite_quotient_cannot_recognize_two {α : Type*} [Finite α]
    (encode : ℕ → α) (step : α → α)
    (commutes : ∀ {x y}, Next x y → x % 3 ≠ 0 → step (encode x) = encode y)
    (recognizes : ∀ {x}, 0 < x → x % 2 = 0 → x % 3 ≠ 0 → encode x = encode 2 → x = 2) :
    False := by
  let a (i : ℕ) := 2^i * 2
  have ap (i : ℕ) : 0 < a i := Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)
  have ae (i : ℕ) : a i % 2 = 0 := by simp [a]
  have au (i : ℕ) : a i % 3 ≠ 0 := doubled_unit (by decide : 2 % 3 ≠ 0) i
  have link (i : ℕ) : step (encode (a (i+1))) = encode (a i) := by
    apply commutes _ (au (i+1))
    rw [show a (i+1) = 2*(a i) by simp only [a, Nat.pow_succ']; ring]
    exact double_next (ap i) (ae i)
  have base (i : ℕ) (e : encode (a i) = encode (a 0)) : i = 0 := by
    have h := recognizes (ap i) (ae i) (au i) e
    apply Nat.pow_right_injective (by decide : 2 ≤ 2)
    change (2 : ℕ)^i = 2^0
    dsimp [a] at h
    simp only [pow_zero]; omega
  have inj : Function.Injective (fun i : ℕ ↦ encode (a i)) := by
    intro i j eq
    induction i generalizing j with
    | zero => exact (base j eq.symm).symm
    | succ i ih =>
      cases j with
      | zero => exact base (i+1) eq
      | succ j =>
        have e := congrArg step eq
        rw [link i, link j] at e
        exact congrArg Nat.succ (ih e)
  exact Infinite.not_finite (α := ℕ) (Finite.of_injective _ inj)

/-- 在由同域输入生成的有限确定性商中，倍增前驱迫使后继成为置换。 -/
theorem finite_unit_quotient_step_injective {α : Type*} [Finite α]
    (encode : ℕ → α) (step : α → α)
    (covers : ∀ a, ∃ x, 0 < x ∧ x % 2 = 0 ∧ x % 3 ≠ 0 ∧ encode x = a)
    (commutes : ∀ {x y}, Next x y → x % 3 ≠ 0 → step (encode x) = encode y) :
    Function.Injective step := by
  apply Finite.injective_iff_surjective.mpr
  intro a
  obtain ⟨x, pos, even, unit, e⟩ := covers a
  exact ⟨encode (2*x), (commutes (double_next pos even) (by omega)).trans e⟩

/-- 有限确定性商看不到收敛前缀：凡折半轨道到 2 的同域起点，一开始就与 2 同码。 -/
theorem finite_unit_quotient_collapses_basin {α : Type*} [Finite α]
    (encode : ℕ → α) (step : α → α)
    (covers : ∀ a, ∃ x, 0 < x ∧ x % 2 = 0 ∧ x % 3 ≠ 0 ∧ encode x = a)
    (commutes : ∀ {x y}, Next x y → x % 3 ≠ 0 → step (encode x) = encode y)
    {n x : ℕ} (unit : x % 3 ≠ 0) (reaches : NextN n x 2) : encode x = encode 2 := by
  have inj := finite_unit_quotient_step_injective encode step covers @commutes
  have two : Next 2 2 := next_iff_affine.mpr ⟨by decide, by decide, by decide, 1, by decide⟩
  have fixed := commutes two (by decide)
  induction n generalizing x with
  | zero => exact congrArg encode reaches
  | succ n ih =>
    obtain ⟨z, edge, tail⟩ := reaches
    apply inj
    rw [commutes edge unit, fixed]
    exact ih (next_unit edge unit) tail

/-- 沿一条折半边移动，不改变最终能否到达 2。 -/
theorem next_preserves_eventual_two {x y : ℕ} (edge : Next x y) :
    (∃ n, NextN n x 2) ↔ ∃ n, NextN n y 2 := by
  constructor
  · rintro ⟨n, path⟩
    cases n with
    | zero =>
      change x = 2 at path
      subst x
      have loop : Next 2 2 := next_iff_affine.mpr ⟨by decide, by decide, by decide, 1, by decide⟩
      exact ⟨0, next_unique edge loop⟩
    | succ n =>
      obtain ⟨z, first, tail⟩ := path
      rw [next_unique first edge] at tail
      exact ⟨n, tail⟩
  · rintro ⟨n, path⟩
    exact ⟨n+1, y, edge, path⟩

/-- 有限确定性商恰能共同分离所有不收敛的点，但不能分离收敛前缀。 -/
theorem eventual_two_iff_all_finite_unit_quotients {x : ℕ}
    (pos : 0 < x) (even : x % 2 = 0) (unit : x % 3 ≠ 0) :
    (∃ n, NextN n x 2) ↔
      ∀ (α : Type) [Finite α] (encode : ℕ → α) (step : α → α),
      (∀ a, ∃ z, 0 < z ∧ z % 2 = 0 ∧ z % 3 ≠ 0 ∧ encode z = a) →
      (∀ {a b}, Next a b → a % 3 ≠ 0 → step (encode a) = encode b) →
      encode x = encode 2 := by
  classical
  constructor
  · rintro ⟨n, path⟩ α _ enc step covers commutes
    exact finite_unit_quotient_collapses_basin enc step covers @commutes unit path
  · intro h
    by_contra! hn
    let hit (z : ℕ) : Bool := decide (∃ n, NextN n z 2)
    have h2 : hit 2 = true := by simp [hit, show ∃ n, NextN n 2 2 from ⟨0, rfl⟩]
    have hx : hit x = false := by simp [hit, show ¬ ∃ n, NextN n x 2 from fun ⟨n,p⟩ ↦ hn n p]
    have covers (a : Bool) : ∃ z, 0 < z ∧ z % 2 = 0 ∧ z % 3 ≠ 0 ∧ hit z = a := by
      cases a with
      | false => exact ⟨x, pos, even, unit, hx⟩
      | true => exact ⟨2, by decide, by decide, by decide, h2⟩
    have commutes : ∀ {a b}, Next a b → a % 3 ≠ 0 → id (hit a) = hit b := by
      intro a b edge _
      change hit a = hit b
      simp only [hit, propext (next_preserves_eventual_two edge)]
    have eq := h Bool hit id covers @commutes
    rw [hx, h2] at eq
    contradiction

/-- 每个模三非零正偶状态，在恰好四步的逆向层中至少有两个不同的同域状态。 -/
theorem two_unit_predecessors_at_four {y : ℕ} (pos : 0 < y) (even : y % 2 = 0)
    (unit : y % 3 ≠ 0) :
    ∃ a b, a ≠ b ∧ a % 3 ≠ 0 ∧ b % 3 ≠ 0 ∧ NextN 4 a y ∧ NextN 4 b y := by
  obtain ⟨k, hk, x, hx, xu, ne⟩ := unit_branch_within_three pos even unit
  let z := 2^k*y
  let d := 3-k
  have hp : 0 < z := Nat.mul_pos (Nat.pow_pos (by decide)) pos
  have he : z % 2 = 0 := by dsimp [z]; rw [Nat.mul_mod, even, Nat.mul_zero, Nat.zero_mod]
  have du : (2*z) % 3 ≠ 0 := by
    have h := doubled_unit unit k
    change z % 3 ≠ 0 at h
    omega
  have tail : NextN k z y := doubled_nextN pos even k
  have first : NextN (k+1) x y := ⟨z, hx, tail⟩
  have second : NextN (k+1) (2*z) y := ⟨z, double_next hp he, tail⟩
  have pa := doubled_nextN hx.1 hx.2.1 d
  have pb := doubled_nextN (show 0 < 2*z by omega) (show (2*z) % 2 = 0 by omega) d
  have depth : d + (k+1) = 4 := by dsimp [d]; omega
  refine ⟨_, _, ?_, doubled_unit xu d, doubled_unit du d, ?_, ?_⟩
  · intro eq
    exact ne (nextN_unique d pa (eq ▸ pb))
  · simpa only [depth] using nextN_join pa first
  · simpa only [depth] using nextN_join pb second



/-- 每四步至少翻倍：在深度 4n 有至少 2^n 个不同的同域来路。 -/
theorem reverse_level_exponential (n : ℕ) {y : ℕ} (pos : 0 < y) (even : y % 2 = 0)
    (unit : y % 3 ≠ 0) :
    ∃ S : Finset ℕ, S.card = 2^n ∧ ∀ x ∈ S, x % 3 ≠ 0 ∧ NextN (4*n) x y := by
  induction n generalizing y with
  | zero =>
    refine ⟨{y}, by simp, ?_⟩
    intro x hx
    have e := mem_singleton.mp hx
    subst x
    exact ⟨unit, rfl⟩
  | succ n ih =>
    obtain ⟨a, b, ne, au, bu, ha, hb⟩ := two_unit_predecessors_at_four pos even unit
    obtain ⟨_, astep, _⟩ := (show ∃ z, Next a z ∧ NextN 3 z y from ha)
    obtain ⟨_, bstep, _⟩ := (show ∃ z, Next b z ∧ NextN 3 z y from hb)
    obtain ⟨A, Ac, Am⟩ := ih astep.1 astep.2.1 au
    obtain ⟨B, Bc, Bm⟩ := ih bstep.1 bstep.2.1 bu
    have dis : Disjoint A B := disjoint_left.mpr fun {_} hx hy =>
      ne (nextN_unique (4*n) (Am _ hx).2 (Bm _ hy).2)
    refine ⟨A ∪ B, by rw [card_union_of_disjoint dis, Ac, Bc, Nat.pow_succ]; omega, ?_⟩
    intro x hx
    rw [Nat.mul_succ]
    rcases mem_union.mp hx with hx | hx
    · exact ⟨(Am x hx).1, nextN_join (Am x hx).2 ha⟩
    · exact ⟨(Bm x hx).1, nextN_join (Bm x hx).2 hb⟩

/-- 逆走一次折半记录，前驱至多是末点的两倍。 -/
theorem next_source_le_double {x y : ℕ} (h : Next x y) : x ≤ 2*y := by
  obtain ⟨_, even, _, k, eq⟩ := next_iff_affine.mp h
  have p : 0 < 2^k := Nat.pow_pos (by decide)
  have le : 2^k ≤ 3^k := Nat.pow_le_pow_left (by decide) _
  have mult : 2^k * (x / 2 + 1) ≤ 2^k * (y+1) := by
    rw [eq]
    exact Nat.mul_le_mul_right _ le
  have xx := Nat.le_of_mul_le_mul_left mult p
  omega

/-- 给定逆向深度和末点，就有统一的起点上界。 -/
theorem nextN_source_le {x y n : ℕ} (h : NextN n x y) : x ≤ 2^n*y := by
  induction n generalizing x with
  | zero =>
    change x = y at h
    simp [h]
  | succ n ih =>
    obtain ⟨z, first, rest⟩ := h
    calc
      x ≤ 2*z := next_source_le_double first
      _ ≤ 2*(2^n*y) := Nat.mul_le_mul_left _ (ih rest)
      _ = 2^(n+1)*y := by rw [Nat.pow_succ]; ring

/-- 指数多个逆向来路全在显式有界的区间内。 -/
theorem reverse_level_exponential_bounded (n : ℕ) {y : ℕ} (pos : 0 < y)
    (even : y % 2 = 0) (unit : y % 3 ≠ 0) :
    ∃ S : Finset ℕ, S.card = 2^n ∧
      ∀ x ∈ S, x % 3 ≠ 0 ∧ NextN (4*n) x y ∧ x ≤ 16^n*y := by
  obtain ⟨S, count, hS⟩ := reverse_level_exponential n pos even unit
  refine ⟨S, count, fun x hx => ?_⟩
  obtain ⟨u, h⟩ := hS x hx
  refine ⟨u, h, ?_⟩
  have bound := nextN_source_le h
  simpa only [pow_mul, show (2 : ℕ)^4 = 16 by decide] using bound

/- 若末点仍是三的倍数，折半之后便没有奇轮。 -/
private theorem source_eq_double_of_target_multiple_three {x y : ℕ}
    (step : Next x y) (three : y % 3 = 0) : x = 2*y := by
  obtain ⟨_, k, q, _, eq, hx⟩ := next_iff_predecessor.mp step
  cases k with
  | zero => simp at eq hx; omega
  | succ k =>
    have e : y+1 = 3*(3^k*q) := by rw [eq, Nat.pow_succ]; ring
    omega

/-- 正偶三倍数只有一个前驱。 -/
theorem next_target_multiple_three {x y : ℕ} (pos : 0 < y) (even : y % 2 = 0)
    (three : y % 3 = 0) : Next x y ↔ x = 2*y := by
  exact ⟨fun h => source_eq_double_of_target_multiple_three h three,
    fun e => e ▸ double_next pos even⟩

private theorem source_pow_of_target_multiple_three {x y n : ℕ}
    (path : NextN n x y) (three : y % 3 = 0) : x = 2^n*y := by
  induction n generalizing x with
  | zero => change x = y at path; simpa using path
  | succ n ih =>
    obtain ⟨z, first, rest⟩ := path
    have ez := ih rest
    subst z
    have ht : (2^n*y) % 3 = 0 := by rw [Nat.mul_mod, three, Nat.mul_zero, Nat.zero_mod]
    rw [source_eq_double_of_target_multiple_three first ht, Nat.pow_succ]
    ring

/-- 正偶三倍数的每一层逆向来路恰有一个。 -/
theorem nextN_target_multiple_three {x y n : ℕ} (pos : 0 < y) (even : y % 2 = 0)
    (three : y % 3 = 0) : NextN n x y ↔ x = 2^n*y := by
  exact ⟨fun path ↦ source_pow_of_target_multiple_three path three,
    fun e ↦ e ▸ doubled_nextN pos even n⟩

/-- 三倍数输入恰在折半得到奇数时进入根对桥梁的定义域。 -/
theorem next_from_multiple_three_enters_unit_iff {x y : ℕ}
    (step : Next x y) (three : x % 3 = 0) : y % 3 ≠ 0 ↔ x % 4 = 2 := by
  obtain ⟨hp, he, _, _⟩ := next_iff_affine.mp step
  constructor
  · intro hu
    by_contra ht
    have ex : x = 2*(x/2) := by omega
    have t : Next (2*(x/2)) (x/2) := double_next (by omega) (by omega)
    rw [← ex] at t
    have := next_unique step t
    omega
  · intro hx hy
    have := source_eq_double_of_target_multiple_three step hy
    omega

private theorem nextN_target_even {n x y : ℕ} (even : x % 2 = 0) (path : NextN n x y) :
    y % 2 = 0 := by
  induction n generalizing x with
  | zero => change x = y at path; exact path ▸ even
  | succ n ih =>
    obtain ⟨z, first, rest⟩ := path
    exact ih (next_iff_affine.mp first).2.2.1 rest

/-- 对正偶三倍数，走 n 条折半记录边后仍在三倍数域，当且仅当 n 小于起点的二进赋值。 -/
theorem nextN_multiple_three_iff_lt_factorization {n x y : ℕ}
    (pos : 0 < x) (even : x % 2 = 0) (three : x % 3 = 0) (path : NextN n x y) :
    y % 3 = 0 ↔ n < x.factorization 2 := by
  have d : 2^(n+1) ∣ x ↔ n < x.factorization 2 := by
    rw [Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 2) pos.ne']
    omega
  rw [← d]
  constructor
  · intro ty
    have he := nextN_target_even even path
    have ex := source_pow_of_target_multiple_three path ty
    refine ⟨y / 2, ?_⟩
    rw [Nat.pow_succ, mul_assoc, ← show y = 2 * (y / 2) by omega]
    exact ex
  · rintro ⟨q, eq⟩
    have ex : x = 2^n*(2*q) := by rw [eq, Nat.pow_succ]; ring
    have pq : 0 < q := by
      by_contra! h
      have : q = 0 := by omega
      simp [this] at ex
      omega
    have cop : Nat.Coprime 3 (2^n) := (show Nat.Coprime 3 2 by decide).pow_right n
    have dz : 3 ∣ 2*q := cop.dvd_of_dvd_mul_left (by rw [← ex, Nat.dvd_iff_mod_eq_zero]; exact three)
    have p : NextN n x (2*q) := ex.symm ▸ doubled_nextN (by omega) (by omega) n
    simpa only [nextN_unique n path p, ← Nat.dvd_iff_mod_eq_zero] using dz

/-- 给定正偶末点，只有最大三幂因子对应的来路可能被三整除。 -/
theorem entry_predecessor_iff {x y : ℕ} (pos : 0 < y) (even : y % 2 = 0) :
    let k := (y+1).factorization 3
    let a := 2^k * ((y+1) / 3^k)
    Next x y ∧ x % 3 = 0 ↔ x = 2*(a-1) ∧ a % 3 = 1 := by
  let k := (y+1).factorization 3
  change (Next x y ∧ x % 3 = 0) ↔ _
  have prime : Nat.Prime 3 := by decide
  have powpos (i : ℕ) : 0 < 3^i := Nat.pow_pos (by decide)
  have index (i : ℕ) : 3^i ∣ y+1 ↔ i ≤ k :=
    prime.pow_dvd_iff_le_factorization (by omega)
  constructor
  · rintro ⟨step, hx⟩
    obtain ⟨_, i, q, big, eq, ex⟩ := next_iff_predecessor.mp step
    have qm : (2^i*q) % 3 = 1 := by omega
    have qi : ¬ 3 ∣ q := by
      intro hd
      have hm := dvd_mul_of_dvd_right hd (2^i)
      rw [Nat.dvd_iff_mod_eq_zero] at hm
      omega
    have ik : i = k := by
      apply Nat.le_antisymm ((index i).mp ⟨q, eq⟩)
      by_contra! h
      obtain ⟨r, hr⟩ := (index (i+1)).mpr (by omega)
      have cc : 3^i*q = 3^i*(3*r) := by rw [← eq, hr, Nat.pow_succ, mul_assoc]
      exact qi ⟨r, Nat.eq_of_mul_eq_mul_left (powpos i) cc⟩
    subst i
    rw [Nat.div_eq_of_eq_mul_right (powpos k) eq]
    exact ⟨ex, qm⟩
  · rintro ⟨ex, hm⟩
    have eq : y+1 = 3^k*((y+1)/3^k) :=
      (Nat.mul_div_cancel' ((index k).mpr le_rfl)).symm
    have hq : 0 < (y+1)/3^k := by
      apply Nat.pos_of_ne_zero
      intro hzero
      rw [hzero, Nat.mul_zero] at eq
      omega
    have big : 1 < 2^k*((y+1)/3^k) := by
      by_cases hk : k = 0
      · simp [hk]; omega
      · have hb := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
          (show 1 ≤ k by omega)) hq
        simp only [pow_one] at hb
        omega
    exact ⟨next_iff_predecessor.mpr ⟨even, k, _, big, eq, ex⟩, by omega⟩

/-- 在第 d 条边仍是三倍数、第 d+1 条边抵达 y 的起点，由入口的倍增射线给出。 -/
theorem entry_ray_iff {d x y : ℕ} (pos : 0 < y) (even : y % 2 = 0) :
    let k := (y+1).factorization 3
    let a := 2^k * ((y+1) / 3^k)
    (∃ z, NextN d x z ∧ z % 3 = 0 ∧ Next z y) ↔
      x = 2^d * (2*(a-1)) ∧ a % 3 = 1 := by
  let k := (y+1).factorization 3
  let a := 2^k * ((y+1) / 3^k)
  change (∃ z, NextN d x z ∧ z % 3 = 0 ∧ Next z y) ↔ _
  constructor
  · rintro ⟨z, path, three, step⟩
    obtain ⟨zp, ze, _, _⟩ := next_iff_affine.mp step
    obtain ⟨e, h⟩ := (entry_predecessor_iff pos even).mp ⟨step, three⟩
    exact ⟨((nextN_target_multiple_three zp ze three).mp path).trans
      (congrArg (fun w : ℕ ↦ 2^d*w) e), h⟩
  · rintro ⟨ex, h⟩
    have edge : Next (2*(a-1)) y ∧ (2*(a-1)) % 3 = 0 :=
      (entry_predecessor_iff pos even).mpr ⟨rfl, h⟩
    obtain ⟨zp, ze, _, _⟩ := next_iff_affine.mp edge.1
    exact ⟨_, (nextN_target_multiple_three zp ze edge.2).mpr ex, edge.2, edge.1⟩

/-- 限制到根对桥梁的定义域时，精确入度是全部入度扣掉唯一可能的外域来路。 -/
theorem unit_predecessor_finset_card {y : ℕ} (pos : 0 < y) (even : y % 2 = 0) :
    let k := (y+1).factorization 3
    let a := 2^k * ((y+1) / 3^k)
    ∃ S : Finset ℕ, (∀ x, x ∈ S ↔ Next x y ∧ x % 3 ≠ 0) ∧
      S.card = if a % 3 = 1 then k else k+1 := by
  let k := (y+1).factorization 3
  let a := 2^k * ((y+1) / 3^k)
  let z := 2*(a-1)
  change ∃ S : Finset ℕ, _ ∧ S.card = if a % 3 = 1 then k else k+1
  obtain ⟨S, hS, hcard⟩ := predecessor_finset_card pos even
  have ext (x : ℕ) : Next x y ∧ x % 3 = 0 ↔ x = z ∧ a % 3 = 1 :=
    entry_predecessor_iff pos even
  by_cases ha : a % 3 = 1
  · have hz := (ext z).mpr ⟨rfl, ha⟩
    have hm := (hS z).mpr hz.1
    refine ⟨S.erase z, ?_, ?_⟩
    · intro x
      rw [mem_erase, hS]
      constructor
      · rintro ⟨ne, edge⟩
        exact ⟨edge, fun h ↦ ne ((ext x).mp ⟨edge, h⟩).1⟩
      · rintro ⟨edge, hu⟩
        exact ⟨fun e ↦ hu (e.symm ▸ hz.2), edge⟩
    · rw [card_erase_of_mem hm, hcard, ite_eq_left ha]
      simp [k]
  · refine ⟨S, ?_, by rw [hcard, ite_eq_right ha]⟩
    intro x
    rw [hS]
    exact ⟨fun h ↦ ⟨h, fun h3 ↦ ha ((ext x).mp ⟨h, h3⟩).2⟩, And.left⟩

/-- 两个根解出的候选确为模三非零的折半输入，并给出原来的根对。 -/
def RootEdge (r s : ℕ) : Prop :=
  let x := max r (2 * s)
  0 < x ∧ x % 2 = 0 ∧ x % 3 ≠ 0 ∧ root x = r ∧ root (x / 2) = s

/-- 两条可读回的根边，还须满足隶属同一轨道的仿射等式。 -/
def Splices (r s t : ℕ) : Prop :=
  RootEdge r s ∧ RootEdge s t ∧ ∃ k : ℕ,
    2 ^ k * (max s (2 * t) + 1) = 3 ^ k * (max r (2 * s) / 2 + 1)

private theorem recover_half {x : ℕ} (pos : 0 < x) (even : x % 2 = 0)
    (unit : x % 3 ≠ 0) : x = max (root x) (2 * root (x / 2)) := by
  obtain ⟨y, step⟩ := next_exists pos even
  rw [← next_root step]
  exact recover step unit

/-- 正偶数且模三非零，与可解码的约瑟夫根对一一对应。 -/
def rootPairEquiv : {x : ℕ // 0 < x ∧ x % 2 = 0 ∧ x % 3 ≠ 0} ≃
    {p : ℕ × ℕ // RootEdge p.1 p.2} where
  toFun x := by
    have e := recover_half x.property.1 x.property.2.1 x.property.2.2
    refine ⟨(root x.val, root (x.val / 2)), ?_⟩
    unfold RootEdge
    dsimp only
    rw [← e]
    exact ⟨x.property.1, x.property.2.1, x.property.2.2, rfl, rfl⟩
  invFun p := ⟨max p.val.1 (2 * p.val.2), p.property.1, p.property.2.1, p.property.2.2.1⟩
  left_inv x := by
    apply Subtype.ext
    exact (recover_half x.property.1 x.property.2.1 x.property.2.2).symm
  right_inv p := by
    apply Subtype.ext
    exact Prod.ext p.property.2.2.2.1 p.property.2.2.2.2

/-- 三根拼接不是近似：根对换坐标后，边恰好是原折半后继。 -/
theorem rootPairEquiv_next_iff
    (p q : {r : ℕ × ℕ // RootEdge r.1 r.2}) :
    Next (rootPairEquiv.symm p).val (rootPairEquiv.symm q).val ↔
    p.val.2 = q.val.1 ∧ Splices p.val.1 p.val.2 q.val.2 := by
  let x := max p.val.1 (2 * p.val.2)
  let y := max q.val.1 (2 * q.val.2)
  change Next x y ↔ _
  constructor
  · intro step
    have overlap : p.val.2 = q.val.1 :=
      p.property.2.2.2.2.symm.trans ((next_root step).symm.trans q.property.2.2.2.1)
    refine ⟨overlap, p.property, ?_, ?_⟩
    · rw [overlap]
      exact q.property
    · simpa only [x, y, overlap] using (next_iff_affine.mp step).2.2.2
  · rintro ⟨overlap, _, _, h⟩
    apply next_iff_affine.mpr
    exact ⟨p.property.1, p.property.2.1, q.property.2.1, by
      simpa only [x, y, overlap] using h⟩

/-- 根对之间恰有 n 条合法三根拼接边。 -/
def RootPairSteps : ℕ → {p : ℕ × ℕ // RootEdge p.1 p.2} →
    {p : ℕ × ℕ // RootEdge p.1 p.2} → Prop
  | 0, p, q => p = q
  | n+1, p, q => ∃ r, (p.val.2 = r.val.1 ∧ Splices p.val.1 p.val.2 r.val.2) ∧
      RootPairSteps n r q

/-- 根对换坐标保留任意有限路径的精确长度。 -/
theorem rootPairEquiv_nextN (n : ℕ) (p q : {r : ℕ × ℕ // RootEdge r.1 r.2}) :
    NextN n (rootPairEquiv.symm p).val (rootPairEquiv.symm q).val ↔ RootPairSteps n p q := by
  induction n generalizing p q with
  | zero =>
    change (rootPairEquiv.symm p).val = (rootPairEquiv.symm q).val ↔ p = q
    exact ⟨fun h => rootPairEquiv.symm.injective (Subtype.ext h),
      fun h => congrArg (fun r => (rootPairEquiv.symm r).val) h⟩
  | succ n ih =>
    constructor
    · rintro ⟨z, h, tail⟩
      have hp : 0 < z := by
        cases n with
        | zero =>
          change z = (rootPairEquiv.symm q).val at tail
          rw [tail]
          exact (rootPairEquiv.symm q).property.1
        | succ k =>
          obtain ⟨_, step, _⟩ := tail
          exact step.1
      let a := (⟨z, hp, h.2.2.1, next_unit h (rootPairEquiv.symm p).property.2.2⟩ :
        {x : ℕ // 0 < x ∧ x % 2 = 0 ∧ x % 3 ≠ 0})
      let r := rootPairEquiv a
      have hr : (rootPairEquiv.symm r).val = z := by simp [r, a]
      refine ⟨r, (rootPairEquiv_next_iff p r).mp ?_, (ih r q).mp ?_⟩
      · simpa only [hr] using h
      · simpa only [hr] using tail
    · rintro ⟨r, edge, tail⟩
      exact ⟨(rootPairEquiv.symm r).val, (rootPairEquiv_next_iff p r).mpr edge, (ih r q).mpr tail⟩

/-- 每个合法根对，在恰好 4n 步的逆向层中至少有 2^n 个不同的合法根对。 -/
theorem root_pair_reverse_level_exponential (n : ℕ)
    (q : {r : ℕ × ℕ // RootEdge r.1 r.2}) :
    ∃ S : Finset {r : ℕ × ℕ // RootEdge r.1 r.2},
      S.card = 2^n ∧ ∀ p ∈ S, RootPairSteps (4*n) p q := by
  let y := rootPairEquiv.symm q
  obtain ⟨A, hcard, hA⟩ :=
    reverse_level_exponential n y.property.1 y.property.2.1 y.property.2.2
  have admissible {x : ℕ} (hx : x ∈ A) : 0 < x ∧ x % 2 = 0 ∧ x % 3 ≠ 0 := by
    obtain ⟨hu, hpath⟩ := hA x hx
    have hp : ∀ k, NextN k x y.val → 0 < x ∧ x % 2 = 0 := by
      intro k step
      cases k with
      | zero =>
        change x = y.val at step
        rw [step]
        exact ⟨y.property.1, y.property.2.1⟩
      | succ k =>
        obtain ⟨_, first, _⟩ := step
        exact ⟨first.1, first.2.1⟩
    obtain ⟨hpos, heven⟩ := hp (4*n) hpath
    exact ⟨hpos, heven, hu⟩
  let e : {x // x ∈ A} ↪ {r : ℕ × ℕ // RootEdge r.1 r.2} :=
    ⟨fun x => rootPairEquiv ⟨x.val, admissible x.property⟩, by
      intro a b he
      exact Subtype.ext (congrArg (fun x : {x : ℕ // 0 < x ∧ x % 2 = 0 ∧ x % 3 ≠ 0} => x.val)
        (rootPairEquiv.injective he))⟩
  refine ⟨A.attach.map e, by rw [card_map, card_attach, hcard], ?_⟩
  intro p hp
  obtain ⟨x, _, rfl⟩ := mem_map.mp hp
  apply (rootPairEquiv_nextN (4*n) (e x) q).mp
  change NextN (4*n) (rootPairEquiv.symm (rootPairEquiv ⟨x.val, admissible x.property⟩)).val y.val
  rw [Equiv.symm_apply_apply]
  exact (hA x.val x.property).2

private theorem nextN_split_at {a b x y : ℕ} (h : NextN (a+b) x y) :
    ∃ z, NextN a x z ∧ NextN b z y := by
  induction a generalizing x with
  | zero => exact ⟨x, rfl, by simpa only [Nat.zero_add] using h⟩
  | succ a ih =>
    rw [Nat.succ_add] at h
    obtain ⟨u, first, tail⟩ := h
    obtain ⟨z, pre, post⟩ := ih tail
    exact ⟨z, ⟨u, first, pre⟩, post⟩

private theorem nextN_exists_positive (n : ℕ) {x : ℕ} (pos : 0 < x) (even : x % 2 = 0) :
    ∃ y, 0 < y ∧ y % 2 = 0 ∧ NextN n x y := by
  induction n generalizing x with
  | zero => exact ⟨x, pos, even, rfl⟩
  | succ n ih =>
    obtain ⟨z, first⟩ := next_exists pos even
    have zp : 0 < z := by
      by_contra! h
      have hz : z = 0 := by omega
      have eq := source_eq_double_of_target_multiple_three first (show z % 3 = 0 by simp [hz])
      omega
    obtain ⟨y, yp, ye, tail⟩ := ih zp first.2.2.1
    exact ⟨y, yp, ye, z, first, tail⟩

/-- 每个正偶三倍数起点在精确的入口深度确定唯一一对合法根。 -/
theorem first_root_pair_unique {x : ℕ} (pos : 0 < x) (even : x % 2 = 0)
    (three : x % 3 = 0) :
    ∃! p : {r : ℕ × ℕ // RootEdge r.1 r.2},
      NextN (x.factorization 2) x (rootPairEquiv.symm p).val := by
  obtain ⟨y, yp, ye, path⟩ := nextN_exists_positive (x.factorization 2) pos even
  have unit : y % 3 ≠ 0 := fun h ↦
    (Nat.lt_irrefl _) ((nextN_multiple_three_iff_lt_factorization pos even three path).mp h)
  let w : {z : ℕ // 0 < z ∧ z % 2 = 0 ∧ z % 3 ≠ 0} := ⟨y, yp, ye, unit⟩
  have entry : NextN (x.factorization 2) x (rootPairEquiv.symm (rootPairEquiv w)).val := by
    rw [Equiv.symm_apply_apply]
    exact path
  refine ⟨rootPairEquiv w, entry, fun p hp ↦ ?_⟩
  exact rootPairEquiv.symm.injective (Subtype.ext (nextN_unique _ hp entry))

/-- 从正偶三倍数到合法根对的路径，精确分为倍增射线前缀、入口边和根对后缀。 -/
theorem nextN_to_root_pair_iff {n x : ℕ} (pos : 0 < x) (even : x % 2 = 0)
    (three : x % 3 = 0) (q : {p : ℕ × ℕ // RootEdge p.1 p.2}) :
    let v := x.factorization 2
    NextN n x (rootPairEquiv.symm q).val ↔
      ∃ (p : {r : ℕ × ℕ // RootEdge r.1 r.2}) (m : ℕ),
        let w := (rootPairEquiv.symm p).val
        let k := (w+1).factorization 3
        let a := 2^k * ((w+1)/3^k)
        n = v+m ∧ x = 2^(v-1) * (2*(a-1)) ∧ a % 3 = 1 ∧ RootPairSteps m p q := by
  let v := x.factorization 2
  have vpos : 0 < v := by
    have div : 2^1 ∣ x := by rw [pow_one, Nat.dvd_iff_mod_eq_zero]; exact even
    exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 2) pos.ne').mp div
  let y := rootPairEquiv.symm q
  constructor
  · intro path
    have hv : v ≤ n := by
      by_contra! h
      exact y.property.2.2 ((nextN_multiple_three_iff_lt_factorization pos even three path).mpr h)
    let m := n-v
    have hn : n = (v-1)+(m+1) := by dsimp [m]; omega
    obtain ⟨z, pre, tail⟩ := nextN_split_at (hn ▸ path)
    obtain ⟨w, step, post⟩ := tail
    have hz : z % 3 = 0 := (nextN_multiple_three_iff_lt_factorization pos even three pre).mpr
      (show v-1 < v by omega)
    have wpath : NextN v x w := by
      have h := nextN_join pre (show NextN 1 z w from ⟨w, step, rfl⟩)
      simpa only [show v-1+1 = v by omega] using h
    have wu : w % 3 ≠ 0 := fun h ↦
      (Nat.lt_irrefl v) ((nextN_multiple_three_iff_lt_factorization pos even three wpath).mp h)
    have wp : 0 < w := by omega
    let p := rootPairEquiv ⟨w, wp, step.2.2.1, wu⟩
    have pval : (rootPairEquiv.symm p).val = w := by simp [p]
    refine ⟨p, m, by omega, ?_⟩
    obtain ⟨ex, ha⟩ := (entry_ray_iff (d := v-1) wp step.2.2.1).mp ⟨z, pre, hz, step⟩
    exact ⟨by simpa only [pval] using ex, by simpa only [pval] using ha,
      (rootPairEquiv_nextN m p q).mp (by simpa only [pval] using post)⟩
  · rintro ⟨p, m, hn, hx, ha, post⟩
    let w := rootPairEquiv.symm p
    obtain ⟨z, pre, _, step⟩ := (entry_ray_iff (d := v-1) w.property.1 w.property.2.1).mpr ⟨hx, ha⟩
    have h := nextN_join pre (show NextN (m+1) z y.val from
      ⟨w.val, step, (rootPairEquiv_nextN m p q).mpr post⟩)
    simpa only [show v-1+(m+1) = n by omega] using h

/-- 固定入口根对后，剩余折半记录路径完全由根对图决定。 -/
theorem nextN_after_first_root_pair_iff {n x : ℕ} (pos : 0 < x) (even : x % 2 = 0)
    (three : x % 3 = 0) (p q : {r : ℕ × ℕ // RootEdge r.1 r.2})
    (entry : NextN (x.factorization 2) x (rootPairEquiv.symm p).val) :
    NextN n x (rootPairEquiv.symm q).val ↔
      x.factorization 2 ≤ n ∧ RootPairSteps (n - x.factorization 2) p q := by
  let v := x.factorization 2
  constructor
  · intro path
    have bound : v ≤ n := by
      by_contra! h
      exact (rootPairEquiv.symm q).property.2.2
        ((nextN_multiple_three_iff_lt_factorization pos even three path).mpr h)
    have len : v + (n - v) = n := by omega
    obtain ⟨z, pre, post⟩ := nextN_split_at (len.symm ▸ path)
    rw [nextN_unique v pre entry] at post
    exact ⟨bound, (rootPairEquiv_nextN (n - v) p q).mp post⟩
  · rintro ⟨bound, tail⟩
    have len : v + (n - v) = n := by omega
    exact len ▸ nextN_join entry ((rootPairEquiv_nextN (n - v) p q).mpr tail)

abbrev RayFoot := {b : ℕ // b % 12 = 6}
abbrev OuterEven := {x : ℕ // 0 < x ∧ x % 2 = 0 ∧ x % 3 = 0}

private def rayDecode (p : RayFoot × ℕ) : OuterEven := by
  have h := p.1.property
  refine ⟨2 ^ p.2 * p.1.val, Nat.mul_pos (Nat.pow_pos (by decide)) (by omega), ?_, ?_⟩
  · rw [Nat.mul_mod, show p.1.val % 2 = 0 by omega, mul_zero, Nat.zero_mod]
  · rw [Nat.mul_mod, show p.1.val % 3 = 0 by omega, mul_zero, Nat.zero_mod]

private theorem rayDecode_depth (b : RayFoot) (d : ℕ) :
    (rayDecode (b, d)).val.factorization 2 = d + 1 := by
  have hb := b.property
  have hp : 0 < b.val / 2 := by omega
  have odd : ¬ 2 ∣ b.val / 2 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
  have eq : (rayDecode (b,d)).val = 2 ^ (d+1) * (b.val / 2) := by
    change 2^d * b.val = _
    rw [Nat.pow_succ, mul_assoc, ← show b.val = 2 * (b.val / 2) by omega]
  rw [eq, Nat.factorization_mul (Nat.pow_pos (by decide : 0 < 2)).ne' hp.ne',
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd odd, add_zero,
    Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization_self (by decide)]
  simp

/-- 每个正偶三倍数有唯一坐标：模十二余六的射线底点，及其上的倍增层数。 -/
noncomputable def outerRayEquiv : (RayFoot × ℕ) ≃ OuterEven :=
  Equiv.ofBijective rayDecode (by
    constructor
    · rintro ⟨b,d⟩ ⟨c,e⟩ h
      have de : d = e := by
        have he := congrArg (fun x : OuterEven ↦ x.val.factorization 2) h
        rw [rayDecode_depth, rayDecode_depth] at he
        omega
      subst e
      have h' : 2^d * b.val = 2^d * c.val := congrArg Subtype.val h
      have bc : b = c := Subtype.ext (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) h')
      subst c
      rfl
    · intro x
      let v := x.val.factorization 2
      have div (k : ℕ) : 2^k ∣ x.val ↔ k ≤ v :=
        Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 2) x.property.1.ne'
      have vp : 1 ≤ v := (div 1).mp (by simpa [Nat.dvd_iff_mod_eq_zero] using x.property.2.1)
      obtain ⟨q, hq⟩ := (div v).mpr le_rfl
      have odd : q % 2 = 1 := by
        by_contra! h
        have e : q = 2 * (q / 2) := by omega
        have bad : 2^(v+1) ∣ x.val := ⟨q/2, by rw [hq, Nat.pow_succ, mul_assoc, ← e]⟩
        have := (div (v+1)).mp bad
        omega
      have three : q % 3 = 0 := by
        rw [← Nat.dvd_iff_mod_eq_zero]
        apply (show Nat.Coprime 3 (2^v) from (show Nat.Coprime 3 2 by decide).pow_right _).dvd_of_dvd_mul_left
        rw [← hq, Nat.dvd_iff_mod_eq_zero]
        exact x.property.2.2
      have foot : (2*q) % 12 = 6 := by omega
      refine ⟨(⟨2*q, foot⟩, v-1), Subtype.ext ?_⟩
      change 2^(v-1) * (2*q) = x.val
      rw [← mul_assoc, ← Nat.pow_succ, show (v-1).succ = v by omega, ← hq])

abbrev RootVertex := {p : ℕ × ℕ // RootEdge p.1 p.2}
abbrev FoldedVertex := {x : ℕ // 0 < x ∧ x % 2 = 0}
/-- 全折半图的坐标：根对，或一条外域射线及其层数。 -/
abbrev GraftedVertex := RootVertex ⊕ (RayFoot × ℕ)

/-- 将根对或射线坐标解回正偶折半状态。 -/
noncomputable def graftedDecode : GraftedVertex ≃ FoldedVertex :=
  (Equiv.sumCongr rootPairEquiv.symm outerRayEquiv).trans
    (Equiv.ofBijective (fun
      | Sum.inl (x : {x : ℕ // 0 < x ∧ x % 2 = 0 ∧ x % 3 ≠ 0}) =>
          (⟨x.val, x.property.1, x.property.2.1⟩ : FoldedVertex)
      | Sum.inr (x : OuterEven) => ⟨x.val, x.property.1, x.property.2.1⟩) (by
        constructor
        · intro a b h
          cases a with
          | inl a =>
            cases b with
            | inl b => exact congrArg Sum.inl (Subtype.ext (congrArg (fun x : FoldedVertex ↦ x.val) h))
            | inr b => exact (a.property.2.2 ((congrArg (fun x : FoldedVertex ↦ x.val) h).symm ▸ b.property.2.2)).elim
          | inr a =>
            cases b with
            | inl b => exact (b.property.2.2 ((congrArg (fun x : FoldedVertex ↦ x.val) h) ▸ a.property.2.2)).elim
            | inr b => exact congrArg Sum.inr (Subtype.ext (congrArg (fun x : FoldedVertex ↦ x.val) h))
        · intro x
          by_cases hu : x.val % 3 = 0
          · exact ⟨Sum.inr ⟨x.val, x.property.1, x.property.2, hu⟩, rfl⟩
          · exact ⟨Sum.inl ⟨x.val, x.property.1, x.property.2, hu⟩, rfl⟩))

/-- 射线内降一层；底点按三进判据接入根对图；根对图内仍用三根拼接。 -/
def GraftedNext : GraftedVertex → GraftedVertex → Prop
  | .inl p, .inl q => p.val.2 = q.val.1 ∧ Splices p.val.1 p.val.2 q.val.2
  | .inl _, .inr _ => False
  | .inr (b,d), .inr (c,e) => b = c ∧ d = e + 1
  | .inr (b,d), .inl q =>
    let y := (rootPairEquiv.symm q).val
    let k := (y+1).factorization 3
    let a := 2^k * ((y+1)/3^k)
    d = 0 ∧ b.val = 2*(a-1) ∧ a % 3 = 1

/-- 全部正偶折半状态的有向图同构，包括根对定义域外的三倍数。 -/
theorem graftedDecode_next_iff (p q : GraftedVertex) :
    Next (graftedDecode p).val (graftedDecode q).val ↔ GraftedNext p q := by
  cases p with
  | inl p =>
    cases q with
    | inl q => exact rootPairEquiv_next_iff p q
    | inr a =>
      change Next (rootPairEquiv.symm p).val (rayDecode a).val ↔ False
      exact ⟨fun h ↦ next_unit h (rootPairEquiv.symm p).property.2.2 (rayDecode a).property.2.2,
        False.elim⟩
  | inr a =>
    obtain ⟨b,d⟩ := a
    cases q with
    | inr a =>
      obtain ⟨c,e⟩ := a
      let y := rayDecode (c,e)
      change Next (rayDecode (b,d)).val y.val ↔ b = c ∧ d = e+1
      rw [next_target_multiple_three y.property.1 y.property.2.1 y.property.2.2]
      have he : (rayDecode (c,e+1)).val = 2*y.val := by
        change 2^(e+1) * c.val = 2*(2^e*c.val)
        rw [Nat.pow_succ']; ring
      rw [← he]
      constructor
      · intro h
        have eq : (b,d) = (c,e+1) := outerRayEquiv.injective (Subtype.ext h)
        exact ⟨congrArg Prod.fst eq, congrArg Prod.snd eq⟩
      · rintro ⟨rfl,rfl⟩
        rfl
    | inl q =>
      let y := rootPairEquiv.symm q
      let x := rayDecode (b,d)
      change Next x.val y.val ↔ _
      constructor
      · intro step
        have m := (next_from_multiple_three_enters_unit_iff step x.property.2.2).mp y.property.2.2
        have dz : d = 0 := by
          cases d with
          | zero => rfl
          | succ d =>
            have hb := b.property
            have e : x.val = 4 * (2^d * (b.val / 2)) := by
              change 2^(d+1)*b.val = _
              calc
                2^(d+1)*b.val = 2^(d+1)*(2*(b.val/2)) :=
                  congrArg (fun w : ℕ ↦ 2^(d+1)*w) (by omega)
                _ = _ := by rw [Nat.pow_succ']; ring
            omega
        subst d
        have h := (entry_predecessor_iff y.property.1 y.property.2.1).mp ⟨step, x.property.2.2⟩
        exact ⟨rfl, by simpa [x, rayDecode] using h.1, h.2⟩
      · rintro ⟨rfl, hb, ha⟩
        exact ((entry_predecessor_iff y.property.1 y.property.2.1).mpr
          ⟨by simpa [x, rayDecode] using hb, ha⟩).1

/-- 根对与射线坐标中的等长有限路径。 -/
def GraftedSteps : ℕ → GraftedVertex → GraftedVertex → Prop
  | 0, p, q => p = q
  | n+1, p, q => ∃ r, GraftedNext p r ∧ GraftedSteps n r q

/-- 全折半图与根对射线图逐条对应，保留每条有限路径的长度。 -/
theorem graftedDecode_nextN (n : ℕ) (p q : GraftedVertex) :
    NextN n (graftedDecode p).val (graftedDecode q).val ↔ GraftedSteps n p q := by
  induction n generalizing p q with
  | zero =>
    change (graftedDecode p).val = (graftedDecode q).val ↔ p = q
    exact ⟨fun h ↦ graftedDecode.injective (Subtype.ext h),
      congrArg (fun r ↦ (graftedDecode r).val)⟩
  | succ n ih =>
    constructor
    · rintro ⟨z, step, tail⟩
      have bound := next_source_le_double step
      have hp := (graftedDecode p).property.1
      have pos : 0 < z := by omega
      let z₀ : FoldedVertex := ⟨z, pos, step.2.2.1⟩
      let r := graftedDecode.symm z₀
      have e : (graftedDecode r).val = z := by simp [r, z₀]
      exact ⟨r, (graftedDecode_next_iff p r).mp (by simpa only [e] using step),
        (ih r q).mp (by simpa only [e] using tail)⟩
    · rintro ⟨r, step, tail⟩
      exact ⟨_, (graftedDecode_next_iff p r).mpr step, (ih r q).mpr tail⟩

/-- 合法根对的入度由解码值直接算出，不必枚举整个根对图。 -/
theorem root_pair_predecessor_finset_card (q : {p : ℕ × ℕ // RootEdge p.1 p.2}) :
    let y := (rootPairEquiv.symm q).val
    let k := (y+1).factorization 3
    let a := 2^k * ((y+1) / 3^k)
    ∃ S : Finset {p : ℕ × ℕ // RootEdge p.1 p.2},
      (∀ p, p ∈ S ↔ p.val.2 = q.val.1 ∧ Splices p.val.1 p.val.2 q.val.2) ∧
      S.card = if a % 3 = 1 then k else k+1 := by
  let y := rootPairEquiv.symm q
  obtain ⟨A, hA, count⟩ := unit_predecessor_finset_card y.property.1 y.property.2.1
  have admissible {x : ℕ} (h : x ∈ A) : 0 < x ∧ x % 2 = 0 ∧ x % 3 ≠ 0 := by
    obtain ⟨edge, unit⟩ := (hA x).mp h
    exact ⟨edge.1, edge.2.1, unit⟩
  let e : {x // x ∈ A} ↪ {p : ℕ × ℕ // RootEdge p.1 p.2} :=
    ⟨fun x ↦ rootPairEquiv ⟨x.val, admissible x.property⟩, by
      intro x z h
      exact Subtype.ext (congrArg (fun a : {n : ℕ // 0 < n ∧ n % 2 = 0 ∧ n % 3 ≠ 0} ↦ a.val) (rootPairEquiv.injective h))⟩
  refine ⟨A.attach.map e, ?_, by rw [card_map, card_attach]; exact count⟩
  intro p
  rw [← rootPairEquiv_next_iff p q]
  constructor
  · intro hp
    obtain ⟨x, _, rfl⟩ := mem_map.mp hp
    change Next (rootPairEquiv.symm (rootPairEquiv ⟨x.val, admissible x.property⟩)).val y.val
    rw [Equiv.symm_apply_apply]
    exact ((hA x.val).mp x.property).1
  · intro edge
    let x := rootPairEquiv.symm p
    have hx : x.val ∈ A := (hA x.val).mpr ⟨edge, x.property.2.2⟩
    refine mem_map.mpr ⟨⟨x.val, hx⟩, mem_attach _ _, ?_⟩
    change rootPairEquiv ⟨x.val, admissible hx⟩ = p
    have eq : (⟨x.val, admissible hx⟩ : {n : ℕ // 0 < n ∧ n % 2 = 0 ∧ n % 3 ≠ 0}) = x :=
      Subtype.ext rfl
    rw [eq, Equiv.apply_symm_apply]

/-- 三个根能连续读到，当且仅当两条边有效且解码值满足仿射拼接式。 -/
theorem root_splice_iff (r s t : ℕ) :
    (∃ x y z, Next x y ∧ Next y z ∧ x % 3 ≠ 0 ∧
      root x = r ∧ root y = s ∧ root z = t) ↔
    Splices r s t := by
  constructor
  · rintro ⟨x, y, z, hxy, hyz, ux, hx, hy, hz⟩
    have uy := next_unit hxy ux
    have dx : x = max r (2 * s) := by simpa only [hx, hy] using recover hxy ux
    have dy : y = max s (2 * t) := by simpa only [hy, hz] using recover hyz uy
    refine ⟨?_, ?_, ?_⟩
    · change 0 < _ ∧ _ % 2 = 0 ∧ _ % 3 ≠ 0 ∧ root _ = r ∧ root (_ / 2) = s
      rw [← dx]
      exact ⟨hxy.1, hxy.2.1, ux, hx, (next_root hxy).symm.trans hy⟩
    · change 0 < _ ∧ _ % 2 = 0 ∧ _ % 3 ≠ 0 ∧ root _ = s ∧ root (_ / 2) = t
      rw [← dy]
      exact ⟨hyz.1, hyz.2.1, uy, hy, (next_root hyz).symm.trans hz⟩
    · rw [← dx, ← dy]
      exact (next_iff_affine.mp hxy).2.2.2
  · rintro ⟨⟨px, ex, ux, hx, _⟩, ⟨py, ey, _, hy, ht⟩, ha⟩
    have hxy := next_iff_affine.mpr ⟨px, ex, ey, ha⟩
    obtain ⟨z, hz⟩ := next_exists py ey
    exact ⟨_, _, z, hxy, hz, ux, hx, hy, (next_root hz).trans ht⟩

/-- 重叠三根窗口的局部条件等价于一条唯一的无穷折半记录。 -/
theorem root_path_iff (r : ℕ → ℕ) :
    (∀ i, Splices (r i) (r (i+1)) (r (i+2))) ↔
    ∃! v : ℕ → ℕ, (∀ i, Next (v i) (v (i+1))) ∧
      v 0 % 3 ≠ 0 ∧ ∀ i, root (v i) = r i := by
  have units (v : ℕ → ℕ) (step : ∀ i, Next (v i) (v (i+1)))
      (unit : v 0 % 3 ≠ 0) : ∀ i, v i % 3 ≠ 0 := by
    intro i
    induction i with
    | zero => exact unit
    | succ i ih => exact next_unit (step i) ih
  constructor
  · intro h
    let v (i : ℕ) := max (r i) (2 * r (i+1))
    have edge (i : ℕ) : RootEdge (r i) (r (i+1)) := (h i).1
    have step (i : ℕ) : Next (v i) (v (i+1)) :=
      next_iff_affine.mpr ⟨(edge i).1, (edge i).2.1, (edge (i+1)).2.1, (h i).2.2⟩
    refine ⟨v, ⟨step, (edge 0).2.2.1, fun i => (edge i).2.2.2.1⟩, ?_⟩
    rintro w ⟨ws, wu, wr⟩
    funext i
    simpa only [v, wr i, wr (i+1)] using recover (ws i) (units w ws wu i)
  · rintro ⟨v, ⟨step, unit, observed⟩, _⟩ i
    exact (root_splice_iff (r i) (r (i+1)) (r (i+2))).mp
      ⟨v i, v (i+1), v (i+2), step i, step (i+1), units v step unit i,
        observed i, observed (i+1), observed (i+2)⟩

/-- 有界的真实折半状态序列最终周期；这里不要求模三非零。 -/
theorem state_bounded_iff_eventually_periodic {v : ℕ → ℕ}
    (step : ∀ i, Next (v i) (v (i+1))) :
    (∃ B, ∀ i, v i ≤ B) ↔ ∃ a b, a < b ∧ ∀ n, v (a+n) = v (b+n) := by
  constructor
  · rintro ⟨B, hv⟩
    let f : Fin (B+2) → Fin (B+1) := fun i => ⟨v i.val, by have := hv i.val; omega⟩
    obtain ⟨a,b,hab,he⟩ := CollatzBoundedOrbit.pigeon (B) f
    refine ⟨a.val,b.val,hab,?_⟩
    intro n
    induction n with
    | zero => exact congrArg Fin.val he
    | succ n ih =>
      apply next_unique (step (a.val+n))
      rw [ih]
      exact step (b.val+n)
  · rintro ⟨a,b,hab,h⟩
    let B := (Finset.range b).sum (fun i => v i)
    have hb (i : ℕ) (hi : i < b) : v i ≤ B :=
      Finset.single_le_sum (f := v) (fun j _ => Nat.zero_le (v j)) (Finset.mem_range.mpr hi)
    have hv (i : ℕ) : v i ≤ B := by
      induction i using Nat.strong_induction_on with
      | h i ih =>
        by_cases hi : i < b
        · exact hb i hi
        · have e := h (i-b)
          have eq : b + (i-b) = i := by omega
          rw [eq] at e
          rw [← e]
          exact ih _ (by omega)
    exact ⟨B, hv⟩

/-- 根序列有界，恰当且仅当模三非零的折半记录最终周期。 -/
theorem root_bounded_iff_eventually_periodic {v : ℕ → ℕ}
    (step : ∀ i, Next (v i) (v (i+1))) (unit : v 0 % 3 ≠ 0) :
    (∃ B, ∀ i, root (v i) ≤ B) ↔
      ∃ a b, a < b ∧ ∀ n, v (a+n) = v (b+n) := by
  constructor
  · rintro ⟨B, hB⟩
    have hu : ∀ i, v i % 3 ≠ 0 := by
      intro i
      induction i with
      | zero => exact unit
      | succ i ih => exact next_unit (step i) ih
    have hv (i : ℕ) : v i ≤ 2 * B := by
      rw [recover (step i) (hu i)]
      have h₁ := hB i
      have h₂ := hB (i+1)
      omega
    exact (state_bounded_iff_eventually_periodic step).mp ⟨2*B, hv⟩
  · intro periodic
    obtain ⟨B, hB⟩ := (state_bounded_iff_eventually_periodic step).mpr periodic
    exact ⟨B, fun i => (root_le _).trans (hB i)⟩

/-- 非最终周期的折半记录，其相邻根对最终离开每个有界方框。 -/
theorem root_pairs_escape_of_not_eventually_periodic {v : ℕ → ℕ}
    (step : ∀ i, Next (v i) (v (i+1))) (unit : v 0 % 3 ≠ 0)
    (aperiodic : ¬ ∃ a b, a < b ∧ ∀ n, v (a+n) = v (b+n)) :
    ∀ B, ∃ N, ∀ i ≥ N, B < max (root (v i)) (root (v (i+1))) := by
  have noRepeat {a b : ℕ} (lt : a < b) (eq : v a = v b) : False := by
    apply aperiodic
    refine ⟨a, b, lt, ?_⟩
    intro n
    induction n with
    | zero => exact eq
    | succ n ih =>
      apply next_unique (step (a+n))
      rw [ih]
      exact step (b+n)
  have inj : Function.Injective v := by
    intro a b eq
    rcases lt_trichotomy a b with h | h | h
    · exact (noRepeat h eq).elim
    · exact h
    · exact (noRepeat h eq.symm).elim
  have hu (i : ℕ) : v i % 3 ≠ 0 := by
    induction i with
    | zero => exact unit
    | succ i ih => exact next_unit (step i) ih
  intro B
  have hf : (v ⁻¹' Set.Iic (2*B)).Finite :=
    (Set.finite_Iic (2*B)).preimage inj.injOn
  obtain ⟨K, hK⟩ := hf.bddAbove
  refine ⟨K+1, fun i hi => lt_of_not_ge fun hb => ?_⟩
  have hlow : v i ≤ 2*B := by
    rw [recover (step i) (hu i)]
    have h₁ := (le_max_left (root (v i)) (root (v (i+1)))).trans hb
    have h₂ := (le_max_right (root (v i)) (root (v (i+1)))).trans hb
    omega
  have hk := hK (show i ∈ v ⁻¹' Set.Iic (2*B) from hlow)
  omega

/-- 一段折半记录只可能落在 K、2K 和最后一个右根的两倍中。 -/
theorem cover {N : ℕ} {v : ℕ → ℕ}
    (steps : ∀ i < N, Next (v i) (v (i+1))) (hu : v 0 % 3 ≠ 0) :
    let K := (range N).image (fun i => root (v i))
    (range N).image v ⊆ insert (2 * root (v N)) (K ∪ K.image (fun r => 2 * r)) := by
  intro K
  have unit : ∀ i ≤ N, v i % 3 ≠ 0 := by
    intro i hi
    induction i with
    | zero => exact hu
    | succ i ih => exact next_unit (steps i hi) (ih (by omega))
  apply image_subset_iff.mpr
  intro i hi
  have lt := mem_range.mp hi
  have eq := recover (steps i lt) (unit i (by omega))
  by_cases l : 2 * root (v (i+1)) ≤ root (v i)
  · rw [max_eq_left l] at eq
    exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨i, hi, eq.symm⟩))
  · rw [max_eq_right (by omega)] at eq
    by_cases last : i+1 = N
    · rw [last] at eq
      exact mem_insert.mpr (Or.inl eq)
    · have right : root (v (i+1)) ∈ K := mem_image.mpr ⟨i+1, mem_range.mpr (by omega), rfl⟩
      exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨_, right, eq.symm⟩))

/-- 最后一项的右根不计入 K，至多多出一项。 -/
theorem disperse {N : ℕ} {v : ℕ → ℕ}
    (steps : ∀ i < N, Next (v i) (v (i+1))) (hu : v 0 % 3 ≠ 0)
    (distinct : Set.InjOn v ↑(range N)) :
    N ≤ 2 * ((range N).image (fun i => root (v i))).card + 1 := by
  let K := (range N).image (fun i => root (v i))
  let W := insert (2 * root (v N)) (K ∪ K.image (fun r => 2 * r))
  have sub : (range N).image v ⊆ W := cover steps hu
  calc
    N = ((range N).image v).card := by rw [card_image_iff.mpr distinct, card_range]
    _ ≤ W.card := card_le_card sub
    _ ≤ (K ∪ K.image (fun r => 2 * r)).card + 1 := card_insert_le _ _
    _ ≤ 2 * K.card + 1 := by
      have a := card_union_le K (K.image (fun r => 2 * r))
      have b : (K.image (fun r => 2 * r)).card ≤ K.card := card_image_le
      omega

/-- 末根若已出现，连额外的一项也不需要；没有要求末点与初点相等。 -/
theorem disperse_closed {N : ℕ} {v : ℕ → ℕ}
    (steps : ∀ i < N, Next (v i) (v (i+1))) (hu : v 0 % 3 ≠ 0)
    (distinct : Set.InjOn v ↑(range N))
    (seen : root (v N) ∈ (range N).image (fun i => root (v i))) :
    N ≤ 2 * ((range N).image (fun i => root (v i))).card := by
  let K := (range N).image (fun i => root (v i))
  have endpt : 2 * root (v N) ∈ K ∪ K.image (fun r => 2 * r) :=
    mem_union_right _ (mem_image.mpr ⟨_, seen, rfl⟩)
  have sub : (range N).image v ⊆ K ∪ K.image (fun r => 2 * r) := by
    intro z hz
    rcases mem_insert.mp (cover steps hu hz) with h | h
    · exact h.symm ▸ endpt
    · exact h
  have a := card_le_card sub
  rw [card_image_iff.mpr distinct, card_range] at a
  have b := card_union_le K (K.image (fun r => 2 * r))
  have c : (K.image (fun r => 2 * r)).card ≤ K.card := card_image_le
  change N ≤ 2 * K.card
  omega

/-- 在互异的折半记录中，只有偶根能以原值（而不是两倍）充当输入。 -/
theorem disperse_even_roots {N : ℕ} {v : ℕ → ℕ}
    (steps : ∀ i < N, Next (v i) (v (i+1))) (hu : v 0 % 3 ≠ 0)
    (distinct : Set.InjOn v ↑(range N)) :
    let K := (range N).image (fun i => root (v i))
    N ≤ K.card + (K.filter (fun r => r % 2 = 0)).card +
      (if root (v N) ∈ K then 0 else 1) := by
  intro K
  let E := K.filter (fun r => r % 2 = 0)
  let W := E ∪ K.image (fun r => 2*r)
  have sub : (range N).image v ⊆ insert (2*root (v N)) W := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    have even := (steps i (mem_range.mp hi)).2.1
    rcases mem_insert.mp (cover steps hu hz) with h | h
    · exact mem_insert.mpr (Or.inl h)
    rcases mem_union.mp h with h | h
    · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨h, even⟩))
    · exact mem_insert_of_mem (mem_union_right _ h)
  have a := card_le_card sub
  rw [card_image_iff.mpr distinct, card_range] at a
  have count : W.card ≤ E.card + K.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  change N ≤ K.card + E.card + (if root (v N) ∈ K then 0 else 1)
  by_cases h : root (v N) ∈ K
  · have e : 2*root (v N) ∈ W := mem_union_right _ (mem_image.mpr ⟨_, h, rfl⟩)
    rw [insert_eq_of_mem e] at a
    simp only [ite_eq_left h]
    omega
  · have b := card_insert_le (2*root (v N)) W
    simp only [ite_eq_right h]
    omega

/-- 非空且互异的一整圈，末根自动计入；奇轮之后的输入不被三整除。 -/
theorem cycle_bound {N : ℕ} {v : ℕ → ℕ} (pos : 0 < N)
    (steps : ∀ i < N, Next (v i) (v (i+1)))
    (distinct : Set.InjOn v ↑(range N)) (closed : v N = v 0) :
    N ≤ 2 * ((range N).image (fun i => root (v i))).card := by
  have dichotomy : ∀ i ≤ N, v i % 3 ≠ 0 ∨ (0 < i → v i < v 0) := by
    intro i hi
    induction i with
    | zero => exact Or.inr (by omega)
    | succ i ih =>
      have prev := ih (by omega)
      rcases prev with unit | smaller
      · exact Or.inl (next_unit (steps i hi) unit)
      obtain ⟨hp, he, _, k, hk, ho⟩ := steps i hi
      cases k with
      | zero =>
        have hh : v (i+1) = v i / 2 := by simpa [TcIter, Tc, he] using hk
        by_cases h0 : i = 0
        · subst i; omega
        · have := smaller (by omega); omega
      | succ k =>
        have hodd := ho k (by omega)
        rw [TcIter_succ, Tc, ite_eq_right (by omega)] at hk
        omega
  have h := dichotomy N le_rfl
  rw [closed] at h
  exact disperse_closed steps (by omega) distinct (mem_image.mpr ⟨0, mem_range.mpr pos, by rw [closed]⟩)

end ChainReading

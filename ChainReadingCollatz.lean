import ChainReading
import CollatzBridgeNoMeet

namespace ChainReading

open Accelerated CollatzIterate

/-- 第 k+1 次加速迭代才再次遇到偶数。 -/
theorem nextWithOddCount_TcIter {x y k : ℕ} (h : NextWithOddCount x y k) :
    TcIter (k+1) x = y ∧ ∀ i < k, TcIter (i+1) x % 2 = 1 := by
  have shift (n : ℕ) : TcIter (n+1) x = TcIter n (Tc x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      exact (TcIter_succ (n+1) x).trans ((congrArg Tc ih).trans (TcIter_succ n (Tc x)).symm)
  obtain ⟨_, _, _, e, odds⟩ := h
  exact ⟨(shift k).trans e.symm, fun i hi ↦ (congrArg (· % 2) (shift i)).trans (odds i hi)⟩

/-- 一次初始折半、k 次加速奇轮，在标准时钟中共走 2k+1 步。 -/
theorem nextWithOddCount_citer {x y k : ℕ} (h : NextWithOddCount x y k) :
    citer (2*k+1) x = y := by
  obtain ⟨_, he, _, e, odds⟩ := h
  have count (n : ℕ) (hn : n ≤ k) : oddCount n (Tc x) = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [oddCount_succ, ih (by omega), ite_eq_right (by have := odds n (by omega); omega)]
  rw [TcIter_eq_citer, count k le_rfl, Tc_eq_collatz_of_even he, ← citer_one, citer_add] at e
  simpa only [two_mul] using e.symm

/-- 根对射线图每条边的标准考拉兹耗时，只依赖解码后的起点。 -/
theorem graftedNext_citer_exact {p q : GraftedVertex} (h : GraftedNext p q) :
    citer (2 * ((graftedDecode p).val / 2 + 1).factorization 2 + 1) (graftedDecode p).val =
      (graftedDecode q).val := by
  obtain ⟨k, edge⟩ := next_iff_exists_odd_count.mp ((graftedDecode_next_iff p q).mpr h)
  rw [← nextWithOddCount_eq_factorization edge]
  exact nextWithOddCount_citer edge

/-- 同时记录边数 n、加速奇轮总数 k；同一个 k 决定两种时钟。 -/
def GraftedCountedSteps : ℕ → ℕ → GraftedVertex → GraftedVertex → Prop
  | 0, k, p, q => k = 0 ∧ p = q
  | n+1, k, p, q => ∃ r j, GraftedNext p r ∧ GraftedCountedSteps n j r q ∧
      k = ((graftedDecode p).val / 2 + 1).factorization 2 + j

/-- 忘记加速奇轮的总次数，恰好得到原来的等长路径。 -/
theorem graftedSteps_iff_exists_count {n : ℕ} {p q : GraftedVertex} :
    GraftedSteps n p q ↔ ∃ k, GraftedCountedSteps n k p q := by
  induction n generalizing p q with
  | zero =>
    change p = q ↔ ∃ k, k = 0 ∧ p = q
    exact ⟨fun e ↦ ⟨0, rfl, e⟩, fun ⟨_, _, e⟩ ↦ e⟩
  | succ n ih =>
    constructor
    · rintro ⟨r, step, tail⟩
      obtain ⟨j, count⟩ := ih.mp tail
      exact ⟨_, r, j, step, count, rfl⟩
    · rintro ⟨_, r, j, step, tail, _⟩
      exact ⟨r, step, ih.mpr ⟨j, tail⟩⟩

/-- 给定起点与折半边数，末点和两种时钟均唯一。 -/
theorem graftedCountedSteps_unique {n k l : ℕ} {p q s : GraftedVertex}
    (a : GraftedCountedSteps n k p q) (b : GraftedCountedSteps n l p s) :
    q = s ∧ k = l := by
  induction n generalizing k l p q s with
  | zero =>
    obtain ⟨rfl, hq⟩ := a
    obtain ⟨rfl, hs⟩ := b
    exact ⟨hq.symm.trans hs, rfl⟩
  | succ n ih =>
    obtain ⟨u, i, hu, au, rfl⟩ := a
    obtain ⟨v, j, hv, bv, rfl⟩ := b
    have eq : u = v := graftedDecode.injective (Subtype.ext
      (next_unique ((graftedDecode_next_iff p u).mpr hu) ((graftedDecode_next_iff p v).mpr hv)))
    subst v
    obtain ⟨rfl, rfl⟩ := ih au bv
    exact ⟨rfl, rfl⟩

private theorem tcIter_add_clock (a b x : ℕ) :
    TcIter a (TcIter b x) = TcIter (a+b) x := by
  induction a with
  | zero => simp [TcIter]
  | succ a ih => rw [TcIter_succ, Nat.succ_add, TcIter_succ, ih]

/-- n 条折半边与 k 次加速奇轮，对应加速 n+k 步、标准 n+2k 步。 -/
theorem graftedCountedSteps_clocks {n k : ℕ} {p q : GraftedVertex}
    (path : GraftedCountedSteps n k p q) :
    TcIter (n+k) (graftedDecode p).val = (graftedDecode q).val ∧
      citer (n+2*k) (graftedDecode p).val = (graftedDecode q).val := by
  induction n generalizing k p q with
  | zero =>
    obtain ⟨rfl, rfl⟩ := path
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨r, j, edge, tail, rfl⟩ := path
    let w := ((graftedDecode p).val / 2 + 1).factorization 2
    obtain ⟨k₀, first⟩ := next_iff_exists_odd_count.mp ((graftedDecode_next_iff p r).mpr edge)
    have hv : k₀ = w := nextWithOddCount_eq_factorization first
    have ha : TcIter (w+1) (graftedDecode p).val = (graftedDecode r).val :=
      hv ▸ (nextWithOddCount_TcIter first).1
    have hs := graftedNext_citer_exact edge
    obtain ⟨ta, ts⟩ := ih tail
    constructor
    · rw [show n+1+(w+j) = (n+j)+(w+1) by omega, ← tcIter_add_clock, ha]
      exact ta
    · rw [show n+1+2*(w+j) = (n+2*j)+(2*w+1) by omega, ← citer_add, hs]
      exact ts

private theorem next_citer {x y : ℕ} (h : Next x y) : ∃ t, 0 < t ∧ citer t x = y := by
  obtain ⟨k, edge⟩ := next_iff_exists_odd_count.mp h
  exact ⟨2*k+1, by omega, nextWithOddCount_citer edge⟩

private theorem citer_chain {v : ℕ → ℕ} (h : ∀ i, Next (v i) (v (i+1))) (i : ℕ) :
    ∃ t, i ≤ t ∧ citer t (v 0) = v i := by
  induction i with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ i ih =>
    obtain ⟨t, ht, e⟩ := ih
    obtain ⟨s, hs, f⟩ := next_citer (h i)
    exact ⟨s+t, by omega, by rw [← citer_add, e, f]⟩

private theorem citer_one_cycle (t : ℕ) : citer t 1 = 1 ∨ citer t 1 = 2 ∨ citer t 1 = 4 := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    change collatz (citer t 1) = 1 ∨ collatz (citer t 1) = 2 ∨ collatz (citer t 1) = 4
    rcases ih with h | h | h <;> rw [h] <;> decide

private theorem even_unit_entry (n : ℕ) (hn : 0 < n) :
    ∃ t, 0 < citer t n ∧ citer t n % 2 = 0 ∧ citer t n % 3 ≠ 0 := by
  obtain ⟨t, ht⟩ := CollatzBridgeNoMeet.exists_citer_not_mod_three n hn
  by_cases he : citer t n % 2 = 0
  · exact ⟨t, CycleMinimal.citer_pos n hn t, he, ht⟩
  · refine ⟨t+1, CycleMinimal.citer_pos n hn _, ?_⟩
    change collatz (citer t n) % 2 = 0 ∧ collatz (citer t n) % 3 ≠ 0
    rw [collatz_odd (by omega)]
    omega

private theorem chain_from {x : ℕ} (hx : 0 < x) (he : x % 2 = 0) :
    ∃ v : ℕ → ℕ, v 0 = x ∧ ∀ i, Next (v i) (v (i+1)) := by
  let E := {n : ℕ // 0 < n ∧ n % 2 = 0}
  have successor (a : E) : ∃ b : E, Next a.val b.val := by
    obtain ⟨b, h⟩ := next_exists a.property.1 a.property.2
    obtain ⟨t, _, e⟩ := next_citer h
    have hb : 0 < b := e ▸ CycleMinimal.citer_pos a.val a.property.1 t
    exact ⟨⟨b, hb, h.2.2.1⟩, h⟩
  let w : ℕ → E := Nat.rec ⟨x, hx, he⟩ fun _ a => Classical.choose (successor a)
  exact ⟨fun i => (w i).val, rfl, fun i => Classical.choose_spec (successor (w i))⟩

/-- 标准考拉兹猜想等价于：每条可拼接的报三根序列都出现相邻的两个 1。 -/
theorem collatz_iff_root_path_hits_one :
    (∀ n : ℕ, 0 < n → ∃ t, citer t n = 1) ↔
    ∀ r : ℕ → ℕ, (∀ i, Splices (r i) (r (i+1)) (r (i+2))) →
      ∃ i, r i = 1 ∧ r (i+1) = 1 := by
  have h22 : Next 2 2 := by
    exact ⟨by decide, by decide, by decide, 1, by decide, fun i hi => by
      have : i = 0 := by omega
      subst i
      decide⟩
  have h42 : Next 4 2 := ⟨by decide, by decide, by decide, 0, by decide, by simp⟩
  have hroot : root 2 = 1 := by
    rw [root.eq_1 2]
    change root 1 = 1
    rw [root.eq_1 1]
    decide
  constructor
  · intro hc r hr
    obtain ⟨v, ⟨step, _, observed⟩, _⟩ := (root_path_iff r).mp hr
    obtain ⟨t, ht⟩ := hc (v 0) (step 0).1
    obtain ⟨s, hs, he⟩ := citer_chain step t
    have h : v t = citer (s-t) 1 := by
      rw [← ht, citer_add, Nat.sub_add_cancel hs, he]
    have parity := (step t).2.1
    have hv : v t = 2 ∨ v t = 4 := by
      rcases citer_one_cycle (s-t) with h₁ | h₂ | h₄ <;> omega
    have e : v (t+1) = 2 := next_unique (step t) (hv.elim (· ▸ h22) (· ▸ h42))
    have f : v (t+1+1) = 2 := next_unique (step (t+1)) (e.symm ▸ h22)
    exact ⟨t+1, (observed _).symm.trans (e ▸ hroot), (observed _).symm.trans (f ▸ hroot)⟩
  · intro hc n hn
    obtain ⟨t, hp, he, hu⟩ := even_unit_entry n hn
    obtain ⟨v, hv, step⟩ := chain_from hp he
    have units (i : ℕ) : v i % 3 ≠ 0 := by
      induction i with
      | zero => simpa only [hv] using hu
      | succ i ih => exact next_unit (step i) ih
    let r (i : ℕ) := root (v i)
    have hr (i : ℕ) : Splices (r i) (r (i+1)) (r (i+2)) :=
      (root_splice_iff _ _ _).mp ⟨_, _, _, step i, step (i+1), units i, rfl, rfl, rfl⟩
    obtain ⟨i, hi, hj⟩ := hc r hr
    have e := recover (step i) (units i)
    change root (v i) = 1 at hi
    change root (v (i+1)) = 1 at hj
    rw [hi, hj] at e
    obtain ⟨s, _, hs⟩ := citer_chain step i
    refine ⟨1 + (s+t), ?_⟩
    rw [← citer_add, ← citer_add, ← hv, hs, e]
    decide

/-- 折半状态 2 在根对射线图中的坐标。 -/
noncomputable def graftedTwo : GraftedVertex := graftedDecode.symm ⟨2, by decide, by decide⟩

private theorem graftedTwo_value : (graftedDecode graftedTwo).val = 2 := by
  simp [graftedTwo]

private theorem nextN_citer {n x y : ℕ} (h : NextN n x y) : ∃ t, citer t x = y := by
  induction n generalizing x with
  | zero => exact ⟨0, h⟩
  | succ n ih =>
    obtain ⟨z, step, tail⟩ := h
    obtain ⟨s, _, hs⟩ := next_citer step
    obtain ⟨t, ht⟩ := ih tail
    exact ⟨t+s, by rw [← citer_add, hs, ht]⟩

private theorem chain_window {v : ℕ → ℕ} (step : ∀ i, Next (v i) (v (i+1)))
    (i n : ℕ) : NextN n (v i) (v (i+n)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    refine ⟨v (i+1), step i, ?_⟩
    simpa only [show i + 1 + n = i + (n+1) by omega] using ih (i+1)

/-- 标准猜想等价于：根对射线图的每个顶点都能沿有向边抵达折半状态 2。 -/
theorem collatz_iff_grafted_reaches_two :
    (∀ x : ℕ, 0 < x → ∃ t, citer t x = 1) ↔
      ∀ p : GraftedVertex, ∃ n, GraftedSteps n p graftedTwo := by
  constructor
  · intro hc p
    obtain ⟨v, start, step⟩ := chain_from (graftedDecode p).property.1 (graftedDecode p).property.2
    obtain ⟨t, ht⟩ := hc (v 0) (step 0).1
    obtain ⟨s, hs, he⟩ := citer_chain step t
    have h : v t = citer (s-t) 1 := by
      rw [← ht, citer_add, Nat.sub_add_cancel hs, he]
    have parity := (step t).2.1
    have hv : v t = 2 ∨ v t = 4 := by
      rcases citer_one_cycle (s-t) with h₁ | h₂ | h₄ <;> omega
    have h22 : Next 2 2 := by
      exact ⟨by decide, by decide, by decide, 1, by decide, fun i hi => by
        have : i = 0 := by omega
        subst i
        decide⟩
    have h42 : Next 4 2 := double_next (y := 2) (by decide) (by decide)
    have e : v (t+1) = 2 := next_unique (step t) (hv.elim (· ▸ h22) (· ▸ h42))
    refine ⟨t+1, (graftedDecode_nextN (t+1) p graftedTwo).mp ?_⟩
    simpa only [Nat.zero_add, start, e, graftedTwo_value] using chain_window step 0 (t+1)
  · intro hc x hx
    obtain ⟨t, hp, he, _⟩ := even_unit_entry x hx
    let p := graftedDecode.symm ⟨citer t x, hp, he⟩
    have val : (graftedDecode p).val = citer t x := by simp [p]
    obtain ⟨n, path⟩ := hc p
    obtain ⟨s, hs⟩ := nextN_citer ((graftedDecode_nextN n p graftedTwo).mpr path)
    rw [val, graftedTwo_value] at hs
    refine ⟨1 + (s+t), ?_⟩
    rw [← citer_add, ← citer_add, hs]
    decide

end ChainReading

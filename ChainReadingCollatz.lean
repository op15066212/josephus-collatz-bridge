import ChainReadingWords
import SelectedResidueDescent
import CollatzBridgeNoMeet
import OrbitMass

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

/-- 根对与外射线使用同一逐边标签；空字保留图顶点。 -/
def GraftedWordSteps : List ℕ → GraftedVertex → GraftedVertex → Prop
  | [], p, q => p = q
  | k :: w, p, q => ∃ r, GraftedNext p r ∧
      k = ((graftedDecode p).val / 2 + 1).factorization 2 ∧ GraftedWordSteps w r q

/-- 解码保留并反映完整的有限标签字，而不只保留边数或标签总和。 -/
theorem graftedWordSteps_iff_oddWordPath (w : List ℕ) (p q : GraftedVertex) :
    GraftedWordSteps w p q ↔ OddWordPath w (graftedDecode p).val (graftedDecode q).val := by
  induction w generalizing p with
  | nil =>
    change p = q ↔ (graftedDecode p).val = (graftedDecode q).val ∧
      (graftedDecode q).val % 2 = 0
    exact ⟨fun h ↦ ⟨congrArg (fun r ↦ (graftedDecode r).val) h, (graftedDecode q).property.2⟩,
      fun h ↦ graftedDecode.injective (Subtype.ext h.1)⟩
  | cons k w ih =>
    constructor
    · rintro ⟨r, edge, hk, tail⟩
      obtain ⟨l, step⟩ := next_iff_exists_odd_count.mp ((graftedDecode_next_iff p r).mpr edge)
      have eq := (nextWithOddCount_eq_factorization step).trans hk.symm
      exact ⟨(graftedDecode r).val, eq ▸ step, (ih r).mp tail⟩
    · rintro ⟨z, step, tail⟩
      have hn : NextN 1 (graftedDecode p).val z :=
        ⟨z, next_iff_exists_odd_count.mpr ⟨k, step⟩, rfl⟩
      have zp : 0 < z := by
        have b := nextN_source_le hn
        have hp := (graftedDecode p).property.1
        norm_num at b
        omega
      let r := graftedDecode.symm ⟨z, zp, step.2.2.1⟩
      have e : (graftedDecode r).val = z := by simp [r]
      have edge := next_iff_exists_odd_count.mpr ⟨k, step⟩
      rw [← e] at edge tail
      exact ⟨r, (graftedDecode_next_iff p r).mp edge,
        nextWithOddCount_eq_factorization step, (ih r).mpr tail⟩

/-- 带计数的图路径恰是忘去标签次序、仅保留字长与总和的路径。 -/
theorem graftedCountedSteps_iff_exists_word {n k : ℕ} {p q : GraftedVertex} :
    GraftedCountedSteps n k p q ↔
      ∃ w : List ℕ, w.length = n ∧ w.sum = k ∧ GraftedWordSteps w p q := by
  induction n generalizing k p with
  | zero =>
    constructor
    · rintro ⟨rfl, e⟩
      exact ⟨[], rfl, rfl, e⟩
    · rintro ⟨w, len, sum, path⟩
      have e := List.length_eq_zero_iff.mp len
      subst w
      exact ⟨sum.symm, path⟩
  | succ n ih =>
    constructor
    · rintro ⟨r, j, edge, tail, rfl⟩
      obtain ⟨w, len, sum, path⟩ := ih.mp tail
      exact ⟨_ :: w, by simp [len], by simp [sum], r, edge, rfl, path⟩
    · rintro ⟨w, len, sum, path⟩
      cases w with
      | nil => simp at len
      | cons l w =>
        obtain ⟨r, edge, hl, tail⟩ := path
        exact ⟨r, w.sum, edge, ih.mpr ⟨w, by simpa using len, rfl, tail⟩,
          by simpa [hl] using sum.symm⟩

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

/-- A positive even seed starts an infinite sequence of exact even-return edges. -/
theorem chain_from {x : ℕ} (hx : 0 < x) (he : x % 2 = 0) :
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

/-- 在模三非零的折半轨道上，约瑟夫根有界恰当且仅当奇轮标签最终周期。 -/
theorem root_bounded_iff_odd_labels_periodic {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i)) (unit : v 0 % 3 ≠ 0) :
    (∃ B, ∀ i, root (v i) ≤ B) ↔
      ∃ a p, 0 < p ∧ ∀ i ≥ a, label (i+p) = label i := by
  rw [root_bounded_iff_eventually_periodic
    (fun i ↦ next_iff_exists_odd_count.mpr ⟨_, h i⟩) unit]
  constructor
  · rintro ⟨a, b, lt, hist⟩
    refine ⟨a, b-a, by omega, (eventually_periodic_odd_labels_iff v label h a (b-a)).mpr ?_⟩
    intro i hi
    have eq := hist (i-a)
    rw [show a + (i-a) = i by omega, show b + (i-a) = i+(b-a) by omega] at eq
    exact eq.symm
  · rintro ⟨a, p, hp, labels⟩
    have hist := (eventually_periodic_odd_labels_iff v label h a p).mp labels
    refine ⟨a, a+p, by omega, fun n ↦ ?_⟩
    have eq := (hist (a+n) (by omega)).symm
    simpa only [show a+n+p = a+p+n by omega] using eq

/-- 若奇轮标签不最终周期，约瑟夫相邻根对最终离开每个有界方框。 -/
theorem root_pairs_escape_of_aperiodic_odd_labels {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i)) (unit : v 0 % 3 ≠ 0)
    (ap : ¬ ∃ a p, 0 < p ∧ ∀ i ≥ a, label (i+p) = label i) :
    ∀ B, ∃ N, ∀ i ≥ N, B < max (root (v i)) (root (v (i+1))) := by
  have steps (i : ℕ) := next_iff_exists_odd_count.mpr ⟨_, h i⟩
  apply root_pairs_escape_of_not_eventually_periodic steps unit
  intro per
  exact ap ((root_bounded_iff_odd_labels_periodic h unit).mp
    ((root_bounded_iff_eventually_periodic steps unit).mpr per))

/-- 从任意时刻起，所有标签都是 1 当且仅当该时刻已到折半终点 2。 -/
theorem odd_labels_one_from_iff_vertex_two {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i)) (a : ℕ) :
    (∀ i ≥ a, label i = 1) ↔ v a = 2 := by
  have fixed : NextWithOddCount 2 2 1 := nextWithOddCount_iff_affine.mpr (by decide)
  constructor
  · intro all
    have steps (i : ℕ) : NextWithOddCount (v (a+i)) (v (a+(i+1))) 1 := by
      simpa only [← Nat.add_assoc, all (a+i) (by omega)] using h (a+i)
    have e := same_infinite_odd_labels_start (fun i ↦ v (a+i)) (fun _ ↦ 2)
      (fun _ ↦ 1) steps (fun _ ↦ fixed)
    simpa only [Nat.add_zero] using e
  · intro atTwo i hi
    have runs (n : ℕ) : v (a+n) = 2 := by
      induction n with
      | zero => simpa only [Nat.add_zero] using atTwo
      | succ n ih =>
        have s := next_iff_exists_odd_count.mpr ⟨_, h (a+n)⟩
        rw [ih] at s
        exact next_unique s (next_iff_exists_odd_count.mpr ⟨_, fixed⟩)
    have e : v i = 2 := by simpa only [show a+(i-a) = i by omega] using runs (i-a)
    rw [nextWithOddCount_eq_factorization (h i), e, ← nextWithOddCount_eq_factorization fixed]

/-- 在已有折半轨道上，标签最终全为 1 恰当且仅当标准迭代命中 1。 -/
theorem odd_labels_eventually_one_iff_hits_one {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i)) :
    (∃ a, ∀ i ≥ a, label i = 1) ↔ ∃ t, citer t (v 0) = 1 := by
  have step (i : ℕ) := next_iff_exists_odd_count.mpr ⟨_, h i⟩
  constructor
  · rintro ⟨a, labels⟩
    have e := (odd_labels_one_from_iff_vertex_two h a).mp labels
    obtain ⟨s, hs⟩ := nextN_citer (chain_window step 0 a)
    rw [Nat.zero_add, e] at hs
    exact ⟨1+s, by rw [← citer_add, hs]; decide⟩
  · rintro ⟨t, ht⟩
    obtain ⟨s, hs, he⟩ := citer_chain step t
    have e : v t = citer (s-t) 1 := by
      rw [← ht, citer_add, Nat.sub_add_cancel hs, he]
    have parity := (h t).2.1
    have v24 : v t = 2 ∨ v t = 4 := by
      rcases citer_one_cycle (s-t) with h₁ | h₂ | h₄ <;> omega
    have fixed : Next 2 2 := next_iff_exists_odd_count.mpr ⟨1,
      nextWithOddCount_iff_affine.mpr (by decide)⟩
    have e2 : v (t+1) = 2 := next_unique (step t)
      (v24.elim (· ▸ fixed) (· ▸ double_next (y := 2) (by decide) (by decide)))
    exact ⟨t+1, (odd_labels_one_from_iff_vertex_two h (t+1)).mpr e2⟩

/-- 只在真实的正偶折半轨道上量化：标准考拉兹猜想等价于这些标签最终全为 1。 -/
theorem collatz_iff_realized_odd_labels_eventually_one :
    (∀ x : ℕ, 0 < x → ∃ t, citer t x = 1) ↔
      ∀ v label : ℕ → ℕ, (∀ i, NextWithOddCount (v i) (v (i+1)) (label i)) →
        ∃ a, ∀ i ≥ a, label i = 1 := by
  constructor
  · intro hc v label h
    exact odd_labels_eventually_one_iff_hits_one h |>.mpr (hc (v 0) (h 0).1)
  · intro hc x hx
    obtain ⟨t, hp, he, _⟩ := even_unit_entry x hx
    obtain ⟨v, hv, step⟩ := chain_from hp he
    have labeled (i : ℕ) := next_iff_exists_odd_count.mp (step i)
    let label (i : ℕ) := Classical.choose (labeled i)
    have h (i : ℕ) : NextWithOddCount (v i) (v (i+1)) (label i) :=
      Classical.choose_spec (labeled i)
    obtain ⟨s, hs⟩ := (odd_labels_eventually_one_iff_hits_one h).mp (hc v label h)
    rw [hv] at hs
    exact ⟨s+t, by rw [← citer_add, hs]⟩

/-- 模三非零轨道避开 1 的两种方式：进入长闭路，或根对逃离每个有界方框。 -/
theorem avoids_one_iff_long_period_or_root_escape {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i)) (unit : v 0 % 3 ≠ 0) :
    (¬ ∃ t, citer t (v 0) = 1) ↔
      (∃ a p, 4 < p ∧ v a ≠ 2 ∧ ∀ i ≥ a, label (i+p) = label i) ∨
        (∀ B, ∃ N, ∀ i ≥ N, B < max (root (v i)) (root (v (i+1)))) := by
  constructor
  · intro miss
    by_cases per : ∃ a p, 0 < p ∧ ∀ i ≥ a, label (i+p) = label i
    · obtain ⟨a, p, pp, periods⟩ := per
      have ne : v a ≠ 2 := fun e ↦ miss ((odd_labels_eventually_one_iff_hits_one h).mp
        ⟨a, (odd_labels_one_from_iff_vertex_two h a).mpr e⟩)
      have state := (eventually_periodic_odd_labels_iff v label h a p).mp periods
      have step (i : ℕ) := next_iff_exists_odd_count.mpr ⟨_, h i⟩
      have path := chain_window step a p
      rw [state a le_rfl] at path
      let q := graftedDecode.symm ⟨v a, (h a).1, (h a).2.1⟩
      have dec : (graftedDecode q).val = v a := by simp [q]
      have closed : GraftedSteps p q q := (graftedDecode_nextN p q q).mp (by simpa only [dec] using path)
      have long : 4 < p := by
        by_contra! short
        exact ne (dec.symm.trans (graftedSteps_closed_short_eq_two pp short closed))
      exact Or.inl ⟨a, p, long, ne, periods⟩
    · exact Or.inr (root_pairs_escape_of_aperiodic_odd_labels h unit per)
  · intro cases hit
    obtain ⟨b, ones⟩ := (odd_labels_eventually_one_iff_hits_one h).mpr hit
    rcases cases with ⟨a, p, pp, ne, periods⟩ | escape
    · have state := (eventually_periodic_odd_labels_iff v label h a p).mp periods
      have repeatState (k : ℕ) : v (a+k*p) = v a := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.succ_mul, ← Nat.add_assoc, state (a+k*p) (by omega), ih]
      have hb : b ≤ a+b*p := (Nat.le_mul_of_pos_right b (by omega : 0 < p)).trans (by omega)
      have atTwo := (odd_labels_one_from_iff_vertex_two h (a+b*p)).mp (fun i hi ↦ ones i (hb.trans hi))
      exact ne ((repeatState b).symm.trans atTwo)
    · have bounded := (root_bounded_iff_odd_labels_periodic h unit).mpr
        ⟨b, 1, by decide, fun i hi ↦ (ones (i+1) (by omega)).trans (ones i hi).symm⟩
      obtain ⟨B, hB⟩ := bounded
      obtain ⟨N, hN⟩ := escape B
      exact (not_lt_of_ge (max_le (hB N) (hB (N+1)))) (hN N le_rfl)

/-- 要证明标准猜想，只需在模三非零域排除两类障碍，而且两项各自都是必要的。 -/
theorem collatz_iff_excludes_root_obstructions :
    (∀ x : ℕ, 0 < x → ∃ t, citer t x = 1) ↔
      ∀ v label : ℕ → ℕ, (∀ i, NextWithOddCount (v i) (v (i+1)) (label i)) →
        v 0 % 3 ≠ 0 →
          (¬ ∃ a p, 4 < p ∧ v a ≠ 2 ∧ ∀ i ≥ a, label (i+p) = label i) ∧
          (¬ ∀ B, ∃ N, ∀ i ≥ N, B < max (root (v i)) (root (v (i+1)))) := by
  constructor
  · intro hc v label h unit
    have hit := hc (v 0) (h 0).1
    have exclude (bad : _) : False := hit.elim fun t eq ↦
      (avoids_one_iff_long_period_or_root_escape h unit).mpr bad ⟨t, eq⟩
    exact ⟨fun bad ↦ exclude (Or.inl bad), fun bad ↦ exclude (Or.inr bad)⟩
  · intro hc x hx
    obtain ⟨t, hp, he, hu⟩ := even_unit_entry x hx
    obtain ⟨v, start, step⟩ := chain_from hp he
    have unit : v 0 % 3 ≠ 0 := start ▸ hu
    let label (i : ℕ) := Classical.choose (next_iff_exists_odd_count.mp (step i))
    have h (i : ℕ) : NextWithOddCount (v i) (v (i+1)) (label i) :=
      Classical.choose_spec (next_iff_exists_odd_count.mp (step i))
    obtain ⟨noCycle, noEscape⟩ := hc v label h unit
    have hit : ∃ s, citer s (v 0) = 1 := by
      by_contra miss
      exact ((avoids_one_iff_long_period_or_root_escape h unit).mp miss).elim noCycle noEscape
    obtain ⟨s, hs⟩ := hit
    rw [start] at hs
    exact ⟨s+t, by rw [← citer_add, hs]⟩

/-- 标签 0 或 1 的记录边，除起点 2 外，严格降低状态。 -/
theorem nextWithOddCount_lt_of_le_one {x y k : ℕ}
    (h : NextWithOddCount x y k) (hk : k ≤ 1) (hne : x ≠ 2) : y < x := by
  obtain ⟨hp, he, _, eq⟩ := nextWithOddCount_iff_affine.mp h
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · norm_num at eq
    omega
  · norm_num at eq
    omega

/-- 若从某一时刻起奇轮次数至多为 1，轨道必在该时刻之后到达 2。 -/
theorem exists_vertex_two_of_odd_labels_eventually_le_one {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i)) (a : ℕ)
    (small : ∀ i ≥ a, label i ≤ 1) : ∃ i ≥ a, v i = 2 := by
  by_contra! notTwo
  have drop (n : ℕ) : v (a+n+1) < v (a+n) :=
    nextWithOddCount_lt_of_le_one (h (a+n)) (small (a+n) (by omega))
      (notTwo (a+n) (by omega))
  have bound (n : ℕ) : v (a+n) + n ≤ v a := by
    induction n with
    | zero => simp
    | succ n ih =>
      have step : v (a+(n+1)) < v (a+n) := by
        simpa only [Nat.add_assoc] using drop n
      omega
  have bad := bound (v a+1)
  omega

/-- 每一条避开 1 的实际轨道都无穷多次出现至少两次奇轮的折半边。 -/
theorem infinitely_often_odd_labels_ge_two_of_avoids_one {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i))
    (miss : ¬ ∃ t, citer t (v 0) = 1) : ∀ a, ∃ i ≥ a, 2 ≤ label i := by
  intro a
  by_contra! noneLarge
  obtain ⟨i, _, e⟩ := exists_vertex_two_of_odd_labels_eventually_le_one h a
    (fun i hi ↦ by have hl := noneLarge i hi; omega)
  exact miss ((odd_labels_eventually_one_iff_hits_one h).mp
    ⟨i, (odd_labels_one_from_iff_vertex_two h i).mpr e⟩)

/-- 模三非零的轨道若有任意晚的分段端点且各块共享仿射上界，其标签最终周期。 -/
theorem odd_labels_periodic_of_bounded_affine_blocks {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i)) (unit : v 0 % 3 ≠ 0)
    (cuts : ℕ → ℕ) (cofinal : ∀ N, ∃ i, N ≤ cuts i)
    (w : ℕ → List ℕ) (B : ℕ)
    (path : ∀ i, OddWordPath (w i) (v (cuts i)) (v (cuts (i+1))))
    (gain : ∀ i, oddWordGain (w i) < oddWordDen (w i))
    (offset : ∀ i, oddWordOffset (w i) ≤ (oddWordDen (w i) - oddWordGain (w i)) * (B+2)) :
    ∃ a p, 0 < p ∧ ∀ i ≥ a, label (i+p) = label i := by
  by_contra ap
  have bounded := oddWordPath_varying_blocks_bounded w (v ∘ cuts) B path gain offset
  have step (i : ℕ) : Next (v i) (v (i+1)) := next_iff_exists_odd_count.mpr ⟨_, h i⟩
  have units (i : ℕ) : v i % 3 ≠ 0 := by
    induction i with
    | zero => exact unit
    | succ i ih => exact next_unit (step i) ih
  obtain ⟨N, hN⟩ := root_pairs_escape_of_aperiodic_odd_labels h unit ap (max (v (cuts 0)) B)
  obtain ⟨i, hi⟩ := cofinal N
  have low : v (cuts i) ≤ max (v (cuts 0)) B := bounded i
  have recov := recover (step (cuts i)) (units (cuts i))
  have pair : max (root (v (cuts i))) (root (v (cuts i+1))) ≤ v (cuts i) := by
    have l := root_le (v (cuts i))
    have r := le_max_right (root (v (cuts i))) (2 * root (v (cuts i+1)))
    exact max_le l (by omega)
  exact (not_lt_of_ge (pair.trans low)) (hN (cuts i) hi)

/-- 最终周期等价于存在共同上界的收缩分段。反向可从周期起点截取同一个闭路字。 -/
theorem odd_labels_periodic_iff_bounded_affine_blocks {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i)) (unit : v 0 % 3 ≠ 0) :
    (∃ a p, 0 < p ∧ ∀ i ≥ a, label (i+p) = label i) ↔
      ∃ (cuts : ℕ → ℕ) (w : ℕ → List ℕ) (B : ℕ),
        StrictMono cuts ∧
        ∀ i, (w i).length = cuts (i+1) - cuts i ∧
          OddWordPath (w i) (v (cuts i)) (v (cuts (i+1))) ∧
          oddWordGain (w i) < oddWordDen (w i) ∧
          oddWordOffset (w i) ≤ (oddWordDen (w i) - oddWordGain (w i)) * (B+2) := by
  constructor
  · rintro ⟨a, p, hp, per⟩
    have state := (eventually_periodic_odd_labels_iff v label h a p).mp per
    have step (i : ℕ) : Next (v i) (v (i+1)) := next_iff_exists_odd_count.mpr ⟨_, h i⟩
    have loop := chain_window step a p
    rw [state a le_rfl] at loop
    obtain ⟨w, len, closed⟩ := nextN_exists_oddWordPath loop (h a).2.1
    have ne : w ≠ [] := by
      intro e
      simp [e] at len
      omega
    have fixed := (oddWordPath_closed_iff w (h a).1 (h a).2.1).mp closed
    have gain : oddWordGain w < oddWordDen w := by
      by_contra! bad
      have le := Nat.mul_le_mul_right (v a+2) bad
      have pos := oddWordOffset_pos ne
      omega
    let cuts (i : ℕ) := a+i*p
    have visit (i : ℕ) : v (cuts i) = v a := by
      induction i with
      | zero => simp [cuts]
      | succ i ih =>
        have e : cuts (i+1) = cuts i+p := by simp [cuts, Nat.succ_mul, Nat.add_assoc]
        rw [e, state (cuts i) (by dsimp [cuts]; omega), ih]
    refine ⟨cuts, fun _ ↦ w, v a, ?_, fun i ↦ ⟨?_, ?_, gain, ?_⟩⟩
    · intro i k lt
      dsimp [cuts]
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right lt hp) a
    · dsimp [cuts]
      rw [Nat.succ_mul, ← Nat.add_assoc]
      omega
    · simpa only [visit] using closed
    · change oddWordOffset w ≤ (oddWordDen w - oddWordGain w) * (v a+2)
      rw [Nat.sub_mul]
      omega
  · rintro ⟨cuts, w, B, mono, hBlocks⟩
    have cofinal (N : ℕ) : ∃ i, N ≤ cuts i := by
      have le (i : ℕ) : i ≤ cuts i := by
        induction i with
        | zero => exact Nat.zero_le _
        | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (mono (Nat.lt_succ_self i)))
      exact ⟨N, le N⟩
    exact odd_labels_periodic_of_bounded_affine_blocks h unit cuts cofinal w B
      (fun i ↦ (hBlocks i).2.1) (fun i ↦ (hBlocks i).2.2.1) (fun i ↦ (hBlocks i).2.2.2)

/-- 两条边合计至多三次奇轮时，越过 16 的起点严格下降。 -/
theorem two_fold_edges_descend_above_sixteen {x y z k l : ℕ}
    (a : NextWithOddCount x y k) (b : NextWithOddCount y z l)
    (budget : k+l ≤ 3) (large : 16 < x) : z < x := by
  obtain ⟨_, xe, _, ea⟩ := nextWithOddCount_iff_affine.mp a
  obtain ⟨_, ye, _, eb⟩ := nextWithOddCount_iff_affine.mp b
  have hk : k ≤ 3 := by omega
  have hl : l ≤ 3 := by omega
  interval_cases k <;> interval_cases l <;> norm_num at ea eb budget <;> omega

/-- 合计至多三次奇轮的两条折半边，从任一非终点正偶数出发都严格下降。 -/
theorem two_fold_edges_descend_of_ne_two {x y z k l : ℕ}
    (a : NextWithOddCount x y k) (b : NextWithOddCount y z l)
    (budget : k+l ≤ 3) (ne : x ≠ 2) : z < x := by
  by_cases large : 16 < x
  · exact two_fold_edges_descend_above_sixteen a b budget large
  obtain ⟨xp, xe, _, ea⟩ := nextWithOddCount_iff_affine.mp a
  obtain ⟨_, ye, ze, eb⟩ := nextWithOddCount_iff_affine.mp b
  have hk : k ≤ 3 := by omega
  have hl : l ≤ 3 := by omega
  interval_cases k <;> interval_cases l <;> norm_num at ea eb budget <;> omega

/-- 两边预算直接迫使轨道到达 2，不再需要独立验收小状态的标准轨道。 -/
theorem exists_vertex_two_of_two_fold_edge_budget {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i)) (a : ℕ)
    (budget : ∀ i, label (a+2*i) + label (a+2*i+1) ≤ 3) :
    ∃ i, v (a+2*i) = 2 := by
  by_contra! notTwo
  have drop (i : ℕ) : v (a+2*(i+1)) < v (a+2*i) := by
    rw [show a+2*(i+1) = a+2*i+1+1 by omega]
    exact two_fold_edges_descend_of_ne_two (h _) (h _) (budget i) (notTwo i)
  have bound (i : ℕ) : v (a+2*i) + i ≤ v a := by
    induction i with
    | zero => simp
    | succ i ih => have d := drop i; omega
  have bad := bound (v a+1)
  omega

/-- 预算加一就不能保证两条边严格下降。 -/
theorem two_fold_edge_budget_four_counterexample :
    NextWithOddCount 14 26 3 ∧ NextWithOddCount 26 20 1 ∧ 14 < 20 :=
  ⟨nextWithOddCount_iff_affine.mpr (by decide), nextWithOddCount_iff_affine.mpr (by decide), by decide⟩

/-- 若尾段每对连续且不重叠的折半边合计至多三次奇轮，则标准迭代命中 1。 -/
theorem hits_one_of_two_fold_edge_budget {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i)) (a : ℕ)
    (budget : ∀ i, label (a+2*i) + label (a+2*i+1) ≤ 3) : ∃ t, citer t (v 0) = 1 := by
  obtain ⟨i, atTwo⟩ := exists_vertex_two_of_two_fold_edge_budget h a budget
  exact (odd_labels_eventually_one_iff_hits_one h).mp
    ⟨a+2*i, (odd_labels_one_from_iff_vertex_two h (a+2*i)).mpr atTwo⟩

/-- 从一次折半后的状态出发，在给定奇轮预算内寻找首次偶数。 -/
private def scanFoldOdds (fuel x : ℕ) : Option (ℕ × ℕ) :=
  if x % 2 = 0 then some (0, x) else
    match fuel with
    | 0 => none
    | n+1 => (scanFoldOdds n (Tc x)).map (fun (k, y) ↦ (k+1, y))

private theorem tcIter_shift_scan (k x : ℕ) : TcIter (k+1) x = TcIter k (Tc x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (TcIter_succ (k+1) x).trans ((congrArg Tc ih).trans (TcIter_succ k (Tc x)).symm)

private theorem scanFoldOdds_complete (k fuel x : ℕ) (budget : k ≤ fuel)
    (even : TcIter k x % 2 = 0) (odd : ∀ i < k, TcIter i x % 2 = 1) :
    scanFoldOdds fuel x = some (k, TcIter k x) := by
  induction k generalizing fuel x with
  | zero =>
    change x % 2 = 0 at even
    cases fuel <;> simp [scanFoldOdds, even, TcIter]
  | succ k ih =>
    have hx : x % 2 = 1 := odd 0 (by omega)
    cases fuel with
    | zero => omega
    | succ n =>
      have ev : TcIter k (Tc x) % 2 = 0 := by rwa [← tcIter_shift_scan]
      have od (i : ℕ) (hi : i < k) : TcIter i (Tc x) % 2 = 1 := by
        rw [← tcIter_shift_scan]
        exact odd (i+1) (by omega)
      rw [scanFoldOdds, ite_eq_right (by omega : x % 2 ≠ 0), ih n (Tc x) (by omega) ev od, tcIter_shift_scan]
      rfl

/-- 在给定总预算内逐条执行折半边；预算不足返回 none。 -/
private def scanFoldBlock : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, x => some x
  | n+1, fuel, x => do
    let (k, y) ← scanFoldOdds fuel (Tc x)
    scanFoldBlock n (fuel-k) y

private theorem scanFoldBlock_complete {w : List ℕ} {x y fuel : ℕ}
    (h : OddWordPath w x y) (budget : w.sum ≤ fuel) :
    scanFoldBlock w.length fuel x = some y := by
  induction w generalizing x fuel with
  | nil => exact congrArg some h.1
  | cons k w ih =>
    obtain ⟨z, edge, tail⟩ := h
    obtain ⟨_, _, he, hz, odds⟩ := edge
    have kb : k ≤ fuel := by simp only [List.sum_cons] at budget; omega
    have wb : w.sum ≤ fuel-k := by simp only [List.sum_cons] at budget; omega
    have scan := scanFoldOdds_complete k fuel (Tc x) kb (hz ▸ he) odds
    rw [← hz] at scan
    simp only [List.length_cons, scanFoldBlock, scan]
    exact ih tail wb
/-- 前半项验收仿射上界，后半项验收上界以内的所有非终点正偶数。 -/
def foldBudgetCheck (n budget bound : ℕ) : Bool :=
  (List.range (budget+1)).all (fun k ↦ decide
    (3^k < 2^(n+k) ∧ 2^(n+k)+(2^n-2)*3^k < (2^(n+k)-3^k)*(bound+3))) &&
  (List.range (bound+1)).all (fun x ↦ if 2 < x ∧ x % 2 = 0 then
    (scanFoldBlock n budget x).all (fun y ↦ decide (y < x)) else true)

/-- 核验器接受一组参数，便保证所有同长度、满足预算的实际路径严格下降（起点 2 除外）。 -/
theorem foldBudgetCheck_descend {n budget bound : ℕ} (ok : foldBudgetCheck n budget bound = true)
    {w : List ℕ} {x y : ℕ} (h : OddWordPath w x y) (len : w.length = n)
    (cost : w.sum ≤ budget) (xp : 0 < x) (xe : x % 2 = 0) (ne : x ≠ 2) : y < x := by
  by_contra! rise
  simp only [foldBudgetCheck, Bool.and_eq_true_iff] at ok
  obtain ⟨large, small⟩ := ok
  have a := List.all_eq_true.mp large w.sum (List.mem_range.mpr (by omega))
  let D := 2^(n+w.sum)
  let A := 3^w.sum
  have den : oddWordDen w = D := by simp only [D, oddWordDen, oddLabelWordClock_eq_length_add_sum, len]
  have gain : oddWordGain w = A := rfl
  have aa : A < D ∧ D+(2^n-2)*A < (D-A)*(bound+3) := of_decide_eq_true a
  have gt : oddWordGain w < oddWordDen w := by simpa only [den,gain] using aa.1
  have low := oddWordPath_nondescending_source_bound h gt rise
  rw [den, gain, len] at low
  have xb : x ≤ bound := by
    by_contra! big
    have mult := Nat.mul_le_mul_left (D-A) (show bound+3 ≤ x+2 by omega)
    exact (not_lt_of_ge (mult.trans low)) aa.2
  have c := List.all_eq_true.mp small x (List.mem_range.mpr (by omega))
  have ex : 2 < x := by omega
  have scan := scanFoldBlock_complete h cost
  rw [len] at scan
  simp [ex, xe, scan, not_lt_of_ge rise] at c

/-- 四条折半边合计至多六次奇轮，除状态 2 外必严格下降。 -/
theorem four_fold_word_descend_of_ne_two {w : List ℕ} {x y : ℕ}
    (h : OddWordPath w x y) (len : w.length = 4) (budget : w.sum ≤ 6)
    (xp : 0 < x) (xe : x % 2 = 0) (ne : x ≠ 2) : y < x :=
  foldBudgetCheck_descend (bound := 36) (by decide) h len budget xp xe ne

/-- 五条折半边的总奇轮预算为八时，非终点起点严格下降。 -/
theorem five_fold_word_descend_of_ne_two {w : List ℕ} {x y : ℕ}
    (h : OddWordPath w x y) (len : w.length = 5) (budget : w.sum ≤ 8)
    (xp : 0 < x) (xe : x % 2 = 0) (ne : x ≠ 2) : y < x :=
  foldBudgetCheck_descend (bound := 124) (by decide) h len budget xp xe ne

/-- 四边预算允许前两边暂时上升；这段的总奇轮数为五。 -/
theorem four_fold_budget_six_not_two_fold_budget :
    NextWithOddCount 14 26 3 ∧ NextWithOddCount 26 20 1 ∧
    NextWithOddCount 20 10 0 ∧ NextWithOddCount 10 8 1 ∧ 8 < 14 := by
  exact ⟨nextWithOddCount_iff_affine.mpr (by decide), nextWithOddCount_iff_affine.mpr (by decide),
    nextWithOddCount_iff_affine.mpr (by decide), nextWithOddCount_iff_affine.mpr (by decide), by decide⟩

/-- 沿真实轨道截取指定长度的标签字，保留两端。 -/
theorem oddLabelPrefix_window {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i)) (a n : ℕ) :
    OddWordPath (oddLabelPrefix (fun i ↦ label (a+i)) n) (v a) (v (a+n)) := by
  induction n generalizing a with
  | zero => exact ⟨rfl, (h a).2.1⟩
  | succ n ih =>
    unfold oddLabelPrefix
    rw [List.ofFn_succ]
    refine ⟨v (a+1), h a, ?_⟩
    have shift : (fun i : Fin n ↦ label (a + (i.succ : ℕ))) =
        (fun i : Fin n ↦ label ((a+1) + (i : ℕ))) := by
      funext i
      congr 1
      simp only [Fin.val_succ]
      omega
    rw [shift]
    simpa only [oddLabelPrefix, show a+1+n = a+(n+1) by omega] using ih (a+1)

/-- 通过核验的预算用于任意固定长度的尾段分块，迫使某个块端点到 2。 -/
theorem exists_vertex_two_of_foldBudgetCheck {n budget bound : ℕ}
    (ok : foldBudgetCheck n budget bound = true) {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i)) (a : ℕ)
    (cost : ∀ i, (oddLabelPrefix (fun t ↦ label (a+n*i+t)) n).sum ≤ budget) :
    ∃ i, v (a+n*i) = 2 := by
  by_contra! notTwo
  have drop (i : ℕ) : v (a+n*(i+1)) < v (a+n*i) := by
    let t := a+n*i
    rw [show a+n*(i+1) = t+n by simp [t, Nat.mul_succ, Nat.add_assoc]]
    exact foldBudgetCheck_descend ok (oddLabelPrefix_window h t n)
      (by simp [oddLabelPrefix]) (cost i) (h t).1 (h t).2.1 (notTwo i)
  have bound (i : ℕ) : v (a+n*i) + i ≤ v a := by
    induction i with
    | zero => simp
    | succ i ih => have d := drop i; omega
  have bad := bound (v a+1)
  omega

/-- 对任一通过核验的参数，避开 1 的轨道在每个对齐方式下都反复超预算。 -/
theorem infinitely_often_exceeds_foldBudgetCheck {n budget bound : ℕ}
    (ok : foldBudgetCheck n budget bound = true) {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i))
    (miss : ¬ ∃ t, CollatzIterate.citer t (v 0) = 1) (a : ℕ) :
    ∀ N, ∃ i ≥ N, budget < (oddLabelPrefix (fun t ↦ label (a+n*i+t)) n).sum := by
  intro N
  by_contra! small
  have cost (i : ℕ) : (oddLabelPrefix (fun t ↦ label ((a+n*N)+n*i+t)) n).sum ≤ budget := by
    simpa only [Nat.mul_add, ← Nat.add_assoc] using small (N+i) (by omega)
  obtain ⟨i, e⟩ := exists_vertex_two_of_foldBudgetCheck ok h (a+n*N) cost
  exact miss ((odd_labels_eventually_one_iff_hits_one h).mp
    ⟨_, (odd_labels_one_from_iff_vertex_two h ((a+n*N)+n*i)).mpr e⟩)

/-- 四边分段的尾段预算足以到达折半终点 2。 -/
theorem exists_vertex_two_of_four_fold_edge_budget {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i)) (a : ℕ)
    (budget : ∀ i, let t := a+4*i; label t + label (t+1) + label (t+2) + label (t+3) ≤ 6) :
    ∃ i, v (a+4*i) = 2 := by
  apply exists_vertex_two_of_foldBudgetCheck (budget := 6) (bound := 36) (by decide) h a
  intro i
  have eq : oddLabelPrefix (fun t ↦ label (a+4*i+t)) 4 =
      [label (a+4*i), label (a+4*i+1), label (a+4*i+2), label (a+4*i+3)] := rfl
  rw [eq]
  have b := budget i
  change label (a+4*i) + (label (a+4*i+1) + (label (a+4*i+2) + (label (a+4*i+3) + 0))) ≤ 6
  omega

/-- 每个尾段都有一个最小状态；在同一处，所有已验收的折半预算都必须被超过。 -/
theorem exists_tail_minimum_exceeds_all_foldBudgets {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i))
    (miss : ¬ ∃ t, CollatzIterate.citer t (v 0) = 1) (a : ℕ) :
    ∃ i ≥ a, (∀ j ≥ a, v i ≤ v j) ∧
      ∀ n budget bound, foldBudgetCheck n budget bound = true →
        budget < (oddLabelPrefix (fun t ↦ label (i+t)) n).sum := by
  classical
  let P (x : ℕ) : Prop := ∃ i ≥ a, v i = x
  have ex : ∃ x, P x := ⟨v a, a, le_rfl, rfl⟩
  obtain ⟨i, hi, hv⟩ := Nat.find_spec ex
  have least (j : ℕ) (hj : a ≤ j) : v i ≤ v j := by
    rw [hv]
    exact Nat.find_min' ex ⟨j, hj, rfl⟩
  have ne : v i ≠ 2 := fun e ↦ miss ((odd_labels_eventually_one_iff_hits_one h).mp
    ⟨i, (odd_labels_one_from_iff_vertex_two h i).mpr e⟩)
  refine ⟨i, hi, least, fun n budget bound ok ↦ ?_⟩
  by_contra! cost
  have drop := foldBudgetCheck_descend ok (oddLabelPrefix_window h i n)
    (by simp [oddLabelPrefix]) cost (h i).1 (h i).2.1 ne
  exact (not_lt_of_ge (least (i+n) (by omega))) drop

private theorem countOdd_fold_append (a b x : ℕ) :
    countOdd (a+b) x = countOdd a x + countOdd b (citer a x) := by
  induction a generalizing x with
  | zero => simp [countOdd, citer]
  | succ a ih =>
    have e : citer (a+1) x = citer a (collatz x) := (citer_add a 1 x).symm
    rw [Nat.succ_add, e, countOdd, countOdd, ih]
    omega

private theorem countOdd_accel_clock (k x : ℕ) :
    countOdd (k+oddCount k x) x = oddCount k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let t := k+oddCount k x
    let y := TcIter k x
    have e : citer t x = y := (TcIter_eq_citer k x).symm
    have old : countOdd t x = oddCount k x := ih
    have o : oddCount (k+1) x = oddCount k x + (if y%2=0 then 0 else 1) := rfl
    by_cases hi : y%2 = 0
    · have len : (k+1)+oddCount (k+1) x = t+1 := by
        rw [o, ite_eq_left hi]; dsimp [t]; omega
      rw [len, countOdd_fold_append, old, e, o]
      simp [countOdd, hi]
    · have len : (k+1)+oddCount (k+1) x = t+2 := by
        rw [o, ite_eq_right hi]; dsimp [t]; omega
      have hy : y%2 = 1 := by omega
      have hz : collatz y % 2 = 0 := by rw [collatz_odd hy]; omega
      rw [len, countOdd_fold_append, old, e, o]
      simp [countOdd, hi, hz]

/-- 一条带标签边的标准奇步数等于标签，不只是末点与耗时相同。 -/
theorem nextWithOddCount_countOdd {x y k : ℕ} (h : NextWithOddCount x y k) :
    countOdd (1+2*k) x = k := by
  obtain ⟨_, he, _, _, odds⟩ := h
  have cnt (n : ℕ) (hn : n ≤ k) : oddCount n (Tc x) = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [oddCount_succ, ih (by omega), ite_eq_right (by have := odds n (by omega); omega)]
  have count := countOdd_accel_clock k (Tc x)
  rw [cnt k le_rfl] at count
  rw [countOdd_fold_append, show citer 1 x = Tc x from (Tc_eq_collatz_of_even he).symm,
    two_mul, count]
  simp [countOdd, he]

/-- 有限标签字保持标准时钟的奇、偶步数及末点。 -/
theorem oddWordPath_standard_counts {w : List ℕ} {x y : ℕ} (h : OddWordPath w x y) :
    let t := w.length+2*w.sum
    citer t x = y ∧ countOdd t x = w.sum ∧ countEven t x = w.length+w.sum := by
  have aux : citer (w.length+2*w.sum) x = y ∧ countOdd (w.length+2*w.sum) x = w.sum := by
    induction w generalizing x with
    | nil => exact ⟨h.1, rfl⟩
    | cons k w ih =>
      obtain ⟨z, edge, tail⟩ := h
      obtain ⟨e, c⟩ := ih tail
      have len : (k::w).length+2*(k::w).sum = (1+2*k)+(w.length+2*w.sum) := by
        simp only [List.length_cons, List.sum_cons]; omega
      have step : citer (1+2*k) x = z := by
        rw [Nat.add_comm]; exact nextWithOddCount_citer edge
      refine ⟨?_, ?_⟩
      · rw [len, Nat.add_comm (1+2*k), ← citer_add, step, e]
      · rw [len, countOdd_fold_append, step, nextWithOddCount_countOdd edge, c]; rfl
  exact ⟨aux.1, aux.2, by have e := count_add x (w.length+2*w.sum); omega⟩

/-- 若真实折半标签不最终周期，则标准轨道无重复。 -/
theorem standard_injective_of_aperiodic_odd_labels {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i))
    (ap : ¬ ∃ a p, 0 < p ∧ ∀ i ≥ a, label (i+p) = label i) :
    Function.Injective (fun t ↦ citer t (v 0)) := by
  by_contra repeated
  obtain ⟨B, hB⟩ := PeriodBridge.bounded_of_repeat repeated
  have step (i : ℕ) := next_iff_exists_odd_count.mpr ⟨_, h i⟩
  have bounded (i : ℕ) : v i ≤ B := by
    let w := oddLabelPrefix label i
    have path : OddWordPath w (v 0) (v i) := by
      simpa only [w, Nat.zero_add] using oddLabelPrefix_window h 0 i
    exact (oddWordPath_standard_counts path).1 ▸ hB (w.length+2*w.sum)
  obtain ⟨a, b, hab, loop⟩ := (state_bounded_iff_eventually_periodic step).mp ⟨B, bounded⟩
  refine ap ⟨a, b-a, by omega, (eventually_periodic_odd_labels_iff v label h a (b-a)).mpr ?_⟩
  intro j hj
  have eq := loop (j-a)
  rw [show a+(j-a) = j by omega, show b+(j-a) = j+(b-a) by omega] at eq
  exact eq.symm

/-- 在不最终周期的真实折半轨道上，标签前缀的净倍率最终超过每个固定上界。 -/
theorem odd_label_prefix_gain_escapes {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i))
    (ap : ¬ ∃ a p, 0 < p ∧ ∀ i ≥ a, label (i+p) = label i) (C : ℕ) :
    ∃ N, ∀ n ≥ N, C * oddWordDen (oddLabelPrefix label n) < oddWordGain (oddLabelPrefix label n) := by
  obtain ⟨N, hN⟩ := OrbitMass.escape (v 0) (h 0).1
    (standard_injective_of_aperiodic_odd_labels h ap) C
  refine ⟨N, fun n hn ↦ ?_⟩
  let w := oddLabelPrefix label n
  have len : w.length = n := by simp [w, oddLabelPrefix]
  have path : OddWordPath w (v 0) (v n) := by
    simpa only [w, Nat.zero_add] using oddLabelPrefix_window h 0 n
  obtain ⟨_, ho, he⟩ := oddWordPath_standard_counts path
  have e := hN (w.length+2*w.sum) (by omega)
  rw [he, ho] at e
  simpa only [w, oddWordDen, oddWordGain, oddLabelWordClock_eq_length_add_sum] using e

/-- 在真实折半轨道上，前缀净倍率趋于无穷恰好刻画标签非最终周期。 -/
theorem odd_label_prefix_gain_escapes_iff {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i)) :
    (∀ C : ℕ, ∃ N, ∀ n ≥ N,
      C * oddWordDen (oddLabelPrefix label n) < oddWordGain (oddLabelPrefix label n)) ↔
    ¬ ∃ a p, 0 < p ∧ ∀ i ≥ a, label (i+p) = label i := by
  constructor
  · intro escapes periodic
    obtain ⟨a, p, hp, per⟩ := periodic
    have step (i : ℕ) := next_iff_exists_odd_count.mpr ⟨_, h i⟩
    have loop := (eventually_periodic_odd_labels_iff v label h a p).mp per
    have closedTail : ∃ i j, i < j ∧ ∀ n, v (i+n) = v (j+n) := by
      refine ⟨a, a+p, by omega, fun n ↦ ?_⟩
      simpa only [show a+n+p = a+p+n by omega] using (loop (a+n) (by omega)).symm
    obtain ⟨B, bound⟩ := (state_bounded_iff_eventually_periodic step).mpr closedTail
    obtain ⟨N, large⟩ := escapes (B+2)
    let w := oddLabelPrefix label N
    have path : OddWordPath w (v 0) (v N) := by
      simpa only [w, Nat.zero_add] using oddLabelPrefix_window h 0 N
    have aff := (oddWordPath_iff_affine w (h 0).1 (h 0).2.1 (h N).2.1).mp path
    have lo : oddWordGain w ≤ oddWordGain w * (v 0+2) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (oddWordGain w)
        (show 1 ≤ v 0+2 by omega)
    have hi := Nat.mul_le_mul_left (oddWordDen w) (show v N+2 ≤ B+2 by have := bound N; omega)
    rw [aff] at hi
    have lt := large N le_rfl
    change (B+2)*oddWordDen w < oddWordGain w at lt
    rw [Nat.mul_comm (B+2)] at lt
    omega
  · exact fun ap C ↦ odd_label_prefix_gain_escapes h ap C

/-- 非周期标签轨道上，同一相对误差界适用于充分靠后的任意标签窗口。 -/
theorem odd_label_tail_window_compare {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i))
    (ap : ¬ ∃ a p, 0 < p ∧ ∀ i ≥ a, label (i+p) = label i)
    {ε : ℝ} (eps : 0 < ε) :
    ∃ N, ∀ a ≥ N, ∀ n,
      let w := oddLabelPrefix (fun i ↦ label (a+i)) n
      (oddWordDen w : ℝ) * v (a+n) ≤ (oddWordGain w : ℝ) * v a * Real.exp ε := by
  obtain ⟨N, bound⟩ := OrbitMass.tail_window_compare (h 0).1
    (standard_injective_of_aperiodic_odd_labels h ap) eps
  refine ⟨N, fun a ha n ↦ ?_⟩
  let u := oddLabelPrefix label a
  let w := oddLabelPrefix (fun i ↦ label (a+i)) n
  let i := u.length + 2*u.sum
  let p := w.length + 2*w.sum
  have len : u.length = a := by simp [u, oddLabelPrefix]
  have start : OddWordPath u (v 0) (v a) := by
    simpa only [u, Nat.zero_add] using oddLabelPrefix_window h 0 a
  have ei : citer i (v 0) = v a := (oddWordPath_standard_counts start).1
  obtain ⟨ep, ho, he⟩ := oddWordPath_standard_counts (oddLabelPrefix_window h a n)
  have b := bound i (show N ≤ i by dsimp [i]; omega) p
  rw [← citer_add p i (v 0), ei] at b
  change citer p (v a) = v (a+n) at ep
  change countOdd p (v a) = w.sum at ho
  change countEven p (v a) = w.length + w.sum at he
  rw [ep, ho, he] at b
  change (oddWordDen w : ℝ) * v (a+n) ≤ (oddWordGain w : ℝ) * v a * Real.exp ε
  simpa only [oddWordDen, oddWordGain, oddLabelWordClock_eq_length_add_sum, Nat.cast_pow,
    Nat.cast_ofNat] using b

/-- 非周期的真实轨道在任意靠后的尾段中有一个共同起点，其所有非空短前缀的净倍率都大于一。 -/
theorem exists_tail_minimum_short_gain {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i))
    (ap : ¬ ∃ a p, 0 < p ∧ ∀ i ≥ a, label (i+p) = label i) (a L : ℕ) :
    ∃ i ≥ a, (∀ j ≥ i, v i ≤ v j) ∧ ∀ n, 0 < n → n ≤ L →
      let w := oddLabelPrefix (fun t ↦ label (i+t)) n
      oddWordDen w < oddWordGain w := by
  classical
  let B : ℕ := 2^(3*L) + 2^L * 2^(3*L)
  have lim := (standard_injective_of_aperiodic_odd_labels h ap).tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at lim
  obtain ⟨N, big⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp lim (B+1))
  have late (i : ℕ) (hi : N ≤ i) : B+1 ≤ v i := by
    let u := oddLabelPrefix label i
    have len : u.length = i := by simp [u, oddLabelPrefix]
    have path : OddWordPath u (v 0) (v i) := by
      simpa only [u, Nat.zero_add] using oddLabelPrefix_window h 0 i
    rw [← (oddWordPath_standard_counts path).1]
    exact big _ (by omega)
  let m := max a N
  let P (x : ℕ) : Prop := ∃ i ≥ m, v i = x
  have ex : ∃ x, P x := ⟨v m, m, le_rfl, rfl⟩
  obtain ⟨i, hi, hv⟩ := Nat.find_spec ex
  have least (j : ℕ) (hj : i ≤ j) : v i ≤ v j := by
    rw [hv]
    exact Nat.find_min' ex ⟨j, hi.trans hj, rfl⟩
  refine ⟨i, (le_max_left a N).trans hi, least, fun n pos le ↦ ?_⟩
  let w := oddLabelPrefix (fun t ↦ label (i+t)) n
  change oddWordDen w < oddWordGain w
  have len : w.length = n := by simp [w, oddLabelPrefix]
  have path : OddWordPath w (v i) (v (i+n)) := oddLabelPrefix_window h i n
  have notContract : ¬ oddWordGain w < oddWordDen w := by
    intro contract
    have bound := oddWordPath_short_nondescending_bound path contract (least _ (by omega)) (len.le.trans le)
    have large := late i ((le_max_right a N).trans hi)
    change v i+2 ≤ B at bound
    omega
  have denEven : oddWordDen w % 2 = 0 := by
    unfold oddWordDen
    apply CollatzIterate.two_pow_mod_two
    rw [oddLabelWordClock_eq_length_add_sum]
    omega
  have gainOdd : oddWordGain w % 2 = 1 := by
    simp [oddWordGain, Nat.pow_mod]
  exact Nat.lt_of_le_of_ne (by omega) (fun e ↦ by rw [e] at denEven; omega)

private theorem oddLabelPrefix_split (label : ℕ → ℕ) (a b : ℕ) :
    oddLabelPrefix label (a+b) = oddLabelPrefix label a ++
      oddLabelPrefix (fun t ↦ label (a+t)) b := by
  simp [oddLabelPrefix, List.ofFn_add]

private noncomputable def wordRatio (w : List ℕ) : ℝ := (oddWordGain w : ℝ) / oddWordDen w

private theorem wordRatio_pos (w : List ℕ) : 0 < wordRatio w := by
  unfold wordRatio oddWordGain oddWordDen
  positivity

private theorem wordRatio_append (u w : List ℕ) :
    wordRatio (u ++ w) = wordRatio u * wordRatio w := by
  simp only [wordRatio, oddWordGain_append, oddWordDen_append, Nat.cast_mul]
  exact mul_div_mul_comm _ _ _ _

/-- 每个尾段中都能选同一个起点，使该点的所有非空标签前缀的净倍率严格大于一。 -/
theorem exists_tail_all_prefix_gain {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i))
    (ap : ¬ ∃ a p, 0 < p ∧ ∀ i ≥ a, label (i+p) = label i) (a : ℕ) :
    ∃ i ≥ a, ∀ n > 0,
      let w := oddLabelPrefix (fun t ↦ label (i+t)) n
      oddWordDen w < oddWordGain w := by
  let R := fun i ↦ wordRatio (oddLabelPrefix label i)
  obtain ⟨C, hC⟩ := exists_nat_gt (R a)
  obtain ⟨N, large⟩ := odd_label_prefix_gain_escapes h ap C
  have late (j : ℕ) (hj : N ≤ j) : R a < R j := by
    have lt := large j hj
    have lt' : (C : ℝ) * oddWordDen (oddLabelPrefix label j) <
        (oddWordGain (oddLabelPrefix label j) : ℝ) := by exact_mod_cast lt
    exact hC.trans ((lt_div_iff₀ (by unfold oddWordDen; positivity)).mpr lt')
  let S := Finset.Icc a (max a N)
  have ha : a ∈ S := Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩
  obtain ⟨i, hi, least⟩ := Finset.exists_min_image S R ⟨a, ha⟩
  refine ⟨i, (Finset.mem_Icc.mp hi).1, fun n npos ↦ ?_⟩
  have minR : R i ≤ R (i+n) := by
    by_cases b : i+n ≤ max a N
    · exact least _ (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hi).1; omega, b⟩)
    · exact (least _ ha).trans (late _ (by have := le_max_right a N; omega)).le
  let w := oddLabelPrefix (fun t ↦ label (i+t)) n
  change R i ≤ wordRatio (oddLabelPrefix label (i+n)) at minR
  rw [oddLabelPrefix_split, wordRatio_append] at minR
  change R i ≤ R i * wordRatio w at minR
  have one : 1 ≤ wordRatio w := by
    apply le_of_mul_le_mul_left _ (wordRatio_pos (oddLabelPrefix label i))
    simpa only [mul_one] using minR
  have le : oddWordDen w ≤ oddWordGain w := by
    have b := (le_div_iff₀ (show (0 : ℝ) < oddWordDen w by unfold oddWordDen; positivity)).mp one
    rw [one_mul] at b
    exact_mod_cast b
  have even : oddWordDen w % 2 = 0 := by
    unfold oddWordDen
    apply CollatzIterate.two_pow_mod_two
    rw [oddLabelWordClock_eq_length_add_sum]
    have len : w.length = n := by simp [w, oddLabelPrefix]
    omega
  have odd : oddWordGain w % 2 = 1 := by simp [oddWordGain, Nat.pow_mod]
  change oddWordDen w < oddWordGain w
  exact Nat.lt_of_le_of_ne le (fun eq ↦ by rw [eq] at even; rw [odd] at even; contradiction)

/-- 同一个净倍率极小点也是严格的状态尾段最小点。 -/
theorem exists_tail_all_prefix_gain_and_rise {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i))
    (ap : ¬ ∃ a p, 0 < p ∧ ∀ i ≥ a, label (i+p) = label i) (a : ℕ) :
    ∃ i ≥ a, ∀ n > 0,
      let w := oddLabelPrefix (fun t ↦ label (i+t)) n
      oddWordDen w < oddWordGain w ∧ v i < v (i+n) := by
  obtain ⟨i, hi, gain⟩ := exists_tail_all_prefix_gain h ap a
  refine ⟨i, hi, fun n hn ↦ ⟨gain n hn, ?_⟩⟩
  let w := oddLabelPrefix (fun t ↦ label (i+t)) n
  have path : OddWordPath w (v i) (v (i+n)) := oddLabelPrefix_window h i n
  have aff := (oddWordPath_iff_affine w (h i).1 (h i).2.1 (h (i+n)).2.1).mp path
  have grew : oddWordDen w < oddWordGain w := gain n hn
  have mult := Nat.mul_lt_mul_of_pos_right grew (show 0 < v i+2 by omega)
  by_contra! bad
  have small := Nat.mul_le_mul_left (oddWordDen w) (show v (i+n)+2 ≤ v i+2 by omega)
  omega

/-- 标签最终周期恰好等价于存在一个固定长度，其所有充分靠后的窗口都严格收缩。 -/
theorem odd_labels_periodic_iff_eventual_window_contraction {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i)) :
    (∃ a p, 0 < p ∧ ∀ i ≥ a, label (i+p) = label i) ↔
    ∃ a p, 0 < p ∧ ∀ i ≥ a,
      let w := oddLabelPrefix (fun t ↦ label (i+t)) p
      oddWordGain w < oddWordDen w := by
  constructor
  · rintro ⟨a, p, hp, periodic⟩
    have state := (eventually_periodic_odd_labels_iff v label h a p).mp periodic
    refine ⟨a, p, hp, fun i hi ↦ ?_⟩
    let w := oddLabelPrefix (fun t ↦ label (i+t)) p
    change oddWordGain w < oddWordDen w
    have path : OddWordPath w (v i) (v (i+p)) := oddLabelPrefix_window h i p
    rw [state i hi] at path
    have fixed := (oddWordPath_closed_iff w (h i).1 (h i).2.1).mp path
    have len : w.length = p := by simp [w, oddLabelPrefix]
    have ne : w ≠ [] := by intro e; simp [e] at len; omega
    have offset := oddWordOffset_pos ne
    by_contra! bad
    have mul := Nat.mul_le_mul_right (v i+2) bad
    omega
  · rintro ⟨a, p, hp, contract⟩
    by_contra np
    obtain ⟨i, hi, gain⟩ := exists_tail_all_prefix_gain h np a
    exact (not_lt_of_ge (gain p hp).le) (contract i hi)

/-- 标签最终周期恰好等价于每个充分靠后的起点都有某个收缩窗口；长度可以随起点改变。 -/
theorem odd_labels_periodic_iff_eventual_some_window {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i)) :
    (∃ a p, 0 < p ∧ ∀ i ≥ a, label (i+p) = label i) ↔
    ∃ a, ∀ i ≥ a, ∃ n > 0,
      let w := oddLabelPrefix (fun t ↦ label (i+t)) n
      oddWordGain w < oddWordDen w := by
  constructor
  · intro periodic
    obtain ⟨a, p, hp, contract⟩ :=
      (odd_labels_periodic_iff_eventual_window_contraction h).mp periodic
    exact ⟨a, fun i hi ↦ ⟨p, hp, contract i hi⟩⟩
  · rintro ⟨a, contract⟩
    by_contra np
    obtain ⟨i, hi, gain⟩ := exists_tail_all_prefix_gain h np a
    obtain ⟨n, hn, shrink⟩ := contract i hi
    exact (not_lt_of_ge (gain n hn).le) shrink

open Filter in
/-- 最终周期的标签前缀净倍率趋于零，而不只是保持有界。 -/
theorem odd_label_prefix_gain_tends_zero {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i))
    (per : ∃ a p, 0 < p ∧ ∀ i ≥ a, label (i+p) = label i) :
    Tendsto (fun n ↦ ((oddWordGain (oddLabelPrefix label n) : ℕ) : ℝ) /
      oddWordDen (oddLabelPrefix label n)) atTop (nhds 0) := by
  obtain ⟨a, p, hp, periodic⟩ := per
  let shift := fun t ↦ label (a+t)
  let w := oddLabelPrefix shift p
  let ρ := wordRatio w
  have state := (eventually_periodic_odd_labels_iff v label h a p).mp periodic
  have path : OddWordPath w (v a) (v (a+p)) := oddLabelPrefix_window h a p
  rw [state a le_rfl] at path
  have fixed := (oddWordPath_closed_iff w (h a).1 (h a).2.1).mp path
  have len : w.length = p := by simp [w, oddLabelPrefix]
  have ne : w ≠ [] := by intro e; simp [e] at len; omega
  have offset := oddWordOffset_pos ne
  have contraction : oddWordGain w < oddWordDen w := by
    by_contra! bad
    have mul := Nat.mul_le_mul_right (v a+2) bad
    omega
  have ρlt : ρ < 1 := by
    apply (div_lt_iff₀ (show (0 : ℝ) < oddWordDen w by unfold oddWordDen; positivity)).mpr
    rw [one_mul]
    exact_mod_cast contraction
  have shift_period : (fun t ↦ shift (p+t)) = shift := by
    funext t
    dsimp [shift]
    rw [show a+(p+t) = (a+t)+p by omega]
    exact periodic _ (by omega)
  have split_ratio (k r : ℕ) :
      wordRatio (oddLabelPrefix shift (p*k+r)) = ρ^k * wordRatio (oddLabelPrefix shift r) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show p*(k+1)+r = p+(p*k+r) by simp [Nat.mul_succ]; omega,
        oddLabelPrefix_split, wordRatio_append, shift_period, ih, pow_succ]
      change ρ * (ρ^k * wordRatio (oddLabelPrefix shift r)) = _
      ring
  let R := fun r ↦ wordRatio (oddLabelPrefix shift r)
  obtain ⟨m, _, hmax⟩ := Finset.exists_max_image (Finset.range p) R
    ⟨0, Finset.mem_range.mpr hp⟩
  let K := wordRatio (oddLabelPrefix label a) * R m
  have conv : Tendsto (fun k : ℕ ↦ K * ρ^k) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (wordRatio_pos w).le ρlt).const_mul K
  refine Metric.tendsto_atTop.mpr (fun ε eps ↦ ?_)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp conv ε eps
  refine ⟨a+p*M, fun n hn ↦ ?_⟩
  let d := n-a
  let k := d/p
  let r := d%p
  have hk : M ≤ k := (Nat.le_div_iff_mul_le hp).mpr (by dsimp [d]; rw [Nat.mul_comm]; omega)
  have decomp : n = a+(p*k+r) := by
    have eq := Nat.div_add_mod d p
    dsimp [k, r, d] at *
    omega
  change dist (wordRatio (oddLabelPrefix label n)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (wordRatio_pos _).le, decomp,
    oddLabelPrefix_split, wordRatio_append]
  change wordRatio (oddLabelPrefix label a) * wordRatio (oddLabelPrefix shift (p*k+r)) < ε
  rw [split_ratio]
  have upper := hmax r (Finset.mem_range.mpr (Nat.mod_lt d hp))
  have le : wordRatio (oddLabelPrefix label a) * (ρ^k * R r) ≤ K * ρ^k := by
    dsimp [K]
    rw [mul_right_comm (wordRatio (oddLabelPrefix label a)) (R m) (ρ^k), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left upper (mul_nonneg (wordRatio_pos _).le
      (pow_nonneg (wordRatio_pos w).le _))
  have small := hM k hk
  have nonneg : 0 ≤ K * ρ^k :=
    mul_nonneg (mul_nonneg (wordRatio_pos _).le (wordRatio_pos _).le)
      (pow_nonneg (wordRatio_pos w).le _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg nonneg] at small
  exact le.trans_lt small

/-- 把折半高度平移二，再除以前缀净倍率。 -/
noncomputable def oddLabelScaledHeight (v label : ℕ → ℕ) (n : ℕ) : ℝ :=
  ((v n : ℝ) + 2) / ((oddWordGain (oddLabelPrefix label n) : ℝ) /
    oddWordDen (oddLabelPrefix label n))

/-- 跨过一个窗口，归一化高度的增量是该窗口的归一化偏移。 -/
theorem oddLabelScaledHeight_add {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i)) (a n : ℕ) :
    let u := oddLabelPrefix label a
    let w := oddLabelPrefix (fun i ↦ label (a+i)) n
    oddLabelScaledHeight v label (a+n) = oddLabelScaledHeight v label a +
      (oddWordOffset w : ℝ) / (oddWordGain w *
        ((oddWordGain u : ℝ) / oddWordDen u)) := by
  let u := oddLabelPrefix label a
  let w := oddLabelPrefix (fun i ↦ label (a+i)) n
  have p := oddLabelPrefix_window h a n
  have hf := (oddWordPath_iff_affine w (h a).1 (h a).2.1 (h (a+n)).2.1).mp p
  have eq : (oddWordDen w : ℝ) * ((v (a+n) : ℝ) + 2) =
      (oddWordGain w : ℝ) * ((v a : ℝ) + 2) + oddWordOffset w := by
    exact_mod_cast hf
  change ((v (a+n) : ℝ) + 2) / wordRatio (oddLabelPrefix label (a+n)) =
    ((v a : ℝ) + 2) / wordRatio u + (oddWordOffset w : ℝ) /
      (oddWordGain w * wordRatio u)
  rw [oddLabelPrefix_split, wordRatio_append]
  change ((v (a+n) : ℝ) + 2) / (wordRatio u * wordRatio w) = _
  have g : (oddWordGain w : ℝ) ≠ 0 := by unfold oddWordGain; positivity
  have d : (oddWordDen w : ℝ) ≠ 0 := by unfold oddWordDen; positivity
  have step : ((v (a+n) : ℝ) + 2) / wordRatio w =
      (v a : ℝ) + 2 + (oddWordOffset w : ℝ) / oddWordGain w := by
    unfold wordRatio
    field_simp [g, d]
    linarith only [eq]
  rw [mul_comm (wordRatio u), ← div_div, step, add_div, div_div]

/-- 每条实际轨道的归一化高度严格递增；不需要非周期假设。 -/
theorem oddLabelScaledHeight_strictMono {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i)) :
    StrictMono (oddLabelScaledHeight v label) := by
  apply strictMono_nat_of_lt_succ
  intro a
  rw [oddLabelScaledHeight_add h a 1]
  apply lt_add_of_pos_right
  apply div_pos
  · exact_mod_cast oddWordOffset_pos (w := oddLabelPrefix (fun i ↦ label (a+i)) 1)
      (by simp [oddLabelPrefix, List.ofFn_succ])
  · apply mul_pos _ (wordRatio_pos _)
    unfold oddWordGain
    positivity

open Filter in
/-- 标签不最终周期时，归一化高度收敛到有限正极限。 -/
theorem oddLabelScaledHeight_tendsto {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i))
    (ap : ¬ ∃ a p, 0 < p ∧ ∀ i ≥ a, label (i+p) = label i) :
    ∃ L > 0, Tendsto (oddLabelScaledHeight v label) atTop (nhds L) := by
  let H := oddLabelScaledHeight v label
  have mono := (oddLabelScaledHeight_strictMono h).monotone
  obtain ⟨N, win⟩ := odd_label_tail_window_compare h ap (show (0 : ℝ) < 1 by norm_num)
  let u := oddLabelPrefix label N
  let B : ℝ := 3 * Real.exp 1 * H N
  have bpos : 0 < H N := by
    apply div_pos _ (wordRatio_pos u)
    positivity
  have tail (n : ℕ) : H (N+n) ≤ B := by
    let w := oddLabelPrefix (fun i ↦ label (N+i)) n
    have bound : (oddWordDen w : ℝ) * v (N+n) ≤
        (oddWordGain w : ℝ) * v N * Real.exp 1 := win N le_rfl n
    have d : (0 : ℝ) < oddWordDen w := by unfold oddWordDen; positivity
    have late : (v (N+n) : ℝ) ≤ wordRatio w * v N * Real.exp 1 := by
      calc
        _ ≤ ((oddWordGain w : ℝ) * v N * Real.exp 1) / oddWordDen w :=
          (le_div_iff₀ d).mpr (by simpa only [mul_comm (v (N+n) : ℝ)] using bound)
        _ = _ := by unfold wordRatio; ring
    have one : (1 : ℝ) ≤ v (N+n) := by exact_mod_cast (h (N+n)).1
    have le : (v (N+n) : ℝ) + 2 ≤ 3 * (v (N+n) : ℝ) := by linarith
    change ((v (N+n) : ℝ) + 2) / wordRatio (oddLabelPrefix label (N+n)) ≤ B
    rw [oddLabelPrefix_split, wordRatio_append]
    apply (div_le_iff₀ (mul_pos (wordRatio_pos u) (wordRatio_pos w))).2
    calc
      _ ≤ 3 * (v (N+n) : ℝ) := le
      _ ≤ 3 * (wordRatio w * v N * Real.exp 1) := by gcongr
      _ ≤ 3 * (wordRatio w * ((v N : ℝ) + 2) * Real.exp 1) := by
        gcongr
        · exact (wordRatio_pos w).le
        · linarith
      _ = B * (wordRatio u * wordRatio w) := by
        change _ = (3 * Real.exp 1 * (((v N : ℝ) + 2) / wordRatio u)) * _
        field_simp [(wordRatio_pos u).ne']
  have bdd : BddAbove (Set.range H) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : N ≤ n
    · simpa only [Nat.add_sub_of_le hn] using tail (n-N)
    · exact (mono (le_of_not_ge hn)).trans (by simpa only [Nat.add_zero] using tail 0)
  refine ⟨⨆ i, H i, ?_, tendsto_atTop_ciSup mono bdd⟩
  exact bpos.trans_le (le_ciSup bdd N)

open Filter in
/-- 标签最终周期时，归一化高度趋于正无穷。 -/
theorem oddLabelScaledHeight_tendsto_atTop {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i))
    (per : ∃ a p, 0 < p ∧ ∀ i ≥ a, label (i+p) = label i) :
    Tendsto (oddLabelScaledHeight v label) atTop atTop := by
  refine tendsto_atTop.mpr fun b ↦ ?_
  let C := max b 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
  have small := (odd_label_prefix_gain_tends_zero h per).eventually_lt_const (inv_pos.mpr hC)
  filter_upwards [small] with n hn
  let w := oddLabelPrefix label n
  have hp := wordRatio_pos w
  change wordRatio w < C⁻¹ at hn
  have prod : C * wordRatio w ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hn.le hC.le
    rwa [mul_inv_cancel₀ hC.ne'] at this
  have one : (1 : ℝ) ≤ (v n : ℝ) + 2 := by
    have hv : (0 : ℝ) ≤ v n := by positivity
    linarith
  exact (le_max_left b 1).trans ((le_div_iff₀ hp).mpr (prod.trans one))

open Filter in
/-- 有限正极限恰好刻画实际轨道的标签非最终周期分支。 -/
theorem oddLabelScaledHeight_tendsto_iff {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i)) :
    (∃ L > 0, Tendsto (oddLabelScaledHeight v label) atTop (nhds L)) ↔
      ¬ ∃ a p, 0 < p ∧ ∀ i ≥ a, label (i+p) = label i := by
  refine ⟨?_, oddLabelScaledHeight_tendsto h⟩
  rintro ⟨L, _, lim⟩ per
  exact not_tendsto_atTop_of_tendsto_nhds lim (oddLabelScaledHeight_tendsto_atTop h per)

/-- 每走一条边，归一化高度增加新前缀净倍率的倒数。 -/
theorem oddLabelScaledHeight_succ {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i)) (n : ℕ) :
    oddLabelScaledHeight v label (n+1) = oddLabelScaledHeight v label n +
      (oddWordDen (oddLabelPrefix label (n+1)) : ℝ) / oddWordGain (oddLabelPrefix label (n+1)) := by
  rw [oddLabelScaledHeight_add h n 1, oddLabelPrefix_split label n 1]
  let u := oddLabelPrefix label n
  let w := oddLabelPrefix (fun i ↦ label (n+i)) 1
  change _ + (oddWordOffset w : ℝ) / (oddWordGain w * wordRatio u) = _
  have hw : w = [label n] := by simp [w, oddLabelPrefix, List.ofFn_succ]
  have eq : oddWordOffset w = oddWordDen w := by
    rw [hw]
    simp [oddWordOffset, oddWordDen, oddWordGain, oddLabelWordClock]
  have d : (oddWordDen u : ℝ) ≠ 0 := by unfold oddWordDen; positivity
  rw [eq, oddWordGain_append, oddWordDen_append]
  push_cast
  unfold wordRatio
  field_simp [d]
  ring

/-- 归一化高度等于平移后的初值加上所有已走前缀的倒净倍率之和。 -/
theorem oddLabelScaledHeight_eq_sum {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i)) (n : ℕ) :
    oddLabelScaledHeight v label n = (v 0 : ℝ) + 2 +
      ∑ i ∈ Finset.range n,
        (oddWordDen (oddLabelPrefix label (i+1)) : ℝ) / oddWordGain (oddLabelPrefix label (i+1)) := by
  induction n with
  | zero => simp [oddLabelScaledHeight, oddLabelPrefix, oddWordGain, oddWordDen, oddLabelWordClock]
  | succ n ih => rw [oddLabelScaledHeight_succ h n, ih, Finset.sum_range_succ, add_assoc]

open Filter in
/-- 真实轨道的标签不最终周期，当且仅当所有非空前缀的倒净倍率可求和。 -/
theorem oddLabel_invGain_summable_iff {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i)) :
    Summable (fun i ↦ (oddWordDen (oddLabelPrefix label (i+1)) : ℝ) /
      oddWordGain (oddLabelPrefix label (i+1))) ↔
      ¬ ∃ a p, 0 < p ∧ ∀ i ≥ a, label (i+p) = label i := by
  let f : ℕ → ℝ := fun i ↦ (oddWordDen (oddLabelPrefix label (i+1)) : ℝ) /
      oddWordGain (oddLabelPrefix label (i+1))
  have nn (i : ℕ) : 0 ≤ f i := by dsimp [f]; positivity
  let c : ℝ := v 0 + 2
  have eq (n : ℕ) : oddLabelScaledHeight v label n = c + ∑ i ∈ Finset.range n, f i :=
    oddLabelScaledHeight_eq_sum h n
  constructor
  · intro s per
    have hs := (hasSum_iff_tendsto_nat_of_nonneg nn _).mp s.hasSum
    have lim : Tendsto (oddLabelScaledHeight v label) atTop (nhds (c + ∑' i, f i)) := by
      rw [show oddLabelScaledHeight v label = (fun n ↦ c + ∑ i ∈ Finset.range n, f i) from
        funext eq]
      exact hs.const_add c
    exact not_tendsto_atTop_of_tendsto_nhds lim (oddLabelScaledHeight_tendsto_atTop h per)
  · intro ap
    obtain ⟨L, _, lim⟩ := oddLabelScaledHeight_tendsto h ap
    have eq' (n : ℕ) : oddLabelScaledHeight v label n - c = ∑ i ∈ Finset.range n, f i := by
      rw [eq]; ring
    have hs : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, f i) atTop (nhds (L-c)) := by
      simpa only [eq'] using lim.sub_const c
    exact ((hasSum_iff_tendsto_nat_of_nonneg nn _).mpr hs).summable

private theorem constTwoPrefix (n : ℕ) :
    oddLabelPrefix (fun _ ↦ 2) n = List.replicate n 2 := by
  simp [oddLabelPrefix]

/-- 恒二标签的每个有限前缀可实现且倒净倍率可求和，但整条标签流不可实现。 -/
theorem constant_two_invGain_summable_not_realized :
    (∀ n, ∃ x, 0 < x ∧ x % 2 = 0 ∧ HasOddLabelWord (oddLabelPrefix (fun _ ↦ 2) n) x) ∧
    Summable (fun i ↦ (oddWordDen (oddLabelPrefix (fun _ ↦ 2) (i+1)) : ℝ) /
      oddWordGain (oddLabelPrefix (fun _ ↦ 2) (i+1))) ∧
    ¬ ∃ v : ℕ → ℕ, ∀ i, NextWithOddCount (v i) (v (i+1)) 2 := by
  refine ⟨fun n ↦ exists_hasOddLabelWord _, ?_, ?_⟩
  · have eq (n : ℕ) : (oddWordDen (oddLabelPrefix (fun _ ↦ 2) n) : ℝ) /
        oddWordGain (oddLabelPrefix (fun _ ↦ 2) n) = (8/9 : ℝ)^n := by
      rw [constTwoPrefix]
      simp [oddWordDen, oddWordGain, oddLabelWordClock, List.sum_replicate, pow_mul,
        Nat.mul_comm n, div_pow]
    simp only [eq, pow_succ]
    exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 8/9) (by norm_num)).mul_right _
  · rintro ⟨v, h⟩
    have hp := (eventually_periodic_odd_labels_iff v (fun _ ↦ 2) h 0 1).mp (by simp) 0 le_rfl
    have he := (nextWithOddCount_iff_affine.mp (h 0))
    rw [hp] at he
    norm_num at he
    omega

private theorem replicate_two_witness (n t : ℕ) (ht : 0 < t) :
    HasOddLabelWord (List.replicate n 2) (2 * 8^n * t - 10) := by
  induction n generalizing t with
  | zero => trivial
  | succ n ih =>
    let A := 8^n * t
    have hA : 0 < A := by dsimp [A]; positivity
    have ex : 2 * 8^(n+1) * t = 16*A := by dsimp [A]; rw [pow_succ]; ring
    have ey : 2 * 8^n * (9*t) = 18*A := by dsimp [A]; ring
    have edge : NextWithOddCount (16*A-10) (18*A-10) 2 := by
      apply nextWithOddCount_iff_affine.mpr
      norm_num
      omega
    rw [List.replicate_succ, ex]
    exact ⟨18*A-10, edge, ey ▸ ih (9*t) (by omega)⟩

/-- 恒二标签的非空前缀，其最小正偶起点恰是对应余类的正代表。 -/
theorem constant_two_least_start (n : ℕ) :
    leastOddPrefixStart (fun _ ↦ 2) (n+1) = 2*8^(n+1)-10 := by
  let w := oddLabelPrefix (fun _ ↦ 2) (n+1)
  let M := 2^(oddLabelWordClock w+1)
  let x := 2*8^(n+1)-10
  have em : M = 2*8^(n+1) := by
    have hc : oddLabelWordClock w = 3 * (n+1) := by
      simp [w, constTwoPrefix, oddLabelWordClock, List.sum_replicate, Nat.mul_comm]
    rw [show M = 2^(oddLabelWordClock w+1) from rfl, hc, pow_succ', pow_mul]
    rfl
  have powpos : 0 < 8^n := by positivity
  have ex : x = 16 * 8^n - 10 := by dsimp [x]; rw [pow_succ]; ring_nf
  have hx : 0 < x := by rw [ex]; omega
  have xe : x % 2 = 0 := by rw [ex]; omega
  have ltM : x < M := by rw [em]; dsimp [x]; rw [pow_succ]; omega
  have wit : HasOddLabelWord w x := by
    simpa [w, constTwoPrefix, x] using replicate_two_witness (n+1) 1 (by decide)
  let z := leastOddPrefixStart (fun _ ↦ 2) (n+1)
  classical
  change Nat.find _ = x
  apply le_antisymm (Nat.find_min' _ ⟨hx, xe, wit⟩)
  have hz : 0 < z ∧ z % 2 = 0 ∧ HasOddLabelWord w z := by
    unfold z leastOddPrefixStart
    exact Nat.find_spec (show ∃ x, 0 < x ∧ x % 2 = 0 ∧ HasOddLabelWord w x from
      exists_hasOddLabelWord w)
  change x ≤ z
  have mod := (hasOddLabelWord_iff_modEq w xe hz.2.1 hz.1 wit).mp hz.2.2
  change x % M = z % M at mod
  rw [Nat.mod_eq_of_lt ltM] at mod
  exact mod.trans_le (Nat.mod_le _ _)

/-- 标签字的拼接对应图中路径在同一中间顶点的拼接。 -/
theorem graftedWordSteps_append_iff (u w : List ℕ) (p q : GraftedVertex) :
    GraftedWordSteps (u ++ w) p q ↔
      ∃ r, GraftedWordSteps u p r ∧ GraftedWordSteps w r q := by
  induction u generalizing p with
  | nil =>
    exact ⟨fun h ↦ ⟨p, rfl, h⟩, fun ⟨_, rfl, h⟩ ↦ h⟩
  | cons k u ih =>
    constructor
    · rintro ⟨s, edge, tag, tail⟩
      obtain ⟨r, first, last⟩ := (ih s).mp tail
      exact ⟨r, ⟨s, edge, tag, first⟩, last⟩
    · rintro ⟨r, ⟨s, edge, tag, first⟩, last⟩
      exact ⟨s, edge, tag, (ih s).mpr ⟨r, first, last⟩⟩

/-- 整条标签流在根对与外射线图中可走，当且仅当提升数位最终全为零。 -/
theorem graftedInfiniteLabels_iff_zero_carries (label : ℕ → ℕ) :
    (∃ p : ℕ → GraftedVertex, ∀ i, GraftedWordSteps [label i] (p i) (p (i+1))) ↔
      ∃ N, ∀ n ≥ N, oddPrefixCarry label n = 0 := by
  rw [← infinite_odd_labels_iff_eventually_zero_carries]
  constructor
  · rintro ⟨p, h⟩
    refine ⟨fun i ↦ (graftedDecode (p i)).val, fun i ↦ ?_⟩
    obtain ⟨z, edge, rfl, _⟩ := (graftedWordSteps_iff_oddWordPath _ _ _).mp (h i)
    exact edge
  · rintro ⟨v, h⟩
    let p (i : ℕ) : GraftedVertex := graftedDecode.symm ⟨v i, (h i).1, (h i).2.1⟩
    refine ⟨p, fun i ↦ (graftedWordSteps_iff_oddWordPath _ _ _).mpr ?_⟩
    simpa only [p, Equiv.apply_symm_apply] using
      (show OddWordPath [label i] (v i) (v (i+1)) from ⟨_, h i, rfl, (h i).2.2.1⟩)

/-- 考拉兹猜想等价于：每条提升数位最终为零的标签流，标签最终全为一。 -/
theorem collatz_iff_zero_carries_eventually_one :
    (∀ x : ℕ, 0 < x → ∃ t, citer t x = 1) ↔
      ∀ label : ℕ → ℕ, (∃ N, ∀ n ≥ N, oddPrefixCarry label n = 0) →
        ∃ a, ∀ i ≥ a, label i = 1 := by
  rw [collatz_iff_realized_odd_labels_eventually_one]
  constructor
  · intro hc label z
    obtain ⟨v, h⟩ := (infinite_odd_labels_iff_eventually_zero_carries label).mpr z
    exact hc v label h
  · intro hc v label h
    exact hc label ((infinite_odd_labels_iff_eventually_zero_carries label).mp ⟨v, h⟩)

private noncomputable def diagonalOrbit (n : ℕ) : ℕ → ℕ :=
  Classical.choose (chain_from (x := 2*(n+1)) (by omega) (by omega))

private theorem diagonalOrbit_spec (n : ℕ) :
    diagonalOrbit n 0 = 2*(n+1) ∧ ∀ i, Next (diagonalOrbit n i) (diagonalOrbit n (i+1)) :=
  Classical.choose_spec (chain_from (x := 2*(n+1)) (by omega) (by omega))

private noncomputable def diagonalLabel : ℕ → ℕ
  | 0 => (diagonalOrbit 0 0 / 2 + 1).factorization 2 + 2
  | n+1 => max (diagonalLabel n) ((diagonalOrbit (n+1) (n+1) / 2 + 1).factorization 2) + 1

private theorem invGain_summable_of_two_le (label : ℕ → ℕ) (ge : ∀ i, 2 ≤ label i) :
    Summable (fun i ↦ (oddWordDen (oddLabelPrefix label (i+1)) : ℝ) /
      oddWordGain (oddLabelPrefix label (i+1))) := by
  have singleton (k : ℕ) (hk : 2 ≤ k) :
      (oddWordDen [k] : ℝ) / oddWordGain [k] ≤ 8/9 := by
    simp only [oddWordDen, oddWordGain, oddLabelWordClock, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, Nat.cast_pow, Nat.cast_ofNat]
    rw [pow_succ, mul_comm ((2 : ℝ)^k) 2, mul_div_assoc, ← div_pow]
    have le := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2/3)
      (by norm_num : (2/3 : ℝ) ≤ 1) hk
    norm_num at le ⊢
    linarith
  let R (n : ℕ) : ℝ := (oddWordDen (oddLabelPrefix label n) : ℝ) /
    oddWordGain (oddLabelPrefix label n)
  have bound (n : ℕ) : R n ≤ (8/9 : ℝ)^n := by
    induction n with
    | zero => simp [R, oddLabelPrefix, oddWordDen, oddWordGain, oddLabelWordClock]
    | succ n ih =>
      have sp : oddLabelPrefix label (n+1) =
          oddLabelPrefix label n ++ [label n] := by
        unfold oddLabelPrefix
        rw [List.ofFn_add]
        simp [List.ofFn_succ]
      simp only [R, sp, oddWordDen_append, oddWordGain_append, Nat.cast_mul]
      rw [mul_div_mul_comm]
      rw [pow_succ]
      exact mul_le_mul ih (singleton _ (ge n)) (by positivity) (by positivity)
  have sg := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 8/9) (by norm_num)
  exact sg.of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦
    (bound (i+1)).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _))

/-- 即使标签严格递增且倒净倍率可求和，所有有限前缀仍可能没有共同正偶起点。 -/
theorem exists_aperiodic_unrealizable_summable_labels :
    ∃ label : ℕ → ℕ, StrictMono label ∧
      (∀ n, ∃ x, 0 < x ∧ x % 2 = 0 ∧ HasOddLabelWord (oddLabelPrefix label n) x) ∧
      Summable (fun i ↦ (oddWordDen (oddLabelPrefix label (i+1)) : ℝ) /
        oddWordGain (oddLabelPrefix label (i+1))) ∧
      ¬ ∃ v : ℕ → ℕ, ∀ i, NextWithOddCount (v i) (v (i+1)) (label i) := by
  have mono : StrictMono diagonalLabel := strictMono_nat_of_lt_succ fun i ↦ by
    rw [diagonalLabel]
    exact lt_of_le_of_lt (le_max_left _ _) (Nat.lt_succ_self _)
  have different (i : ℕ) : (diagonalOrbit i i / 2 + 1).factorization 2 < diagonalLabel i := by
    cases i with
    | zero => rw [diagonalLabel]; omega
    | succ i =>
      rw [diagonalLabel]
      exact lt_of_le_of_lt (le_max_right _ _) (Nat.lt_succ_self _)
  have ge (i : ℕ) : 2 ≤ diagonalLabel i := by
    have h₀ : 2 ≤ diagonalLabel 0 := by rw [diagonalLabel]; omega
    exact h₀.trans (mono.monotone (Nat.zero_le _))
  refine ⟨diagonalLabel, mono, fun n ↦ exists_hasOddLabelWord _, ?_, ?_⟩
  · exact invGain_summable_of_two_le _ ge
  · rintro ⟨v, step⟩
    have hp := (step 0).1
    have he := (step 0).2.1
    let n := v 0 / 2 - 1
    have hs : v 0 = diagonalOrbit n 0 := by
      rw [(diagonalOrbit_spec n).1]
      dsimp [n]
      omega
    have eq (i : ℕ) : v i = diagonalOrbit n i := by
      induction i with
      | zero => exact hs
      | succ i ih =>
        exact next_unique (ih ▸ next_iff_exists_odd_count.mpr ⟨diagonalLabel i, step i⟩)
          ((diagonalOrbit_spec n).2 i)
    have bad := nextWithOddCount_eq_factorization (step n)
    rw [eq n] at bad
    exact (ne_of_gt (different n)) bad

private noncomputable def boundedDiagonalLabel (i : ℕ) : ℕ := by
  classical
  exact if i % 2 = 0 then
    if (diagonalOrbit (i/2) i / 2 + 1).factorization 2 = 2 then 3 else 2
  else if ∃ m : ℕ, i/2 = m*m then 3 else 2

/-- 二字母表已足以分离非周期、级数收敛与正偶实现。 -/
theorem exists_binary_aperiodic_unrealizable_labels :
    ∃ label : ℕ → ℕ, (∀ i, label i = 2 ∨ label i = 3) ∧
      (¬ ∃ a p, 0 < p ∧ ∀ i ≥ a, label (i+p) = label i) ∧
      (∀ n, ∃ x, 0 < x ∧ x % 2 = 0 ∧ HasOddLabelWord (oddLabelPrefix label n) x) ∧
      Summable (fun i ↦ (oddWordDen (oddLabelPrefix label (i+1)) : ℝ) /
        oddWordGain (oddLabelPrefix label (i+1))) ∧
      ¬ ∃ v : ℕ → ℕ, ∀ i, NextWithOddCount (v i) (v (i+1)) (label i) := by
  classical
  have alphabet (i : ℕ) : boundedDiagonalLabel i = 2 ∨ boundedDiagonalLabel i = 3 := by
    unfold boundedDiagonalLabel
    split <;> split <;> simp
  refine ⟨boundedDiagonalLabel, alphabet, ?_, fun n ↦ exists_hasOddLabelWord _,
    invGain_summable_of_two_le _ (fun i ↦ by rcases alphabet i with h | h <;> omega), ?_⟩
  · rintro ⟨a, p, hp, per⟩
    let m := a + p + 1
    let i := 2*(m*m)+1
    have mle : a ≤ m := by dsimp [m]; omega
    have mpos : 1 ≤ m := by dsimp [m]; omega
    have m2 : m ≤ m*m := by simpa using Nat.mul_le_mul_left m mpos
    have ai : a ≤ i := by dsimp [i]; omega
    have per2 : boundedDiagonalLabel (i+2*p) = boundedDiagonalLabel i := by
      rw [show i+2*p = (i+p)+p by omega, per _ (by omega), per _ ai]
    have left : boundedDiagonalLabel i = 3 := by
      unfold boundedDiagonalLabel
      rw [ite_eq_right (show i % 2 ≠ 0 by dsimp [i]; omega), ite_eq_left]
      exact ⟨m, by dsimp [i]; omega⟩
    have right : boundedDiagonalLabel (i+2*p) = 2 := by
      unfold boundedDiagonalLabel
      rw [ite_eq_right (show (i+2*p) % 2 ≠ 0 by dsimp [i]; omega), ite_eq_right]
      rintro ⟨s, hs⟩
      have es : m*m+p = s*s := by dsimp [i] at hs; omega
      by_cases sm : s ≤ m
      · have le := Nat.mul_self_le_mul_self sm
        omega
      · have le := Nat.mul_self_le_mul_self (show m+1 ≤ s by omega)
        have gap : m*m+p < (m+1)*(m+1) := by
          have pm : p < m := by dsimp [m]; omega
          nlinarith
        omega
    omega
  · rintro ⟨v, step⟩
    have hp := (step 0).1
    have he := (step 0).2.1
    let n := v 0 / 2 - 1
    have hs : v 0 = diagonalOrbit n 0 := by
      rw [(diagonalOrbit_spec n).1]
      dsimp [n]
      omega
    have eq (i : ℕ) : v i = diagonalOrbit n i := by
      induction i with
      | zero => exact hs
      | succ i ih =>
        exact next_unique (ih ▸ next_iff_exists_odd_count.mpr ⟨boundedDiagonalLabel i, step i⟩)
          ((diagonalOrbit_spec n).2 i)
    have bad := nextWithOddCount_eq_factorization (step (2*n))
    rw [eq (2*n)] at bad
    unfold boundedDiagonalLabel at bad
    rw [ite_eq_left (by omega), show 2*n/2 = n by omega] at bad
    split at bad <;> omega

private theorem wordPath_agrees_with_orbit {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i)) (a : ℕ) {w : List ℕ} {y : ℕ}
    (hw : OddWordPath w (v a) y) :
    y = v (a+w.length) ∧ w = oddLabelPrefix (fun i ↦ label (a+i)) w.length := by
  induction w generalizing a with
  | nil => exact ⟨by simpa using hw.1.symm, rfl⟩
  | cons k w ih =>
    obtain ⟨z, edge, tail⟩ := hw
    have hz : z = v (a+1) := next_unique (next_iff_exists_odd_count.mpr ⟨_, edge⟩)
      (next_iff_exists_odd_count.mpr ⟨_, h a⟩)
    have hk : k = label a := (nextWithOddCount_eq_factorization edge).trans
      (nextWithOddCount_eq_factorization (h a)).symm
    subst z
    obtain ⟨ey, ew⟩ := ih (a+1) tail
    refine ⟨ey.trans (congrArg v (by simp only [List.length_cons]; omega)), ?_⟩
    rw [show (k::w).length = 1+w.length by simp; omega]
    rw [oddLabelPrefix_split]
    have head : oddLabelPrefix (fun i ↦ label (a+i)) 1 = [label a] := by
      simp [oddLabelPrefix, List.ofFn_succ]
    rw [head, List.singleton_append, hk]
    congr 1
    simpa only [Nat.add_assoc] using ew

/-- 对给定尾周期，整条标签流存在实现，当且仅当有限前段能接上该周期的闭路。 -/
theorem periodic_labels_realized_iff_stem_cycle (label : ℕ → ℕ) {a p : ℕ}
    (hp : 0 < p) (per : ∀ i ≥ a, label (i+p) = label i) (x : ℕ)
    (xp : 0 < x) (xe : x % 2 = 0) :
    let u := oddLabelPrefix label a
    let w := oddLabelPrefix (fun j ↦ label (a+j)) p
    (∃ v : ℕ → ℕ, v 0 = x ∧ ∀ i, NextWithOddCount (v i) (v (i+1)) (label i)) ↔
      ∃ y, OddWordPath u x y ∧ oddWordCycleStart w = some y := by
  let u := oddLabelPrefix label a
  let w := oddLabelPrefix (fun j ↦ label (a+j)) p
  constructor
  · rintro ⟨v, rfl, h⟩
    have state := (eventually_periodic_odd_labels_iff v label h a p).mp per
    have stem : OddWordPath u (v 0) (v a) := by
      simpa only [u, Nat.zero_add] using oddLabelPrefix_window h 0 a
    have closed : OddWordPath w (v a) (v a) := state a le_rfl ▸ oddLabelPrefix_window h a p
    have nonempty : w ≠ [] := by
      intro e
      have len := congrArg List.length e
      simp [w, oddLabelPrefix] at len
      omega
    exact ⟨v a, stem, (oddWordCycleStart_eq_some _ _).mpr
      ⟨nonempty, (h a).1, (h a).2.1, closed⟩⟩
  · rintro ⟨y, stem, cert⟩
    obtain ⟨v, start, next⟩ := chain_from xp xe
    let tag (i : ℕ) := ((v i)/2+1).factorization 2
    have h (i : ℕ) : NextWithOddCount (v i) (v (i+1)) (tag i) := by
      obtain ⟨k, edge⟩ := next_iff_exists_odd_count.mp (next i)
      have eq : k = tag i := nextWithOddCount_eq_factorization edge
      rwa [← eq]
    have first := wordPath_agrees_with_orbit h 0 (start.symm ▸ stem)
    have yu : y = v a := by simpa [u, oddLabelPrefix] using first.1
    have ut : u = oddLabelPrefix tag a := by simpa [u, oddLabelPrefix] using first.2
    have closed := ((oddWordCycleStart_eq_some _ _).mp cert).2.2.2
    rw [yu] at closed
    have last := wordPath_agrees_with_orbit h a closed
    have closes : v (a+p) = v a := by simpa [w, oddLabelPrefix] using last.1.symm
    have wt : w = oddLabelPrefix (fun j ↦ tag (a+j)) p := by
      simpa [w, oddLabelPrefix] using last.2
    have periodicState (i : ℕ) : v (a+i+p) = v (a+i) := by
      induction i with
      | zero => simpa using closes
      | succ i ih =>
        have e := next_unique (ih ▸ next (a+i+p)) (next (a+i))
        simpa only [show a+(i+1)+p = a+i+p+1 by omega, Nat.add_assoc] using e
    have periodicTag (i : ℕ) (hi : a ≤ i) : tag (i+p) = tag i := by
      have eq := periodicState (i-a)
      rw [Nat.add_sub_of_le hi] at eq
      simp only [tag, eq]
    have agree (n : ℕ) : tag n = label n := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        by_cases na : n < a
        · have eq := List.ofFn_inj.mp ut
          exact (congrFun eq (⟨n, na⟩ : Fin a)).symm
        · by_cases np : n < a+p
          · have eq := List.ofFn_inj.mp wt
            have same := (congrFun eq (⟨n-a, by omega⟩ : Fin p)).symm
            change tag (a+(n-a)) = label (a+(n-a)) at same
            rwa [Nat.add_sub_of_le (by omega)] at same
          · have index : n-p+p = n := by omega
            have ht := periodicTag (n-p) (by omega)
            have hl := per (n-p) (by omega)
            rw [index] at ht hl
            exact ht.trans ((ih (n-p) (by omega)).trans hl.symm)
    exact ⟨v, start, fun i ↦ agree i ▸ h i⟩

/-- 给定标签字与偶末点，直接反算唯一可能的正偶起点。 -/
def oddWordSource (w : List ℕ) (y : ℕ) : Option ℕ :=
  let a := oddWordGain w
  let d := oddWordDen w * (y+2)
  let c := oddWordOffset w
  let q := (d-c)/a
  if y % 2 = 0 ∧ c ≤ d ∧ (d-c) % a = 0 ∧ 2 < q ∧ q % 2 = 0 then some (q-2)
  else none

/-- 反算成功恰好认证该字的正偶起点与末点。 -/
theorem oddWordSource_eq_some (w : List ℕ) (x y : ℕ) :
    oddWordSource w y = some x ↔ 0 < x ∧ x % 2 = 0 ∧ OddWordPath w x y := by
  have ap : 0 < oddWordGain w := by unfold oddWordGain; positivity
  constructor
  · intro h
    unfold oddWordSource at h
    dsimp only at h
    split at h
    next ok =>
      obtain ⟨ye, hc, hm, hq, qe⟩ := ok
      have hx := Option.some.inj h
      have xp : 0 < x := by omega
      have xe : x % 2 = 0 := by omega
      have div := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)
      rw [mul_comm] at div
      have eq : x+2 = (oddWordDen w * (y+2)-oddWordOffset w)/oddWordGain w := by omega
      refine ⟨xp, xe, (oddWordPath_iff_affine w xp xe ye).mpr ?_⟩
      rw [eq, div, Nat.sub_add_cancel hc]
    next => contradiction
  · rintro ⟨xp, xe, path⟩
    have ye : y % 2 = 0 := by
      clear ap xp xe
      induction w generalizing x with
      | nil => exact path.2
      | cons k w ih => obtain ⟨z, _, tail⟩ := path; exact ih z tail
    have affine := (oddWordPath_iff_affine w xp xe ye).mp path
    have diff : oddWordDen w * (y+2)-oddWordOffset w = oddWordGain w * (x+2) := by omega
    have quotient := Nat.mul_div_cancel_left (x+2) ap
    unfold oddWordSource
    dsimp only
    rw [diff, quotient]
    have hc : oddWordOffset w ≤ oddWordDen w * (y+2) := by omega
    have hm : oddWordGain w * (x+2) % oddWordGain w = 0 := by simp
    have hq : 2 < x+2 := by omega
    have qe : (x+2)%2 = 0 := by omega
    simp [ye, hc, hm, hq, qe]

/-- 已知周期长度和起点下标时，先求闭路，再反算完整标签流的起点。 -/
def periodicLabelStart (label : ℕ → ℕ) (a p : ℕ) : Option ℕ :=
  (oddWordCycleStart (oddLabelPrefix (fun j ↦ label (a+j)) p)).bind
    (oddWordSource (oddLabelPrefix label a))

/-- 不需要预给起始整数：有限计算返回 x 当且仅当它实现整个已知周期尾的标签流。 -/
theorem periodicLabelStart_eq_some (label : ℕ → ℕ) {a p : ℕ}
    (hp : 0 < p) (per : ∀ i ≥ a, label (i+p) = label i) (x : ℕ) :
    periodicLabelStart label a p = some x ↔
      ∃ v : ℕ → ℕ, v 0 = x ∧ ∀ i, NextWithOddCount (v i) (v (i+1)) (label i) := by
  change (oddWordCycleStart _).bind _ = some x ↔ _
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨y, cyc, src⟩
    obtain ⟨xp, xe, stem⟩ := (oddWordSource_eq_some _ x y).mp src
    exact (periodic_labels_realized_iff_stem_cycle label hp per x xp xe).mpr ⟨y, stem, cyc⟩
  · rintro ⟨v, e, h⟩
    have xp : 0 < x := e ▸ (h 0).1
    have xe : x % 2 = 0 := e ▸ (h 0).2.1
    obtain ⟨y, stem, cyc⟩ :=
      (periodic_labels_realized_iff_stem_cycle label hp per x xp xe).mp ⟨v, e, h⟩
    exact ⟨y, cyc, (oddWordSource_eq_some _ x y).mpr ⟨xp, xe, stem⟩⟩

example : periodicLabelStart (fun _ ↦ 1) 0 1 = some 2 := by decide
example : periodicLabelStart (fun _ ↦ 2) 0 1 = none := by decide
example : periodicLabelStart (fun i ↦ if i = 0 then 0 else 1) 1 1 = some 4 := by decide
example : periodicLabelStart (fun i ↦ if i = 0 then 2 else 1) 1 1 = none := by decide

/-- 从末点反算时，必须先反算后段，再反算前段。 -/
theorem oddWordSource_append (u w : List ℕ) (z : ℕ) :
    oddWordSource (u ++ w) z = (oddWordSource w z).bind (oddWordSource u) := by
  apply Option.ext
  intro x
  rw [Option.bind_eq_some_iff, oddWordSource_eq_some]
  constructor
  · rintro ⟨xp, xe, path⟩
    obtain ⟨y, first, last⟩ := (oddWordPath_append_iff u w xe).mp path
    have yp : 0 < y := by
      have le := nextN_source_le (oddWordPath_nextN first)
      by_contra! h
      have : y = 0 := by omega
      simp [this] at le
      omega
    have ye : y % 2 = 0 := by
      cases w with
      | nil => exact last.1 ▸ last.2
      | cons k w => obtain ⟨_, edge, _⟩ := last; exact edge.2.1
    exact ⟨y, (oddWordSource_eq_some w y z).mpr ⟨yp, ye, last⟩,
      (oddWordSource_eq_some u x y).mpr ⟨xp, xe, first⟩⟩
  · rintro ⟨y, last, first⟩
    obtain ⟨xp, xe, first⟩ := (oddWordSource_eq_some u x y).mp first
    exact ⟨xp, xe, (oddWordPath_append_iff u w xe).mpr
      ⟨y, first, (oddWordSource_eq_some w y z).mp last |>.2.2⟩⟩

/-- 两组确实成立的尾周期参数给出相同的反算结果。 -/
theorem periodicLabelStart_independent (label : ℕ → ℕ) {a b p q : ℕ}
    (hp : 0 < p) (hq : 0 < q)
    (per₁ : ∀ i ≥ a, label (i+p) = label i)
    (per₂ : ∀ i ≥ b, label (i+q) = label i) :
    periodicLabelStart label a p = periodicLabelStart label b q := by
  apply Option.ext
  intro x
  rw [periodicLabelStart_eq_some label hp per₁, periodicLabelStart_eq_some label hq per₂]

example : oddWordSource ([0] ++ [0]) 2 = some 8 := by decide
example : (oddWordSource [0] 2).bind (oddWordSource [0]) = some 8 := by decide
example : oddWordSource [0] 1 = none := by decide
example : periodicLabelStart (fun i ↦ if i = 0 then 0 else 1) 2 3 = some 4 := by decide

/-- 任一正偶折半轨道最终进入模三非零域，之后不再离开。 -/
theorem folded_orbit_eventually_unit {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i)) :
    ∃ a, ∀ i ≥ a, v i % 3 ≠ 0 := by
  have enter (n : ℕ) : ∀ i, v i = n → ∃ j ≥ i, v j % 3 ≠ 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i e
      by_cases unit : v i % 3 ≠ 0
      · exact ⟨i, le_rfl, unit⟩
      · have edge := h i
        rcases hk : label i with _ | k
        · rw [hk] at edge
          have a := (nextWithOddCount_iff_affine.mp edge).2.2.2
          simp at a
          exact (ih (v (i+1)) (by have := edge.1; omega) (i+1) rfl).imp
            (fun _ z ↦ ⟨(Nat.le_succ i).trans z.1, z.2⟩)
        · rw [hk] at edge
          have lastOdd := edge.2.2.2.2 k (by omega)
          have a := edge.2.2.2.1
          rw [TcIter_succ] at a
          have oddStep : Tc (TcIter k (Tc (v i))) = (3 * TcIter k (Tc (v i)) + 1) / 2 := by
            rw [Tc, ite_eq_right (by omega)]
          rw [oddStep] at a
          exact ⟨i+1, by omega, by omega⟩
  obtain ⟨a, _, unit⟩ := enter (v 0) 0 rfl
  have stay (j : ℕ) : v (a+j) % 3 ≠ 0 := by
    induction j with
    | zero => simpa using unit
    | succ j ih =>
      simpa [Nat.add_assoc] using next_unit (next_iff_exists_odd_count.mpr ⟨_, h (a+j)⟩) ih
  exact ⟨a, fun i hi ↦ by simpa [Nat.add_sub_of_le hi] using stay (i-a)⟩

/-- 不要求起点模三非零：相邻根对逃离每个有界方框，恰好等价于标签没有周期尾。 -/
theorem root_pair_escape_iff_aperiodic_labels {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i)) :
    (∀ B, ∃ N, ∀ i ≥ N, B < max (root (v i)) (root (v (i+1)))) ↔
      ¬ ∃ a p, 0 < p ∧ ∀ i ≥ a, label (i+p) = label i := by
  obtain ⟨u, stays⟩ := folded_orbit_eventually_unit h
  let vs (i : ℕ) := v (u+i)
  let ls (i : ℕ) := label (u+i)
  have hs (i : ℕ) : NextWithOddCount (vs i) (vs (i+1)) (ls i) := by
    simpa only [vs, ls, ← Nat.add_assoc] using h (u+i)
  have unit : vs 0 % 3 ≠ 0 := by simpa [vs] using stays u le_rfl
  constructor
  · intro escape
    rintro ⟨a, p, hp, per⟩
    have per' : ∃ b q, 0 < q ∧ ∀ i ≥ b, ls (i+q) = ls i :=
      ⟨a, p, hp, fun i hi ↦ by
        simpa only [ls, Nat.add_assoc] using per (u+i) (by omega)⟩
    obtain ⟨B, bounded⟩ := (root_bounded_iff_odd_labels_periodic hs unit).mpr per'
    obtain ⟨N, large⟩ := escape B
    have lt := large (u+N) (by omega)
    exact not_lt_of_ge (max_le (bounded N) (bounded (N+1)))
      (by simpa only [vs, Nat.add_assoc] using lt)
  · intro ap
    have ap' : ¬ ∃ a p, 0 < p ∧ ∀ i ≥ a, ls (i+p) = ls i := by
      rintro ⟨a, p, hp, per⟩
      refine ap ⟨u+a, p, hp, fun i hi ↦ ?_⟩
      simpa only [ls, ← Nat.add_assoc, Nat.add_sub_of_le (show u ≤ i by omega)] using
        per (i-u) (by omega)
    intro B
    obtain ⟨N, large⟩ := root_pairs_escape_of_aperiodic_odd_labels hs unit ap' B
    refine ⟨u+N, fun i hi ↦ ?_⟩
    simpa only [vs, ← Nat.add_assoc, Nat.add_sub_of_le (show u ≤ i by omega)] using
      large (i-u) (by omega)
/-- 任一起点避开 1，恰好是进入至少七边的非平凡周期，或根对逃离一切有界框。 -/
theorem avoids_one_iff_six_excluded_or_root_escape {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i)) :
    (¬ ∃ t, citer t (v 0) = 1) ↔
      (∃ a p, 6 < p ∧ v a ≠ 2 ∧ ∀ i ≥ a, label (i+p) = label i) ∨
        (∀ B, ∃ N, ∀ i ≥ N, B < max (root (v i)) (root (v (i+1)))) := by
  constructor
  · intro miss
    by_cases per : ∃ a p, 0 < p ∧ ∀ i ≥ a, label (i+p) = label i
    · obtain ⟨a, p, pos, period⟩ := per
      have ne : v a ≠ 2 := fun eq ↦ miss ((odd_labels_eventually_one_iff_hits_one h).mp
        ⟨a, (odd_labels_one_from_iff_vertex_two h a).mpr eq⟩)
      have state := (eventually_periodic_odd_labels_iff v label h a p).mp period
      have path : NextN p (v a) (v (a+p)) := by
        simpa [oddLabelPrefix] using oddWordPath_nextN (oddLabelPrefix_window h a p)
      rw [state a le_rfl] at path
      let q := graftedDecode.symm ⟨v a, (h a).1, (h a).2.1⟩
      have dec : (graftedDecode q).val = v a := by simp [q]
      have closed : GraftedSteps p q q :=
        (graftedDecode_nextN p q q).mp (by simpa only [dec] using path)
      have long : 6 < p := by
        by_contra! short
        exact ne (dec.symm.trans (graftedSteps_closed_six_eq_two pos short closed))
      exact Or.inl ⟨a, p, long, ne, period⟩
    · exact Or.inr ((root_pair_escape_iff_aperiodic_labels h).mpr per)
  · intro obstruction hit
    obtain ⟨b, ones⟩ := (odd_labels_eventually_one_iff_hits_one h).mpr hit
    rcases obstruction with ⟨a, p, pos, ne, period⟩ | escape
    · have state := (eventually_periodic_odd_labels_iff v label h a p).mp period
      have repeatState (k : ℕ) : v (a+k*p) = v a := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.succ_mul, ← Nat.add_assoc, state (a+k*p) (by omega), ih]
      have hb : b ≤ a+b*p := (Nat.le_mul_of_pos_right b (by omega : 0 < p)).trans (by omega)
      have atTwo := (odd_labels_one_from_iff_vertex_two h (a+b*p)).mp
        (fun i hi ↦ ones i (hb.trans hi))
      exact ne ((repeatState b).symm.trans atTwo)
    · exact (root_pair_escape_iff_aperiodic_labels h).mp escape
        ⟨b, 1, by decide, fun i hi ↦ (ones (i+1) (by omega)).trans (ones i hi).symm⟩

example : NextWithOddCount 12 6 0 ∧ NextWithOddCount 6 8 2 := by
  exact ⟨nextWithOddCount_iff_affine.mpr (by decide),
    nextWithOddCount_iff_affine.mpr (by decide)⟩

/-- 相邻根对逃离每个有界方框，当且仅当原标准轨道最终高于每个界。 -/
theorem root_pair_escape_iff_standard_escape {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i)) :
    (∀ B, ∃ N, ∀ i ≥ N, B < max (root (v i)) (root (v (i+1)))) ↔
      ∀ B, ∃ T, ∀ t ≥ T, B < citer t (v 0) := by
  constructor
  · intro escape B
    have inj := standard_injective_of_aperiodic_odd_labels h
      ((root_pair_escape_iff_aperiodic_labels h).mp escape)
    have finite : {t | citer t (v 0) ∈ Set.Iic B}.Finite :=
      (Set.finite_Iic B).preimage inj.injOn
    obtain ⟨T, bound⟩ := finite.bddAbove
    exact ⟨T+1, fun t ht ↦ by
      by_contra! low
      have upper := bound low
      omega⟩
  · intro escape
    apply (root_pair_escape_iff_aperiodic_labels h).mpr
    rintro ⟨a, p, hp, per⟩
    have state := (eventually_periodic_odd_labels_iff v label h a p).mp per
    have rep (k : ℕ) : v (a+k*p) = v a := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul, ← Nat.add_assoc, state (a+k*p) (by omega), ih]
    obtain ⟨T, late⟩ := escape (v a)
    let i := a+T*p
    let w := oddLabelPrefix label i
    have path : OddWordPath w (v 0) (v i) := by
      simpa only [w, Nat.zero_add] using oddLabelPrefix_window h 0 i
    have eq := (oddWordPath_standard_counts path).1
    have it : T ≤ i := (Nat.le_mul_of_pos_right T hp).trans (by dsimp [i]; omega)
    have len : w.length = i := by simp [w, oddLabelPrefix]
    have ht : T ≤ w.length+2*w.sum := by omega
    have lt := late _ ht
    rw [eq, rep T] at lt
    omega
/-- 两类可能的反例也可以直接在标准时间中区分。 -/
theorem avoids_one_iff_long_period_or_standard_escape {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i)) :
    (¬ ∃ t, citer t (v 0) = 1) ↔
      (∃ a p, 6 < p ∧ v a ≠ 2 ∧ ∀ i ≥ a, label (i+p) = label i) ∨
        (∀ B, ∃ T, ∀ t ≥ T, B < citer t (v 0)) := by
  rw [← root_pair_escape_iff_standard_escape h]
  exact avoids_one_iff_six_excluded_or_root_escape h

/-- 考拉兹猜想等价于：根对射线图上每条可实现的无限标签流最终全为 1。 -/
theorem collatz_iff_grafted_infinite_labels_eventually_one :
    (∀ x : ℕ, 0 < x → ∃ t, citer t x = 1) ↔
      ∀ label : ℕ → ℕ,
        (∃ p : ℕ → GraftedVertex,
          ∀ i, GraftedWordSteps [label i] (p i) (p (i+1))) →
        ∃ a, ∀ i ≥ a, label i = 1 := by
  rw [collatz_iff_zero_carries_eventually_one]
  constructor
  · intro hc label realized
    exact hc label ((graftedInfiniteLabels_iff_zero_carries label).mp realized)
  · intro hc label carries
    obtain ⟨v, h⟩ := (infinite_odd_labels_iff_eventually_zero_carries label).mpr carries
    let p (i : ℕ) : GraftedVertex :=
      graftedDecode.symm ⟨v i, (h i).1, (h i).2.1⟩
    apply hc label
    refine ⟨p, fun i ↦ ?_⟩
    apply (graftedWordSteps_iff_oddWordPath _ _ _).mpr
    simpa only [p, Equiv.apply_symm_apply] using
      (show OddWordPath [label i] (v i) (v (i+1)) from
        ⟨_, h i, rfl, (h i).2.2.1⟩)

/-- 根对图的点态可达性与其无限可实现标签流的最终常标签性等价。 -/
theorem grafted_reaches_two_iff_infinite_labels_eventually_one :
    (∀ p : GraftedVertex, ∃ n, GraftedSteps n p graftedTwo) ↔
      ∀ label : ℕ → ℕ,
        (∃ p : ℕ → GraftedVertex,
          ∀ i, GraftedWordSteps [label i] (p i) (p (i+1))) →
        ∃ a, ∀ i ≥ a, label i = 1 := by
  rw [← collatz_iff_grafted_reaches_two,
    collatz_iff_grafted_infinite_labels_eventually_one]

theorem oddWordPath_two_iff_all_one (w : List ℕ) :
    OddWordPath w 2 2 ↔ ∀ k ∈ w, k = 1 := by
  have fixed : NextWithOddCount 2 2 1 := nextWithOddCount_iff_affine.mpr (by decide)
  have fixedNext : Next 2 2 := next_iff_exists_odd_count.mpr ⟨1, fixed⟩
  induction w with
  | nil => simp [OddWordPath]
  | cons k w ih =>
    constructor
    · rintro ⟨z, edge, tail⟩
      have z2 : z = 2 := next_unique
        (next_iff_exists_odd_count.mpr ⟨k, edge⟩) fixedNext
      have k1 : k = 1 := by
        rw [nextWithOddCount_eq_factorization edge]
        norm_num [Nat.factorization]
      subst z
      have all := ih.mp tail
      simp only [List.mem_cons, forall_eq_or_imp] at *
      exact ⟨k1, all⟩
    · intro all
      have k1 : k = 1 := all k (by simp)
      subst k
      exact ⟨2, fixed, ih.mpr (by simpa using all)⟩

/-- 可实现图流的周期尾若不超过六边，其整段标签只能全为 1。 -/
theorem periodic_grafted_tail_labels_all_one (label : ℕ → ℕ) {a p : ℕ}
    (realized : ∃ q : ℕ → GraftedVertex,
      ∀ i, GraftedWordSteps [label i] (q i) (q (i+1)))
    (hp : 0 < p) (hshort : p ≤ 6)
    (per : ∀ i ≥ a, label (i+p) = label i) :
    ∀ k ∈ oddLabelPrefix (fun j ↦ label (a+j)) p, k = 1 := by
  have carries := (graftedInfiniteLabels_iff_zero_carries label).mp realized
  obtain ⟨v, h⟩ := (infinite_odd_labels_iff_eventually_zero_carries label).mpr carries
  have xp : 0 < v 0 := (h 0).1
  have xe : v 0 % 2 = 0 := (h 0).2.1
  obtain ⟨y, _, cyc⟩ :=
    (periodic_labels_realized_iff_stem_cycle label hp per (v 0) xp xe).mp ⟨v, rfl, h⟩
  let word := oddLabelPrefix (fun j ↦ label (a+j)) p
  have shortWord : word.length ≤ 6 := by
    simp [word, oddLabelPrefix]
    omega
  have y2 : y = 2 := oddWordCycleStart_six_eq_two shortWord cyc
  have cyc' : oddWordCycleStart word = some 2 := by
    simpa [word, y2] using cyc
  have path := (oddWordCycleStart_eq_some word 2).mp cyc'
  exact (oddWordPath_two_iff_all_one word).mp path.2.2.2

/-- 根对逃逸恰是每个足够长真实前缀的净增益超过任意常数。 -/
theorem root_pair_escape_iff_prefix_gain_escapes {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i)) :
    (∀ B, ∃ N, ∀ i ≥ N, B < max (root (v i)) (root (v (i+1)))) ↔
      ∀ C : ℕ, ∃ N, ∀ n ≥ N,
        C * oddWordDen (oddLabelPrefix label n) < oddWordGain (oddLabelPrefix label n) := by
  rw [root_pair_escape_iff_aperiodic_labels h,
    odd_label_prefix_gain_escapes_iff h]

/-- 避开 1 恰是长闭路，或非周期标签前缀的净增益最终超过每个常数。 -/
theorem avoids_one_iff_long_period_or_prefix_gain_escapes {v label : ℕ → ℕ}
    (h : ∀ i, NextWithOddCount (v i) (v (i+1)) (label i)) :
    (¬ ∃ t, citer t (v 0) = 1) ↔
      (∃ a p, 6 < p ∧ v a ≠ 2 ∧ ∀ i ≥ a, label (i+p) = label i) ∨
        (∀ C : ℕ, ∃ N, ∀ n ≥ N,
          C * oddWordDen (oddLabelPrefix label n) < oddWordGain (oddLabelPrefix label n)) := by
  constructor
  · intro miss
    rcases (avoids_one_iff_long_period_or_standard_escape h).mp miss with long | escape
    · exact Or.inl long
    · exact Or.inr ((root_pair_escape_iff_prefix_gain_escapes h).mp
        ((root_pair_escape_iff_standard_escape h).mpr escape))
  · rintro (long | gain)
    · exact (avoids_one_iff_long_period_or_standard_escape h).mpr (Or.inl long)
    · exact (avoids_one_iff_long_period_or_standard_escape h).mpr (Or.inr
        ((root_pair_escape_iff_standard_escape h).mp
          ((root_pair_escape_iff_prefix_gain_escapes h).mpr gain)))

private theorem length_seven_cycle_start_lt_300 {w : List ℕ} {x : ℕ}
    (len : w.length = 7) (h : oddWordCycleStart w = some x) : x < 300 := by
  have k := oddWordCycleStart_sum_lt_of_barrier h (N := 7) (K := 12) len.le (by decide)
  have small (s : ℕ) (hs : s < 12) :
      2^(7+s)+126*3^s < (2^(7+s)-3^s)*300 := by
    interval_cases s <;> decide
  have gap : 3^w.sum < 2^(7+w.sum) := by
    by_contra! bad
    have z : 2^(7+w.sum)-3^w.sum = 0 := Nat.sub_eq_zero_of_le bad
    have lb := small w.sum k
    rw [z, zero_mul] at lb
    exact (Nat.not_lt_zero _) lb
  have ctr : oddWordGain w < oddWordDen w := by
    simpa [oddWordGain, oddWordDen, oddLabelWordClock_eq_length_add_sum, len] using gap
  have path := ((oddWordCycleStart_eq_some w x).mp h).2.2.2
  have bound := oddWordPath_nondescending_source_bound path ctr le_rfl
  have lb := small w.sum k
  have a : (2^(7+w.sum)-3^w.sum)*(x+2) ≤ 2^(7+w.sum)+126*3^w.sum := by
    simpa [oddWordGain, oddWordDen, oddLabelWordClock_eq_length_add_sum, len] using bound
  by_contra! big
  have le : 300 ≤ x+2 := by omega
  exact (not_le_of_gt lb) ((Nat.mul_le_mul_left _ le).trans a)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem small_positive_citer_stable (x : ℕ) (lt : x < 300)
    (xp : 0 < x) :
    citer 180 x = 1 ∨ citer 180 x = 2 ∨ citer 180 x = 4 := by
  have ok : (List.range 300).all
      (fun x ↦ x == 0 || (citer 180 x == 1 || citer 180 x == 2 || citer 180 x == 4)) = true := by
    decide
  have row := List.all_eq_true.mp ok x (List.mem_range.mpr lt)
  simpa [show x ≠ 0 by omega, or_assoc] using row

/-- A checked nonempty even-return cycle that reaches 1 starts at 2. -/
theorem closedOddWord_eq_two_of_hits_one {w : List ℕ} {x : ℕ}
    (hw : w ≠ []) (xe : x % 2 = 0) (path : OddWordPath w x x)
    (onCycle : ∃ m, citer m x = 1) : x = 2 := by
  let t := w.length+2*w.sum
  have tp : 0 < t := by
    have : 0 < w.length := List.length_pos_iff.mpr hw
    dsimp [t]
    omega
  have period : citer t x = x := (oddWordPath_standard_counts path).1
  have repeats (k : ℕ) : citer (k*t) x = x := by
    induction k with
    | zero => simp [citer]
    | succ k ih => rw [Nat.succ_mul, ← citer_add, period, ih]
  obtain ⟨m, hm⟩ := onCycle
  have hm' : m ≤ m*t := Nat.le_mul_of_pos_right m tp
  have rr := repeats m
  rw [← Nat.sub_add_cancel hm', ← citer_add, hm] at rr
  have twoTo {u : List ℕ} {y : ℕ} (p : OddWordPath u 2 y) : y = 2 := by
    have fixed : NextWithOddCount 2 2 1 := nextWithOddCount_iff_affine.mpr (by decide)
    induction u with
    | nil => exact p.1.symm
    | cons k u ih =>
      obtain ⟨z, first, rest⟩ := p
      have z2 := next_unique (next_iff_exists_odd_count.mpr ⟨k, first⟩)
        (next_iff_exists_odd_count.mpr ⟨1, fixed⟩)
      exact ih (z2 ▸ rest)
  rcases citer_one_cycle (m*t-m) with e | e | e
  · omega
  · exact rr.symm.trans e
  · have x4 : x = 4 := rr.symm.trans e
    have closedFour : OddWordPath w 4 4 := by simpa only [x4] using path
    cases w with
    | nil => exact (hw rfl).elim
    | cons k u =>
      obtain ⟨z, first, rest⟩ := closedFour
      have z2 := next_unique (next_iff_exists_odd_count.mpr ⟨k, first⟩)
        (double_next (y := 2) (by decide) (by decide))
      have impossible := twoTo (z2 ▸ rest)
      omega

private theorem small_positive_hits_one {x : ℕ} (lt : x < 300) (xp : 0 < x) :
    ∃ m, citer m x = 1 := by
  have e := small_positive_citer_stable x lt xp
  rcases e with e | e | e
  · exact ⟨180, e⟩
  · exact ⟨181, by rw [show 181 = 1+180 by decide, ← citer_add, e]; decide⟩
  · exact ⟨182, by rw [show 182 = 2+180 by decide, ← citer_add, e]; decide⟩

/-- 至多七条折半边的闭路只能从 2 出发；七边情形只需核查小起点。 -/
theorem oddWordCycleStart_seven_eq_two {w : List ℕ} {x : ℕ}
    (hn : w.length ≤ 7) (h : oddWordCycleStart w = some x) : x = 2 := by
  by_cases h6 : w.length ≤ 6
  · exact oddWordCycleStart_six_eq_two h6 h
  have len : w.length = 7 := by omega
  obtain ⟨hw, xp, xe, path⟩ := (oddWordCycleStart_eq_some w x).mp h
  exact closedOddWord_eq_two_of_hits_one hw xe path
    (small_positive_hits_one (length_seven_cycle_start_lt_300 len h) xp)

/-- 六边以上的阈值可推进一边：根对射线图的非空七边以内闭路只在解码值 2。 -/
theorem graftedSteps_closed_seven_eq_two {n : ℕ} {p : GraftedVertex}
    (hn : 0 < n) (hb : n ≤ 7) (path : GraftedSteps n p p) :
    (graftedDecode p).val = 2 := by
  obtain ⟨w, len, h⟩ := (graftedSteps_closed_iff_cycle_word hn p).mp path
  exact oddWordCycleStart_seven_eq_two (len.trans_le hb) h

/-- 中途各折半状态不低于 M 时，逐边误差可合成同一个幂上界。 -/
theorem oddWordPath_floor_gain {w : List ℕ} {x y M : ℕ} (path : OddWordPath w x y)
    (floor : ∀ a b z, w = a ++ b → OddWordPath a x z → OddWordPath b z y → M ≤ z) :
    oddWordDen w * (M+1)^w.length * (y+2) ≤
      oddWordGain w * (M+2)^w.length * (x+2) := by
  induction w generalizing x with
  | nil => simp [oddWordDen, oddWordGain, oddLabelWordClock, path.1]
  | cons k u ih =>
    obtain ⟨z, edge, tail⟩ := path
    have mz : M ≤ z := floor [k] u z rfl ⟨z, edge, rfl, edge.2.2.1⟩ tail
    have rest := ih tail (fun a b v eq aPath bPath ↦
      floor (k::a) b v (by rw [eq]; rfl) ⟨z, edge, aPath⟩ bPath)
    have aff := (nextWithOddCount_iff_affine.mp edge).2.2.2
    have hx : 2*(x/2+1) = x+2 := by have := edge.2.1; omega
    have eq : 2^(k+1)*(z+1) = 3^k*(x+2) := calc
      _ = 2*(2^k*(z+1)) := by rw [pow_succ]; ring
      _ = 3^k*(x+2) := by rw [aff, ← hx]; ring
    have cross : (M+1)*(z+2) ≤ (M+2)*(z+1) := calc
      _ = (M+1)*(z+1)+(M+1) := by ring
      _ ≤ (M+1)*(z+1)+(z+1) := by omega
      _ = _ := by ring
    have first : 2^(k+1)*(M+1)*(z+2) ≤ 3^k*(M+2)*(x+2) := calc
      _ = 2^(k+1)*((M+1)*(z+2)) := by ring
      _ ≤ 2^(k+1)*((M+2)*(z+1)) := Nat.mul_le_mul_left _ cross
      _ = (M+2)*(2^(k+1)*(z+1)) := by ring
      _ = _ := by rw [eq]; ring
    change oddWordDen ([k] ++ u) * (M+1)^(u.length+1) * (y+2) ≤
      oddWordGain ([k] ++ u) * (M+2)^(u.length+1) * (x+2)
    rw [oddWordDen_append, oddWordGain_append, pow_succ, pow_succ]
    change (2^(k+1) * oddWordDen u) * ((M+1)^u.length*(M+1)) * (y+2) ≤
      (3^k * oddWordGain u) * ((M+2)^u.length*(M+2)) * (x+2)
    calc
      _ = (2^(k+1)*(M+1)) * (oddWordDen u * (M+1)^u.length * (y+2)) := by ring
      _ ≤ (2^(k+1)*(M+1)) * (oddWordGain u * (M+2)^u.length * (z+2)) :=
        Nat.mul_le_mul_left _ rest
      _ = (oddWordGain u * (M+2)^u.length) * (2^(k+1)*(M+1)*(z+2)) := by ring
      _ ≤ (oddWordGain u * (M+2)^u.length) * (3^k*(M+2)*(x+2)) :=
        Nat.mul_le_mul_left _ first
      _ = _ := by ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem no_300_floor_cycle_at_most_sixteen
    {n s : ℕ} (hn : 0 < n) (hi : n ≤ 16) (hs : s < 2*n)
    (contract : 3^s < 2^(n+s)) :
    3^s * 302^n < 2^(n+s) * 301^n := by
  have check : (List.range 17).all (fun n ↦ (List.range 32).all (fun s ↦
      decide (n = 0 ∨ 2^(n+s) ≤ 3^s ∨ 3^s * 302^n < 2^(n+s) * 301^n))) = true := by
    decide
  have first := List.all_eq_true.mp check n (List.mem_range.mpr (by omega))
  have row := of_decide_eq_true (List.all_eq_true.mp first s (List.mem_range.mpr (by omega)))
  exact (row.resolve_left (by omega)).resolve_left (Nat.not_le_of_gt contract)

/-- 十六条折半边内的闭路只能从 2 出发；闭路不能始终停在 300 或更高。 -/
theorem oddWordCycleStart_sixteen_eq_two {w : List ℕ} {x : ℕ}
    (hn : w.length ≤ 16) (h : oddWordCycleStart w = some x) : x = 2 := by
  obtain ⟨hw, xp, xe, path⟩ := (oddWordCycleStart_eq_some w x).mp h
  classical
  by_cases floor : ∀ a b z, w = a ++ b → OddWordPath a x z → OddWordPath b z x → 300 ≤ z
  · have bound := oddWordPath_floor_gain path floor
    have bound' := Nat.le_of_mul_le_mul_right bound (by omega : 0 < x+2)
    have aff := (oddWordPath_closed_iff w xp xe).mp path
    have strict : oddWordGain w < oddWordDen w := by
      by_contra! bad
      have mul := Nat.mul_le_mul_right (x+2) bad
      have offset := oddWordOffset_pos hw
      omega
    have ctr : 3^w.sum < 2^(w.length+w.sum) := by
      simpa [oddWordGain, oddWordDen, oddLabelWordClock_eq_length_add_sum] using strict
    have excluded := no_300_floor_cycle_at_most_sixteen (List.length_pos_iff.mpr hw)
      hn (oddWordCycleStart_sum_lt_twice_length h) ctr
    have contrary : 2^(w.length+w.sum) * 301^w.length ≤ 3^w.sum * 302^w.length := by
      simpa [oddWordGain, oddWordDen, oddLabelWordClock_eq_length_add_sum] using bound'
    exact ((Nat.not_lt_of_ge contrary) excluded).elim
  · push Not at floor
    obtain ⟨a, b, z, _, init, rest, lt⟩ := floor
    have zp : 0 < z := by
      cases b with
      | nil => exact rest.1.symm ▸ xp
      | cons k b => obtain ⟨_, first, _⟩ := rest; exact first.1
    obtain ⟨m, hm⟩ := small_positive_hits_one lt zp
    have visited := (oddWordPath_standard_counts init).1
    apply closedOddWord_eq_two_of_hits_one hw xe path
    exact ⟨m+(a.length+2*a.sum), by rw [← citer_add, visited, hm]⟩

/-- 同一排除结论迁移到根对射线图。 -/
theorem graftedSteps_closed_sixteen_eq_two {n : ℕ} {p : GraftedVertex}
    (hn : 0 < n) (hb : n ≤ 16) (path : GraftedSteps n p p) :
    (graftedDecode p).val = 2 := by
  obtain ⟨w, len, h⟩ := (graftedSteps_closed_iff_cycle_word hn p).mp path
  exact oddWordCycleStart_sixteen_eq_two (len.trans_le hb) h

/-- 从折半段起点读出标准时钟的相位；定义只用约瑟夫取整迭代与倍增。 -/
def foldPhaseValue (x t : ℕ) : ℕ :=
  if t = 0 then x
  else if t % 2 = 1 then JnextC.jiter (t/2) (x/2)
  else 2 * JnextC.jiter (t/2) (x/2)

/-- 在一条真实折半边上，约瑟夫相位读数保留每个标准中间状态。 -/
theorem foldPhaseValue_eq_citer {x y k t : ℕ} (h : NextWithOddCount x y k)
    (ht : t ≤ 2*k+1) : foldPhaseValue x t = citer t x := by
  obtain ⟨_, xe, _, aff⟩ := nextWithOddCount_iff_affine.mp h
  have cop : (2^k).Coprime (3^k) := ((by decide : Nat.Coprime 2 3).pow_left k).pow_right k
  have div : 2^k ∣ x/2+1 := cop.dvd_of_dvd_mul_left ⟨y+1, aff.symm⟩
  have odds := (JnextC.jiter_odd_prefix_iff k (x/2)).mpr div
  have clock (i : ℕ) (hi : i ≤ k) : citer (2*i+1) x = JnextC.jiter i (x/2) := by
    induction i with
    | zero => exact collatz_even xe
    | succ i ih =>
      rw [show 2*(i+1)+1 = 2+(2*i+1) by omega, ← citer_add, ih (by omega)]
      exact (JnextC.jnext_odd _ (odds i (by omega))).symm
  by_cases z : t = 0
  · subst t; rfl
  by_cases o : t % 2 = 1
  · have e : 2*(t/2)+1 = t := by omega
    have c := clock (t/2) (by omega)
    rw [e] at c
    simpa [foldPhaseValue, z, o] using c.symm
  · let i := t/2-1
    have e : t = 1+(2*i+1) := by dsimp [i]; omega
    have q : t/2 = i+1 := by dsimp [i]; omega
    have p : i < k := by omega
    have c := clock i p.le
    have step : collatz (JnextC.jiter i (x/2)) = 2*JnextC.jiter (i+1) (x/2) := by
      rw [JnextC.jiter, JnextC.two_jnext, odds i p]
      unfold collatz
      rw [odds i p]
      rfl
    have ct : citer t x = collatz (JnextC.jiter i (x/2)) := by
      rw [e, ← citer_add, c]
      rfl
    rw [ct]
    simpa [foldPhaseValue, z, o, q] using step.symm

/-- 相位相遇后，只要两段仍覆盖后续时刻，它们读出的状态始终相同。 -/
theorem foldPhaseValue_seam {x y k s u v l t d : ℕ}
    (left : NextWithOddCount x y k) (right : NextWithOddCount u v l)
    (sl : s+d ≤ 2*k+1) (tr : t+d ≤ 2*l+1)
    (same : foldPhaseValue x s = foldPhaseValue u t) :
    foldPhaseValue x (s+d) = foldPhaseValue u (t+d) := by
  rw [foldPhaseValue_eq_citer left sl, foldPhaseValue_eq_citer right tr,
    Nat.add_comm s d, Nat.add_comm t d, ← citer_add, ← citer_add]
  rw [foldPhaseValue_eq_citer left (by omega), foldPhaseValue_eq_citer right (by omega)] at same
  rw [same]

/-- 每个标准正整数都出现在某条真实折半段的第一个内部时刻或末点。 -/
theorem foldPhaseValue_covers_positive {n : ℕ} (hp : 0 < n) :
    ∃ x y k, NextWithOddCount x y k ∧ 1 ≤ 2*k+1 ∧ foldPhaseValue x 1 = n := by
  have ⟨y, edge⟩ := next_exists (x := 2*n) (by omega) (by omega)
  obtain ⟨k, h⟩ := next_iff_exists_odd_count.mp edge
  exact ⟨2*n, y, k, h, by omega, by simp [foldPhaseValue, JnextC.jiter]⟩

/-- 若不黏合，两个不同的相位坐标会把同一个 11 当作两个状态。 -/
theorem foldPhaseValue_distinct_seam :
    NextWithOddCount 14 26 3 ∧ NextWithOddCount 22 26 2 ∧
      (14, 3) ≠ (22, 1) ∧ foldPhaseValue 14 3 = 11 ∧ foldPhaseValue 22 1 = 11 :=
  ⟨nextWithOddCount_iff_affine.mpr (by decide), nextWithOddCount_iff_affine.mpr (by decide),
    by decide, by decide, by decide⟩

/-- 标准时间中的带证明相位。末点也在表示范围内，稍后按共同读数黏合。 -/
structure FoldPhase where
  start : ℕ
  finish : ℕ
  oddCount : ℕ
  tick : ℕ
  edge : NextWithOddCount start finish oddCount
  within : tick ≤ 2*oddCount+1

/-- 相位坐标不等于状态：同读数的坐标属于同一个状态。 -/
abbrev foldPhaseSetoid : Setoid FoldPhase :=
  Setoid.ker (fun p ↦ foldPhaseValue p.start p.tick)

abbrev FoldWorld := Quotient foldPhaseSetoid

/-- 先在折半段内走；到末点时从下一段的第一个时刻接上。 -/
def FoldPhaseStep (p q : FoldPhase) : Prop :=
  (p.tick < 2*p.oddCount+1 ∧ q.start = p.start ∧ q.tick = p.tick+1) ∨
  (p.tick = 2*p.oddCount+1 ∧ q.start = p.finish ∧ q.tick = 1)

private theorem phaseCiter_pos {x : ℕ} (hx : 0 < x) (t : ℕ) : 0 < citer t x := by
  induction t with
  | zero => exact hx
  | succ t ih =>
    change 0 < collatz (citer t x)
    unfold collatz
    split <;> omega

theorem foldPhaseStep_total (p : FoldPhase) : ∃ q, FoldPhaseStep p q := by
  by_cases inside : p.tick < 2*p.oddCount+1
  · exact ⟨{p with tick := p.tick+1, within := by omega}, Or.inl ⟨inside, rfl, rfl⟩⟩
  · have ⟨y, e⟩ := next_exists
      (by rw [← nextWithOddCount_citer p.edge]; exact phaseCiter_pos p.edge.1 _)
      p.edge.2.2.1
    obtain ⟨k, h⟩ := next_iff_exists_odd_count.mp e
    exact ⟨⟨p.finish, y, k, 1, h, by omega⟩, Or.inr ⟨by have := p.within; omega, rfl, rfl⟩⟩

/-- 相位的两种接续都以同一个标准单步为语义，不依赖坐标代表元。 -/
theorem foldPhaseStep_read {p q : FoldPhase} (h : FoldPhaseStep p q) :
    foldPhaseValue q.start q.tick = collatz (foldPhaseValue p.start p.tick) := by
  rw [foldPhaseValue_eq_citer p.edge p.within, foldPhaseValue_eq_citer q.edge q.within]
  rcases h with ⟨_, a, b⟩ | ⟨clock, a, b⟩
  · rw [a, b]
    rfl
  · rw [clock, nextWithOddCount_citer p.edge, a, b]
    rfl

/-- 黏合后的状态读取，不再区分相同整数来自哪段、哪个时刻。 -/
def foldWorldRead : FoldWorld → ℕ :=
  Quotient.lift (fun p ↦ foldPhaseValue p.start p.tick) (fun _ _ h ↦ h)

/-- 黏合后保留相位接续的有向边。 -/
def FoldWorldStep (p q : FoldWorld) : Prop :=
  ∃ a b : FoldPhase, Quotient.mk foldPhaseSetoid a = p ∧ Quotient.mk foldPhaseSetoid b = q ∧
    FoldPhaseStep a b

theorem foldWorldRead_injective : Function.Injective foldWorldRead := by
  intro p q
  refine Quotient.inductionOn₂ p q ?_
  intro a b h
  exact Quotient.sound h

/-- 新世界的有向边恰好恢复标准单步；相遇时无需选择特定的相位坐标。 -/
theorem foldWorldStep_iff_read (p q : FoldWorld) :
    FoldWorldStep p q ↔ foldWorldRead q = collatz (foldWorldRead p) := by
  constructor
  · rintro ⟨a, b, rfl, rfl, h⟩
    exact foldPhaseStep_read h
  · induction p using Quotient.inductionOn with
    | _ a =>
      intro h
      obtain ⟨b, ab⟩ := foldPhaseStep_total a
      refine ⟨a, b, rfl, foldWorldRead_injective ?_, ab⟩
      exact (foldPhaseStep_read ab).trans h.symm

/-- 正整数的每个标准状态恰由一个黏合后的点表示。 -/
noncomputable def foldWorldEquivPositive : FoldWorld ≃ {n : ℕ // 0 < n} :=
  Equiv.ofBijective (fun a ↦ ⟨foldWorldRead a,
    Quotient.inductionOn a (fun p ↦ by
      change 0 < foldPhaseValue p.start p.tick
      rw [foldPhaseValue_eq_citer p.edge p.within]
      exact phaseCiter_pos p.edge.1 _)⟩) (by
    constructor
    · intro a b eq
      exact foldWorldRead_injective (congrArg Subtype.val eq)
    · intro ⟨n, hp⟩
      obtain ⟨x, y, k, h, len, eq⟩ := foldPhaseValue_covers_positive hp
      refine ⟨Quotient.mk foldPhaseSetoid ⟨x, y, k, 1, h, len⟩, Subtype.ext ?_⟩
      simpa [foldWorldRead, Quotient.lift_mk] using eq)

/-- 黏合严格压缩原坐标集，不能把各折半段当作相互分离的时间线。 -/
theorem foldWorld_has_nontrivial_seam :
    ∃ a b : FoldPhase, a ≠ b ∧ Quotient.mk foldPhaseSetoid a = Quotient.mk foldPhaseSetoid b := by
  obtain ⟨left, right, _, readLeft, readRight⟩ := foldPhaseValue_distinct_seam
  let a : FoldPhase := ⟨14, 26, 3, 3, left, by decide⟩
  let b : FoldPhase := ⟨22, 26, 2, 1, right, by decide⟩
  refine ⟨a, b, ?_, Quotient.sound (readLeft.trans readRight.symm)⟩
  intro eq
  have e : (14 : ℕ) = 22 := congrArg FoldPhase.start eq
  omega

/-- 圆环从 1 号开始，沿原编号扫描、尚未绕回起点时的幸存人数。 -/
def firstSweepCount (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | s+1 => firstSweepCount q s + if q ∣ s+1 then 0 else 1

theorem firstSweepCount_eq (q s : ℕ) : firstSweepCount q s = s - s/q := by
  induction s with
  | zero => simp [firstSweepCount]
  | succ s ih =>
    rw [firstSweepCount, ih, Nat.succ_div]
    have le := Nat.div_le_self s q
    by_cases h : q ∣ s+1 <;> simp only [h, ite_true, ite_false] <;> omega

/-- 第 r 个幸存者原来的座号；座号和排名都从 1 开始。 -/
def firstSweepSeat (q r : ℕ) : ℕ := r + (r-1)/(q-1)

/-- 一圈结束前，逆排名得到的确是未淘汰且排名为 r 的原座号。 -/
theorem firstSweepSeat_spec {q r : ℕ} (hq : 2 ≤ q) (hr : 0 < r) :
    let s := firstSweepSeat q r
    0 < s ∧ s % q ≠ 0 ∧ firstSweepCount q s = r := by
  let a := (r-1)/(q-1)
  let t := (r-1)%(q-1)+1
  have qt : t < q := by
    have lt := Nat.mod_lt (r-1) (by omega : 0 < q-1)
    dsimp [t]
    omega
  have tp : 0 < t := by dsimp [t]; omega
  have er : t+(q-1)*a = r := by
    have e := Nat.mod_add_div (r-1) (q-1)
    dsimp [t, a]
    omega
  have split : q*a = (q-1)*a+a := by
    conv_lhs => rw [show q = (q-1)+1 by omega, Nat.add_mul, one_mul]
  have es : firstSweepSeat q r = t+q*a := by
    change r+a = t+q*a
    rw [split]
    omega
  have div : (t+q*a)/q = a := by
    rw [Nat.add_mul_div_left t a (by omega : 0 < q), Nat.div_eq_of_lt qt, zero_add]
  change 0 < firstSweepSeat q r ∧ firstSweepSeat q r % q ≠ 0 ∧
    firstSweepCount q (firstSweepSeat q r) = r
  rw [es, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt qt, firstSweepCount_eq, div, split]
  omega

/-- 幸存者的排名唯一恢复其原座号，不依赖圆环在此座之后还有多少人。 -/
theorem firstSweepSeat_count {q s : ℕ} (hq : 2 ≤ q) (live : s % q ≠ 0) :
    firstSweepSeat q (firstSweepCount q s) = s := by
  let a := s/q
  let t := s%q
  have tp : 0 < t := by dsimp [t]; omega
  have qt : t < q := Nat.mod_lt s (by omega)
  have es : t+q*a = s := Nat.mod_add_div s q
  have split : q*a = (q-1)*a+a := by
    conv_lhs => rw [show q = (q-1)+1 by omega, Nat.add_mul, one_mul]
  have rank : firstSweepCount q s = t+(q-1)*a := by
    rw [firstSweepCount_eq]
    change s-a = t+(q-1)*a
    omega
  rw [rank, firstSweepSeat, show t+(q-1)*a-1 = (t-1)+(q-1)*a by omega,
    Nat.add_mul_div_left (t-1) a (by omega : 0 < q-1), Nat.div_eq_of_lt (by omega : t-1 < q-1)]
  omega

/-- 首圈报数尚未绕回起点：给定排名，不同圈长只改变见证是否存在。 -/
def FirstSweepSurvivor (q N r s : ℕ) : Prop :=
  0 < s ∧ s ≤ N ∧ s % q ≠ 0 ∧ firstSweepCount q s = r

theorem firstSweepSurvivor_iff {q N r s : ℕ} (hq : 2 ≤ q) (hr : 0 < r) :
    FirstSweepSurvivor q N r s ↔ s = firstSweepSeat q r ∧ s ≤ N := by
  constructor
  · rintro ⟨_, le, live, rank⟩
    have eq := firstSweepSeat_count hq live
    rw [rank] at eq
    exact ⟨eq.symm, le⟩
  · rintro ⟨rfl, le⟩
    obtain ⟨sp, live, rank⟩ := firstSweepSeat_spec hq hr
    exact ⟨sp, le, live, rank⟩

/-- 报三的首圈逆排名加一，正是约瑟夫取整链的下一项。 -/
theorem firstSweepSeat_three_succ_eq_jnext {r : ℕ} (hr : 0 < r) :
    firstSweepSeat 3 r + 1 = JosephusW.jnext r := by
  unfold firstSweepSeat JosephusW.jnext
  omega

/-- 一个真实首圈幸存座号同时给出奇数考拉兹的中间偶点与下一加速状态。 -/
theorem firstSweep_three_odd_clocks {N r s : ℕ} (odd : r % 2 = 1)
    (survives : FirstSweepSurvivor 3 N r s) :
    collatz r = 2*(s+1) ∧ collatz (2*(s+1)) = s+1 := by
  have rank := (firstSweepSurvivor_iff (by decide) (by omega)).mp survives
  have e : s+1 = JosephusW.jnext r := by rw [rank.1, firstSweepSeat_three_succ_eq_jnext (by omega)]
  constructor
  · rw [collatz_odd odd, e, JnextC.two_jnext, odd]
  · rw [collatz_even (by omega)]
    omega

/-- 保持排名与座号的读法，只在报三时能同时解释所有奇状态的标准第一步。 -/
theorem firstSweep_clock_parameter_rigid {q : ℕ} (hq : 2 ≤ q) :
    (∀ r, r % 2 = 1 → collatz r = 2*(firstSweepSeat q r+1)) ↔ q = 3 := by
  constructor
  · intro h
    have e := h 3 (by decide)
    rw [show collatz 3 = 10 by decide] at e
    by_cases large : 4 ≤ q
    · have zero : (3-1 : ℕ)/(q-1) = 0 := Nat.div_eq_of_lt (by omega)
      rw [firstSweepSeat, zero] at e
      omega
    · have cases : q = 2 ∨ q = 3 := by omega
      rcases cases with rfl | rfl
      · exact ((by decide : ¬ 10 = 2*(firstSweepSeat 2 3+1)) e).elim
      · rfl
  · rintro rfl r odd
    rw [firstSweepSeat_three_succ_eq_jnext (by omega), collatz_odd odd, JnextC.two_jnext, odd]

/-- 偶排名不能沿用奇排名的首圈时钟，即使仍报三。 -/
theorem firstSweep_three_even_clock_mismatch :
    collatz 2 ≠ 2*(firstSweepSeat 3 2+1) := by decide

/-- 折半段内每次加速奇轮都能用一个真实的首圈幸存座号解释两格标准相位。 -/
theorem foldPhase_firstSweep_three {x y k i N : ℕ} (h : NextWithOddCount x y k)
    (hi : i < k) (fits : firstSweepSeat 3 (foldPhaseValue x (2*i+1)) ≤ N) :
    ∃ s, FirstSweepSurvivor 3 N (foldPhaseValue x (2*i+1)) s ∧
      foldPhaseValue x (2*i+2) = 2*(s+1) ∧ foldPhaseValue x (2*i+3) = s+1 := by
  let r := foldPhaseValue x (2*i+1)
  have rr : r = JnextC.jiter i (x/2) := by
    have odd : (2*i+1)%2 = 1 := by omega
    have half : (2*i+1)/2 = i := by omega
    simp [r, foldPhaseValue, odd, half]
  have aff := (nextWithOddCount_iff_affine.mp h).2.2.2
  have cop : (2^k).Coprime (3^k) := ((by decide : Nat.Coprime 2 3).pow_left k).pow_right k
  have div : 2^k ∣ x/2+1 := cop.dvd_of_dvd_mul_left ⟨y+1, aff.symm⟩
  have odd : r % 2 = 1 := by rw [rr]; exact (JnextC.jiter_odd_prefix_iff k (x/2)).mpr div i hi
  have surv : FirstSweepSurvivor 3 N r (firstSweepSeat 3 r) :=
    (firstSweepSurvivor_iff (by decide) (by omega)).mpr ⟨rfl, fits⟩
  have clock := firstSweep_three_odd_clocks odd surv
  have next (t : ℕ) (ht : t+1 ≤ 2*k+1) :
      foldPhaseValue x (t+1) = collatz (foldPhaseValue x t) := by
    rw [foldPhaseValue_eq_citer h ht, foldPhaseValue_eq_citer h (by omega)]
    rfl
  have first : foldPhaseValue x (2*i+2) = 2*(firstSweepSeat 3 r+1) :=
    (next (2*i+1) (by omega)).trans clock.1
  refine ⟨firstSweepSeat 3 r, surv, first, ?_⟩
  rw [next (2*i+2) (by omega), first]
  exact clock.2

/-- 三、四两种首圈只差一个参数，但奇排名 3 的下一中间位置已经不同。 -/
example : firstSweepSeat 3 3 = 4 ∧ firstSweepSeat 4 3 = 3 := by decide

/-- 绕回后、再次绕回之前的首次淘汰。计数器继承首圈剩余的报数。 -/
def FirstDeletionAfterWrap (q N s : ℕ) : Prop :=
    2 ≤ firstSweepCount q N ∧ 0 < s ∧ s ≤ N ∧ s % q ≠ 0 ∧
      N % q + firstSweepCount q s = q

/-- 只要下一次淘汰发生于本圈，余下报数唯一指定其原座号。 -/
theorem firstDeletionAfterWrap_iff {q N s : ℕ} (hq : 2 ≤ q) :
    FirstDeletionAfterWrap q N s ↔
      2 ≤ firstSweepCount q N ∧ s = firstSweepSeat q (q-N%q) ∧ s ≤ N := by
  have lt : N % q < q := Nat.mod_lt N (by omega)
  have equiv : FirstDeletionAfterWrap q N s ↔
      2 ≤ firstSweepCount q N ∧ FirstSweepSurvivor q N (q-N%q) s := by
    unfold FirstDeletionAfterWrap FirstSweepSurvivor
    constructor
    · rintro ⟨two, sp, le, ok, eq⟩
      exact ⟨two, sp, le, ok, by omega⟩
    · rintro ⟨two, sp, le, ok, eq⟩
      exact ⟨two, sp, le, ok, by omega⟩
  rw [equiv, firstSweepSurvivor_iff hq (by omega)]

/-- 同余圈长的首圈幸存顺序给出同一下一淘汰座号，若双方都未再次绕回。 -/
theorem firstDeletionAfterWrap_eq_of_same_remainder {q N N' s s' : ℕ} (hq : 2 ≤ q)
    (same : N % q = N' % q)
    (a : FirstDeletionAfterWrap q N s) (b : FirstDeletionAfterWrap q N' s') :
    s = s' := by
  have x := (firstDeletionAfterWrap_iff hq).mp a
  have y := (firstDeletionAfterWrap_iff hq).mp b
  rw [x.2.1, y.2.1, same]

/-- 同一首圈排名和原座号，绕回后可能指向不同的下一淘汰。 -/
theorem firstDeletionAfterWrap_distinct_same_odd_phase :
    FirstSweepSurvivor 3 4 3 4 ∧ FirstSweepSurvivor 3 5 3 4 ∧
      FirstDeletionAfterWrap 3 4 2 ∧ FirstDeletionAfterWrap 3 5 1 := by
  unfold FirstDeletionAfterWrap FirstSweepSurvivor
  decide


/-- 即使保留首圈对应的完整两步轨迹，仍不足以恢复下一次淘汰。 -/
theorem no_next_deletion_from_odd_phase_alone :
    ¬ ∃ decode : ℕ → ℕ → ℕ → ℕ,
      ∀ N r s v, r % 2 = 1 → FirstSweepSurvivor 3 N r s →
        FirstDeletionAfterWrap 3 N v → decode r (2*(s+1)) (s+1) = v := by
  rintro ⟨decode, dec⟩
  obtain ⟨a, b, u, v⟩ := firstDeletionAfterWrap_distinct_same_odd_phase
  have x := dec 4 3 4 2 (by decide) a u
  have y := dec 5 3 4 1 (by decide) b v
  omega

/-- 人只剩一个时游戏已停，即便余数在纸上仍能算出一个排名。 -/
example : ¬ FirstDeletionAfterWrap 2 1 1 := by
  unfold FirstDeletionAfterWrap
  decide

section CircleElimination
variable {α β : Type*}

/-- The list begins at the next seat to count. Remove the q-th living seat and resume at its successor. -/
def circleDelete (q : ℕ) (seats : List α) : Option (α × List α) :=
  if seats.length < 2 then none
  else
    let i := (q-1) % seats.length
    match seats.drop i with
    | [] => none
    | a :: rest => some (a, rest ++ seats.take i)

/-- Replay at most fuel deletions. Stopping at a singleton leaves the winner intact. -/
def circleRun (q : ℕ) : ℕ → List α → List α × List α
  | 0, seats => ([], seats)
  | fuel+1, seats =>
    match circleDelete q seats with
    | none => ([], seats)
    | some (a, rest) =>
      let (deleted, live) := circleRun q fuel rest
      (a :: deleted, live)

theorem circleDelete_of_split (q : ℕ) (left right : List α) (a : α)
    (enough : 2 ≤ (left ++ a :: right).length)
    (idx : (q-1) % (left ++ a :: right).length = left.length) :
    circleDelete q (left ++ a :: right) = some (a, right ++ left) := by
  rw [circleDelete, ite_eq_right (by omega), idx]
  dsimp only
  rw [List.drop_left, List.take_left]

/-- Circular counting depends on current positions, not the original seat labels. -/
theorem circleDelete_map (f : α → β) (q : ℕ) (seats : List α) :
    circleDelete q (seats.map f) =
      (circleDelete q seats).map (fun (a, rest) ↦ (f a, rest.map f)) := by
  unfold circleDelete
  simp only [List.length_map, ← List.map_drop, ← List.map_take]
  split
  · rfl
  · cases seats.drop ((q-1) % seats.length) <;> simp [List.map_append]

theorem circleRun_map (f : α → β) (q fuel : ℕ) (seats : List α) :
    circleRun q fuel (seats.map f) =
      ((circleRun q fuel seats).1.map f, (circleRun q fuel seats).2.map f) := by
  induction fuel generalizing seats with
  | zero => rfl
  | succ fuel ih =>
    simp only [circleRun, circleDelete_map]
    rcases he : circleDelete q seats with _ | ⟨a, rest⟩
    · rfl
    · simp [ih rest]

/-- A deletion and the resumed circle partition the original list up to its cyclic order. -/
theorem circleDelete_partition {q : ℕ} {seats rest : List α} {a : α}
    (h : circleDelete q seats = some (a, rest)) :
    (a :: rest).Perm seats := by
  let i := (q-1) % seats.length
  unfold circleDelete at h
  split at h
  · contradiction
  · dsimp only at h
    change (match seats.drop i with
      | [] => (none : Option (α × List α))
      | b :: bs => some (b, bs ++ seats.take i)) = some (a, rest) at h
    cases hd : seats.drop i with
    | nil => simp [hd] at h
    | cons b bs =>
      have eq : (b, bs ++ seats.take i) = (a, rest) := Option.some.inj (by simpa [hd] using h)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      have swap : ((b :: bs) ++ seats.take i).Perm (seats.take i ++ b :: bs) :=
        List.perm_append_comm
      rw [← hd] at swap
      rw [List.take_append_drop] at swap
      simpa [hd] using swap

/-- The complete list of emitted labels followed by the remaining seats is a permutation of the input. -/
theorem circleRun_partition (q fuel : ℕ) (seats : List α) :
    ((circleRun q fuel seats).1 ++ (circleRun q fuel seats).2).Perm seats := by
  induction fuel generalizing seats with
  | zero => simp [circleRun]
  | succ fuel ih =>
    simp only [circleRun]
    rcases h : circleDelete q seats with _ | ⟨a, rest⟩
    · simp
    · exact ((ih rest).cons a).trans (circleDelete_partition h)

/-- Nonempty inputs do not lose the last seat, and each scheduled deletion is possible. -/
theorem circleDelete_exists {q : ℕ} {seats : List α} (h : 2 ≤ seats.length) :
    ∃ a rest, circleDelete q seats = some (a, rest) := by
  let i := (q-1) % seats.length
  have lt : i < seats.length := Nat.mod_lt _ (by omega)
  have nonempty : 0 < (seats.drop i).length := by rw [List.length_drop]; omega
  cases hd : seats.drop i with
  | nil => simp [hd] at nonempty
  | cons a rest =>
    refine ⟨a, rest ++ seats.take i, ?_⟩
    rw [circleDelete, ite_eq_right (by omega)]
    change (match seats.drop i with
      | [] => none
      | b :: bs => some (b, bs ++ seats.take i)) = _
    rw [hd]

/-- Enough fuel replays all eliminations and leaves exactly one winner. -/
theorem circleRun_complete (q fuel : ℕ) (seats : List α) (hp : 0 < seats.length)
    (hf : seats.length ≤ fuel+1) :
    ∃ last, (circleRun q fuel seats).2 = [last] := by
  induction fuel generalizing seats with
  | zero =>
    cases seats with
    | nil => simp at hp
    | cons a tail =>
      have len : tail.length = 0 := by simp only [List.length_cons] at hf; omega
      rw [List.length_eq_zero_iff.mp len]
      exact ⟨a, rfl⟩
  | succ fuel ih =>
    by_cases hs : seats.length < 2
    · cases seats with
      | nil => simp at hp
      | cons a tail =>
        have len : tail.length = 0 := by simp only [List.length_cons] at hs; omega
        rw [List.length_eq_zero_iff.mp len]
        exact ⟨a, rfl⟩
    · obtain ⟨a, rest, step⟩ := circleDelete_exists (q := q) (by omega : 2 ≤ seats.length)
      have len := (circleDelete_partition step).length_eq
      simp only [List.length_cons] at len
      obtain ⟨last, hl⟩ := ih rest (by omega) (by omega)
      exact ⟨last, by simpa [circleRun, step] using hl⟩

/-- The unwrapped part of a sweep consists of one victim after each group of q−1 living seats. -/
theorem circleRun_sweep (q : ℕ) (hq : 2 ≤ q) (blocks : List (List α × α))
    (valid : ∀ b ∈ blocks, b.1.length = q-1) (tail : List α) :
    circleRun q blocks.length (blocks.flatMap (fun b ↦ b.1 ++ [b.2]) ++ tail) =
      (blocks.map Prod.snd, tail ++ blocks.flatMap Prod.fst) := by
  induction blocks generalizing tail with
  | nil => simp [circleRun]
  | cons b blocks ih =>
    obtain ⟨left,a⟩ := b
    let right := blocks.flatMap (fun b ↦ b.1 ++ [b.2]) ++ tail
    have len : left.length = q-1 := valid (left,a) (by simp)
    have big : 2 ≤ (left ++ a :: right).length := by simp [len]; omega
    have idx : (q-1) % (left ++ a :: right).length = left.length := by
      rw [Nat.mod_eq_of_lt (by simp [len]), len]
    have step := circleDelete_of_split q left right a big idx
    have run := ih (fun b hb ↦ valid b (by simp [hb])) (tail ++ left)
    simp only [List.length_cons, List.flatMap_cons, List.map_cons]
    rw [List.append_assoc]
    change circleRun q (blocks.length+1) ((left ++ [a]) ++ right) = _
    rw [show (left ++ [a]) ++ right = left ++ a :: right by simp [List.append_assoc]]
    simp [circleRun, step, right, List.append_assoc, run]

end CircleElimination

/-- Consecutive numbered blocks before the first wrap. Each pair records survivors, then victim. -/
def numberedSweepBlocks (q : ℕ) : ℕ → ℕ → List (List ℕ × ℕ)
  | 0, _ => []
  | m+1, offset =>
    (List.range' (offset+1) (q-1), offset+q) :: numberedSweepBlocks q m (offset+q)

private theorem numberedSweepBlocks_spec (q m offset : ℕ) :
    (numberedSweepBlocks q m offset).length = m ∧
    ∀ b ∈ numberedSweepBlocks q m offset, b.1.length = q-1 := by
  induction m generalizing offset with
  | zero => simp [numberedSweepBlocks]
  | succ m ih =>
    simp [numberedSweepBlocks, (ih (offset+q)).1]
    intro a b hab
    exact (ih (offset+q)).2 (a,b) hab

private theorem numberedSweepBlocks_pack (q m offset : ℕ) (hq : 2 ≤ q) :
    (numberedSweepBlocks q m offset).flatMap (fun b ↦ b.1 ++ [b.2]) =
      List.range' (offset+1) (q*m) := by
  induction m generalizing offset with
  | zero => simp [numberedSweepBlocks]
  | succ m ih =>
    simp only [numberedSweepBlocks, List.flatMap_cons]
    have e : List.range' (offset+1) (q-1) ++ [offset+q] = List.range' (offset+1) q := by
      have eq : q-1+1 = q := by omega
      have nxt : offset+1+(q-1) = offset+q := by omega
      simpa only [eq, nxt] using (List.range'_1_concat (s := offset+1) (n := q-1)).symm
    rw [e, ih, Nat.mul_succ, Nat.add_comm (q*m) q, ← List.range'_append_1]
    congr 2
    omega

/-- After deleting exactly the first-sweep victims, counting resumes on the unscanned tail,
then on the survivors of the completed blocks in their original order. -/
theorem circleRun_firstSweep (q N : ℕ) (hq : 2 ≤ q) :
    let blocks := numberedSweepBlocks q (N/q) 0
    circleRun q (N/q) (List.range' 1 N) =
      (blocks.map Prod.snd, List.range' (q*(N/q)+1) (N%q) ++ blocks.flatMap Prod.fst) := by
  dsimp
  have spec := numberedSweepBlocks_spec q (N/q) 0
  have h := circleRun_sweep q hq _ spec.2 (List.range' (q*(N/q)+1) (N%q))
  rw [spec.1, numberedSweepBlocks_pack q (N/q) 0 hq] at h
  have pack : List.range' 1 (q*(N/q)) ++ List.range' (q*(N/q)+1) (N%q) =
      List.range' 1 N := by
    rw [Nat.add_comm (q*(N/q)) 1, List.range'_append_1, Nat.add_comm, Nat.mod_add_div]
  rw [pack] at h
  exact h

private theorem numberedSweepBlocks_victims (q m offset : ℕ) :
    (numberedSweepBlocks q m offset).map Prod.snd = List.range' (offset+q) m q := by
  induction m generalizing offset with
  | zero => rfl
  | succ m ih =>
    rw [List.range'_succ]
    simp [numberedSweepBlocks, ih]

/-- For the original numbering, every first-pass victim is a multiple of q, in ascending order. -/
theorem circleRun_firstSweep_victims (q N : ℕ) (hq : 2 ≤ q) :
    (circleRun q (N/q) (List.range' 1 N)).1 = List.range' q (N/q) q := by
  rw [circleRun_firstSweep q N hq]
  simpa using numberedSweepBlocks_victims q (N/q) 0

/-- The two small wrap obstructions persist in the full elimination histories. -/
theorem circleRun_wrap_obstruction :
    circleRun 3 3 (List.range' 1 4) = ([3,2,4],[1]) ∧
    circleRun 3 4 (List.range' 1 5) = ([3,1,5,2],[4]) := by decide

private theorem firstSweepSeat_indexed {q a t : ℕ} (hq : 2 ≤ q) (tp : 0 < t)
    (tq : t < q) : firstSweepSeat q ((q-1)*a+t) = q*a+t := by
  have mod : (q*a+t)%q = t := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt tq]
  have div : (q*a+t)/q = a := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega : 0 < q),
      Nat.div_eq_of_lt tq, zero_add]
  have rank : firstSweepCount q (q*a+t) = (q-1)*a+t := by
    rw [firstSweepCount_eq, div]
    have eq : q*a = (q-1)*a+a := by
      conv_lhs => rw [show q = (q-1)+1 by omega, Nat.add_mul, one_mul]
    omega
  rw [← rank]
  exact firstSweepSeat_count hq (by omega)

private theorem firstSweepSeat_map_range {q a t len : ℕ} (hq : 2 ≤ q)
    (pos : 0 < t) (last : t+len ≤ q) :
    (List.range' ((q-1)*a+t) len).map (firstSweepSeat q) = List.range' (q*a+t) len := by
  induction len generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.range'_succ, List.map_cons, firstSweepSeat_indexed hq pos (by omega)]
    exact congrArg (List.cons (q*a+t)) (by
      simpa only [Nat.add_assoc] using ih (t := t+1) (by omega) (by omega))

private theorem numberedSweepBlocks_kept (q m a : ℕ) (hq : 2 ≤ q) :
    (numberedSweepBlocks q m (q*a)).flatMap Prod.fst =
      (List.range' ((q-1)*a+1) ((q-1)*m)).map (firstSweepSeat q) := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    simp only [numberedSweepBlocks, List.flatMap_cons]
    have one : (List.range' ((q-1)*a+1) (q-1)).map (firstSweepSeat q) =
        List.range' (q*a+1) (q-1) := firstSweepSeat_map_range hq (by omega) (by omega)
    rw [← Nat.mul_succ q a, ih (a+1), Nat.mul_succ (q-1) m,
      Nat.add_comm ((q-1)*m) (q-1), ← List.range'_append_1, List.map_append, one]
    rw [show (q-1)*(a+1)+1 = (q-1)*a+1+(q-1) by rw [Nat.mul_succ]; omega]

/-- Remap the whole post-sweep circle by rank, retaining the head as the next to count. -/
def sweepResumeRanks (q N : ℕ) : List ℕ :=
  List.range' ((q-1)*(N/q)+1) (N%q) ++ List.range' 1 ((q-1)*(N/q))

theorem circleRun_firstSweep_by_rank (q N : ℕ) (hq : 2 ≤ q) :
    circleRun q (N/q) (List.range' 1 N) =
      (List.range' q (N/q) q, (sweepResumeRanks q N).map (firstSweepSeat q)) := by
  have lt := Nat.mod_lt N (by omega : 0 < q)
  apply Prod.ext
  · exact circleRun_firstSweep_victims q N hq
  · rw [circleRun_firstSweep q N hq]
    have htail := firstSweepSeat_map_range (a := N/q) (t := 1) (len := N%q)
      hq (by omega) (by omega)
    have kept := numberedSweepBlocks_kept q (N/q) 0 hq
    simp only [Nat.mul_zero, Nat.zero_add] at kept
    simp [sweepResumeRanks, htail, kept]

/-- Stopping and resuming yields the same chronology as using the combined fuel. -/
theorem circleRun_add {α : Type*} (q m n : ℕ) (seats : List α) :
    let first := circleRun q m seats
    let later := circleRun q n first.2
    circleRun q (m+n) seats = (first.1 ++ later.1, later.2) := by
  induction m generalizing seats with
  | zero => simp [circleRun]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [circleRun]
    rcases eq : circleDelete q seats with _ | ⟨a, rest⟩
    · cases n <;> simp [circleRun, eq]
    · simp [ih rest]

/-- A whole later trace is transported, with the rotated rank list retaining the counting cursor. -/
theorem circleRun_after_firstSweep (q N fuel : ℕ) (hq : 2 ≤ q) :
    let later := circleRun q fuel (sweepResumeRanks q N)
    circleRun q (N/q+fuel) (List.range' 1 N) =
      (List.range' q (N/q) q ++ later.1.map (firstSweepSeat q),
        later.2.map (firstSweepSeat q)) := by
  rw [circleRun_add, circleRun_firstSweep_by_rank q N hq]
  simp only [circleRun_map]

/-- Equal initial odd reads and equal wrap remainders do not determine the second post-sweep victim. -/
theorem equal_wrap_remainders_different_later_victims :
    4 % 3 = 7 % 3 ∧ FirstSweepSurvivor 3 4 3 4 ∧ FirstSweepSurvivor 3 7 3 4 ∧
      (circleRun 3 2 (sweepResumeRanks 3 4)).1.map (firstSweepSeat 3) = [2,4] ∧
      (circleRun 3 2 (sweepResumeRanks 3 7)).1.map (firstSweepSeat 3) = [2,7] := by
  unfold FirstSweepSurvivor
  decide

/-- The resumed ranks are a rotation of 1,…,N−⌊N/q⌋, with no missing or repeated ranks. -/
theorem sweepResumeRanks_perm (q N : ℕ) (hq : 2 ≤ q) :
    (sweepResumeRanks q N).Perm (List.range' 1 (N-N/q)) := by
  let m := N/q
  let r := N%q
  let c := (q-1)*m
  change (List.range' (c+1) r ++ List.range' 1 c).Perm _
  have swap : (List.range' (c+1) r ++ List.range' 1 c).Perm
      (List.range' 1 c ++ List.range' (c+1) r) := List.perm_append_comm
  have net : c+r = N-N/q := by
    have n := Nat.mod_add_div N q
    have split : q*m = c+m := by
      dsimp [c]
      conv_lhs => rw [show q = (q-1)+1 by omega, Nat.add_mul, one_mul]
    change r + q*m = N at n
    change c+r = N-m
    omega
  simpa only [Nat.add_comm c 1, List.range'_append_1, net] using swap

/-- A sweep visiting at least one victim strictly reduces the next circle, independently of its cursor. -/
theorem sweepResumeRanks_shorter (q N : ℕ) (hq : 2 ≤ q) (start : q ≤ N) :
    (sweepResumeRanks q N).length < N := by
  have len := (sweepResumeRanks_perm q N hq).length_eq
  simp at len
  have h : 0 < N/q := Nat.div_pos start (by omega)
  omega

/-- The same shift by two works in every full report-three sweep. -/
theorem firstSweepSeat_three_shift_two (r : ℕ) :
    firstSweepSeat 3 (r+2) = JosephusW.jnext r+2 := by
  unfold firstSweepSeat JosephusW.jnext
  omega

/-- Number of deletions in k literal sweeps starting with 3^k*b seats. -/
def alignedThreeFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, b => 3^k*b + alignedThreeFuel k (2*b)

def liftThreeRank : ℕ → ℕ → ℕ
  | 0, r => r
  | k+1, r => firstSweepSeat 3 (liftThreeRank k r)

/-- In a circle of size 3^k*b the cursor starts at the first survivor after every entire sweep. -/
theorem circleRun_alignedThree (k b : ℕ) :
    (circleRun 3 (alignedThreeFuel k b) (List.range' 1 (3^k*b))).2 =
      (List.range' 1 (2^k*b)).map (liftThreeRank k) := by
  induction k generalizing b with
  | zero => simp [alignedThreeFuel, circleRun, liftThreeRank]
  | succ k ih =>
    let n := 3^k*b
    have form : 3^(k+1)*b = 3*n := by dsimp [n]; rw [pow_succ]; ring
    have dn : (3*n)/3 = n := by omega
    have mn : (3*n)%3 = 0 := by omega
    have ranks : sweepResumeRanks 3 (3*n) = List.range' 1 (2*n) := by
      simp [sweepResumeRanks, dn, mn]
    have e := congrArg Prod.snd (circleRun_after_firstSweep 3 (3*n)
      (alignedThreeFuel k (2*b)) (by decide))
    rw [dn, ranks] at e
    have n2 : 2*n = 3^k*(2*b) := by dsimp [n]; ring
    rw [form, alignedThreeFuel]
    rw [e, n2, ih, List.map_map]
    have size : 2^k*(2*b) = 2^(k+1)*b := by rw [pow_succ]; ring
    rw [size]
    rfl

/-- Both coordinate changes now compose without adding a new correction at each sweep. -/
theorem liftThreeRank_shift_two (k r : ℕ) :
    liftThreeRank k (r+2) = JnextC.jiter k r+2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [liftThreeRank, ih, firstSweepSeat_three_shift_two]
    rfl

/-- On the all-odd congruence class, the literal k-sweep survivor list decodes to Collatz time 2k. -/
theorem circleRun_alignedThree_collatz_mem {k b r : ℕ} (fits : r+2 ≤ 2^k*b)
    (oddPrefix : 2^k ∣ r+1) :
    citer (2*k) r+2 ∈ (circleRun 3 (alignedThreeFuel k b) (List.range' 1 (3^k*b))).2 := by
  rw [circleRun_alignedThree]
  apply List.mem_map.mpr
  refine ⟨r+2, List.mem_range'.mpr ⟨r+1, by omega, by omega⟩, ?_⟩
  rw [liftThreeRank_shift_two, JnextC.jiter_eq_citer_two_mul_of_dvd k r oddPrefix]

/-- The chosen fuel is exactly the drop in cardinality after k complete sweeps. -/
theorem alignedThreeFuel_eq (k b : ℕ) :
    alignedThreeFuel k b = 3^k*b - 2^k*b := by
  induction k generalizing b with
  | zero => simp [alignedThreeFuel]
  | succ k ih =>
    have le := Nat.mul_le_mul_right (2*b) (Nat.pow_le_pow_left (by decide : 2 ≤ 3) k)
    have e₂ : 2^k*(2*b) = 2^(k+1)*b := by rw [pow_succ]; ring
    have e₃ : 3^(k+1)*b = 3^k*b + 3^k*(2*b) := by rw [pow_succ]; ring
    rw [alignedThreeFuel, ih, e₃, ← e₂]
    omega

/-- At zero-based survivor index r+1, the original seat is the shifted rounding iterate. -/
theorem circleRun_alignedThree_at_rank {k b r : ℕ} (fits : r+2 ≤ 2^k*b) :
    (circleRun 3 (alignedThreeFuel k b) (List.range' 1 (3^k*b))).2[r+1]? =
      some (JnextC.jiter k r+2) := by
  rw [circleRun_alignedThree, List.getElem?_map,
    List.getElem?_range' (by omega : r+1 < 2^k*b)]
  simpa [show 1+(r+1) = r+2 by omega] using congrArg some (liftThreeRank_shift_two k r)

/-- Explicit standard-time readout at that rank, under the all-odd-prefix hypothesis. -/
theorem circleRun_alignedThree_collatz_at_rank {k b r : ℕ} (fits : r+2 ≤ 2^k*b)
    (oddPrefix : 2^k ∣ r+1) :
    (circleRun 3 (alignedThreeFuel k b) (List.range' 1 (3^k*b))).2[r+1]? =
      some (citer (2*k) r+2) := by
  rw [circleRun_alignedThree_at_rank fits, JnextC.jiter_eq_citer_two_mul_of_dvd k r oddPrefix]

/-- Two aligned sweeps do not ensure the Collatz readout without the odd-prefix hypothesis. -/
theorem circleRun_alignedThree_readout_counterexample :
    (circleRun 3 (alignedThreeFuel 2 1) (List.range' 1 9)).2[2]? =
      some 5 ∧ citer 4 1+2 = 6 := by decide

/-- Each sweep in one sufficiently large circle reads the corresponding even clock time.
The rank is fixed, not the original seat occupying it. -/
theorem circleRun_one_circle_reads_collatz {K j b r : ℕ} (hj : j ≤ K)
    (fits : r+2 ≤ 2^K*b) (oddPrefix : 2^K ∣ r+1) :
    let rest := 3^(K-j)*b
    (circleRun 3 (alignedThreeFuel j rest) (List.range' 1 (3^K*b))).2[r+1]? =
      some (citer (2*j) r+2) := by
  let d := K-j
  have eq : K = j+d := by dsimp [d]; omega
  have init : 3^K*b = 3^j*(3^d*b) := by rw [eq, pow_add, mul_assoc]
  have size : 2^K*b ≤ 2^j*(3^d*b) := by
    rw [eq, pow_add, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _))
  have div : 2^j ∣ 2^K := by rw [eq, pow_add]; exact dvd_mul_right _ _
  dsimp
  rw [show K-j = d by rfl, init]
  exact circleRun_alignedThree_collatz_at_rank (fits.trans size) (div.trans oddPrefix)

example :
    (circleRun 3 (alignedThreeFuel 0 18) (List.range' 1 18)).2[4]? = some 5 ∧
      (circleRun 3 (alignedThreeFuel 1 6) (List.range' 1 18)).2[4]? = some 7 ∧
      (circleRun 3 (alignedThreeFuel 2 2) (List.range' 1 18)).2[4]? = some 10 := by decide

/-- Decode the next accelerated state from the unshifted seat of a report-three read. -/
def threeSweepDecode (z : ℕ) : ℕ := if z % 3 = 0 then z/3 else z

/-- The same seat determines whether this read consumed one or two standard steps. -/
def threeSweepClock (z : ℕ) : ℕ := if z % 3 = 0 then 1 else 2

theorem threeSweepDecode_jnext (x : ℕ) :
    threeSweepDecode (JosephusW.jnext x) = Tc x ∧
      threeSweepClock (JosephusW.jnext x) = 1 + x%2 := by
  have j := JnextC.two_jnext x
  by_cases even : x%2 = 0
  · have eq : JosephusW.jnext x = 3*(x/2) := by omega
    rw [eq]
    simp [threeSweepDecode, threeSweepClock, Tc, even]
  · have odd : x%2 = 1 := by omega
    have mod : JosephusW.jnext x % 3 = 2 := by omega
    rw [threeSweepDecode, threeSweepClock, mod, ite_eq_right (by decide), ite_eq_right (by decide)]
    simp [Tc, odd, JosephusW.jnext]

theorem undo_jiter (k x : ℕ) : Josephus32.iter k (JnextC.jiter k x) = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Josephus32.iter k (Josephus32.step (JosephusW.jnext (JnextC.jiter k x))) = x
    rw [JnextC.josephus_step_jnext, ih]

/-- Undo the j older round compressions on the original seat, including the common shift by two. -/
def threeSweepUnlift (j seat : ℕ) : ℕ := Josephus32.iter j (seat-2)

theorem threeSweepUnlift_next (j x : ℕ) :
    threeSweepUnlift j (JnextC.jiter (j+1) x+2) = JosephusW.jnext x := by
  unfold threeSweepUnlift
  rw [Nat.add_sub_cancel]
  have eq := JnextC.jiter_add_steps j 1 x
  rw [Nat.add_comm 1 j] at eq
  rw [← eq, undo_jiter]
  rfl

private theorem accelerated_seat_budget (j x : ℕ) :
    TcIter j x+2 ≤ 2^j*(x+2) := by
  induction j with
  | zero => simp [TcIter]
  | succ j ih =>
    have h : Tc (TcIter j x)+2 ≤ 2*(TcIter j x+2) := by
      unfold Tc
      split <;> omega
    rw [TcIter_succ, pow_succ, mul_comm (2^j) 2, mul_assoc]
    exact h.trans (Nat.mul_le_mul_left _ ih)

/-- On one physical aligned circle, the seat read after each round gives the next
accelerated state and its exact standard clock increment. The queried rank moves with the state. -/
theorem circleRun_adaptive_reads_collatz (K x j : ℕ) (hj : j < K) :
    let rest := 3^(K-(j+1))*(x+2)
    let seats := (circleRun 3 (alignedThreeFuel (j+1) rest) (List.range' 1 (3^K*(x+2)))).2
    ∃ s, seats[TcIter j x+1]? = some s ∧
      threeSweepDecode (threeSweepUnlift j s) = citer (j+1+oddCount (j+1) x) x ∧
      threeSweepClock (threeSweepUnlift j s) = 1 + TcIter j x % 2 := by
  let r := TcIter j x
  let d := K-(j+1)
  have init : 3^K*(x+2) = 3^(j+1)*(3^d*(x+2)) := by
    rw [← mul_assoc, ← pow_add]
    congr 2
    dsimp [d]
    omega
  have power : 2^j ≤ 2^(j+1)*3^d := by
    have h₁ : 0 < 2*3^d := by positivity
    rw [pow_succ, mul_assoc]
    exact Nat.le_mul_of_pos_right _ h₁
  have fit : r+2 ≤ 2^(j+1)*(3^d*(x+2)) := by
    rw [← mul_assoc]
    exact (accelerated_seat_budget j x).trans (Nat.mul_le_mul_right _ power)
  refine ⟨JnextC.jiter (j+1) r+2, ?_, ?_, ?_⟩
  · rw [init]
    exact circleRun_alignedThree_at_rank fit
  · rw [threeSweepUnlift_next, (threeSweepDecode_jnext r).1,
      ← TcIter_succ, TcIter_eq_citer]
  · rw [threeSweepUnlift_next]
    exact (threeSweepDecode_jnext r).2

/-- The adaptive read has a canonical seat, not merely an existential witness:
at round j, the survivor at rank TcIter j x+1 is exactly the lift
JnextC.jiter (j+1) (TcIter j x)+2. Its unlifted decode and clock are stated alongside. -/
theorem circleRun_adaptive_reads_collatz_explicit (K x j : ℕ) (hj : j < K) :
    let rest := 3^(K-(j+1))*(x+2)
    let seats := (circleRun 3 (alignedThreeFuel (j+1) rest) (List.range' 1 (3^K*(x+2)))).2
    seats[TcIter j x+1]? = some (JnextC.jiter (j+1) (TcIter j x)+2) ∧
      threeSweepDecode (threeSweepUnlift j (JnextC.jiter (j+1) (TcIter j x)+2)) =
        citer (j+1+oddCount (j+1) x) x ∧
      threeSweepClock (threeSweepUnlift j (JnextC.jiter (j+1) (TcIter j x)+2)) =
        1 + TcIter j x % 2 := by
  let r := TcIter j x
  let d := K-(j+1)
  have init : 3^K*(x+2) = 3^(j+1)*(3^d*(x+2)) := by
    rw [← mul_assoc, ← pow_add]
    congr 2
    dsimp [d]
    omega
  have power : 2^j ≤ 2^(j+1)*3^d := by
    have h₁ : 0 < 2*3^d := by positivity
    rw [pow_succ, mul_assoc]
    exact Nat.le_mul_of_pos_right _ h₁
  have budget : TcIter j x+2 ≤ 2^j*(x+2) := by
    clear K hj r d init power
    induction j with
    | zero => simp [TcIter]
    | succ j ih =>
      have h : Tc (TcIter j x)+2 ≤ 2*(TcIter j x+2) := by
        unfold Tc
        split <;> omega
      rw [TcIter_succ, pow_succ, mul_comm (2^j) 2, mul_assoc]
      exact h.trans (Nat.mul_le_mul_left _ ih)
  have fit : r+2 ≤ 2^(j+1)*(3^d*(x+2)) := by
    rw [← mul_assoc]
    exact budget.trans (Nat.mul_le_mul_right _ power)
  refine ⟨?_, ?_, ?_⟩
  · rw [init]
    exact circleRun_alignedThree_at_rank fit
  · rw [threeSweepUnlift_next, (threeSweepDecode_jnext r).1,
      ← TcIter_succ, TcIter_eq_citer]
  · rw [threeSweepUnlift_next]
    exact (threeSweepDecode_jnext r).2

set_option maxRecDepth 8192 in
/-- One 135-seat circle, sampled after 45, 75, and 85 eliminations at orbit-adaptive ranks.
From x=3 the accelerated states are 3 → 5 → 8 → 4; the clock values 2,2,1
record the standard-step gaps (odd, odd, even). This is a concrete mixed-parity
realization of `circleRun_adaptive_reads_collatz`, not just an abstract capacity bound. -/
theorem circleRun_135_reads_mixed_prefix :
    let s₀ := (circleRun 3 (alignedThreeFuel 1 45) (List.range' 1 135)).2[4]?
    let s₁ := (circleRun 3 (alignedThreeFuel 2 15) (List.range' 1 135)).2[6]?
    let s₂ := (circleRun 3 (alignedThreeFuel 3 5) (List.range' 1 135)).2[9]?
    s₀ = some 7 ∧ s₁ = some 14 ∧ s₂ = some 29 ∧
    threeSweepDecode (threeSweepUnlift 0 7) = 5 ∧
    threeSweepClock (threeSweepUnlift 0 7) = 2 ∧
    threeSweepDecode (threeSweepUnlift 1 14) = 8 ∧
    threeSweepClock (threeSweepUnlift 1 14) = 2 ∧
    threeSweepDecode (threeSweepUnlift 2 29) = 4 ∧
    threeSweepClock (threeSweepUnlift 2 29) = 1 := by
  decide
set_option maxRecDepth 8192 in
example : (circleRun 3 (alignedThreeFuel 3 5) (List.range' 1 135)).2[9]? = some 29 ∧
    threeSweepDecode (threeSweepUnlift 2 29) = 4 ∧ threeSweepClock (threeSweepUnlift 2 29) = 1 := by
  decide

/-- A decoder that never calls Collatz: choose the next rank from the previous read,
undo earlier rank changes, and accumulate the standard time read from the new seat. -/
def circleClockTrace (K x : ℕ) : ℕ → Option (ℕ × ℕ)
  | 0 => some (x, 0)
  | j+1 =>
    match circleClockTrace K x j with
    | none => none
    | some (r, time) =>
      let rest := 3^(K-(j+1))*(x+2)
      let seats := (circleRun 3 (alignedThreeFuel (j+1) rest) (List.range' 1 (3^K*(x+2)))).2
      seats[r+1]?.map fun s =>
        let z := threeSweepUnlift j s
        (threeSweepDecode z, time + threeSweepClock z)

theorem circleClockTrace_spec {K x j : ℕ} (h : j ≤ K) :
    circleClockTrace K x j = some (citer (j+oddCount j x) x, j+oddCount j x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have lt : j < K := by omega
    have prev := ih (Nat.le_of_lt lt)
    rw [← TcIter_eq_citer] at prev
    obtain ⟨s, seat, read, clock⟩ := circleRun_adaptive_reads_collatz K x j lt
    simp only [circleClockTrace, prev]
    rw [seat]
    simp only [Option.map_some, read, clock]
    have bit : (if TcIter j x % 2 = 0 then 0 else 1) = TcIter j x % 2 := by
      split <;> omega
    have time : j+1+oddCount (j+1) x = j+oddCount j x+(1+TcIter j x % 2) := by
      rw [oddCount_succ, bit]
      omega
    exact congrArg (fun t ↦ some (citer (j+1+oddCount (j+1) x) x, t)) time.symm

set_option maxRecDepth 8192 in
/-- In the 135-seat circle, the third read takes an even step after two odd reads. -/
theorem circleClockTrace_mixed_example :
    circleClockTrace 3 3 3 = some (4,5) := by decide

/-- At the same complete sweep, increasing the aligned initial circle only appends survivors.
Original seat labels and their order in the shorter circle are unchanged. -/
theorem circleRun_alignedThree_prefix (k b c : ℕ) (le : b ≤ c) :
    ((circleRun 3 (alignedThreeFuel k c) (List.range' 1 (3^k*c))).2).take (2^k*b) =
      (circleRun 3 (alignedThreeFuel k b) (List.range' 1 (3^k*b))).2 := by
  rw [circleRun_alignedThree, circleRun_alignedThree, ← List.map_take,
    List.take_range'_of_length_ge (Nat.mul_le_mul_left _ le)]

/-- A seat gives the entire standard-time block after the current state:
either one even step, or the odd step's intermediate even state and its half. -/
def threeSweepPhaseBlock (z : ℕ) : List ℕ :=
  if z % 3 = 0 then [z/3] else [2*z, z]

theorem threeSweepPhaseBlock_jnext (x : ℕ) :
    threeSweepPhaseBlock (JosephusW.jnext x) =
      if x%2 = 0 then [collatz x] else [collatz x, collatz (collatz x)] := by
  have j := JnextC.two_jnext x
  by_cases even : x%2 = 0
  · have eq : JosephusW.jnext x = 3*(x/2) := by omega
    rw [eq]
    simp [threeSweepPhaseBlock, collatz_even even, even]
  · have odd : x%2 = 1 := by omega
    have mod : JosephusW.jnext x % 3 = 2 := by omega
    have first : 2*JosephusW.jnext x = collatz x := by rw [j, collatz_odd odd, odd]
    rw [threeSweepPhaseBlock, mod, ite_eq_right (by decide), ite_eq_right even,
      first, JnextC.jnext_odd x odd]

/-- At horizon extension, the entire smaller survivor list is an initial segment at every
shared sweep. This is independent of any decoded Collatz values. -/
theorem circleRun_horizon_prefix (K L j x : ℕ) (h : j ≤ K) (hle : K ≤ L) :
    let small := 3^(K-j)*(x+2)
    let big := 3^(L-j)*(x+2)
    ((circleRun 3 (alignedThreeFuel j big) (List.range' 1 (3^L*(x+2)))).2).take (2^j*small) =
      (circleRun 3 (alignedThreeFuel j small) (List.range' 1 (3^K*(x+2)))).2 := by
  have rebase (H : ℕ) (hj : j ≤ H) :
      3^H*(x+2) = 3^j*(3^(H-j)*(x+2)) := by
    rw [← mul_assoc, ← pow_add, Nat.add_comm j, Nat.sub_add_cancel hj]
  dsimp only
  rw [rebase L (h.trans hle), rebase K h]
  exact circleRun_alignedThree_prefix j _ _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)))

/-- Independent of the horizon: the eventual array of original seats after j whole sweeps. -/
def stableThreeSeat (j rank : ℕ) : ℕ := liftThreeRank j (rank+1)

theorem stableThreeSeat_realized {j b rank : ℕ} (h : rank < 2^j*b) :
    (circleRun 3 (alignedThreeFuel j b) (List.range' 1 (3^j*b))).2[rank]? =
      some (stableThreeSeat j rank) := by
  rw [circleRun_alignedThree]
  simp [stableThreeSeat, h, Nat.add_comm]

/-- The infinite cursor is defined from the stable survivor rankings only, with no circle-size
parameter, no Collatz test and no clock oracle. Each node emits a finite standard-time block. -/
def stableThreeCursor (x : ℕ) : ℕ → ℕ
  | 0 => x
  | j+1 => threeSweepDecode (threeSweepUnlift j (stableThreeSeat (j+1) (stableThreeCursor x j+1)))

theorem stableThreeCursor_eq (x j : ℕ) : stableThreeCursor x j = TcIter j x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [stableThreeCursor, ih]
    have eq : stableThreeSeat (j+1) (TcIter j x+1) = JnextC.jiter (j+1) (TcIter j x)+2 := by
      unfold stableThreeSeat
      exact liftThreeRank_shift_two _ _
    rw [eq, threeSweepUnlift_next, (threeSweepDecode_jnext _).1, TcIter_succ]

def stableThreeBlock (x j : ℕ) : List ℕ :=
  threeSweepPhaseBlock (threeSweepUnlift j (stableThreeSeat (j+1) (stableThreeCursor x j+1)))

theorem stableThreeBlock_eq (x j : ℕ) :
    stableThreeBlock x j =
      if TcIter j x%2 = 0 then [collatz (TcIter j x)]
      else [collatz (TcIter j x), collatz (collatz (TcIter j x))] := by
  unfold stableThreeBlock stableThreeSeat
  rw [stableThreeCursor_eq, liftThreeRank_shift_two, threeSweepUnlift_next,
    threeSweepPhaseBlock_jnext]

/-- Read a standard-time phase directly from a stable survivor seat. Index zero is the
first standard step after the cursor; index one exists exactly on an odd block. -/
theorem stableThreeBlock_get (x j i : ℕ) (h : i < (stableThreeBlock x j).length) :
    (stableThreeBlock x j)[i]? = some (citer (j+oddCount j x+i+1) x) := by
  have t := TcIter_eq_citer j x
  rw [stableThreeBlock_eq] at h ⊢
  by_cases he : TcIter j x%2 = 0
  · rw [ite_eq_left he] at h ⊢
    have eq : i = 0 := by simpa using h
    subst i
    have a : collatz (TcIter j x) = citer (j+oddCount j x+1) x := by
      rw [t, Nat.add_comm (j+oddCount j x) 1]
      exact citer_add 1 (j+oddCount j x) x
    simpa using congrArg some a
  · rw [ite_eq_right he] at h ⊢
    have lt : i < 2 := by simpa using h
    have a : collatz (TcIter j x) = citer (j+oddCount j x+1) x := by
      rw [t, Nat.add_comm (j+oddCount j x) 1]
      exact citer_add 1 (j+oddCount j x) x
    have b : collatz (collatz (TcIter j x)) = citer (j+oddCount j x+1+1) x := by
      rw [a, Nat.add_comm (j+oddCount j x+1) 1]
      exact citer_add 1 (j+oddCount j x+1) x
    have eq : i = 0 ∨ i = 1 := by omega
    rcases eq with rfl | rfl
    · simpa using congrArg some a
    · simpa using congrArg some b

theorem stableThreeBlock_length (x j : ℕ) :
    (stableThreeBlock x j).length = 1 + (if TcIter j x%2 = 0 then 0 else 1) := by
  rw [stableThreeBlock_eq]
  split <;> rfl

/-- Every positive standard time belongs to one of the geometrically read blocks. -/
theorem stableThreeBlock_covers (x t : ℕ) (pos : 0 < t) :
    ∃ j i : ℕ, j < t ∧ i < (stableThreeBlock x j).length ∧
      t = j+oddCount j x+i+1 ∧ (stableThreeBlock x j)[i]? = some (citer t x) := by
  let T := fun j : ℕ => j+oddCount j x
  have hits : ∃ k, t ≤ T k := ⟨t, by dsimp [T]; omega⟩
  obtain ⟨j, eq⟩ : ∃ j, Nat.find hits = j+1 := by
    have h := Nat.find_spec hits
    cases e : Nat.find hits with
    | zero =>
      rw [e] at h
      simp [T, oddCount] at h
      omega
    | succ j => exact ⟨j, rfl⟩
  have hi := Nat.find_spec hits
  rw [eq] at hi
  have min := Nat.find_min hits (show j < Nat.find hits by omega)
  have lo : T j < t := by omega
  have step : T (j+1) = T j+(stableThreeBlock x j).length := by
    simp only [T, stableThreeBlock_length, oddCount_succ]
    omega
  let i := t-(T j+1)
  have lt : i < (stableThreeBlock x j).length := by dsimp [i]; omega
  have time : t = T j+i+1 := by dsimp [i]; omega
  have bound : j < t := by dsimp [T] at lo; omega
  refine ⟨j, i, bound, lt, time, ?_⟩
  have get := stableThreeBlock_get x j i lt
  rw [time]
  exact get

/-- The stable cursor's standard-time block is realized by a literal seat in every
sufficiently large aligned circle. No equality of decoded values is used to compare seats. -/
theorem stableThreeBlock_realized {x j K : ℕ} (h : j < K) :
    let b := 3^(K-(j+1))*(x+2)
    let seats := (circleRun 3 (alignedThreeFuel (j+1) b) (List.range' 1 (3^K*(x+2)))).2
    ∃ s, seats[stableThreeCursor x j+1]? = some s ∧
      threeSweepPhaseBlock (threeSweepUnlift j s) = stableThreeBlock x j := by
  obtain ⟨s, hs, _, _⟩ := circleRun_adaptive_reads_collatz K x j h
  have rebase : 3^K*(x+2) = 3^(j+1)*(3^(K-(j+1))*(x+2)) := by
    rw [← mul_assoc, ← pow_add, Nat.add_comm (j+1), Nat.sub_add_cancel (by omega : j+1 ≤ K)]
  have hs' := hs
  rw [rebase, circleRun_alignedThree] at hs'
  have fits : TcIter j x + 1 < 2^(j+1)*(3^(K-(j+1))*(x+2)) := by
    by_contra! no
    rw [List.getElem?_map, List.getElem?_eq_none (by simpa using no)] at hs'
    cases hs'
  have seat := stableThreeSeat_realized (j := j+1) (rank := TcIter j x+1) fits
  rw [← rebase, hs] at seat
  have id : s = stableThreeSeat (j+1) (TcIter j x+1) := Option.some.inj seat
  refine ⟨s, ?_, ?_⟩
  · simpa only [stableThreeCursor_eq] using hs
  · rw [id, stableThreeBlock, stableThreeCursor_eq]

/-- At every positive standard time, one literal survivor read in every sufficiently
large aligned horizon realizes the state, including the intermediate even number of an odd step. -/
theorem circleRun_realizes_every_standard_time (x t : ℕ) (ht : 0 < t) :
    ∃ j i : ℕ, j < t ∧ t = j+oddCount j x+i+1 ∧
      ∀ K > j,
        let b := 3^(K-(j+1))*(x+2)
        let seats := (circleRun 3 (alignedThreeFuel (j+1) b) (List.range' 1 (3^K*(x+2)))).2
        ∃ s, seats[stableThreeCursor x j+1]? = some s ∧
          (threeSweepPhaseBlock (threeSweepUnlift j s))[i]? = some (citer t x) := by
  obtain ⟨j, i, bound, _, clock, state⟩ := stableThreeBlock_covers x t ht
  refine ⟨j, i, bound, clock, fun K h ↦ ?_⟩
  obtain ⟨s, seat, phase⟩ := stableThreeBlock_realized (x := x) (K := K) h
  exact ⟨s, seat, phase ▸ state⟩

theorem stableThreeBlock_example : stableThreeBlock 3 0 = [10,5] ∧ stableThreeBlock 3 1 = [16,8] ∧
    stableThreeBlock 3 2 = [4] := by decide

/-- Resuming after one sweep rotates the sorted ranks by moving the last tail seats to the front. -/
theorem sweepResumeRanks_tailThree_map {tail : ℕ} (ht : tail < 3) (m : ℕ) :
    sweepResumeRanks 3 (3*m+tail) =
      (List.range' 1 (2*m+tail)).map (fun r ↦ if r≤tail then 2*m+r else r-tail) := by
  have d : (3*m+tail)/3 = m := by omega
  have mod : (3*m+tail)%3 = tail := by omega
  apply List.ext_getElem?
  intro i
  simp only [sweepResumeRanks, d, mod, List.getElem?_map]
  by_cases h : i < tail
  · rw [List.getElem?_append_left (by simpa using h),
      List.getElem?_range' h, List.getElem?_range' (by omega : i < 2*m+tail)]
    simp [show 1+i ≤ tail by omega, Nat.add_assoc]
  · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt h)]
    simp only [List.length_range']
    by_cases ok : i < 2*m+tail
    · rw [List.getElem?_range' (by omega : i-tail < 2*m), List.getElem?_range' ok]
      simp only [one_mul, Option.map_some, ite_eq_right (show ¬ 1+i ≤ tail by omega)]
      congr 1
      omega
    · rw [List.getElem?_eq_none (by simpa using (show 2*m ≤ i-tail by omega)),
        List.getElem?_eq_none (by simpa using Nat.le_of_not_gt ok)]
      rfl

/-- The tail contains r seats at each sweep of 3^k*b+r, for r<3.
Moving the reading origin by three seats per tail seat restores the same rounding lift. -/
theorem circleRun_tailThree_at_rank {tail : ℕ} (ht : tail < 3) (k b x : ℕ)
    (fit : x+3*tail+2 ≤ 2^k*b+tail) :
    (circleRun 3 (alignedThreeFuel k b) (List.range' 1 (3^k*b+tail))).2[x+3*tail+1]? =
      some (JnextC.jiter k x+3*tail+2) := by
  induction k generalizing b with
  | zero =>
    simp only [alignedThreeFuel, circleRun, JnextC.jiter, pow_zero, one_mul] at fit ⊢
    rw [List.getElem?_range' (by omega)]
    congr 1
    simp
    omega
  | succ k ih =>
    let m := 3^k*b
    have nform : 3^(k+1)*b+tail = 3*m+tail := by dsimp [m]; rw [pow_succ]; ring
    have d : (3*m+tail)/3 = m := by omega
    have len : 2^k*(2*b) = 2^(k+1)*b := by rw [pow_succ]; ring
    have mid := ih (2*b) (by rw [len]; exact fit)
    have midlen : 3^k*(2*b) = 2*m := by dsimp [m]; ring
    rw [midlen] at mid
    have e := congrArg Prod.snd (circleRun_after_firstSweep 3 (3*m+tail)
      (alignedThreeFuel k (2*b)) (by decide))
    rw [d] at e
    rw [nform, alignedThreeFuel]
    change (circleRun 3 (m+alignedThreeFuel k (2*b)) _).2[_]? = _
    rw [e, List.getElem?_map]
    let y := JnextC.jiter k x
    have mem : y+3*tail+2 ∈ (circleRun 3 (alignedThreeFuel k (2*b))
        (List.range' 1 (2*m+tail))).2 := List.mem_of_getElem? mid
    have memboth : y+3*tail+2 ∈
        (circleRun 3 (alignedThreeFuel k (2*b)) (List.range' 1 (2*m+tail))).1 ++
        (circleRun 3 (alignedThreeFuel k (2*b)) (List.range' 1 (2*m+tail))).2 :=
      List.mem_append_right _ mem
    have le := (circleRun_partition 3 (alignedThreeFuel k (2*b)) (List.range' 1 (2*m+tail))).mem_iff.mp memboth
    have bound : y+3*tail+2 ≤ 2*m+tail := by
      simp only [List.mem_range'_1] at le
      omega
    rw [sweepResumeRanks_tailThree_map ht, circleRun_map, List.getElem?_map, mid]
    change some (firstSweepSeat 3 (if y+3*tail+2 ≤ tail then 2*m+(y+3*tail+2) else
      y+3*tail+2-tail)) = _
    rw [ite_eq_right (by omega), show y+3*tail+2-tail = (y+2*tail)+2 by omega,
      firstSweepSeat_three_shift_two]
    have hz : JosephusW.jnext (y+2*tail) = JosephusW.jnext y+3*tail := by
      have a := JnextC.two_jnext y
      have b := JnextC.two_jnext (y+2*tail)
      omega
    rw [hz]
    rfl

/-- The number of survivors at each sweep keeps the original tail remainder. -/
theorem circleRun_tailThree_length {tail : ℕ} (ht : tail < 3) (k b : ℕ) :
    (circleRun 3 (alignedThreeFuel k b) (List.range' 1 (3^k*b+tail))).2.length =
      2^k*b+tail := by
  induction k generalizing b with
  | zero => simp [alignedThreeFuel, circleRun]
  | succ k ih =>
    let m := 3^k*b
    have nform : 3^(k+1)*b+tail = 3*m+tail := by dsimp [m]; rw [pow_succ]; ring
    have d : (3*m+tail)/3 = m := by omega
    have midlen : 3^k*(2*b) = 2*m := by dsimp [m]; ring
    have len : 2^k*(2*b) = 2^(k+1)*b := by rw [pow_succ]; ring
    have e := congrArg Prod.snd (circleRun_after_firstSweep 3 (3*m+tail)
      (alignedThreeFuel k (2*b)) (by decide))
    rw [d] at e
    rw [nform, alignedThreeFuel]
    change (circleRun 3 (m+alignedThreeFuel k (2*b)) _).2.length = _
    rw [e, List.length_map, sweepResumeRanks_tailThree_map ht, circleRun_map,
      List.length_map, ← midlen, ih, len]

/-- Shifted nonlinear coordinate read on circles with the same nonzero tail at every sweep. -/
def tailThreeBlock (tail j seat : ℕ) : List ℕ :=
  threeSweepPhaseBlock (Josephus32.iter j (seat-(3*tail+2)))

theorem circleRun_tailThree_realizes_block {tail : ℕ} (ht : tail < 3) {K x j : ℕ} (hj : j < K) :
    let b := 3^(K-(j+1))*(x+2+2*tail)
    let seats := (circleRun 3 (alignedThreeFuel (j+1) b)
      (List.range' 1 (3^K*(x+2+2*tail)+tail))).2
    ∃ s, seats[stableThreeCursor x j+3*tail+1]? = some s ∧
      tailThreeBlock tail j s = stableThreeBlock x j := by
  let r := TcIter j x
  let d := K-(j+1)
  have form : 3^K*(x+2+2*tail)+tail = 3^(j+1)*(3^d*(x+2+2*tail))+tail := by
    rw [← mul_assoc, ← pow_add, show j+1+d = K by dsimp [d]; omega]
  have prod : 1 ≤ 2^j := by
    exact (by positivity : 0 < (2:ℕ)^j)
  have grow : 2*tail ≤ 2^j*(2*tail) := by
    simpa using Nat.mul_le_mul_right (2*tail) prod
  have powBound : 2^j ≤ 2^(j+1)*3^d := by
    rw [pow_succ, mul_assoc]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have fit : r+3*tail+2 ≤ 2^(j+1)*(3^d*(x+2+2*tail))+tail := by
    have base := Nat.add_le_add (accelerated_seat_budget j x) grow
    rw [← Nat.mul_add] at base
    have big := base.trans (Nat.mul_le_mul_right (x+2+2*tail) powBound)
    rw [← mul_assoc]
    dsimp [r]
    omega
  refine ⟨JnextC.jiter (j+1) r+3*tail+2, ?_, ?_⟩
  · rw [form, stableThreeCursor_eq]
    exact circleRun_tailThree_at_rank ht _ _ _ fit
  · have sub : JnextC.jiter (j+1) r+3*tail+2-(3*tail+2) = JnextC.jiter (j+1) r := by omega
    have unlift := threeSweepUnlift_next j r
    simp only [threeSweepUnlift, Nat.add_sub_cancel] at unlift
    unfold tailThreeBlock
    rw [sub, unlift, stableThreeBlock_eq, threeSweepPhaseBlock_jnext]

/-- Every standard state occurs at the same logical time even with a persistent nonzero wrap
tail. It is produced by an original survivor in each sufficiently long physical circle. -/
theorem circleRun_tailThree_every_standard_time {tail : ℕ} (h : tail < 3) (x t : ℕ) (ht : 0 < t) :
    ∃ j i : ℕ, j < t ∧ t = j+oddCount j x+i+1 ∧
      ∀ K > j,
        let b := 3^(K-(j+1))*(x+2+2*tail)
        let seats := (circleRun 3 (alignedThreeFuel (j+1) b)
          (List.range' 1 (3^K*(x+2+2*tail)+tail))).2
        ∃ s, seats[stableThreeCursor x j+3*tail+1]? = some s ∧
          (tailThreeBlock tail j s)[i]? = some (citer t x) := by
  obtain ⟨j, i, lt, _, clock, block⟩ := stableThreeBlock_covers x t ht
  refine ⟨j, i, lt, clock, fun K hk ↦ ?_⟩
  obtain ⟨s, seat, state⟩ := circleRun_tailThree_realizes_block h (K := K) (x := x) hk
  exact ⟨s, seat, state ▸ block⟩

set_option maxRecDepth 16384 in
/-- With one unscanned tail seat at each sweep, 190 seats reproduce all three blocks. -/
theorem circleRun_tailThree_mixed_example :
    let seats := fun j b ↦ (circleRun 3 (alignedThreeFuel j b) (List.range' 1 190)).2
    ∃ a b c, (seats 1 63)[7]? = some a ∧ tailThreeBlock 1 0 a = [10,5] ∧
      (seats 2 21)[9]? = some b ∧ tailThreeBlock 1 1 b = [16,8] ∧
      (seats 3 7)[12]? = some c ∧ tailThreeBlock 1 2 c = [4] := by
  exact ⟨10,17,32,by decide⟩

/-- Among translations that avoid the tail, the lift at ranks zero and one
already forces the correction 3r+2. -/
theorem tailThree_shift_rigid {r s : ℕ} (h : r+1 < s)
    (zero : firstSweepSeat 3 (s-r) = s)
    (one : firstSweepSeat 3 (s+1-r) = s+2) :
    s = 3*r+2 := by
  unfold firstSweepSeat at zero one
  omega

/-- The unaligned remainder shrinks like an independent population, and supplies all actual
tail remainders in the first k scans. -/
def threeResidual : ℕ → ℕ → ℕ
  | 0, a => a
  | k+1, a => threeResidual k (a-a/3)

theorem threeResidual_le (k a : ℕ) : threeResidual k a ≤ a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => exact (ih (a-a/3)).trans (Nat.sub_le ..)

/-- Fuel for the scans of a circle of size 3^k*b+a, including the deletions from the residual. -/
def residualThreeFuel : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k+1, b, a => (3^k*b+a/3) + residualThreeFuel k (2*b) (a-a/3)

/-- Decompose the first scan into the true elimination count, the current tail, and the
next population. The tail sequence is not held fixed. -/
theorem threeResidual_next (m a : ℕ) :
    (3*m+a)/3 = m+a/3 ∧ (3*m+a)%3 = a%3 ∧
      (3*m+a)-(3*m+a)/3 = 2*m+(a-a/3) ∧
      3*(a-a/3) = 2*a+a%3 := by omega

private theorem circleRun_residualThree_unfold (k b a : ℕ) :
    let m := 3^k*b
    let n := 2*m+(a-a/3)
    let ranks := fun r : ℕ ↦ if r ≤ a%3 then 2*(m+a/3)+r else r-a%3
    (circleRun 3 (residualThreeFuel (k+1) b a) (List.range' 1 (3^(k+1)*b+a))).2 =
      (circleRun 3 (residualThreeFuel k (2*b) (a-a/3)) (List.range' 1 n)).2.map
        (firstSweepSeat 3 ∘ ranks) := by
  let m := 3^k*b
  have form : 3^(k+1)*b+a = 3*m+a := by dsimp [m]; rw [pow_succ]; ring
  have hn := threeResidual_next m a
  have decomp : 3*m+a = 3*(m+a/3)+a%3 := by omega
  have e := congrArg Prod.snd (circleRun_after_firstSweep 3 (3*m+a)
    (residualThreeFuel k (2*b) (a-a/3)) (by decide))
  rw [hn.1] at e
  have ranks : sweepResumeRanks 3 (3*m+a) =
      (List.range' 1 (2*m+(a-a/3))).map
        (fun r : ℕ ↦ if r ≤ a%3 then 2*(m+a/3)+r else r-a%3) := by
    conv_lhs => rw [decomp]
    rw [sweepResumeRanks_tailThree_map (by omega)]
    rw [show 2*(m+a/3)+a%3 = 2*m+(a-a/3) by omega]
  rw [ranks, circleRun_map, List.map_map] at e
  rw [form, residualThreeFuel]
  simpa only [List.map_map] using e

theorem circleRun_residualThree_length (k b a : ℕ) :
    (circleRun 3 (residualThreeFuel k b a) (List.range' 1 (3^k*b+a))).2.length =
      2^k*b+threeResidual k a := by
  induction k generalizing b a with
  | zero => simp [residualThreeFuel, threeResidual, circleRun]
  | succ k ih =>
    rw [circleRun_residualThree_unfold, List.length_map,
      show 2*(3^k*b) = 3^k*(2*b) by ring, ih, threeResidual]
    rw [pow_succ]
    ring

/-- The initial shift is 3a+2; the shift after k scans is 3 times the surviving
residual population plus 2. This transports the rank even when the tail changes. -/
theorem circleRun_residualThree_at_rank {k b a x : ℕ}
    (fit : x+3*threeResidual k a+2 ≤ 2^k*b+threeResidual k a) :
    (circleRun 3 (residualThreeFuel k b a) (List.range' 1 (3^k*b+a))).2[x+3*threeResidual k a+1]? = some (JnextC.jiter k x+3*a+2) := by
  induction k generalizing b a with
  | zero =>
    simp only [residualThreeFuel, threeResidual, circleRun, JnextC.jiter, pow_zero, one_mul] at fit ⊢
    rw [List.getElem?_range' (by omega)]
    congr 1
    simp
    omega
  | succ k ih =>
    have sz : 2^k*(2*b) = 2^(k+1)*b := by rw [pow_succ]; ring
    have subFit : x+3*threeResidual k (a-a/3)+2 ≤ 2^k*(2*b)+threeResidual k (a-a/3) := by
      rw [sz, ← threeResidual]
      exact fit
    have sub := ih subFit
    rw [circleRun_residualThree_unfold, threeResidual, List.getElem?_map,
      show 2*(3^k*b) = 3^k*(2*b) by ring, sub]
    let y := JnextC.jiter k x
    have hn := (threeResidual_next (3^k*b) a).2.2.2
    change some (firstSweepSeat 3 (if y+3*(a-a/3)+2 ≤ a%3 then
      2*(3^k*b+a/3)+(y+3*(a-a/3)+2) else y+3*(a-a/3)+2-a%3)) = _
    rw [ite_eq_right (by omega), show y+3*(a-a/3)+2-a%3 = (y+2*a)+2 by omega,
      firstSweepSeat_three_shift_two]
    have hz : JosephusW.jnext (y+2*a) = JosephusW.jnext y+3*a := by
      have e₁ := JnextC.two_jnext y
      have e₂ := JnextC.two_jnext (y+2*a)
      omega
    rw [hz]
    rfl

/-- Take any residual, not just a fixed tail. At each scan, the shifted survivor seat realizes
a complete standard-time block. The aligned bulk is only a size budget. -/
theorem circleRun_residualThree_block (x a K j bulk : ℕ) (hj : j < K)
    (large : x+2+2*a ≤ bulk) :
    let b := 3^(K-(j+1))*bulk
    let seats := (circleRun 3 (residualThreeFuel (j+1) b a)
      (List.range' 1 (3^K*bulk+a))).2
    ∃ s, seats[stableThreeCursor x j+3*threeResidual (j+1) a+1]? = some s ∧
      tailThreeBlock a j s = stableThreeBlock x j := by
  let r := TcIter j x
  let d := K-(j+1)
  let a' := threeResidual (j+1) a
  have form : 3^K*bulk+a = 3^(j+1)*(3^d*bulk)+a := by
    rw [← mul_assoc, ← pow_add, show j+1+d = K by dsimp [d]; omega]
  have res : a' ≤ a := threeResidual_le _ _
  have powPos : 1 ≤ 2^j := by exact (by positivity : 0 < (2:ℕ)^j)
  have grow : 2*a ≤ 2^j*(2*a) := by
    simpa using Nat.mul_le_mul_right (2*a) powPos
  have scale : 2^j ≤ 2^(j+1)*3^d := by
    rw [pow_succ, mul_assoc]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have fit : r+3*a'+2 ≤ 2^(j+1)*(3^d*bulk)+a' := by
    have base := Nat.add_le_add (accelerated_seat_budget j x) grow
    rw [← Nat.mul_add] at base
    have big := (base.trans (Nat.mul_le_mul_left _ large)).trans (Nat.mul_le_mul_right bulk scale)
    rw [← mul_assoc]
    dsimp [r] at big ⊢
    omega
  refine ⟨JnextC.jiter (j+1) r+3*a+2, ?_, ?_⟩
  · change (circleRun 3 (residualThreeFuel (j+1) (3^d*bulk) a)
      (List.range' 1 (3^K*bulk+a))).2[stableThreeCursor x j+3*a'+1]? = _
    rw [form, stableThreeCursor_eq]
    exact circleRun_residualThree_at_rank fit
  · have sub : JnextC.jiter (j+1) r+3*a+2-(3*a+2) = JnextC.jiter (j+1) r := by omega
    have unlift := threeSweepUnlift_next j r
    simp only [threeSweepUnlift, Nat.add_sub_cancel] at unlift
    unfold tailThreeBlock
    rw [sub, unlift, stableThreeBlock_eq, threeSweepPhaseBlock_jnext]

/-- A single index rule reads every positive standard time across every residue class
of sufficiently large physical circles. -/
theorem circleRun_residualThree_every_standard_time (x t : ℕ) (ht : 0 < t) :
    ∃ j i : ℕ, j < t ∧ t = j+oddCount j x+i+1 ∧
      ∀ K > j, ∀ a bulk : ℕ, x+2+2*a ≤ bulk →
        let b := 3^(K-(j+1))*bulk
        let seats := (circleRun 3 (residualThreeFuel (j+1) b a)
          (List.range' 1 (3^K*bulk+a))).2
        ∃ s, seats[stableThreeCursor x j+3*threeResidual (j+1) a+1]? = some s ∧
          (tailThreeBlock a j s)[i]? = some (citer t x) := by
  obtain ⟨j, i, lt, _, clock, block⟩ := stableThreeBlock_covers x t ht
  refine ⟨j, i, lt, clock, fun K hk a bulk large ↦ ?_⟩
  obtain ⟨s, seat, state⟩ := circleRun_residualThree_block x a K j bulk hk large
  exact ⟨s, seat, state ▸ block⟩

/-- Tail sizes seen in successive scans of a population with no aligned bulk. -/
def threeTailWord : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, a => a%3 :: threeTailWord k (a-a/3)

theorem threeTailWord_add_bulk (k b a : ℕ) :
    threeTailWord k (3^k*b+a) = threeTailWord k a := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    have form : 3^(k+1)*b+a = 3*(3^k*b)+a := by rw [pow_succ]; ring
    rw [form, threeTailWord, threeTailWord,
      (threeResidual_next (3^k*b) a).2.1, (threeResidual_next (3^k*b) a).2.2.1,
      show 2*(3^k*b) = 3^k*(2*b) by ring, ih]

/-- Every finite word over {0,1,2} is realized by a physical circle, with any sufficiently
large aligned bulk appended to the residual that realizes it. -/
theorem threeTailWord_surjective (w : List ℕ) (h : ∀ r ∈ w, r < 3) :
    ∃ a < 3^w.length, threeTailWord w.length a = w := by
  have unrestricted : ∀ v : List ℕ, (∀ r ∈ v, r < 3) → ∃ a, threeTailWord v.length a = v := by
    intro v
    induction v with
    | nil => exact fun _ ↦ ⟨0, rfl⟩
    | cons r v ih =>
      intro all
      have hr := all r (List.mem_cons_self)
      obtain ⟨z, hz⟩ := ih (fun s hs ↦ all s (List.mem_cons_of_mem _ hs))
      let m := (3:ℕ)^v.length
      have pos : 0 < m := by positivity
      have odd : m%2 = 1 := by simp [m, Nat.pow_mod]
      let e := (z+2*m-r)%2
      let u := (z+(2+e)*m-r)/2
      have eu : e = 0 ∨ e = 1 := by dsimp [e]; omega
      have hu : 2*u+r = (2+e)*m+z := by
        rcases eu with he | he
        · dsimp [u]; rw [he]; dsimp [e] at he; omega
        · dsimp [u]; rw [he]; dsimp [e] at he; omega
      refine ⟨3*u+r, ?_⟩
      have red : (3*u+r)-((3*u+r)/3) = 2*u+r := by omega
      change (3*u+r)%3 :: threeTailWord v.length ((3*u+r)-(3*u+r)/3) = _
      rw [show (3*u+r)%3 = r by omega, red, hu, mul_comm (2+e) m, threeTailWord_add_bulk, hz]
  obtain ⟨a, ha⟩ := unrestricted w h
  refine ⟨a % 3^w.length, Nat.mod_lt _ (by positivity), ?_⟩
  have eq := threeTailWord_add_bulk w.length (a/3^w.length) (a%3^w.length)
  rw [Nat.add_comm, Nat.mod_add_div] at eq
  exact eq.symm.trans ha

set_option maxRecDepth 8192 in
/-- One 59-seat circle with successive tails 2,1,0 realizes the same three blocks.
The 32-seat circle has the same tails, but its second requested rank is out of range. -/
theorem circleRun_residualThree_varying_example :
    threeTailWord 3 59 = [2,1,0] ∧ threeTailWord 3 32 = [2,1,0] ∧
    (circleRun 3 (residualThreeFuel 2 3 5) (List.range' 1 32)).2[15]? = none ∧
    let seats := fun j b ↦ (circleRun 3 (residualThreeFuel j b 5) (List.range' 1 59)).2
    (seats 1 18)[16]? = some 22 ∧ tailThreeBlock 5 0 22 = [10,5] ∧
    (seats 2 6)[15]? = some 29 ∧ tailThreeBlock 5 1 29 = [16,8] ∧
    (seats 3 2)[15]? = some 44 ∧ tailThreeBlock 5 2 44 = [4] := by decide

/-- Two circles have identical finite wrap histories exactly when their sizes agree modulo
the corresponding power of three. Unlike mere realizability, this also identifies the fiber. -/
theorem threeTailWord_eq_iff (k a b : ℕ) :
    threeTailWord k a = threeTailWord k b ↔ a ≡ b [MOD 3^k] := by
  constructor
  · induction k generalizing a b with
    | zero => intro _; simp [Nat.ModEq, Nat.mod_one]
    | succ k ih =>
      intro h
      simp only [threeTailWord, List.cons.injEq] at h
      obtain ⟨rem, next⟩ := h
      have sub := ih _ _ next
      have ea : a-a/3 = 2*(a/3)+a%3 := by omega
      have eb : b-b/3 = 2*(b/3)+b%3 := by omega
      rw [ea, eb, rem] at sub
      have div : a/3 ≡ b/3 [MOD 3^k] :=
        Nat.ModEq.cancel_left_of_coprime (((by decide : Nat.Coprime 2 3).pow_right k).symm)
          (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) sub)
      have scale := div.mul_left' 3
      rw [← pow_succ'] at scale
      have sum := scale.add (Nat.ModEq.refl (a%3))
      rw [show 3*(a/3)+a%3 = a by omega, show 3*(b/3)+a%3 = b by omega] at sum
      exact sum
  · intro h
    have ha := threeTailWord_add_bulk k (a/3^k) (a%3^k)
    have hb := threeTailWord_add_bulk k (b/3^k) (b%3^k)
    rw [Nat.add_comm, Nat.mod_add_div] at ha hb
    exact ha.trans ((congrArg (threeTailWord k) h).trans hb.symm)

theorem threeTailWord_existsUnique (w : List ℕ) (h : ∀ r ∈ w, r < 3) :
    ∃! a, a < 3^w.length ∧ threeTailWord w.length a = w := by
  obtain ⟨a, fit, read⟩ := threeTailWord_surjective w h
  refine ⟨a, ⟨fit, read⟩, fun b ⟨fitB, readB⟩ ↦ ?_⟩
  have mod := (threeTailWord_eq_iff w.length b a).mp (readB.trans read.symm)
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt fitB, Nat.mod_eq_of_lt fit] using mod

/-- At a fixed horizon, all rounds are taken from the original physical circle. -/
def residualReadSeats (K bulk a j : ℕ) : List ℕ :=
  (circleRun 3 (residualThreeFuel j (3^(K-j)*bulk) a)
    (List.range' 1 (3^K*bulk+a))).2

theorem residualReadSeats_length {K bulk a j : ℕ} (h : j ≤ K) :
    (residualReadSeats K bulk a j).length = 2^j*(3^(K-j)*bulk)+threeResidual j a := by
  unfold residualReadSeats
  rw [show 3^K*bulk+a = 3^j*(3^(K-j)*bulk)+a by
    rw [← mul_assoc, ← pow_add, Nat.add_comm j, Nat.sub_add_cancel h]]
  exact circleRun_residualThree_length j _ a

/-- There is no accelerated or standard Collatz call in the circle reader. -/
def residualReadStep (K bulk a j r : ℕ) : Option ℕ :=
  ((residualReadSeats K bulk a (j+1))[r+3*threeResidual (j+1) a+1]?).map fun seat ↦
    threeSweepDecode (Josephus32.iter j (seat-(3*a+2)))

theorem residualReadStep_eq {K bulk a j r : ℕ} (hj : j < K) :
    residualReadStep K bulk a j r =
      if r+2*threeResidual (j+1) a+2 ≤ 2^(j+1)*(3^(K-(j+1))*bulk) then some (Tc r)
      else none := by
  have h := Nat.succ_le_of_lt hj
  by_cases fit : r+2*threeResidual (j+1) a+2 ≤ 2^(j+1)*(3^(K-(j+1))*bulk)
  · have shape : 3^K*bulk+a = 3^(j+1)*(3^(K-(j+1))*bulk)+a := by
      rw [← mul_assoc, ← pow_add, Nat.add_comm (j+1), Nat.sub_add_cancel h]
    have seat := circleRun_residualThree_at_rank (a := a) (k := j+1) (x := r)
      (b := 3^(K-(j+1))*bulk) (by omega)
    rw [← shape] at seat
    unfold residualReadStep residualReadSeats
    rw [seat, Option.map_some, ite_eq_left fit]
    have sub : JnextC.jiter (j+1) r+3*a+2-(3*a+2) = JnextC.jiter (j+1) r := by omega
    have undo := threeSweepUnlift_next j r
    simp only [threeSweepUnlift, Nat.add_sub_cancel] at undo
    simp only [sub, undo, (threeSweepDecode_jnext r).1]
  · have len := residualReadSeats_length (bulk := bulk) (a := a) h
    have miss : (residualReadSeats K bulk a (j+1)).length ≤ r+3*threeResidual (j+1) a+1 := by
      rw [len]
      change 2^(j+1)*(3^(K-(j+1))*bulk)+threeResidual (j+1) a ≤ _
      omega
    rw [residualReadStep, List.getElem?_eq_none miss, ite_eq_right fit]
    rfl

def residualCircleRead (K bulk a x : ℕ) : ℕ → Option ℕ
  | 0 => some x
  | j+1 => (residualCircleRead K bulk a x j).bind (residualReadStep K bulk a j)

def residualReadFits (K bulk a x j : ℕ) : Prop :=
  ∀ i < j, TcIter i x+2*threeResidual (i+1) a+2 ≤ 2^(i+1)*(3^(K-(i+1))*bulk)

/-- Exact minimal aligned bulk for reading j states in a horizon of K sweeps. Each round
contributes one ceiling, and a failure anywhere invalidates the whole prefix. -/
def residualMinimumBulk (K a x : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => max (residualMinimumBulk K a x j)
      ((TcIter j x+2*threeResidual (j+1) a+1) / (2^(j+1)*3^(K-(j+1)))+1)

private theorem residualReadFits_succ (K bulk a x j : ℕ) :
    residualReadFits K bulk a x (j+1) ↔ residualReadFits K bulk a x j ∧
      TcIter j x+2*threeResidual (j+1) a+2 ≤ 2^(j+1)*(3^(K-(j+1))*bulk) := by
  constructor
  · intro h
    exact ⟨fun i hi ↦ h i (by omega), h j (by omega)⟩
  · intro ⟨h, last⟩ i hi
    by_cases eq : i = j
    · subst i; exact last
    · exact h i (by omega)

private theorem residualRound_ceiling (r a d b : ℕ) (hd : 0 < d) :
    (r+2*a+1)/d+1 ≤ b ↔ r+2*a+2 ≤ d*b := by
  rw [← Nat.lt_iff_add_one_le, Nat.div_lt_iff_lt_mul hd, Nat.mul_comm b d,
    Nat.lt_iff_add_one_le]

theorem residualMinimumBulk_le_iff (K a x j bulk : ℕ) :
    residualMinimumBulk K a x j ≤ bulk ↔ residualReadFits K bulk a x j := by
  induction j with
  | zero => simp [residualMinimumBulk, residualReadFits]
  | succ j ih =>
    rw [residualMinimumBulk, Nat.max_le, ih, residualReadFits_succ,
      residualRound_ceiling _ _ _ _ (by positivity), Nat.mul_assoc]

/-- Readability is a sharp threshold in actual circle size within each wrap class. -/
theorem residualCircleRead_eq {K bulk a x j : ℕ} (hj : j ≤ K) :
    residualCircleRead K bulk a x j =
      if residualMinimumBulk K a x j ≤ bulk then some (TcIter j x) else none := by
  induction j with
  | zero => simp [residualCircleRead, residualMinimumBulk, TcIter]
  | succ j ih =>
    have lt : j < K := by omega
    rw [residualCircleRead, ih (Nat.le_of_lt lt), residualMinimumBulk]
    have cap := residualRound_ceiling (TcIter j x) (threeResidual (j+1) a)
      (2^(j+1)*3^(K-(j+1))) bulk (by positivity)
    simp only [Nat.max_le, cap, Nat.mul_assoc]
    by_cases p : residualMinimumBulk K a x j ≤ bulk
    · simp only [p, ite_true, true_and]
      change residualReadStep K bulk a j (TcIter j x) = _
      rw [residualReadStep_eq lt, TcIter_succ]
    · simp [p]

theorem residualMinimumBulk_least {K a x j : ℕ} (hj : j ≤ K) :
    IsLeast {bulk : ℕ | (residualCircleRead K bulk a x j).isSome} (residualMinimumBulk K a x j) := by
  constructor
  · simp [residualCircleRead_eq hj]
  · intro b h
    change (residualCircleRead K b a x j).isSome = true at h
    rw [residualCircleRead_eq hj] at h
    split at h
    · assumption
    · simp at h

theorem residualMinimumBulk_varying_example :
    residualMinimumBulk 3 5 3 3 = 2 ∧
      residualCircleRead 3 2 5 3 3 = some 4 ∧ residualCircleRead 3 1 5 3 3 = none := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [residualCircleRead_eq (by decide)]
    decide
  · rw [residualCircleRead_eq (by decide)]
    decide

theorem threeResidual_mono (j : ℕ) : Monotone (threeResidual j) := by
  induction j with
  | zero => exact fun _ _ h ↦ h
  | succ j ih =>
    intro a c le
    exact ih (show a-a/3 ≤ c-c/3 by omega)

theorem residualMinimumBulk_mono (K x j : ℕ) :
    Monotone (fun a ↦ residualMinimumBulk K a x j) := by
  intro a c le
  apply (residualMinimumBulk_le_iff K a x j _).mpr
  have fit := (residualMinimumBulk_le_iff K c x j _).mp le_rfl
  intro i hi
  have h := fit i hi
  have m := threeResidual_mono (i+1) le
  dsimp only
  omega

/-- To guarantee all possible finite wrap words at once, it is necessary and sufficient
to reserve the exact bulk for the largest residual. -/
theorem residualCircleRead_all_wraps_iff {K j x bulk : ℕ} (h : j ≤ K) :
    (∀ a < 3^K, (residualCircleRead K bulk a x j).isSome) ↔
      residualMinimumBulk K (3^K-1) x j ≤ bulk := by
  have pos : 0 < (3:ℕ)^K := by positivity
  constructor
  · intro all
    have endCase := all (3^K-1) (by omega)
    rw [residualCircleRead_eq h] at endCase
    split at endCase
    · assumption
    · simp at endCase
  · intro maxFit a lt
    have fit := (residualMinimumBulk_mono K x j (show a ≤ 3^K-1 by omega)).trans maxFit
    simp [residualCircleRead_eq h, fit]

/-- The maximum residual first wraps by two seats, then is aligned. In particular the
universal capacity test does not need to include a word consisting entirely of twos. -/
theorem threeTailWord_max_residual (k : ℕ) :
    threeTailWord (k+1) (3^(k+1)-1) = 2 :: List.replicate k 0 := by
  let m := (3:ℕ)^k
  have pos : 0 < m := by positivity
  have eq : (3:ℕ)^(k+1)-1 = 3*m-1 := by dsimp [m]; rw [pow_succ']
  have rem : (3*m-1)%3 = 2 := by omega
  have next : (3*m-1)-(3*m-1)/3 = 2*m := by omega
  rw [eq, threeTailWord, rem, next, Nat.mul_comm 2 m]
  have z := threeTailWord_add_bulk k 2 0
  rw [Nat.add_zero] at z
  rw [z]
  have zeroWord (j : ℕ) : threeTailWord j 0 = List.replicate j 0 := by
    induction j with
    | zero => rfl
    | succ j ih => simp [threeTailWord, ih, List.replicate_succ]
  rw [zeroWord]

/-- A finite physical circle induces a directed graph on accelerated states: an edge
exists exactly when the corresponding literal survivor rank exists. -/
def residualPredecessor (K bulk a j y r : ℕ) : Prop :=
  residualReadStep K bulk a j r = some y

private theorem Tc_predecessor_iff (r y : ℕ) :
    Tc r = y ↔ r = 2*y ∨ y%3 = 2 ∧ r = (2*y-1)/3 := by
  constructor
  · intro h
    by_cases even : r%2 = 0
    · left
      unfold Tc at h
      rw [ite_eq_left even] at h
      omega
    · right
      have odd : r%2 = 1 := by omega
      unfold Tc at h
      rw [ite_eq_right even] at h
      exact ⟨by omega, by omega⟩
  · intro h
    rcases h with h | ⟨mod, h⟩
    · subst r
      unfold Tc
      have even : (2*y)%2 = 0 := by omega
      rw [ite_eq_left even]
      omega
    · subst r
      unfold Tc
      have even : ((2*y-1)/3)%2 = 1 := by omega
      rw [ite_eq_right (by omega : ¬ ((2*y-1)/3)%2 = 0)]
      omega

theorem residualPredecessor_iff {K bulk a j y r : ℕ} (h : j < K) :
    residualPredecessor K bulk a j y r ↔
      r+2*threeResidual (j+1) a+2 ≤ 2^(j+1)*(3^(K-(j+1))*bulk) ∧
      (r = 2*y ∨ y%3 = 2 ∧ r = (2*y-1)/3) := by
  unfold residualPredecessor
  rw [residualReadStep_eq h]
  by_cases fit : r+2*threeResidual (j+1) a+2 ≤ 2^(j+1)*(3^(K-(j+1))*bulk)
  · simp only [ite_eq_left fit, Option.some.injEq]
    constructor <;> intro h
    · exact ⟨fit, (Tc_predecessor_iff r y).mp h⟩
    · exact (Tc_predecessor_iff r y).mpr h.2
  · simp [fit]

/-- Read the original seat at the offset cursor in a finite physical circle. -/
def residualCursorSeat (K bulk a k r : ℕ) : Option ℕ :=
  (residualReadSeats K bulk a k)[r+3*threeResidual k a+1]?

theorem residualCursorSeat_eq_some_iff {K bulk a k r s : ℕ} (hk : k ≤ K) :
    residualCursorSeat K bulk a k r = some s ↔
      r+2*threeResidual k a+2 ≤ 2^k*(3^(K-k)*bulk) ∧
      s = JnextC.jiter k r+3*a+2 := by
  have len := residualReadSeats_length (bulk := bulk) (a := a) hk
  let C := 2^k*(3^(K-k)*bulk)
  have read (fit : r+2*threeResidual k a+2 ≤ C) :
      residualCursorSeat K bulk a k r = some (JnextC.jiter k r+3*a+2) := by
    unfold residualCursorSeat residualReadSeats
    rw [show 3^K*bulk+a = 3^k*(3^(K-k)*bulk)+a by
      rw [← mul_assoc, ← pow_add, Nat.add_comm k, Nat.sub_add_cancel hk]]
    exact circleRun_residualThree_at_rank (by omega)
  constructor
  · intro observed
    have bound := (List.getElem?_eq_some_iff.mp observed).1
    have fit : r+2*threeResidual k a+2 ≤ C := by omega
    exact ⟨fit,Option.some.inj (observed.symm.trans (read fit))⟩
  · rintro ⟨fit,rfl⟩
    exact read fit

/-- Recover a cursor from a candidate seat using the full sweep index. -/
def residualSeatCursor (a k s : ℕ) : ℕ :=
  (2^k*(s-(3*a+2))) / 3^k

theorem residualSeatCursor_lift (a k r : ℕ) :
    residualSeatCursor a k (JnextC.jiter k r+3*a+2) = r := by
  unfold residualSeatCursor
  rw [show JnextC.jiter k r+3*a+2-(3*a+2) = JnextC.jiter k r by omega]
  apply Nat.div_eq_of_lt_le
  · rw [JnextC.jiter_expand, Nat.mul_comm r]
    exact Nat.le_add_right _ _
  · simpa only [Nat.mul_comm (r+1)] using JnextC.jiter_lt k r

/-- Two actual raw survivor reads in adjacent sweeps of the same circle.
The target cursor comes from decoding the source seat. -/
def residualRawSeatEdge (K bulk a j s t : ℕ) : Prop :=
  ∃ r y, residualCursorSeat K bulk a (j+1) r = some s ∧
    threeSweepDecode (Josephus32.iter j (s-(3*a+2))) = y ∧
    residualCursorSeat K bulk a (j+2) y = some t

/-- A raw target gives up to two candidate predecessor seats, with separate
capacity checks for the observed source and target. -/
theorem residualRawSeatEdge_iff {K bulk a j s t : ℕ} (h : j+2 ≤ K) :
    let y := residualSeatCursor a (j+2) t
    let r := residualSeatCursor a (j+1) s
    residualRawSeatEdge K bulk a j s t ↔
      residualCursorSeat K bulk a (j+2) y = some t ∧
      residualCursorSeat K bulk a (j+1) r = some s ∧
      (r = 2*y ∨ y%3 = 2 ∧ r = (2*y-1)/3) := by
  dsimp
  have source_le : j+1 ≤ K := by omega
  have invert {k v u : ℕ} (hk : k ≤ K)
      (seen : residualCursorSeat K bulk a k v = some u) :
      residualSeatCursor a k u = v := by
    rw [(residualCursorSeat_eq_some_iff hk).mp seen |>.2, residualSeatCursor_lift]
  have decode {v u : ℕ} (seen : residualCursorSeat K bulk a (j+1) v = some u) :
      threeSweepDecode (Josephus32.iter j (u-(3*a+2))) = Tc v := by
    rw [(residualCursorSeat_eq_some_iff source_le).mp seen |>.2,
      show JnextC.jiter (j+1) v+3*a+2-(3*a+2) = JnextC.jiter (j+1) v by omega]
    have unlift := threeSweepUnlift_next j v
    simp only [threeSweepUnlift, Nat.add_sub_cancel] at unlift
    rw [unlift, (threeSweepDecode_jnext v).1]
  constructor
  · rintro ⟨r,y,src,dy,dst⟩
    rw [invert source_le src,invert h dst]
    exact ⟨dst,src,(Tc_predecessor_iff r y).mp ((decode src).symm.trans dy)⟩
  · rintro ⟨dst,src,pred⟩
    exact ⟨_,_,src,(decode src).trans ((Tc_predecessor_iff _ _).mpr pred),dst⟩

/-- Enumerate the observed source seats of a target already read in the circle. -/
theorem residualRawSeatEdge_sources {K bulk a j y s t : ℕ} (h : j+2 ≤ K)
    (target : residualCursorSeat K bulk a (j+2) y = some t) :
    residualRawSeatEdge K bulk a j s t ↔
      residualCursorSeat K bulk a (j+1) (2*y) = some s ∨
      (y%3 = 2 ∧ residualCursorSeat K bulk a (j+1) ((2*y-1)/3) = some s) := by
  have y_eq : residualSeatCursor a (j+2) t = y := by
    rw [(residualCursorSeat_eq_some_iff h).mp target |>.2, residualSeatCursor_lift]
  have edge := residualRawSeatEdge_iff (bulk := bulk) (a := a) (s := s) (t := t) h
  dsimp only at edge
  rw [edge, y_eq]
  constructor
  · rintro ⟨_,src,even | ⟨parity,odd⟩⟩
    · rw [even] at src
      exact Or.inl src
    · rw [odd] at src
      exact Or.inr ⟨parity,src⟩
  · have source_le : j+1 ≤ K := by omega
    have recover {r : ℕ} (read : residualCursorSeat K bulk a (j+1) r = some s) :
        residualSeatCursor a (j+1) s = r := by
      rw [(residualCursorSeat_eq_some_iff source_le).mp read |>.2, residualSeatCursor_lift]
    rintro (even | ⟨parity,odd⟩)
    · rw [recover even]
      exact ⟨target,even,Or.inl rfl⟩
    · rw [recover odd]
      exact ⟨target,odd,Or.inr ⟨parity,rfl⟩⟩

/-- In a 28-seat circle the second sweep reads target 8 at seat 23.
Only the odd predecessor has a fitted source read, at seat 13. -/
theorem residualRawSeatEdge_twenty_eight (s : ℕ) :
    residualRawSeatEdge 2 3 1 0 s 23 ↔ s = 13 := by
  have target : residualCursorSeat 2 3 1 2 8 = some 23 := by decide
  have even : residualCursorSeat 2 3 1 1 16 = none := by decide
  have odd : residualCursorSeat 2 3 1 1 5 = some 13 := by decide
  rw [residualRawSeatEdge_sources (by decide) target]
  change residualCursorSeat 2 3 1 1 16 = some s ∨
    (8%3 = 2 ∧ residualCursorSeat 2 3 1 1 5 = some s) ↔ s = 13
  simp [even,odd,eq_comm]

theorem residualPredecessor_has_two_iff {K bulk a j y : ℕ} (h : j < K) :
    (∃ r s, r ≠ s ∧ residualPredecessor K bulk a j y r ∧ residualPredecessor K bulk a j y s) ↔
      y%3 = 2 ∧ 2*y+2*threeResidual (j+1) a+2 ≤ 2^(j+1)*(3^(K-(j+1))*bulk) := by
  constructor
  · rintro ⟨r,s,ne,hr,hs⟩
    rw [residualPredecessor_iff h] at hr hs
    rcases hr.2 with even | ⟨mod,odd⟩ <;> rcases hs.2 with even' | ⟨mod',odd'⟩
    · omega
    · exact ⟨mod', by omega⟩
    · exact ⟨mod, by omega⟩
    · omega
  · rintro ⟨mod,cap⟩
    refine ⟨2*y,(2*y-1)/3,by omega,?_,?_⟩
    · apply (residualPredecessor_iff h).mpr
      exact ⟨cap,Or.inl rfl⟩
    · apply (residualPredecessor_iff h).mpr
      exact ⟨by omega,Or.inr ⟨mod,rfl⟩⟩
/-- The finite-circle graph never invents an inverse Collatz edge: every incoming
vertex is one of the two classical algebraic branches. -/
theorem residualPredecessor_no_extra_branch {K bulk a j y r : ℕ} (h : j < K)
    (edge : residualPredecessor K bulk a j y r) :
    r = 2*y ∨ y%3 = 2 ∧ r = (2*y-1)/3 := by
  exact (residualPredecessor_iff h).mp edge |>.2

/-- Example of a censored inverse edge: in the first unshifted sweep, source 1 exists
for target 2 in a six-seat circle, while source 4 requires the nine-seat circle. -/
theorem residualPredecessor_capacity_example :
    residualPredecessor 1 2 0 0 2 1 ∧
      ¬ residualPredecessor 1 2 0 0 2 4 ∧
      residualPredecessor 1 3 0 0 2 1 ∧
      residualPredecessor 1 3 0 0 2 4 := by
  rw [residualPredecessor_iff (by decide), residualPredecessor_iff (by decide),
    residualPredecessor_iff (by decide), residualPredecessor_iff (by decide)]
  norm_num [threeResidual]


/-- The directed union over increasing circle capacities recovers every algebraic inverse
branch. Capacity only truncates finite approximants; it never changes the limiting graph. -/
theorem residualPredecessor_full_branch_iff {K a j y : ℕ} (h : j < K) :
    y%3 = 2 ↔ ∃ bulk r s, r ≠ s ∧
      residualPredecessor K bulk a j y r ∧ residualPredecessor K bulk a j y s := by
  constructor
  · intro mod
    let bulk := 2*y+2*threeResidual (j+1) a+2
    have dpos : 0 < 2^(j+1)*3^(K-(j+1)) := by positivity
    have cap : 2*y+2*threeResidual (j+1) a+2 ≤
        2^(j+1)*(3^(K-(j+1))*bulk) := by
      dsimp [bulk]
      nlinarith [Nat.one_le_iff_ne_zero.mpr dpos.ne']
    obtain ⟨r,s,ne,hr,hs⟩ :=
      (residualPredecessor_has_two_iff h).mpr ⟨mod,cap⟩
    exact ⟨bulk,r,s,ne,hr,hs⟩
  · rintro ⟨bulk,r,s,ne,hr,hs⟩
    exact ((residualPredecessor_has_two_iff h).mp ⟨r,s,ne,hr,hs⟩).1

theorem residualPredecessor_even_branch_exists {K a j y : ℕ} (h : j < K) :
    ∃ bulk, residualPredecessor K bulk a j y (2*y) := by
  let bulk := 2*y+2*threeResidual (j+1) a+2
  have dpos : 0 < 2^(j+1)*3^(K-(j+1)) := by positivity
  have cap : 2*y+2*threeResidual (j+1) a+2 ≤
      2^(j+1)*(3^(K-(j+1))*bulk) := by
    dsimp [bulk]
    nlinarith [Nat.one_le_iff_ne_zero.mpr dpos.ne']
  refine ⟨bulk,?_⟩
  exact (residualPredecessor_iff h).mpr ⟨cap,Or.inl rfl⟩

/-- Enlarging the aligned bulk cannot remove any normalized edge. -/
theorem residualPredecessor_mono {K b c a j y r : ℕ} (h : j < K) (hc : b ≤ c) :
    residualPredecessor K b a j y r → residualPredecessor K c a j y r := by
  rw [residualPredecessor_iff h, residualPredecessor_iff h]
  rintro ⟨fit, branch⟩
  exact ⟨fit.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)), branch⟩

/-- Simultaneously realize any finite list of edges, even in different sweep layers,
with one fixed physical circle in the chosen wrap class. The reverse direction
rules out spurious edges, not just missing branches at a single vertex. -/
theorem residualPredecessor_finite_graph_iff {K a : ℕ} (edges : List (ℕ × ℕ × ℕ))
    (layers : ∀ e ∈ edges, e.1 < K) :
    (∃ bulk, ∀ e ∈ edges, residualPredecessor K bulk a e.1 e.2.2 e.2.1) ↔
      ∀ e ∈ edges, Tc e.2.1 = e.2.2 := by
  constructor
  · rintro ⟨bulk, all⟩ e mem
    have h := all e mem
    unfold residualPredecessor at h
    rw [residualReadStep_eq (layers e mem)] at h
    split at h
    · exact Option.some.inj h
    · cases h
  · induction edges with
    | nil => intro _; exact ⟨0, by simp⟩
    | cons e es ih =>
      intro all
      have hl := layers e List.mem_cons_self
      obtain ⟨bulk, hbulk⟩ := ih (fun u hu ↦ layers u (List.mem_cons_of_mem _ hu))
        (fun u hu ↦ all u (List.mem_cons_of_mem _ hu))
      let need := e.2.1+2*threeResidual (e.1+1) a+2
      let m := max bulk need
      have scale : 0 < 2^(e.1+1)*3^(K-(e.1+1)) := by positivity
      have fits : need ≤ 2^(e.1+1)*(3^(K-(e.1+1))*m) := by
        rw [← Nat.mul_assoc]
        exact (le_max_right bulk need).trans (Nat.le_mul_of_pos_left _ scale)
      refine ⟨m, fun u hu ↦ ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · unfold residualPredecessor
        rw [residualReadStep_eq hl, ite_eq_left fits, all _ List.mem_cons_self]
      · exact residualPredecessor_mono (layers u (List.mem_cons_of_mem _ hu))
          (le_max_left bulk need) (hbulk u hu)

private theorem residualGraph_ceiling (r a d b : ℕ) (hd : 0 < d) :
    (r+2*a+1)/d+1 ≤ b ↔ r+2*a+2 ≤ d*b := by
  constructor
  · intro h
    have q : (r+2*a+1)/d < b := by omega
    have lt := (Nat.div_lt_iff_lt_mul hd).mp q
    nlinarith [lt]
  · intro h
    have lt : r+2*a+1 < b*d := by nlinarith [h]
    have q := (Nat.div_lt_iff_lt_mul hd).mpr lt
    omega

def residualEdgeBulkNeed (K a j r : ℕ) : ℕ :=
  (r+2*threeResidual (j+1) a+1) / (2^(j+1)*3^(K-(j+1)))+1

theorem residualPredecessor_requirement_iff {K bulk a j y r : ℕ} (h : j < K) :
    residualPredecessor K bulk a j y r ↔
      Tc r = y ∧ residualEdgeBulkNeed K a j r ≤ bulk := by
  rw [residualPredecessor_iff h]
  have dpos : 0 < 2^(j+1)*3^(K-(j+1)) := by positivity
  have assoc : 2^(j+1)*(3^(K-(j+1))*bulk) =
      (2^(j+1)*3^(K-(j+1)))*bulk := by ring
  constructor
  · rintro ⟨fit,branch⟩
    have cap : r+2*threeResidual (j+1) a+2 ≤
        (2^(j+1)*3^(K-(j+1)))*bulk := by nlinarith [fit]
    exact ⟨(Tc_predecessor_iff r y).mpr branch,
      (residualGraph_ceiling r (threeResidual (j+1) a)
        (2^(j+1)*3^(K-(j+1))) bulk dpos).mpr cap⟩
  · rintro ⟨trans,need⟩
    have cap := (residualGraph_ceiling r (threeResidual (j+1) a)
      (2^(j+1)*3^(K-(j+1))) bulk dpos).mp need
    exact ⟨by nlinarith [cap],(Tc_predecessor_iff r y).mp trans⟩

def residualGraphBulkNeed (K a : ℕ) (edges : List (ℕ × ℕ × ℕ)) : ℕ :=
  edges.foldr (fun e b ↦ max (residualEdgeBulkNeed K a e.1 e.2.1) b) 0

theorem residualGraphBulkNeed_le_iff {K a bulk : ℕ} (edges : List (ℕ × ℕ × ℕ)) :
    residualGraphBulkNeed K a edges ≤ bulk ↔
      ∀ e ∈ edges, residualEdgeBulkNeed K a e.1 e.2.1 ≤ bulk := by
  induction edges with
  | nil => simp [residualGraphBulkNeed]
  | cons e es ih =>
    change (max (residualEdgeBulkNeed K a e.1 e.2.1) (residualGraphBulkNeed K a es) ≤ bulk) ↔
      ∀ u ∈ e::es, residualEdgeBulkNeed K a u.1 u.2.1 ≤ bulk
    rw [Nat.max_le, ih]
    constructor
    · rintro ⟨head,tail⟩ u hu
      rcases List.mem_cons.mp hu with eq | tailMem
      · simpa [eq] using head
      · exact tail u tailMem
    · intro all
      exact ⟨all e List.mem_cons_self, fun u hu ↦ all u (List.mem_cons_of_mem _ hu)⟩

/-- Exact threshold for a whole finite diagram, not merely a sufficient capacity. -/
theorem residualPredecessor_finite_graph_at_bulk_iff {K a bulk : ℕ}
    (edges : List (ℕ × ℕ × ℕ)) (layers : ∀ e ∈ edges, e.1 < K) :
    (∀ e ∈ edges, residualPredecessor K bulk a e.1 e.2.2 e.2.1) ↔
      (∀ e ∈ edges, Tc e.2.1 = e.2.2) ∧ residualGraphBulkNeed K a edges ≤ bulk := by
  constructor
  · intro all
    constructor
    · intro e mem
      exact ((residualPredecessor_requirement_iff (layers e mem)).mp (all e mem)).1
    · apply (residualGraphBulkNeed_le_iff edges).mpr
      intro e mem
      exact ((residualPredecessor_requirement_iff (layers e mem)).mp (all e mem)).2
  · rintro ⟨valid,cap⟩ e mem
    exact (residualPredecessor_requirement_iff (layers e mem)).mpr
      ⟨valid e mem,(residualGraphBulkNeed_le_iff edges).mp cap e mem⟩

theorem residualPredecessor_finite_graph_least {K a : ℕ}
    (edges : List (ℕ × ℕ × ℕ)) (layers : ∀ e ∈ edges, e.1 < K)
    (valid : ∀ e ∈ edges, Tc e.2.1 = e.2.2) :
    IsLeast {bulk | ∀ e ∈ edges, residualPredecessor K bulk a e.1 e.2.2 e.2.1}
      (residualGraphBulkNeed K a edges) := by
  constructor
  · intro e mem
    exact (residualPredecessor_finite_graph_at_bulk_iff edges layers).mpr
      ⟨valid,le_rfl⟩ e mem
  · intro bulk all
    exact ((residualPredecessor_finite_graph_at_bulk_iff edges layers).mp all).2

theorem residualPredecessor_graph_capacity_example :
    residualGraphBulkNeed 2 5 [(0,3,5),(1,5,8)] = 4 ∧
      (∀ e ∈ [(0,3,5),(1,5,8)], residualPredecessor 2 4 5 e.1 e.2.2 e.2.1) ∧
      ¬ (∀ e ∈ [(0,3,5),(1,5,8)], residualPredecessor 2 3 5 e.1 e.2.2 e.2.1) := by
  refine ⟨by norm_num [residualGraphBulkNeed,residualEdgeBulkNeed,threeResidual],
    ?_,?_⟩
  · have valid : ∀ e ∈ [(0,3,5),(1,5,8)], Tc e.2.1 = e.2.2 := by
      intro e he
      rcases List.mem_cons.mp he with he | he
      · subst e; norm_num [Tc]
      · have eq : e=(1,5,8) := by simpa using he
        subst e; norm_num [Tc]
    have cap : residualGraphBulkNeed 2 5 [(0,3,5),(1,5,8)] ≤ 4 := by norm_num [residualGraphBulkNeed,residualEdgeBulkNeed,threeResidual]
    exact (residualPredecessor_finite_graph_at_bulk_iff
      [(0,3,5),(1,5,8)] (by decide)).mpr ⟨valid,cap⟩
  · intro all
    have h := (residualPredecessor_finite_graph_at_bulk_iff
      [(0,3,5),(1,5,8)] (by decide)).mp all
    norm_num [residualGraphBulkNeed,residualEdgeBulkNeed,threeResidual] at h

theorem residualDenominator_ge_pow_two {K j : ℕ} (h : j < K) :
    2^K ≤ 2^(j+1)*3^(K-(j+1)) := by
  let n := K-(j+1)
  have sum : j+1+n = K := by dsimp [n]; omega
  calc
    2^K = 2^(j+1+n) := by rw [← sum]
    _ = 2^(j+1)*2^n := by rw [Nat.pow_add]
    _ ≤ 2^(j+1)*3^n :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
    _ = 2^(j+1)*3^(K-(j+1)) := by rfl

/-- If a whole K-prefix is bounded below the binary capacity, then bulk one already
realizes it in the zero-wrap class. This is a limitation of a proposed escape argument:
finite-circle readout alone cannot separate such a bounded prefix from the algebraic orbit. -/
theorem bounded_prefix_reads_at_bulk_one {K x M : ℕ}
    (bound : ∀ i < K, TcIter i x ≤ M) (cap : M+2 ≤ 2^K) :
    residualCircleRead K 1 0 x K = some (TcIter K x) := by
  have zero (n : ℕ) : threeResidual n 0 = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [threeResidual,ih]
  have fits : residualReadFits K 1 0 x K := by
    intro i hi
    have state := bound i hi
    have den := residualDenominator_ge_pow_two hi
    rw [zero] at *
    have upper : TcIter i x+2 ≤ 2^(i+1)*3^(K-(i+1)) := by omega
    simpa using upper
  rw [residualCircleRead_eq (Nat.le_refl K)]
  have min := (residualMinimumBulk_le_iff K 0 x K 1).mpr fits
  simp [min]

private theorem le_two_pow (n : ℕ) : n+1 ≤ 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    nlinarith

/-- Any globally bounded accelerated orbit has every sufficiently long prefix readable
with bulk one. The physical circle still grows as 3^K, so this conditional fact neither
asserts a bounded orbit exists nor identifies one fixed circle with an infinite orbit. -/
theorem bounded_orbit_eventually_bulk_one (x M : ℕ)
    (bound : ∀ i, TcIter i x ≤ M) {K : ℕ} (large : M+1 ≤ K) :
    residualCircleRead K 1 0 x K = some (TcIter K x) := by
  have cap : M+2 ≤ 2^(M+1) := le_two_pow (M+1)
  have monotone : 2^(M+1) ≤ 2^K :=
    Nat.pow_le_pow_right (by decide : 0 < 2) large
  apply bounded_prefix_reads_at_bulk_one (M := M)
  · exact fun i _ ↦ bound i
  · omega

private theorem terminal_one_pair (m : ℕ) :
    Accelerated.TcIter (2*m) 1 = 1 ∧ Accelerated.TcIter (2*m+1) 1 = 2 := by
  induction m with
  | zero => norm_num [Accelerated.TcIter, Accelerated.Tc]
  | succ m ih =>
    constructor
    · rw [show 2*(m+1)=2*m+1+1 by omega,
        Accelerated.TcIter_succ, ih.2]
      norm_num [Accelerated.Tc]
    · rw [show 2*(m+1)+1=(2*m+1+1)+1 by omega,
        Accelerated.TcIter_succ, Accelerated.TcIter_succ, ih.2]
      norm_num [Accelerated.Tc]

/-- For the fixed 11/13-step descent alternatives, state 1 is an unavoidable
exception: its two endpoints are 2 and 4, both above 1. Hence any sound trigger set
for this strict-drop disjunction must exclude 1, regardless of how the trigger is defined. -/
theorem strict_drop_trigger_excludes_one (P : ℕ → Prop)
    (sound : ∀ n, P n → CollatzIterate.citer 11 n < n ∨ CollatzIterate.citer 13 n < n) :
    ¬ P 1 := by
  intro h
  have d := sound 1 h
  norm_num [CollatzIterate.citer, CollatzIterate.collatz] at d

/-- Exact finite calibration of the selected set in one period.
Among residues 0,…,255 precisely six are selected (density 3/128); this is a residue
count, not a claim about frequencies along Collatz orbits. -/
theorem selected_residues_mod_256 :
    (List.range 256).filter BlockDescent.selected = [7,15,95,135,143,219] ∧
    ((List.range 256).filter BlockDescent.selected).length = 6 := by
  decide

/-- Exact endpoint check for the terminal state in the selected-drop rule. -/

theorem terminal_one_11_13_endpoints :
    CollatzIterate.citer 11 1 = 2 ∧ CollatzIterate.citer 13 1 = 4 := by
  norm_num [CollatzIterate.citer, CollatzIterate.collatz]

/-- The accelerated terminal Collatz orbit alternates between 1 and 2, neither of which lies in the selected residues. -/
theorem terminal_one_never_selected (k : ℕ) :
    BlockDescent.selected (Accelerated.TcIter k 1) = false := by
  let m := k/2
  have h : k=2*m ∨ k=2*m+1 := by dsimp [m]; omega
  rcases h with h|h
  · rw [h, (terminal_one_pair m).1]
    decide
  · rw [h, (terminal_one_pair m).2]
    decide

/-- The selected-residue mechanism is not a universal trigger over all natural states:
the state zero is rejected. -/
theorem selected_trigger_not_universal :
    ¬ ∀ n, BlockDescent.selected n = true := by
  intro h
  have h0 := h 0
  norm_num [BlockDescent.selected] at h0


private theorem stable_seat_at_standard_time (n t : ℕ) (ht : 0 < t) :
    ∃ j i s, j < t ∧ t = j + oddCount j n+i+1 ∧
      (residualReadSeats (j+1) (n+2) 0 (j+1))[stableThreeCursor n j+1]? = some s ∧
      (tailThreeBlock 0 j s)[i]? = some (citer t n) := by
  have zero (k : ℕ) : threeResidual k 0 = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [threeResidual, ih]
  obtain ⟨j,i,hj,clock,realize⟩ := circleRun_residualThree_every_standard_time n t ht
  obtain ⟨s,seat,state⟩ := realize (j+1) (by omega) 0 (n+2) (by omega)
  exact ⟨j,i,s,hj,clock,by simpa [residualReadSeats, zero] using seat,state⟩

/-- When the common sufficient budget holds, one of the two fixed standard
durations yields a strict descent, read at an actual stable survivor. -/
theorem selected_descent_has_josephus_readout {a n : ℕ}
    (h : BlockDescent.selected (CollatzIterate.citer a n) = true)
    (budget : 243*CollatzIterate.citer a n+287 < 256*n) :
    ∃ d K j i s,
      (d = 11 ∨ d = 13) ∧
      CollatzIterate.citer (a+d) n < n ∧
      j < a+d ∧
      a+d = j + Accelerated.oddCount j n+i+1 ∧
      ((residualReadSeats K (n+2) 0 (j+1))[stableThreeCursor n j+1]?) = some s ∧
      (tailThreeBlock 0 j s)[i]? = some (CollatzIterate.citer (a+d) n) := by
  have finish (d : ℕ) (hd : d = 11 ∨ d = 13) :
      ∃ K j i s,
        j < a+d ∧ a+d = j + oddCount j n+i+1 ∧
        (residualReadSeats K (n+2) 0 (j+1))[stableThreeCursor n j+1]? = some s ∧
        (tailThreeBlock 0 j s)[i]? = some (citer (a+d) n) := by
    have ht : 0 < a+d := by rcases hd with h|h <;> omega
    obtain ⟨j,i,s,hj,clock,seat,state⟩ := stable_seat_at_standard_time n (a+d) ht
    exact ⟨j+1,j,i,s,hj,clock,seat,state⟩
  rcases BlockDescent.after_prefix a n h budget with left | right
  · obtain ⟨K,j,i,s,hj,clock,seat,state⟩ := finish 11 (Or.inl rfl)
    exact ⟨11,K,j,i,s,Or.inl rfl,left,hj,clock,seat,state⟩
  · obtain ⟨K,j,i,s,hj,clock,seat,state⟩ := finish 13 (Or.inr rfl)
    exact ⟨13,K,j,i,s,Or.inr rfl,right,hj,clock,seat,state⟩

/-- A selected block's exact endpoint is read by a stable seat. The sharper
test for strict descent is just whether this endpoint is below the start. -/
theorem selectedBlock_exact_josephus_readout {a n d y : ℕ}
    (h : BlockDescent.selectedBlock (citer a n) = some (d,y)) :
    (d = 11 ∨ d = 13) ∧
    (citer (a+d) n < n ↔ y < n) ∧
    ∃ j i s, j < a+d ∧ a+d = j + oddCount j n+i+1 ∧
      (residualReadSeats (j+1) (n+2) 0 (j+1))[stableThreeCursor n j+1]? = some s ∧
      (tailThreeBlock 0 j s)[i]? = some y := by
  obtain ⟨duration, localEnd⟩ := BlockDescent.selectedBlock_endpoint h
  have endpoint : citer (a+d) n = y := by
    simpa only [citer_add, Nat.add_comm d a] using localEnd
  exact ⟨duration, by rw [endpoint],
    endpoint ▸ stable_seat_at_standard_time n (a+d) (by rcases duration with h|h <;> omega)⟩

/-- A prefix with nonzero time where the common sufficient budget misses a
genuine descending block. -/
theorem selectedBlock_budget_not_necessary :
    BlockDescent.selectedBlock (citer 2 95) = some (11,91) ∧
      citer 2 95 = 143 ∧ citer 13 95 = 91 ∧ 91 < (95 : ℕ) ∧ ¬ (243*citer 2 95+287 < 256*95) := by
  decide

/-- Along any fixed number of sweeps, survivor rank order preserves strict
order of the corresponding original seats. -/
theorem jiter_strictMono_for_cutoff (k : ℕ) : StrictMono (JnextC.jiter k) := by
  induction k with
  | zero => exact fun _ _ h => h
  | succ k ih =>
    intro a b h
    have e := ih h
    change JosephusW.jnext (JnextC.jiter k a) < JosephusW.jnext (JnextC.jiter k b)
    unfold JosephusW.jnext
    omega

/-- Original seat read at sweep `j+1`, with the same adaptive cursor as the
stable-circle construction. -/
def adaptiveOriginalSeat (x j : ℕ) : ℕ :=
  stableThreeSeat (j+1) (stableThreeCursor x j+1)

theorem adaptiveOriginalSeat_eq (x j : ℕ) :
    adaptiveOriginalSeat x j = JnextC.jiter (j+1) (TcIter j x)+2 := by
  unfold adaptiveOriginalSeat stableThreeSeat
  rw [stableThreeCursor_eq, liftThreeRank_shift_two]

/-- The canonical adaptive seat is a physical read in every sufficiently
long zero-tail circle for this start. -/
theorem adaptiveOriginalSeat_realized (K x j : ℕ) (hj : j < K) :
    let b := 3^(K-(j+1))*(x+2)
    (circleRun 3 (alignedThreeFuel (j+1) b)
      (List.range' 1 (3^K*(x+2)))).2[stableThreeCursor x j+1]? =
      some (adaptiveOriginalSeat x j) := by
  rw [stableThreeCursor_eq, adaptiveOriginalSeat_eq]
  exact (circleRun_adaptive_reads_collatz_explicit K x j hj).1

/-- Odd steps advance the raw seat by exactly two Josephus lifts, independent
of the sweep number. -/
theorem adaptiveOriginalSeat_odd_update {x j : ℕ} (odd : TcIter j x % 2 = 1) :
    adaptiveOriginalSeat x (j+1) =
      JnextC.jiter 2 (adaptiveOriginalSeat x j-2)+2 := by
  have h : Tc (TcIter j x) = JosephusW.jnext (TcIter j x) := by
    unfold Tc JosephusW.jnext
    rw [ite_eq_right (by omega)]
  rw [adaptiveOriginalSeat_eq, adaptiveOriginalSeat_eq, Nat.add_sub_cancel,
    TcIter_succ, h, JnextC.jiter_add_steps]
  have e := JnextC.jiter_add_steps (j+1+1) 1 (TcIter j x)
  rw [show 1+(j+1+1)=j+1+2 by omega] at e
  exact congrArg (·+2) e

/-- On a halving step the two seats are lifted from `3u` and `J²(u)`
through the same older sweeps, where the even cursor is `2u`. -/
theorem adaptiveOriginalSeat_even_pair {x j u : ℕ} (even : TcIter j x = 2*u) :
    adaptiveOriginalSeat x j = JnextC.jiter j (3*u)+2 ∧
      adaptiveOriginalSeat x (j+1) = JnextC.jiter j (JnextC.jiter 2 u)+2 := by
  have h : Tc (2*u) = u := by
    unfold Tc
    rw [ite_eq_left (by omega)]
    omega
  have e : JosephusW.jnext (2*u) = 3*u := by unfold JosephusW.jnext; omega
  constructor
  · rw [adaptiveOriginalSeat_eq, even, ← show 1+j = j+1 by omega,
      ← JnextC.jiter_add_steps j 1]
    change JnextC.jiter j (JosephusW.jnext (2*u))+2 = _
    rw [e]
  · rw [adaptiveOriginalSeat_eq, TcIter_succ, even, h, JnextC.jiter_add_steps,
      show 2+j = j+1+1 by omega]

private theorem jnext_two_le_three (u : ℕ) :
    JnextC.jiter 2 u ≤ 3*u ∧ (JnextC.jiter 2 u = 3*u ↔ u ≤ 1) := by
  change JosephusW.jnext (JosephusW.jnext u) ≤ 3*u ∧
    (JosephusW.jnext (JosephusW.jnext u) = 3*u ↔ u ≤ 1)
  unfold JosephusW.jnext
  omega

/-- Comparing consecutive original seat numbers recovers parity: strict
increase occurs exactly on odd accelerated steps. -/
theorem adaptiveOriginalSeat_rises_iff (x j : ℕ) :
    adaptiveOriginalSeat x j < adaptiveOriginalSeat x (j+1) ↔ TcIter j x % 2 = 1 := by
  constructor
  · intro rise
    by_contra h
    have he : TcIter j x = 2*(TcIter j x/2) := by omega
    obtain ⟨l,r⟩ := adaptiveOriginalSeat_even_pair he
    rw [l,r] at rise
    have := (jiter_strictMono_for_cutoff j).monotone (jnext_two_le_three (TcIter j x/2)).1
    omega
  · intro h
    rw [adaptiveOriginalSeat_odd_update h, adaptiveOriginalSeat_eq, Nat.add_sub_cancel,
      Nat.add_lt_add_iff_right]
    have pos : 0 < JnextC.jiter (j+1) (TcIter j x) := by
      change 0 < JosephusW.jnext (JnextC.jiter j (TcIter j x))
      have lt := jiter_strictMono_for_cutoff j (show 0 < TcIter j x by omega)
      unfold JosephusW.jnext
      omega
    change JnextC.jiter (j+1) (TcIter j x) <
      JosephusW.jnext (JosephusW.jnext (JnextC.jiter (j+1) (TcIter j x)))
    unfold JosephusW.jnext
    omega

/-- The only tied seats are the even zero and terminal state two. -/
theorem adaptiveOriginalSeat_ties_iff (x j : ℕ) :
    adaptiveOriginalSeat x j = adaptiveOriginalSeat x (j+1) ↔
      TcIter j x = 0 ∨ TcIter j x = 2 := by
  by_cases he : TcIter j x % 2 = 0
  · have eq : TcIter j x = 2*(TcIter j x/2) := by omega
    obtain ⟨l,r⟩ := adaptiveOriginalSeat_even_pair eq
    rw [l,r,Nat.add_left_inj,(jiter_strictMono_for_cutoff j).injective.eq_iff,
      eq_comm (a := 3*(TcIter j x/2)), (jnext_two_le_three (TcIter j x/2)).2]
    omega
  · have h := (adaptiveOriginalSeat_rises_iff x j).mpr (by omega)
    exact ⟨fun e => by omega, fun e => by omega⟩

/-- A single raw seat does not determine its even successor when the
sweep number is not supplied. -/
theorem no_even_raw_seat_update :
    ¬ ∃ f : ℕ → ℕ, ∀ x j, TcIter j x % 2 = 0 →
      f (adaptiveOriginalSeat x j) = adaptiveOriginalSeat x (j+1) := by
  rintro ⟨f,h⟩
  have a : f 23 = 19 := h 14 0 (by decide)
  have b : f 23 = 20 := h 24 2 (by decide)
  omega

/-- The standard clock can be recovered from comparisons of successive raw
seat numbers: a strict rise takes two standard steps, otherwise one. -/
def adaptiveRawOrderClock (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => adaptiveRawOrderClock x j +
      (if adaptiveOriginalSeat x j < adaptiveOriginalSeat x (j+1) then 2 else 1)

theorem adaptiveRawOrderClock_eq (x j : ℕ) :
    adaptiveRawOrderClock x j = j + oddCount j x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [adaptiveRawOrderClock, ih, oddCount_succ, adaptiveOriginalSeat_rises_iff]
    have h : TcIter j x % 2 = 0 ∨ TcIter j x % 2 = 1 := by omega
    rcases h with h | h <;> simp [h] <;> omega

/-- A threshold for original seats, using the parity of the zero-based cursor
(one less than the zero-based position actually read). -/
def stableThreeDropCutoff (j bound cursor : ℕ) : ℕ :=
  JnextC.jiter (j+1) (if cursor % 2 = 0 then 2*bound else (2*bound+1)/3)+2

theorem stableThreeSeat_below_cutoff_iff (j bound cursor : ℕ) :
    stableThreeSeat (j+1) (cursor+1) < stableThreeDropCutoff j bound cursor ↔
      Tc cursor < bound := by
  unfold stableThreeDropCutoff stableThreeSeat
  rw [liftThreeRank_shift_two, Nat.add_lt_add_iff_right,
    (jiter_strictMono_for_cutoff (j+1)).lt_iff_lt]
  unfold Tc
  split <;> omega

/-- The first standard crossing of a lower threshold occurs at a block's end,
not at the intermediate even state of an odd block. -/
theorem first_standard_crossing_at_block_end {x bound t : ℕ} (ht : 0 < t)
    (hit : citer t x < bound) (first : ∀ u < t, bound ≤ citer u x) :
    ∃ j : ℕ, t = j+1+oddCount (j+1) x ∧
      stableThreeSeat (j+1) (stableThreeCursor x j+1) <
        stableThreeDropCutoff j bound (stableThreeCursor x j) := by
  obtain ⟨j,i,_,hi,clock,read⟩ := stableThreeBlock_covers x t ht
  have hprev : bound ≤ TcIter j x := by
    rw [TcIter_eq_citer]
    exact first _ (by omega)
  rw [stableThreeBlock_eq] at hi read
  simp only [stableThreeCursor_eq, stableThreeSeat_below_cutoff_iff]
  refine ⟨j, ?_⟩
  rw [oddCount_succ]
  by_cases he : TcIter j x % 2 = 0
  · rw [ite_eq_left he] at hi read ⊢
    have hi0 : i = 0 := by simpa using hi
    subst i
    have e : collatz (TcIter j x) = citer t x := by simpa using read
    rw [Tc_eq_collatz_of_even he, e]
    exact ⟨by omega, hit⟩
  · rw [ite_eq_right he] at hi read ⊢
    have hi2 : i < 2 := by simpa using hi
    have ho : TcIter j x % 2 = 1 := by omega
    have hi1 : i = 1 := by
      by_contra h
      have hi0 : i = 0 := by omega
      subst i
      have e : collatz (TcIter j x) = citer t x := by simpa using read
      rw [collatz_odd ho] at e
      omega
    subst i
    have e : collatz (collatz (TcIter j x)) = citer t x := by simpa using read
    rw [Tc_eq_collatz_collatz_of_odd ho, e]
    exact ⟨by omega, hit⟩
/-- In an aligned physical circle, only the original seat number and the
parity of the queried cursor are needed to detect a below-threshold read. -/
theorem aligned_circle_raw_seat_crossing {x bound j b : ℕ}
    (fit : stableThreeCursor x j+1 < 2^(j+1)*b) :
    ∃ s, (circleRun 3 (alignedThreeFuel (j+1) b) (List.range' 1 (3^(j+1)*b))).2[stableThreeCursor x j+1]? = some s ∧
      (s < stableThreeDropCutoff j bound (stableThreeCursor x j) ↔
        TcIter (j+1) x < bound) := by
  refine ⟨stableThreeSeat (j+1) (stableThreeCursor x j+1), stableThreeSeat_realized fit, ?_⟩
  rw [stableThreeSeat_below_cutoff_iff, stableThreeCursor_eq, TcIter_succ]

/-- A hypothetical least counterexample's observed seat never lies below
the parity-specific cutoff, no matter which aligned sweep is queried. -/
theorem least_counterexample_seat_barrier {m : ℕ} (hm : LeastCounterexample.IsLeast m)
    (j : ℕ) :
    stableThreeDropCutoff j m (stableThreeCursor m j) ≤
      stableThreeSeat (j+1) (stableThreeCursor m j+1) := by
  apply Nat.le_of_not_gt
  intro h
  have drop := (stableThreeSeat_below_cutoff_iff j m (stableThreeCursor m j)).mp h
  rw [stableThreeCursor_eq, ← TcIter_succ, TcIter_eq_citer] at drop
  exact LeastCounterexample.least_not_descend m hm _ drop

private def evenCrossingIndex : ℕ ↪ ℕ :=
  ⟨fun u => 2*u, fun _ _ e => by dsimp at e; omega⟩

private def oddCrossingIndex : ℕ ↪ ℕ :=
  ⟨fun u => 2*u+1, fun _ _ e => by dsimp at e; omega⟩

private def stableCrossingSeat (j : ℕ) : ℕ ↪ ℕ :=
  ⟨fun r => stableThreeSeat (j+1) (r+1), fun a b e => by
    change stableThreeSeat (j+1) (a+1) = stableThreeSeat (j+1) (b+1) at e
    simp only [stableThreeSeat, liftThreeRank_shift_two, Nat.add_left_inj] at e
    exact (jiter_strictMono_for_cutoff (j+1)).injective e⟩

/-- The original seat numbers at the queried ranks which pass the
parity-specific cutoff. The search is only over ranks in the physical circle. -/
def alignedCrossingSeats (j b bound : ℕ) : Finset ℕ :=
  let C := 2^(j+1)*b
  ((Finset.range C).filter fun r => r+1 < C ∧
    stableThreeSeat (j+1) (r+1) < stableThreeDropCutoff j bound r).map
      (stableCrossingSeat j)

private theorem low_cursor_parity (r B : ℕ) :
    Tc r < B ↔ (∃ u < B, r = 2*u) ∨ (∃ u < B/3, r = 2*u+1) := by
  unfold Tc
  by_cases he : r % 2 = 0
  · rw [ite_eq_left he]
    constructor
    · intro h
      exact Or.inl ⟨r/2,h,by omega⟩
    · rintro (⟨u,hu,e⟩ | ⟨u,hu,e⟩) <;> omega
  · rw [ite_eq_right he]
    constructor
    · intro h
      exact Or.inr ⟨r/2,by omega,by omega⟩
    · rintro (⟨u,hu,e⟩ | ⟨u,hu,e⟩) <;> omega

private theorem alignedCrossingRanks_split (j C B : ℕ) :
    (Finset.range C).filter (fun r => r+1 < C ∧
      stableThreeSeat (j+1) (r+1) < stableThreeDropCutoff j B r) =
      (Finset.range (min B (C/2))).map evenCrossingIndex ∪
      (Finset.range (min (B/3) ((C-1)/2))).map oddCrossingIndex := by
  ext r
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_map,
    stableThreeSeat_below_cutoff_iff, low_cursor_parity, evenCrossingIndex,
    oddCrossingIndex]
  constructor
  · rintro ⟨hr,fit,⟨u,hu,e⟩ | ⟨u,hu,e⟩⟩
    · exact Or.inl ⟨u, by omega, e.symm⟩
    · exact Or.inr ⟨u, by omega, e.symm⟩
  · rintro (⟨u,hu,e⟩ | ⟨u,hu,e⟩)
    · change 2*u = r at e
      exact ⟨by omega,by omega,Or.inl ⟨u,by omega,e.symm⟩⟩
    · change 2*u+1 = r at e
      exact ⟨by omega,by omega,Or.inr ⟨u,by omega,e.symm⟩⟩

/-- Exact finite capacity law, including circles too small to contain both lanes. -/
theorem alignedCrossingSeats_card (j b B : ℕ) :
    let C := 2^(j+1)*b
    (alignedCrossingSeats j b B).card = min B (C/2) + min (B/3) ((C-1)/2) := by
  dsimp
  rw [alignedCrossingSeats, Finset.card_map, alignedCrossingRanks_split]
  have hd (a b : ℕ) :
      Disjoint ((Finset.range a).map evenCrossingIndex)
        ((Finset.range b).map oddCrossingIndex) := by
    rw [Finset.disjoint_left]
    intro r he ho
    obtain ⟨u,_,eu⟩ := Finset.mem_map.mp he
    obtain ⟨v,_,ev⟩ := Finset.mem_map.mp ho
    change 2*u = r at eu
    change 2*v+1 = r at ev
    omega
  rw [Finset.card_union_of_disjoint (hd _ _)]
  simp

/-- The finite set consists exactly of actual observed circle seats that
pass the cutoff. Index zero is deliberately not queried. -/
theorem mem_alignedCrossingSeats_iff (j b B s : ℕ) :
    s ∈ alignedCrossingSeats j b B ↔
      ∃ r : ℕ, (circleRun 3 (alignedThreeFuel (j+1) b)
        (List.range' 1 (3^(j+1)*b))).2[r+1]? = some s ∧
        s < stableThreeDropCutoff j B r := by
  constructor
  · intro hs
    obtain ⟨r,hr,e⟩ := Finset.mem_map.mp hs
    have ⟨fit,hlt⟩ := (Finset.mem_filter.mp hr).2
    change stableThreeSeat (j+1) (r+1) = s at e
    exact ⟨r,e ▸ stableThreeSeat_realized fit,e ▸ hlt⟩
  · rintro ⟨r,hr,hs⟩
    have fit : r+1 < 2^(j+1)*b := by
      have h := (List.getElem?_eq_some_iff.mp hr).1
      rw [circleRun_alignedThree] at h
      simpa using h
    have e : stableThreeSeat (j+1) (r+1) = s :=
      Option.some.inj ((stableThreeSeat_realized fit).symm.trans hr)
    exact Finset.mem_map.mpr ⟨r,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),fit,e.symm ▸ hs⟩,e⟩

/-- Once the circle is large enough, the count no longer depends on the
number of completed sweeps or the bulk. -/
theorem alignedCrossingSeats_card_stable (j b B : ℕ) (fit : 2*B ≤ 2^(j+1)*b) :
    (alignedCrossingSeats j b B).card = B + B/3 := by
  rw [alignedCrossingSeats_card]
  have hB : B ≤ 2^(j+1)*b/2 := by omega
  have hOdd : B/3 ≤ (2^(j+1)*b-1)/2 := by omega
  rw [min_eq_left hB, min_eq_left hOdd]

/-- Layer-labelled finite accelerated orbit edges. -/
def residualOrbitEdges (x : ℕ) : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => []
  | k+1 => residualOrbitEdges x k ++ [(k, TcIter k x, TcIter (k+1) x)]

theorem residualOrbitEdges_mem {x K j : ℕ} (h : j < K) :
    (j, TcIter j x, TcIter (j+1) x) ∈ residualOrbitEdges x K := by
  induction K with
  | zero => omega
  | succ K ih =>
    simp only [residualOrbitEdges]
    by_cases old : j < K
    · exact List.mem_append.mpr (Or.inl (ih old))
    · have eq : j = K := by omega
      subst j
      exact List.mem_append.mpr (Or.inr (by simp))

theorem residualOrbitEdges_layers (x K : ℕ) :
    ∀ e ∈ residualOrbitEdges x K, e.1 < K := by
  induction K with
  | zero => simp [residualOrbitEdges]
  | succ K ih =>
    intro e mem
    simp only [residualOrbitEdges, List.mem_append, List.mem_singleton] at mem
    rcases mem with old | last
    · exact Nat.lt_trans (ih e old) (by omega)
    · cases last
      omega

theorem residualOrbitEdges_valid (x K : ℕ) :
    ∀ e ∈ residualOrbitEdges x K, Tc e.2.1 = e.2.2 := by
  induction K with
  | zero => simp [residualOrbitEdges]
  | succ K ih =>
    intro e mem
    simp only [residualOrbitEdges, List.mem_append, List.mem_singleton] at mem
    rcases mem with old | last
    · exact ih e old
    · cases last
      exact (TcIter_succ _ _).symm

/-- Every finite accelerated Collatz path is represented edge by edge by actual
survivor reads in one report-three circle at one fixed wrap class. -/
theorem residualOrbitPath_in_one_circle (x K a : ℕ) :
    ∃ bulk, ∀ j < K, residualPredecessor K bulk a j (TcIter (j+1) x) (TcIter j x) := by
  have layers := residualOrbitEdges_layers x K
  have valid := residualOrbitEdges_valid x K
  obtain ⟨bulk,all⟩ :=
    (residualPredecessor_finite_graph_iff (residualOrbitEdges x K) layers).mpr valid
  refine ⟨bulk,fun j hj ↦ ?_⟩
  exact all (j,TcIter j x,TcIter (j+1) x) (residualOrbitEdges_mem hj)

def residualOrbitEdgeList (x K : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range K).map (fun j ↦ (j,TcIter j x,TcIter (j+1) x))

theorem residualOrbitEdgeList_layer (x K : ℕ) :
    ∀ e ∈ residualOrbitEdgeList x K, e.1 < K := by
  intro e mem
  rcases List.mem_map.mp mem with ⟨j,hj,rfl⟩
  exact List.mem_range.mp hj

theorem residualOrbitEdgeList_valid (x K : ℕ) :
    ∀ e ∈ residualOrbitEdgeList x K, Tc e.2.1 = e.2.2 := by
  intro e mem
  rcases List.mem_map.mp mem with ⟨j,hj,rfl⟩
  exact TcIter_succ j x

/-- The exact common bulk threshold for all transition edges in the first K accelerated
steps is the maximum of the single-edge thresholds. -/
theorem residualOrbitPath_capacity_iff (x K a bulk : ℕ) :
    (∀ j < K, residualPredecessor K bulk a j (TcIter (j+1) x) (TcIter j x)) ↔
      residualGraphBulkNeed K a (residualOrbitEdgeList x K) ≤ bulk := by
  have pathEdges :
      (∀ j < K, residualPredecessor K bulk a j (TcIter (j+1) x) (TcIter j x)) ↔
      ∀ e ∈ residualOrbitEdgeList x K, residualPredecessor K bulk a e.1 e.2.2 e.2.1 := by
    constructor
    · intro h e mem
      rcases List.mem_map.mp mem with ⟨j,hj,rfl⟩
      exact h j (List.mem_range.mp hj)
    · intro h j hj
      exact h (j,TcIter j x,TcIter (j+1) x)
        (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩)
  have valid := residualOrbitEdgeList_valid x K
  rw [pathEdges, residualPredecessor_finite_graph_at_bulk_iff
    (residualOrbitEdgeList x K) (residualOrbitEdgeList_layer x K)]
  constructor
  · rintro ⟨_,need⟩
    exact need
  · intro need
    exact ⟨valid,need⟩

theorem TcIter_add_bridge (a b n : ℕ) :
    TcIter (a+b) n = TcIter b (TcIter a n) := by
  induction b with
  | zero => simp [TcIter]
  | succ b ih =>
    rw [Nat.add_succ, TcIter_succ, TcIter_succ, ih]

private theorem tc_twice_sub_one (u : ℕ) (hu : 0 < u) :
    Tc (2*u-1) = 3*u-1 := by
  unfold Tc
  rw [ite_eq_right (by omega : ¬ (2*u-1) % 2 = 0)]
  omega

private theorem tcIter_selected_avoid_witness (K q : ℕ) (hq : 0 < q)
    (i : ℕ) (hi : i ≤ K) :
    ∃ r : ℕ, 0 < r ∧ TcIter i (256*(2^K*q)-1) = 256*r-1 := by
  induction K generalizing q i with
  | zero =>
      have : i = 0 := by omega
      subst i
      exact ⟨q, hq, by simp [TcIter]⟩
  | succ K ih =>
      cases i with
      | zero =>
          exact ⟨2^(K+1)*q, by positivity, rfl⟩
      | succ i =>
          have harg : 256*(2^(K+1)*q)-1 = 2*(256*(2^K*q))-1 := by
            rw [pow_succ]
            ring_nf
          have hfirst : Tc (256*(2^(K+1)*q)-1) = 256*(2^K*(3*q))-1 := by
            rw [harg, tc_twice_sub_one _ (by positivity)]
            ring_nf
          rw [show i+1 = 1+i by omega, TcIter_add_bridge]
          change ∃ r : ℕ, 0 < r ∧
            TcIter i (Tc (256*(2^(K+1)*q)-1)) = 256*r-1
          rw [hfirst]
          exact ih (3*q) (by omega) i (by omega)

/-- The all-odd prefix starting at `256 * 2^K * q - 1`, with `q > 0`,
avoids both the terminal accelerated states and the selected residue filter
through time `K`. The start depends on the horizon. -/
theorem selected_avoid_prefix (K q : ℕ) (hq : 0 < q) :
    ∀ i ≤ K, 2 < TcIter i (256*(2^K*q)-1) ∧
      BlockDescent.selected (TcIter i (256*(2^K*q)-1)) = false := by
  intro i hi
  obtain ⟨r, hr, e⟩ := tcIter_selected_avoid_witness K q hq i hi
  rw [e]
  have h128 : (256*r-1) % 128 = 127 := by omega
  have h256 : (256*r-1) % 256 = 255 := by omega
  exact ⟨by omega, by simp [BlockDescent.selected, h128, h256]⟩

/-- The finite orbit that avoids the trigger is still read in a report-three
Josephus circle. Existence of the read does not entail a selected-residue hit. -/
theorem selected_avoid_prefix_in_one_circle (K a : ℕ) :
    ∃ x bulk, (∀ i ≤ K, 2 < TcIter i x ∧ BlockDescent.selected (TcIter i x) = false) ∧
      ∀ i < K, residualPredecessor K bulk a i (TcIter (i+1) x) (TcIter i x) := by
  let x := 256*(2^K*1)-1
  obtain ⟨bulk, hbulk⟩ := residualOrbitPath_in_one_circle x K a
  exact ⟨x, bulk, selected_avoid_prefix K 1 (by decide), hbulk⟩
/-- No uniform horizon guarantees either a terminal state or a selected-residue
hit from every start above two. This does not assert that a single orbit avoids
the filter forever without reaching the terminal orbit. -/
theorem no_uniform_terminal_or_selected_horizon :
    ¬ ∃ K : ℕ, ∀ x : ℕ, 2 < x →
      ∃ i ≤ K, TcIter i x ≤ 2 ∨ BlockDescent.selected (TcIter i x) = true := by
  rintro ⟨K, hK⟩
  let x := 256*(2^K*1)-1
  have avoid : ∀ i ≤ K, 2 < TcIter i x ∧ BlockDescent.selected (TcIter i x) = false :=
    selected_avoid_prefix K 1 (by decide)
  have hx : 2 < x := (avoid 0 (Nat.zero_le K)).1
  obtain ⟨i, hi, hit | hit⟩ := hK x hx
  · exact (not_le_of_gt (avoid i hi).1) hit
  · simp [(avoid i hi).2] at hit

/-- Once the queried position fits, being in the low-seat set is equivalent
to the next accelerated state crossing the threshold. -/
theorem stableThreeSeat_mem_alignedCrossingSeats_iff {j b B r : ℕ}
    (fit : r+1 < 2^(j+1)*b) :
    stableThreeSeat (j+1) (r+1) ∈ alignedCrossingSeats j b B ↔ Tc r < B := by
  change stableCrossingSeat j r ∈ alignedCrossingSeats j b B ↔ Tc r < B
  unfold alignedCrossingSeats
  constructor
  · intro h
    obtain ⟨u, hu, e⟩ := Finset.mem_map.mp h
    have eq : u = r := (stableCrossingSeat j).injective e
    subst u
    exact (stableThreeSeat_below_cutoff_iff j B r).mp (Finset.mem_filter.mp hu).2.2
  · intro h
    exact Finset.mem_map.mpr ⟨r, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), fit, (stableThreeSeat_below_cutoff_iff j B r).mpr h⟩, rfl⟩

/-- Every available low-seat set can have its full stable cardinality while
the actual read misses all of those sets for a prescribed finite horizon.
The start varies with the horizon, but the failure holds in every extension
of that horizon using the same start. -/
theorem saturated_crossing_sets_can_be_avoided (K : ℕ) :
    ∃ x > 2, ∀ L ≥ K, ∀ j < K,
      let b := 3^(L-(j+1))*(x+2)
      let seats := (circleRun 3 (alignedThreeFuel (j+1) b)
        (List.range' 1 (3^L*(x+2)))).2
      (alignedCrossingSeats j b x).card = x+x/3 ∧
        ∃ s, seats[stableThreeCursor x j+1]? = some s ∧
          s ∉ alignedCrossingSeats j b x := by
  let x := 256*(2^K*1)-1
  have avoid (i : ℕ) (hi : i ≤ K) := tcIter_selected_avoid_witness K 1 (by decide) i hi
  have up (i : ℕ) (hi : i < K) : TcIter i x < TcIter (i+1) x := by
    obtain ⟨r,hr,e⟩ := avoid i (by omega)
    rw [TcIter_succ, show TcIter i x = 256*r-1 from e,
      show 256*r-1 = 2*(128*r)-1 by omega, tc_twice_sub_one _ (by omega)]
    omega
  have high (i : ℕ) (hi : i ≤ K) : x ≤ TcIter i x := by
    induction i with
    | zero => rfl
    | succ i ih => exact (ih (by omega)).trans (up i (by omega)).le
  have start : 2 < x := (selected_avoid_prefix K 1 (by decide) 0 (Nat.zero_le K)).1
  refine ⟨x,start,?_⟩
  intro L hL j hj
  let b := 3^(L-(j+1))*(x+2)
  have big : x+2 ≤ b := by
    dsimp [b]
    have p : 1 ≤ (3:ℕ)^(L-(j+1)) := Nat.succ_le_of_lt (by positivity)
    simpa only [one_mul] using (Nat.mul_le_mul_right (x+2) p)
  have fit : stableThreeCursor x j+1 < 2^(j+1)*b := by
    rw [stableThreeCursor_eq]
    have h := (accelerated_seat_budget j x).trans (Nat.mul_le_mul_left (2^j) big)
    have h' : 2^j*b ≤ 2^(j+1)*b := by rw [pow_succ, mul_right_comm]; omega
    omega
  have saturated : 2*x ≤ 2^(j+1)*b := by
    have f : 1 ≤ (2:ℕ)^j := Nat.succ_le_of_lt (by positivity)
    calc
      2*x ≤ 2*b := by omega
      _ ≤ 2*(2^j*b) := Nat.mul_le_mul_left 2 (by simpa using Nat.mul_le_mul_right b f)
      _ = 2^(j+1)*b := by rw [pow_succ]; ring
  have init : 3^L*(x+2) = 3^(j+1)*b := by
    dsimp [b]
    rw [← mul_assoc, ← pow_add, show j+1+(L-(j+1)) = L by omega]
  refine ⟨alignedCrossingSeats_card_stable j b x saturated, ?_⟩
  change ∃ s, (circleRun 3 (alignedThreeFuel (j+1) b)
    (List.range' 1 (3^L*(x+2)))).2[stableThreeCursor x j+1]? = some s ∧
      s ∉ alignedCrossingSeats j b x
  rw [init]
  refine ⟨stableThreeSeat (j+1) (stableThreeCursor x j+1), stableThreeSeat_realized fit, ?_⟩
  rw [stableThreeSeat_mem_alignedCrossingSeats_iff fit, stableThreeCursor_eq, ← TcIter_succ]
  exact Nat.not_lt.mpr (high (j+1) (by omega))

private theorem tcIter_halving_prefix (k r : ℕ) : TcIter k (2^k*r) = r := by
  induction k with
  | zero => simp [TcIter]
  | succ k ih =>
    have step : Tc (2^(k+1)*r) = 2^k*r := by
      rw [pow_succ, mul_right_comm]
      unfold Tc
      rw [ite_eq_left (by omega)]
      omega
    calc
      TcIter (k+1) (2^(k+1)*r) = TcIter (1+k) (2^(k+1)*r) := by rw [Nat.add_comm k 1]
      _ = TcIter k (Tc (2^(k+1)*r)) := TcIter_add_bridge 1 k _
      _ = r := by rw [step,ih]

private theorem two_mul_three_pow_lower (n : ℕ) :
    (n+2)*2^n ≤ 2*3^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, pow_succ]
    calc
      (n+1+2)*(2^n*2) ≤ 3*((n+2)*2^n) := by
        calc
          _ = (2*(n+1+2))*2^n := by ring
          _ ≤ (3*(n+2))*2^n := Nat.mul_le_mul_right _ (by omega)
          _ = _ := by ring
      _ ≤ 3*(2*3^n) := Nat.mul_le_mul_left 3 ih
      _ = 2*(3^n*3) := by ring

private theorem even_raw_seat_collision_from_zero (j D : ℕ) (hj : 4*D+11 ≤ j) :
    ∃ x y, 2 < TcIter 0 x ∧ 2 < TcIter j y ∧
      TcIter 0 x % 2 = 0 ∧ TcIter j y % 2 = 0 ∧
      adaptiveOriginalSeat x 0 = adaptiveOriginalSeat y j ∧
      adaptiveOriginalSeat x 1+D < adaptiveOriginalSeat y (j+1) := by
  let n := j-1
  have hjn : n+1 = j := by dsimp [n]; omega
  have hn : 4*D+10 ≤ n := by omega
  let q := JnextC.jiter n 6 % 2
  let a := 2^(n-3)*q
  let v := 8*a+2
  let Y := JnextC.jiter n (36*a+9)
  let Z := JnextC.jiter n (27*a+8)
  have nv : 3*v = 2^n*(3*q)+6 := by
    have en : 2^n = 2^3*2^(n-3) := by
      rw [← pow_add]
      congr 1
      omega
    rw [en]
    dsimp [v,a]
    ring
  have liftY : JnextC.jiter (n+1) (3*v) = Y := by
    rw [← show 1+n = n+1 by omega, ← JnextC.jiter_add_steps n 1]
    change JnextC.jiter n (JosephusW.jnext (3*v)) = Y
    have h : JosephusW.jnext (3*v) = 36*a+9 := by
      unfold JosephusW.jnext
      dsimp [v]
      omega
    rw [h]
  have liftZ : JnextC.jiter (n+1) (JnextC.jiter 2 v) = Z := by
    rw [← show 1+n = n+1 by omega, ← JnextC.jiter_add_steps n 1]
    change JnextC.jiter n (JosephusW.jnext (JosephusW.jnext (JosephusW.jnext v))) = Z
    have h : JosephusW.jnext (JosephusW.jnext (JosephusW.jnext v)) = 27*a+8 := by
      unfold JosephusW.jnext
      dsimp [v]
      omega
    rw [h]
  have Ymultiple : Y % 3 = 0 := by
    have A : JnextC.jiter n (3*v) % 2 = 0 := by
      rw [nv, JnextC.jiter_add_modulus_mul, Nat.add_mod, Nat.mul_mod (3^n),
        Nat.pow_mod]
      norm_num
      dsimp [q]
      omega
    rw [← liftY]
    change JosephusW.jnext (JnextC.jiter n (3*v)) % 3 = 0
    unfold JosephusW.jnext
    omega
  let u := Y/3
  let T := JnextC.jiter 2 u
  have yu : Y = 3*u := by dsimp [u]; omega
  have Tlt : 4*T < 3*Y+9 := by
    have h := JnextC.jiter_lt 2 u
    norm_num at h
    rw [yu]
    change 4*JnextC.jiter 2 u < 3*(3*u)+9
    omega
  have Ylt : 2^n*Y < 3^n*(36*a+10) := by simpa [Y] using JnextC.jiter_lt n (36*a+9)
  have Zge : 3^n*(27*a+8) ≤ 2^n*Z := by
    change _ ≤ 2^n*JnextC.jiter n (27*a+8)
    rw [JnextC.jiter_expand]
    omega
  have scale : (4*D+9)*2^n ≤ 2*3^n := by
    exact (Nat.mul_le_mul_right _ (show 4*D+9 ≤ n+2 by omega)).trans
      (two_mul_three_pow_lower n)
  have gap : T+D < Z := by
    apply Nat.lt_of_mul_lt_mul_left (a := 4*2^n)
    calc
      4*2^n*(T+D) = (4*D)*2^n+2^n*(4*T) := by ring
      _ < (4*D)*2^n+2^n*(3*Y+9) :=
        Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left Tlt (by positivity)) _
      _ = 3*(2^n*Y)+(4*D+9)*2^n := by ring
      _ ≤ 3*(3^n*(36*a+10))+2*3^n :=
        Nat.add_le_add (Nat.mul_le_mul_left _ Ylt.le) scale
      _ = 4*(3^n*(27*a+8)) := by ring
      _ ≤ 4*2^n*Z := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 4 Zge
  have ybig : 6 ≤ Y := by
    rw [← liftY]
    have hh (k z : ℕ) : z ≤ JnextC.jiter k z := by
      induction k with
      | zero => rfl
      | succ k ih =>
        apply ih.trans
        change JnextC.jiter k z ≤ JosephusW.jnext (JnextC.jiter k z)
        unfold JosephusW.jnext
        omega
    exact (show 6 ≤ 3*v by dsimp [v]; omega).trans (hh _ _)
  let x := 2*u
  let y := 2^(n+1)*(2*v)
  have ex : TcIter 0 x = 2*u := rfl
  have ey : TcIter (n+1) y = 2*v := tcIter_halving_prefix _ _
  obtain ⟨lx,rx⟩ := adaptiveOriginalSeat_even_pair ex
  obtain ⟨ly,ry⟩ := adaptiveOriginalSeat_even_pair ey
  change adaptiveOriginalSeat x 0 = 3*u+2 at lx
  rw [liftY] at ly
  rw [liftZ] at ry
  rw [hjn] at ey ly ry
  refine ⟨x,y,by rw [ex]; omega,by rw [ey]; dsimp [v]; omega,
    by rw [ex]; omega,by rw [ey]; omega,by rw [lx,ly,yu],?_⟩
  rw [rx,ry]
  change T+2+D < Z+2
  omega

private theorem adaptiveOriginalSeat_pad (i x j : ℕ) :
    adaptiveOriginalSeat (2^i*x) (i+j) =
      JnextC.jiter i (adaptiveOriginalSeat x j-2)+2 := by
  rw [adaptiveOriginalSeat_eq, adaptiveOriginalSeat_eq, Nat.add_sub_cancel,
    TcIter_add_bridge, tcIter_halving_prefix, JnextC.jiter_add_steps]
  congr 2
  omega

private theorem jiter_preserves_gap (i a D : ℕ) :
    JnextC.jiter i a + D ≤ JnextC.jiter i (a+D) := by
  induction D with
  | zero => simp
  | succ D ih =>
    have h := jiter_strictMono_for_cutoff i (show a+D < a+(D+1) by omega)
    omega

/-- The gap construction works at every pair of sufficiently separated sweeps. -/
theorem even_raw_seat_collision_at_rounds (i j D : ℕ) (spread : i+4*D+11 ≤ j) :
    ∃ x y, 2 < TcIter i x ∧ 2 < TcIter j y ∧
      TcIter i x % 2 = 0 ∧ TcIter j y % 2 = 0 ∧
      adaptiveOriginalSeat x i = adaptiveOriginalSeat y j ∧
      adaptiveOriginalSeat x (i+1)+D < adaptiveOriginalSeat y (j+1) := by
  let d := j-i
  have join : i+d = j := by dsimp [d]; omega
  obtain ⟨x,y,bx,by_,ex,ey,same,gap⟩ :=
    even_raw_seat_collision_from_zero d D (by omega)
  have px : TcIter i (2^i*x) = TcIter 0 x := tcIter_halving_prefix i x
  have py : TcIter j (2^i*y) = TcIter d y := by
    rw [← join,TcIter_add_bridge,tcIter_halving_prefix]
  refine ⟨2^i*x,2^i*y,by simpa only [px],by simpa only [py],
    by simpa only [px],by simpa only [py],?_,?_⟩
  · calc
      adaptiveOriginalSeat (2^i*x) i = JnextC.jiter i (adaptiveOriginalSeat x 0-2)+2 :=
        adaptiveOriginalSeat_pad i x 0
      _ = JnextC.jiter i (adaptiveOriginalSeat y d-2)+2 := by rw [same]
      _ = adaptiveOriginalSeat (2^i*y) j := by rw [← join, adaptiveOriginalSeat_pad]
  · rw [← show i+(d+1) = j+1 by omega, adaptiveOriginalSeat_pad, adaptiveOriginalSeat_pad]
    have hx : 2 ≤ adaptiveOriginalSeat x 1 := by rw [adaptiveOriginalSeat_eq]; omega
    have hy : 2 ≤ adaptiveOriginalSeat y (d+1) := by rw [adaptiveOriginalSeat_eq]; omega
    have strict := jiter_strictMono_for_cutoff i (show
      adaptiveOriginalSeat x 1-2+D < adaptiveOriginalSeat y (d+1)-2 by omega)
    have le := jiter_preserves_gap i (adaptiveOriginalSeat x 1-2) D
    omega

/-- Any phase label chosen from a fixed finite alphabet loses enough information
to rule out a uniform additive error bound for even successors. -/
theorem no_bounded_error_even_raw_seat_rule_finite (M E : ℕ) (tag : ℕ → Fin M) :
    ¬ ∃ f : Fin M → ℕ → ℕ, ∀ x j, 2 < TcIter j x → TcIter j x % 2 = 0 →
      f (tag j) (adaptiveOriginalSeat x j) ≤ adaptiveOriginalSeat x (j+1)+E ∧
      adaptiveOriginalSeat x (j+1) ≤ f (tag j) (adaptiveOriginalSeat x j)+E := by
  rintro ⟨f,h⟩
  let stride := 4*(2*E)+11
  let palette : Fin (M+1) → Fin M := fun i => tag (i.val*stride)
  have hn : ¬ Function.Injective palette := by
    intro injective
    have card := Fintype.card_le_of_injective palette injective
    simp only [Fintype.card_fin] at card
    omega
  have pair : ∃ a b : Fin (M+1), a < b ∧ palette a = palette b := by
    by_contra noPair
    apply hn
    intro a b eq
    rcases lt_trichotomy a b with lt | same | gt
    · exact False.elim (noPair ⟨a,b,lt,eq⟩)
    · exact same
    · exact False.elim (noPair ⟨b,a,gt,eq.symm⟩)
  obtain ⟨a,b,ab,sameTag⟩ := pair
  have spread : a.val*stride+stride ≤ b.val*stride := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (show a.val+1 ≤ b.val from ab)
  obtain ⟨x,y,bx,by_,ex,ey,sameSeat,gap⟩ :=
    even_raw_seat_collision_at_rounds _ _ (2*E) spread
  have p := (h x (a.val*stride) bx ex).1
  have q := (h y (b.val*stride) by_ ey).2
  change tag (a.val*stride) = tag (b.val*stride) at sameTag
  rw [← sameTag, ← sameSeat] at q
  omega

/-- Even after retaining the sweep index modulo any positive modulus,
equal raw seats can have even nonterminal successors arbitrarily far apart. -/
theorem even_raw_seat_collision_same_round_residue (m D : ℕ) (hm : 0 < m) :
    ∃ x y j, j % m = 0 ∧ 2 < TcIter 0 x ∧ 2 < TcIter j y ∧
      TcIter 0 x % 2 = 0 ∧ TcIter j y % 2 = 0 ∧
      adaptiveOriginalSeat x 0 = adaptiveOriginalSeat y j ∧
      adaptiveOriginalSeat x 1+D < adaptiveOriginalSeat y (j+1) := by
  let j := m*(4*D+11)
  have hj : 4*D+11 ≤ j := by
    simpa only [one_mul] using Nat.mul_le_mul_right (4*D+11) (show 1 ≤ m by omega)
  obtain ⟨x,y,h⟩ := even_raw_seat_collision_from_zero j D hj
  exact ⟨x,y,j,Nat.mod_eq_zero_of_dvd ⟨4*D+11,rfl⟩,h⟩

/-- Even when both cursors are nonterminal and even, equal current original
seats can have successors separated by an arbitrarily large prescribed gap,
if the sweep index is discarded. -/
theorem even_raw_seat_collision_unbounded (D : ℕ) :
    ∃ x y j, 2 < TcIter 0 x ∧ 2 < TcIter j y ∧
      TcIter 0 x % 2 = 0 ∧ TcIter j y % 2 = 0 ∧
      adaptiveOriginalSeat x 0 = adaptiveOriginalSeat y j ∧
      adaptiveOriginalSeat x 1+D < adaptiveOriginalSeat y (j+1) := by
  obtain ⟨x,y,j,_,h⟩ := even_raw_seat_collision_same_round_residue 1 D (by decide)
  exact ⟨x,y,j,h⟩

/-- Knowing the round modulo any fixed positive modulus is insufficient
for uniformly bounded additive error in the even successor. -/
theorem no_bounded_error_even_raw_seat_rule_mod (m E : ℕ) (hm : 0 < m) :
    ¬ ∃ f : ℕ → ℕ → ℕ, ∀ x j, 2 < TcIter j x → TcIter j x % 2 = 0 →
      f (j % m) (adaptiveOriginalSeat x j) ≤ adaptiveOriginalSeat x (j+1)+E ∧
      adaptiveOriginalSeat x (j+1) ≤ f (j % m) (adaptiveOriginalSeat x j)+E := by
  rintro ⟨f,h⟩
  obtain ⟨x,y,j,phase,bx,by_,ex,ey,e,gap⟩ :=
    even_raw_seat_collision_same_round_residue m (2*E) hm
  have p := (h x 0 bx ex).1
  change f (0 % m) (adaptiveOriginalSeat x 0) ≤ adaptiveOriginalSeat x 1+E at p
  rw [Nat.zero_mod] at p
  have q := (h y j by_ ey).2
  rw [phase, ← e] at q
  omega

/-- For a canonical original seat, the full sweep index allows exact recovery
of the cursor by one scaled integer quotient, with no repeated unlifting. -/
theorem adaptiveOriginalSeat_scaled_quotient (x j : ℕ) :
    (2^(j+1)*(adaptiveOriginalSeat x j-2)) / 3^(j+1) = TcIter j x := by
  rw [adaptiveOriginalSeat_eq, Nat.add_sub_cancel]
  apply Nat.div_eq_of_lt_le
  · rw [JnextC.jiter_expand, Nat.mul_comm (TcIter j x)]
    exact Nat.le_add_right _ _
  · have h := JnextC.jiter_lt (j+1) (TcIter j x)
    simpa only [Nat.mul_comm (TcIter j x+1)] using h

/-- No function of the raw seat alone can approximate all nonterminal
even successors with one uniform additive error. -/
theorem no_bounded_error_even_raw_seat_rule (E : ℕ) :
    ¬ ∃ f : ℕ → ℕ, ∀ x j, 2 < TcIter j x → TcIter j x % 2 = 0 →
      f (adaptiveOriginalSeat x j) ≤ adaptiveOriginalSeat x (j+1)+E ∧
      adaptiveOriginalSeat x (j+1) ≤ f (adaptiveOriginalSeat x j)+E := by
  rintro ⟨f,h⟩
  exact no_bounded_error_even_raw_seat_rule_mod 1 E (by decide) ⟨fun _ s => f s,h⟩

theorem TcIter_period_multiple {x p q : ℕ} (cycle : TcIter p x = x) :
    TcIter (p*q) x = x := by
  induction q with
  | zero => simp [TcIter]
  | succ q ih =>
    rw [Nat.mul_succ, TcIter_add_bridge, ih, cycle]

/-- If an accelerated orbit really were periodic with p-step return and its p-phase
states were bounded by M, then every prefix has the same bound. -/
theorem TcIter_periodic_bounded {x p M : ℕ} (hp : 0 < p)
    (cycle : TcIter p x = x)
    (bound : ∀ r < p, TcIter r x ≤ M) :
    ∀ i, TcIter i x ≤ M := by
  intro i
  let q := i/p
  let r := i%p
  have hr : r < p := Nat.mod_lt _ (by omega)
  have decomp : p*q+r = i := by
    dsimp [q,r]
    have eq := Nat.mod_add_div i p
    change p*(i/p)+i%p=i
    omega
  rw [← decomp, TcIter_add_bridge, TcIter_period_multiple cycle]
  exact bound r hr

/-- Every bounded periodic accelerated orbit would also appear as arbitrarily long
prefixes in growing bulk-one physical circles. This explicitly shows why finite
readout alone cannot eliminate a nontrivial cycle. -/
theorem periodic_orbit_has_all_large_finite_circle_reads {x p M : ℕ}
    (hp : 0 < p) (cycle : TcIter p x = x)
    (bound : ∀ r < p, TcIter r x ≤ M) :
    ∀ K, M+1 ≤ K → residualCircleRead K 1 0 x K = some (TcIter K x) := by
  intro K hK
  exact bounded_orbit_eventually_bulk_one x M
    (TcIter_periodic_bounded hp cycle bound) hK

def residualOrbitBulkNeed (x a K : ℕ) : ℕ :=
  residualGraphBulkNeed K a (residualOrbitEdgeList x K)

/-- A path of raw seats in successive sweeps, starting at the first sweep
and using a single physical circle. There are K edges and K+1 read seats. -/
def residualRawSeatTrace (x a K bulk : ℕ) (seats : ℕ → ℕ) : Prop :=
  residualCursorSeat (K+1) bulk a 1 x = some (seats 0) ∧
    ∀ j < K, residualRawSeatEdge (K+1) bulk a j (seats j) (seats (j+1))

theorem residualRawSeatTrace_reads_iff (x a K bulk : ℕ) (seats : ℕ → ℕ) :
    residualRawSeatTrace x a K bulk seats ↔
      ∀ j ≤ K, residualCursorSeat (K+1) bulk a (j+1) (TcIter j x) = some (seats j) := by
  have recover {k r s : ℕ} (hk : k ≤ K+1)
      (read : residualCursorSeat (K+1) bulk a k r = some s) :
      residualSeatCursor a k s = r := by
    rw [(residualCursorSeat_eq_some_iff hk).mp read |>.2, residualSeatCursor_lift]
  have advance {j r s : ℕ} (hj : j ≤ K)
      (read : residualCursorSeat (K+1) bulk a (j+1) r = some s) :
      threeSweepDecode (Josephus32.iter j (s-(3*a+2))) = Tc r := by
    rw [← Option.some.injEq, ← Option.map_some (f := fun s ↦
      threeSweepDecode (Josephus32.iter j (s-(3*a+2)))), ← read]
    change residualReadStep (K+1) bulk a j r = some (Tc r)
    rw [residualReadStep_eq (by omega)]
    exact ite_eq_left ((residualCursorSeat_eq_some_iff (by omega)).mp read).1
  constructor
  · rintro ⟨start,steps⟩ j hj
    induction j with
    | zero => exact start
    | succ j ih =>
      obtain ⟨r,y,src,eq,dst⟩ := steps j (by omega)
      have prev := ih (by omega)
      have same := (recover (by omega) src).symm.trans (recover (by omega) prev)
      subst r
      have next := (advance (by omega) prev).symm.trans eq
      rw [TcIter_succ,next]
      exact dst
  · intro reads
    refine ⟨reads 0 (Nat.zero_le _), fun j hj ↦ ?_⟩
    have src := reads j (by omega)
    refine ⟨TcIter j x,TcIter (j+1) x,src,?_,reads (j+1) (by omega)⟩
    rw [TcIter_succ]
    exact advance (by omega) src

/-- Exact bulk threshold for physical reads at both ends of every edge.
The last vertex contributes its own capacity check. Above the threshold
every visible original seat is fixed by the tail and sweep, independent of bulk. -/
theorem residualRawSeatTrace_capacity_iff (x a K bulk : ℕ) (seats : ℕ → ℕ) :
    residualRawSeatTrace x a K bulk seats ↔
      residualOrbitBulkNeed x a (K+1) ≤ bulk ∧
      ∀ j ≤ K, seats j = JnextC.jiter (j+1) (TcIter j x)+3*a+2 := by
  rw [residualRawSeatTrace_reads_iff]
  change _ ↔ residualGraphBulkNeed (K+1) a (residualOrbitEdgeList x (K+1)) ≤ bulk ∧ _
  rw [← residualOrbitPath_capacity_iff]
  constructor
  · intro seen
    constructor
    · intro j hj
      have fit := ((residualCursorSeat_eq_some_iff (by omega)).mp (seen j (by omega))).1
      rw [residualPredecessor_iff hj]
      exact ⟨fit,Tc_predecessor_iff _ _ |>.mp ((TcIter_succ j x).symm)⟩
    · intro j hj
      exact ((residualCursorSeat_eq_some_iff (by omega)).mp (seen j hj)).2
  · rintro ⟨path,labels⟩ j hj
    have hj' : j < K+1 := by omega
    exact (residualCursorSeat_eq_some_iff (by omega)).mpr
      ⟨((residualPredecessor_iff hj').mp (path j hj')).1,labels j hj⟩

/-- At the exact threshold the entire trace is physically present. -/
theorem residualRawSeatTrace_at_minimum (x a K : ℕ) :
    residualRawSeatTrace x a K (residualOrbitBulkNeed x a (K+1))
      (fun j ↦ JnextC.jiter (j+1) (TcIter j x)+3*a+2) :=
  (residualRawSeatTrace_capacity_iff ..).mpr ⟨le_rfl,fun _ _ ↦ rfl⟩

/-- Two realizations at the same tail have identical raw seats on every
shared sweep, even when the horizons and bulk parameters differ. -/
theorem residualRawSeatTrace_prefix {x a K L b c : ℕ} {s t : ℕ → ℕ}
    (first : residualRawSeatTrace x a K b s)
    (second : residualRawSeatTrace x a L c t) {j : ℕ} (hj : j ≤ K) (hj' : j ≤ L) :
    s j = t j :=
  ((residualRawSeatTrace_capacity_iff ..).mp first).2 j hj |>.trans
    (((residualRawSeatTrace_capacity_iff ..).mp second).2 j hj').symm

/-- In the 28-seat example the final read raises the necessary bulk to three. -/
theorem residualRawSeatTrace_twenty_eight_capacity (bulk : ℕ) :
    (∃ seats, residualRawSeatTrace 5 1 1 bulk seats) ↔ 3 ≤ bulk := by
  have bound : residualOrbitBulkNeed 5 1 2 = 3 := by decide
  constructor
  · rintro ⟨seats,trace⟩
    simpa only [bound] using ((residualRawSeatTrace_capacity_iff ..).mp trace).1
  · intro fit
    exact ⟨_, (residualRawSeatTrace_capacity_iff ..).mpr
      ⟨by simpa only [bound] using fit, fun _ _ ↦ rfl⟩⟩

/-- The capacity profile over all finite prefixes is bounded exactly when the accelerated
orbit has at most base-2 exponential growth. This is weaker than boundedness and is therefore
a precise diagnostic of what circle capacity alone can and cannot detect. -/
theorem residualOrbitBulk_bounded_iff_two_exponential_bound (x a : ℕ) :
    (∃ B, ∀ K, residualOrbitBulkNeed x a K ≤ B) ↔
      ∃ C, ∀ j, TcIter j x ≤ C*2^j := by
  constructor
  · rintro ⟨B,hB⟩
    refine ⟨2*B,fun j ↦ ?_⟩
    have cap := (residualGraphBulkNeed_le_iff
      (residualOrbitEdgeList x (j+1))).mp (hB (j+1))
        (j,TcIter j x,TcIter (j+1) x)
        (List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩)
    dsimp [residualEdgeBulkNeed] at cap
    simp only [Nat.sub_self, pow_zero, mul_one] at cap
    have qlt : (TcIter j x+2*threeResidual (j+1) a+1)/2^(j+1) < B := by omega
    have lt := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^(j+1))).mp qlt
    have pow : 2^(j+1)=2^j*2 := by rw [pow_succ]
    nlinarith [lt,pow]
  · rintro ⟨C,hC⟩
    refine ⟨C+2*a+2,fun K ↦ ?_⟩
    apply (residualGraphBulkNeed_le_iff (residualOrbitEdgeList x K)).mpr
    intro e mem
    rcases List.mem_map.mp mem with ⟨j,hj,rfl⟩
    have hj' : j < K := List.mem_range.mp hj
    have rr := threeResidual_le (j+1) a
    have one : 1 ≤ 2^j := Nat.one_le_pow j 2 (by decide)
    have dpos : 0 < 2^(j+1)*3^(K-(j+1)) := by positivity
    have hthree : 0 < 3^(K-(j+1)) := by positivity
    have dge : 2^(j+1) ≤ 2^(j+1)*3^(K-(j+1)) :=
      Nat.le_mul_of_pos_right (2^(j+1)) hthree
    have pow : 2^(j+1)=2^j*2 := by rw [pow_succ]
    have numBound :
        TcIter j x+2*threeResidual (j+1) a+1 ≤ (C+2*a+1)*2^j := by
      nlinarith [hC j, rr, one]
    have denBound := Nat.mul_le_mul_left (C+2*a+2) dge
    have num : TcIter j x+2*threeResidual (j+1) a+1 <
        (C+2*a+2)*(2^(j+1)*3^(K-(j+1))) := by
      nlinarith [numBound, denBound, pow]
    have qlt := (Nat.div_lt_iff_lt_mul dpos).mpr num
    dsimp [residualEdgeBulkNeed]
    omega

private theorem Tc_le_double (n : ℕ) : Tc n ≤ 2*n := by
  unfold Tc
  by_cases h : n%2=0
  · simp [h]
    omega
  · have odd : n%2=1 := by omega
    simp [odd]
    omega

theorem TcIter_le_double_pow (j n : ℕ) : TcIter j n ≤ n*2^j := by
  induction j with
  | zero => simp [TcIter]
  | succ j ih =>
    rw [TcIter_succ]
    have h := Tc_le_double (TcIter j n)
    have pow : 2^(j+1) = 2^j*2 := by rw [pow_succ]
    nlinarith

/-- Every finite prefix has the explicit common-bulk upper bound x+2a+2.
This uses only the one-step inequality Tc(n) ≤ 2n, so it is universal and does not
assert Collatz descent or boundedness of the underlying orbit. -/
theorem residualOrbitBulk_uniform_explicit_bound (x a K : ℕ) :
    residualOrbitBulkNeed x a K ≤ x+2*a+2 := by
  apply (residualGraphBulkNeed_le_iff (residualOrbitEdgeList x K)).mpr
  intro e mem
  rcases List.mem_map.mp mem with ⟨j,hj,rfl⟩
  have hj' : j < K := List.mem_range.mp hj
  have rr := threeResidual_le (j+1) a
  have one : 1 ≤ 2^j := Nat.one_le_pow j 2 (by decide)
  have dpos : 0 < 2^(j+1)*3^(K-(j+1)) := by positivity
  have hthree : 0 < 3^(K-(j+1)) := by positivity
  have dge : 2^(j+1) ≤ 2^(j+1)*3^(K-(j+1)) :=
    Nat.le_mul_of_pos_right (2^(j+1)) hthree
  have pow : 2^(j+1)=2^j*2 := by rw [pow_succ]
  have numBound :
      TcIter j x+2*threeResidual (j+1) a+1 ≤ (x+2*a+1)*2^j := by
    nlinarith [TcIter_le_double_pow j x, rr, one]
  have denBound := Nat.mul_le_mul_left (x+2*a+2) dge
  have num : TcIter j x+2*threeResidual (j+1) a+1 <
      (x+2*a+2)*(2^(j+1)*3^(K-(j+1))) := by
    nlinarith [numBound, denBound, pow]
  have qlt := (Nat.div_lt_iff_lt_mul dpos).mpr num
  dsimp [residualEdgeBulkNeed]
  omega

/-- Therefore the capacity profile is uniformly bounded for every starting state and residue. -/
theorem residualOrbitBulk_universally_bounded (x a : ℕ) :
    ∃ B, ∀ K, residualOrbitBulkNeed x a K ≤ B := by
  exact ⟨x+2*a+2, fun K ↦ residualOrbitBulk_uniform_explicit_bound x a K⟩

/-- A sweep index and a seat attainable at that sweep in a finite circle
with tail a. The index is zero-based: index j uses sweep j+1. -/
def ResidualSeatWorld (a : ℕ) :=
  {p : ℕ × ℕ // ∃ b r, residualCursorSeat (p.1+1) b a (p.1+1) r = some p.2}

private theorem residualCursorSeat_exists_bulk {H a k r : ℕ} (hk : k ≤ H) :
    ∃ b, residualCursorSeat H b a k r = some (JnextC.jiter k r+3*a+2) := by
  let b := r+2*threeResidual k a+2
  refine ⟨b,(residualCursorSeat_eq_some_iff hk).mpr ⟨?_,rfl⟩⟩
  have pos : 0 < 2^k*3^(H-k) := by positivity
  change b ≤ 2^k*(3^(H-k)*b)
  rw [← mul_assoc]
  exact Nat.le_mul_of_pos_left b pos

/-- The physical seat at a sweep and its decoded cursor are equivalent
coordinates on the union of all finite capacities. -/
def residualSeatWorldEquiv (a : ℕ) : (ℕ × ℕ) ≃ ResidualSeatWorld a where
  toFun p := ⟨(p.1,JnextC.jiter (p.1+1) p.2+3*a+2), by
    obtain ⟨b,h⟩ := residualCursorSeat_exists_bulk (H := p.1+1)
      (a := a) (r := p.2) (le_refl (p.1+1))
    exact ⟨b,p.2,h⟩⟩
  invFun p := (p.val.1,residualSeatCursor a (p.val.1+1) p.val.2)
  left_inv p := by
    change (p.1,residualSeatCursor a (p.1+1)
      (JnextC.jiter (p.1+1) p.2+3*a+2)) = p
    rw [residualSeatCursor_lift]
  right_inv p := by
    obtain ⟨b,r,h⟩ := p.property
    have label := ((residualCursorSeat_eq_some_iff (le_refl _)).mp h).2
    apply Subtype.ext
    change (p.val.1,JnextC.jiter (p.val.1+1)
      (residualSeatCursor a (p.val.1+1) p.val.2)+3*a+2) = p.val
    rw [label,residualSeatCursor_lift]
    exact Prod.ext rfl label.symm

/-- Geometric successor: undo the preceding scans, decode the exposed
block and lift the resulting cursor into the next sweep. -/
def residualSeatWorldNext {a : ℕ} (p : ResidualSeatWorld a) : ResidualSeatWorld a :=
  residualSeatWorldEquiv a
    (p.val.1+1,threeSweepDecode (Josephus32.iter p.val.1 (p.val.2-(3*a+2))))

theorem residualSeatWorldNext_equiv (a j r : ℕ) :
    residualSeatWorldNext (residualSeatWorldEquiv a (j,r)) =
      residualSeatWorldEquiv a (j+1,Tc r) := by
  unfold residualSeatWorldNext
  congr 2
  change threeSweepDecode
    (Josephus32.iter j (JnextC.jiter (j+1) r+3*a+2-(3*a+2))) = Tc r
  rw [show JnextC.jiter (j+1) r+3*a+2-(3*a+2) = JnextC.jiter (j+1) r by omega]
  have unlift := threeSweepUnlift_next j r
  simp only [threeSweepUnlift, Nat.add_sub_cancel] at unlift
  rw [unlift, (threeSweepDecode_jnext r).1]

/-- A transition in the union holds exactly when the two original seats can
both be observed in a common physical circle. It can be witnessed at any
specified horizon containing the two sweeps. -/
theorem residualSeatWorldNext_iff {a : ℕ} (p q : ResidualSeatWorld a) {H : ℕ}
    (hH : p.val.1+2 ≤ H) :
    residualSeatWorldNext p = q ↔
      q.val.1 = p.val.1+1 ∧
      ∃ b, residualRawSeatEdge H b a p.val.1 p.val.2 q.val.2 := by
  obtain ⟨⟨j,r⟩,rfl⟩ := (residualSeatWorldEquiv a).surjective p
  obtain ⟨⟨k,y⟩,rfl⟩ := (residualSeatWorldEquiv a).surjective q
  change j+2 ≤ H at hH
  rw [residualSeatWorldNext_equiv, (residualSeatWorldEquiv a).injective.eq_iff]
  change (j+1,Tc r) = (k,y) ↔
    k = j+1 ∧ ∃ b, residualRawSeatEdge H b a j
      (JnextC.jiter (j+1) r+3*a+2) (JnextC.jiter (k+1) y+3*a+2)
  constructor
  · intro eq
    injection eq with hk hy
    subst k
    subst y
    let b := (r+2*threeResidual (j+1) a+2)+(Tc r+2*threeResidual (j+2) a+2)
    have fits (n : ℕ) : b ≤ 2^n*(3^(H-n)*b) := by
      rw [← mul_assoc]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    have src := (residualCursorSeat_eq_some_iff (K := H) (bulk := b)
      (a := a) (k := j+1) (r := r) (by omega)).mpr
      ⟨(Nat.le_add_right _ _).trans (fits _),rfl⟩
    have dst := (residualCursorSeat_eq_some_iff (K := H) (bulk := b)
      (a := a) (k := j+2) (r := Tc r) hH).mpr
      ⟨(Nat.le_add_left _ _).trans (fits _),rfl⟩
    refine ⟨rfl,b,(residualRawSeatEdge_iff hH).mpr ?_⟩
    simp only [residualSeatCursor_lift]
    exact ⟨dst,src,(Tc_predecessor_iff _ _).mp rfl⟩
  · rintro ⟨rfl,b,edge⟩
    have e := (residualRawSeatEdge_iff hH).mp edge
    simp only [residualSeatCursor_lift] at e
    rw [(Tc_predecessor_iff _ _).mpr e.2.2]

/-- Changing the tail only translates canonical original seats by the
corresponding offset. The translation intertwines the geometric successors. -/
def residualSeatWorldChangeTail (a b : ℕ) : ResidualSeatWorld a ≃ ResidualSeatWorld b :=
  (residualSeatWorldEquiv a).symm.trans (residualSeatWorldEquiv b)

theorem residualSeatWorldChangeTail_next (a b : ℕ) (p : ResidualSeatWorld a) :
    residualSeatWorldChangeTail a b (residualSeatWorldNext p) =
      residualSeatWorldNext (residualSeatWorldChangeTail a b p) := by
  obtain ⟨⟨j,r⟩,rfl⟩ := (residualSeatWorldEquiv a).surjective p
  rw [residualSeatWorldNext_equiv]
  simpa only [residualSeatWorldChangeTail, Equiv.trans_apply, Equiv.symm_apply_apply] using
    (residualSeatWorldNext_equiv b j r).symm

theorem residualSeatWorldChangeTail_offset (a b : ℕ) (p : ResidualSeatWorld a) :
    (residualSeatWorldChangeTail a b p).val.2+3*a = p.val.2+3*b := by
  obtain ⟨⟨j,r⟩,rfl⟩ := (residualSeatWorldEquiv a).surjective p
  simp only [residualSeatWorldChangeTail,Equiv.trans_apply,Equiv.symm_apply_apply]
  change JnextC.jiter (j+1) r+3*b+2+3*a = JnextC.jiter (j+1) r+3*a+2+3*b
  omega

/-- Every finite traversal of the geometric successor agrees in both
directions with the accelerated orbit, at the corresponding sweep. -/
theorem residualSeatWorldNext_iterate (a j r k : ℕ) :
    (residualSeatWorldNext (a := a))^[k] (residualSeatWorldEquiv a (j,r)) =
      residualSeatWorldEquiv a (j+k,TcIter k r) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, residualSeatWorldNext_equiv, TcIter_succ, Nat.add_assoc]

/-- Decode the state without retaining its sweep. -/
def residualSeatValue {a : ℕ} (p : ResidualSeatWorld a) : ℕ :=
  ((residualSeatWorldEquiv a).symm p).2

@[simp] theorem residualSeatValue_equiv (a j r : ℕ) :
    residualSeatValue (residualSeatWorldEquiv a (j,r)) = r := by
  simp [residualSeatValue]

theorem residualSeatValue_next {a : ℕ} (p : ResidualSeatWorld a) :
    residualSeatValue (residualSeatWorldNext p) = Tc (residualSeatValue p) := by
  obtain ⟨⟨j,r⟩,rfl⟩ := (residualSeatWorldEquiv a).surjective p
  rw [residualSeatWorldNext_equiv]
  simp

/-- Identify readouts of the same cursor, not readouts of the same raw seat. -/
def residualSeatPhaseSetoid (a : ℕ) : Setoid (ResidualSeatWorld a) where
  r p q := residualSeatValue p = residualSeatValue q
  iseqv := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩

abbrev ResidualSeatPhase (a : ℕ) := Quotient (residualSeatPhaseSetoid a)

def residualSeatPhase {a : ℕ} (p : ResidualSeatWorld a) : ResidualSeatPhase a :=
  Quotient.mk _ p

/-- Each state class has exactly one decoded cursor, and a representative
at sweep one. -/
def residualSeatPhaseEquiv (a : ℕ) : ResidualSeatPhase a ≃ ℕ where
  toFun := Quotient.lift residualSeatValue (fun _ _ same ↦ same)
  invFun r := residualSeatPhase (residualSeatWorldEquiv a (0,r))
  left_inv p := by
    induction p using Quotient.inductionOn with
    | _ p =>
      apply Quotient.sound
      exact residualSeatValue_equiv a 0 (residualSeatValue p)
  right_inv r := residualSeatValue_equiv a 0 r

/-- The successor descends because states with equal decoded cursors have
equal decoded successors. -/
def residualSeatPhaseNext {a : ℕ} : ResidualSeatPhase a → ResidualSeatPhase a :=
  Quotient.lift (fun p ↦ residualSeatPhase (residualSeatWorldNext p))
    (fun p q h ↦ by
      apply Quotient.sound
      change residualSeatValue (residualSeatWorldNext p) = residualSeatValue (residualSeatWorldNext q)
      rw [residualSeatValue_next, residualSeatValue_next]
      exact congrArg Tc h)

theorem residualSeatPhaseNext_equiv {a : ℕ} (q : ResidualSeatPhase a) :
    residualSeatPhaseEquiv a (residualSeatPhaseNext q) = Tc (residualSeatPhaseEquiv a q) := by
  induction q using Quotient.inductionOn with
  | _ p => exact residualSeatValue_next p

/-- In the layered graph no node returns to itself in positive time,
even over an orbit already known to be periodic. -/
theorem residualSeatWorld_no_positive_return {a : ℕ} (p : ResidualSeatWorld a)
    {k : ℕ} (hk : 0 < k) : (residualSeatWorldNext (a := a))^[k] p ≠ p := by
  obtain ⟨⟨j,r⟩,rfl⟩ := (residualSeatWorldEquiv a).surjective p
  rw [residualSeatWorldNext_iterate]
  intro eq
  have e := congrArg Prod.fst ((residualSeatWorldEquiv a).injective eq)
  change j+k = j at e
  omega

/-- After identifying decoded states, positive returns are reflected exactly,
not all excluded by the increasing sweep coordinate. -/
theorem residualSeatPhase_return_iff {a : ℕ} (q : ResidualSeatPhase a) (k : ℕ) :
    (residualSeatPhaseNext (a := a))^[k] q = q ↔
      TcIter k (residualSeatPhaseEquiv a q) = residualSeatPhaseEquiv a q := by
  have e : residualSeatPhaseEquiv a ((residualSeatPhaseNext (a := a))^[k] q) =
      TcIter k (residualSeatPhaseEquiv a q) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', residualSeatPhaseNext_equiv, ih, TcIter_succ]
  rw [← e]
  exact (residualSeatPhaseEquiv a).injective.eq_iff.symm

/-- The known 1–2 accelerated cycle returns in the quotient. -/
theorem residualSeatPhase_terminal_return (a : ℕ) :
    let p := residualSeatPhase (residualSeatWorldEquiv a (0,1))
    residualSeatPhaseNext (residualSeatPhaseNext p) = p ∧ residualSeatPhaseNext p ≠ p := by
  let p := residualSeatPhase (residualSeatWorldEquiv a (0,1))
  have v : residualSeatPhaseEquiv a p = 1 := residualSeatValue_equiv a 0 1
  constructor
  · apply (residualSeatPhaseEquiv a).injective
    rw [residualSeatPhaseNext_equiv, residualSeatPhaseNext_equiv, v]
    decide
  · intro h
    have e := congrArg (residualSeatPhaseEquiv a) h
    rw [residualSeatPhaseNext_equiv, v] at e
    exact (by decide : Tc 1 ≠ 1) e

/-- Universal property: a function on original seats factors uniquely
through the phase quotient exactly when it is constant on decoded states. -/
theorem residualSeatPhase_factor_iff {a : ℕ} {Y : Type*} (f : ResidualSeatWorld a → Y) :
    (∃! g : ResidualSeatPhase a → Y, ∀ p, g (residualSeatPhase p) = f p) ↔
      ∀ p q, residualSeatValue p = residualSeatValue q → f p = f q := by
  constructor
  · rintro ⟨g,h,_⟩ p q same
    have eq : residualSeatPhase p = residualSeatPhase q := Quotient.sound same
    exact (h p).symm.trans ((congrArg g eq).trans (h q))
  · intro invariant
    refine ⟨Quotient.lift f invariant, fun _ ↦ rfl, ?_⟩
    intro g h
    funext q
    induction q using Quotient.inductionOn with
    | _ p => exact h p

/-- Back-propagate a bound on the tail that remains after k sweeps. -/
def residualTailUpper : ℕ → ℕ → ℕ
  | 0, t => t
  | k+1, t => 3 * residualTailUpper k t / 2

/-- Exact reverse inequality for the tail shrink map, including round-off. -/
theorem threeResidual_tailUpper (k : ℕ) :
    GaloisConnection (threeResidual k) (residualTailUpper k) := by
  intro a t
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [threeResidual, residualTailUpper, ih]
    omega

/-- At fixed bulk, a cursor's availability is an exact interval in the input tail.
A failing zero-tail capacity test makes the interval empty. -/
theorem residualCursorSeat_tail_iff {H bulk a k r : ℕ} (hk : k ≤ H) :
    (∃ s, residualCursorSeat H bulk a k r = some s) ↔
      let c := 2^k*(3^(H-k)*bulk)
      r+2 ≤ c ∧ a ≤ residualTailUpper k ((c-r-2)/2) := by
  let c := 2^k*(3^(H-k)*bulk)
  change (∃ s, residualCursorSeat H bulk a k r = some s) ↔
      r+2 ≤ c ∧ a ≤ residualTailUpper k ((c-r-2)/2)
  rw [← threeResidual_tailUpper k]
  constructor
  · rintro ⟨s,h⟩
    have fit : r+2*threeResidual k a+2 ≤ c := ((residualCursorSeat_eq_some_iff hk).mp h).1
    omega
  · intro h
    have fit : r+2*threeResidual k a+2 ≤ c := by omega
    exact ⟨_,(residualCursorSeat_eq_some_iff hk).mpr ⟨fit,rfl⟩⟩

/-- Least tail ceiling over all K+1 reads. It is used only if the zero-tail
circle can already read the full trace. -/
def residualRawTraceTailUpper (x K bulk : ℕ) : ℕ :=
  (Finset.range (K+1)).inf' Finset.nonempty_range_add_one
    (fun j ↦ residualTailUpper (j+1)
      ((2^(j+1)*(3^(K-j)*bulk)-TcIter j x-2)/2))

/-- The whole finite orbit fits for exactly the tails in an initial interval
whose last element comes from the most restrictive sweep. -/
theorem residualRawSeatTrace_tail_iff (x a K bulk : ℕ) :
    (∃ seats, residualRawSeatTrace x a K bulk seats) ↔
      (∀ j ≤ K, TcIter j x+2 ≤ 2^(j+1)*(3^(K-j)*bulk)) ∧
      a ≤ residualRawTraceTailUpper x K bulk := by
  unfold residualRawTraceTailUpper
  rw [Finset.le_inf'_iff]
  have fits (j : ℕ) (hj : j ≤ K) :
      (∃ s, residualCursorSeat (K+1) bulk a (j+1) (TcIter j x) = some s) ↔
      TcIter j x+2 ≤ 2^(j+1)*(3^(K-j)*bulk) ∧
      a ≤ residualTailUpper (j+1) ((2^(j+1)*(3^(K-j)*bulk)-TcIter j x-2)/2) := by
    have e := residualCursorSeat_tail_iff
      (H := K+1) (k := j+1) (bulk := bulk) (r := TcIter j x) (a := a) (by omega)
    simpa only [show K+1-(j+1) = K-j by omega] using e
  constructor
  · rintro ⟨seats,trace⟩
    have read := (residualRawSeatTrace_reads_iff x a K bulk seats).mp trace
    exact ⟨fun j hj ↦ ((fits j hj).mp ⟨_,read j hj⟩).1,
      fun j hj ↦ by
        have le : j ≤ K := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
        exact ((fits j le).mp ⟨_,read j le⟩).2⟩
  · rintro ⟨base,tail⟩
    let seats := fun j ↦ JnextC.jiter (j+1) (TcIter j x)+3*a+2
    refine ⟨seats,(residualRawSeatTrace_reads_iff x a K bulk seats).mpr ?_⟩
    intro j hj
    have mem : j ∈ Finset.range (K+1) := Finset.mem_range.mpr (by omega)
    obtain ⟨s,h⟩ := (fits j hj).mpr ⟨base j hj,tail j mem⟩
    have label := ((residualCursorSeat_eq_some_iff (by omega)).mp h).2
    simpa only [seats,label] using h

/-- Adding a 29th person to the 28-person model can destroy its endpoint read. -/
theorem residualRawSeatTrace_bulk_three_tail (a : ℕ) :
    (∃ seats, residualRawSeatTrace 5 a 1 3 seats) ↔ a ≤ 1 := by
  have base : ∀ j ≤ 1, TcIter j 5+2 ≤ 2^(j+1)*(3^(1-j)*3) := by
    intro j hj
    have h : j = 0 ∨ j = 1 := by omega
    rcases h with rfl | rfl <;> decide
  have cap : residualRawTraceTailUpper 5 1 3 = 1 := by decide
  rw [residualRawSeatTrace_tail_iff,cap,and_iff_right base]

private theorem cursor_le_twice_successor (r : ℕ) : r ≤ 2*Tc r := by
  unfold Tc
  split <;> omega

/-- No backward branch has a larger cursor than repeated doubling. -/
theorem start_le_double_pow_endpoint (k x : ℕ) : x ≤ 2^k*TcIter k x := by
  induction k with
  | zero => simp [TcIter]
  | succ k ih =>
    rw [pow_succ, mul_assoc, TcIter_succ]
    exact ih.trans (Nat.mul_le_mul_left _ (cursor_le_twice_successor _))

private theorem halving_trace_cursor (y K j : ℕ) (hj : j ≤ K) :
    TcIter j (2^K*y) = 2^(K-j)*y := by
  have e : 2^K*y = 2^j*(2^(K-j)*y) := by
    rw [← mul_assoc, ← pow_add, show j+(K-j) = K by omega]
  rw [e,tcIter_halving_prefix]

theorem endpoint_trace_cursor_le_halving {x y K j : ℕ} (hj : j ≤ K)
    (finish : TcIter K x = y) :
    TcIter j x ≤ TcIter j (2^K*y) := by
  have h := start_le_double_pow_endpoint (K-j) (TcIter j x)
  rw [← TcIter_add_bridge, show j+(K-j) = K by omega, finish] at h
  rw [halving_trace_cursor y K j hj]
  exact h

/-- Minimal bulk for all K-step histories of y, not only one trajectory.
The same physical circle, with K+1 sweeps, realizes all the histories. -/
theorem residualRawSeatAllHistories_capacity_iff (y a K bulk : ℕ) :
    (∀ x, TcIter K x = y → ∃ seats, residualRawSeatTrace x a K bulk seats) ↔
      residualOrbitBulkNeed (2^K*y) a (K+1) ≤ bulk := by
  constructor
  · intro all
    obtain ⟨s,hs⟩ := all (2^K*y) (tcIter_halving_prefix K y)
    exact ((residualRawSeatTrace_capacity_iff ..).mp hs).1
  · intro fits
    have maximal := (residualRawSeatTrace_capacity_iff (2^K*y) a K bulk _).mpr
      ⟨fits,fun _ _ ↦ rfl⟩
    have seen := (residualRawSeatTrace_reads_iff ..).mp maximal
    intro x finish
    let s := fun j ↦ JnextC.jiter (j+1) (TcIter j x)+3*a+2
    refine ⟨s,(residualRawSeatTrace_reads_iff ..).mpr ?_⟩
    intro j hj
    have hk : j+1 ≤ K+1 := by omega
    have fit := ((residualCursorSeat_eq_some_iff hk).mp (seen j hj)).1
    have le := endpoint_trace_cursor_le_halving hj finish
    exact (residualCursorSeat_eq_some_iff hk).mpr ⟨by omega,rfl⟩

/-- Uniform sufficient bulk for the entire reverse cone, for any depth.
The physical circle population still grows with K. -/
theorem residualRawSeatAllHistories_uniform_bulk (y a K : ℕ) :
    ∀ x, TcIter K x = y →
      ∃ seats, residualRawSeatTrace x a K (y+a+1) seats := by
  apply (residualRawSeatAllHistories_capacity_iff y a K (y+a+1)).mpr
  let s := fun j ↦ JnextC.jiter (j+1) (TcIter j (2^K*y))+3*a+2
  apply ((residualRawSeatTrace_capacity_iff (2^K*y) a K (y+a+1) s).mp
    ((residualRawSeatTrace_reads_iff ..).mpr ?_)).1
  intro j hj
  have hk : j+1 ≤ K+1 := by omega
  refine (residualCursorSeat_eq_some_iff hk).mpr ⟨?_,rfl⟩
  rw [halving_trace_cursor y K j hj]
  have p : 2^(K-j) ≤ (3:ℕ)^(K-j) := Nat.pow_le_pow_left (by decide) _
  have q : 1 ≤ (3:ℕ)^(K-j) := Nat.succ_le_of_lt (by positivity)
  have z : 2 ≤ (2:ℕ)^(j+1) := by
    rw [pow_succ]
    have hi : 0 < (2:ℕ)^j := by positivity
    omega
  have h1 := Nat.mul_le_mul_right y p
  have h2 := Nat.mul_le_mul_right (2*a+2) q
  have t := threeResidual_le (j+1) a
  calc
    2^(K-j)*y+2*threeResidual (j+1) a+2 ≤ 3^(K-j)*y + 3^(K-j)*(2*a+2) := by
      rw [one_mul] at h2
      omega
    _ ≤ 2*(3^(K-j)*(y+a+1)) := by
      rw [← mul_add, mul_left_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    _ = 2*(3^((K+1)-(j+1))*(y+a+1)) := by
      rw [show K+1-(j+1) = K-j by omega]
    _ ≤ _ := Nat.mul_le_mul_right _ z

/-- A 28-person circle sees the odd history of 8, but the full one-step
cone at tail one and horizon two needs 37 people. -/
theorem residualRawSeatAllHistories_eight_capacity (bulk : ℕ) :
    (∀ x, TcIter 1 x = 8 → ∃ seats, residualRawSeatTrace x 1 1 bulk seats) ↔ 4 ≤ bulk := by
  rw [residualRawSeatAllHistories_capacity_iff]
  have h : residualOrbitBulkNeed (2^1*8) 1 (1+1) = 4 := by decide
  rw [h]

/-- The largest cursor's capacity requirement at a particular reverse layer. -/
def residualReverseFits (y a K bulk j : ℕ) : Prop :=
  2^(K-j)*y+2*threeResidual (j+1) a+2 ≤ 2^(j+1)*(3^(K-j)*bulk)

private theorem reverseFits_iff (y a K bulk : ℕ) :
    residualOrbitBulkNeed (2^K*y) a (K+1) ≤ bulk ↔
      ∀ j ≤ K, residualReverseFits y a K bulk j := by
  let x := 2^K*y
  let s := fun j ↦ JnextC.jiter (j+1) (TcIter j x)+3*a+2
  have e := (residualRawSeatTrace_reads_iff x a K bulk s)
  have c := residualRawSeatTrace_capacity_iff x a K bulk s
  constructor
  · intro cap j hj
    have h := ((residualCursorSeat_eq_some_iff (by omega)).mp
      (e.mp (c.mpr ⟨cap,fun _ _ ↦ rfl⟩) j hj)).1
    simpa only [x,halving_trace_cursor y K j hj,residualReverseFits,
      show K+1-(j+1) = K-j by omega] using h
  · intro fit
    apply (c.mp (e.mpr ?_)).1
    intro j hj
    have h := fit j hj
    unfold residualReverseFits at h
    refine (residualCursorSeat_eq_some_iff (by omega)).mpr ⟨?_,rfl⟩
    simpa only [x,halving_trace_cursor y K j hj,show K+1-(j+1) = K-j by omega] using h

private theorem threeResidual_succ_outer (k a : ℕ) :
    threeResidual (k+1) a = threeResidual k a - threeResidual k a/3 := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    change threeResidual (k+1) (a-a/3) =
      threeResidual k (a-a/3)-threeResidual k (a-a/3)/3
    exact ih _

private theorem reverseFit_scales {K j b : ℕ} (hj : j < K) :
    let C := 2^(j+1)*(3^(K-(j+1))*b)
    2^(j+1)*(3^(K-j)*b) = 3*C ∧
      2^((j+1)+1)*(3^(K-(j+1))*b) = 2*C := by
  dsimp only
  constructor
  · rw [show K-j = (K-(j+1))+1 by omega,pow_succ]
    ring
  · rw [pow_succ]
    ring

private theorem reverseFit_next_intermediate {y a K b j : ℕ}
    (pos : 0 < y) (hj : j+1 < K) (fit : residualReverseFits y a K b j) :
    residualReverseFits y a K b (j+1) := by
  obtain ⟨h1,h2⟩ := reverseFit_scales (b := b) (j := j) (K := K) (by omega)
  simp only [residualReverseFits,h1,h2,threeResidual_succ_outer (j+1) a] at fit ⊢
  let q := 2^(K-(j+2))*y
  have hq : 0 < q := by dsimp [q]; positivity
  have first : 2^(K-j)*y = 4*q := by
    rw [show K-j = (K-(j+2))+2 by omega,pow_add]
    dsimp [q]
    ring
  have second : 2^(K-(j+1))*y = 2*q := by
    rw [show K-(j+1) = (K-(j+2))+1 by omega,pow_succ]
    dsimp [q]
    ring
  rw [first] at fit
  rw [second]
  omega

private theorem reverseFit_zero_previous {a K b j : ℕ}
    (hj : j < K) (fit : residualReverseFits 0 a K b (j+1)) :
    residualReverseFits 0 a K b j := by
  obtain ⟨h1,h2⟩ := reverseFit_scales (b := b) (j := j) (K := K) hj
  simp only [residualReverseFits,h1,h2,mul_zero,zero_add,
    threeResidual_succ_outer (j+1) a] at fit ⊢
  omega

/-- Only the first and last sweeps matter for fitting the entire reverse cone.
Intermediate sweeps impose no extra bulk requirement. -/
theorem residualReverseBulk_endpoints (y a K bulk : ℕ) :
    residualOrbitBulkNeed (2^K*y) a (K+1) ≤ bulk ↔
      residualReverseFits y a K bulk 0 ∧ residualReverseFits y a K bulk K := by
  rw [reverseFits_iff]
  constructor
  · exact fun h ↦ ⟨h 0 (Nat.zero_le _),h K le_rfl⟩
  · rintro ⟨first,last⟩ j hj
    by_cases hy : y = 0
    · subst y
      have back (d : ℕ) (hd : d ≤ K) : residualReverseFits 0 a K bulk (K-d) := by
        induction d with
        | zero => simpa using last
        | succ d ih =>
          apply reverseFit_zero_previous (by omega)
          rw [show K-(d+1)+1 = K-d by omega]
          exact ih (by omega)
      simpa only [show K-(K-j) = j by omega] using back (K-j) (by omega)
    · by_cases eq : j = K
      · simpa only [eq] using last
      have inner : j < K := by omega
      clear hj eq last
      induction j with
      | zero => exact first
      | succ j ih =>
        exact reverseFit_next_intermediate (by omega) inner (ih (by omega))

/-- With fixed endpoint and initial tail, a deeper cone never needs more bulk. -/
theorem residualReverseBulk_succ_le (y a K : ℕ) :
    residualOrbitBulkNeed (2^(K+1)*y) a (K+2) ≤
      residualOrbitBulkNeed (2^K*y) a (K+1) := by
  let b := residualOrbitBulkNeed (2^K*y) a (K+1)
  have old : _ ≤ b := le_rfl
  obtain ⟨start,finish⟩ := (residualReverseBulk_endpoints y a K b).mp old
  change residualOrbitBulkNeed (2^(K+1)*y) a ((K+1)+1) ≤ b
  apply (residualReverseBulk_endpoints y a (K+1) b).mpr
  constructor
  · simp only [residualReverseFits,Nat.sub_zero,pow_succ] at start ⊢
    -- Keep the two variable products opaque; the capacity triples and the cursor doubles.
    change 2^K*y+2*threeResidual 1 a+2 ≤ 2*(3^K*b) at start
    change (2^K*2)*y+2*threeResidual 1 a+2 ≤ 2*((3^K*3)*b)
    rw [show (2^K*2)*y = 2*(2^K*y) by ring,
      show (3^K*3)*b = 3*(3^K*b) by ring]
    omega
  · simp only [residualReverseFits,Nat.sub_self,pow_zero,one_mul] at finish ⊢
    rw [pow_succ]
    have ht := Nat.sub_le (threeResidual (K+1) a) (threeResidual (K+1) a/3)
    rw [threeResidual_succ_outer (K+1) a]
    rw [show (2^(K+1)*2)*b = 2*(2^(K+1)*b) by ring]
    omega

private theorem succ_le_two_pow_for_bulk (K : ℕ) : K+2 ≤ 2^(K+1) := by
  induction K with
  | zero => decide
  | succ K ih =>
    rw [pow_succ]
    omega

/-- A sufficiently deep reverse cone fits at bulk one, and zero bulk
never suffices. Population still grows as 3^(K+1)+a. -/
theorem residualReverseBulk_eq_one (y a K : ℕ) (deep : y+2*a ≤ K) :
    residualOrbitBulkNeed (2^K*y) a (K+1) = 1 := by
  apply le_antisymm
  · apply (residualReverseBulk_endpoints y a K 1).mpr
    constructor
    · simp only [residualReverseFits,Nat.sub_zero,mul_one]
      change 2^K*y+2*threeResidual 1 a+2 ≤ 2*3^K
      have ht := threeResidual_le 1 a
      have pow : 1 ≤ (2:ℕ)^K := Nat.one_le_pow _ _ (by decide)
      have h := Nat.mul_le_mul_right (2*a+2) pow
      rw [one_mul] at h
      calc
        _ ≤ 2^K*y+2^K*(2*a+2) := by omega
        _ ≤ (K+2)*2^K := by
          rw [← mul_add,mul_comm (K+2)]
          exact Nat.mul_le_mul_left _ (by omega)
        _ ≤ _ := two_mul_three_pow_lower K
    · simp only [residualReverseFits,Nat.sub_self,pow_zero,one_mul,mul_one]
      exact (show y+2*threeResidual (K+1) a+2 ≤ K+2 by
        have h := threeResidual_le (K+1) a
        omega).trans (succ_le_two_pow_for_bulk K)
  · by_contra h
    have zero : residualOrbitBulkNeed (2^K*y) a (K+1) ≤ 0 := by omega
    have e := ((residualReverseBulk_endpoints y a K 0).mp zero).2
    simp [residualReverseFits] at e

/-- At tail one the full cone of 8 needs bulk four at depth one, but only
bulk one at depth five. -/
theorem residualReverseBulk_eight_depth_five :
    residualOrbitBulkNeed (2^5*8) 1 6 = 1 := by decide

/-- Exact multiplicative upper constraint, strict if there has been an odd step. -/
theorem reverseHistory_oddCount_bound (k x : ℕ) :
    3^(oddCount k x)*x ≤ 2^k*TcIter k x ∧
    (0 < oddCount k x → 3^(oddCount k x)*x < 2^k*TcIter k x) ∧
    (oddCount k x = 0 → x = 2^k*TcIter k x) := by
  induction k with
  | zero => simp [oddCount, TcIter]
  | succ k ih =>
    rw [TcIter_succ, oddCount_succ, pow_succ (2 : ℕ)]
    generalize hr : TcIter k x = r at ih ⊢
    by_cases even : r%2=0
    · have evenStep : 2*Tc r = r := by
        unfold Tc
        rw [ite_eq_left even]
        omega
      simp only [ite_eq_left even, Nat.add_zero, mul_assoc, evenStep]
      exact ih
    · have oddStep : 2*Tc r = 3*r+1 := by
        unfold Tc
        rw [ite_eq_right even]
        omega
      simp only [ite_eq_right even, pow_succ, mul_assoc (2^k) 2, oddStep]
      have lt : (3^oddCount k x*3)*x < 2^k*(3*r+1) := calc
        _ = 3*(3^oddCount k x*x) := by ring
        _ ≤ 3*(2^k*r) := Nat.mul_le_mul_left _ ih.1
        _ < 2^k*(3*r+1) := by
          rw [mul_add, mul_one, ← mul_left_comm 3]
          exact Nat.lt_add_of_pos_right (by positivity)
      exact ⟨lt.le, fun _ ↦ lt, fun h ↦ by omega⟩

/-- Every other start lies strictly below a third of the maximum ancestor. -/
theorem reverseHistory_three_gap {x y K : ℕ} (finish : TcIter K x = y)
    (other : x ≠ 2^K*y) : 3*x < 2^K*y := by
  obtain ⟨_,lt,eq⟩ := reverseHistory_oddCount_bound K x
  rw [finish] at lt eq
  have pos : 0 < oddCount K x := by
    by_contra hn
    exact other (eq (by omega))
  have hpow : 3 ≤ (3:ℕ)^oddCount K x := by
    obtain ⟨n,h⟩ : ∃ n, oddCount K x = n+1 := ⟨oddCount K x-1,by omega⟩
    rw [h,pow_succ]
    simpa only [one_mul] using Nat.mul_le_mul_right 3 (Nat.one_le_pow n 3 (by decide))
  exact (Nat.mul_le_mul_right x hpow).trans_lt (lt pos)

private theorem reverseHistory_sharpWitness (K q : ℕ) :
    ∃ x : ℕ, 3*x+1 = 2^K*(2^K*(3*q+1)) := by
  induction K with
  | zero => exact ⟨q,by simp⟩
  | succ K ih =>
    obtain ⟨x,h⟩ := ih
    refine ⟨4*x+1,?_⟩
    calc
      _ = 4*(3*x+1) := by ring
      _ = 4*(2^K*(2^K*(3*q+1))) := by rw [h]
      _ = _ := by rw [pow_succ]; ring

/-- At each positive depth the bound is sharp, for arbitrarily large targets. -/
theorem reverseHistory_three_gap_sharp (k q : ℕ) :
    let y := 2^(k+1)*(3*q+1)
    ∃ x, TcIter (k+1) x = y ∧ 3*x+1 = 2^(k+1)*y := by
  let y := 2^(k+1)*(3*q+1)
  obtain ⟨x,h⟩ := reverseHistory_sharpWitness (k+1) q
  change 3*x+1 = 2^(k+1)*y at h
  have h' : 3*x+1 = 2*(2^k*y) := by
    rw [h,pow_succ]
    ring
  have step : Tc x = 2^k*y := by
    unfold Tc
    rw [ite_eq_right (by omega : ¬ x%2=0)]
    omega
  refine ⟨x,?_,h⟩
  change TcIter (k+1) x = y
  rw [show k+1 = 1+k by omega,TcIter_add_bridge]
  change TcIter k (Tc x) = y
  rw [step,tcIter_halving_prefix]

/-- In a circle large enough for the entire reverse cone, the all-halving
history is the only one whose first original seat is above the gap threshold. -/
theorem reverseHistory_rawSeat_three_gap {x y a K bulk : ℕ}
    (hy : 0 < y) (finish : TcIter K x = y)
    (bulkFit : residualOrbitBulkNeed (2^K*y) a (K+1) ≤ bulk) :
    ∃ s, residualCursorSeat (K+1) bulk a 1 x = some s ∧
      (JnextC.jiter 1 ((2^K*y-1)/3)+3*a+2 < s ↔ x = 2^K*y) := by
  obtain ⟨seats,route⟩ := (residualRawSeatAllHistories_capacity_iff y a K bulk).mpr
    bulkFit x finish
  have read := route.1
  have shape := ((residualCursorSeat_eq_some_iff (by omega)).mp read).2
  refine ⟨seats 0,read,?_⟩
  rw [shape, Nat.add_lt_add_iff_right, Nat.add_lt_add_iff_right,
    (jiter_strictMono_for_cutoff 1).lt_iff_lt]
  constructor
  · intro lt
    by_contra other
    have gap := reverseHistory_three_gap finish other
    omega
  · rintro rfl
    have h : 0 < 2^K*y := by positivity
    omega

/-- A target divisible by three has no branching at any finite reverse depth. -/
theorem reverseHistory_unique_of_mod_three {x y K : ℕ} (h : y%3=0)
    (finish : TcIter K x = y) : x = 2^K*y := by
  induction K generalizing x with
  | zero => simpa [TcIter] using finish
  | succ k ih =>
    have path : TcIter k (Tc x) = y := by
      rw [← show TcIter 1 x = Tc x by rfl, ← TcIter_add_bridge,
        show 1+k = k+1 by omega, finish]
    have step := ih path
    have mod : Tc x % 3 = 0 := by
      rw [step, Nat.mul_mod, h]
      simp
    rcases (Tc_predecessor_iff x (Tc x)).mp rfl with even | ⟨hm,_⟩
    · rw [even,step,pow_succ]
      ring
    · omega

/-- When a nonmaximal one-step ancestor exists, this is the exact maximum. -/
theorem reverseHistory_second_one {y : ℕ} (h : y%3=2) :
    IsGreatest {x : ℕ | TcIter 1 x = y ∧ x ≠ 2*y} ((2*y-1)/3) := by
  constructor
  · change Tc ((2*y-1)/3) = y ∧ (2*y-1)/3 ≠ 2*y
    exact ⟨(Tc_predecessor_iff _ _).mpr (Or.inr ⟨h,rfl⟩),by omega⟩
  · intro x hx
    change Tc x = y ∧ x ≠ 2*y at hx
    rcases (Tc_predecessor_iff x y).mp hx.1 with even | ⟨_,odd⟩
    · exact (hx.2 even).elim
    · rw [odd]

/-- At depth at least two, the sharp one-third ceiling is always attained
when the target is not divisible by three. -/
theorem reverseHistory_second_deep {y : ℕ} (h : y%3 ≠ 0) (k : ℕ) :
    IsGreatest {x : ℕ | TcIter (k+2) x = y ∧ x ≠ 2^(k+2)*y} ((2^(k+2)*y-1)/3) := by
  let z := 2^k*y
  have mz : z%3 ≠ 0 := by
    intro zero
    dsimp [z] at zero
    rw [Nat.mul_mod] at zero
    rcases CollatzIterate.two_pow_mod_three k with a | a <;> rw [a] at zero <;> omega
  have maxEq : 2^(k+2)*y = 4*z := by
    rw [pow_add]
    dsimp [z]
    ring
  have rem : z%3=1 ∨ z%3=2 := by omega
  constructor
  · change TcIter (k+2) ((2^(k+2)*y-1)/3) = y ∧ ((2^(k+2)*y-1)/3) ≠ 2^(k+2)*y
    rw [maxEq]
    constructor
    · rcases rem with r | r
      · have step : Tc ((4*z-1)/3) = 2*z :=
          (Tc_predecessor_iff _ _).mpr (Or.inr ⟨by omega, by congr 1; omega⟩)
        calc
          TcIter (k+2) ((4*z-1)/3) = TcIter (k+1) (Tc ((4*z-1)/3)) := by
            rw [show k+2 = 1+(k+1) by omega,TcIter_add_bridge]
            rfl
          _ = y := by rw [step,show 2*z = 2^(k+1)*y by dsimp [z]; rw [pow_succ]; ring,
                          tcIter_halving_prefix]
      · let u := (2*z-1)/3
        have eq : (4*z-1)/3 = 2*u := by dsimp [u]; omega
        rw [eq,show k+2 = 2+k by omega,TcIter_add_bridge,TcIter_succ]
        have e : TcIter 1 (2*u) = u :=
          (Tc_predecessor_iff _ _).mpr (Or.inl rfl)
        have f : Tc u = z := (Tc_predecessor_iff _ _).mpr (Or.inr ⟨r,rfl⟩)
        rw [e,f,tcIter_halving_prefix]
    · omega
  · intro x hx
    change TcIter (k+2) x = y ∧ x ≠ 2^(k+2)*y at hx
    have bound := reverseHistory_three_gap hx.1 hx.2
    omega

/-- The reverse cone branches iff the target admits an odd backward step
within the available depth. -/
theorem reverseHistory_exists_nonmax_iff (y K : ℕ) :
    (∃ x, TcIter K x = y ∧ x ≠ 2^K*y) ↔
      (K = 1 ∧ y%3=2) ∨ (2 ≤ K ∧ y%3 ≠ 0) := by
  cases K with
  | zero => simp [TcIter]
  | succ K =>
    cases K with
    | zero =>
      constructor
      · rintro ⟨x,h,hne⟩
        have ne : x ≠ 2*y := by simpa using hne
        rcases (Tc_predecessor_iff x y).mp h with e | ⟨mod,_⟩
        · exact (ne e).elim
        · exact Or.inl ⟨rfl,mod⟩
      · rintro (⟨_,mod⟩ | ⟨impossible,_⟩)
        · exact ⟨_,by simpa using (reverseHistory_second_one mod).1⟩
        · omega
    | succ k =>
      constructor
      · rintro ⟨x,finish,ne⟩
        right
        exact ⟨by omega,fun h ↦ ne (reverseHistory_unique_of_mod_three h finish)⟩
      · rintro (⟨impossible,_⟩ | ⟨_,h⟩)
        · omega
        · exact ⟨_,(reverseHistory_second_deep h k).1⟩

/-- The second-largest ancestor is also the largest first original seat
among complete histories other than the all-halving one. -/
theorem reverseHistory_rawSeat_second_deep {y a k bulk : ℕ} (h : y%3≠0)
    (fit : residualOrbitBulkNeed (2^(k+2)*y) a (k+3) ≤ bulk) :
    IsGreatest
      {s : ℕ | ∃ x route, TcIter (k+2) x = y ∧ x ≠ 2^(k+2)*y ∧
        residualRawSeatTrace x a (k+2) bulk route ∧ s = route 0}
      (JnextC.jiter 1 ((2^(k+2)*y-1)/3)+3*a+2) := by
  let v := (2^(k+2)*y-1)/3
  have top := reverseHistory_second_deep h k
  constructor
  · have hv : TcIter (k+2) v = y ∧ v ≠ 2^(k+2)*y := top.1
    obtain ⟨s,route⟩ := (residualRawSeatAllHistories_capacity_iff y a (k+2) bulk).mpr
      fit v hv.1
    have label := ((residualRawSeatTrace_capacity_iff ..).mp route).2 0 (Nat.zero_le _)
    exact ⟨v,s,hv.1,hv.2,route,label.symm⟩
  · rintro s ⟨x,route,finish,ne,read,rfl⟩
    have label := ((residualRawSeatTrace_capacity_iff ..).mp read).2 0 (Nat.zero_le _)
    rw [label]
    change JnextC.jiter 1 x+3*a+2 ≤ JnextC.jiter 1 v+3*a+2
    exact Nat.add_le_add_right (Nat.add_le_add_right
      ((jiter_strictMono_for_cutoff 1).monotone (top.2 ⟨finish,ne⟩)) _) _

/-- With exactly one odd step, its position gives the exact affine defect. -/
theorem reverseHistory_oneOdd_position {x K : ℕ} (one : oddCount K x = 1) :
    ∃ i < K, 3*x+2^i = 2^K*TcIter K x := by
  induction K with
  | zero => simp [oddCount] at one
  | succ k ih =>
    rw [oddCount_succ] at one
    rw [TcIter_succ,pow_succ,mul_assoc]
    by_cases he : TcIter k x % 2 = 0
    · simp only [ite_eq_left he,add_zero] at one
      obtain ⟨i,hi,h⟩ := ih one
      have ev : 2*Tc (TcIter k x) = TcIter k x := by
        unfold Tc
        rw [ite_eq_left he]
        omega
      rw [ev]
      exact ⟨i,by omega,h⟩
    · simp only [ite_eq_right he] at one
      have zero : oddCount k x = 0 := by omega
      have old := (reverseHistory_oddCount_bound k x).2.2 zero
      have od : 2*Tc (TcIter k x) = 3*TcIter k x+1 := by
        unfold Tc
        rw [ite_eq_right he]
        omega
      refine ⟨k,by omega,?_⟩
      rw [od]
      calc
        3*x+2^k = 3*(2^k*TcIter k x)+2^k := by rw [← old]
        _ = _ := by ring

/-- Two or more odd steps leave a strict factor-nine gap from the largest start. -/
theorem reverseHistory_manyOdd_gap {x K : ℕ} (many : 2 ≤ oddCount K x) :
    9*x < 2^K*TcIter K x := by
  have h := (reverseHistory_oddCount_bound K x).2.1 (by omega)
  have p : 3^2 ≤ 3^(oddCount K x) := Nat.pow_le_pow_right (by decide) many
  exact (Nat.mul_le_mul_right x p).trans_lt h

/-- At the same endpoint and depth, any one-odd history starts above
every history with two or more odd steps, provided the endpoint is positive. -/
theorem reverseHistory_oneOdd_above_many {x z K y : ℕ}
    (one : oddCount K x = 1) (many : 2 ≤ oddCount K z)
    (hx : TcIter K x = y) (hz : TcIter K z = y) (pos : 0 < y) :
    z < x := by
  obtain ⟨i,hi,e⟩ := reverseHistory_oneOdd_position one
  rw [hx] at e
  have h := reverseHistory_manyOdd_gap many
  rw [hz] at h
  have le : 2^i*2 ≤ 2^K := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have le' := le.trans (Nat.le_mul_of_pos_right (2^K) pos)
  omega

private theorem reverseHistory_oddCount_add (i k x : ℕ) :
    oddCount (i+k) x = oddCount i x+oddCount k (TcIter i x) := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [show i+(k+1) = (i+k)+1 by omega,oddCount_succ,oddCount_succ,
      TcIter_add_bridge,ih,Nat.add_assoc]

private theorem reverseHistory_halving_oddCount (k y : ℕ) :
    oddCount k (2^k*y) = 0 := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [oddCount_succ,pow_succ,mul_assoc,tcIter_halving_prefix,ih]
    have even : (2*y)%2 = 0 := by omega
    simp [even]

/-- A candidate with only one odd move: halve i times, perform the odd move,
then halve all the way to the prescribed endpoint. -/
theorem reverseHistory_oneOdd_construct (i k y : ℕ)
    (hm : (2^(k+1)*y)%3 = 1) :
    let x := 2^i*((2^(k+1)*y-1)/3)
    TcIter (i+1+k) x = y ∧ oddCount (i+1+k) x = 1 := by
  let z := (2^(k+1)*y-1)/3
  let x := 2^i*z
  have e : 2^(k+1)*y = 2*(2^k*y) := by rw [pow_succ]; ring
  have mod : (2^k*y)%3=2 := by rw [e] at hm; omega
  have step : Tc z = 2^k*y := (Tc_predecessor_iff _ _).mpr
    (Or.inr ⟨mod,by dsimp [z]; rw [e]⟩)
  have zpos : z%2=1 := by dsimp [z]; rw [e]; omega
  have moved : TcIter (i+1) x = 2^k*y := by
    change Tc (TcIter i (2^i*z)) = _
    rw [tcIter_halving_prefix,step]
  constructor
  · change TcIter ((i+1)+k) x = y
    rw [TcIter_add_bridge,moved,tcIter_halving_prefix]
  · change oddCount ((i+1)+k) x = 1
    rw [reverseHistory_oddCount_add,moved,reverseHistory_halving_oddCount,oddCount_succ]
    dsimp [x]
    rw [reverseHistory_halving_oddCount,tcIter_halving_prefix]
    simp [zpos]

/-- Exact description of the one-odd layer, using the number of halvings
before and after the odd move. -/
theorem reverseHistory_oneOdd_iff (x y K : ℕ) :
    (TcIter K x = y ∧ oddCount K x = 1) ↔
      ∃ i k, K = i+1+k ∧ (2^(k+1)*y)%3 = 1 ∧ x = 2^i*((2^(k+1)*y-1)/3) := by
  constructor
  · rintro ⟨finish,one⟩
    obtain ⟨i,hi,e⟩ := reverseHistory_oneOdd_position one
    rw [finish] at e
    let k := K-i-1
    have total : K = i+1+k := by dsimp [k]; omega
    let A := 2^(k+1)*y
    have scale : 2^K*y = 2^i*A := by
      dsimp [A]
      rw [show K = i+(k+1) by omega,pow_add,mul_assoc]
    rw [scale] at e
    have mod : (2^i*A)%3 = 2^i%3 := by rw [← e]; omega
    rw [Nat.mul_mod] at mod
    have ha : A%3 = 1 := by
      rcases CollatzIterate.two_pow_mod_three i with h | h <;> rw [h] at mod <;> omega
    have eq : A = 3*((A-1)/3)+1 := by omega
    have ef : 3*x+2^i = 3*(2^i*((A-1)/3))+2^i := by
      calc
        _ = 2^i*A := e
        _ = 2^i*(3*((A-1)/3)+1) := congrArg (fun z ↦ 2^i*z) eq
        _ = _ := by ring
    refine ⟨i,k,total,ha,?_⟩
    change x = 2^i*((A-1)/3)
    omega
  · rintro ⟨i,k,rfl,hm,rfl⟩
    exact reverseHistory_oneOdd_construct i k y hm

/-- The one-odd layer lies above the many-odd layer in first original-seat
order too, whenever both trajectories are readable in the same circle. -/
theorem reverseHistory_oneOdd_seat_above_many {x z K y a bulk : ℕ}
    {s t : ℕ → ℕ} (one : oddCount K x = 1) (many : 2 ≤ oddCount K z)
    (hx : TcIter K x = y) (hz : TcIter K z = y) (pos : 0 < y)
    (readx : residualRawSeatTrace x a K bulk s) (readz : residualRawSeatTrace z a K bulk t) :
    t 0 < s 0 := by
  rw [((residualRawSeatTrace_capacity_iff ..).mp readx).2 0 (Nat.zero_le _),
    ((residualRawSeatTrace_capacity_iff ..).mp readz).2 0 (Nat.zero_le _)]
  change JnextC.jiter 1 z+3*a+2 < JnextC.jiter 1 x+3*a+2
  have lt := jiter_strictMono_for_cutoff 1 (reverseHistory_oneOdd_above_many one many hx hz pos)
  omega

/-- An upper bound on the affine correction at fixed odd count, without
truncated subtraction. The rightmost power of two is the full depth. -/
theorem reverseHistory_oddCount_envelope (k x : ℕ) :
    2^(oddCount k x)*2^k*(TcIter k x+1) ≤
      3^(oddCount k x)*(2^(oddCount k x)*x+2^k) := by
  induction k with
  | zero => simp [TcIter, oddCount]
  | succ k ih =>
    rw [TcIter_succ,oddCount_succ,pow_succ (2 : ℕ) k]
    generalize hr : TcIter k x = r at ih ⊢
    let A := (2:ℕ)^oddCount k x
    let B := (3:ℕ)^oddCount k x
    let D := (2:ℕ)^k
    change A*D*(r+1) ≤ B*(A*x+D) at ih
    by_cases he : r%2=0
    · simp only [ite_eq_left he,Nat.add_zero]
      change A*(D*2)*(Tc r+1) ≤ B*(A*x+D*2)
      have ev : 2*Tc r = r := by unfold Tc; rw [ite_eq_left he]; omega
      have AB : A ≤ B := Nat.pow_le_pow_left (by decide) _
      calc
        _ = A*D*(r+1)+A*D := by
          calc
            _ = A*D*(2*Tc r+2) := by ring
            _ = _ := by rw [ev]; ring
        _ ≤ B*(A*x+D)+B*D := Nat.add_le_add ih (Nat.mul_le_mul_right D AB)
        _ = _ := by ring
    · simp only [ite_eq_right he,pow_succ]
      change (A*2)*(D*2)*(Tc r+1) ≤ (B*3)*((A*2)*x+D*2)
      have od : 2*(Tc r+1) = 3*(r+1) := by unfold Tc; rw [ite_eq_right he]; omega
      calc
        _ = 6*(A*D*(r+1)) := by
          calc
            _ = (2*A*D)*(2*(Tc r+1)) := by ring
            _ = _ := by rw [od]; ring
        _ ≤ 6*(B*(A*x+D)) := Nat.mul_le_mul_left _ ih
        _ = _ := by ring

/-- A target-size condition separates the q-odd layer from all higher odd
counts. The threshold compares numbers, not sample frequencies. -/
theorem reverseHistory_oddLayers_order {x z K y q : ℕ}
    (few : oddCount K x = q) (many : q < oddCount K z)
    (hx : TcIter K x = y) (hz : TcIter K z = y)
    (large : 3*3^q ≤ 2^q*(2*y+3)) : z < x := by
  let A := (2:ℕ)^q
  let B := (3:ℕ)^q
  let D := (2:ℕ)^K
  have low := reverseHistory_oddCount_envelope K x
  rw [few,hx] at low
  change A*D*(y+1) ≤ B*(A*x+D) at low
  have bound : D*y ≤ 3*B*x := by
    have t : A*(D*y)+3*B*D ≤ A*(3*B*x)+3*B*D := by
      calc
        _ = D*(A*y+3*B) := by ring
        _ ≤ D*(A*y+A*(2*y+3)) := Nat.mul_le_mul_left D (Nat.add_le_add_left large _)
        _ = 3*(A*D*(y+1)) := by ring
        _ ≤ 3*(B*(A*x+D)) := Nat.mul_le_mul_left 3 low
        _ = _ := by ring
    have np : 0 < A := by dsimp [A]; positivity
    have cancel : D*y*A ≤ (3*B*x)*A := by
      have e : A*(D*y) ≤ A*(3*B*x) := by omega
      simpa only [Nat.mul_comm A] using e
    exact Nat.le_of_mul_le_mul_right cancel np
  have more := (reverseHistory_oddCount_bound K z).2.1 (by omega)
  rw [hz] at more
  have pow : 3*B ≤ 3^(oddCount K z) := by
    dsimp [B]
    rw [Nat.mul_comm 3,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) many
  have strict := ((Nat.mul_le_mul_right z pow).trans_lt more).trans_le bound
  exact Nat.lt_of_mul_lt_mul_left strict

/-- The target-size assumption cannot simply be discarded. -/
theorem reverseHistory_oddLayers_reverse_example :
    TcIter 12 8 = 2 ∧ TcIter 12 9 = 2 ∧ oddCount 12 8 = 5 ∧ oddCount 12 9 = 6 := by
  decide

private theorem reverseHistory_allOdd_tail (q v : ℕ) (hv : 0 < v) :
    TcIter q (2^q*v-1) = 3^q*v-1 ∧ oddCount q (2^q*v-1) = q := by
  induction q generalizing v with
  | zero => simp [TcIter,oddCount]
  | succ k ih =>
    let x := 2^(k+1)*v-1
    have eq : 2^(k+1)*v = 2*(2^k*v) := by rw [pow_succ]; ring
    have step : TcIter 1 x = 2^k*(3*v)-1 := by
      change Tc (2^(k+1)*v-1) = _
      rw [eq,tc_twice_sub_one _ (by positivity)]
      congr 1
      ring
    have odd : x%2=1 := by
      have hp : 0 < (2:ℕ)^k*v := by positivity
      dsimp [x]
      rw [eq]
      omega
    have o : oddCount 1 x = 1 := by
      rw [oddCount_succ]
      simp [oddCount,TcIter,odd]
    obtain ⟨end_,ct⟩ := ih (3*v) (Nat.mul_pos (by decide) hv)
    change TcIter (k+1) x = 3^(k+1)*v-1 ∧ oddCount (k+1) x = k+1
    rw [show k+1 = 1+k by omega,TcIter_add_bridge,reverseHistory_oddCount_add,step,end_,ct,o]
    constructor
    · rw [Nat.add_comm 1 k,pow_succ]
      congr 1
      ring
    · rfl

/-- The affine envelope is attained: take e initial even moves followed by
q odd moves. It is not just an estimate of the observed finite examples. -/
theorem reverseHistory_oddCount_envelope_sharp (e q v : ℕ) (hv : 0 < v) :
    let K := e+q
    let x := 2^e*(2^q*v-1)
    oddCount K x = q ∧
      2^q*2^K*(TcIter K x+1) = 3^q*(2^q*x+2^K) := by
  obtain ⟨hit,count⟩ := reverseHistory_allOdd_tail q v hv
  dsimp only
  rw [reverseHistory_oddCount_add,TcIter_add_bridge,tcIter_halving_prefix,
    reverseHistory_halving_oddCount,count,hit,zero_add]
  have p : 0 < (2:ℕ)^q*v := by positivity
  have p' : 0 < (3:ℕ)^q*v := by positivity
  rw [Nat.sub_add_cancel (by omega : 1 ≤ (3:ℕ)^q*v),pow_add]
  have c : 2^q*(2^e*(2^q*v-1))+2^e*2^q = (2^q*2^e)*(2^q*v) := by
    calc
      _ = (2^q*2^e)*(2^q*v-1)+(2^q*2^e) := by ring
      _ = (2^q*2^e)*(2^q*v-1+1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ (2:ℕ)^q*v)]
  refine ⟨rfl,?_⟩
  rw [c]
  ring

theorem reverseHistory_oddLayers_seat_order {x z K y q a bulk : ℕ}
    {s t : ℕ → ℕ} (few : oddCount K x = q) (many : q < oddCount K z)
    (hx : TcIter K x = y) (hz : TcIter K z = y) (large : 3*3^q ≤ 2^q*(2*y+3))
    (readx : residualRawSeatTrace x a K bulk s) (readz : residualRawSeatTrace z a K bulk t) :
    t 0 < s 0 := by
  rw [((residualRawSeatTrace_capacity_iff ..).mp readx).2 0 (Nat.zero_le _),
    ((residualRawSeatTrace_capacity_iff ..).mp readz).2 0 (Nat.zero_le _)]
  change JnextC.jiter 1 z+3*a+2 < JnextC.jiter 1 x+3*a+2
  have lt := jiter_strictMono_for_cutoff 1 (reverseHistory_oddLayers_order few many hx hz large)
  omega

/-- Even an actual finite Josephus circle can reverse the two adjacent
odd-count layers when the size hypothesis fails. -/
theorem reverseHistory_oddLayers_circle_reverse :
    ∃ s t : ℕ → ℕ,
      residualRawSeatTrace 8 0 12 1 s ∧ residualRawSeatTrace 9 0 12 1 t ∧
      s 0 = 14 ∧ t 0 = 16 := by
  have cap : residualOrbitBulkNeed (2^12*2) 0 (12+1) ≤ 1 :=
    (residualReverseBulk_eq_one 2 0 12 (by decide)).le
  have cone := (residualRawSeatAllHistories_capacity_iff 2 0 12 1).mpr cap
  obtain ⟨s,hs⟩ := cone 8 reverseHistory_oddLayers_reverse_example.1
  obtain ⟨t,ht⟩ := cone 9 reverseHistory_oddLayers_reverse_example.2.1
  refine ⟨s,t,hs,ht,?_,?_⟩
  · rw [((residualRawSeatTrace_capacity_iff ..).mp hs).2 0 (by decide)]
    decide
  · rw [((residualRawSeatTrace_capacity_iff ..).mp ht).2 0 (by decide)]
    decide

/-- Parametric forward gain bound with integer arithmetic. -/
theorem forward_oddCount_upper_of_floor {m x K : ℕ} (high : ∀ j < K, m ≤ TcIter j x) :
    2^K*m^(oddCount K x)*TcIter K x ≤ (3*m+1)^(oddCount K x)*x := by
  induction K with
  | zero => simp [TcIter,oddCount]
  | succ k ih =>
    specialize ih (fun j hj ↦ high j (by omega))
    have b := high k (by omega)
    rw [TcIter_succ,oddCount_succ,pow_succ (2:ℕ) k]
    generalize hr : TcIter k x = r at ih b ⊢
    by_cases he : r%2=0
    · simp only [ite_eq_left he,Nat.add_zero]
      have even : 2*Tc r = r := by unfold Tc; rw [ite_eq_left he]; omega
      calc
        _ = 2^k*m^(oddCount k x)*(2*Tc r) := by ring
        _ ≤ _ := by rw [even]; exact ih
    · simp only [ite_eq_right he,pow_succ]
      have odd : 2*Tc r = 3*r+1 := by unfold Tc; rw [ite_eq_right he]; omega
      have h : m*(2*Tc r) ≤ (3*m+1)*r := by
        rw [odd]
        calc
          _ = 3*m*r+m := by ring
          _ ≤ 3*m*r+r := Nat.add_le_add_left b _
          _ = _ := by ring
      calc
        _ = (2^k*m^(oddCount k x))*(m*(2*Tc r)) := by ring
        _ ≤ (2^k*m^(oddCount k x))*((3*m+1)*r) := Nat.mul_le_mul_left _ h
        _ = (3*m+1)*(2^k*m^(oddCount k x)*r) := by ring
        _ ≤ (3*m+1)*((3*m+1)^(oddCount k x)*x) := Nat.mul_le_mul_left _ ih
        _ = _ := by ring

private theorem forward_ratio_power {m p d q K : ℕ}
    (pos : 0 < K) (slope : (3*m+1)^p < 2^d*m^p) (few : d*q ≤ p*K) :
    (3*m+1)^q < 2^K*m^q := by
  let e := p*K-d*q
  have eq : d*q+e = p*K := by dsimp [e]; omega
  have p1 : (3*m+1)^(d*q)*m^e ≤ (3*m+1)^(p*K) := by
    rw [← eq,pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have b := Nat.pow_lt_pow_left slope (show K ≠ 0 by omega)
  have less : ((3*m+1)^q)^d < (2^K*m^q)^d := by
    have e1 : (3*m+1)^(d*q)*m^e < (2^K*m^q)^d*m^e := by
      calc
        _ ≤ (3*m+1)^(p*K) := p1
        _ = ((3*m+1)^p)^K := by rw [← pow_mul]
        _ < (2^d*m^p)^K := b
        _ = (2^K*m^q)^d*m^e := by
          rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul, mul_assoc,← pow_add]
          rw [Nat.mul_comm K d,Nat.mul_comm q d,eq]
    apply Nat.lt_of_mul_lt_mul_right (a := m^e)
    rw [← pow_mul,Nat.mul_comm q d]
    exact e1
  by_contra h
  exact (not_le_of_gt less) (Nat.pow_le_pow_left (Nat.le_of_not_gt h) _)

/-- Any certified rational odd-step fraction forces a descent in that prefix,
provided the start is positive and at or above the chosen floor. -/
theorem forward_descent_of_ratio {x K m p d : ℕ} (positive : 0 < x) (big : m ≤ x)
    (pos : 0 < K) (slope : (3*m+1)^p < 2^d*m^p)
    (few : d*oddCount K x ≤ p*K) :
    ∃ j, 0 < j ∧ j ≤ K ∧ TcIter j x < x := by
  by_contra no
  have lower (j : ℕ) (h : j ≤ K) : x ≤ TcIter j x := by
    cases j with
    | zero => rfl
    | succ j =>
      apply Nat.le_of_not_gt
      intro drop
      exact no ⟨j+1,by omega,h,drop⟩
  have upper := forward_oddCount_upper_of_floor (x := x) (K := K)
    (fun j hj ↦ big.trans (lower j (Nat.le_of_lt hj)))
  have lim := Nat.mul_lt_mul_of_pos_right (forward_ratio_power pos slope few) positive
  exact (not_le_of_gt lim) ((Nat.mul_le_mul_left _ (lower K le_rfl)).trans upper)

/-- The fixed-floor estimate is a specialization of the integer bound. -/
theorem forward_oddCount_upper_of_six {x K : ℕ} (high : ∀ j < K, 6 ≤ TcIter j x) :
    2^K*6^(oddCount K x)*TcIter K x ≤ 19^(oddCount K x)*x :=
  forward_oddCount_upper_of_floor high

private theorem forward_descent_of_three_fifths_large {x K : ℕ} (big : 6 ≤ x)
    (pos : 0 < K) (few : 5*oddCount K x ≤ 3*K) :
    ∃ j, 0 < j ∧ j ≤ K ∧ TcIter j x < x :=
  forward_descent_of_ratio (by omega) big pos (by decide) few

/-- The small starts can be checked at their first strict descent.
Thus the density certificate works for all starts above one. -/
theorem forward_descent_of_three_fifths {x K : ℕ} (big : 1 < x)
    (pos : 0 < K) (few : 5*oddCount K x ≤ 3*K) :
    ∃ j, 0 < j ∧ j ≤ K ∧ TcIter j x < x := by
  by_cases h : 6 ≤ x
  · exact forward_descent_of_three_fifths_large h pos few
  have small : x=2 ∨ x=3 ∨ x=4 ∨ x=5 := by omega
  rcases small with rfl | rfl | rfl | rfl
  · exact ⟨1,by decide,by omega,by decide⟩
  · by_cases t : 4 ≤ K
    · exact ⟨4,by decide,t,by decide⟩
    interval_cases K <;> simp_all [oddCount,TcIter,Tc]
  · exact ⟨1,by decide,by omega,by decide⟩
  · by_cases t : 2 ≤ K
    · exact ⟨2,by decide,t,by decide⟩
    interval_cases K
    simp_all [oddCount,TcIter]

/-- A hypothetical least counterexample exceeds the three-fifths ratio
at every positive accelerated prefix. -/
theorem least_counterexample_odd_three_fifths {m K : ℕ}
    (hm : LeastCounterexample.IsLeast m) (pos : 0 < K) :
    3*K < 5*oddCount K m := by
  by_contra! few
  have big := LeastCounterexample.least_gt_four m hm
  obtain ⟨j,_,_,drop⟩ := forward_descent_of_three_fifths (by omega) pos few
  rw [TcIter_eq_citer] at drop
  exact LeastCounterexample.least_not_descend m hm _ drop

/-- The finite density certificate gives an actual seat below the raw
parity-dependent threshold in a single physical circle. -/
theorem forward_seat_descent_of_three_fifths {x K : ℕ} (big : 1 < x)
    (pos : 0 < K) (few : 5*oddCount K x ≤ 3*K) :
    ∃ j < K, (let b := 3^(K-(j+1))*(x+2)
      (circleRun 3 (alignedThreeFuel (j+1) b)
        (List.range' 1 (3^K*(x+2)))).2[stableThreeCursor x j+1]? =
        some (adaptiveOriginalSeat x j)) ∧
      adaptiveOriginalSeat x j < stableThreeDropCutoff j x (stableThreeCursor x j) := by
  obtain ⟨j,hj,hK,drop⟩ := forward_descent_of_three_fifths big pos few
  obtain ⟨i,rfl⟩ : ∃ i, j = i+1 := ⟨j-1,by omega⟩
  refine ⟨i,by omega,adaptiveOriginalSeat_realized K x i (by omega),?_⟩
  unfold adaptiveOriginalSeat
  rw [stableThreeSeat_below_cutoff_iff,stableThreeCursor_eq,← TcIter_succ]
  exact drop

private theorem accelerated_hits_one_of_standard {x : ℕ} (big : 1 < x)
    (hit : ∃ t, CollatzIterate.citer t x = 1) : ∃ j, TcIter j x = 1 := by
  classical
  have someLow : ∃ t, CollatzIterate.citer t x < 2 := by
    obtain ⟨t,e⟩ := hit
    exact ⟨t,by rw [e]; decide⟩
  let t := Nat.find someLow
  have ht : CollatzIterate.citer t x < 2 := Nat.find_spec someLow
  have first : ∀ u < t, 2 ≤ CollatzIterate.citer u x := by
    intro u hu
    exact Nat.le_of_not_gt (Nat.find_min someLow hu)
  have tp : 0 < t := by
    by_contra! z
    have e : t = 0 := by omega
    rw [e] at ht
    change x < 2 at ht
    omega
  obtain ⟨j,_,read⟩ := first_standard_crossing_at_block_end (bound := 2) tp ht first
  rw [stableThreeSeat_below_cutoff_iff,stableThreeCursor_eq,← TcIter_succ] at read
  have positive : 0 < TcIter (j+1) x := by
    rw [TcIter_eq_citer]
    exact CycleMinimal.citer_pos x (by omega) _
  exact ⟨j+1,by omega⟩

private theorem terminal_two_step_odd_balance (d : ℕ) :
    TcIter (2*d) 1 = 1 ∧ oddCount (2*d) 1 = d := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [show 2*(d+1) = 2*d+2 by omega,TcIter_add_bridge,reverseHistory_oddCount_add,ih.1,ih.2]
    have a : TcIter 2 1 = 1 := by decide
    have b : oddCount 2 1 = 1 := by decide
    rw [a,b]
    exact ⟨rfl,rfl⟩

/-- A necessary and sufficient global formulation. The open part is that
every start has a finite prefix satisfying the three-fifths certificate. -/
theorem collatz_iff_eventual_three_fifths :
    (∀ x : ℕ, 0 < x → ∃ t, CollatzIterate.citer t x = 1) ↔
    (∀ x : ℕ, 1 < x → ∃ K, 0 < K ∧ 5*oddCount K x ≤ 3*K) := by
  constructor
  · intro h x hx
    obtain ⟨j,hit⟩ := accelerated_hits_one_of_standard hx (h x (by omega))
    let d := 5*oddCount j x+1
    refine ⟨j+2*d,by dsimp [d]; omega,?_⟩
    rw [reverseHistory_oddCount_add,hit,(terminal_two_step_odd_balance d).2]
    dsimp [d]
    omega
  · intro h x hx
    by_contra! never
    obtain ⟨m,hm⟩ := LeastCounterexample.exists_least ⟨x,hx,never⟩
    have big := LeastCounterexample.least_gt_four m hm
    obtain ⟨K,pos,few⟩ := h m (by omega)
    exact (not_le_of_gt (least_counterexample_odd_three_fifths hm pos)) few

/-- A seven-sweep certificate backed by checked, exact original-seat values. -/
theorem forward_three_fifths_fifteen_example :
    oddCount 7 15 = 4 ∧ TcIter 7 15 = 10 ∧
      adaptiveOriginalSeat 15 6 = 347 ∧
      stableThreeDropCutoff 6 15 (stableThreeCursor 15 6) = 520 ∧
      (circleRun 3 (alignedThreeFuel 7 17)
        (List.range' 1 (3^7*17))).2[stableThreeCursor 15 6+1]? = some 347 := by
  have a : adaptiveOriginalSeat 15 6 = 347 := by rw [adaptiveOriginalSeat_eq]; decide
  have b := adaptiveOriginalSeat_realized 7 15 6 (by decide)
  rw [a] at b
  exact ⟨by decide,by decide,a,by rw [stableThreeCursor_eq]; decide,b⟩

/-- If a rational slope is strictly below the multiplicative limit, an
explicit finite floor suffices to absorb all +1 corrections. -/
theorem forward_ratio_budget_of_gap (p d : ℕ) (gap : 3^p < 2^d) :
    let m := 4^p+1
    (3*m+1)^p < 2^d*m^p := by
  let m := 4^p+1
  have mp : 0 < m := by dsimp [m]; positivity
  have bound (k : ℕ) : m*(3*m+1)^k ≤ ((m-1)*3^k+4^k)*m^k := by
    induction k with
    | zero => simp; omega
    | succ k ih =>
      have le : 3^k ≤ 4^k := Nat.pow_le_pow_left (by decide) k
      have aux : (m-1)*3^k+4^k ≤ m*4^k := by
        calc
          _ ≤ (m-1)*4^k+4^k := Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _
          _ = _ := by rw [← Nat.add_one_mul,Nat.sub_add_cancel (by omega : 1 ≤ m)]
      rw [pow_succ (3*m+1),pow_succ (3:ℕ),pow_succ (4:ℕ),pow_succ m,← mul_assoc]
      calc
        _ ≤ (((m-1)*3^k+4^k)*m^k)*(3*m+1) := Nat.mul_le_mul_right _ ih
        _ = m^k*(3*m*((m-1)*3^k+4^k)+((m-1)*3^k+4^k)) := by ring
        _ ≤ m^k*(3*m*((m-1)*3^k+4^k)+m*4^k) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left aux _)
        _ = ((m-1)*(3^k*3)+4^k*4)*(m^k*m) := by ring
  change (3*m+1)^p < 2^d*m^p
  apply Nat.lt_of_mul_lt_mul_left (a := m)
  refine (bound p).trans_lt ?_
  have c : (m-1)*3^p+4^p < m*2^d := by
    have a : (m-1)*3^p ≤ m*3^p := Nat.mul_le_mul_right _ (Nat.sub_le ..)
    have b : m*(3^p+1) ≤ m*2^d := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add,Nat.mul_one] at b
    dsimp [m] at a b ⊢
    omega
  have t := Nat.mul_lt_mul_of_pos_right c (by positivity : 0 < m^p)
  simpa only [mul_assoc] using t

/-- Raising the floor weakens the affine correction, so any working
integer margin continues to work. -/
theorem forward_ratio_budget_mono {a b p d : ℕ} (le : a ≤ b)
    (margin : (3*a+1)^p < 2^d*a^p) : (3*b+1)^p < 2^d*b^p := by
  by_cases pp : p=0
  · subst p
    simpa using margin
  have rel : (3*b+1)*a ≤ (3*a+1)*b := by
    calc
      _ = 3*a*b+a := by ring
      _ ≤ 3*a*b+b := Nat.add_le_add_left le _
      _ = _ := by ring
  have raised := Nat.pow_le_pow_left rel p
  rw [mul_pow,mul_pow] at raised
  have hb : 0 < b := by
    have ha : 0 < a := by
      by_contra! h
      have z : a = 0 := by omega
      subst a
      simp [Nat.zero_pow (Nat.pos_of_ne_zero pp)] at margin
    exact ha.trans_le le
  apply Nat.lt_of_mul_lt_mul_right (a := a^p)
  exact raised.trans_lt (by
    calc
      (3*a+1)^p*b^p < (2^d*a^p)*b^p :=
        Nat.mul_lt_mul_of_pos_right margin (by positivity)
      _ = (2^d*b^p)*a^p := by ring)

theorem forward_seventeen_twentysevenths_exact_floor (m : ℕ) :
    (3*m+1)^17 < 2^27*m^17 ↔ 147 ≤ m := by
  constructor
  · intro fit
    by_contra! h
    have bad : ¬ ((3*146+1:ℕ)^17 < 2^27*146^17) := by decide
    exact bad (forward_ratio_budget_mono (by omega : m ≤ 146) fit)
  · intro h
    exact forward_ratio_budget_mono h (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem small_enough_for_seventeen :
    ∀ x : Fin 147, 0 < x.val → TcIter 96 x.val ≤ 2 := by decide +kernel

theorem least_counterexample_ge_seventeen_floor {m : ℕ} (hm : LeastCounterexample.IsLeast m) :
    147 ≤ m := by
  by_contra! h
  have b := small_enough_for_seventeen ⟨m,h⟩ hm.1.1
  change TcIter 96 m ≤ 2 at b
  have high := LeastCounterexample.least_gt_four m hm
  have drop : TcIter 96 m < m := by omega
  rw [TcIter_eq_citer] at drop
  exact LeastCounterexample.least_not_descend m hm _ drop

/-- Every positive prefix of a least counterexample exceeds 17/27 odd steps. -/
theorem least_counterexample_odd_seventeen_twentysevenths {m K : ℕ}
    (hm : LeastCounterexample.IsLeast m) (pos : 0 < K) : 17*K < 27*oddCount K m := by
  by_contra! few
  obtain ⟨j,_,_,drop⟩ := forward_descent_of_ratio hm.1.1
    (least_counterexample_ge_seventeen_floor hm) pos
    ((forward_seventeen_twentysevenths_exact_floor 147).mpr le_rfl) few
  rw [TcIter_eq_citer] at drop
  exact LeastCounterexample.least_not_descend m hm _ drop

/-- This fraction is strictly stronger than 3/5, yet still gives an exact
equivalent formulation once the finite starting interval is certified. -/
theorem collatz_iff_eventual_seventeen_twentysevenths :
    (∀ x : ℕ, 0 < x → ∃ t, CollatzIterate.citer t x = 1) ↔
    (∀ x : ℕ, 1 < x → ∃ K, 0 < K ∧ 27*oddCount K x ≤ 17*K) := by
  constructor
  · intro h x hx
    obtain ⟨j,hit⟩ := accelerated_hits_one_of_standard hx (h x (by omega))
    let d := 4*oddCount j x+1
    refine ⟨j+2*d,by dsimp [d]; omega,?_⟩
    rw [reverseHistory_oddCount_add,hit,(terminal_two_step_odd_balance d).2]
    dsimp [d]
    omega
  · intro h x hx
    by_contra! never
    obtain ⟨m,hm⟩ := LeastCounterexample.exists_least ⟨x,hx,never⟩
    have big := LeastCounterexample.least_gt_four m hm
    obtain ⟨K,pos,few⟩ := h m (by omega)
    exact (not_le_of_gt (least_counterexample_odd_seventeen_twentysevenths hm pos)) few

/-- An actual eight-sweep read for which 17/27 certifies a crossing while
3/5 does not certify it at that horizon. -/
theorem forward_seventeen_circle_175 :
    oddCount 8 175 = 5 ∧ TcIter 8 175 = 167 ∧
      ¬ (5*oddCount 8 175 ≤ 3*8) ∧ 27*oddCount 8 175 ≤ 17*8 ∧
      stableThreeDropCutoff 7 175 (stableThreeCursor 175 7) = 8980 ∧
      (circleRun 3 (alignedThreeFuel 8 177)
        (List.range' 1 (3^8*177))).2[stableThreeCursor 175 7+1]? = some 8569 := by
  have label : adaptiveOriginalSeat 175 7 = 8569 := by rw [adaptiveOriginalSeat_eq]; decide
  have read := adaptiveOriginalSeat_realized 8 175 7 (by decide)
  rw [label] at read
  exact ⟨by decide,by decide,by decide,by decide,by rw [stableThreeCursor_eq]; decide,read⟩

private theorem forward_pow_linear_lower (a k : ℕ) :
    (a+k)*a^k ≤ a*(a+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ,← mul_assoc a]
    calc
      _ ≤ ((a+k)*a^k)*(a+1) := by
        have h : (a+(k+1))*a ≤ (a+k)*(a+1) := by
          calc
            _ = (a+k)*a+a := by ring
            _ ≤ (a+k)*a+(a+k) := Nat.add_le_add_left (Nat.le_add_right ..) _
            _ = _ := by ring
        calc
          _ = a^k*((a+(k+1))*a) := by ring
          _ ≤ a^k*((a+k)*(a+1)) := Nat.mul_le_mul_left _ h
          _ = _ := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ih

/-- Raise a subcritical rational slope slightly while keeping it subcritical.
The witness has numerator p*c+1 and denominator d*c. -/
theorem forward_ratio_gap_refine (p d : ℕ) (gap : 3^p < 2^d) :
    ∃ c : ℕ, 0 < c ∧ 3^(p*c+1) < 2^(d*c) := by
  let a := (3:ℕ)^p
  let c := 2*a+1
  have ap : 0 < a := by dsimp [a]; positivity
  have cp : 0 < c := by dsimp [c]; omega
  refine ⟨c,cp,?_⟩
  rw [pow_succ,pow_mul,pow_mul]
  change a^c*3 < ((2:ℕ)^d)^c
  apply Nat.lt_of_mul_lt_mul_left (a := a)
  calc
    _ < (a+c)*a^c := by
      rw [show a*(a^c*3) = (3*a)*a^c by ring]
      exact Nat.mul_lt_mul_of_pos_right (by dsimp [c]; omega) (by positivity)
    _ ≤ a*(a+1)^c := forward_pow_linear_lower a c
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [a]; omega) _)

/-- An escaping orbit eventually exceeds every fixed odd-step slope below
the multiplicative limit. This concerns every sufficiently long prefix, not
just the existence of arbitrarily long prefixes with large odd count. -/
theorem forward_escape_eventually_above_ratio (x p d : ℕ) (gap : 3^p < 2^d)
    (escape : ∀ B, ∃ N, ∀ n ≥ N, B ≤ TcIter n x) :
    ∃ N, ∀ K ≥ N, p*K < d*oddCount K x := by
  obtain ⟨c,cp,cgap⟩ := forward_ratio_gap_refine p d gap
  let P := p*c+1
  let D := d*c
  let floor := 4^P+1
  have margin : (3*floor+1)^P < 2^D*floor^P :=
    forward_ratio_budget_of_gap P D cgap
  obtain ⟨base,above⟩ := escape floor
  classical
  let candidates := fun a : ℕ => ∃ n ≥ base, TcIter n x = a
  have found : ∃ a, candidates a := ⟨TcIter base x,base,le_rfl,rfl⟩
  obtain ⟨t,tb,hit⟩ := Nat.find_spec found
  let z := TcIter t x
  have high : floor ≤ z := above t tb
  have zp : 0 < z := (Nat.succ_pos (4^P)).trans_le high
  have min (j : ℕ) : z ≤ TcIter j z := by
    have w : candidates (TcIter (t+j) x) := ⟨t+j,by omega,rfl⟩
    have e := Nat.find_min' found w
    rw [← hit,TcIter_add_bridge] at e
    exact e
  refine ⟨t+p*c*t+1,?_⟩
  intro K hK
  let k := K-t
  have e : K = t+k := by dsimp [k]; omega
  have kp : 0 < k := by dsimp [k]; omega
  have lt : P*k < D*oddCount k z := by
    by_contra! few
    obtain ⟨j,_,_,drop⟩ := forward_descent_of_ratio zp high kp margin few
    exact (not_lt_of_ge (min j)) drop
  rw [e,reverseHistory_oddCount_add]
  apply Nat.lt_of_mul_lt_mul_left (a := c)
  have slack : p*c*t < k := by dsimp [k]; omega
  change (p*c+1)*k < (d*c)*oddCount k z at lt
  calc
    _ = p*c*k+p*c*t := by ring
    _ < p*c*k+k := Nat.add_lt_add_left slack _
    _ = (p*c+1)*k := by ring
    _ < (d*c)*oddCount k z := lt
    _ ≤ (d*c)*(oddCount t x+oddCount k z) :=
      Nat.mul_le_mul_left _ (Nat.le_add_left ..)
    _ = _ := by ring

/-- A positive return is an obstruction distinct from escape: its average
odd-step fraction is strictly below the multiplicative limit. -/
theorem forward_return_odd_ratio_subcritical {x k : ℕ} (hx : 0 < x) (hk : 0 < k)
    (back : TcIter k x = x) : 3^(oddCount k x) < 2^k := by
  have nonzero : 0 < oddCount k x := by
    by_contra! n
    have same := (reverseHistory_oddCount_bound k x).2.2 (by omega)
    rw [back] at same
    have more : (2:ℕ)^0 < 2^k := Nat.pow_lt_pow_right (by decide) hk
    exact (Nat.mul_lt_mul_of_pos_right more hx).ne (by simpa using same)
  have lt := (reverseHistory_oddCount_bound k x).2.1 nonzero
  rw [back] at lt
  exact Nat.lt_of_mul_lt_mul_right lt

/-- A nonrepeating orbit cannot visit any finite initial interval infinitely often. -/
theorem forward_injective_escapes (x : ℕ) (inj : Function.Injective (fun k ↦ TcIter k x)) :
    ∀ B, ∃ N, ∀ n ≥ N, B ≤ TcIter n x := by
  intro B
  obtain ⟨N,lim⟩ := ((Set.finite_lt_nat B).preimage inj.injOn).exists_le
  refine ⟨N+1,fun n high ↦ Nat.le_of_not_gt ?_⟩
  intro lo
  have le := lim n lo
  omega

private theorem forward_return_oddCount_multiples {x k : ℕ} (back : TcIter k x = x)
    (t : ℕ) : TcIter (t*k) x = x ∧ oddCount (t*k) x = t*oddCount k x := by
  induction t with
  | zero => simp [TcIter, oddCount]
  | succ t ih =>
    rw [Nat.succ_mul,TcIter_add_bridge,reverseHistory_oddCount_add,ih.1,ih.2,back,
      Nat.succ_mul]
    exact ⟨rfl,rfl⟩

private theorem forward_oddCount_le_depth (k x : ℕ) : oddCount k x ≤ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [oddCount_succ]
    split <;> omega

private theorem forward_repeated_eventually_subcritical {x : ℕ} (hx : 0 < x)
    (repeat_ : ∃ i j, i < j ∧ TcIter i x = TcIter j x) :
    ∃ p d, 3^p < 2^d ∧ ∃ N, ∀ K ≥ N, d*oddCount K x ≤ p*K := by
  obtain ⟨i,j,ij,same⟩ := repeat_
  let z := TcIter i x
  let b := j-i
  let q := oddCount b z
  have bp : 0 < b := by dsimp [b]; omega
  have zp : 0 < z := by
    dsimp [z]
    rw [TcIter_eq_citer]
    exact CycleMinimal.citer_pos x hx _
  have back : TcIter b z = z := by
    dsimp [z]
    rw [← TcIter_add_bridge,show i+b = j by dsimp [b]; omega,← same]
  have base : 3^q < 2^b := forward_return_odd_ratio_subcritical zp bp back
  obtain ⟨c,_,gap⟩ := forward_ratio_gap_refine q b base
  let B := b*c*(oddCount i x+b)
  refine ⟨q*c+1,b*c,gap,i+(B+1)*b,?_⟩
  intro K late
  let t := (K-i)/b
  let r := (K-i)%b
  have splitK : K = (i+t*b)+r := by
    have h := Nat.div_add_mod (K-i) b
    dsimp [t,r]
    rw [Nat.mul_comm b] at h
    omega
  have rt : r < b := Nat.mod_lt _ bp
  have mt : B+1 ≤ t := (Nat.le_div_iff_mul_le bp).mpr (by omega)
  have tb : t ≤ t*b := by simpa using Nat.mul_le_mul_left t (show 1 ≤ b by omega)
  have slack : b*c*(oddCount i x+oddCount r z) ≤ t*b := by
    calc
      _ ≤ B := Nat.mul_le_mul_left _ (Nat.add_le_add_left
        ((forward_oddCount_le_depth r z).trans rt.le) _)
      _ ≤ t*b := by omega
  have hm := forward_return_oddCount_multiples back t
  rw [splitK,reverseHistory_oddCount_add,TcIter_add_bridge,reverseHistory_oddCount_add]
  change b*c*(oddCount i x+oddCount (t*b) z+oddCount r (TcIter (t*b) z)) ≤ _
  rw [hm.1,hm.2]
  calc
    _ = b*c*(oddCount i x+oddCount r z)+(q*c)*(t*b) := by dsimp [q]; ring
    _ ≤ t*b+(q*c)*(t*b) := Nat.add_le_add_right slack _
    _ = (q*c+1)*(t*b) := by ring
    _ ≤ (q*c+1)*((i+t*b)+r) := Nat.mul_le_mul_left _ (by omega)

/-- For a positive orbit, arbitrarily late subcritical odd ratios are
equivalent to an eventual repetition. This does not identify the cycle. -/
theorem forward_repeated_iff_arbitrarily_late_subcritical {x : ℕ} (hx : 0 < x) :
    (∃ i j, i < j ∧ TcIter i x = TcIter j x) ↔
      ∃ p d, 3^p < 2^d ∧ ∀ N, ∃ K ≥ N, d*oddCount K x ≤ p*K := by
  constructor
  · intro repeat_
    obtain ⟨p,d,gap,N,low⟩ := forward_repeated_eventually_subcritical hx repeat_
    exact ⟨p,d,gap,fun L ↦ ⟨max L N,le_max_left ..,low _ (le_max_right ..)⟩⟩
  · rintro ⟨p,d,gap,late⟩
    by_contra! no
    have inj : Function.Injective (fun k ↦ TcIter k x) := by
      intro a b eq
      by_contra ne
      rcases lt_or_gt_of_ne ne with ab | ba
      · exact no a b ab eq
      · exact no b a ba eq.symm
    obtain ⟨N,high⟩ := forward_escape_eventually_above_ratio x p d gap
      (forward_injective_escapes x inj)
    obtain ⟨K,kN,low⟩ := late N
    exact (Nat.not_le_of_gt (high K kN)) low

/-- Repetition is also equivalent to eventual boundedness by a single
subcritical odd slope, with no restriction to multiples of the period. -/
theorem forward_repeated_iff_eventually_subcritical {x : ℕ} (hx : 0 < x) :
    (∃ i j, i < j ∧ TcIter i x = TcIter j x) ↔
      ∃ p d, 3^p < 2^d ∧ ∃ N, ∀ K ≥ N, d*oddCount K x ≤ p*K := by
  refine ⟨forward_repeated_eventually_subcritical hx,?_⟩
  rintro ⟨p,d,gap,N,low⟩
  exact (forward_repeated_iff_arbitrarily_late_subcritical hx).mpr
    ⟨p,d,gap,fun L ↦ ⟨max L N,le_max_left ..,low _ (le_max_right ..)⟩⟩

/-- The same certificate can be expressed with the original-seat clock
rather than Collatz parity counts. -/
theorem forward_repeated_iff_arbitrarily_late_seat_clock {x : ℕ} (hx : 0 < x) :
    (∃ i j, i < j ∧ TcIter i x = TcIter j x) ↔
      ∃ p d, 3^p < 2^d ∧ ∀ N, ∃ K ≥ N, d*adaptiveRawOrderClock x K ≤ (d+p)*K := by
  rw [forward_repeated_iff_arbitrarily_late_subcritical hx]
  have eq (K p d : ℕ) :
      d*oddCount K x ≤ p*K ↔ d*adaptiveRawOrderClock x K ≤ (d+p)*K := by
    rw [adaptiveRawOrderClock_eq,mul_add,add_mul]
    omega
  simp only [eq]

/-- The converse holds as well: all strictly subcritical rational slopes
are eventually exceeded exactly on escaping positive orbits. The horizon may
depend on the particular slope. -/
theorem forward_escape_iff_all_subcritical_ratios {x : ℕ} (hx : 0 < x) :
    (∀ B, ∃ N, ∀ n ≥ N, B ≤ TcIter n x) ↔
      ∀ p d, 3^p < 2^d → ∃ N, ∀ K ≥ N, p*K < d*oddCount K x := by
  constructor
  · exact fun escape p d gap ↦ forward_escape_eventually_above_ratio x p d gap escape
  · intro high
    apply forward_injective_escapes
    intro i j same
    by_contra ne
    have again : ∃ a b, a < b ∧ TcIter a x = TcIter b x := by
      rcases lt_or_gt_of_ne ne with h | h
      · exact ⟨i,j,h,same⟩
      · exact ⟨j,i,h,same.symm⟩
    obtain ⟨p,d,gap,N,low⟩ := (forward_repeated_iff_eventually_subcritical hx).mp again
    obtain ⟨L,above⟩ := high p d gap
    exact (Nat.not_le_of_gt (above (max N L) (le_max_right ..)))
      (low (max N L) (le_max_left ..))

end ChainReading

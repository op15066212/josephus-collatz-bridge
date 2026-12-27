import LeastCounterexample
import AcceleratedIter
import AcceleratedWordAffine
import PeriodBridge
import TailBridge
import CollatzBoundedOrbit
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # 约瑟夫指标与考拉兹轨道

本文件各节给出条件定理与等价判据，
没有证明所有正整数都到达 1。标准步用 citer，加速片段用 Walk。

## 倒数和与净倍率

用 k 步加速轨道的奇数轮计数二分：奇数轮多的起点由加权和控制；
其余按奇数轮数、终点联合编码。本节不使用无理性指数假设。 -/
namespace OrbitMass

-- 4.37.1 下，多处实数幂的类型转换、正性判定与检查器超过默认递归深度。
-- 仅增加本模块的 elaborator 深度；不关闭 lint，也不改变内核与公理检查。
set_option maxRecDepth 8192
open Accelerated CollatzIterate Finset

private theorem shift (k x u : ℕ) :
    oddCount k (x+2^k*u) = oddCount k x ∧
    TcIter k (x+2^k*u) = TcIter k x + 3^oddCount k x*u :=
  (ChainReading.forward_shift_word_affine x k u).2

private theorem weighted_count_le (k x : ℕ) : oddCount k x ≤ k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih => rw [oddCount_succ]; split <;> omega

/-- Weight each even step by e and each odd step by o. Over a complete
binary-residue block in any odd-step progression, the total weight
is exactly (e+o)^k. -/
theorem progression_weighted_moment (k a d e o : ℕ) (od : d%2=1) :
    ∑ i ∈ range (2^k), e^(k-oddCount k (a+d*i))*o^oddCount k (a+d*i) = (e+o)^k := by
  let w (k x : ℕ) := e^(k-oddCount k x)*o^oddCount k x
  change (∑ i ∈ range (2^k), w k (a+d*i)) = _
  have step (k x : ℕ) : w (k+1) x = w k x * (if TcIter k x%2=0 then e else o) := by
    dsimp [w]
    rw [oddCount_succ]
    have q := weighted_count_le k x
    split
    · simp only [Nat.add_zero]
      rw [show k+1-oddCount k x = k-oddCount k x+1 by omega,pow_succ]
      ac_rfl
    · rw [Nat.add_sub_add_right,pow_succ,mul_assoc]
  induction k with
  | zero => simp [w,oddCount]
  | succ k ih =>
    rw [pow_succ,mul_two,sum_range_add,← sum_add_distrib,pow_succ,← ih,sum_mul]
    refine sum_congr rfl ?_
    intro i _
    let x := a+d*i
    obtain ⟨h,b⟩ := shift k x d
    have p : 3^oddCount k x*d%2=1 := by rw [Nat.mul_mod,Nat.pow_mod,od]; simp
    rw [show a+d*(2^k+i)=x+2^k*d by dsimp [x];ring,step,step,b]
    change w k x * _ + w k (x+2^k*d) * _ = w k x * _
    have same : w k (x+2^k*d) = w k x := by simp only [w,h]
    rw [same,← mul_add]
    congr 1
    change (if TcIter k x%2=0 then e else o) +
      (if (TcIter k x+3^oddCount k x*d)%2=0 then e else o) = e+o
    rw [Nat.add_mod _ (3^oddCount k x*d),p]
    have q := Nat.mod_lt (TcIter k x) (by decide : 0 < 2)
    by_cases z : TcIter k x%2=0
    · simp [z]
    · have one : TcIter k x%2=1 := by omega
      simp [one,add_comm]

/-- A uniform lower bound on the odd count forces a weighted mass per
member of any selected set of indices. -/
theorem progression_weighted_tail (a d k b e o : ℕ) (od : d%2=1) (eo : e ≤ o)
    (S : Finset ℕ) (inside : S ⊆ range (2^k)) (lower : ∀ i ∈ S, b ≤ oddCount k (a+d*i)) :
    S.card * (e^(k-b)*o^b) ≤ (e+o)^k := by
  have one (i : ℕ) (hi : i ∈ S) : e^(k-b)*o^b ≤ e^(k-oddCount k (a+d*i))*o^oddCount k (a+d*i) := by
    let q := oddCount k (a+d*i)
    change _ ≤ e^(k-q)*o^q
    have qk : q ≤ k := weighted_count_le k (a+d*i)
    have bq : b ≤ q := lower i hi
    calc
      _ = (e^(k-q)*o^b)*e^(q-b) := by
        rw [show k-b = k-q+(q-b) by omega,pow_add]; ac_rfl
      _ ≤ (e^(k-q)*o^b)*o^(q-b) := by
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left eo _)
      _ = _ := by rw [mul_assoc,← pow_add,Nat.add_sub_cancel' bq]
  calc
    _ = ∑ _i ∈ S, e^(k-b)*o^b := by simp
    _ ≤ ∑ i ∈ S, e^(k-oddCount k (a+d*i))*o^oddCount k (a+d*i) := sum_le_sum one
    _ ≤ ∑ i ∈ range (2^k), e^(k-oddCount k (a+d*i))*o^oddCount k (a+d*i) :=
      sum_le_sum_of_subset_of_nonneg inside (fun _ _ _ ↦ Nat.zero_le _)
    _ = _ := progression_weighted_moment k a d e o od

/-- 任意偏移与奇步长的等差数列上，奇数轮计数矩不变。 -/
theorem progression_moment (k a d : ℕ) (od : d%2=1) :
    ∑ i ∈ range (2^k), 2^oddCount k (a+d*i) = 3^k := by
  simpa using progression_weighted_moment k a d 1 2 od
#print axioms progression_moment

theorem moment (k : ℕ) : ∑ x ∈ range (2^k), 2^oddCount k x = 3^k := by
  simpa using progression_moment k 0 1 (by decide)

private theorem top (k x : ℕ) : 2^k*TcIter k x ≤ 3^oddCount k x*(x+2^k) := by
  induction k with
  | zero => simp [TcIter,oddCount]
  | succ k ih =>
    rw [pow_succ,TcIter_succ,oddCount_succ]
    unfold Tc
    split
    · simp only [add_zero]
      nlinarith only [ih, Nat.mul_le_mul_left (2^k) (show 2*(TcIter k x/2) ≤ TcIter k x by omega),
        Nat.zero_le (3^oddCount k x*2^k)]
    · rw [pow_succ]
      nlinarith only [ih,Nat.zero_le (2^k),Nat.mul_le_mul_left (2^k) (show 2*((3*TcIter k x+1)/2) ≤ 3*TcIter k x+1 by omega),
        Nat.mul_le_mul_right (2^k) (Nat.succ_le_of_lt (by positivity) : 1 ≤ 3^oddCount k x)]

private theorem progression_tail (a d k b : ℕ) (od : d%2=1) (S : Finset ℕ)
    (small : ∀ i ∈ S, i < 2^k) (lb : ∀ i ∈ S, b ≤ oddCount k (a+d*i)) :
    S.card * 2^b ≤ 3^k := by
  calc
    _ = ∑ _i ∈ S, 2^b := by simp
    _ ≤ ∑ i ∈ S, 2^oddCount k (a+d*i) := sum_le_sum fun i h => Nat.pow_le_pow_right (by decide) (lb i h)
    _ ≤ ∑ i ∈ range (2^k), 2^oddCount k (a+d*i) :=
      sum_le_sum_of_subset_of_nonneg (fun i h => mem_range.mpr (small i h)) (fun _ _ _ => Nat.zero_le _)
    _ = 3^k := progression_moment _ _ _ od


private theorem few_large (k b : ℕ) :
    #( (range (2^k)).filter fun x => b ≤ oddCount k x) * 2^b ≤ 3^k := by
  apply progression_tail 0 1 k b (by decide)
  · intro i hi;exact mem_range.mp (mem_filter.mp hi).1
  intro i hi;simpa using (mem_filter.mp hi).2

/-- 任意有限时间集 S；轨道值不重复。将奇数轮少的部分按轮数与终点编码。 -/
theorem window (S : Finset ℕ) (n k b : ℕ) (inj : Function.Injective (fun t => citer t n))
    (small : ∀ t ∈ S, citer t n < 2^k) :
    S.card ≤ 3^k / 2^b + b*(2*3^b) := by
  let P (t : ℕ) := b ≤ oddCount k (citer t n)
  have large : (S.filter P).card ≤ 3^k / 2^b := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    refine le_trans (Nat.mul_le_mul_right _ ?_) (few_large k b)
    apply card_le_card_of_injOn (fun t => citer t n)
    · intro i hi
      obtain ⟨m,h⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (small i m),h⟩
    · exact inj.injOn
  have few : (S.filter fun i => ¬ P i).card ≤ b*(2*3^b) := by
    refine le_trans (b:=((range b) ×ˢ (range (2*3^b))).card) ?_ (by simp)
    apply card_le_card_of_injOn (fun i => (oddCount k (citer i n),TcIter k (citer i n)))
    · intro i hi
      obtain ⟨m,h⟩ := mem_filter.mp hi
      have lt := lt_of_not_ge h
      refine mem_product.mpr ⟨mem_range.mpr lt,mem_range.mpr ?_⟩
      have v := (top k (citer i n)).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) lt.le))
      apply Nat.lt_of_mul_lt_mul_left
      exact lt_of_le_of_lt v (by
        rw [show 2^k*(2*3^b) = 3^b*(2^k+2^k) by ring]
        exact Nat.mul_lt_mul_of_pos_left (by have := small i m; omega) (by positivity))
    · intro i _ j _ eq
      obtain ⟨u,v⟩ := Prod.mk.inj eq
      rw [TcIter_eq_citer,TcIter_eq_citer,u,citer_add,citer_add] at v
      exact Nat.add_left_cancel (inj v)
  have sum := card_filter_add_card_filter_not (s:=S) P
  omega
#print axioms window

private theorem block (S : Finset ℕ) (n j : ℕ) (inj : Function.Injective (fun t => citer t n))
    (small : ∀ t ∈ S, citer t n < 2^(180*j)) :
    S.card * 2^j ≤ 221 * 2^(180*j) := by
  have w := window S n (180*j) (110*j) inj small
  have a : 3^(180*j)/2^(110*j)*2^j ≤ 2^(180*j) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(110*j))
    rw [← mul_assoc]
    apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_div_le _ _))
    rw [pow_mul,pow_mul,pow_mul,← mul_pow,← mul_pow]
    exact Nat.pow_le_pow_left (by decide +kernel) j
  have b : 110*j*(2*3^(110*j))*2^j ≤ 220*2^(180*j) := by
    have q : j ≤ 2^j := (Nat.lt_two_pow_self).le
    have v : 2^j*3^(110*j)*2^j ≤ 2^(180*j) := by
      rw [pow_mul,pow_mul,← mul_pow,← mul_pow]
      exact Nat.pow_le_pow_left (by decide +kernel) j
    nlinarith only [v,Nat.mul_le_mul_right (3^(110*j)*2^j) q]
  exact (Nat.mul_le_mul_right _ w).trans (by rw [add_mul]; omega)

private theorem layer (S : Finset ℕ) (n j : ℕ) (inj : Function.Injective (fun t => citer t n))
    (low : ∀ t ∈ S, 2^(180*j) ≤ citer t n) (high : ∀ t ∈ S, citer t n < 2^(180*(j+1))) :
    ∑ t ∈ S, (citer t n : ℝ)⁻¹ ≤ (221 * 2^180 : ℝ) * (1/2:ℝ)^j := by
  have w := block S n (j+1) inj high
  have v : (S.card:ℝ) * 2^(j+1) ≤ 221*2^(180*(j+1)) := by exact_mod_cast w
  calc
    _ ≤ ∑ _t ∈ S, ((2:ℝ)^(180*j))⁻¹ := by
      apply sum_le_sum
      intro t h
      exact (inv_le_inv₀ (by exact_mod_cast (Nat.lt_of_lt_of_le (by positivity) (low t h))) (by positivity)).mpr (by exact_mod_cast low t h)
    _ = S.card / (2:ℝ)^(180*j) := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      rw [one_div,inv_pow,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
      rw [mul_add,mul_one,pow_succ 2 j,pow_add 2 (180*j)] at v
      nlinarith only [v,show (0:ℝ) ≤ S.card*2^j by positivity]

private theorem mass (S : Finset ℕ) (n j : ℕ) (inj : Function.Injective (fun t => citer t n))
    (high : ∀ t ∈ S, citer t n < 2^(180*j)) :
    ∑ t ∈ S, (citer t n : ℝ)⁻¹ ≤ (221 * 2^180 : ℝ) * ∑ i ∈ range j, (1/2:ℝ)^i := by
  induction j generalizing S with
  | zero =>
    have z : ∀ i ∈ S, citer i n = 0 := fun i m => by have := high i m; simp at this; exact this
    rw [sum_eq_zero (fun i m => by rw [z i m]; simp)]
    simp
  | succ j ih =>
    let P (i : ℕ) := citer i n < 2^(180*j)
    have a := ih (S.filter P) (fun i m => (mem_filter.mp m).2)
    have b := layer (S.filter fun i => ¬ P i) n j inj
      (fun i m => Nat.le_of_not_gt (mem_filter.mp m).2) (fun i m => high i (mem_filter.mp m).1)
    rw [sum_range_succ,mul_add,← sum_filter_add_sum_filter_not S P]
    exact add_le_add a b

theorem reciprocal_bound (n : ℕ) (inj : Function.Injective (fun t => citer t n)) (N : ℕ) :
    ∑ t ∈ range N, (citer t n : ℝ)⁻¹ ≤ 221*2^181 := by
  let j := (range N).sup (fun i => citer i n)
  have b := mass (range N) n j inj (fun i m => by
    have lo : citer i n ≤ j := le_sup (f:=fun i => citer i n) m
    exact lo.trans_lt (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega))))
  have g : ∑ i ∈ range j, (1/2:ℝ)^i ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
    norm_num
    linarith [show (0:ℝ) ≤ (1/2:ℝ)^j by positivity]
  exact b.trans (by nlinarith only [g])

theorem reciprocal_summable (n : ℕ) (inj : Function.Injective (fun t => citer t n)) :
    Summable (fun t => (citer t n : ℝ)⁻¹) :=
  summable_of_sum_range_le (fun _ => by positivity) (reciprocal_bound n inj)
#print axioms reciprocal_summable

private theorem compare (p n : ℕ) (pos : 0 < n) :
    (2:ℝ)^countEven p n * citer p n ≤ 3^countOdd p n * n *
      Real.exp (∑ i ∈ range p, (citer i n:ℝ)⁻¹) := by
  induction p generalizing n with
  | zero => simp [countEven,countOdd,citer]
  | succ p ih =>
    have cp : 0 < collatz n := by unfold collatz;split <;> omega
    have h := ih (collatz n) cp
    have eq (t : ℕ) : citer (t+1) n = citer t (collatz n) := citer_comm t n
    rw [eq,countEven,countOdd,sum_range_succ']
    simp_rw [eq]
    rw [citer,Real.exp_add]
    by_cases e : n%2=0
    · simp only [e,ite_true,zero_add,pow_add,pow_one]
      have ne : (2:ℝ)*collatz n = n := by exact_mod_cast (show 2*collatz n=n by rw [collatz_even e];omega)
      have v := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)
      have z := Real.one_le_exp (by positivity : (0:ℝ) ≤ (n:ℝ)⁻¹)
      rw [← mul_assoc (3^countOdd p (collatz n) * (n:ℝ))]
      apply le_trans _ (le_mul_of_one_le_right (by positivity) z)
      nlinarith only [v,congrArg (fun x : ℝ => 3^countOdd p (collatz n)*x*Real.exp (∑ i ∈ range p, (citer i (collatz n):ℝ)⁻¹)) ne]
    · simp only [e,ite_false,zero_add,pow_add,pow_one]
      have up : (collatz n:ℝ) ≤ 3*n*Real.exp (n:ℝ)⁻¹ := by
        rw [collatz_odd (by omega : n%2=1)]
        push_cast
        have v := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (n:ℝ)⁻¹) (by positivity : (0:ℝ) ≤ n)
        have nz : (n:ℝ) ≠ 0 := by positivity
        rw [mul_add,mul_inv_cancel₀ nz] at v
        linarith
      refine h.trans ?_
      have v := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left up
        (by positivity : (0:ℝ) ≤ 3^countOdd p (collatz n)))
        (by positivity : (0:ℝ) ≤ Real.exp (∑ i ∈ range p, (citer i (collatz n):ℝ)⁻¹))
      convert v using 1; ring

open Filter

/-- 无重复的标准轨道，充分靠后的任意窗口均可用同一个倍数误差界。 -/
theorem tail_window_compare {x : ℕ} (pos : 0 < x)
    (inj : Function.Injective (fun t ↦ citer t x)) {ε : ℝ} (eps : 0 < ε) :
    ∃ N, ∀ i ≥ N, ∀ p : ℕ,
      (2 : ℝ) ^ countEven p (citer i x) * citer (p+i) x ≤
        3 ^ countOdd p (citer i x) * citer i x * Real.exp ε := by
  let f := fun t ↦ (citer t x : ℝ)⁻¹
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_sum_nat_add f).eventually (gt_mem_nhds eps))
  refine ⟨N, fun i hi p ↦ ?_⟩
  have summable : Summable (fun k ↦ f (k+i)) :=
    (reciprocal_summable x inj).comp_injective (i := fun k ↦ k+i)
      (fun a b h ↦ Nat.add_right_cancel h)
  have hs : (∑ k ∈ range p, (citer k (citer i x) : ℝ)⁻¹) < ε := by
    simp only [citer_add]
    exact (summable.sum_le_tsum (range p) (fun _ _ ↦ by positivity)).trans_lt (hN i hi)
  rw [← citer_add]
  exact (compare p (citer i x) (CycleMinimal.citer_pos x pos i)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs.le) (by positivity))
/-- 若没有重复，净倍率最终超过每个固定上限，不只是在某些时刻超过。 -/
theorem escape (n : ℕ) (pos : 0 < n) (inj : Function.Injective fun t => citer t n) (C : ℕ) :
    ∃ N : ℕ, ∀ p ≥ N, C*2^countEven p n < 3^countOdd p n := by
  have lim := inj.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at lim
  obtain ⟨B,gt⟩ := exists_nat_gt ((C:ℝ)*n*Real.exp (221*2^181))
  obtain ⟨N,hi⟩ := eventually_atTop.mp (tendsto_atTop.mp lim B)
  refine ⟨N,?_⟩
  intro p le
  by_contra! low
  have a : (3:ℝ)^countOdd p n ≤ C*2^countEven p n := by exact_mod_cast low
  have b := Real.exp_le_exp.mpr (reciprocal_bound n inj p)
  have h := (compare p n pos).trans (mul_le_mul (mul_le_mul_of_nonneg_right a (by positivity)) b
    (by positivity) (by positivity))
  have v : (citer p n:ℝ) ≤ C*n*Real.exp (221*2^181) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^countEven p n)
    convert h using 1; ring
  exact gt.not_ge (le_trans (by exact_mod_cast hi p le) v)
#print axioms escape

/-- 有界当且仅当净倍率无穷多次回到一个固定上限之下。 -/
theorem bounded_iff_returns {n : ℕ} (pos : 0 < n) :
    (∃ C, ∀ t, citer t n ≤ C) ↔
    ∃ C : ℕ, ∀ N : ℕ, ∃ p ≥ N, 3^countOdd p n ≤ C*2^countEven p n := by
  constructor
  · rintro ⟨C,h⟩
    exact ⟨C,fun N => ⟨N,le_rfl,PeriodBridge.quiet_of_bounded pos h N⟩⟩
  rintro ⟨C,h⟩
  apply PeriodBridge.bounded_of_repeat
  intro inj
  obtain ⟨N,v⟩ := escape n pos inj C
  obtain ⟨p,le,low⟩ := h N
  exact low.not_gt (v p le)
#print axioms bounded_iff_returns

/-- 两个独立目标：正周期点到 1，尾部代表的净倍率无穷多次回落。
    不要求 0 的轨道到 1；不要求原轨道正向遇到约瑟夫尾部。 -/
theorem collatz_iff_two (L : ℕ) :
    (∀ n : ℕ, 0 < n → ∃ t, citer t n = 1) ↔
    (∀ m d : ℕ, 0 < m → 0 < d → citer d m = m → ∃ k, citer k m = 1) ∧
    (∀ y : ℕ, L ≤ y → y%4=1 → 999*y ≤ 1000*JosephusStep.J 3 y →
      ∃ C : ℕ, ∀ N : ℕ, ∃ p ≥ N, 3^countOdd p y ≤ C*2^countEven p y) := by
  constructor
  · intro all
    refine ⟨fun m _ pos _ _ => all m pos,?_⟩
    intro y _ odd _
    apply (bounded_iff_returns (n:=y) (by omega)).mp
    obtain ⟨i,h⟩ := all y (by omega)
    apply PeriodBridge.bounded_of_repeat
    intro inj
    have eq : citer (i+3) y = citer i y := by
      rw [Nat.add_comm,← citer_add,h]; decide
    exact (by omega : i+3 ≠ i) (inj eq)
  · rintro ⟨cycles,returns⟩
    apply (TailBridge.collatz_iff_tail L).mpr
    intro y large odd near
    have pos : 0 < y := by omega
    obtain ⟨C,h⟩ := (bounded_iff_returns pos).mpr (returns y large odd near)
    obtain ⟨i,d,hd,back⟩ := CollatzBoundedOrbit.bounded_orbit_has_cycle y C h
    have hp : 0 < citer i y := by
      clear back
      induction i with
      | zero => exact pos
      | succ i ih => rw [citer]; unfold collatz; split <;> omega
    obtain ⟨k,hit⟩ := cycles _ d hp hd back
    exact ⟨k+i,by rw [← citer_add,hit]⟩
#print axioms collatz_iff_two

open PeriodBridge

private theorem tiny {α : ℝ} (irr : Irrational α) {ε : ℝ} (pos : 0 < ε) :
    ∃ h : ℕ, ∃ a : ℤ, 0 < (a:ℝ)-h*α ∧ (a:ℝ)-h*α < ε := by
  obtain ⟨N,hn⟩ := exists_nat_gt (1/ε)
  have npos : 0 < N := by exact_mod_cast (lt_trans (by positivity) hn : (0:ℝ) < N)
  obtain ⟨k,hk,_,est⟩ := Real.exists_nat_abs_mul_sub_round_le α npos
  let z := round ((k:ℝ)*α)
  have nz (j : ℕ) (hj : 0 < j) (b : ℤ) : (j:ℝ)*α ≠ b := by
    intro eq
    apply (irrational_iff_ne_rational _).mp irr b j (by omega)
    push_cast
    exact (eq_div_iff (by positivity)).mpr (by rw [mul_comm,eq])
  have bound : |(k:ℝ)*α-z| < ε := by
    apply lt_of_le_of_lt est
    rw [div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ pos).mp hn]
  rcases lt_or_gt_of_ne (nz k hk z) with small|large
  · exact ⟨k,z,by linarith,by linarith [(abs_lt.mp bound).1]⟩
  let d := (k:ℝ)*α-z
  have dp : 0 < d := sub_pos.mpr large
  have dl : d < ε := (abs_lt.mp bound).2
  let m := ⌊1/d⌋₊
  have lo : (m:ℝ)*d ≤ 1 := (le_div_iff₀ dp).mp (Nat.floor_le (by positivity))
  have hi : 1 < ((m:ℝ)+1)*d := (div_lt_iff₀ dp).mp (Nat.lt_floor_add_one _)
  have neq : (m:ℝ)*d ≠ 1 := by
    intro eq
    have mp : 0 < m := by by_contra! h; rw [show m=0 by omega] at eq; norm_num at eq
    apply nz (m*k) (by positivity) (m*z+1)
    push_cast
    unfold d at eq
    nlinarith only [eq]
  refine ⟨m*k,m*z+1,?_,?_⟩ <;> push_cast
  · have := lt_of_le_of_ne lo neq
    unfold d at this
    nlinarith only [this]
  · unfold d at hi dl
    nlinarith only [hi,dl]

private theorem tune (Q : ℕ) (pos : 0 < Q) :
    ∃ s h : ℕ, (Q+3)*3^h ≤ Q*2^(s+h) ∧ Q*2^(s+h) ≤ (Q+4)*3^h := by
  have qp : (0:ℝ) < Q := by positivity
  have lg := Real.log_pos (by norm_num : (1:ℝ)<2)
  let A := Real.log (((Q:ℝ)+3)/Q) / Real.log 2
  let B := Real.log (((Q:ℝ)+4)/Q) / Real.log 2
  have ap : 0 < A := div_pos (Real.log_pos (by rw [lt_div_iff₀ qp]; linarith)) lg
  have ab : A < B := (div_lt_div_iff_of_pos_right lg).mpr (Real.log_lt_log (by positivity)
    ((div_lt_div_iff_of_pos_right qp).mpr (by linarith)))
  obtain ⟨h,z,dpos,ds⟩ := tiny ratio_irrational (sub_pos.mpr ab)
  let d := (z:ℝ)-h*ratio
  let k := ⌊A/d⌋₊+1
  have dp : 0 < d := dpos
  have low : A < (k:ℝ)*d := by
    rw [← div_lt_iff₀ dp]; unfold k; push_cast; exact Nat.lt_floor_add_one _
  have high : (k:ℝ)*d < B := by
    have ub := (le_div_iff₀ dp).mp (Nat.floor_le (by positivity : 0 ≤ A/d))
    unfold k; push_cast
    change d < B-A at ds
    linarith
  have rr : 1 < ratio := by
    unfold ratio
    rw [lt_div_iff₀ lg,one_mul]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hz : (h:ℤ) ≤ z := by
    have v : (h:ℝ) < z := by nlinarith [show 0 ≤ (h:ℝ) by positivity]
    exact_mod_cast v.le
  let s := k*(z.toNat-h)
  have eq : (k:ℝ)*d*Real.log 2 = Real.log ((2:ℝ)^(s+k*h)/3^(k*h)) := by
    rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have e : s + k*h = k*z.toNat := by unfold s;rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
    rw [e]
    push_cast
    rw [show (z.toNat:ℝ) = z by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ z)]
    unfold d ratio
    field_simp
  unfold A at low
  unfold B at high
  rw [div_lt_iff₀ lg,eq,Real.log_lt_log_iff (by positivity) (by positivity),div_lt_div_iff₀ qp (by positivity),mul_comm _ (Q:ℝ)] at low
  rw [lt_div_iff₀ lg,eq,Real.log_lt_log_iff (by positivity) (by positivity),div_lt_div_iff₀ (by positivity) qp,mul_comm _ (Q:ℝ)] at high
  exact ⟨s,k*h,by exact_mod_cast low.le,by exact_mod_cast high.le⟩

/-! ## 加速路径与原轨道尾部命中 -/

open OW MixedGap JosephusStep

-- 每次取恰好 s 次单独折半。奇数轮长度由起点决定。

private theorem blocks (s x : ℕ) : ∃ o y, Walk x o s y := by
  induction s generalizing x with
  | zero => exact ⟨0,x,.done x⟩
  | succ s ih =>
    obtain ⟨k,m,odd,e⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : x+1 ≠ 0)
    induction k generalizing x m with
    | zero =>
      simp at e
      obtain ⟨o,y,w⟩ := ih (x/2)
      obtain ⟨z,hz⟩ := odd
      exact ⟨o,y,.even (by omega) w⟩
    | succ k step =>
      rw [pow_succ,mul_assoc] at e
      rw [mul_comm 2 m,← mul_assoc] at e
      have h : (3*x+1)/2+1 = 2^k*(3*m) := by
        rw [mul_left_comm]
        omega
      obtain ⟨o,y,w⟩ := step _ _ (Odd.mul (by decide : Odd 3) odd) h
      exact ⟨o+1,y,.odd (by omega) w⟩

private theorem walk_bounds {x o s y : ℕ} (w : Walk x o s y) :
    3^o*x ≤ 2^(o+s)*y ∧ 2^(o+s)*(y+1) ≤ 3^o*(x+2^s) := by
  induction w with
  | done => simp
  | @odd x o s y odd w ih =>
    rw [show o+1+s=o+s+1 by omega,pow_succ,pow_succ]
    have h := Nat.mul_le_mul_left (3^o) (by omega : 3*x ≤ 2*((3*x+1)/2))
    have g := Nat.mul_le_mul_left (3^o) (show 2*((3*x+1)/2+2^s) ≤ 3*(x+2^s) by have := Nat.pow_pos (by decide : 0<2) (n:=s); omega)
    constructor <;> nlinarith only [ih.1,ih.2,h,g]
  | @even x o s y even w ih =>
    rw [← add_assoc,pow_succ,pow_succ]
    have e := congrArg (fun a => 3^o*a) (show x=2*(x/2) by omega)
    constructor <;> nlinarith only [ih.1,ih.2,e]

private theorem move_phase {x o s y i j h : ℕ} (w : Walk x o s y) (idx : i+o=j+h) :
    2^(s+h)*D 3 i*y ≤ 3^h*(D 3 j+1)*(x+2^s) ∧
    3^h*D 3 j*x ≤ 2^(s+h)*(D 3 i+1)*y := by
  obtain ⟨a,b⟩ := walk_bounds w
  have stretch (k r : ℕ) : 3^r * D 3 k ≤ 2^r * D 3 (k+r) ∧
      2^r*D 3 (k+r) ≤ 3^r*(D 3 k+1) := by
    have e := D_three_recover k r
    have l := (Nat.le_div_iff_mul_le (by positivity : 0<3^r)).mp e.ge
    have u := (Nat.div_lt_iff_lt_mul (by positivity : 0<3^r)).mp (Nat.lt_succ_of_le e.le)
    constructor <;> nlinarith only [l,u]
  obtain ⟨c,d⟩ := stretch i o
  obtain ⟨e,f⟩ := stretch j h
  rw [idx] at c d
  have g : 3^o*D 3 i * 2^h ≤ 2^o * (3^h*(D 3 j+1)) := by
    nlinarith only [Nat.mul_le_mul_right (2^h) c,Nat.mul_le_mul_left (2^o) f]
  have r : 3^h*D 3 j * 2^o ≤ 2^h * (3^o*(D 3 i+1)) := by
    nlinarith only [Nat.mul_le_mul_right (2^o) e,Nat.mul_le_mul_left (2^h) d]
  rw [pow_add] at a b ⊢
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^o*3^o)
    have v := Nat.mul_le_mul g (le_trans (Nat.mul_le_mul_left _ (Nat.le_succ y)) b)
    convert v using 1 <;> ring
  · apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^o*3^o)
    convert Nat.mul_le_mul r a using 1 <;> ring

private theorem rotate {r : ℕ} (rp : 0 < r) {x o s y i j h : ℕ} (w : Walk x o s y) (idx : i+o=j+h)
    (low : (10*r+3)*3^h ≤ (10*r)*2^(s+h)) (high : (10*r)*2^(s+h) ≤ (10*r+4)*3^h)
    (big : (100*r)*2^s ≤ x) (byy : (100*r) ≤ y) (lo : x ≤ D 3 i) (hi : D 3 i ≤ 2*x) :
    ((10*r)*D 3 i + x)*y ≤ (10*r)*D 3 j*x ∧ r*D 3 j ≤ (2*r+1)*y := by
  obtain ⟨a,b⟩ := move_phase w idx
  have u : (10*r)*D 3 j*x ≤ (10*r+4)*(D 3 i+1)*y := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3^h)
    nlinarith only [b, Nat.mul_le_mul_right ((D 3 i+1)*y) high]
  have l : (10*r+3)*D 3 i*y ≤ (10*r)*(D 3 j+1)*(x+2^s) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3^h)
    nlinarith only [a, Nat.mul_le_mul_right (D 3 i*y) low]
  have xt : 100*r ≤ x := (Nat.le_mul_of_pos_right _ (by positivity : 0<2^s)).trans big
  have xp : 0 < x := by omega
  have eq : r*D 3 j ≤ (2*r+1)*y := by
    apply Nat.le_of_mul_le_mul_right _ xp
    nlinarith only [u,Nat.mul_le_mul_right y xt,Nat.mul_le_mul_right ((10*r+4)*y) hi,Nat.mul_le_mul_right y rp]
  refine ⟨?_,eq⟩
  have v : (10*r)*(D 3 j+1)*2^s ≤ x*y := by
    nlinarith only [Nat.mul_le_mul_right (10*2^s) eq,Nat.mul_le_mul_right y big,Nat.mul_le_mul_right (2^s) byy,Nat.mul_le_mul_left (2^s*y) rp,Nat.mul_le_mul_left (2^s*r) byy]
  nlinarith only [l,v,Nat.mul_le_mul_right y lo,Nat.mul_le_mul_left x byy]

private theorem cross {r : ℕ} (rp : 0 < r) {s h : ℕ} (low : (10*r+3)*3^h ≤ (10*r)*2^(s+h))
    (high : (10*r)*2^(s+h) ≤ (10*r+4)*3^h) (n x i : ℕ)
    (floor : ∀ t, (100*r)*2^s ≤ citer t x) (index : n*h+h ≤ i)
    (lo : ((20*r)-n)*x ≤ (10*r)*D 3 i) (base : x ≤ D 3 i) (hi : D 3 i ≤ 2*x) :
    ∃ t, (r-1)*citer t x ≤ r*J 3 (citer t x) := by
  induction n using Nat.strong_induction_on generalizing x i with
  | _ n ih =>
    obtain ⟨o,y,w⟩ := blocks s x
    let j := i+o-h
    have idx : i+o=j+h := by unfold j; omega
    have big : (100*r)*2^s ≤ x := floor 0
    have fy : ∀ t, (100*r)*2^s ≤ citer t y := fun t => by rw [← w.standard.1,citer_add]; exact floor _
    have byy : (100*r) ≤ y := by
      have v : (100*r)*2^s ≤ y := fy 0
      exact (Nat.le_mul_of_pos_right _ (by positivity : 0<2^s)).trans v
    obtain ⟨a,b⟩ := rotate rp w idx low high big byy base hi
    by_cases pos : 2*y < D 3 j
    · have le : dfind 3 (2*y) ≤ j := by
        by_contra! lt
        have := dfind_min 3 _ _ lt
        omega
      have v := D_mono_iter 3 (by decide) (dfind 3 (2*y)) (j-dfind 3 (2*y))
      rw [Nat.add_sub_of_le le] at v
      refine ⟨2*o+s,?_⟩
      rw [w.standard.1,J_ow 3 (by decide) _ (by omega)]
      change (r-1)*y ≤ r*(3*y - D 3 (dfind 3 (2*y)))
      have ge : D 3 (dfind 3 (2*y)) ≤ 3*y := D_dfind_le_qmul 3 y (by decide) (by omega)
      have a' := Nat.mul_le_mul_left r v
      rw [Nat.sub_mul,Nat.mul_sub,Nat.one_mul]
      have v' := a'.trans b
      rw [show (2*r+1)*y = 2*(r*y)+y by ring] at v'
      rw [show r*(3*y)=3*(r*y) by ring]
      omega
    · have xp : 0 < x := lt_of_lt_of_le (by positivity) big
      have q : (((20*r)-n)+1)*y ≤ (10*r)*D 3 j := by
        apply Nat.le_of_mul_le_mul_right _ xp
        nlinarith only [a,Nat.mul_le_mul_right y lo]
      have nz : 0 < n := by
        by_contra! z
        rw [show n=0 by omega,Nat.sub_zero] at q
        have : 0 < y := by omega
        have v := Nat.mul_le_mul_left (10*r) (by omega : D 3 j ≤ 2*y)
        nlinarith only [q,v,this]
      have rem : ((20*r)-(n-1))*y ≤ (10*r)*D 3 j := le_trans (Nat.mul_le_mul_right _ (by omega)) q
      have base' : y ≤ D 3 j := by
        apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (10*r)*x)
        nlinarith only [a,Nat.mul_le_mul_right y base]
      have next : (n-1)*h+h ≤ j := by
        rw [← Nat.succ_mul, show (n-1).succ = n by omega]
        omega
      obtain ⟨t,hit⟩ := ih (n-1) (by omega) y j fy next rem base' (by omega)
      exact ⟨t+(2*o+s),by rw [← citer_add,w.standard.1];exact hit⟩

private theorem visit_aux {r : ℕ} (rp : 0 < r) {n s h : ℕ} (inj : Function.Injective fun t => citer t n)
    (low : (10*r+3)*3^h ≤ (10*r)*2^(s+h)) (high : (10*r)*2^(s+h) ≤ (10*r+4)*3^h)
    (N : ℕ) : ∃ p ≥ N, (r-1)*citer p n ≤ r*J 3 (citer p n) := by
  have lim := inj.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at lim
  obtain ⟨M,bound⟩ := eventually_atTop.mp (tendsto_atTop.mp lim ((100*r)*2^s+D 3 ((10*r)*h+h)))
  let t := N+M
  let x := citer t n
  have g : (100*r)*2^s+D 3 ((10*r)*h+h) ≤ x := bound t (by unfold t;omega)
  have floor : ∀ j, (100*r)*2^s ≤ citer j x := by
    intro j
    unfold x
    rw [citer_add]
    exact le_trans (Nat.le_add_right _ _) (bound _ (by unfold t;omega))
  have ix := dfind_spec 3 x (by decide)
  have ge : (10*r)*h+h ≤ dfind 3 x := by
    by_contra! lt
    have v := D_mono_iter 3 (by decide) (dfind 3 x) ((10*r)*h+h-dfind 3 x)
    rw [Nat.add_sub_of_le lt.le] at v
    omega
  have u : D 3 (dfind 3 x) ≤ 2*x := by
    generalize e : dfind 3 x = q
    cases q with
    | zero => simp [D];have : 0 < (100*r)*2^s := by positivity
              omega
    | succ q =>
      have v := dfind_min 3 x q (by omega)
      change (3*D 3 q+1)/2 ≤ 2*x
      omega
  obtain ⟨p,hit⟩ := cross rp low high (10*r) x _ floor ge (by rw [show 20*r-10*r=10*r by omega];exact Nat.mul_le_mul_left _ ix.le) ix.le u
  exact ⟨p+t,by unfold t;omega,by rw [← citer_add];exact hit⟩

/-- 无重复的正向轨道对每个正整数 r 都会反复命中最后 1/r 的区域。 -/
theorem direct_any {n : ℕ} (inj : Function.Injective fun t => citer t n) (r : ℕ) (rp : 0 < r) (N : ℕ) :
    ∃ p ≥ N, (r-1)*citer p n ≤ r*J 3 (citer p n) := by
  obtain ⟨s,h,a,b⟩ := tune (10*r) (by positivity)
  exact visit_aux rp inj a b N
#print axioms direct_any

/-- 有界与始终避开某个固定尾部区间等价。 -/
theorem bounded_iff_avoid {n : ℕ} (pos : 0 < n) :
    (∃ C, ∀ t, citer t n ≤ C) ↔
    ∃ r : ℕ, 0 < r ∧ ∀ p : ℕ, r*J 3 (citer p n) < (r-1)*citer p n := by
  constructor
  · rintro ⟨C,cap⟩
    refine ⟨C+1,by omega,?_⟩
    intro p
    have hp : 0 < citer p n := by
      induction p with
      | zero => exact pos
      | succ p ih => rw [citer]; unfold collatz; split <;> omega
    have lt := JosephusStep.J_lt 3 _ hp
    rw [Nat.add_sub_cancel]
    nlinarith only [Nat.mul_le_mul_left C (Nat.succ_le_of_lt lt),cap p,lt]
  · rintro ⟨r,rp,avoid⟩
    apply PeriodBridge.bounded_of_repeat
    intro inj
    obtain ⟨p,_,hit⟩ := direct_any inj r rp 0
    exact (avoid p).not_ge hit
#print axioms bounded_iff_avoid

theorem direct_tail {n : ℕ} (inj : Function.Injective fun t => citer t n) (N : ℕ) :
    ∃ p ≥ N, 999*citer p n ≤ 1000*J 3 (citer p n) :=
  direct_any inj 1000 (by decide) N
#print axioms direct_tail

/-- 对每个下限都能找到一个尾部命中，它严格小于其后所有尾部命中。 -/
theorem tail_minimum {n : ℕ} (inj : Function.Injective fun t => citer t n) (L : ℕ) :
    ∃ p, L ≤ citer p n ∧ 999*citer p n ≤ 1000*J 3 (citer p n) ∧
      ∀ d, 0 < d → 999*citer d (citer p n) ≤ 1000*J 3 (citer d (citer p n)) →
        citer p n < citer d (citer p n) := by
  classical
  have lim := inj.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at lim
  obtain ⟨M,bound⟩ := eventually_atTop.mp (tendsto_atTop.mp lim L)
  have ex : ∃ x, ∃ p ≥ M, citer p n = x ∧ 999*x ≤ 1000*J 3 x := by
    obtain ⟨p,le,h⟩ := direct_tail inj M
    exact ⟨_,p,le,rfl,h⟩
  obtain ⟨p,le,eq,h⟩ := Nat.find_spec ex
  refine ⟨p,bound _ le,eq.symm ▸ h,?_⟩
  intro d pos hit
  rw [citer_add] at hit ⊢
  have v := Nat.find_min' ex ⟨d+p,by omega,rfl,hit⟩
  exact lt_of_le_of_ne (eq.le.trans v) (fun e => (by omega : p ≠ d+p) (inj e))
#print axioms tail_minimum


/-- 只约束无限次命中的轨道。有限命中不要求回落（例如 4045）。 -/
def Tail (x : ℕ) : Prop := 999*x ≤ 1000*J 3 x

theorem bounded_of_tail_return (L : ℕ) :
    (∀ x : ℕ, L ≤ x → Tail x → (∀ N, ∃ t ≥ N, Tail (citer t x)) →
      ∃ d > 0, Tail (citer d x) ∧ citer d x ≤ x) →
    ∀ n : ℕ, ∃ C, ∀ t, citer t n ≤ C := by
    intro step n
    apply PeriodBridge.bounded_of_repeat
    intro inj
    obtain ⟨p,le,win,strict⟩ := tail_minimum inj L
    have many : ∀ N, ∃ t ≥ N, Tail (citer t (citer p n)) := by
      intro N
      obtain ⟨q,hq,hit⟩ := direct_tail inj (p+N)
      refine ⟨q-p,by omega,?_⟩
      rw [citer_add,Nat.sub_add_cancel (by omega : p ≤ q)]
      exact hit
    obtain ⟨d,pos,hit,small⟩ := step _ le win many
    exact small.not_gt (strict d pos hit)
#print axioms bounded_of_tail_return

/-- 全域收敛等价于正周期点到 1 且各正轨道最终不再接近队尾。 -/
theorem collatz_iff_finite_and_cycles :
    (∀ n : ℕ, 0 < n → ∃ t, citer t n = 1) ↔
    (∀ m d : ℕ, 0 < m → 0 < d → citer d m = m → ∃ k, citer k m = 1) ∧
    (∀ n : ℕ, 0 < n → ∃ N, ∀ t ≥ N, ¬ Tail (citer t n)) := by
  constructor
  · intro all
    refine ⟨fun m _ pos _ _ => all m pos,?_⟩
    intro n pos
    obtain ⟨i,hit⟩ := all n pos
    refine ⟨i,?_⟩
    intro t le
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.add_comm,← citer_add,hit]
    have tri : ∀ k, citer k 1 = 1 ∨ citer k 1 = 4 ∨ citer k 1 = 2 := by
      intro k
      induction k with
      | zero => exact Or.inl rfl
      | succ k ih => rw [citer];rcases ih with a|a|a <;> rw [a] <;> decide
    unfold Tail
    rcases tri d with e|e|e <;> rw [e] <;> decide
  · rintro ⟨cycles,few⟩
    apply (collatz_iff_two 0).mpr
    refine ⟨cycles,?_⟩
    intro y _ odd _
    apply (bounded_iff_returns (n:=y) (by omega)).mp
    apply PeriodBridge.bounded_of_repeat
    intro inj
    obtain ⟨N,v⟩ := few y (by omega)
    obtain ⟨p,le,h⟩ := direct_tail inj N
    exact v p le h
#print axioms collatz_iff_finite_and_cycles

/-! ## 赢家位置、队尾距离与重置间隔 -/

/-- 队尾距离用零表示最后一人。 -/
def miss (x : ℕ) := x-1-J 3 x

private theorem next_index (x i : ℕ) (lo : D 3 i ≤ 2*x) (hi : 2*x < D 3 (i+1)) :
    dfind 3 (2*x) = i+1 := by
  have v := dfind_spec 3 (2*x) (by decide)
  by_cases h : dfind 3 (2*x) ≤ i
  · have e := D_mono_iter 3 (by decide) (dfind 3 (2*x)) (i-dfind 3 (2*x))
    rw [Nat.add_sub_of_le h] at e
    omega
  by_contra! ne
  have := dfind_min 3 (2*x) (i+1) (by omega)
  omega

theorem miss_eq {x : ℕ} (pos : 0 < x) : D 3 (dfind 3 (2*x)) = 2*x+1+miss x := by
  have a := dfind_spec 3 (2*x) (by decide)
  have b : D 3 (dfind 3 (2*x)) ≤ 3*x := D_dfind_le_qmul 3 x (by decide) pos
  unfold miss
  rw [J_ow 3 (by decide) x pos]
  change D 3 (dfind 3 (2*x)) = 2*x+1+(x-1-(3*x-D 3 (dfind 3 (2*x))))
  omega
private theorem odd_index {x : ℕ} (odd : x%2=1) :
    dfind 3 (2*((3*x+1)/2)) = dfind 3 (2*x)+1 := by
  have pos : 0 < x := by omega
  have h := miss_eq pos
  have u : D 3 (dfind 3 (2*x)) ≤ 3*x := D_dfind_le_qmul 3 x (by decide) pos
  have d : D 3 (dfind 3 (2*x)+1) = (3*D 3 (dfind 3 (2*x))+1)/2 := rfl
  exact next_index _ _ (by omega) (by omega)


/-- 从奇数做一整轮，队尾距离按 floor(3d/2) 更新。 -/
theorem miss_odd {x : ℕ} (odd : x%2=1) : miss ((3*x+1)/2) = 3*miss x/2 := by
  have pos : 0 < x := by omega
  have h := miss_eq pos
  have ix := odd_index odd
  have v := miss_eq (by omega : 0 < (3*x+1)/2)
  rw [ix] at v
  simp only [D] at v; omega
#print axioms miss_odd

/-- 单独折半有两个分支。用连续两次取整保留全部进位信息。 -/
theorem half_index (y : ℕ) (pos : 0 < y) :
    let a := (4*y+1+miss (2*y))*2/3
    let b := a*2/3
    dfind 3 (2*y) + (if b ≤ 2*y then 1 else 2) = dfind 3 (2*(2*y)) ∧
    miss y = (if b ≤ 2*y then a else b) - (2*y+1) := by
  have h := miss_eq (by omega : 0 < 2*y)
  have u : D 3 (dfind 3 (2*(2*y))) ≤ 3*(2*y) := D_dfind_le_qmul 3 _ (by decide) (by omega)
  generalize ek : dfind 3 (2*(2*y)) = k at h u ⊢
  have lower : 3 ≤ k := by
    by_contra! lt
    interval_cases k <;> norm_num [D] at h <;> omega
  obtain ⟨i,eq⟩ := Nat.exists_eq_add_of_le lower
  rw [add_comm] at eq
  rw [eq] at h u
  have p (j : ℕ) : D 3 (j+1)*2/3 = D 3 j := D_three_recover j 1
  have a := p (i+2)
  have b := p (i+1)
  have c := p i
  change D 3 (i+3)*2/3 = D 3 (i+2) at a
  change D 3 (i+2)*2/3 = D 3 (i+1) at b
  rw [show 2*(2*y) = 4*y by omega] at h
  have far : 2*y < D 3 (i+2) := by omega
  rw [h] at a
  have v := miss_eq pos
  dsimp only
  rw [a,b,eq]
  split
  · have ix := next_index y (i+1) (by omega) far
    rw [ix] at v ⊢
    change D 3 (i+2) = 2*y+1+miss y at v
    exact ⟨by omega,by omega⟩
  · have ix := next_index y i (by omega) (by omega)
    rw [ix] at v ⊢
    exact ⟨by omega,by omega⟩

theorem miss_half (y : ℕ) (pos : 0 < y) :
    let a := (4*y+1+miss (2*y))*2/3
    let b := a*2/3
    miss y = (if b ≤ 2*y then a else b) - (2*y+1) := by
  exact (half_index y pos).2
#print axioms miss_half

/-- 相对位置可以任意接近队尾，而绝对距离可以任意大。这里只构造人数，不断言在同一轨道上。 -/
theorem relative_not_exact (r B : ℕ) (rp : 0 < r) :
    ∃ n, B < n ∧ (r-1)*n ≤ r*J 3 n ∧ J 3 n + B < n := by
  let i := 10*r*(B+2)
  let d := D 3 (i+1)
  have v := D_ge_succ 3 (by decide) i
  have large : 10*r*(B+2) ≤ D 3 i := by unfold i at *;omega
  have lb : B+2 ≤ r*(B+2) := Nat.le_mul_of_pos_left _ rp
  have e : d = (3*D 3 i+1)/2 := rfl
  let n := (d-(B+1))/2
  have gap : 2*n+B+1 ≤ d ∧ d ≤ 2*n+B+2 := by unfold n; rw [mul_assoc] at large; omega
  rw [mul_assoc] at large
  have top : D 3 i ≤ 2*n := by omega
  have ix : dfind 3 (2*n) = i+1 := next_index n i top (by unfold d at *; omega)
  have hn : B < n := by omega
  refine ⟨n,hn,?_⟩
  rw [J_ow 3 (by decide) _ (by omega)]
  change (r-1)*n ≤ r*(3*n-D 3 (dfind 3 (2*n))) ∧ 3*n-D 3 (dfind 3 (2*n))+B<n
  rw [ix]
  change (r-1)*n ≤ r*(3*n-d) ∧ 3*n-d+B<n
  have u := Nat.mul_le_mul_left r gap.2
  rw [Nat.sub_mul,one_mul,Nat.mul_sub]
  rw [show r*(3*n)=3*(r*n) by ring]
  rw [show r*(2*n+B+2)=2*(r*n)+r*(B+2) by ring] at u
  omega
#print axioms relative_not_exact

/-- 以从末位起算的名次除以人数，无重复轨道上的新低纪录出现得任意晚。 -/
theorem record {n : ℕ} (pos : 0 < n) (inj : Function.Injective fun t => citer t n) (N : ℕ) :
    ∃ p > N, ∀ i < p, (miss (citer p n)+1)*citer i n < (miss (citer i n)+1)*citer p n := by
  classical
  have hp (i : ℕ) : 0 < citer i n := by
    induction i with
    | zero => exact pos
    | succ i h => rw [citer];unfold collatz;split <;> omega
  let r := (range (N+1)).sup (fun i => citer i n) + 1
  have rp : 0 < r := by unfold r;omega
  have ex : ∃ p, r*(miss (citer p n)+1) ≤ citer p n := by
    obtain ⟨p,_,h⟩ := direct_any inj r rp 0
    refine ⟨p,?_⟩
    have a := miss_eq (hp p)
    have b := J_ow 3 (by decide) _ (hp p)
    change J 3 (citer p n) = 3*citer p n-D 3 (dfind 3 (2*citer p n)) at b
    have cap : D 3 (dfind 3 (2*citer p n)) ≤ 3*citer p n := D_dfind_le_qmul 3 _ (by decide) (hp p)
    have eq : miss (citer p n)+1+J 3 (citer p n) = citer p n := by omega
    have v := congrArg (fun z => r*z) eq
    rw [mul_add] at v
    rw [Nat.sub_mul,one_mul] at h
    omega
  let p := Nat.find ex
  have h : r*(miss (citer p n)+1) ≤ citer p n := Nat.find_spec ex
  refine ⟨p,?_,?_⟩
  · by_contra! le
    have v := Finset.le_sup (s:=range (N+1)) (f:=fun i => citer i n) (Finset.mem_range.mpr (show p < N+1 by omega))
    have := (Nat.le_mul_of_pos_right r (by omega : 0 < miss (citer p n)+1)).trans h
    unfold r at this
    omega
  · intro i lt
    have v : citer i n < r*(miss (citer i n)+1) := Nat.lt_of_not_ge (Nat.find_min ex lt)
    nlinarith only [Nat.mul_lt_mul_of_pos_left v (by omega : 0 < miss (citer p n)+1),Nat.mul_le_mul_left (miss (citer i n)+1) h]
#print axioms record

/-- 把 2y 折半为 y；若逆推两次不再大于 2y，则用一次逆推值。 -/
def reset (y : ℕ) := ((4*y+1+miss (2*y))*2/3)*2/3 ≤ 2*y

private theorem pure_le {a b c : ℕ} (w : Walk a b 0 c) : a ≤ c := by
  generalize e : 0 = s at w
  induction w with
  | done => exact le_rfl
  | odd h _ ih => have := ih e; omega
  | even => omega

private theorem pure_far {x o z : ℕ} (w : Walk x o 0 z) (far : x+4 ≤ 3*miss x) :
    z+4 ≤ 3*miss z := by
  generalize e : 0 = s at w
  induction w with
  | done => exact far
  | odd h _ ih =>
    refine ih ?_ e
    rw [miss_odd h]; omega
  | even => omega

theorem half_shrink (y : ℕ) (pos : 0 < y) (branch : ¬reset y) :
    3*(miss y+1) ≤ miss (2*y)+1 := by
  have h := miss_half y pos
  unfold reset at branch
  dsimp only at h
  rw [ite_eq_right branch] at h
  have e : miss (2*y) ≤ 2*y-1 := Nat.sub_le _ _
  omega

/-- 排除 2→1→4→2 后，两次 reset 之间必须有一次收缩。 -/
theorem forced_shrink {x o y : ℕ} (w : Walk x o 0 (2*y)) (big : 1 < x) (r : reset x) :
    ¬reset y ∧ 3*(miss y+1) ≤ miss (2*y)+1 := by
  have h := miss_half x (by omega)
  dsimp only at h
  unfold reset at r
  rw [ite_eq_left r] at h
  have far : x+4 ≤ 3*miss x := by
    by_cases large : 7 ≤ x
    · omega
    have small : ∀ a : Fin 7, 1 < a.val → reset a.val → a.val+4 ≤ 3*miss a.val := by
      unfold reset
      decide +kernel
    exact small ⟨x,by omega⟩ big r
  have g := pure_far w far
  have u : miss (2*y) ≤ 2*y-1 := Nat.sub_le _ _
  have neg : ¬reset y := by unfold reset;omega
  exact ⟨neg,half_shrink y (by omega) neg⟩
#print axioms forced_shrink

private theorem pure_lower {x o z : ℕ} (w : Walk x o 0 z) (far : 5*x+16 ≤ 8*miss x) :
    5*z+16 ≤ 8*miss z := by
  generalize e : 0 = s at w
  induction w with
  | done => exact far
  | odd h _ ih =>
    refine ih ?_ e
    rw [miss_odd h]; omega
  | even => omega

theorem two_shrink {x o y u z : ℕ} (big : 100 ≤ x) (r : reset x)
    (p : Walk x o 0 (2*y)) (q : Walk y u 0 (2*z)) : ¬reset y ∧ ¬reset z := by
  have neg := (forced_shrink p (by omega) r).1
  have h := miss_half x (by omega)
  dsimp only at h
  unfold reset at r
  rw [ite_eq_left r] at h
  have a := pure_lower p (by omega)
  have b : miss (2*y) ≤ 2*y-1 := Nat.sub_le _ _
  have v := miss_half y (by omega)
  dsimp only at v
  unfold reset at neg
  rw [ite_eq_right neg] at v
  have hy := pure_le p
  have hz := pure_le q
  have g : 7*(2*z)+32 ≤ 24*miss (2*z) := by
    have aux {a b c : ℕ} (w : Walk a b 0 c) (far : 7*a+32 ≤ 24*miss a) : 7*c+32 ≤ 24*miss c := by
      generalize e : 0 = s at w
      induction w with
      | done => exact far
      | odd h _ ih => refine ih ?_ e; rw [miss_odd h]; omega
      | even => omega
    exact aux q (by omega)
  refine ⟨neg,?_⟩
  unfold reset
  omega
#print axioms two_shrink

private theorem upper {x o z a b : ℕ} (w : Walk x o 0 z)
    (h : b*miss x ≤ a*x) : b*miss z ≤ a*z := by
  generalize e : 0 = s at w
  induction w with
  | done => exact h
  | @odd x o s y odd _ ih =>
    refine ih ?_ e
    rw [miss_odd odd]
    have v := Nat.mul_le_mul_left b (show 2*(3*miss x/2) ≤ 3*miss x by omega)
    have u := Nat.mul_le_mul_left a (show 3*x ≤ 2*((3*x+1)/2) by omega)
    nlinarith only [h,v,u]
  | even => omega

private theorem reduce (y : ℕ) (pos : 0 < y) (neg : ¬reset y) :
    9*(miss y+1) + 2*y ≤ 4*(miss (2*y)+1) := by
  have h := miss_half y pos
  unfold reset at neg
  dsimp only at h
  rw [ite_eq_right neg] at h
  omega

theorem reset_within_four {x y z u v a b c d : ℕ} (hx : 0 < x)
    (p : Walk x a 0 (2*y)) (q : Walk y b 0 (2*z))
    (r : Walk z c 0 (2*u)) (s : Walk u d 0 (2*v)) :
    reset y ∨ reset z ∨ reset u ∨ reset v := by
  have py := pure_le p
  have pz := pure_le q
  have pu := pure_le r
  have pv := pure_le s
  by_contra! neg
  obtain ⟨ny,nz,nu,nv⟩ := neg
  have h1 := half_shrink y (by omega) ny
  have cap : miss (2*y) ≤ 2*y-1 := Nat.sub_le _ _
  have h2 := upper (b:=3) (a:=2) q (by omega)
  have z1 := reduce z (by omega) nz
  have h3 := upper (b:=27) (a:=10) r (by omega)
  have u1 := reduce u (by omega) nu
  have h4 := upper (b:=243) (a:=26) s (by omega)
  unfold reset at nv
  omega
#print axioms reset_within_four

/-- 从重置位置起算，下一次重置只能在第三或第四次单独折半。 -/
theorem gap_three_four {x y z u v a b c d : ℕ} (big : 100 ≤ x) (h : reset x)
    (p : Walk x a 0 (2*y)) (q : Walk y b 0 (2*z))
    (r : Walk z c 0 (2*u)) (s : Walk u d 0 (2*v)) :
    ¬ reset y ∧ ¬ reset z ∧ (reset u ∨ (¬reset u ∧ reset v)) := by
  obtain ⟨ny,nz⟩ := two_shrink big h p q
  have := reset_within_four (by omega) p q r s
  tauto
#print axioms gap_three_four

private theorem next_half (x : ℕ) : ∃ y a, Walk x a 0 (2*y) := by
  obtain ⟨k,m,odd,e⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : x+1 ≠ 0)
  induction k generalizing x m with
  | zero =>
    simp at e
    obtain ⟨z,hz⟩ := odd
    exact ⟨z,0,by rw [show x=2*z by omega];exact .done _⟩
  | succ k step =>
    rw [pow_succ,mul_assoc,mul_comm 2 m,← mul_assoc] at e
    have h : (3*x+1)/2+1 = 2^k*(3*m) := by rw [mul_left_comm];omega
    obtain ⟨y,o,w⟩ := step _ _ (Odd.mul (by decide : Odd 3) odd) h
    exact ⟨y,o+1,.odd (by omega) w⟩

private theorem half_hit {x y a : ℕ} (w : Walk x a 0 (2*y)) : citer (2*a+1) x = y := by
  have h := w.standard.1
  rw [Nat.add_zero] at h
  rw [citer,h,collatz_even (by omega)]
  omega

private theorem concat {x y z a b : ℕ} (h : citer a x = y) (g : citer b y = z) :
    citer (b+a) x = z := by rw [← citer_add,h,g]

/-- 每个正起点都能正向到达一个重置位置。 -/
theorem reset_reached (x : ℕ) (pos : 0 < x) :
    ∃ y t, 0 < y ∧ reset y ∧ citer t x = y := by
  obtain ⟨y,a,p⟩ := next_half x
  obtain ⟨z,b,q⟩ := next_half y
  obtain ⟨u,c,r⟩ := next_half z
  obtain ⟨v,d,s⟩ := next_half u
  have h1 := pure_le p
  have h2 := pure_le q
  have h3 := pure_le r
  have h4 := pure_le s
  have f := half_hit p
  have g := concat f (half_hit q)
  have h := concat g (half_hit r)
  rcases reset_within_four pos p q r s with w|w|w|w
  · exact ⟨y,_,by omega,w,f⟩
  · exact ⟨z,_,by omega,w,g⟩
  · exact ⟨u,_,by omega,w,h⟩
  · exact ⟨v,_,by omega,w,concat h (half_hit s)⟩
#print axioms reset_reached

/-- 只需让每个非平凡重置位置最终到达更小的重置位置。 -/
theorem collatz_iff_reset_descent :
    (∀ n : ℕ, 0 < n → ∃ t, citer t n = 1) ↔
    ∀ x : ℕ, 1 < x → reset x → ∃ y t, 0 < y ∧ y < x ∧ reset y ∧ citer t x = y := by
  constructor
  · intro all x big _
    obtain ⟨t,e⟩ := all x (by omega)
    exact ⟨1,t,by decide,big,by unfold reset;decide +kernel,e⟩
  intro desc n pos
  have solve (x : ℕ) (hp : 0 < x) (r : reset x) : ∃ t, citer t x = 1 := by
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      by_cases one : x=1
      · exact ⟨0,one⟩
      obtain ⟨y,t,hy,lt,ry,e⟩ := desc x (by omega) r
      obtain ⟨u,h⟩ := ih y lt hy ry
      exact ⟨_,concat e h⟩
  obtain ⟨y,t,h,r,e⟩ := reset_reached n pos
  obtain ⟨u,g⟩ := solve y h r
  exact ⟨_,concat e g⟩
#print axioms collatz_iff_reset_descent


/-- 到下一次重置的路径，按单独折半次数计长度。 -/
inductive Return : ℕ → ℕ → ℕ → Prop where
  | last {x y o} : Walk x o 0 (2*y) → reset y → Return x 1 y
  | more {x y z o k} : Walk x o 0 (2*y) → ¬reset y → Return y k z → Return x (k+1) z

theorem return_examples :
    (reset 105 ∧ Return 105 4 76) ∧
    (reset 107 ∧ Return 107 4 175) ∧
    (reset 108 ∧ Return 108 3 31) ∧
    (reset 111 ∧ Return 111 3 1822) := by
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨by unfold reset; decide +kernel,?_⟩
    refine .more (show Walk 105 1 0 (2*79) from by repeat' first | exact .done _ | refine .odd (by decide) ?_) (by unfold reset; decide +kernel) ?_
    refine .more (show Walk 79 4 0 (2*202) from by repeat' first | exact .done _ | refine .odd (by decide) ?_) (by unfold reset; decide +kernel) ?_
    refine .more (show Walk 202 0 0 (2*101) from .done _) (by unfold reset; decide +kernel) ?_
    exact .last (show Walk 101 1 0 (2*76) from by repeat' first | exact .done _ | refine .odd (by decide) ?_) (by unfold reset; decide +kernel)
  · refine ⟨by unfold reset; decide +kernel,?_⟩
    refine .more (show Walk 107 2 0 (2*121) from by repeat' first | exact .done _ | refine .odd (by decide) ?_) (by unfold reset; decide +kernel) ?_
    refine .more (show Walk 121 1 0 (2*91) from by repeat' first | exact .done _ | refine .odd (by decide) ?_) (by unfold reset; decide +kernel) ?_
    refine .more (show Walk 91 2 0 (2*103) from by repeat' first | exact .done _ | refine .odd (by decide) ?_) (by unfold reset; decide +kernel) ?_
    exact .last (show Walk 103 3 0 (2*175) from by repeat' first | exact .done _ | refine .odd (by decide) ?_) (by unfold reset; decide +kernel)
  · refine ⟨by unfold reset; decide +kernel,?_⟩
    refine .more (show Walk 108 0 0 (2*54) from .done _) (by unfold reset; decide +kernel) ?_
    refine .more (show Walk 54 0 0 (2*27) from .done _) (by unfold reset; decide +kernel) ?_
    exact .last (show Walk 27 2 0 (2*31) from by repeat' first | exact .done _ | refine .odd (by decide) ?_) (by unfold reset; decide +kernel)
  · refine ⟨by unfold reset; decide +kernel,?_⟩
    refine .more (show Walk 111 4 0 (2*283) from by repeat' first | exact .done _ | refine .odd (by decide) ?_) (by unfold reset; decide +kernel) ?_
    refine .more (show Walk 283 2 0 (2*319) from by repeat' first | exact .done _ | refine .odd (by decide) ?_) (by unfold reset; decide +kernel) ?_
    exact .last (show Walk 319 6 0 (2*1822) from by repeat' first | exact .done _ | refine .odd (by decide) ?_) (by unfold reset; decide +kernel)
#print axioms return_examples

/-- 每个足够大的 D 区间都包含一整段重置人数。 -/
theorem reset_interval {x i : ℕ} (lo : 4*x < D 3 (i+1)) (hi : 2*D 3 (i+1) ≤ 9*x) : reset x := by
  have v : D 3 (i+1) = (3*D 3 i+1)/2 := rfl
  have ix := next_index (2*x) i (by omega) (by omega)
  have eq := miss_eq (by omega : 0 < 2*x)
  rw [ix] at eq
  unfold reset
  omega

/-- 任意同余类含任意大的重置数。 -/
theorem reset_residue (M r L : ℕ) (mp : 0 < M) (small : r < M) :
    ∃ x ≥ L, reset x ∧ x%M = r := by
  let i := 100*(M+L+1)
  let t := (2*D 3 (i+1)+8)/9
  let x := M*(t/M+1)+r
  have e := D_ge_succ 3 (by decide) (i+1)
  have v := Nat.mod_add_div t M
  have rem := Nat.mod_lt t mp
  have bounds : t ≤ x ∧ x ≤ t+2*M := by unfold x; rw [mul_add,mul_one];omega
  have dx : 4*x < D 3 (i+1) ∧ 2*D 3 (i+1) ≤ 9*x ∧ L ≤ x := by
    unfold t at bounds
    have : 100*(M+L+1)+2 ≤ D 3 (i+1) := e
    omega
  refine ⟨x,dx.2.2,reset_interval dx.1 dx.2.1,?_⟩
  unfold x
  rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
#print axioms reset_residue

/-- x+5 被 8 整除时，两轮奇数操作后单独折半，下一值加五放大 9/8。 -/
private theorem rise_step {x : ℕ} (fac : 8 ∣ x+5) :
    ∃ y, Walk x 2 0 (2*y) ∧ x < y ∧ 8*(y+5) = 9*(x+5) := by
  obtain ⟨v,e⟩ := fac
  refine ⟨9*v-5, .odd (by omega) (.odd (by omega) ?_),by omega,by omega⟩
  rw [show (3*((3*x+1)/2)+1)/2 = 2*(9*v-5) by omega]
  exact .done _

private theorem unique_half {x a b y z : ℕ} (p : Walk x a 0 (2*y)) (q : Walk x b 0 (2*z)) :
    a = b ∧ y = z := by
  generalize ey : 2*y = v at p
  generalize e : 0 = s at p
  induction p generalizing b with
  | done => cases q <;> omega
  | odd h _ ih =>
    cases q with
    | done => omega
    | odd _ q => obtain ⟨rfl,rfl⟩ := ih q ey e; exact ⟨rfl,rfl⟩
  | even => omega

private theorem rise_next {x y a k : ℕ} (h : 8^(k+1) ∣ x+5) (p : Walk x a 0 (2*y)) :
    a = 2 ∧ x < y ∧ 8*(y+5) = 9*(x+5) ∧ 8^k ∣ y+5 := by
  rw [pow_succ] at h
  obtain ⟨z,q,lt,eq⟩ := rise_step (dvd_trans (dvd_mul_left 8 _) h)
  obtain ⟨rfl,rfl⟩ := unique_half p q
  obtain ⟨v,e⟩ := h
  refine ⟨rfl,lt,eq,9*v,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8)
  rw [eq,e];ring

private theorem rising_return {x y a : ℕ} (p : Return x a y) :
    ∀ k, a ≤ k → 8^k ∣ x+5 → x < y ∧ 8^(k-a) ∣ y+5 ∧ 8^a*(y+5)=9^a*(x+5) := by
  induction p with
  | last w _ =>
    intro k le h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [add_comm] at h ⊢
    obtain ⟨_,lt,eq,d⟩ := rise_next h w
    exact ⟨lt,by simpa using d,by simpa using eq⟩
  | @more x y z o a w _ tail ih =>
    intro k le h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
    rw [add_comm] at h le ⊢
    obtain ⟨_,lt,eq,d⟩ := rise_next h w
    obtain ⟨gt,div,scale⟩ := ih j (by omega) d
    refine ⟨lt.trans gt,by rwa [show j+1-(a+1)=j-a by omega],?_⟩
    rw [pow_succ,pow_succ]
    nlinarith only [congrArg (fun v => 8*v) scale,congrArg (fun v => 9^a*v) eq]

private theorem tall_prefix {x k : ℕ} (fac : 8^k ∣ x+5) :
    ∀ t, 0 < t → t ≤ 5*k → x < citer t x := by
  induction k generalizing x with
  | zero => intros;omega
  | succ k ih =>
    obtain ⟨y,w,lt,eq⟩ := rise_step (dvd_trans (dvd_pow_self 8 (Nat.succ_ne_zero k)) fac)
    have d := (rise_next fac w).2.2.2
    have e : citer 5 x = y := half_hit w
    intro t pos cap
    by_cases early : t ≤ 4
    · obtain ⟨a,ha⟩ := dvd_trans (dvd_pow_self 8 (Nat.succ_ne_zero k)) fac
      interval_cases t <;> simp (disch := omega) only [citer, collatz_even, collatz_odd] <;> omega
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ t by omega)
    rw [add_comm,← citer_add,e]
    by_cases z : u=0
    · rw [z,citer];exact lt
    exact lt.trans (ih d u (by omega) (by omega))


private theorem next_return (x : ℕ) (big : 100 ≤ x) (hx : reset x) :
    ∃ y a, (a=3 ∨ a=4) ∧ reset y ∧ Return x a y := by
  obtain ⟨y,a,p⟩ := next_half x
  obtain ⟨z,b,q⟩ := next_half y
  obtain ⟨u,c,r⟩ := next_half z
  obtain ⟨v,d,s⟩ := next_half u
  obtain ⟨ny,nz,hu|⟨nu,hv⟩⟩ := gap_three_four big hx p q r s
  · exact ⟨u,3,Or.inl rfl,hu,.more p ny (.more q nz (.last r hu))⟩
  · exact ⟨v,4,Or.inr rfl,hv,.more p ny (.more q nz (.more r nu (.last s hv)))⟩

/-- 每一段均为下一次重置，且严格增长。 -/
inductive Rising : ℕ → ℕ → Prop where
  | done {x} : reset x → Rising x 0
  | step {x y a k} : reset x → Return x a y → (a=3 ∨ a=4) → x < y →
      8^a*(y+5)=9^a*(x+5) → Rising y k → Rising x (k+1)

private theorem build_rise (k x : ℕ) (big : 100 ≤ x) (hx : reset x) (fac : 8^(4*k) ∣ x+5) :
    Rising x k := by
  induction k generalizing x with
  | zero => exact .done hx
  | succ k ih =>
    obtain ⟨y,a,len,hy,w⟩ := next_return x big hx
    obtain ⟨lt,d,eq⟩ := rising_return w _ (by omega) fac
    exact .step hx w len lt eq (ih y (by omega) hy (dvd_trans (Nat.pow_dvd_pow 8 (by omega)) d))

/-- 先指定次数，再选择起点；不推出单条轨道永远上升。 -/
theorem arbitrarily_many_rises (k L : ℕ) : ∃ x ≥ L, 100 ≤ x ∧ reset x ∧ Rising x k ∧
    ∀ t, 0 < t → t ≤ 20*k → x < citer t x := by
  let M := 8^(4*k+1)
  have large : 8 ≤ M := by
    exact Nat.pow_le_pow_right (by decide : 0<8) (by omega : 1 ≤ 4*k+1)
  obtain ⟨x,lo,hx,rem⟩ := reset_residue M (M-5) (L+100) (by omega) (by omega)
  have d : M ∣ x+5 := by
    refine ⟨x/M+1,?_⟩
    rw [mul_add,mul_one]
    have := Nat.mod_add_div x M
    omega
  have h : 8^(4*k) ∣ x+5 := dvd_trans (Nat.pow_dvd_pow 8 (by omega : 4*k ≤ 4*k+1)) d
  refine ⟨x,by omega,by omega,hx,build_rise k x (by omega) hx h,?_⟩
  intro t pos le
  exact tall_prefix h t pos (by omega)
#print axioms arbitrarily_many_rises

/-- 恰好具有 9/8 平移倍率的连续增长段，长度受起点二进制整除性约束。 -/
theorem rise_divides {x k : ℕ} (h : Rising x k) : 8^(3*k) ∣ x+5 := by
  induction h with
  | done => simp
  | @step x y a k hx p gap lt eq tail ih =>
    have cop : Nat.Coprime (8^(3*k+a)) (9^a) :=
      (Nat.Coprime.pow_left _ (by decide : Nat.Coprime 8 9)).pow_right _
    have d : 8^(3*k+a) ∣ 9^a*(x+5) := by
      rw [← eq,pow_add,mul_comm (8^(3*k))]
      exact Nat.mul_dvd_mul_left _ ih
    exact dvd_trans (Nat.pow_dvd_pow 8 (by omega : 3*(k+1) ≤ 3*k+a)) (cop.dvd_of_dvd_mul_left d)

theorem rise_finite {x k : ℕ} (h : Rising x k) : 2^(9*k) ≤ x+5 := by
  rw [show 9*k=3*(3*k) by omega,pow_mul]
  exact Nat.le_of_dvd (by omega) (rise_divides h)
#print axioms rise_finite

/-! ## 奇偶字、二进位数与精确重复判据 -/

open CollatzC

/-- 奇偶字的每个偶步消耗一位；最后一个未配对奇步也消耗一位。 -/
def bits (p x : ℕ) := countEven p x + if p = 0 ∨ citer (p-1) x % 2 = 0 then 0 else 1

private theorem bits_rec (p x : ℕ) :
    bits (p+1) x = if x%2=0 then bits p (collatz x)+1 else max 1 (bits p (collatz x)) := by
  cases p with
  | zero => simp [bits,countEven,citer];split <;> omega
  | succ p =>
    have e : citer (p+1) x = citer p (collatz x) := by rw [citer,citer_comm]
    simp only [bits,Nat.succ_ne_zero,false_or,Nat.add_sub_cancel,e]
    rw [countEven]
    by_cases h : x%2=0
    · simp only [h,ite_true];omega
    have v : collatz x%2=0 := by rw [collatz_odd (by omega : x%2=1)];omega
    rw [ite_eq_right h,ite_eq_right h,countEven,ite_eq_left v];omega

private theorem bits_pos (p x : ℕ) : 0 < bits (p+1) x := by rw [bits_rec]; split <;> omega

theorem pattern_iff_bits (p x y : ℕ) :
    pattern p x = pattern p y ↔ x ≡ y [MOD 2^bits p x] := by
  induction p generalizing x y with
  | zero => simp [pattern,bits,countEven,Nat.ModEq,Nat.mod_one]
  | succ p ih =>
    have par : x ≡ y [MOD 2^bits (p+1) x] → x%2=y%2 := fun h =>
      h.of_dvd (dvd_pow_self _ (bits_pos p x).ne')
    by_cases e : x%2=y%2
    · rw [pattern_succ,pattern_succ,← e,List.cons.injEq,ih,bits_rec]
      simp only [true_and]
      by_cases h : x%2=0
      · have g : y%2=0 := by omega
        rw [ite_eq_left h,pow_succ',collatz_even h,collatz_even g]
        exact ⟨fun m => by simpa only [show 2*(x/2)=x by omega,show 2*(y/2)=y by omega] using m.mul_left' 2,
          fun m => Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) (by rwa [show 2*(x/2)=x by omega,show 2*(y/2)=y by omega])⟩
      · rw [ite_eq_right h]
        have aux : 0 < bits p (collatz x) ∨ p=0 := by cases p with | zero => exact Or.inr rfl | succ n => exact Or.inl (bits_pos _ _)
        rcases aux with g|rfl
        · rw [max_eq_right g,collatz_odd (by omega : x%2=1),collatz_odd (by omega : y%2=1)]
          have cop := (show Nat.Coprime 2 3 by decide).pow_left (bits p (3*x+1))
          exact ⟨fun m => Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) m),fun m => (m.mul_left 3).add_right 1⟩
        · simpa [bits,countEven,Nat.ModEq,Nat.mod_one] using e
    · exact iff_of_false (fun h => e (pattern_par h)) (fun h => e (par h))
#print axioms pattern_iff_bits

private theorem pattern_join (a b x : ℕ) :
    pattern (a+b) x = pattern a x ++ pattern b (citer a x) := by
  induction a generalizing x with
  | zero => simp [pattern,citer]
  | succ a ih => rw [Nat.succ_add,pattern_succ,pattern_succ,ih,citer,citer_comm,List.cons_append]

private theorem pattern_length (k z : ℕ) : (pattern k z).length=k := by
  induction k generalizing z with
  | zero => rfl
  | succ k h => simp [pattern_succ,h]

private theorem consecutive {x p r : ℕ} :
    (∀ j ≤ r, pattern p (citer (j*p) x) = pattern p x) ↔
      pattern (r*p) x = pattern (r*p) (citer p x) := by
  induction r with
  | zero => simp [pattern,citer]
  | succ r ih =>
    rw [Nat.succ_mul,pattern_join,pattern_join (r*p) p (citer p x),citer_add]
    constructor
    · intro h
      have e := ih.mp (fun j hj => h j (by omega))
      have g := h (r+1) le_rfl
      rw [Nat.succ_mul] at g
      rw [e,g,h r (by omega)]
    · intro u
      obtain ⟨a,g⟩ := List.append_inj u (by rw [pattern_length,pattern_length])
      have h := ih.mpr a
      intro j le
      by_cases b : j ≤ r
      · exact h j b
      rw [show j=r+1 by omega,Nat.succ_mul,← g,h r le_rfl]

theorem repeat_any_iff {x p r : ℕ} :
    (∀ j ≤ r, pattern p (citer (j*p) x) = pattern p x) ↔
      x ≡ citer p x [MOD 2^bits (r*p) x] := by
  rw [consecutive,pattern_iff_bits]
#print axioms repeat_any_iff

private theorem odd_partition (x i p : ℕ) :
    countOdd (i+p) x = countOdd i x + countOdd p (citer i x) := by
  induction i generalizing x with
  | zero => simp [countOdd,citer]
  | succ i ih => rw [Nat.succ_add,countOdd,countOdd,citer,citer_comm,ih,add_assoc]

private theorem bits_blocks {x p r : ℕ}
    (h : ∀ j ≤ r, pattern p (citer (j*p) x) = pattern p x) :
    bits ((r+1)*p) x = r*countEven p x + bits p x := by
  have ev (j : ℕ) (le : j ≤ r) : countEven (j*p) x = j*countEven p x := by
    induction j with
    | zero => simp [countEven]
    | succ j ih =>
      have o := countOdd_pattern _ (h j (by omega))
      have u := odd_partition x (j*p) p
      have v := count_add x (j*p+p)
      have b := count_add x (j*p)
      have := count_add x p
      have := ih (by omega)
      rw [Nat.succ_mul,Nat.succ_mul];omega
  have aux (k a b : ℕ) (same : pattern k a = pattern k b) : bits k a = bits k b := by
    induction k generalizing a b with
    | zero => simp [bits,countEven]
    | succ k ih => rw [bits_rec,bits_rec,pattern_par same,ih _ _ (pattern_tail same)]
  rw [Nat.succ_mul]
  have b := aux p (citer (r*p) x) x (h r le_rfl)
  rw [← b,← ev r le_rfl]
  cases p with
  | zero => simp [bits,countEven]
  | succ p =>
    have o := odd_partition x (r*(p+1)) (p+1)
    have u := count_add x (r*(p+1)+(p+1))
    have v := count_add x (r*(p+1))
    have t := count_add (citer (r*(p+1)) x) (p+1)
    unfold bits
    rw [show r*(p+1)+(p+1)-1=p+r*(p+1) by omega,← citer_add]
    simp only [Nat.succ_ne_zero,false_or,Nat.add_sub_cancel]
    have ne : r*(p+1)+(p+1) ≠ 0 := by omega
    simp only [ne,false_or]
    omega

/-- 只用第一个字的数据。比原偶末判据多的一位只付一次，不按重复数累加。 -/
theorem repeat_exact {x p r : ℕ} :
    (∀ j ≤ r+1, pattern p (citer (j*p) x) = pattern p x) ↔
    x ≡ citer p x [MOD 2^(r*countEven p x + bits p x)] := by
  induction r with
  | zero =>
    rw [repeat_any_iff];simp
  | succ r ih =>
    constructor
    · intro h
      have q := repeat_any_iff.mp h
      rw [bits_blocks (r:=r+1) (fun j le => h j (by omega))] at q
      exact q
    intro h
    have u := ih.mpr (h.of_dvd (Nat.pow_dvd_pow 2 (by rw [Nat.succ_mul];omega)))
    rw [repeat_any_iff,bits_blocks u]
    exact h
#print axioms repeat_exact

/-- 若同一奇偶字连续出现 r+1 次，则第一次位置变化必须被 2^(r·偶步数) 整除。 -/
theorem repeated_div {x p r : ℕ}
    (same : ∀ j ≤ r, pattern p (citer (j*p) x) = pattern p x) :
    (2^countEven p x)^r ∣ (citer p x : ℤ) - (x : ℤ) := by
  have v : x ≡ citer p x [MOD (2^countEven p x)^r] := by
    cases r with
    | zero => simp [Nat.ModEq,Nat.mod_one]
    | succ r =>
      rw [← pow_mul]
      exact (repeat_exact.mp same).of_dvd (Nat.pow_dvd_pow 2 (by
        rw [mul_comm (countEven p x),Nat.succ_mul];unfold bits;omega))
  have h := Nat.modEq_iff_dvd.mp v
  push_cast at h
  exact h

/-- 若字的最后一步是折半，初末差的二进整除条件也充分。 -/
theorem repeat_iff {x k r : ℕ} (last : citer k x % 2 = 0) :
    (∀ j ≤ r, pattern (k+1) (citer (j*(k+1)) x) = pattern (k+1) x) ↔
      x ≡ citer (k+1) x [MOD (2^countEven (k+1) x)^r] := by
  cases r with
  | zero => simp [Nat.ModEq,Nat.mod_one,citer]
  | succ r =>
    rw [repeat_exact,← pow_mul,mul_comm (countEven _ _),Nat.succ_mul]
    simp [bits,last]
#print axioms repeat_iff
#print axioms repeated_div

private theorem even_count_pos (j z : ℕ) (e : citer j z%2=0) : 0 < countEven (j+1) z := by
  induction j generalizing z with
  | zero => change z%2=0 at e; simp [countEven,e]
  | succ j ih =>
    rw [citer,citer_comm] at e
    rw [countEven];have := ih _ e;omega

/-- 若最后一步是奇数，弱化后的模条件可能漏掉末位。 -/
theorem odd_end_counterexample :
    (3 : ℕ) ≡ citer 1 3 [MOD (2^countEven 1 3)^1] ∧
    pattern 1 (citer 1 3) ≠ pattern 1 3 := by decide +kernel
#print axioms odd_end_counterexample

/-- 非闭合字的重复长度上限。 -/
theorem repeat_size {x p r : ℕ} (same : ∀ j ≤ r, pattern p (citer (j*p) x) = pattern p x)
    (ne : citer p x ≠ x) : 2^(countEven p x*r) ≤ ((citer p x:ℤ)-x).natAbs := by
  have d := Int.natAbs_dvd_natAbs.mpr (repeated_div same)
  have pos : 0 < ((citer p x:ℤ)-x).natAbs := Int.natAbs_pos.mpr (by omega)
  have e := Nat.le_of_dvd pos d
  rw [pow_mul]
  simpa using e
#print axioms repeat_size

/-! ## 重置计数、临界分数与稀疏代表集 -/

/-- 单独折半时，若约瑟夫指标只退一级则计一次重置。 -/
def resets : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x => if x%2=0 then
      (if ((4*(x/2)+1+miss (2*(x/2)))*2/3)*2/3 ≤ 2*(x/2) then 1 else 0) + resets k (x/2)
    else resets k ((3*x+1)/2)

theorem index_balance {x o s y : ℕ} (w : Walk x o s y) (pos : 0 < x) :
    dfind 3 (2*y) + 2*s = dfind 3 (2*x) + o + resets (o+s) x := by
  induction w with
  | done => simp [resets]
  | @odd x o s y odd _ ih =>
    rw [show o+1+s=o+s+1 by omega,resets,ite_eq_right (by omega)]
    have := ih (by omega)
    have := odd_index odd
    omega
  | @even x o s y even _ ih =>
    rw [← add_assoc,resets,ite_eq_left even]
    have e := (half_index (x/2) (by omega)).1
    rw [show 2*(2*(x/2))=2*x by omega] at e
    have := ih (by omega)
    split <;> split at e <;> omega
#print axioms index_balance

open Real
private theorem phase_log (x : ℕ) (pos : 0 < x) :
    log x ≤ (dfind 3 (2*x):ℝ)*(log 3-log 2) ∧
    (dfind 3 (2*x):ℝ)*(log 3-log 2) ≤ log x + log 3 := by
  let k := dfind 3 (2*x)
  have a := D_three_recover 0 k
  rw [Nat.zero_add,show D 3 0 = 1 by rfl] at a
  have b := (Nat.le_div_iff_mul_le (by positivity : 0<3^k)).mp a.ge
  have c := (Nat.div_lt_iff_lt_mul (by positivity : 0<3^k)).mp (Nat.lt_succ_of_le a.le)
  have d := dfind_spec 3 (2*x) (by decide)
  have e : D 3 k ≤ 3*x := D_dfind_le_qmul 3 x (by decide) pos
  have u : x*2^k ≤ 3^k := by
    have f : 2*x < D 3 k := d
    nlinarith only [c, Nat.mul_le_mul_right (2^k) f.le]
  have v : 3^k ≤ 3*x*2^k := by nlinarith only [b,Nat.mul_le_mul_right (2^k) e]
  have m := log_le_log (by positivity) (show (x:ℝ)*2^k ≤ 3^k by exact_mod_cast u)
  have n := log_le_log (by positivity) (show (3:ℝ)^k ≤ 3*x*2^k by exact_mod_cast v)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at m
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow,log_pow] at n
  change log x ≤ (k:ℝ)*(log 3-log 2) ∧ (k:ℝ)*(log 3-log 2) ≤ log x + log 3
  constructor <;> linarith

private theorem segment_mass {x o s y : ℕ} (w : Walk x o s y) (pos : 0 < x) (py : 0 < y) :
    0 ≤ log y - log x - (o:ℝ)*(log 3-log 2) + s*log 2 ∧
    log y - log x - (o:ℝ)*(log 3-log 2) + s*log 2 ≤ ∑ i ∈ range (2*o+s), (citer i x:ℝ)⁻¹ := by
  have a := compare (2*o+s) x pos
  have e : countEven (2*o+s) x = o+s := by
    have := count_add x (2*o+s); have := w.standard.2;omega
  rw [w.standard.1,w.standard.2,e] at a
  have h := log_le_log (by positivity) a
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_exp,log_pow,log_pow] at h
  have u := log_le_log (by positivity) (show (3:ℝ)^o*x ≤ 2^(o+s)*y by exact_mod_cast (walk_bounds w).1)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow,log_pow] at u
  push_cast at h u
  constructor <;> linarith only [h,u]

private theorem segment_log {x o s y : ℕ} (w : Walk x o s y) (pos : 0 < x) (py : 0 < y)
    (inj : Function.Injective fun t => citer t x) :
    0 ≤ log y - log x - (o:ℝ)*(log 3-log 2) + s*log 2 ∧
    log y - log x - (o:ℝ)*(log 3-log 2) + s*log 2 ≤ 221*2^181 := by
  obtain ⟨a,b⟩ := segment_mass w pos py
  exact ⟨a,b.trans (reciprocal_bound x inj _)⟩

noncomputable def resetRate := 2 - log 2 / (log 3-log 2)

/-- 无重复轨道每段的重置计数与单独折半次数之间有统一有界偏差。 -/
theorem discrepancy {x o s y : ℕ} (w : Walk x o s y) (pos : 0 < x)
    (inj : Function.Injective fun t => citer t x) :
    |(resets (o+s) x:ℝ) - resetRate*s| ≤ (221*2^181 + log 3)/(log 3-log 2) := by
  have py : 0 < y := by
    rw [← w.standard.1]
    exact CycleMinimal.citer_pos _ pos _
  have bal : (dfind 3 (2*y):ℝ) + 2*s = dfind 3 (2*x) + (o:ℝ) + resets (o+s) x := by
    exact_mod_cast index_balance w pos
  have b := congrArg (fun z : ℝ => z*(log 3-log 2)) bal
  have d : 0 < log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have eq : ((resets (o+s) x:ℝ) - resetRate*s)*(log 3-log 2) =
      ((resets (o+s) x:ℝ)-2*s)*(log 3-log 2)+s*log 2 := by
    unfold resetRate
    field_simp
    ring
  rw [le_div_iff₀ d]
  have id (v : ℝ) : |v| * (log 3-log 2) = |v * (log 3-log 2)| := by rw [abs_mul,abs_of_pos d]
  rw [id,eq,abs_le]
  obtain ⟨a₁,a₂⟩ := phase_log x pos
  obtain ⟨b₁,b₂⟩ := phase_log y py
  obtain ⟨g₁,g₂⟩ := segment_log w pos py inj
  constructor <;> linarith only [b,a₁,a₂,b₁,b₂,g₁,g₂]
#print axioms discrepancy

open Topology
/-- 任意选择每个单独折半长度的路径，包括任意晚开始的轨道片段。 -/
theorem reset_frequency (x o y : ℕ → ℕ) (walk : ∀ s, Walk (x s) (o s) s (y s))
    (pos : ∀ s, 0 < x s) (inj : ∀ s, Function.Injective fun t => citer t (x s)) :
    Tendsto (fun s => (resets (o s+s) (x s):ℝ)/s) atTop (𝓝 resetRate) := by
  let C : ℝ := (221*2^181 + log 3)/(log 3-log 2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have v : Tendsto (fun s : ℕ => C / (s:ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=C)).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ v
  filter_upwards [eventually_gt_atTop (0:ℕ)] with s hs
  have sp : 0 < (s:ℝ) := by positivity
  rw [Real.norm_eq_abs,div_sub' sp.ne',abs_div,abs_of_pos sp]
  apply (div_le_div_iff_of_pos_right sp).mpr
  simpa [C,mul_comm] using discrepancy (walk s) (pos s) (inj s)
#print axioms reset_frequency

theorem reset_irrational : Irrational resetRate := by
  have h := ((ratio_irrational.sub_natCast 1).inv).natCast_sub 2
  have p : 0 < log 2 := log_pos (by norm_num)
  unfold ratio at h
  rw [Nat.cast_one,Nat.cast_ofNat,div_sub_one p.ne', inv_div] at h
  exact h

/-- 固定有理比例的片段长度有统一上界；无须内部顺序重复。 -/
theorem bounded_repetitions (a b : ℕ) (hb : 0 < b) :
    ∃ N : ℕ, ∀ {x o s y k : ℕ}, Walk x o s y → 0 < x →
      Function.Injective (fun t => citer t x) → s = b*k → resets (o+s) x = a*k → k < N := by
  have ne : (a:ℝ)-resetRate*b ≠ 0 := by
    intro e
    apply reset_irrational.ne_rational a b
    push_cast
    exact (eq_div_iff (by positivity)).mpr (sub_eq_zero.mp e).symm
  let C : ℝ := (221*2^181 + log 3)/(log 3-log 2)
  obtain ⟨N,hN⟩ := exists_nat_gt (C / |(a:ℝ)-resetRate*b|)
  refine ⟨N, ?_⟩
  intro x o s y k w pos inj sk ak
  have h := discrepancy w pos inj
  rw [ak,sk] at h
  push_cast at h
  rw [← mul_assoc,← sub_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k)] at h
  have v := (le_div_iff₀ (abs_pos.mpr ne)).mpr (show (k:ℝ) * |(a:ℝ)-resetRate*b| ≤ C by rw [mul_comm]; exact h)
  exact_mod_cast lt_of_le_of_lt v hN
#print axioms bounded_repetitions

/-- 根据约瑟夫队尾距离分层；小数修正由逐步不等式反推。 -/
def credit (x : ℕ) : ℕ :=
  if x = 4 then 0 else
  if x ∈ [2,6,10,15,23,35,53,80] then 1 else
  if x ∈ [3,5,7,8,11,17,40] then 2 else
  if 5*x+16 ≤ 8*miss x then 1 else if 7*x+32 ≤ 24*miss x then 2 else 3

private theorem credit_large {x : ℕ} (h : 80 < x) : credit x =
    if 5*x+16 ≤ 8*miss x then 1 else if 7*x+32 ≤ 24*miss x then 2 else 3 := by
  unfold credit
  rw [ite_eq_right (by omega),ite_eq_right (by simp; omega),ite_eq_right (by simp; omega)]

private theorem credit_odd {x : ℕ} (big : 1 < x) (odd : x%2=1) :
    credit ((3*x+1)/2) ≤ credit x := by
  by_cases h : x ≤ 80
  · have test : ∀ n : Fin 81, 1 < n.val → n.val%2=1 → credit ((3*n.val+1)/2) ≤ credit n.val := by
      decide +kernel
    exact test ⟨x,by omega⟩ big odd
  rw [credit_large (by omega), credit_large (by omega),miss_odd odd]
  split_ifs <;> omega

private theorem credit_even {y : ℕ} (big : 1 < y) :
    (if ((4*y+1+miss (2*y))*2/3)*2/3 ≤ 2*y then 3 else 0) + credit y ≤ credit (2*y)+1 := by
  by_cases h : y ≤ 99
  · have test : ∀ n : Fin 100, let z := n.val; 1 < z →
        (if ((4*z+1+miss (2*z))*2/3)*2/3 ≤ 2*z then 3 else 0) + credit z ≤ credit (2*z)+1 := by
      decide +kernel
    exact test ⟨y,by omega⟩ big
  have v := miss_half y (by omega)
  dsimp only at v
  rw [credit_large (by omega),credit_large (by omega)]
  split at v <;> split_ifs <;> omega

theorem credit_bound {x o s y : ℕ} (w : Walk x o s y) (pos : 0 < x)
    (avoid : ∀ t ≤ 2*o+s, citer t x ≠ 1) :
    3*resets (o+s) x + credit y ≤ s+credit x := by
  induction w with
  | done => simp [resets]
  | @odd x o s y odd _ ih =>
    have e : citer 2 x = (3*x+1)/2 := by simp [citer,collatz,show x%2 ≠ 0 by omega,show (3*x+1)%2=0 by omega]
    have h := ih (by omega) (fun t ht => by rw [← e,citer_add]; exact avoid _ (by omega))
    have n : x ≠ 1 := avoid 0 (by omega)
    have := credit_odd (by omega) odd
    rw [show o+1+s=o+s+1 by omega,resets,ite_eq_right (by omega)]
    omega
  | @even x o s y even _ ih =>
    have e : citer 1 x = x/2 := by simp [citer,collatz,even]
    have h := ih (by omega) (fun t ht => by rw [← e,citer_add]; exact avoid _ (by omega))
    have n := avoid 1 (by omega)
    rw [e] at n
    have b := credit_even (show 1 < x/2 by omega)
    rw [show 2*(x/2)=x by omega] at b
    rw [← add_assoc,resets,ite_eq_left even,show 2*(x/2)=x by omega]
    split at b <;> split <;> omega

theorem sharp_hit {x o s y : ℕ} (w : Walk x o s y) (pos : 0 < x)
    (excess : s+3 < 3*resets (o+s) x) : ∃ t ≤ 2*o+s, citer t x = 1 := by
  by_contra! avoid
  have h := credit_bound w pos avoid
  have : credit x ≤ 3 := by unfold credit; split_ifs <;> decide
  omega
#print axioms sharp_hit

theorem sharp_example : Walk 12 2 3 4 ∧ 3*resets 5 12 = 3+3 ∧ ∀ t ≤ 7, citer t 12 ≠ 1 := by
  refine ⟨?_,by decide +kernel,?_⟩
  · exact .even (by decide) (.even (by decide) (.odd (by decide) (.odd (by decide) (.even (by decide) (.done _)))))
  · intro t h; interval_cases t <;> decide
#print axioms sharp_example

/-- 保留原有接口，改由更强的逐步界推出。 -/
theorem avoiding_bound {x o s y : ℕ} (w : Walk x o s y) (pos : 0 < x)
    (avoid : ∀ t < 2*o+s+130, citer t x ≠ 1) : 3*resets (o+s) x ≤ s+13 := by
  by_contra! h
  obtain ⟨t,ht,e⟩ := sharp_hit w pos (by omega)
  exact avoid t (by omega) e
#print axioms avoiding_bound

theorem excess_deadline {x o s y : ℕ} (w : Walk x o s y) (pos : 0 < x)
    (excess : s+13 < 3*resets (o+s) x) : ∃ t < 2*o+s+130, citer t x = 1 := by
  by_contra! avoid
  exact excess.not_ge (avoiding_bound w pos avoid)
#print axioms excess_deadline

private theorem odd_end_walk (t x : ℕ) (hit : citer t x % 2 = 1) :
    ∃ o s, Walk x o s (citer t x) ∧ 2*o+s=t := by
  induction t using Nat.strong_induction_on generalizing x with
  | _ t ih =>
    cases t with
    | zero => exact ⟨0,0,.done x,rfl⟩
    | succ t =>
      by_cases e : x%2=0
      · rw [← citer_add,show citer 1 x=x/2 by simp [citer,collatz,e]] at hit ⊢
        obtain ⟨o,s,w,g⟩ := ih t (by omega) _ hit
        exact ⟨o,s+1,.even e w,by omega⟩
      have a : x%2=1 := by omega
      cases t with
      | zero => simp [citer,collatz,e] at hit; omega
      | succ t =>
        rw [show t+1+1=t+2 by omega,← citer_add,show citer 2 x=(3*x+1)/2 by simp [citer,collatz,e,show (3*x+1)%2=0 by omega]] at hit ⊢
        obtain ⟨o,s,w,g⟩ := ih t (by omega) _ hit
        exact ⟨o+1,s,.odd a w,by omega⟩

private theorem reach_walk (t x : ℕ) (hit : citer t x = 1) : ∃ o s, Walk x o s 1 := by
  obtain ⟨o,s,w,_⟩ := odd_end_walk t x (by omega)
  exact ⟨o,s,hit ▸ w⟩

private theorem extend_one {x o s : ℕ} (w : Walk x o s 1) (k : ℕ) : Walk x (o+k) (s+k) 1 := by
  have loop : Walk 1 k k 1 := by
    induction k with
    | zero => exact .done 1
    | succ k ih => exact .odd (by decide) (.even (by decide) ih)
  generalize h : 1 = y at w
  induction w with
  | done => rw [← h]; simpa using loop
  | odd a _ ih => rw [Nat.succ_add]; exact .odd a (ih h)
  | even a _ ih => rw [Nat.succ_add]; exact .even a (ih h)

/-- 对每个正整数，到达 1 等价于某个有限前缀突破重置上界。 -/
theorem hit_iff_excess {x : ℕ} (pos : 0 < x) :
    (∃ t, citer t x = 1) ↔ ∃ o s y, Walk x o s y ∧ s+13 < 3*resets (o+s) x := by
  constructor
  · rintro ⟨t,hit⟩
    obtain ⟨o,s,w⟩ := reach_walk t x hit
    have v := extend_one w (s+14)
    refine ⟨_,_,_,v,?_⟩
    have := index_balance w pos
    have := index_balance v pos
    omega
  · rintro ⟨o,s,y,w,h⟩
    by_contra! avoid
    exact h.not_ge (avoiding_bound w pos (fun t _ => avoid t))
#print axioms hit_iff_excess

/-- 达到边界时，若尚未经过 1，终点只能是 4。 -/
theorem boundary_four {x o s y : ℕ} (w : Walk x o s y) (pos : 0 < x)
    (avoid : ∀ t ≤ 2*o+s, citer t x ≠ 1) (peak : s+3 ≤ 3*resets (o+s) x) :
    y = 4 ∧ 3*resets (o+s) x = s+3 ∧ credit x = 3 := by
  have h := credit_bound w pos avoid
  have b : credit x ≤ 3 := by unfold credit; split_ifs <;> decide
  have z : credit y = 0 := by omega
  have eq : y = 4 := by unfold credit at z; split_ifs at z; omega
  exact ⟨eq,by omega,by omega⟩

/-- 常数 3 的闭界版本：到达 1 最迟只需再走两个标准步。 -/
theorem boundary_deadline {x o s y : ℕ} (w : Walk x o s y) (pos : 0 < x)
    (peak : s+3 ≤ 3*resets (o+s) x) : ∃ t ≤ 2*o+s+2, citer t x = 1 := by
  by_cases hit : ∃ t ≤ 2*o+s, citer t x = 1
  · obtain ⟨t,ht,e⟩ := hit
    exact ⟨t,by omega,e⟩
  push Not at hit
  have eq := (boundary_four w pos hit peak).1
  exact ⟨2+(2*o+s),by omega,by rw [← citer_add,w.standard.1,eq]; decide⟩
#print axioms boundary_deadline

private theorem size_after (t x : ℕ) : x ≤ 2^t*citer t x := by
  induction t with
  | zero => simp [citer]
  | succ t ih =>
    rw [pow_succ,mul_assoc,citer]
    apply ih.trans
    apply Nat.mul_le_mul_left
    unfold collatz
    split <;> omega

/-- 低一档便无统一期限，即使指定终点的同余类也一样。 -/
theorem score_two_delay (N M r : ℕ) (small : r < M) :
    ∃ y, Walk (2*y) 0 1 y ∧ 3*resets 1 (2*y) = 1+2 ∧ y%M = r ∧
      ∀ t ≤ 1+N, citer t (2*y) ≠ 1 := by
  obtain ⟨y,large,h,mod⟩ := reset_residue M r (2^N+1) (by omega) small
  refine ⟨y,.even (by omega) (by rw [show 2*y/2=y by omega];exact .done _),?_,mod,?_⟩
  · unfold reset at h
    rw [resets,ite_eq_left (by omega),show 2*y/2=y by omega,ite_eq_left h,resets]
  · intro t ht hit
    have v := size_after t (2*y)
    rw [hit,mul_one] at v
    have u := Nat.pow_le_pow_right (by decide : 0<2) ht
    rw [add_comm 1 N,pow_succ] at u
    omega
#print axioms score_two_delay

/-- 观察到分数 2 后，即使再指定任意可实现的有限标准奇偶字，仍无统一命中期限。
    嵌入任意正轨道的前 k 步；同一前缀中所有值可以同时远离 1。 -/
theorem score_two_shadow (x k N B : ℕ) :
    ∃ y, Walk (2*y) 0 1 y ∧ 3*resets 1 (2*y) = 1+2 ∧
      pattern k y = pattern k x ∧ ∀ t ≤ 1+k+N, B < citer t (2*y) := by
  have shadow (p a b : ℕ) (h : a ≡ b [MOD 2^p]) : pattern p b = pattern p a := by
    induction p generalizing a b with
    | zero => rfl
    | succ p ih =>
      rw [pow_succ'] at h
      have e : a%2=b%2 := h.of_dvd (dvd_mul_right _ _)
      rw [pattern_succ,pattern_succ,← e]
      congr 1
      apply ih
      unfold collatz
      rw [← e]
      split <;> rename_i par
      · apply Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0)
        rwa [show 2*(a/2)=a by omega,show 2*(b/2)=b by omega]
      · exact ((h.of_dvd (dvd_mul_left _ _)).mul_left 3).add_right 1
  obtain ⟨y,large,hy,eq⟩ := reset_residue (2^k) (x%2^k) (2^(1+k+N)*B+1) (by positivity) (Nat.mod_lt _ (by positivity))
  refine ⟨y,.even (by omega) (by rw [show 2*y/2=y by omega]; exact .done _),?_,shadow k x y eq.symm,?_⟩
  · unfold reset at hy
    rw [resets,ite_eq_left (by omega),show 2*y/2=y by omega,ite_eq_left hy,resets]
  · intro t ht
    by_contra! le
    have v := size_after t (2*y)
    have u := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) ht) le
    omega
#print axioms score_two_shadow

/-- 每四个连续的二倍提升中至少一个是重置终点。 -/
theorem dyadic_cover (x : ℕ) (pos : 0 < x) : ∃ j < 4, reset (2^j*x) := by
  have h := reset_within_four (x:=2*(2*(2*(2*x)))) (y:=2*(2*(2*x))) (z:=2*(2*x))
    (u:=2*x) (v:=x) (by omega) (.done _) (.done _) (.done _) (.done _)
  rcases h with h|h|h|h
  · exact ⟨3,by decide,by simpa only [pow_succ, pow_zero,one_mul,mul_assoc] using h⟩
  · exact ⟨2,by decide,by simpa only [pow_succ, pow_zero,one_mul,mul_assoc] using h⟩
  · exact ⟨1,by decide,by simpa using h⟩
  · exact ⟨0,by decide,by simpa using h⟩

private theorem strip (k x : ℕ) : citer k (2^k*x) = x := by
  induction k with
  | zero => simp [citer]
  | succ k ih =>
    rw [pow_succ',mul_assoc,← citer_add,show citer 1 (2*(2^k*x)) = 2^k*x by simp [citer,collatz],ih]

/-- 不只是复制有限奇偶字：任意正整数的整条轨道都能成为分数 2 后的精确后缀。 -/
theorem exact_suffix (x N : ℕ) (pos : 0 < x) :
    ∃ k y, N ≤ k ∧ k < N+4 ∧ y = 2^k*x ∧ reset y ∧ Walk (2*y) 0 1 y ∧
      3*resets 1 (2*y) = 1+2 ∧ (∀ t < k+1, x < citer t (2*y)) ∧
      ∀ t, citer (t+(k+1)) (2*y) = citer t x := by
  obtain ⟨j,hj,r⟩ := dyadic_cover (2^N*x) (by positivity)
  rw [← mul_assoc,← pow_add] at r
  let k := j+N
  let y := 2^k*x
  change reset y at r
  refine ⟨k,y,by unfold k; omega,by unfold k; omega,rfl,r,.even (by omega) (by rw [show 2*y/2=y by omega];exact .done _),?_,?_,?_⟩
  · unfold reset at r
    rw [resets,ite_eq_left (by omega),show 2*y/2=y by omega,ite_eq_left r,resets]
  · intro t ht
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show t ≤ k+1 by omega)
    rw [show 2*y=2^(k+1)*x by unfold y; rw [pow_succ',mul_assoc],hd,pow_add,mul_assoc,strip]
    exact lt_mul_of_one_lt_left pos (one_lt_pow₀ (by decide) (by omega))
  · intro t
    rw [← citer_add,show 2*y=2^(k+1)*x by unfold y; rw [pow_succ',mul_assoc],strip]
#print axioms exact_suffix

/-- 对任意给定的二进制整除深度，只考察一次折半得分 2 的起点就与原猜想等价。 -/
theorem collatz_iff_deep_score_two (N : ℕ) :
    (∀ x : ℕ, 0 < x → ∃ t, citer t x = 1) ↔
    ∀ y : ℕ, 0 < y → 2^N ∣ y → 3*resets 1 (2*y) = 1+2 → ∃ t, citer t (2*y) = 1 := by
  constructor
  · intro all y pos _ _; exact all _ (by omega)
  intro solve x pos
  obtain ⟨k,y,hk,_,eq,_,_,score,early,tail⟩ := exact_suffix x N pos
  have div : 2^N ∣ y := by rw [eq]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ hk) _
  obtain ⟨t,hit⟩ := solve y (by rw [eq]; positivity) div score
  have le : k+1 ≤ t := by
    by_contra! lt
    have := early t lt
    omega
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le le
  exact ⟨m,by rw [← tail,add_comm,← hm,hit]⟩
#print axioms collatz_iff_deep_score_two

/-- 每个奇核只需挑一个代表，提升深度可逐点任意指定。 -/
theorem sparse_test (f : ℕ → ℕ) :
    ∃ g : ℕ → ℕ, (∀ x > 0, ∃ k, f x ≤ k ∧ k < f x+4 ∧ g x = 2^(k+1)*x ∧
        3*resets 1 (g x) = 3 ∧ (∀ t < k+1, x < citer t (g x)) ∧
        ∀ t, citer (t+(k+1)) (g x) = citer t x) ∧
      ((∀ x : ℕ, 0 < x → ∃ t, citer t x = 1) ↔
       ∀ x : ℕ, x%2 = 1 → ∃ t, citer t (g x) = 1) := by
  have ex (x : ℕ) : ∃ z, 0 < x → ∃ k, f x ≤ k ∧ k < f x+4 ∧ z = 2^(k+1)*x ∧
        3*resets 1 z = 3 ∧ (∀ t < k+1, x < citer t z) ∧
        ∀ t, citer (t+(k+1)) z = citer t x := by
    by_cases pos : 0 < x
    · obtain ⟨k,y,lo,hi,eq,_,_,s,e,u⟩ := exact_suffix x (f x) pos
      exact ⟨2*y,fun _ => ⟨k,lo,hi,by rw [eq,pow_succ',mul_assoc],s,e,u⟩⟩
    · exact ⟨0,fun h => (pos h).elim⟩
  choose g hg using ex
  refine ⟨g,hg,?_,?_⟩
  · intro all x odd
    obtain ⟨k,_,_,eq,_⟩ := hg x (by omega)
    have : 0 < x := by omega
    exact all _ (by rw [eq]; positivity)
  intro solve n pos
  obtain ⟨a,x,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd pos.ne'
  obtain ⟨m,hm⟩ := odd
  obtain ⟨k,_,_,_,_,early,tail⟩ := hg x (by omega)
  obtain ⟨t,hit⟩ := solve x (by omega)
  have le : k+1 ≤ t := by
    by_contra! lt
    have := early t lt
    omega
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le le
  exact ⟨u+a,by rw [eq,← citer_add,strip,← tail,add_comm u,← hu,hit]⟩
#print axioms sparse_test

/-! ## 未命中轨道的漂移与三类轨道判别 -/

private theorem small_hit (x : ℕ) (p : 0 < x) (h : x < 64) : ∃ t < 130, citer t x = 1 := by
  have test : ∀ n : Fin 64, n.val = 0 ∨ (List.range 130).any (fun t => decide (citer t n.val = 1)) = true := by decide +kernel
  have v := (test ⟨x,h⟩).resolve_left (by exact p.ne')
  simp only [List.any_eq_true,decide_eq_true_eq] at v
  obtain ⟨t,lt,e⟩ := v
  exact ⟨t,List.mem_range.mp lt,e⟩
private theorem step_bound {y : ℕ} (big : 64 ≤ y) :
    16*log ((y:ℝ)+1)+27*(log 3-log 2) ≤ 16*log (2*y+1) := by
  have h : (64:ℝ) ≤ y := by exact_mod_cast big
  have a := pow_le_pow_left₀ (by positivity : 0 ≤ 129*((y:ℝ)+1)) (show 129*((y:ℝ)+1) ≤ 65*(2*y+1) by linarith) 16
  rw [mul_pow,mul_pow] at a
  have b : ((y:ℝ)+1)^16*3^27 ≤ (2*y+1)^16*2^27 := by linarith [show (0:ℝ) ≤ (2*y+1)^16 by positivity]
  have v := log_le_log (by positivity) b
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,log_pow] at v
  push_cast at v
  linarith

private theorem cost {x o s y : ℕ} (w : Walk x o s y) (pos : 0 < x)
    (avoid : ∀ t < 2*o+s+130, citer t x ≠ 1) :
    16*log ((y:ℝ)+1) + 27*s*(log 3-log 2) ≤ 16*log ((x:ℝ)+1) + 16*o*(log 3-log 2) := by
  induction w with
  | done => simp
  | @odd x o s y odd _ ih =>
    have e : citer 2 x = (3*x+1)/2 := by simp [citer,collatz,show x%2 ≠ 0 by omega,show (3*x+1)%2=0 by omega]
    have h := ih (by omega) (fun t ht => by rw [← e,citer_add]; exact avoid _ (by omega))
    have a : 2*(((3*x+1)/2:ℕ):ℝ)+2 = 3*((x:ℝ)+1) := by exact_mod_cast (show 2*((3*x+1)/2)+2=3*(x+1) by omega)
    have b := congrArg log (show 2*((((3*x+1)/2:ℕ):ℝ)+1) = 3*((x:ℝ)+1) by linarith)
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at b
    push_cast; linarith only [h,b]
  | @even x o s y even _ ih =>
    have e : citer 1 x = x/2 := by simp [citer,collatz,even]
    have av : ∀ t < 2*o+s+130, citer t (x/2) ≠ 1 := fun t ht => by rw [← e,citer_add]; exact avoid _ (by omega)
    have h := ih (by omega) av
    have big : 64 ≤ x/2 := by
      by_contra! lt
      obtain ⟨t,ht,hit⟩ := small_hit _ (by omega) lt
      exact av t (by omega) hit
    have b := step_bound big
    rw [show 2*((x/2:ℕ):ℝ)+1 = (x:ℝ)+1 by exact_mod_cast (show 2*(x/2)+1=x+1 by omega)] at b
    push_cast; linarith only [h,b]

/-- 对前缀及其后 129 步内都避开 1 的正轨道，重置计数满足统一线性界。 -/
theorem drift_cap {x o s y : ℕ} (w : Walk x o s y) (pos : 0 < x)
    (avoid : ∀ t < 2*o+s+130, citer t x ≠ 1) : 16*resets (o+s) x ≤ 5*s+70 := by
  have py : 0 < y := w.standard.1 ▸ CycleMinimal.citer_pos x pos (2*o+s)
  have a := (phase_log x pos).1
  have b := (phase_log y py).2
  have g := cost w pos avoid
  have one : (1:ℝ) ≤ x := by exact_mod_cast pos
  have h := log_le_log (by positivity) (show (x:ℝ)+1 ≤ 2*x by linarith)
  rw [log_mul (by positivity) (by positivity)] at h
  have u := log_le_log (by positivity) (show (y:ℝ) ≤ y+1 by linarith)
  have eq : (dfind 3 (2*y):ℝ) + 2*s = dfind 3 (2*x) + (o:ℝ) + resets (o+s) x := by
    exact_mod_cast index_balance w pos
  have d := congrArg (fun z : ℝ => z*(log 3-log 2)) eq
  have q := log_lt_log (by positivity) (show (2:ℝ)^87 < 3^55 by norm_num)
  rw [log_pow,log_pow] at q
  push_cast at q
  by_contra! bad
  have m : 5*(s:ℝ)+71 ≤ 16*resets (o+s) x := by exact_mod_cast (show 5*s+71 ≤ 16*resets (o+s) x by omega)
  have v := mul_le_mul_of_nonneg_right m (sub_nonneg.mpr (log_le_log (by norm_num) (by norm_num : (2:ℝ) ≤ 3)))
  linarith only [a,b,g,h,u,d,q,v]
#print axioms drift_cap

/-- 无需随机或无重复假设：若持续不命中，分数至少每 16 次折半净损失一分（允许固定初始误差）。 -/
theorem negative_score {x o s y : ℕ} (w : Walk x o s y) (pos : 0 < x)
    (avoid : ∀ t, citer t x ≠ 1) (B : ℕ) (large : 16*B+210 ≤ s) :
    3*resets (o+s) x + B ≤ s := by
  have := drift_cap w pos (fun t _ => avoid t)
  omega

/-- 对任何不经过 1 的闭路，不需要端点误差。 -/
theorem closed_drift {x o s : ℕ} (w : Walk x o s x) (pos : 0 < x)
    (avoid : ∀ t, citer t x ≠ 1) : 16*resets (o+s) x ≤ 5*s := by
  have h := cost w pos (fun t _ => avoid t)
  have d : 0 < log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have g : 27*(s:ℝ) ≤ 16*o := by
    apply le_of_mul_le_mul_right _ d
    linarith only [h]
  have n : 27*s ≤ 16*o := by exact_mod_cast g
  have := index_balance w pos
  omega
#print axioms closed_drift
#print axioms negative_score

/-- 只要求分数在任意晚的折半长度上回到某个固定下界。 -/
theorem hit_iff_score_returns {x : ℕ} (pos : 0 < x) :
    (∃ t, citer t x = 1) ↔ ∃ B : ℕ, ∀ N : ℕ, ∃ o s y, N ≤ s ∧ Walk x o s y ∧
      s ≤ 3*resets (o+s) x+B := by
  constructor
  · rintro ⟨t,hit⟩
    obtain ⟨o,s,w⟩ := reach_walk t x hit
    refine ⟨s,fun N => ?_⟩
    have u := extend_one w N
    refine ⟨_,_,_,by exact Nat.le_add_left N s,u,?_⟩
    have := index_balance w pos
    have := index_balance u pos
    omega
  rintro ⟨B,h⟩
  by_contra! avoid
  obtain ⟨o,s,y,le,w,hb⟩ := h (16*(B+1)+210)
  have := negative_score w pos avoid (B+1) le
  omega
#print axioms hit_iff_score_returns

private theorem chain_walk {x o s y a b z : ℕ} (w : Walk x o s y) (v : Walk y a b z) :
    Walk x (o+a) (s+b) z := by
  induction w with
  | done => simpa using v
  | odd h _ ih => rw [Nat.succ_add]; exact .odd h (ih v)
  | even h _ ih => rw [Nat.succ_add]; exact .even h (ih v)

private theorem loop_exists {x : ℕ} (bound : ∃ C, ∀ t, citer t x ≤ C) :
    ∃ a b y o s, Walk x a b y ∧ Walk y o s y ∧ 0 < s := by
  choose steps f hf using (blocks 1)
  let u := fun i : ℕ => f^[i] x
  have seg (i d : ℕ) : ∃ o, Walk (u i) o d (u (i+d)) := by
    induction d with
    | zero => exact ⟨0,.done _⟩
    | succ d ih =>
      obtain ⟨o,w⟩ := ih
      have v := chain_walk w (hf (u (i+d)))
      rw [← Nat.add_assoc]
      unfold u at *
      rw [Function.iterate_succ_apply']
      exact ⟨_,v⟩
  obtain ⟨C,h⟩ := bound
  have cap (i : ℕ) : u i < C+1 := by
    obtain ⟨o,w⟩ := seg 0 i
    rw [zero_add] at w
    exact Nat.lt_succ_of_le (w.standard.1 ▸ h (2*o+i) : u i ≤ C)
  obtain ⟨i,j,ne,same⟩ := Finite.exists_ne_map_eq_of_infinite (fun n => (⟨u n,cap n⟩ : Fin (C+1)))
  have e : u i = u j := congrArg Fin.val same
  wlog lt : i < j generalizing i j
  · exact this j i ne.symm same.symm e.symm (by omega)
  obtain ⟨a,p⟩ := seg 0 i
  obtain ⟨o,q⟩ := seg i (j-i)
  rw [zero_add] at p
  rw [Nat.add_sub_of_le lt.le,← e] at q
  exact ⟨a,i,u i,o,j-i,p,q,by omega⟩

private theorem loop_gap {x o s : ℕ} (w : Walk x o s x) (pos : 0 < x) (hs : 0 < s) :
    0 < (resets (o+s) x:ℝ) - resetRate*s := by
  have h := index_balance w pos
  have e : (resets (o+s) x:ℝ) + o = 2*s := by exact_mod_cast (show resets (o+s) x + o = 2*s by omega)
  have d : 0 < log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have p : 0 < log 2 := log_pos (by norm_num)
  have goal : (o:ℝ)*(log 3-log 2) < log 2*s := by
    by_cases ho : o=0
    · rw [ho,Nat.cast_zero,zero_mul]; positivity
    have ev : countEven (2*o+s) x=o+s := by have := count_add x (2*o+s);have := w.standard.2;omega
    have v := (cycle_window (L:=1) (by decide) (fun t => CycleMinimal.citer_pos x pos t)
      (by omega : 0 < 2*o+s) w.standard.1 (by rw [w.standard.2]; omega)).1
    rw [ev,w.standard.2,ratio] at v
    push_cast at v
    have u := (div_lt_div_iff₀ p (by positivity : 0 < (o:ℝ))).mp v
    linarith only [u]
  unfold resetRate
  rw [sub_mul,div_mul_eq_mul_div]
  have b := (lt_div_iff₀ d).mpr goal
  linarith only [b,e]

private theorem traverse {x o s : ℕ} (w : Walk x o s x) (k : ℕ) : Walk x (k*o) (k*s) x := by
  induction k with
  | zero => simpa using Walk.done x
  | succ k ih => rw [Nat.succ_mul,Nat.succ_mul]; exact chain_walk ih w

/-- 重置计数相对于无理斜率的正偏差无上界，当且仅当标准轨道有界。 -/
theorem bounded_iff_positive_excess {x : ℕ} (pos : 0 < x) :
    (∃ C, ∀ t, citer t x ≤ C) ↔ ∀ B : ℝ, ∃ o s y, Walk x o s y ∧
      B < (resets (o+s) x:ℝ) - resetRate*s := by
  constructor
  · intro bound B
    obtain ⟨a,b,y,o,s,p,w,hs⟩ := loop_exists bound
    have py : 0 < y := p.standard.1 ▸ CycleMinimal.citer_pos x pos (2*a+b)
    have g := loop_gap w py hs
    obtain ⟨k,hk⟩ := exists_nat_gt ((B+resetRate*b)/((resets (o+s) y:ℝ)-resetRate*s))
    have v := (div_lt_iff₀ g).mp hk
    have u := chain_walk p (traverse w k)
    refine ⟨_,_,_,u,?_⟩
    have eq : resets (a+k*o+(b+k*s)) x = resets (a+b) x + k*resets (o+s) y := by
      have m := congrArg (fun n => k*n) (index_balance w py)
      simp only [mul_add] at m
      have := index_balance p pos
      have := index_balance u pos
      rw [show k*(2*s)=2*(k*s) by ring] at m
      omega
    rw [eq]
    push_cast
    linarith only [v,Nat.cast_nonneg (α:=ℝ) (resets (a+b) x)]
  intro unbounded
  apply bounded_of_repeat
  intro inj
  obtain ⟨o,s,y,w,h⟩ := unbounded ((221*2^181 + log 3)/(log 3-log 2))
  exact h.not_ge ((le_abs_self _).trans (discrepancy w pos inj))
#print axioms bounded_iff_positive_excess

/-- 单一尺度上检测有界性：一次越界就足够。 -/
theorem bounded_iff_one_crossing {x : ℕ} (pos : 0 < x) :
    (∃ C, ∀ t, citer t x ≤ C) ↔ ∃ o s y, Walk x o s y ∧
      (221*2^181 + log 3)/(log 3-log 2) < (resets (o+s) x:ℝ) - resetRate*s := by
  constructor
  · intro h; exact (bounded_iff_positive_excess pos).mp h _
  rintro ⟨o,s,y,w,h⟩
  apply bounded_of_repeat
  intro inj
  exact h.not_ge ((le_abs_self _).trans (discrepancy w pos inj))

/-- 两条直线之间的轨道恰为进入非平凡周期的轨道。 -/
theorem trapped_iff_band {x : ℕ} (pos : 0 < x) :
    ((∃ C, ∀ t, citer t x ≤ C) ∧ (∀ t, citer t x ≠ 1)) ↔
    (∀ B : ℝ, ∃ o s y, Walk x o s y ∧ B < (resets (o+s) x:ℝ) - resetRate*s) ∧
    (∀ o s y, Walk x o s y → 16*resets (o+s) x ≤ 5*s+70) := by
  rw [bounded_iff_positive_excess pos]
  apply and_congr_right
  intro _
  constructor
  · intro avoid o s y w; exact drift_cap w pos (fun t _ => avoid t)
  intro cap t hit
  obtain ⟨o,s,w⟩ := reach_walk t x hit
  have u := extend_one w (s+10)
  have := cap _ _ _ u
  have := index_balance u pos
  have := index_balance w pos
  omega
#print axioms trapped_iff_band

/-! ## 局部偏差、最小重置数与固定窗口 -/

private theorem phase_pair (x y : ℕ) (px : 0 < x) (py : 0 < y) :
    (dfind 3 (2*y):ℝ)*(log 3-log 2)-log y - ((dfind 3 (2*x):ℝ)*(log 3-log 2)-log x)
      ≤ log 3-log 2 + (y:ℝ)⁻¹ := by
  let i := dfind 3 (2*x)
  let j := dfind 3 (2*y)
  have a : 2*x+1 ≤ D 3 i := dfind_spec 3 _ (by decide)
  have b : D 3 j ≤ 3*y := D_dfind_le_qmul 3 _ (by decide) py
  have e := D_three_recover i j
  have f := D_three_recover j i
  rw [add_comm j i] at f
  have h := (Nat.le_div_iff_mul_le (by positivity : 0<3^j)).mp e.ge
  have g := (Nat.div_lt_iff_lt_mul (by positivity : 0<3^i)).mp (Nat.lt_succ_of_le f.le)
  have low := Nat.mul_le_mul_right (2^i) ((Nat.mul_le_mul_right (3^j) a).trans h)
  have hi := Nat.mul_lt_mul_of_pos_right (g.trans_le (Nat.mul_le_mul_right (3^i) (Nat.succ_le_succ b))) (by positivity : 0<2^j)
  have u : 2*x*3^j*2^i ≤ (3*y+1)*3^i*2^j := by
    nlinarith only [low,hi,show 0 ≤ 3^j*2^i by omega]
  have m := log_le_log (by positivity) (show (2:ℝ)*x*3^j*2^i ≤ (3*y+1)*3^i*2^j by exact_mod_cast u)
  have n := log_le_sub_one_of_pos (show (0:ℝ)<(3*y+1)/(3*y:ℝ) by positivity)
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at n
  have v : (3*(y:ℝ)+1)/(3*y)-1 ≤ (y:ℝ)⁻¹ := by
    field_simp
    linarith
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,log_pow] at m
  change (j:ℝ)*(log 3-log 2)-log y - ((i:ℝ)*(log 3-log 2)-log x) ≤ _
  linarith only [m,n,v]

theorem local_error {x o s y : ℕ} (w : Walk x o s y) (pos : 0 < x) :
    |(resets (o+s) x:ℝ) - resetRate*s| ≤ 1 +
      (∑ i ∈ range (2*o+s+1), (citer i x:ℝ)⁻¹)/(log 3-log 2) := by
  have py : 0 < y := by
    rw [← w.standard.1]
    exact CycleMinimal.citer_pos _ pos _
  have bal : (dfind 3 (2*y):ℝ) + 2*s = dfind 3 (2*x) + (o:ℝ) + resets (o+s) x := by
    exact_mod_cast index_balance w pos
  have b := congrArg (fun z : ℝ => z*(log 3-log 2)) bal
  have d : 0 < log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have eq : ((resets (o+s) x:ℝ) - resetRate*s)*(log 3-log 2) =
      ((resets (o+s) x:ℝ)-2*s)*(log 3-log 2)+s*log 2 := by
    unfold resetRate
    field_simp
    ring
  rw [← sub_le_iff_le_add',le_div_iff₀ d,sub_mul,one_mul]
  have id (v : ℝ) : |v| * (log 3-log 2) = |v * (log 3-log 2)| := by rw [abs_mul,abs_of_pos d]
  rw [id,eq,sub_le_iff_le_add,abs_le]
  have a := phase_pair x y pos py
  have u := phase_pair y x py pos
  obtain ⟨g₁,g₂⟩ := segment_mass w pos py
  have z : (x:ℝ)⁻¹ ≤ ∑ i ∈ range (2*o+s+1), (citer i x:ℝ)⁻¹ := by
    simpa only [citer] using single_le_sum (f:=fun i => (citer i x:ℝ)⁻¹) (fun _ _ => by positivity) (mem_range.mpr (by omega : 0 < 2*o+s+1))
  constructor
  · linarith only [b,u,g₁,z]
  · rw [sum_range_succ,w.standard.1]
    linarith only [b,a,g₂]
#print axioms local_error

theorem tail_error {x : ℕ} (pos : 0 < x) (inj : Function.Injective fun t => citer t x)
    {ε : ℝ} (hp : 0 < ε) : ∃ N, ∀ i ≥ N, ∀ o s y, Walk (citer i x) o s y →
      |(resets (o+s) (citer i x):ℝ) - resetRate*s| < 1+ε := by
  have d : 0 < log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  let f := fun t => (citer t x:ℝ)⁻¹
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_sum_nat_add f).eventually (gt_mem_nhds (mul_pos hp d)))
  refine ⟨N,?_⟩
  intro i hi o s y w
  apply lt_of_le_of_lt (local_error w (CycleMinimal.citer_pos x pos i))
  apply add_lt_add_right
  apply (div_lt_iff₀ d).mpr
  have v : Summable (fun k => f (k+i)) := (reciprocal_summable x inj).comp_injective (i:=fun k => k+i) (by intro a b h; exact Nat.add_right_cancel h)
  simp only [citer_add]
  exact lt_of_le_of_lt (v.sum_le_tsum _ (fun _ _ => by positivity)) (hN i hi)
#print axioms tail_error

private theorem zero_resets {n o y : ℕ} (w : Walk n o 0 y) : resets (o+0) n = 0 := by
  generalize e : 0 = k at w
  induction w with
  | done => rfl
  | @odd n o s y p _ ih =>
    subst s
    change resets (o+1) n = 0
    rw [resets,ite_eq_right (show n%2 ≠ 0 by omega)]
    exact ih rfl
  | even => omega

/-- 任意固定折半长度，所有足够晚的窗口重置次数相差至多一。 -/
theorem eventual_balance {x : ℕ} (pos : 0 < x) (inj : Function.Injective fun t => citer t x)
    (s : ℕ) : ∃ N, ∀ i j, N ≤ i → N ≤ j → ∀ a b y z, Walk (citer i x) a s y →
      Walk (citer j x) b s z → resets (a+s) (citer i x) ≤ resets (b+s) (citer j x) + 1 := by
  by_cases h : s = 0
  · subst s
    exact ⟨0,fun _ _ _ _ _ _ _ _ w v => by rw [zero_resets w,zero_resets v];omega⟩
  let r := resetRate*s
  let m := ⌊r⌋
  have lo : (m:ℝ) < r := by
    refine (Int.floor_le r).lt_of_ne ?_
    intro e
    apply reset_irrational.ne_rational m s
    push_cast
    exact (eq_div_iff (by positivity)).mpr e.symm
  have hi : r < (m:ℝ)+1 := Int.lt_floor_add_one r
  obtain ⟨N,v⟩ := tail_error pos inj (lt_min (sub_pos.mpr lo) (sub_pos.mpr hi))
  refine ⟨N,?_⟩
  intro i j li lj a b y z w u
  have l := (abs_lt.mp (v j lj b s z u)).1
  have g := (abs_lt.mp (v i li a s y w)).2
  have p : ((resets (a+s) (citer i x):ℤ):ℝ) < (m:ℝ)+2 := by
    push_cast
    unfold r at *
    linarith only [g,min_le_right (resetRate*s-m) ((m:ℝ)+1-resetRate*s)]
  have q : (m:ℝ)-1 < ((resets (b+s) (citer j x):ℤ):ℝ) := by
    push_cast
    unfold r at *
    linarith only [l,min_le_left (resetRate*s-m) ((m:ℝ)+1-resetRate*s)]
  norm_cast at p q
  omega
#print axioms eventual_balance

private theorem shifted_lower {x o s y : ℕ} (w : Walk x o s y) :
    3^o*(3*x+1) ≤ 2^(o+s)*(3*y+1) := by
  induction w with
  | done => simp
  | @odd x o s y odd _ ih =>
    rw [show o+1+s=o+s+1 by omega,pow_succ,pow_succ]
    have h := Nat.mul_le_mul_left (3^o) (show 3*(3*x+1) ≤ 2*(3*((3*x+1)/2)+1) by omega)
    nlinarith only [h,ih]
  | @even x o s y even _ ih =>
    rw [← add_assoc,pow_succ]
    have h := Nat.mul_le_mul_left (3^o) (show 3*x+1 ≤ 2*(3*(x/2)+1) by omega)
    nlinarith only [h,ih]
private theorem shift_pair (x y : ℕ) (px : 0 < x) (py : 0 < y) :
    (dfind 3 (2*y):ℝ)*(log 3-log 2)-log (3*y+1) - ((dfind 3 (2*x):ℝ)*(log 3-log 2)-log (3*x+1))
      < log 3-log 2 := by
  let i := dfind 3 (2*x)
  let j := dfind 3 (2*y)
  have a : 2*x+1 ≤ D 3 i := dfind_spec 3 _ (by decide)
  have b : D 3 j ≤ 3*y := D_dfind_le_qmul 3 _ (by decide) py
  have e := D_three_recover i j
  have f := D_three_recover j i
  rw [add_comm j i] at f
  have h := (Nat.le_div_iff_mul_le (by positivity : 0<3^j)).mp e.ge
  have g := (Nat.div_lt_iff_lt_mul (by positivity : 0<3^i)).mp (Nat.lt_succ_of_le f.le)
  have low := Nat.mul_le_mul_right (2^i) ((Nat.mul_le_mul_right (3^j) a).trans h)
  have hi := Nat.mul_lt_mul_of_pos_right (g.trans_le (Nat.mul_le_mul_right (3^i) (Nat.succ_le_succ b))) (by positivity : 0<2^j)
  have u : (2*(3*x+1))*3^j*2^i < (3*(3*y+1))*3^i*2^j := by
    nlinarith only [low,hi,show 0 ≤ 3^j*2^i by omega]
  have m := log_lt_log (by positivity) (show (2:ℝ)*(3*x+1)*3^j*2^i < 3*(3*y+1)*3^i*2^j by exact_mod_cast u)
  repeat rw [log_mul (by positivity) (by positivity)] at m
  repeat rw [log_pow] at m
  change (j:ℝ)*(log 3-log 2)-log (3*y+1) - ((i:ℝ)*(log 3-log 2)-log (3*x+1)) < _
  linarith only [m]

theorem strict_lower {x o s y : ℕ} (w : Walk x o s y) (pos : 0 < x) :
    resetRate*s < (resets (o+s) x:ℝ) + 1 := by
  have py : 0 < y := by
    rw [← w.standard.1]
    exact CycleMinimal.citer_pos _ pos _
  have bal : (dfind 3 (2*y):ℝ) + 2*s = dfind 3 (2*x) + (o:ℝ) + resets (o+s) x := by
    exact_mod_cast index_balance w pos
  have b := congrArg (fun z : ℝ => z*(log 3-log 2)) bal
  have d : 0 < log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have eq : ((resets (o+s) x:ℝ) - resetRate*s)*(log 3-log 2) =
      ((resets (o+s) x:ℝ)-2*s)*(log 3-log 2)+s*log 2 := by
    unfold resetRate
    field_simp
    ring
  have a := shift_pair y x py pos
  have m := log_le_log (by positivity) (show (3:ℝ)^o*(3*x+1) ≤ 2^(o+s)*(3*y+1) by exact_mod_cast shifted_lower w)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow,log_pow] at m
  push_cast at m
  apply lt_of_mul_lt_mul_right _ d.le
  linarith only [m,b,eq,a]
#print axioms strict_lower

private theorem dyadic_walk (s x : ℕ) : Walk (2^s*x) 0 s x := by
  induction s with
  | zero => simpa using Walk.done x
  | succ s ih =>
    rw [pow_succ',mul_assoc]
    exact .even (by omega) (by rw [show 2*(2^s*x)/2=2^s*x by omega]; exact ih)

private theorem rate_pos : 0 < resetRate := by
  have d : 0 < log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have v := log_lt_log (by positivity) (show (2:ℝ)^3 < 3^2 by norm_num)
  rw [log_pow,log_pow] at v
  push_cast at v
  unfold resetRate
  rw [sub_pos,div_lt_iff₀ d]
  linarith

private theorem rate_nonintegral {s : ℕ} (sp : 0<s) : (⌊resetRate*s⌋₊:ℝ) < resetRate*s := by
  have hp := rate_pos
  refine (Nat.floor_le (by positivity)).lt_of_ne ?_
  intro e
  apply reset_irrational.ne_rational (⌊resetRate*s⌋₊:ℤ) s
  rw [Int.cast_natCast,Int.cast_natCast,eq_div_iff (by positivity)]
  exact e.symm

theorem reset_floor {x o s y : ℕ} (w : Walk x o s y) (pos : 0 < x) :
    ⌊resetRate*s⌋₊ ≤ resets (o+s) x := by
  have p := rate_pos
  have h := strict_lower w pos
  have := (Nat.floor_lt (by positivity : 0 ≤ resetRate*s) (n:=resets (o+s) x+1)).mpr (by push_cast; exact h)
  omega

/-- 固定折半长度后，命中下界所需的额外指数有统一上界，与终点和起始指数无关。 -/
theorem floor_wait (s : ℕ) : ∃ B : ℕ, ∀ x N : ℕ, 0<x → ∃ k ≥ N, k ≤ N+B ∧
    resets s (2^s*(2^k*x)) = ⌊resetRate*s⌋₊ := by
  let m := ⌊resetRate*s⌋₊+1
  have gap : 0 < (m:ℝ) - resetRate*s := by
    unfold m; push_cast; exact sub_pos.mpr (Nat.lt_floor_add_one _)
  obtain ⟨n,hn⟩ := exists_nat_gt ((log 3/(log 3-log 2))/((m:ℝ)-resetRate*s))
  refine ⟨n*s,fun x N pos => ?_⟩
  by_contra! bad
  have lo (i : ℕ) (le : i≤n) : i*m ≤ resets (i*s) (2^(i*s)*(2^N*x)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      specialize ih (by omega)
      have cap := Nat.mul_le_mul_right s (show i≤n by omega)
      let y := 2^(i*s)*(2^N*x)
      have h := bad (i*s+N) (by omega) (by omega)
      rw [pow_add,mul_assoc (2^(i*s))] at h
      have v := dyadic_walk s y
      have q := reset_floor v (by unfold y; positivity)
      rw [zero_add] at q
      have z : m ≤ resets s (2^s*y) := by unfold m y at *; omega
      have a := index_balance v (by unfold y; positivity)
      have b := index_balance (dyadic_walk (i*s) (2^N*x)) (by positivity)
      have u := index_balance (dyadic_walk ((i+1)*s) (2^N*x)) (by positivity)
      rw [Nat.succ_mul i s,add_comm (i*s),pow_add,mul_assoc (2^s)] at u
      rw [Nat.succ_mul i m,Nat.succ_mul i s,add_comm (i*s),pow_add,mul_assoc (2^s)]
      simp only [zero_add] at a b u
      unfold y at *; omega
  have d : 0 < log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have big := (div_lt_iff₀ gap).mp hn
  have a := (phase_log (2^N*x) (by positivity)).2
  have b := (phase_log (2^(n*s)*(2^N*x)) (by positivity)).1
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,log_mul (by positivity) (by positivity),log_pow] at b
  have v := index_balance (dyadic_walk (n*s) (2^N*x)) (by positivity)
  rw [zero_add] at v
  have h : (dfind 3 (2*(2^(n*s)*(2^N*x))):ℝ) + n*(m:ℝ) ≤ dfind 3 (2*(2^N*x)) + 2*(n:ℝ)*s := by
    rw [mul_assoc]; exact_mod_cast (show dfind 3 (2*(2^(n*s)*(2^N*x))) + n*m ≤ dfind 3 (2*(2^N*x)) + 2*(n*s) by have := lo n le_rfl; omega)
  have z := mul_le_mul_of_nonneg_right h d.le
  unfold resetRate at big
  field_simp at big
  rw [Nat.cast_mul] at b
  linarith only [big,a,b,z]
#print axioms floor_wait

/-- 每条正整数轨道前面，任意远处都能插入恰好达到理论下界的纯折半段。 -/
theorem floor_attained (s x N : ℕ) (pos : 0 < x) :
    ∃ k ≥ N, resets s (2^s*(2^k*x)) = ⌊resetRate*s⌋₊ := by
  obtain ⟨_,b⟩ := floor_wait s
  obtain ⟨k,l,_,e⟩ := b x N pos
  exact ⟨k,l,e⟩
#print axioms floor_attained

/-- 即使要求前 s 次单独折半的计数正好取全局最小值，仍须处理每条正整数轨道。 -/
theorem collatz_iff_floor (s : ℕ) :
    (∀ x : ℕ, 0 < x → ∃ t, citer t x = 1) ↔
    ∀ y : ℕ, 0 < y → resets s (2^s*y) = ⌊resetRate*s⌋₊ → ∃ t, citer t (2^s*y) = 1 := by
  constructor
  · intro all y pos _; exact all _ (by positivity)
  intro h x pos
  obtain ⟨k,_,e⟩ := floor_attained s x 0 pos
  obtain ⟨t,hit⟩ := h (2^k*x) (by positivity) e
  rw [← mul_assoc,← pow_add] at hit
  have le : s+k ≤ t := by
    by_contra! lt
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le lt.le
    rw [hd,pow_add,mul_assoc,strip] at hit
    have := lt_mul_of_one_lt_left pos (one_lt_pow₀ (by decide : 1 < 2) (by omega : d ≠ 0))
    omega
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le le
  rw [hu,add_comm (s+k),← citer_add,strip] at hit
  exact ⟨u,hit⟩
#print axioms collatz_iff_floor

private theorem resets_add {x o s y a b z : ℕ} (w : Walk x o s y) (v : Walk y a b z) (p : 0 < x) :
    resets (o+a+(s+b)) x = resets (o+s) x + resets (a+b) y := by
  have py : 0 < y := w.standard.1 ▸ CycleMinimal.citer_pos x p (2*o+s)
  have := index_balance w p
  have := index_balance v py
  have := index_balance (chain_walk w v) p
  omega


private theorem force_minimum {x s n : ℕ} (pos : 0 < x)
    (cap : ∀ o y, Walk x o (n*s) y → resets (o+n*s) x < n*(⌊resetRate*s⌋₊+1)) :
    ∃ j < n, ∃ a z o y, Walk x a (j*s) z ∧ Walk z o s y ∧ resets (o+s) z = ⌊resetRate*s⌋₊ := by
  by_contra! bad
  let m := ⌊resetRate*s⌋₊+1
  have aux (k : ℕ) (le : k ≤ n) : ∃ o y, Walk x o (k*s) y ∧ k*m ≤ resets (o+k*s) x := by
    induction k with
    | zero => exact ⟨0,x,by simpa using Walk.done x,by simp⟩
    | succ k ih =>
      obtain ⟨a,z,p,lo⟩ := ih (by omega)
      obtain ⟨b,y,q⟩ := blocks s z
      have pz : 0 < z := p.standard.1 ▸ CycleMinimal.citer_pos x pos (2*a+k*s)
      have h : m ≤ resets (b+s) z := by
        have := bad k le a z b y p q
        have := reset_floor q pz
        unfold m; omega
      rw [Nat.succ_mul k s,Nat.succ_mul k m]
      exact ⟨_,_,chain_walk p q,by rw [resets_add p q pos]; exact Nat.add_le_add lo h⟩
  obtain ⟨a,y,w,lo⟩ := aux n le_rfl
  exact (cap a y w).not_ge lo
/-- 统一上界：每条无重复轨道上，至多检查 n 个相邻的不重叠块就能找到最小值。 -/
theorem minimum_deadline {x s n : ℕ} (pos : 0 < x) (inj : Function.Injective fun t => citer t x)
    (large : (221*2^181 + Real.log 3)/(Real.log 3-Real.log 2) <
      n*((⌊resetRate*s⌋₊:ℝ)+1-resetRate*s)) :
    ∃ j < n, ∃ a z o y, Walk x a (j*s) z ∧ Walk z o s y ∧ resets (o+s) z = ⌊resetRate*s⌋₊ := by
  apply force_minimum pos
  intro a y w
  have d := (abs_le.mp (discrepancy w pos inj)).2
  by_contra! lo
  have u : (n:ℝ)*((⌊resetRate*s⌋₊:ℝ)+1) ≤ resets (a+n*s) x := by exact_mod_cast lo
  push_cast at d
  linarith only [d,large,u]
#print axioms minimum_deadline
private theorem minimum_window {x : ℕ} (pos : 0 < x) (inj : Function.Injective fun t => citer t x)
    (s : ℕ) : ∃ i o y, Walk (citer i x) o s y ∧ resets (o+s) (citer i x) = ⌊resetRate*s⌋₊ := by
  let m := ⌊resetRate*s⌋₊+1
  have gap : 0 < (m:ℝ)-resetRate*s := by
    unfold m;push_cast;exact sub_pos.mpr (Nat.lt_floor_add_one _)
  obtain ⟨n,h⟩ := exists_nat_gt (((221*2^181 + Real.log 3)/(Real.log 3-Real.log 2))/((m:ℝ)-resetRate*s))
  have b := (div_lt_iff₀ gap).mp h
  unfold m at b
  push_cast at b
  obtain ⟨j,_,a,z,o,y,p,q,v⟩ := minimum_deadline (s:=s) (n:=n) pos inj b
  exact ⟨2*a+j*s,o,y,by rw [p.standard.1];exact ⟨q,v⟩⟩

private theorem prefix_excess {x o s y a b z : ℕ} (p : Walk x o s y) (q : Walk x a b z)
    (pos : 0 < x) (lt : s < b) :
    (resets (o+s) x:ℝ)-resetRate*s < (resets (a+b) x:ℝ)-resetRate*b+1 := by
  induction p generalizing a b with
  | done =>
    have := strict_lower q pos
    simp only [resets,Nat.cast_zero,mul_zero,sub_zero]
    linarith
  | @odd x o s y h _ ih =>
    cases q with
    | done => omega
    | even => omega
    | @odd _ a b _ _ v =>
      rw [show o+1+s=o+s+1 by omega,show a+1+b=a+b+1 by omega,resets,resets,ite_eq_right (by omega),ite_eq_right (by omega)]
      exact ih v (by omega) lt
  | @even x o s y h _ ih =>
    cases q with
    | done => omega
    | odd => omega
    | @even _ a b _ _ v =>
      have u := ih v (by omega) (by omega)
      rw [← add_assoc,← add_assoc a,resets,resets,ite_eq_left h,ite_eq_left h]
      push_cast
      linarith only [u]

private theorem blocked_length {x : ℕ} (pos : 0 < x) (bound : ∃ C, ∀ t, citer t x ≤ C) :
    ∃ L, ∀ s ≥ L, ∀ i o y, Walk (citer i x) o s y → ⌊resetRate*s⌋₊ < resets (o+s) (citer i x) := by
  obtain ⟨C,cap⟩ := bound
  have ex (z : ℕ) : ∃ b, (∃ t, citer t x = z) → ∃ a y, Walk z a b y ∧
      1 < (resets (a+b) z:ℝ)-resetRate*b := by
    by_cases h : ∃ t, citer t x = z
    · obtain ⟨i,rfl⟩ := h
      obtain ⟨a,b,y,w,v⟩ := (bounded_iff_positive_excess (CycleMinimal.citer_pos x pos i)).mp
        ⟨C,fun t => by rw [citer_add]; exact cap _⟩ 1
      exact ⟨b,fun _ => ⟨a,y,w,v⟩⟩
    · exact ⟨0,fun g => (h g).elim⟩
  choose f hf using ex
  refine ⟨(range (C+1)).sup f + 1,?_⟩
  intro s large i o y w
  have u := Finset.le_sup (s:=range (C+1)) (f:=f) (mem_range.mpr (Nat.lt_succ_of_le (cap i)))
  obtain ⟨a,z,p,v⟩ := hf (citer i x) ⟨i,rfl⟩
  have h := prefix_excess p w (CycleMinimal.citer_pos x pos i) (by omega)
  have hp := rate_pos
  exact (Nat.floor_lt (by positivity)).mpr (by linarith only [v,h])

/-- 从同一条轨道能否见到每个长度的全局最小值，精确区分无界与有界。 -/
theorem unbounded_iff_minima {x : ℕ} (pos : 0 < x) :
    (¬ ∃ C, ∀ t, citer t x ≤ C) ↔
    ∀ s, ∃ i o y, Walk (citer i x) o s y ∧ resets (o+s) (citer i x) = ⌊resetRate*s⌋₊ := by
  constructor
  · intro h; exact minimum_window pos (by by_contra ne;exact h (bounded_of_repeat ne))
  intro all bound
  obtain ⟨L,h⟩ := blocked_length pos bound
  obtain ⟨i,o,y,w,e⟩ := all L
  exact (h L le_rfl i o y w).ne e.symm
#print axioms unbounded_iff_minima

/-- 不排除非平凡周期；给定非命中假设，显式保证一个最小窗口。 -/
theorem forced_windows {x s n : ℕ} (pos : 0 < x) (avoid : ∀ t, citer t x ≠ 1)
    (gap : 5*(n*s)+70 < 16*(n*(⌊resetRate*s⌋₊+1))) :
    ∃ j < n, ∃ a z o y, Walk x a (j*s) z ∧ Walk z o s y ∧ resets (o+s) z = ⌊resetRate*s⌋₊ := by
  apply force_minimum pos
  intro o y w
  have h := drift_cap w pos (fun t _ => avoid t)
  omega

private theorem floor38 : ⌊resetRate*38⌋₊ = 11 := by
  have d : 0 < log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have p := log_lt_log (by positivity) (show (2:ℝ)^103 < 3^65 by norm_num)
  have q := log_lt_log (by positivity) (show (3:ℝ)^64 < 2^102 by norm_num)
  rw [log_pow,log_pow] at p q
  push_cast at p q
  apply Nat.floor_eq_iff (by have := rate_pos; positivity) |>.mpr
  norm_num
  unfold resetRate
  constructor <;> field_simp <;> linarith

/-- 从每个未命中轨道的任意一点起，在 36 个 38 折半块内必有恰好 11 次重置的一块。 -/
theorem forced38 {x : ℕ} (pos : 0 < x) (avoid : ∀ t, citer t x ≠ 1) :
    ∃ j < 36, ∃ a z o y, Walk x a (j*38) z ∧ Walk z o 38 y ∧ resets (o+38) z = 11 := by
  have h : ⌊resetRate*(38:ℕ)⌋₊ = 11 := by simpa using floor38
  rw [← h]
  apply forced_windows pos avoid
  rw [h]; decide
#print axioms forced38

/-- 固定长度 38 即可判别，无须对所有长度或周期的额外假设。 -/
theorem hit_iff_no_eleven {x : ℕ} (pos : 0 < x) :
    (∃ t, citer t x = 1) ↔ ∃ i, ¬ ∃ j < 36, ∃ a z o y,
      Walk (citer i x) a (j*38) z ∧ Walk z o 38 y ∧ resets (o+38) z = 11 := by
  constructor
  · rintro ⟨t,e⟩
    refine ⟨t,?_⟩
    rw [e]
    rintro ⟨j,_,a,z,o,y,p,q,eq⟩
    have loop {u b s v : ℕ} (w : Walk u b s v) (h : u=1 ∨ u=2) :
        (v=1 ∨ v=2) ∧ resets (b+s) u = s := by
      induction w with
      | done => exact ⟨h,rfl⟩
      | @odd u b s v odd _ ih =>
        have e : u=1 := by omega
        subst u
        rw [show b+1+s=b+s+1 by omega,resets,ite_eq_right (by decide)]
        exact ih (by decide)
      | @even u b s v even _ ih =>
        have e : u=2 := by omega
        subst u
        obtain ⟨k,g⟩ := ih (by decide)
        refine ⟨k,?_⟩
        rw [← add_assoc,resets,ite_eq_left (by decide),ite_eq_left (by decide +kernel),g,add_comm]
    have := (loop q (loop p (by decide)).1).2
    omega
  rintro ⟨i,h⟩
  by_contra! avoid
  apply h
  exact forced38 (CycleMinimal.citer_pos x pos i) (fun t => by rw [citer_add];exact avoid _)
#print axioms hit_iff_no_eleven

/-! ## 赢家位置摆动与任意长增长反例 -/

/-- 三折半零重置块使约瑟夫赢家从前部跳到尾部。 -/
theorem swing {x o y : ℕ} (w : Walk x o 3 y) (pos : 0 < x) (big : 64 ≤ x) (z : resets (o+3) x = 0) :
    729*(1+miss y) ≤ 86*y ∧ 729*x ≤ 256*(2*x+2+miss x) := by
  have py : 0 < y := w.standard.1 ▸ CycleMinimal.citer_pos x pos (2*o+3)
  have h := index_balance w pos
  have a := (move_phase (i:=dfind 3 (2*x)) (j:=dfind 3 (2*y)) (h:=6) w (by omega)).2
  rw [miss_eq pos,miss_eq py] at a
  norm_num at a
  have u := Nat.mul_le_mul_right y (D_dfind_le_qmul 3 x (by decide) pos)
  rw [miss_eq pos] at u
  constructor
  · apply Nat.le_of_mul_le_mul_left _ pos
    nlinarith only [a,u,Nat.mul_le_mul_right y big]
  · apply Nat.le_of_mul_le_mul_left _ py
    nlinarith only [a,show 0 ≤ x*miss y by omega,show 0 ≤ x by omega]

private theorem avoid64 {x : ℕ} (pos : 0 < x) (avoid : ∀ t, citer t x ≠ 1) (i : ℕ) : 64 ≤ citer i x := by
  by_contra! lt
  obtain ⟨t,_,hit⟩ := small_hit _ (CycleMinimal.citer_pos x pos i) lt
  rw [citer_add] at hit
  exact avoid _ hit

/-- 所有可能反例的每 213 次单独折半中，存在三折半的前后摆动。 -/
theorem forced_swing {x : ℕ} (pos : 0 < x) (avoid : ∀ t, citer t x ≠ 1) :
    ∃ j < 71, ∃ a z o y, Walk x a (j*3) z ∧ Walk z o 3 y ∧
      5*J 3 z ≤ z ∧ 7*y ≤ 8*J 3 y := by
  have gap : 5*(71*3)+70 < 16*(71*(⌊resetRate*(3:ℕ)⌋₊+1)) := by omega
  obtain ⟨j,lt,a,z,o,y,p,q,e⟩ := forced_windows pos avoid gap
  have flo : ⌊resetRate*(3:ℕ)⌋₊ = 0 := by
    have d : 0 < log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
    have h := log_lt_log (by positivity) (show (3:ℝ)^5 < 2^8 by norm_num)
    rw [log_pow,log_pow] at h
    push_cast at h
    have hp := rate_pos
    apply Nat.eq_zero_of_le_zero
    apply Nat.le_of_lt_succ
    apply (Nat.floor_lt (by positivity)).mpr
    unfold resetRate
    norm_num; field_simp; linarith
  rw [flo] at e
  have big : 64 ≤ z := p.standard.1 ▸ avoid64 pos avoid (2*a+j*3)
  obtain ⟨u,v⟩ := swing q (by omega) big e
  unfold miss at u v
  exact ⟨j,lt,a,z,o,y,p,q,by omega,by omega⟩
#print axioms forced_swing

/-- 双端约瑟夫条件；只需证明这类起点能到达 1。 -/
def SwingStart (z : ℕ) : Prop :=
  64 ≤ z ∧ 5*J 3 z ≤ z ∧ ∃ o y, Walk z o 3 y ∧ 7*y ≤ 8*J 3 y

theorem collatz_iff_swing :
    (∀ x : ℕ, 0 < x → ∃ t, citer t x = 1) ↔
    ∀ z, SwingStart z → ∃ t, citer t z = 1 := by
  constructor
  · intro all z h;exact all z (lt_of_lt_of_le (by decide) h.1)
  intro all x pos
  by_contra! avoid
  obtain ⟨j,_,a,z,o,y,p,q,front,back⟩ := forced_swing pos avoid
  have big : 64 ≤ z := p.standard.1 ▸ avoid64 pos avoid (2*a+j*3)
  obtain ⟨t,h⟩ := all z ⟨big,front,o,y,q,back⟩
  apply avoid (t+(2*a+j*3))
  rw [← citer_add,p.standard.1,h]
#print axioms collatz_iff_swing

/-- 从前部摆到尾部并不保证这段里人数会下降。 -/
theorem swing_counterexample : SwingStart 71 ∧ Walk 71 6 3 103 ∧
    7*103 ≤ 8*J 3 103 ∧ ∀ t, 0 < t → t ≤ 15 → 71 < citer t 71 := by
  have w : Walk 71 6 3 103 := by
    repeat' first | exact .done _ | refine .odd (by decide) ?_ | refine .even (by decide) ?_
  have h : 7*103 ≤ 8*J 3 103 := by decide +kernel
  refine ⟨⟨by decide,by decide +kernel,6,103,w,h⟩,w,h,?_⟩
  intro t pos le; interval_cases t <;> decide
#print axioms swing_counterexample

private theorem triple_bound {x o y : ℕ} (w : Walk x o 3 y) : x ≤ 8*y := by
  have t := (walk_bounds w).1
  rw [pow_add] at t
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^o)
  nlinarith only [t,Nat.mul_le_mul_right x (Nat.pow_le_pow_left (by decide : 2 ≤ 3) o)]

/-- 起点赢家足够靠前则任意三次单独折半后必靠尾，完全不限制奇数轮数。 -/
theorem front_zero {x o y : ℕ} (w : Walk x o 3 y) (big : 1000 ≤ x)
    (front : 20*J 3 x ≤ x) : resets (o+3) x = 0 := by
  have pos : 0 < x := by omega
  have py : 0 < y := w.standard.1 ▸ CycleMinimal.citer_pos x pos (2*o+3)
  have px := triple_bound w
  let i := dfind 3 (2*x)
  let j := dfind 3 (2*y)
  have high : D 3 j ≤ 3*y := D_dfind_le_qmul 3 _ (by decide) py
  have low : 59*x ≤ 20*D 3 i := by
    unfold i; rw [miss_eq pos]; unfold miss; omega
  have bal := index_balance w pos
  by_contra! bad
  have le : i+o ≤ j+5 := by unfold i j;omega
  let k := j+5-o
  have e : k+o=j+5 := by unfold k;omega
  have m : D 3 i ≤ D 3 k := by
    have h := D_mono_iter 3 (by decide) i (k-i)
    rw [Nat.add_sub_of_le (by omega : i ≤ k)] at h
    exact h
  have a := (move_phase w e).1
  norm_num at a
  have p := Nat.mul_le_mul_right y (low.trans (Nat.mul_le_mul_left 20 m))
  have q := Nat.mul_le_mul_right (x+8) high
  have f : 1000*y ≤ x*y := Nat.mul_le_mul_right y big
  have g : 125*x ≤ x*y := by rw [mul_comm 125];exact Nat.mul_le_mul_left _ (by omega)
  nlinarith only [a,p,q,f,g,big,px]
#print axioms front_zero

/-- 任意余数类内都有任意大的前部起点。 -/
theorem front_residue (M r L : ℕ) (mp : 0 < M) (small : r < M) :
    ∃ x ≥ L, 1000 ≤ x ∧ 20*J 3 x ≤ x ∧ x%M = r := by
  let i := 1000*(M+L+10)
  let d := D 3 (i+1)
  let t := (d+2)/3
  let x := M*(t/M+1)+r
  have u : 1000*(M+L+10)+2 ≤ d := D_ge_succ 3 (by decide) (i+1)
  have v := Nat.mod_add_div t M
  have rem := Nat.mod_lt t mp
  have bounds : t ≤ x ∧ x ≤ t+2*M := by unfold x; rw [mul_add,mul_one];omega
  have b : 3*x-1 ≤ d+6*M+1 ∧ d ≤ 3*x ∧ 2*x < d ∧ 1000 ≤ x ∧ L ≤ x := by
    unfold t at bounds;omega
  have e : d = (3*D 3 i+1)/2 := rfl
  have ix := next_index x i (by omega) b.2.2.1
  refine ⟨x,by omega,by omega,?_,?_⟩
  · rw [J_ow 3 (by decide) x (by omega)]
    change 20*(3*x-D 3 (dfind 3 (2*x))) ≤ x
    rw [ix]; change 20*(3*x-d) ≤ x
    omega
  · unfold x;rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
#print axioms front_residue

theorem front_swing {x : ℕ} (big : 1000 ≤ x) (front : 20*J 3 x ≤ x) : SwingStart x := by
  obtain ⟨o,y,w⟩ := blocks 3 x
  have h := (swing w (by omega) (by omega) (front_zero w big front)).1
  unfold miss at h
  exact ⟨by omega,by omega,o,y,w,by omega⟩

/-- 任意余数类都有任意大的摆动起点。 -/
theorem swing_residue (M r L : ℕ) (mp : 0 < M) (small : r < M) :
    ∃ x ≥ L, SwingStart x ∧ x%M = r := by
  obtain ⟨x,h,b,f,e⟩ := front_residue M r L mp small
  exact ⟨x,h,front_swing b f,e⟩

/-- 无论给多少步，摆动起点也不保证在这些步内回落到起点或以下。 -/
theorem swing_delay (N L : ℕ) : ∃ x ≥ L, SwingStart x ∧ ∀ t, 0 < t → t ≤ N → x < citer t x := by
  let M := 8^(N+1)
  have large : 8 ≤ M := Nat.pow_le_pow_right (by decide : 0<8) (by omega : 1 ≤ N+1)
  obtain ⟨x,h,b,e⟩ := swing_residue M (M-5) L (by omega) (by omega)
  have d : M ∣ x+5 := by
    refine ⟨x/M+1,?_⟩
    rw [mul_add,mul_one]
    have := Nat.mod_add_div x M
    omega
  exact ⟨x,h,b,fun t p u => tall_prefix (k:=N+1) d t p (by omega)⟩
#print axioms swing_delay

private theorem odd_lift (k v x : ℕ) (e : x+1=2^k*v) :
    ∃ z, Walk x k 0 z ∧ z+1=3^k*v := by
  induction k generalizing v x with
  | zero => exact ⟨x,.done x,by simpa using e⟩
  | succ k ih =>
    rw [pow_succ',mul_assoc] at e
    have h : (3*x+1)/2+1=2^k*(3*v) := by rw [mul_left_comm];omega
    obtain ⟨z,w,p⟩ := ih (3*v) _ h
    exact ⟨z,.odd (by omega) w,by rw [pow_succ,mul_assoc];exact p⟩

theorem swing_growth (B L : ℕ) : ∃ x ≥ L, ∃ o y, Walk x o 3 y ∧ 5*J 3 x ≤ x ∧
    7*y ≤ 8*J 3 y ∧ B*x < y := by
  let k := 16*B+4
  have gain (n : ℕ) : (n+2)*2^n ≤ 2*3^n := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ,pow_succ]
      nlinarith only [ih,Nat.pow_le_pow_left (by decide : 2 ≤ 3) n]
  let M := 2^k
  have mp : 0 < M := by unfold M;positivity
  obtain ⟨x,h,b,f,r⟩ := front_residue M (M-1) L mp (by omega)
  have div : M ∣ x+1 := by
    refine ⟨x/M+1,?_⟩
    rw [mul_add,mul_one]
    have := Nat.mod_add_div x M
    omega
  obtain ⟨v,e⟩ := div
  obtain ⟨z,p,e'⟩ := odd_lift k v x e
  obtain ⟨o,y,q⟩ := blocks 3 z
  have w := chain_walk p q
  rw [zero_add] at w
  have ht := (swing w (by omega) (by omega) (front_zero w b f)).1
  unfold miss at ht
  have low := triple_bound q
  refine ⟨x,h,_,y,w,by omega,by omega,?_⟩
  have u := Nat.mul_le_mul_right v (gain k)
  unfold M at e
  rw [mul_assoc,mul_assoc 2,← e,← e'] at u
  unfold k at u
  nlinarith only [u,low,b]
#print axioms swing_growth

/-- 一段 x+5 的 8 进整除前缀，每组恰含两个奇数轮和一次单独折半。 -/
private theorem ladder {x k : ℕ} (fac : 8^k ∣ x+5) :
    ∃ y, Walk x (2*k) k y ∧ 8^k*(y+5)=9^k*(x+5) := by
  induction k generalizing x with
  | zero => exact ⟨x,by simpa using Walk.done x,by simp⟩
  | succ k ih =>
    obtain ⟨z,p,_,e⟩ := rise_step (dvd_trans (dvd_pow_self 8 (Nat.succ_ne_zero k)) fac)
    obtain ⟨y,q,h⟩ := ih (rise_next fac p).2.2.2
    have u : Walk (2*z) (2*k) (k+1) y := .even (by omega) (by rw [show 2*z/2=z by omega];exact q)
    refine ⟨y,?_,?_⟩
    · simpa [Nat.mul_succ, Nat.add_comm 2] using chain_walk p u
    · rw [pow_succ,pow_succ]
      nlinarith only [congrArg (fun a => 8*a) h,congrArg (fun a => 9^k*a) e]


private theorem ladder_tail {x k d : ℕ} (fac : 8^(k+d) ∣ x+5) :
    8^d ∣ citer (5*k) x+5 := by
  induction k generalizing x with
  | zero => simpa [citer] using fac
  | succ k ih =>
    rw [Nat.succ_add] at fac
    obtain ⟨z,p,_,_⟩ := rise_step (dvd_trans (dvd_pow_self 8 (Nat.succ_ne_zero _)) fac)
    rw [Nat.mul_succ,← citer_add,show citer 5 x=z from half_hit p]
    exact ih (rise_next fac p).2.2.2

private theorem ladder_zero {x : ℕ} (fac : 8^213 ∣ x+5) :
    ∃ j < 71, resets 9 (citer (15*j) x) = 0 := by
  have big : 1000 ≤ x := by have := Nat.le_of_dvd (by omega : 0<x+5) fac; omega
  by_contra! bad
  have low (j : ℕ) (hj : j ≤ 71) : j ≤ resets (9*j) x := by
    induction j with
    | zero => omega
    | succ j ih =>
      have f := dvd_trans (Nat.pow_dvd_pow 8 (by omega : j*3 ≤ 213)) fac
      obtain ⟨z,p,_⟩ := ladder f
      have ez : citer (15*j) x = z := by rw [show 15*j=2*(2*(j*3))+j*3 by omega];exact p.standard.1
      have a := bad j hj
      rw [ez] at a
      have tail : 8^3 ∣ z+5 := by
        rw [← ez,show 15*j=5*(j*3) by omega]
        exact ladder_tail (dvd_trans (Nat.pow_dvd_pow 8 (by omega : j*3+3 ≤ 213)) fac)
      obtain ⟨y,q,_⟩ := ladder tail
      have e := resets_add p q (by omega)
      rw [show 2*(j*3)+2*3+(j*3+3)=9*(j+1) by omega,show 2*(j*3)+j*3=9*j by omega] at e
      norm_num at e
      have := ih (by omega)
      omega
  obtain ⟨y,w,_⟩ := ladder fac
  have h := drift_cap w (by omega) (by
    intro t ht hit
    by_cases e : t=0
    · subst t;change x=1 at hit;omega
    by_cases early : t ≤ 5*213
    · have := tall_prefix fac t (by omega) early; omega
    have u := size_after (t-5*213) (citer (5*213) x)
    rw [citer_add,Nat.sub_add_cancel (by omega),hit,mul_one] at u
    have := tall_prefix fac (5*213) (by decide) le_rfl
    have b := Nat.pow_le_pow_right (by decide : 0<2) (by omega : t-5*213 ≤ 130)
    have a := Nat.le_of_dvd (by omega : 0<x+5) fac
    omega)
  have := low 71 le_rfl
  norm_num at h this
  omega

/-- 同一条增长前缀能反复出现位置摆动。每个窗口有 71 个不重叠三折半块。 -/
theorem sustained_swing (N L : ℕ) : ∃ x ≥ L,
    (∀ t, 0 < t → t ≤ 1065*(N+1) → x < citer t x) ∧
    ∀ i ≤ N, ∃ j < 71, let z := citer (1065*i+15*j) x
                         let y := citer 15 z
                         Walk z 6 3 y ∧ 5*J 3 z ≤ z ∧ 7*y ≤ 8*J 3 y ∧ 512*(y+5)=729*(z+5) := by
  let M := 8^(213*(N+1))
  let x := M*(L+1)-5
  have mp : 8^4 ≤ M := Nat.pow_le_pow_right (by decide : 0<8) (by omega : 4 ≤ 213*(N+1))
  have xl : L+1000 ≤ x := by unfold x; have := Nat.mul_le_mul_right (L+1) mp; omega
  have d : 8^(213*(N+1)) ∣ x+5 := ⟨L+1,by change x+5=M*(L+1); unfold x;omega⟩
  refine ⟨x,by omega,fun t p h => tall_prefix d t p (by omega),?_⟩
  intro i hi
  have fac : 8^213 ∣ citer (1065*i) x+5 := by
    rw [show 1065*i=5*(213*i) by omega]
    exact ladder_tail (dvd_trans (Nat.pow_dvd_pow 8 (by omega : 213*i+213 ≤ 213*(N+1))) d)
  obtain ⟨j,hj,e⟩ := ladder_zero fac
  rw [citer_add,add_comm (15*j)] at e
  let z := citer (1065*i+15*j) x
  have dz : 8^3 ∣ z+5 := by
    unfold z
    rw [show 1065*i+15*j=5*(213*i+3*j) by omega]
    exact ladder_tail (dvd_trans (Nat.pow_dvd_pow 8 (by omega : 213*i+3*j+3 ≤ 213*(N+1))) d)
  obtain ⟨y,w,h⟩ := ladder dz
  have big : 64 ≤ z := by have := Nat.le_of_dvd (by omega : 0<z+5) dz;omega
  obtain ⟨a,b⟩ := swing w (by omega) big e
  unfold miss at a b
  refine ⟨j,hj,?_⟩
  change Walk z 6 3 (citer 15 z) ∧ _
  rw [show citer 15 z=y from w.standard.1]
  have f : 5*J 3 z ≤ z := by omega
  exact ⟨w,f,by omega,h⟩
#print axioms sustained_swing

/-! ## 正负轨道的同步与消耗 -/

/-- 负整数锚点：正向奇数轮数决定终点平移后的三进整除深度。 -/
theorem anchor_transfer {x t d : ℕ} :
    3^countOdd t x ∣ citer t x + d ↔
    ∃ a : ℕ, 3^countOdd t x * a = 2^countEven t x*d + cOf t x := by
  have e := iterate_cOf x t
  constructor
  · rintro ⟨v,h⟩
    have b := congrArg (fun z => 2^countEven t x*z) h
    rw [mul_add,e,mul_left_comm] at b
    have p : x ≤ 2^countEven t x*v := by
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3^countOdd t x)
      omega
    refine ⟨2^countEven t x*v-x,?_⟩
    rw [Nat.mul_sub];omega
  · rintro ⟨a,h⟩
    have cop : Nat.Coprime (3^countOdd t x) (2^countEven t x) :=
      ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
    apply cop.dvd_of_dvd_mul_left
    exact ⟨x+a,by rw [mul_add,e,mul_add,h];omega⟩

def minusStep (a : ℕ) := if a%2=0 then a/2 else 3*a-1

/-- 同步正轨道与反射轨道：二进同余的入口转成三进同余的出口。 -/
theorem mirror {x a t : ℕ} (last : citer t x%2=0) (pos : 0 < a)
    (div : 2^countEven (t+1) x ∣ x+a) :
    2^countEven (t+1) x*(citer (t+1) x + minusStep^[t+1] a) = 3^countOdd (t+1) x*(x+a) := by
  induction t generalizing x a with
  | zero =>
    change x%2=0 at last
    simp [countEven,last] at div
    simp [countEven,countOdd,citer,collatz,minusStep,last,show a%2=0 by omega];omega
  | succ t ih =>
    have par : 2 ∣ x+a := dvd_trans (dvd_pow_self _ (even_count_pos _ _ last).ne') div
    rw [citer,citer_comm] at last
    rw [citer,citer_comm,Function.iterate_succ_apply,countOdd,countEven]
    rw [countEven] at div
    by_cases h : x%2=0
    · rw [ite_eq_left h,add_comm 1,pow_succ'] at div
      have b : 2*(collatz x + minusStep a) = x+a := by
        simp [collatz,h,minusStep,show a%2=0 by omega];omega
      have d : 2^countEven (t+1) (collatz x) ∣ collatz x + minusStep a := by
        apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2)
        rwa [b]
      have q := ih last (by unfold minusStep;split <;> omega) d
      simp only [h,ite_true,zero_add,add_comm 1, pow_succ]
      nlinarith only [q,congrArg (fun u => 3^countOdd (t+1) (collatz x)*u) b]
    · rw [ite_eq_right h,zero_add] at div
      have b : collatz x + minusStep a = 3*(x+a) := by
        simp [collatz,h,minusStep,show a%2≠0 by omega];omega
      have d : 2^countEven (t+1) (collatz x) ∣ collatz x + minusStep a := by
        rw [b]; exact dvd_mul_of_dvd_right div _
      have q := ih last (by unfold minusStep;split <;> omega) d
      simp only [h,ite_false,zero_add,add_comm 1,pow_succ]
      rw [q,b,mul_assoc]

/-- 给定正轨道段，三进出口整除条件恰好保证存在正的反射轨道入口。 -/
theorem mirror_iff {x d t : ℕ} (last : citer t x%2=0) (pd : 0 < d) :
    3^countOdd (t+1) x ∣ citer (t+1) x + d ↔
    ∃ a : ℕ, 0 < a ∧ 2^countEven (t+1) x ∣ x+a ∧ minusStep^[t+1] a = d := by
  have cop : Nat.Coprime (3^countOdd (t+1) x) (2^countEven (t+1) x) :=
    ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
  constructor
  · intro h
    obtain ⟨a,ha⟩ := anchor_transfer.mp h
    have pa : 0 < a := by
      by_contra! e
      rw [show a=0 by omega,mul_zero] at ha
      have : 0 < 2^countEven (t+1) x*d := by positivity
      omega
    have eq : 3^countOdd (t+1) x*(x+a)=2^countEven (t+1) x*(citer (t+1) x+d) := by
      rw [mul_add,ha,mul_add,iterate_cOf];omega
    have fac := cop.symm.dvd_of_dvd_mul_left (show 2^countEven (t+1) x ∣ 3^countOdd (t+1) x*(x+a) from ⟨_,eq⟩)
    have v := (mirror last pa fac).trans eq
    exact ⟨a,pa,fac,Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left (by positivity) v)⟩
  · rintro ⟨a,pa,fac,rfl⟩
    exact cop.dvd_of_dvd_mul_left ⟨_,mirror last pa fac⟩
#print axioms mirror_iff

/-- 正整数闭路不可能同时让同步反射轨道回到原点。 -/
theorem mirror_cycle {x a t : ℕ} (pos : 0 < x) (pa : 0 < a)
    (last : citer t x%2=0) (back : citer (t+1) x=x)
    (div : 2^countEven (t+1) x ∣ x+a) : minusStep^[t+1] a < a := by
  have h := mirror last pa div
  have g := cycle_count_pow_gt x (t+1) pos (by omega) back
  rw [back] at h
  have u := Nat.mul_lt_mul_of_pos_right g (show 0 < x+a by omega)
  rw [← h] at u
  have := Nat.lt_of_mul_lt_mul_left u
  omega
#print axioms mirror_cycle

/-- 正闭路对应的反射入口与出口包含两条去掉同一平移量的等差数列。 -/
theorem cycle_ports {x t : ℕ} (pos : 0 < x) (last : citer t x%2=0) (back : citer (t+1) x=x)
    (k : ℕ) (pk : 0 < k) (big : x < 3^countOdd (t+1) x*k) :
    minusStep^[t+1] (2^countEven (t+1) x*k-x) = 3^countOdd (t+1) x*k-x := by
  have g := Nat.mul_lt_mul_of_pos_right (cycle_count_pow_gt x (t+1) pos (by omega) back) pk
  have e : x+(2^countEven (t+1) x*k-x)=2^countEven (t+1) x*k := by omega
  have h := mirror last (show 0 < 2^countEven (t+1) x*k-x by omega) ⟨k,e⟩
  rw [back,e,mul_left_comm (3^countOdd (t+1) x)] at h
  have := Nat.eq_of_mul_eq_mul_left (by positivity) h
  omega
#print axioms cycle_ports

private theorem minus_pos (a : ℕ) (pa : 0 < a) (n : ℕ) : 0 < minusStep^[n] a := by
  induction n with
  | zero => exact pa
  | succ n ih => rw [Function.iterate_succ_apply']; exact (show ∀ z : ℕ, 0 < z → 0 < minusStep z by intro z hz; unfold minusStep; split <;> omega) _ ih

/-- 每圈开始都满足入口整除条件；不要求反射值本身周期。 -/
def Sync (x p a : ℕ) : ℕ → Prop
  | 0 => True
  | n+1 => 2^countEven p x ∣ x+a ∧ Sync x p (minusStep^[p] a) n

theorem sync_depth {x a t : ℕ} (pa : 0 < a) (last : citer t x%2=0) (back : citer (t+1) x=x)
    (n : ℕ) : Sync x (t+1) a n ↔ (2^countEven (t+1) x)^n ∣ x+a := by
  let E := 2^countEven (t+1) x
  let O := 3^countOdd (t+1) x
  have cop : Nat.Coprime E O := ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  have pe : 0 < E := by unfold E;positivity
  induction n generalizing a with
  | zero => simp [Sync]
  | succ n ih =>
    have recI := ih (minus_pos _ pa (t+1))
    rw [Sync]
    refine (and_congr_right (fun _ => recI)).trans ?_
    change E ∣ x+a ∧ E^n ∣ x+minusStep^[t+1] a ↔ E^(n+1) ∣ x+a
    rw [pow_succ']
    have aux (d : E ∣ x+a) : E^n ∣ x+minusStep^[t+1] a ↔ E*E^n ∣ x+a := by
      have v := mirror last pa d
      rw [back] at v
      rw [← Nat.mul_dvd_mul_iff_left pe]
      rw [show E*(x+minusStep^[t+1] a)=O*(x+a) from v]
      have h : Nat.Coprime (E*E^n) O := by rw [← pow_succ'];exact cop.pow_left _
      exact ⟨h.dvd_of_dvd_mul_left,fun u => dvd_mul_of_dvd_right u _⟩
    exact ⟨fun h => (aux h.1).mp h.2,fun h => let d := dvd_trans (dvd_mul_right E _) h; ⟨d,(aux d).mpr h⟩⟩
#print axioms sync_depth

theorem sync_scale {x a t n : ℕ} (pa : 0 < a) (last : citer t x%2=0) (back : citer (t+1) x=x)
    (s : Sync x (t+1) a n) :
    (2^countEven (t+1) x)^n*(x+minusStep^[n*(t+1)] a)=(3^countOdd (t+1) x)^n*(x+a) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [Sync] at s
    have e := mirror last pa s.1
    rw [back] at e
    have h := ih (minus_pos _ pa (t+1)) s.2
    rw [Nat.succ_mul,Function.iterate_add_apply,pow_succ,pow_succ]
    calc
      _ = 2^countEven (t+1) x*((3^countOdd (t+1) x)^n*(x+minusStep^[t+1] a)) := by rw [← h]; ring
      _ = _ := by rw [mul_left_comm,e]; ring

theorem no_infinite_sync {x a t : ℕ} (pa : 0 < a) (last : citer t x%2=0) (back : citer (t+1) x=x) :
    ¬ ∀ n, Sync x (t+1) a n := by
  intro all
  have h := (sync_depth pa last back (x+a)).mp (all _)
  have v := Nat.le_of_dvd (by omega : 0 < x+a) h
  have e : 2 ≤ 2^countEven (t+1) x := Nat.pow_le_pow_right (by decide : 0 < 2) (even_count_pos _ _ last)
  have lo := Nat.pow_le_pow_left e (x+a)
  exact (Nat.lt_two_pow_self (n:=x+a)).not_ge (lo.trans v)
#print axioms sync_scale
#print axioms no_infinite_sync

/-- 反射入口可实现任意指定的有限同步深度，且下一圈必失配。 -/
theorem exact_sync {x t : ℕ} (last : citer t x%2=0) (back : citer (t+1) x=x) (n L : ℕ) :
    ∃ a > L, Sync x (t+1) a n ∧ ¬Sync x (t+1) a (n+1) := by
  let E := 2^countEven (t+1) x
  have e : 2 ≤ E := Nat.pow_le_pow_right (by decide : 0 < 2) (even_count_pos _ _ last)
  let k := E*(x+L+1)+1
  have big : x+L < E^n*k := by
    have g := Nat.mul_le_mul_right (x+L+1) e
    have : 1 ≤ E^n := Nat.one_le_pow _ _ (by omega)
    have h := Nat.mul_le_mul_right k this
    unfold k at *;omega
  let a := E^n*k-x
  have p : L < a := by unfold a;omega
  have v : x+a=E^n*k := by unfold a;omega
  refine ⟨a,p,?_,?_⟩
  · exact (sync_depth (by omega : 0 < a) last back n).mpr ⟨k,v⟩
  intro h
  have u : E^(n+1) ∣ x+a := (sync_depth (by omega : 0 < a) last back _).mp h
  rw [v,pow_succ] at u
  have b := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<E^n) u
  have r : k%E=1 := by unfold k;rw [add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : 1<E)]
  rw [Nat.mod_eq_zero_of_dvd b] at r
  contradiction
#print axioms exact_sync

/-! ## 三进终点判据与重复字长度限制 -/

/-- 对任意正轨道，每两步消去三的奇数步幂后至多剩下三分之二。 -/
theorem paired_dilution (n x : ℕ) (pos : 0 < x) :
    3^n*citer (2*n) x ≤ 2^n*3^countOdd (2*n) x*x := by
  induction n generalizing x with
  | zero => simp [citer,countOdd]
  | succ n ih =>
    let y := collatz (collatz x)
    have py : 0 < y := CycleMinimal.citer_pos x pos 2
    have h := ih y py
    rw [Nat.mul_succ 2 n,← citer_add,pow_succ 3 n,pow_succ 2 n]
    have v : countOdd (2*n+2) x = countOdd 2 x + countOdd (2*n) y := by
      simp only [countOdd,y,add_zero,add_assoc]
    rw [v,pow_add]
    have a : 3*y ≤ 2*3^countOdd 2 x*x := by
      clear py h
      unfold y
      simp only [countOdd,collatz,add_zero]
      split_ifs <;> norm_num <;> omega
    change 3^n*3*citer (2*n) y ≤ _
    nlinarith only [h,Nat.mul_le_mul_left (2^n*3^countOdd (2*n) y) a]
#print axioms paired_dilution

theorem scaled_dilution {x : ℕ} (pos : 0 < x) (p : ℕ) :
    3^(p/2+1)*citer p x ≤ 4*2^(p/2)*3^countOdd p x*x := by
  let n := p/2
  by_cases e : p=2*n
  · change 3^(n+1)*citer p x ≤ 4*2^n*3^countOdd p x*x
    rw [e,pow_succ]
    nlinarith only [paired_dilution n x pos, show 0 ≤ 2^n*3^countOdd (2*n) x*x by positivity]
  change 3^(n+1)*citer p x ≤ 4*2^n*3^countOdd p x*x
  rw [show p=2*n+1 by unfold n at *;omega,← citer_add,countOdd,pow_add 3 (if x%2=0 then 0 else 1),pow_succ]
  have h := paired_dilution n (collatz x) (by unfold collatz;split <;> omega)
  have a : 3*collatz x ≤ 4*3^(if x%2=0 then 0 else 1)*x := by unfold collatz;split <;> norm_num <;> omega
  change 3^n*3*citer (2*n) (collatz x) ≤ _
  nlinarith only [h,Nat.mul_le_mul_left (2^n*3^countOdd (2*n) (collatz x)) a]

/-- 反射出口有限分辨率：固定正入口 x 与给定倍率 B 后，足够长的同步必使反射出口超过正出口 B 倍。 -/
theorem mirror_separation {x t a B : ℕ} (pos : 0 < x) (pa : 0 < a)
    (last : citer t x%2=0) (div : 2^countEven (t+1) x ∣ x+a)
    (large : (B+1)*4*x*2^((t+1)/2) < 3^((t+1)/2+1)) :
    B*citer (t+1) x < minusStep^[t+1] a := by
  have fac : 3^countOdd (t+1) x ∣ citer (t+1) x + minusStep^[t+1] a :=
    (mirror_iff last (minus_pos a pa _)).mpr ⟨a,pa,div,rfl⟩
  have v := Nat.le_of_dvd (Nat.add_pos_left (CycleMinimal.citer_pos x pos _) _) fac
  have h := scaled_dilution pos (t+1)
  have u : (B+1)*citer (t+1) x < 3^countOdd (t+1) x := by
    apply Nat.lt_of_mul_lt_mul_left (a:=3^((t+1)/2+1))
    nlinarith only [Nat.mul_le_mul_left (B+1) h,Nat.mul_lt_mul_of_pos_right large (by positivity : 0<3^countOdd (t+1) x)]
  rw [add_mul,one_mul] at u
  omega
#print axioms mirror_separation

/-- 轨道可由其足够长前缀的终点三进余数恢复终点值。 -/
theorem ternary_readout {x p : ℕ} (pos : 0 < x)
    (large : 4*x*2^(p/2) < 3^(p/2+1)) :
    citer p x % 3^countOdd p x = citer p x := by
  apply Nat.mod_eq_of_lt
  apply Nat.lt_of_mul_lt_mul_left (a:=3^(p/2+1))
  nlinarith only [scaled_dilution pos p,Nat.mul_lt_mul_of_pos_right large (by positivity : 0<3^countOdd p x)]


/-- 不读取实际终点，仅用仿射系数的三进同余检测指定终点。 -/
theorem port_test {x p z : ℕ} (pos : 0 < x) (large : 4*x*2^(p/2) < 3^(p/2+1))
    (small : z < 3^countOdd p x) :
    citer p x = z ↔ 2^countEven p x*z ≡ cOf p x [MOD 3^countOdd p x] := by
  have cop : Nat.Coprime (3^countOdd p x) (2^countEven p x) :=
    ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
  have v : 2^countEven p x*citer p x ≡ cOf p x [MOD 3^countOdd p x] := by
    rw [iterate_cOf, Nat.ModEq,add_comm,Nat.add_mul_mod_self_left]
  constructor
  · rintro rfl; exact v
  intro h
  have e := Nat.ModEq.cancel_left_of_coprime cop (v.trans h.symm)
  unfold Nat.ModEq at e
  rwa [ternary_readout pos large,Nat.mod_eq_of_lt small] at e
#print axioms port_test

/-- 只比较两个前缀的仿射数据，判断终点相遇。 -/
theorem merge_test {x y p q m : ℕ} (px : 0 < x) (py : 0 < y)
    (hx : 4*x*2^(p/2) < 3^(p/2+1)) (hy : 4*y*2^(q/2) < 3^(q/2+1))
    (ox : countOdd p x = m) (oy : countOdd q y = m) :
    citer p x = citer q y ↔
    2^countEven p x*cOf q y ≡ 2^countEven q y*cOf p x [MOD 3^m] := by
  have small : citer q y < 3^countOdd p x := by
    rw [ox,← oy]
    have v := Nat.mod_lt (citer q y) (by positivity : 0 < 3^countOdd q y)
    rwa [ternary_readout py hy] at v
  rw [port_test px hx small,ox]
  have cop : Nat.Coprime (3^m) (2^countEven q y) :=
    ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
  have v : 2^countEven q y*(2^countEven p x*citer q y) ≡ 2^countEven p x*cOf q y [MOD 3^m] := by
    rw [mul_left_comm]
    apply Nat.ModEq.mul_left
    rw [iterate_cOf,oy,Nat.ModEq,add_comm,Nat.add_mul_mod_self_left]
  exact ⟨fun h => v.symm.trans (h.mul_left _),fun h => Nat.ModEq.cancel_left_of_coprime cop (v.trans h)⟩
#print axioms merge_test

/-- 只保留末尾一段的奇偶字：若这一段有足够多的奇数步，则终点精确汇合。 -/
theorem suffix_merge {u v p : ℕ} (same : pattern p u = pattern p v)
    (a : citer p u < 3^countOdd p u) (b : citer p v < 3^countOdd p v) :
    citer p u = citer p v := by
  have o := countOdd_pattern p same
  have e : countEven p u=countEven p v := by have := count_add u p;have := count_add v p;omega
  have q := iterate_cOf u p
  rw [e,o,cOf_pattern p same] at q
  have h : 2^countEven p v*citer p u ≡ 2^countEven p v*citer p v [MOD 3^countOdd p v] := by
    rw [q,iterate_cOf,Nat.ModEq,add_comm _ (cOf p v),Nat.add_mul_mod_self_left,add_comm _ (cOf p v),Nat.add_mul_mod_self_left]
  have cop : Nat.Coprime (3^countOdd p v) (2^countEven p v) :=
    ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
  have eq := Nat.ModEq.cancel_left_of_coprime cop h
  rw [o] at a
  rwa [Nat.ModEq,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] at eq


/-- 单独折半使 (x+1) 至少缩小到 2/3；奇数整轮将其精确放大 3/2。 -/
theorem shifted_walk_bound {x o s y : ℕ} (w : Walk x o s y) (pos : 0 < x) :
    2^o*3^s*(y+1) ≤ 3^o*2^s*(x+1) := by
  induction w with
  | done => simp
  | @odd x o s y odd _ ih =>
    have h := ih (by omega)
    have e : 2*((3*x+1)/2+1)=3*(x+1) := by omega
    rw [pow_succ,pow_succ]
    nlinarith only [h,congrArg (fun z => 3^o*2^s*z) e]
  | @even x o s y even _ ih =>
    have h := ih (by omega)
    have e : 3*(x/2+1) ≤ 2*(x+1) := by omega
    rw [pow_succ,pow_succ]
    nlinarith only [h,Nat.mul_le_mul_left (3^o*2^s) e]

theorem binary_margin {x o s y : ℕ} (w : Walk x o s y) (pos : 0 < x) :
    2^(2*o+s)*(y+1)^2 ≤ (3^o*(x+1))^2 := by
  have h := Nat.pow_le_pow_left (shifted_walk_bound w pos) 2
  simp only [mul_pow,← pow_mul] at h
  have u : 2^s*(2^s)^2 ≤ (3^s)^2 := by
    rw [pow_right_comm 2 s 2,pow_right_comm 3 s 2,← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  rw [pow_add,mul_pow]
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2^s)^2)
  rw [mul_comm 2 o]
  simp only [pow_mul] at h ⊢
  nlinarith only [h,Nat.mul_le_mul_left ((2^o)^2*(y+1)^2) u]

theorem half_read {x o s y i p : ℕ} (w : Walk x o s y) (pos : 0 < x) (e : i+p=2*o+s)
    (room : (3^countOdd i x*(x+1))^2 ≤ 2^(i+p)) :
    citer p (citer i x) < 3^countOdd p (citer i x) := by
  have h := binary_margin w pos
  have k := odd_partition x i p
  rw [e,w.standard.2] at k
  rw [← e,k,pow_add 3] at h
  rw [citer_add,add_comm p,e,w.standard.1]
  have g : (y+1)^2 ≤ (3^countOdd p (citer i x))^2 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(i+p))
    apply h.trans
    nlinarith only [Nat.mul_le_mul_right ((3^countOdd p (citer i x))^2) room]
  by_contra! bad
  exact (Nat.pow_lt_pow_left (Nat.lt_succ_of_le bad) (by decide : 2 ≠ 0)).not_ge g
#print axioms half_read

/-- 同一轨道两个不同位置的晚期同长奇偶字重复时，二进余量要求排除无界轨道。 -/
theorem repeat_after_trim {x o s y a b z i j p : ℕ} (pos : 0 < x)
    (w : Walk x o s y) (v : Walk x a b z)
    (li : i+p=2*o+s) (lj : j+p=2*a+b) (ne : i ≠ j)
    (ri : (3^countOdd i x*(x+1))^2 ≤ 2^(i+p)) (rj : (3^countOdd j x*(x+1))^2 ≤ 2^(j+p))
    (same : pattern p (citer i x) = pattern p (citer j x)) :
    ∃ C, ∀ t, citer t x ≤ C := by
  have h := suffix_merge same (half_read w pos li ri) (half_read v pos lj rj)
  rw [citer_add,citer_add] at h
  apply PeriodBridge.bounded_of_repeat
  exact fun inj => ne (Nat.add_left_cancel (inj h))
#print axioms repeat_after_trim
private theorem half_count (p x : ℕ) : p ≤ 2*countEven p x+1 := by
  induction p using Nat.strong_induction_on generalizing x with
  | _ p ih =>
    match p with
    | 0 => omega
    | 1 => omega
    | p+2 =>
      have v := ih p (by omega) (collatz (collatz x))
      rw [countEven,countEven]
      by_cases h : x%2=0
      · rw [ite_eq_left h];omega
      have e : collatz x%2=0 := by rw [collatz_odd (by omega : x%2=1)];omega
      rw [ite_eq_left e];omega


private theorem trim_enough {x i p : ℕ} (h : 3^(i+1)*(x+1)^2 ≤ 2^(i+p)) :
    (3^countOdd i x*(x+1))^2 ≤ 2^(i+p) := by
  have t := half_count i x
  have u := count_add x i
  rw [mul_pow,← pow_mul]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega : countOdd i x*2 ≤ i+1))).trans h

theorem pattern_spacing {x o s y a b z i j p : ℕ} (pos : 0 < x)
    (inj : Function.Injective fun t => citer t x) (w : Walk x o s y) (v : Walk x a b z)
    (li : i+p=2*o+s) (lj : j+p=2*a+b) (lt : i < j)
    (same : pattern p (citer i x) = pattern p (citer j x)) :
    2^(j+p) < 3^(j+1)*(x+1)^2 := by
  by_contra! h
  have g : 3^(i+1)*(x+1)^2 ≤ 2^(i+p) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(j-i))
    rw [← pow_add,show j-i+(i+p)=j+p by omega]
    apply le_trans _ h
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    have u := Nat.mul_le_mul_right (3^(i+1)) (Nat.pow_le_pow_left (by decide : 2 ≤ 3) (j-i))
    rwa [← pow_add,show j-i+(i+1)=j+1 by omega] at u
  have e := suffix_merge same (half_read w pos li (trim_enough g)) (half_read v pos lj (trim_enough h))
  rw [citer_add,citer_add] at e
  exact lt.ne (Nat.add_left_cancel (inj e))
#print axioms pattern_spacing

private theorem digit_floor (p x : ℕ) : p ≤ 2*bits p x := by
  induction p using Nat.strong_induction_on generalizing x with
  | _ p ih =>
    match p with
    | 0 => omega
    | 1 => have h : 0 < bits 1 x := bits_pos 0 x; omega
    | p+2 =>
      have v := ih p (by omega) (collatz (collatz x))
      rw [bits_rec,bits_rec]
      by_cases h : x%2=0
      · rw [ite_eq_left h];split <;> omega
      have e : collatz x%2=0 := by rw [collatz_odd (by omega : x%2=1)];omega
      rw [ite_eq_right h,ite_eq_left e];omega


/-- 同字但不同值必须至少相隔 2^⌈p/2⌉。 -/
theorem word_separation {u v p : ℕ} (lt : u < v) (same : pattern p u = pattern p v) :
    2^((p+1)/2) ≤ v-u := by
  have d := (Nat.modEq_iff_dvd' lt.le).mp ((pattern_iff_bits _ _ _).mp same)
  exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by have := digit_floor p u;omega : (p+1)/2 ≤ bits p u))
    (Nat.le_of_dvd (by omega) d)

#print axioms word_separation

private theorem odd_word (k x : ℕ) (h : 2^k ∣ x+1) :
    pattern (2*k) x = pattern (2*k) (2^k-1) := by
  have b (z : ℕ) (d : 2^k ∣ z+1) : bits (2*k) z = k := by
    clear h
    induction k generalizing z with
    | zero => simp [bits,countEven]
    | succ k ih =>
      obtain ⟨v,e⟩ := d
      rw [pow_succ',mul_assoc] at e
      have o : z%2=1 := by omega
      have a : collatz z%2=0 := by rw [collatz_odd o];omega
      have f : 2^k ∣ collatz (collatz z)+1 := by
        refine ⟨3*v,?_⟩
        rw [collatz_even a,collatz_odd o,mul_left_comm];omega
      rw [Nat.mul_succ 2 k,bits_rec,bits_rec,ite_eq_right (by omega : ¬ z%2=0),ite_eq_left a,ih _ f];omega
  rw [pattern_iff_bits,b _ h]
  have p : 0 < 2^k := by positivity
  apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
  rw [Nat.sub_add_cancel p,Nat.ModEq,Nat.mod_eq_zero_of_dvd h,Nat.mod_self]


/-- 即使两次观察只相隔两个标准步，也能取到最小间距。 -/
theorem sharp_word (p : ℕ) : ∃ x, 0 < x ∧ x < citer 2 x ∧
    pattern p x = pattern p (citer 2 x) ∧ citer 2 x-x = 2^((p+1)/2) := by
  let k := (p+1)/2
  let x := 2*2^k-1
  have m : 0 < 2^k := by positivity
  have o : x%2=1 := by unfold x;omega
  have a : citer 2 x = 3*2^k-1 := by
    change collatz (collatz x)=_
    rw [collatz_odd o,collatz_even (by omega)]
    unfold x;omega
  have d : 2^k ∣ x+1 := ⟨2,by rw [mul_comm];unfold x;omega⟩
  have g : 2^k ∣ citer 2 x+1 := ⟨3,by rw [a,mul_comm (2^k)];omega⟩
  have s := (odd_word k x d).trans (odd_word k (citer 2 x) g).symm
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (by unfold k;omega : p ≤ 2*k)
  rw [e,pattern_join,pattern_join] at s
  refine ⟨x,by unfold x;omega,?_,List.append_inj_left s (by rw [pattern_length,pattern_length]),?_⟩
  · rw [a];unfold x;omega
  · change citer 2 x-x=2^k
    rw [a];unfold x;omega
#print axioms sharp_word
private theorem two_steps (x : ℕ) :
    2*(collatz (collatz x)+2) ≤ 3*(x+2) := by
  unfold collatz;split_ifs <;> omega

private theorem orbit_ceiling (p x : ℕ) :
    2^p*(citer p x+2)^2 ≤ 6*3^p*(x+2)^2 := by
  induction p using Nat.strong_induction_on generalizing x with
  | _ p ih =>
    match p with
    | 0 => simp [citer]
    | 1 =>
      have h : collatz x+2 ≤ 3*(x+2) := by unfold collatz;split <;> omega
      have a := Nat.pow_le_pow_left h 2
      rw [mul_pow] at a
      change 2^1*(collatz x+2)^2 ≤ _
      omega
    | p+2 =>
      have v := ih p (by omega) (collatz (collatz x))
      have a := Nat.pow_le_pow_left (two_steps x) 2
      rw [mul_pow,mul_pow] at a
      rw [← citer_add,pow_add,pow_add]
      change 2^p*2^2*(citer p (collatz (collatz x))+2)^2 ≤ _
      nlinarith only [v,Nat.mul_le_mul_left (3^p) a]

/-- 任意标准截点，不要求完整加速轮；只需两处数值不同。 -/
theorem free_spacing {x i j p : ℕ} (lt : i < j) (ne : citer i x ≠ citer j x)
    (same : pattern p (citer i x) = pattern p (citer j x)) :
    2^(j+p) < 6*3^j*(x+2)^2 := by
  by_contra! bad
  have small (k : ℕ) (hk : k ≤ j) : citer k x < 2^((p+1)/2) := by
    have a := orbit_ceiling k x
    have b : 2^j*(citer k x+2)^2 ≤ 6*3^j*(x+2)^2 := by
      have e := Nat.mul_le_mul_left (2^(j-k)) a
      have g := Nat.mul_le_mul_right (6*3^k*(x+2)^2) (Nat.pow_le_pow_left (by decide : 2 ≤ 3) (j-k))
      rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hk] at e
      apply e.trans
      apply g.trans
      rw [show 3^(j-k)*(6*3^k*(x+2)^2)=6*(3^(j-k)*3^k)*(x+2)^2 by ring,← pow_add,Nat.sub_add_cancel hk]
    have u := b.trans bad
    rw [pow_add] at u
    have v := Nat.le_of_mul_le_mul_left u (by positivity)
    have d := v.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show p ≤ 2*((p+1)/2) by omega))
    rw [mul_comm 2,pow_mul] at d
    by_contra! h
    exact (Nat.pow_lt_pow_left (by omega : 2^((p+1)/2) < citer k x+2) (by decide : 2≠0)).not_ge d
  have a := small i lt.le
  have b := small j le_rfl
  rcases lt_or_gt_of_ne ne with h|h
  · have := word_separation h same;omega
  · have := word_separation h same.symm;omega
#print axioms free_spacing

/-! ## 奇偶字的局部复杂度与平凡周期模仿 -/
/-- 两个不同的轨道值不可能在下一段足够长的标准时间内保持同一奇偶字。 -/
theorem no_early_collision {x j p : ℕ} (inj : Function.Injective fun t => citer t x)
    (room : 6*3^j*(x+2)^2 ≤ 2^(j+p)) :
    Set.InjOn (fun i => pattern p (citer i x)) (↑(range (j+1)) : Set ℕ) := by
  have sep {a b : ℕ} (lt : a < b) (le : b ≤ j) (e : pattern p (citer a x) = pattern p (citer b x)) : False := by
    have h := free_spacing lt (fun q => lt.ne (inj q)) e
    have u := Nat.mul_lt_mul_of_pos_left h (by positivity : 0 < 2^(j-b))
    rw [← pow_add,show j-b+(b+p)=j+p by omega] at u
    have v := Nat.mul_le_mul_right (6*3^b*(x+2)^2) (Nat.pow_le_pow_left (by decide : 2≤3) (j-b))
    have z := u.trans_le v
    rw [show 3^(j-b)*(6*3^b*(x+2)^2)=6*(3^(j-b)*3^b)*(x+2)^2 by ring,← pow_add,Nat.sub_add_cancel le] at z
    exact z.not_ge room
  intro i hi k hk eq
  have a := mem_range.mp hi
  have b := mem_range.mp hk
  rcases lt_trichotomy i k with l|l|l
  · exact (sep l (by omega) eq).elim
  · exact l
  · exact (sep l (by omega) eq.symm).elim

/-- 观察窗口的局部复杂度：前 j+1 个起点给出多少种长度为 p 的奇偶字。 -/
def prefixVariety (x j p : ℕ) : ℕ := ((range (j+1)).image fun i => pattern p (citer i x)).card

/-- 对任意正有理斜率 a/b < log_{3/2} 2，只需一个固定预留长度。 -/
theorem linear_variety {x a b d : ℕ} (inj : Function.Injective fun t => citer t x)
    (slope : 3^a ≤ 2^(a+b)) (start : 6*(x+2)^2 ≤ 2^d) (n : ℕ) :
    prefixVariety x (a*n) (b*n+d) = a*n+1 := by
  have h := Nat.mul_le_mul start (Nat.pow_le_pow_left slope n)
  rw [← pow_mul,← pow_mul,← pow_add,add_mul] at h
  have u : 6*3^(a*n)*(x+2)^2 ≤ 2^(a*n+(b*n+d)) := by
    rw [show a*n+(b*n+d)=d+(a*n+b*n) by omega]
    nlinarith only [h]
  unfold prefixVariety
  rw [card_image_of_injOn (no_early_collision inj u),card_range]
#print axioms linear_variety

/-- 连续复制平凡周期奇偶字的精确入口，不依赖增长上界。 -/
theorem trivial_word {x r : ℕ} :
    pattern (3*r) x = pattern (3*r) 1 ↔ x ≡ 1 [MOD 4^r] := by
  have loop (j : ℕ) : citer (j*3) 1 = 1 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.succ_mul,add_comm,← citer_add,ih];decide
  rw [eq_comm,pattern_iff_bits]
  cases r with
  | zero => simp [bits,countEven,Nat.ModEq,Nat.mod_one]
  | succ r =>
    rw [mul_comm 3, bits_blocks (x:=1) (p:=3) (r:=r) (by intro j _;rw [loop]),
      show countEven 3 1=2 by decide,show bits 3 1=2 by decide]
    rw [← Nat.succ_mul,mul_comm _ 2,pow_mul]
    exact Nat.ModEq.comm
#print axioms trivial_word

private theorem copy_scale (r k : ℕ) : citer (3*r) (1+4^r*k) = 1+3^r*k := by
  induction r generalizing k with
  | zero => simp [citer]
  | succ r ih =>
    have step (v : ℕ) : citer 3 (1+4*v) = 1+3*v := by
      change collatz (collatz (collatz (1+4*v))) = _
      rw [collatz_odd (by omega : (1+4*v)%2=1),collatz_even (by omega : (3*(1+4*v)+1)%2=0),collatz_even (by omega)]
      omega
    rw [Nat.mul_succ 3 r,← citer_add,pow_succ' 4,mul_assoc 4,step,mul_left_comm 3,ih,pow_succ,mul_assoc]

theorem trivial_scale {x r : ℕ} (pos : 0 < x) (h : pattern (3*r) x = pattern (3*r) 1) :
    ∃ k, x=1+4^r*k ∧ citer (3*r) x = 1+3^r*k := by
  obtain ⟨k,e⟩ := (Nat.modEq_iff_dvd' pos).mp (trivial_word.mp h).symm
  have g : x=1+4^r*k := by omega
  exact ⟨k,g,by rw [g,copy_scale]⟩
#print axioms trivial_scale

/-- 靠近 1 的二进位数足够多时，必跌破原起点。 -/
theorem shadow_drop {x i r : ℕ} (pos : 0 < x)
    (h : pattern (3*r) (citer i x) = pattern (3*r) 1)
    (gain : 6*3^i*(x+2)^2*(3^r)^2 < 2^i*((x-1)*4^r)^2) :
    citer (3*r+i) x < x := by
  obtain ⟨k,e,g⟩ := trivial_scale (CycleMinimal.citer_pos x pos i) h
  rw [← citer_add,g]
  by_contra! bad
  have le : (x-1)*4^r ≤ (citer i x+2)*3^r := by
    have t := Nat.mul_le_mul_right (4^r) (show x-1 ≤ 3^r*k by omega)
    have u := Nat.mul_le_mul_right (3^r) (show 4^r*k ≤ citer i x+2 by omega)
    nlinarith only [t,u]
  have v := Nat.mul_le_mul_left (2^i) (Nat.pow_le_pow_left le 2)
  rw [mul_pow (citer i x+2)] at v
  have u := Nat.mul_le_mul_right ((3^r)^2) (orbit_ceiling i x)
  nlinarith only [v,u,gain]
#print axioms shadow_drop

/-- 与初值无关的整数判据：只需 i 步后出现 3r 长的平凡周期字，4r≥3i+36。 -/
theorem uniform_shadow_drop {x i r : ℕ} (big : 2 ≤ x)
    (h : pattern (3*r) (citer i x) = pattern (3*r) 1) (len : 3*i+36 ≤ 4*r) :
    citer (3*r+i) x < x := by
  apply shadow_drop (by omega) h
  have t : 96*3^i*9^r < 2^i*16^r := by
    have a : (3^i)^4 * 9^(3*i) ≤ (2^i)^4 * 16^(3*i) := by
      rw [pow_right_comm 3 i 4,pow_right_comm 2 i 4,pow_mul,pow_mul,← mul_pow,← mul_pow]
      exact Nat.pow_le_pow_left (by decide) _
    obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le len
    by_contra! wrong
    have v := Nat.pow_le_pow_left wrong 4
    rw [mul_pow,mul_pow,mul_pow,← pow_mul 16,← pow_mul 9,mul_comm r 4,eq,pow_add 16,pow_add 9,pow_add 16,pow_add 9] at v
    have m := Nat.mul_le_mul a (Nat.pow_le_pow_left (by decide : 9 ≤ 16) j)
    nlinarith only [v,m,show 0 < (3^i)^4*9^(3*i)*9^j by positivity]
  have d : (x+2)^2 ≤ 16*(x-1)^2 := by
    have z := Nat.pow_le_pow_left (show x+2 ≤ 4*(x-1) by omega) 2
    rw [mul_pow] at z;exact z
  rw [mul_pow (x-1),pow_right_comm 3 r 2,pow_right_comm 4 r 2]
  norm_num
  nlinarith only [Nat.mul_lt_mul_of_pos_right t (pow_pos (by omega : 0 < x-1) 2),
    Nat.mul_le_mul_left (6*3^i*9^r) d]
#print axioms uniform_shadow_drop

/-- 不出现等号检验的下降归约：每个起点只需一次足够深的二进接近。 -/
theorem collatz_iff_shadow :
    (∀ x : ℕ, 0 < x → ∃ t, citer t x = 1) ↔
    ∀ x : ℕ, 2 ≤ x → ∃ i r : ℕ, 3*i+36 ≤ 4*r ∧ citer i x ≡ 1 [MOD 4^r] := by
  constructor
  · intro all x big
    obtain ⟨t,e⟩ := all x (by omega)
    exact ⟨t,t+9,by omega,by rw [e]⟩
  intro h x pos
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases e : x=1
    · exact ⟨0,e⟩
    obtain ⟨i,r,len,v⟩ := h x (by omega)
    have drop := uniform_shadow_drop (by omega : 2 ≤ x) (trivial_word.mpr v) len
    obtain ⟨t,hit⟩ := ih _ drop (CycleMinimal.citer_pos x pos _)
    exact ⟨t+(3*r+i),by rw [← citer_add,hit]⟩
#print axioms collatz_iff_shadow

/-- 两个标准步中，偶数后跟奇数的情形需要把平移量从 1 提到 2。 -/
theorem pair_ceiling (k x : ℕ) : 2^k*(citer (2*k) x+2) ≤ 3^k*(x+2) := by
  induction k generalizing x with
  | zero => simp [citer]
  | succ k ih =>
    have h := ih (collatz (collatz x))
    rw [Nat.mul_succ 2 k,← citer_add,pow_succ,pow_succ]
    change 2^k*2*(citer (2*k) (collatz (collatz x))+2) ≤ _
    nlinarith only [h,Nat.mul_le_mul_left (3^k) (two_steps x)]

private theorem contract_core {x i k b r : ℕ} (pos : 0 < x)
    (h : pattern (3*r) (citer i x) = pattern (3*r) 1)
    (upper : 2^b*citer i x ≤ 3^k*(x+2))
    (small : 3^(k+r) < 2^b*4^r) (large : 3*3^(k+r) < (2^b*4^r-3^(k+r))*(x-1)) :
    citer (3*r+i) x < x := by
  obtain ⟨d,e,v⟩ := trivial_scale (CycleMinimal.citer_pos x pos _) h
  rw [← citer_add,v]
  rw [e] at upper
  rw [pow_add] at small large
  by_contra! bad
  have m : (2^b*4^r-3^k*3^r)*(x-1)+3^k*3^r*(x-1)=2^b*4^r*(x-1) := by rw [← add_mul,Nat.sub_add_cancel small.le]
  have a := Nat.mul_le_mul_left (2^b*4^r) (show x-1 ≤ 3^r*d by omega)
  have u := Nat.mul_le_mul_right (3^r) upper
  rw [show x=x-1+1 by omega] at u
  nlinarith only [m,a,u,large,show 0 ≤ 2^b*3^r by positivity]

/-- 净倍率严格收缩时，所有足够大的起点在模仿结束时都已下降。 -/
theorem shadow_contract {k r x : ℕ} (pos : 0 < x)
    (h : pattern (3*r) (citer (2*k) x) = pattern (3*r) 1)
    (small : 3^(k+r) < 2^k*4^r) (large : 3*3^(k+r) < (2^k*4^r-3^(k+r))*(x-1)) :
    citer (3*r+2*k) x < x := by
  apply contract_core pos h _ small large
  exact (Nat.mul_le_mul_left _ (Nat.le_add_right _ 2)).trans (pair_ceiling k x)

theorem shadow_inputs (k r L : ℕ) :
    ∃ x ≥ L, 2 ≤ x ∧ pattern (3*r) (citer (2*k) x) = pattern (3*r) 1 ∧
      2^k*(citer (2*k) x+1)=3^k*(x+1) := by
  have co : Nat.Coprime (3^k) (4^r) := ((show Nat.Coprime 3 4 by decide).pow_left _).pow_right _
  obtain ⟨z,a,b⟩ := Nat.chineseRemainder co 0 2
  let M := L+4
  let y := z+3^k*4^r*M
  have e : 3^k ∣ y := dvd_add (by rwa [← Nat.modEq_zero_iff_dvd]) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have h : y ≡ 2 [MOD 4^r] := by
    unfold y;rw [Nat.ModEq,show 3^k*4^r*M=4^r*(3^k*M) by ring,Nat.add_mul_mod_self_left];exact b
  obtain ⟨v,hv⟩ := e
  have big : M ≤ v := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3^k)
    rw [← hv]; unfold y
    have e := Nat.le_mul_of_pos_right (3^k) (by positivity : 0 < 4^r)
    exact le_trans (Nat.mul_le_mul_right M e) (Nat.le_add_left _ _)
  let x := 2^k*v-1
  have base : M ≤ 2^k*v := big.trans (Nat.le_mul_of_pos_left _ (by positivity))
  unfold M at base
  have hx : x+1=2^k*v := by unfold x;omega
  obtain ⟨q,w,eq⟩ := odd_lift k v x hx
  have endq : citer (2*k) x=q := w.standard.1
  have rem : q ≡ 1 [MOD 4^r] := by
    rw [hv,← eq] at h
    exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) h
  refine ⟨x,by omega,by omega,by rw [endq];exact trivial_word.mpr rem,?_⟩
  rw [endq,eq,hx,mul_left_comm]
#print axioms shadow_inputs

theorem shadow_expand (k r L : ℕ) (gain : 2^k*4^r < 3^(k+r)) :
    ∃ x ≥ L, 2 ≤ x ∧ pattern (3*r) (citer (2*k) x) = pattern (3*r) 1 ∧ x < citer (3*r+2*k) x := by
  obtain ⟨x,hx,big,h,e⟩ := shadow_inputs k r L
  have py := CycleMinimal.citer_pos x (by omega) (2*k)
  obtain ⟨d,hd,finish⟩ := trivial_scale py h
  refine ⟨x,by omega,big,h,?_⟩
  rw [← citer_add,finish]
  apply Nat.lt_of_mul_lt_mul_left (a:=4^r*2^k)
  rw [pow_add] at gain
  have v := Nat.mul_le_mul_right x (show 2^k*4^r+1 ≤ 3^k*3^r from gain)
  rw [hd] at e
  have a := congrArg (fun z => 3^r*z) e
  have u := Nat.mul_le_mul_left (2^k) (Nat.pow_le_pow_left (by decide : 3≤4) r)
  have g := Nat.mul_le_mul_left (3^r) (Nat.pow_le_pow_left (by decide : 2≤3) k)
  nlinarith only [a,v,u,g,big]
#print axioms shadow_expand

/-- 固定 k、r 的精确分界。例外只限有限多个起点，不要求先选奇偶字。 -/
theorem shadow_threshold (k r : ℕ) :
    (∃ L, ∀ x ≥ L, pattern (3*r) (citer (2*k) x) = pattern (3*r) 1 →
        citer (3*r+2*k) x < x) ↔ 3^(k+r) < 2^k*4^r := by
  constructor
  · rintro ⟨L,h⟩
    rcases lt_trichotomy (3^(k+r)) (2^k*4^r) with u|e|v
    · exact u
    · have z : k+r=0 := by
        by_contra ne
        have d := dvd_pow_self 3 ne
        rw [e] at d
        have cp : Nat.Coprime 3 (2^k*4^r) := Nat.Coprime.mul_right ((show Nat.Coprime 3 2 by decide).pow_right _) ((show Nat.Coprime 3 4 by decide).pow_right _)
        have := Nat.eq_one_of_dvd_coprimes cp (dvd_refl _) d
        omega
      have := h L le_rfl
      simp [show k=0 by omega,show r=0 by omega,citer,pattern] at this
    · obtain ⟨x,l,_,same,b⟩ := shadow_expand k r L v
      exact (lt_asymm b (h x l same)).elim
  · intro h
    refine ⟨3*3^(k+r)+2,?_⟩
    intro x hx same
    apply shadow_contract (by omega) same h
    exact lt_of_lt_of_le (by omega : 3*3^(k+r)<x-1) (Nat.le_mul_of_pos_left _ (by omega))
#print axioms shadow_threshold

theorem shadow_obstruction (k : ℕ) (hk : 7 ≤ k) :
    ∃ x ≥ 2, pattern (3*k) (citer (2*k) x) = pattern (3*k) 1 ∧ x < citer (3*k+2*k) x := by
  have g : 8^k < 9^k := Nat.pow_lt_pow_left (by decide) (by omega)
  rw [show 8=2*4 by decide,mul_pow,show 9=3*3 by decide,mul_pow,← pow_add] at g
  obtain ⟨x,l,_,h,e⟩ := shadow_expand k k 2 g
  exact ⟨x,l,h,e⟩
#print axioms shadow_obstruction

/-- 奇数观察时刻若紧接着模仿至少一圈，则到达该时刻的最后一步必是折半。 -/
private theorem odd_entry {k r x : ℕ} (rp : 0 < r)
    (h : pattern (3*r) (citer (2*k+1) x) = pattern (3*r) 1) :
    2*citer (2*k+1) x = citer (2*k) x := by
  have v := (trivial_word.mp h).of_dvd (dvd_trans (by decide : 2 ∣ 4) (dvd_pow_self _ rp.ne'))
  change citer (2*k+1) x%2=1%2 at v
  rw [citer] at v ⊢
  unfold collatz at *
  split at v <;> split <;> omega

theorem odd_shadow_contract {k r x : ℕ} (pos : 0 < x) (rp : 0 < r)
    (h : pattern (3*r) (citer (2*k+1) x) = pattern (3*r) 1)
    (small : 3^(k+r) < 2^(k+1)*4^r) (large : 3*3^(k+r) < (2^(k+1)*4^r-3^(k+r))*(x-1)) :
    citer (3*r+(2*k+1)) x < x := by
  apply contract_core pos h _ small large
  rw [pow_succ,mul_assoc,odd_entry rp h]
  exact (Nat.mul_le_mul_left _ (Nat.le_add_right _ 2)).trans (pair_ceiling k x)

theorem odd_shadow_expand (k r L : ℕ) (gain : 2^(k+1)*4^r < 3^(k+r)) :
    ∃ x ≥ L, 2 ≤ x ∧ pattern (3*r) (citer (2*k+1) x) = pattern (3*r) 1 ∧ x < citer (3*r+(2*k+1)) x := by
  obtain ⟨v,hv,big,h,e⟩ := shadow_inputs k r L
  have py := CycleMinimal.citer_pos v (by omega) (2*k)
  obtain ⟨d,hd,finish⟩ := trivial_scale py h
  have start : citer (2*k+1) (2*v) = citer (2*k) v := by
    rw [← citer_add,show citer 1 (2*v)=v by simp [citer,collatz]]
  refine ⟨2*v,by omega,by omega,by rw [start];exact h,?_⟩
  rw [← citer_add,start,finish]
  apply Nat.lt_of_mul_lt_mul_left (a:=4^r*2^k)
  rw [pow_add 3 k r,pow_succ 2 k] at gain
  have u := Nat.mul_le_mul_right v (show 2^k*2*4^r+1 ≤ 3^k*3^r from gain)
  rw [hd] at e
  have a := congrArg (fun z => 3^r*z) e
  have p := Nat.mul_le_mul_left (2^k) (Nat.pow_le_pow_left (by decide : 3≤4) r)
  have g := Nat.mul_le_mul_left (3^r) (Nat.pow_le_pow_left (by decide : 2≤3) k)
  nlinarith only [a,u,p,g,big]

/-- 奇数观察时刻；r 必须为正，否则不能推出末步折半。 -/
theorem odd_threshold (k r : ℕ) (rp : 0 < r) :
    (∃ L, ∀ x ≥ L, pattern (3*r) (citer (2*k+1) x) = pattern (3*r) 1 →
        citer (3*r+(2*k+1)) x < x) ↔ 3^(k+r) < 2^(k+1)*4^r := by
  constructor
  · rintro ⟨L,h⟩
    rcases lt_trichotomy (3^(k+r)) (2^(k+1)*4^r) with u|e|v
    · exact u
    · have d := dvd_pow_self 3 (by omega : k+r ≠ 0)
      rw [e] at d
      have cp : Nat.Coprime 3 (2^(k+1)*4^r) := Nat.Coprime.mul_right ((show Nat.Coprime 3 2 by decide).pow_right _) ((show Nat.Coprime 3 4 by decide).pow_right _)
      have := Nat.eq_one_of_dvd_coprimes cp (dvd_refl _) d
      omega
    · obtain ⟨x,l,_,same,b⟩ := odd_shadow_expand k r L v
      exact (lt_asymm b (h x l same)).elim
  · intro h
    refine ⟨3*3^(k+r)+2,?_⟩
    intro x hx same
    apply odd_shadow_contract (by omega) rp same h
    exact lt_of_lt_of_le (by omega : 3*3^(k+r)<x-1) (Nat.le_mul_of_pos_left _ (by omega))

theorem full_threshold (i r : ℕ) (rp : 0 < r) :
    (∃ L, ∀ x ≥ L, pattern (3*r) (citer i x) = pattern (3*r) 1 →
        citer (3*r+i) x < x) ↔ 3^(i/2+r) < 2^((i+1)/2)*4^r := by
  let k := i/2
  rcases (show i=2*k ∨ i=2*k+1 by unfold k;omega) with e|e
  · rw [e,show 2*k/2=k by omega,show (2*k+1)/2=k by omega];exact shadow_threshold k r
  · rw [e,show (2*k+1)/2=k by omega,show (2*k+1+1)/2=k+1 by omega];exact odd_threshold k r rp
#print axioms full_threshold

/-- 不能把“所有足够大的起点”换成“所有起点”：第 7 步到 17，两圈后到 10。 -/
theorem odd_small_exception : 3^(7/2+2) < (2:ℕ)^((7+1)/2)*4^2 ∧
    citer 7 9 = 17 ∧ pattern 6 (citer 7 9) = pattern 6 1 ∧ citer 13 9 = 10 := by decide +kernel
#print axioms odd_small_exception


private theorem extra_margin {x k b r : ℕ} (big : 10 ≤ x) (small : 3^(k+r) < 2^b*4^r) :
    3^(k+(r+1)) < 2^b*4^(r+1) ∧
    3*3^(k+(r+1)) < (2^b*4^(r+1)-3^(k+(r+1)))*(x-1) := by
  rw [← add_assoc,pow_succ,pow_succ 4,← mul_assoc (2^b)]
  have := Nat.mul_le_mul_left (2^b*4^r*4-3^(k+r)*3) (show 9 ≤ x-1 by omega)
  constructor <;> omega


/-- 对每个至少为十的起点只需多付一个模仿圈；不再要求 x 随长度增长。 -/
theorem shadow_one_extra {x k r : ℕ} (big : 10 ≤ x)
    (h : pattern (3*(r+1)) (citer (2*k) x) = pattern (3*(r+1)) 1)
    (small : 3^(k+r) < 2^k*4^r) : citer (3*(r+1)+2*k) x < x := by
  have m := extra_margin big small
  exact shadow_contract (by omega) h m.1 m.2
#print axioms shadow_one_extra

theorem odd_one_extra {x k r : ℕ} (big : 10 ≤ x)
    (h : pattern (3*(r+1)) (citer (2*k+1) x) = pattern (3*(r+1)) 1)
    (small : 3^(k+r) < 2^(k+1)*4^r) : citer (3*(r+1)+(2*k+1)) x < x := by
  have m := extra_margin big small
  exact odd_shadow_contract (by omega) (by omega) h m.1 m.2
#print axioms odd_one_extra

private theorem entry_ceiling {i r x : ℕ} (rp : 0 < r)
    (h : pattern (3*r) (citer i x) = pattern (3*r) 1) :
    2^((i+1)/2)*citer i x ≤ 3^(i/2)*(x+2) := by
  let k := i/2
  rcases (show i=2*k ∨ i=2*k+1 by unfold k;omega) with e|e
  · rw [e,show 2*k/2=k by omega,show (2*k+1)/2=k by omega]
    exact (Nat.mul_le_mul_left _ (Nat.le_add_right _ 2)).trans (pair_ceiling k x)
  · rw [e] at h ⊢
    rw [show (2*k+1)/2=k by omega,show (2*k+1+1)/2=k+1 by omega,pow_succ,mul_assoc,odd_entry rp h]
    exact (Nat.mul_le_mul_left _ (Nat.le_add_right _ 2)).trans (pair_ceiling k x)

/-- 若收缩侧出现反例，幂差必须小于仅由观察时刻确定的界。 -/
theorem exception_gap {i r x : ℕ} (big : 2 ≤ x) (rp : 0 < r)
    (h : pattern (3*r) (citer i x) = pattern (3*r) 1)
    (bad : x ≤ citer (3*r+i) x) :
    2^((i+1)/2)*4^r + 2^((i+1)/2) ≤ 3^(i/2+r) + 3*3^(i/2) := by
  obtain ⟨d,q,e⟩ := trivial_scale (CycleMinimal.citer_pos x (by omega) i) h
  have u := entry_ceiling rp h
  rw [← citer_add,e] at bad
  rw [q] at u
  have p : 0 < d := by by_contra! z; rw [show d=0 by omega,mul_zero] at bad;omega
  rw [pow_add 3]
  by_cases g : 2^((i+1)/2)*4^r ≤ 3^(i/2)*3^r
  · have v : 2^((i+1)/2) ≤ 3*3^(i/2) := by
      apply le_trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega : (i+1)/2 ≤ i/2+1))
      rw [pow_succ'];exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
    omega
  have m := Nat.mul_le_mul_left (3^(i/2)) bad
  have v := Nat.mul_le_mul_right (d-1) (le_of_not_ge g)
  have w := congrArg (fun n => 2^((i+1)/2)*4^r*n) (show d-1+1=d by omega)
  have w' := congrArg (fun n => 3^(i/2)*3^r*n) (show d-1+1=d by omega)
  nlinarith only [w,w',m,u,v]
#print axioms exception_gap

private def narrow (i r : ℕ) : Prop :=
  3^(i/2+r) < 2^((i+1)/2)*4^r ∧ 2^((i+1)/2)*4^r+2^((i+1)/2) ≤ 3^(i/2+r)+3*3^(i/2)

private theorem cut_r {i r : ℕ} (h : narrow i r) : r ≤ 4*(i/2)+4 := by
  let k := i/2
  have a (j : ℕ) : 3^j*3^(4*j) ≤ 4^(4*j) := by
    rw [pow_mul,pow_mul,← mul_pow];exact Nat.pow_le_pow_left (by decide) _
  by_contra! gt
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (show 4*k+5 ≤ r by unfold k;omega)
  have u := Nat.mul_le_mul (a k) (Nat.pow_le_pow_left (by decide : 3 ≤ 4) d)
  have v : 3^k*3^r*4 < 4^r*2 := by
    rw [e,pow_add 3 (4*k+5),pow_add 4 (4*k+5),pow_add 3 (4*k),pow_add 4 (4*k)]
    nlinarith only [u,show 0 < 4^(4*k)*4^d by positivity]
  have b := h.2
  rw [pow_add 3] at b
  have m := Nat.le_mul_of_pos_left (4^r) (by positivity : 0 < 2^((i+1)/2))
  have f := Nat.mul_le_mul_left (3^k) (Nat.pow_le_pow_right (by decide : 0<3) (by omega : 2 ≤ r))
  unfold k at *
  rw [show (3:ℕ)^2=9 by decide] at f
  have v2 : 2*(3^(i/2)*3^r) < 4^r := by omega
  linarith only [v2,b,m,f,Nat.zero_le (2^((i+1)/2)),Nat.zero_le (3^(i/2))]
/-- 用幂差筛去不可能出现例外的参数，再核对剩余五组。 -/
private theorem narrow_small {i r : ℕ} (hi : i ≤ 64) (rp : 0 < r) (h : narrow i r) :
    (i=0 ∧ r=1) ∨ (i=2 ∧ r=2) ∨ (i=4 ∧ r=3) ∨ (i=5 ∧ r=1) ∨ (i=7 ∧ r=2) := by
  have hr := cut_r h
  have test : ∀ a : Fin 65, ∀ b : Fin 133, let i := a.val;let r := b.val
        0 < r → narrow i r → (i=0 ∧ r=1) ∨ (i=2 ∧ r=2) ∨ (i=4 ∧ r=3) ∨ (i=5 ∧ r=1) ∨ (i=7 ∧ r=2) := by
    unfold narrow
    decide +kernel
  exact test ⟨i,by omega⟩ ⟨r,by omega⟩ rp h

theorem only_nine {i r x : ℕ} (hi : i ≤ 64) (big : 2 ≤ x) (rp : 0 < r)
    (h : pattern (3*r) (citer i x) = pattern (3*r) 1)
    (small : 3^(i/2+r) < 2^((i+1)/2)*4^r)
    (bad : x ≤ citer (3*r+i) x) : x=9 ∧ i=7 ∧ r=2 := by
  have lim : (2^((i+1)/2)*4^r-3^(i/2+r))*(x-1) ≤ 3*3^(i/2+r) := by
    by_contra! large
    exact bad.not_gt (contract_core (by omega) h (entry_ceiling rp h) small large)
  have cases := narrow_small hi rp ⟨small,exception_gap big rp h bad⟩
  have cap : x ≤ 57 := by
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at lim <;> omega
  have test : ∀ a : Fin 58, ∀ b : Fin 8, ∀ c : Fin 4, let z := a.val;let t := b.val;let s := c.val
      2 ≤ z → 0 < s → 3^(t/2+s) < 2^((t+1)/2)*4^s → citer t z ≡ 1 [MOD 4^s] →
      z ≤ citer (3*s+t) z → z=9 ∧ t=7 ∧ s=2 := by decide +kernel
  exact test ⟨x,by omega⟩ ⟨i,by omega⟩ ⟨r,by omega⟩ big rp small (trivial_word.mp h) bad
#print axioms only_nine

private theorem gap_of_powers {a b d : ℕ} (lt : a^d < b^d) (hd : 2 ≤ d) :
    a^(d-1) ≤ b^d-a^d := by
  have ab : a < b := by by_contra! h;exact lt.not_ge (Nat.pow_le_pow_left h d)
  have v := Nat.mul_le_mul (Nat.pow_le_pow_left ab.le (d-1)) (show a+1 ≤ b from ab)
  rw [mul_add,mul_one,← pow_succ,← pow_succ,show d-1+1=d by omega] at v
  omega

private theorem depth_gt {i r : ℕ} (hi : 64 < i) (small : 3^(i/2+r) < 2^((i+1)/2)*4^r) :
    i/2+2 ≤ r := by
  let k := i/2
  have growth (n : ℕ) (hn : 32 ≤ n) : 2*8^n*4 ≤ 9^n := by
    clear small hi
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ 8 n,pow_succ 9 n];omega
  by_contra! lt
  have le : r ≤ k+1 := by unfold k;omega
  have m : 2^((i+1)/2)*4^(k+1) ≤ 3^(k+(k+1)) := by
    have g := growth k (by unfold k;omega)
    rw [show 8=2*4 by decide,mul_pow 2 4,show 9=3*3 by decide,mul_pow 3 3] at g
    have b := Nat.pow_le_pow_right (by decide : 0<2) (show (i+1)/2 ≤ k+1 by unfold k;omega)
    rw [pow_succ' 2 k] at b
    rw [pow_succ 4 k,pow_add 3 k,pow_succ 3 k]
    nlinarith only [g,Nat.mul_le_mul_right (4^k*4) b,show 0≤3^k*3^k by positivity]
  obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le le
  rw [e,← add_assoc,pow_add 4 r,pow_add 3 (k+r)] at m
  have v := Nat.mul_lt_mul_of_pos_right small (by positivity : 0<4^u)
  have w := Nat.mul_le_mul_left (3^(k+r)) (Nat.pow_le_pow_left (by decide : 3 ≤ 4) u)
  rw [← mul_assoc] at m
  exact v.not_ge (m.trans w)

/-- 一切剩余例外的两个幂指数必须互素。 -/
theorem exception_coprime {i r x : ℕ} (big : 2 ≤ x) (rp : 0 < r)
    (h : pattern (3*r) (citer i x) = pattern (3*r) 1)
    (small : 3^(i/2+r) < 2^((i+1)/2)*4^r)
    (bad : x ≤ citer (3*r+i) x) : Nat.Coprime (i/2+r) ((i+1)/2+2*r) := by
  by_cases hi : i ≤ 64
  · obtain ⟨_,rfl,rfl⟩ := only_nine hi big rp h small bad
    decide
  have dr := depth_gt (by omega) small
  have u := exception_gap big rp h bad
  have conv : 2^((i+1)/2)*4^r=2^((i+1)/2+2*r) := by rw [pow_add,pow_mul];rfl
  rw [conv] at u small
  let d := Nat.gcd (i/2+r) ((i+1)/2+2*r)
  obtain ⟨a,ea⟩ : d ∣ i/2+r := Nat.gcd_dvd_left _ _
  obtain ⟨b,eb⟩ : d ∣ (i+1)/2+2*r := Nat.gcd_dvd_right _ _
  change d=1
  by_contra ne
  have hd : 2 ≤ d := by by_contra! lt;rw [show d=0 by omega,zero_mul] at ea;omega
  have pa : i/2+1 ≤ a*(d-1) := by
    have one := congrArg (fun v => a*v) (show d-1+1=d by omega)
    rw [mul_add,mul_one,mul_comm a d] at one
    have := Nat.mul_le_mul_right a hd
    omega
  rw [ea,eb,mul_comm d a,mul_comm d b,pow_mul 3,pow_mul 2] at small u
  have g := gap_of_powers small hd
  rw [← pow_mul] at g
  have v := Nat.pow_le_pow_right (by decide : 0<3) pa
  rw [pow_succ'] at v
  have pos : 0 < 2^((i+1)/2) := by positivity
  omega
#print axioms exception_coprime

/-- 例外给出 log₂3 的互素上逼近，误差以模仿圈数指数衰减。 -/
theorem exception_approx {i r x : ℕ} (big : 2 ≤ x) (rp : 0 < r)
    (h : pattern (3*r) (citer i x) = pattern (3*r) 1)
    (small : 3^(i/2+r) < 2^((i+1)/2)*4^r)
    (bad : x ≤ citer (3*r+i) x) :
    let a := i/2+r
    let b := (i+1)/2+2*r
    Nat.Coprime a b ∧ 0 < (b:ℝ)-a*ratio ∧ ((b:ℝ)-a*ratio)*log 2*3^r < 3 := by
  let a := i/2+r
  let b := (i+1)/2+2*r
  have cop := exception_coprime big rp h small bad
  have u := exception_gap big rp h bad
  have conv : 2^((i+1)/2)*4^r=2^b := by unfold b;rw [pow_add,pow_mul];rfl
  rw [conv] at u small
  have hp : 0 < 2^((i+1)/2) := by positivity
  have lo : (3:ℝ)^a < 2^b := by exact_mod_cast small
  have hi : (2:ℝ)^b < 3^a+3*3^(i/2) := by exact_mod_cast (show 2^b < 3^a+3*3^(i/2) by unfold a;omega)
  have v := log_lt_log (by positivity) lo
  have m := log_le_sub_one_of_pos (show (0:ℝ)<2^b/3^a by positivity)
  rw [log_div (by positivity) (by positivity)] at m
  rw [log_pow,log_pow] at m v
  have d : 0 < log 2 := log_pos (by norm_num)
  have eq : ((b:ℝ)-a*ratio)*log 2 = b*log 2-a*log 3 := by unfold ratio;field_simp
  have q : ((2:ℝ)^b/3^a-1)*3^r < 3 := by
    unfold a at hi ⊢
    rw [pow_add (3:ℝ) (i/2) r] at hi ⊢
    field_simp
    linarith
  refine ⟨cop,?_,?_⟩
  · exact pos_of_mul_pos_left (eq.symm ▸ sub_pos.mpr v) d.le
  · rw [eq];exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right m (by positivity)) q
#print axioms exception_approx

private theorem pair_loss (s : ℕ) (h : 2 ≤ s) :
    2^s*2^((s+1)/2)*3 ≤ 3^s*3^(s/2)*2 := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    by_cases z : s < 4
    · interval_cases s <;> decide
    obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (show 2 ≤ s by omega)
    rw [add_comm] at e
    have v := ih j (by omega) (by omega)
    rw [e,show (j+2+1)/2=(j+1)/2+1 by omega,show (j+2)/2=j/2+1 by omega,
      pow_add 2 j 2,pow_add 3 j 2,pow_succ 2 ((j+1)/2),pow_succ 3 (j/2)]
    nlinarith only [v,show 0 ≤ 3^j*3^(j/2) by positivity]

private theorem low_count {x i r o s : ℕ} (big : 5 ≤ x)
    (w : Walk x o s (citer i x)) (len : 2*o+s=i)
    (h : pattern (3*r) (citer i x) = pattern (3*r) 1)
    (small : 3^(i/2+r) < 2^((i+1)/2)*4^r)
    (bad : x ≤ citer (3*r+i) x) : s ≤ 1 := by
  by_contra! many
  obtain ⟨d,q,e⟩ := trivial_scale (CycleMinimal.citer_pos x (by omega) i) h
  rw [← citer_add,e] at bad
  have g := shifted_walk_bound w (by omega)
  rw [q] at g
  have v := pair_loss s many
  have a := Nat.mul_le_mul g v
  have cap : 3*2^((i+1)/2)*(4^r*d) ≤ 2*3^(i/2)*(x+1) := by
    rw [show (i+1)/2=o+(s+1)/2 by omega,show i/2=o+s/2 by omega,pow_add 2 o,pow_add 3 o]
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^s*3^s)
    nlinarith only [a,show 0 ≤ 2^o*3^s*2^s*2^((s+1)/2) by positivity]
  rw [pow_add 3] at small
  have f := Nat.mul_le_mul_left (3*2^((i+1)/2)*4^r) bad
  have u := Nat.mul_lt_mul_of_pos_right small (show 0 < x+1 by omega)
  have b := Nat.mul_le_mul_left (2^((i+1)/2)*4^r) big
  nlinarith only [b,u,f,Nat.mul_le_mul_right (3^r) cap]

/-- 指定终点不降时，例外只能以最大可能的奇数步数进入，故前段至多有一次单独折半。 -/
theorem maximal_entry {x i r : ℕ} (big : 5 ≤ x) (rp : 0 < r)
    (h : pattern (3*r) (citer i x) = pattern (3*r) 1)
    (small : 3^(i/2+r) < 2^((i+1)/2)*4^r)
    (bad : x ≤ citer (3*r+i) x) :
    Walk x (i/2) (i%2) (citer i x) ∧ countOdd i x=i/2 := by
  have v := (trivial_word.mp h).of_dvd (dvd_trans (by decide : 2 ∣ 4) (dvd_pow_self _ rp.ne'))
  obtain ⟨o,s,w,len⟩ := odd_end_walk i x (show citer i x%2=1 from v)
  have l := low_count big w len h small bad
  have e := w.standard.2
  rw [len] at e
  exact ⟨by rwa [show i/2=o by omega,show i%2=s by omega],by omega⟩
#print axioms maximal_entry

private theorem pure_entry {x o y : ℕ} (w : Walk x o 0 y) :
    ∃ m, x+1=2^o*m ∧ y+1=3^o*m := by
  generalize e : 0=s at w
  induction w with
  | done x => exact ⟨x+1,by simp,by simp⟩
  | @odd x o s y odd _ ih =>
    obtain ⟨m,a,b⟩ := ih e
    have d : 3 ∣ 2^o*m := by rw [← a]; exact ⟨(x+1)/2,by omega⟩
    obtain ⟨v,hv⟩ := ((show Nat.Coprime 3 2 by decide).pow_right o).dvd_of_dvd_mul_left d
    refine ⟨v,?_,?_⟩
    · rw [hv,mul_left_comm] at a
      rw [pow_succ',mul_assoc];omega
    · rw [pow_succ,mul_assoc,← hv,b]
  | even => omega

private theorem split_one {x o y : ℕ} (w : Walk x o 1 y) :
    ∃ a b z, a+b=o ∧ Walk x a 0 (2*z) ∧ Walk z b 0 y := by
  generalize e : 1=s at w
  induction w with
  | done => omega
  | @odd x o s y odd _ ih =>
    obtain ⟨a,b,z,t,p,q⟩ := ih e
    exact ⟨a+1,b,z,by omega,.odd odd p,q⟩
  | @even x o s y even w _ =>
    refine ⟨0,o,x/2,by omega,?_,by rwa [show s=0 by omega] at w⟩
    rw [show 2*(x/2)=x by omega];exact .done _

/-- 正式的整数入口限制。奇时刻唯一单独折半的位置 a 由两个纯奇数段夹定。 -/
theorem entry_codes {x i r : ℕ} (big : 5 ≤ x) (rp : 0 < r)
    (h : pattern (3*r) (citer i x) = pattern (3*r) 1)
    (small : 3^(i/2+r) < 2^((i+1)/2)*4^r)
    (bad : x ≤ citer (3*r+i) x) :
    ∃ d, citer i x=1+4^r*d ∧ citer (3*r+i) x=1+3^r*d ∧
      ((i%2=0 ∧ ∃ m, x+1=2^(i/2)*m ∧ 2+4^r*d=3^(i/2)*m) ∨
       (i%2=1 ∧ ∃ a b m n, a+b=i/2 ∧ x+1=2^a*m ∧ 3^a*m+1=2^(b+1)*n ∧ 2+4^r*d=3^b*n)) := by
  have w := (maximal_entry big rp h small bad).1
  obtain ⟨d,u,v⟩ := trivial_scale (CycleMinimal.citer_pos x (by omega) i) h
  refine ⟨d,u,by rw [← citer_add,v],?_⟩
  rcases (show i%2=0 ∨ i%2=1 by omega) with e|e <;> rw [e] at w
  · obtain ⟨m,p,q⟩ := pure_entry w
    exact Or.inl ⟨e,m,p,by omega⟩
  · obtain ⟨a,b,z,f,p,q⟩ := split_one w
    obtain ⟨m,mx,mz⟩ := pure_entry p
    obtain ⟨n,nz,ny⟩ := pure_entry q
    exact Or.inr ⟨e,a,b,m,n,f,mx,by rw [pow_succ',mul_assoc];omega,by omega⟩
#print axioms entry_codes

/-- 总倍率小于一时，若仍未降，超出原起点的量至多为二；偶观察时刻至多为一。 -/
theorem exception_displacement {x i r : ℕ} (big : 5 ≤ x) (rp : 0 < r)
    (h : pattern (3*r) (citer i x) = pattern (3*r) 1)
    (small : 3^(i/2+r) < 2^((i+1)/2)*4^r)
    (bad : x ≤ citer (3*r+i) x) : citer (3*r+i) x ≤ x+1+i%2 := by
  obtain ⟨d,q,e⟩ := trivial_scale (CycleMinimal.citer_pos x (by omega) i) h
  have g := (walk_bounds (maximal_entry big rp h small bad).1).2
  rw [q,show i/2+i%2=(i+1)/2 by omega] at g
  rw [← citer_add,e] at bad ⊢
  have p : 0 < d := by by_contra! z;rw [show d=0 by omega,mul_zero] at bad;omega
  rw [pow_add] at small
  have u := Nat.mul_lt_mul_of_pos_right small p
  have v : 3^r*d < x+2^(i%2) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=3^(i/2))
    nlinarith only [g,u,show 0 ≤ 2^((i+1)/2) by positivity]
  rcases (show i%2=0 ∨ i%2=1 by omega) with a|a <;> rw [a] at v ⊢ <;> omega
#print axioms exception_displacement

/-- 若 x≥5 且到模仿终点后第三步都不低于 x，则符合收缩式的模仿段之后必定回到 x。 -/
theorem shadow_return {x i r : ℕ} (big : 5 ≤ x) (rp : 0 < r)
    (floorX : ∀ t ≤ 3+(3*r+i), x ≤ citer t x)
    (h : pattern (3*r) (citer i x) = pattern (3*r) 1)
    (small : 3^(i/2+r) < 2^((i+1)/2)*4^r) :
    citer (3*r+i) x = x := by
  have bad := floorX (3*r+i) (by omega)
  have u := exception_displacement big rp h small bad
  have a := floorX 1 (by omega)
  change x ≤ collatz x at a
  unfold collatz at a
  have b := floorX (3*r+i+1) (by omega)
  rw [citer] at b
  unfold collatz at b
  have ox : x%2=1 := by split at a <;> omega
  have oy : citer (3*r+i) x%2=1 := by split at b <;> omega
  have v := floorX 3 (by omega)
  have mod : x%4=3 := by
    by_contra! ne
    change x ≤ collatz (collatz (collatz x)) at v
    rw [collatz_odd ox,collatz_even (by omega : (3*x+1)%2=0),collatz_even (by omega)] at v
    omega
  obtain ⟨d,_,e⟩ := trivial_scale (CycleMinimal.citer_pos x (by omega) i) h
  have m : citer (3*r+i) x = 1+3^r*d := by rw [← citer_add,e]
  obtain ⟨k,hk⟩ := dvd_mul_of_dvd_left (dvd_pow_self 3 rp.ne') d
  rw [hk] at m
  by_contra ne
  have hop : citer (3*r+i) x = x+2 := by omega
  have next := floorX (3+(3*r+i)) le_rfl
  rw [← citer_add,hop] at next
  change x ≤ collatz (collatz (collatz (x+2))) at next
  rw [collatz_odd (by omega : (x+2)%2=1),collatz_even (by omega : (3*(x+2)+1)%2=0),collatz_even (by omega)] at next
  omega
#print axioms shadow_return

/-- 若未在指定时限内跌破起点，则形成闭路，且至多有一段额外的单独折半。 -/
theorem drop_or_special_cycle {x i r : ℕ} (big : 5 ≤ x) (rp : 0 < r)
    (h : pattern (3*r) (citer i x) = pattern (3*r) 1)
    (small : 3^(i/2+r) < 2^((i+1)/2)*4^r) :
    (∃ t ≤ 3+(3*r+i), citer t x < x) ∨
    (citer (3*r+i) x=x ∧ Walk x (i/2) (i%2) (citer i x) ∧ 3^r ∣ x-1) := by
  by_cases d : ∃ t ≤ 3+(3*r+i), citer t x < x
  · exact Or.inl d
  push Not at d
  have eq := shadow_return big rp d h small
  have w := maximal_entry big rp h small eq.ge
  obtain ⟨m,_,f⟩ := trivial_scale (CycleMinimal.citer_pos x (by omega) i) h
  rw [citer_add,eq] at f
  exact Or.inr ⟨eq,w.1,m,by omega⟩
#print axioms drop_or_special_cycle

/-- 反例若无重复，则从任一尾部最小点起，任何模仿段的指数都在扩张侧。 -/
theorem escape_excludes_shadow {x : ℕ} (inj : Function.Injective fun t => citer t x)
    (N : ℕ) : ∃ t ≥ N, ∀ i r : ℕ, 0 < r →
      pattern (3*r) (citer i (citer t x)) = pattern (3*r) 1 →
      2^((i+1)/2)*4^r ≤ 3^(i/2+r) := by
  classical
  have lim := inj.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at lim
  obtain ⟨M,hM⟩ := eventually_atTop.mp (tendsto_atTop.mp lim 5)
  have ex : ∃ y, ∃ t ≥ max M N, citer t x = y := ⟨_,max M N,le_rfl,rfl⟩
  obtain ⟨t,ht,e⟩ := Nat.find_spec ex
  refine ⟨t,by omega,?_⟩
  intro i r rp h
  by_contra! small
  have floorX (u : ℕ) : citer t x ≤ citer u (citer t x) := by
    rw [citer_add];conv => lhs;rw [e]
    exact Nat.find_min' ex ⟨u+t,by omega,rfl⟩
  have back := shadow_return (hM t (by omega)) rp (fun t _ => floorX t) h small
  rw [citer_add] at back
  have := inj back
  omega
#print axioms escape_excludes_shadow

/-- 仅用 Rhin 下界的弱化特例。作为显式输入，不作为公理。 -/
def LogGap14 : Prop := ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
    (a:ℝ)*log 3 < b*log 2 → 1 ≤ ((b:ℝ)*log 2-a*log 3)*10^13*a^14

private theorem exponential_cut (r : ℕ) (hr : 100 ≤ r) : 3*10^13*(2*r)^14 ≤ 3^r := by
  induction r,hr using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    have h := Nat.pow_le_pow_left (show 70*(2*(n+1)) ≤ 71*(2*n) by omega) 14
    rw [mul_pow 70,mul_pow 71] at h
    have a := Nat.mul_le_mul_right ((2*n)^14) (show 71^14 ≤ 3*70^14 by decide +kernel)
    have q : (2*(n+1))^14 ≤ 3*(2*n)^14 := by
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<70^14)
      exact (h.trans a).trans (le_of_eq (by ring))
    rw [pow_succ 3 n];omega

/-- 读入明确的对数下界后，将所有时刻的例外压至一个。 -/
theorem unique_exception (bound : LogGap14) {i r x : ℕ} (big : 2 ≤ x) (rp : 0 < r)
    (h : pattern (3*r) (citer i x) = pattern (3*r) 1)
    (small : 3^(i/2+r) < 2^((i+1)/2)*4^r)
    (bad : x ≤ citer (3*r+i) x) : x=9 ∧ i=7 ∧ r=2 := by
  by_cases hi : i ≤ 64
  · exact only_nine hi big rp h small bad
  have dr := depth_gt (by omega) small
  have hr : 100 ≤ r := by
    by_contra! lt
    have test : ∀ a : Fin 200, ∀ b : Fin 100, 64 < a.val → ¬ narrow a.val b.val := by
      unfold narrow;decide +kernel
    exact test ⟨i,by omega⟩ ⟨r,lt⟩ (by change 64 < i;omega) ⟨small,exception_gap big rp h bad⟩
  let a := i/2+r
  let b := (i+1)/2+2*r
  have le : 1 ≤ a := by unfold a;omega
  have bp : 1 ≤ b := by unfold b;omega
  have cap : a ≤ 2*r := by unfold a;omega
  have v := exception_approx big rp h small bad
  change Nat.Coprime a b ∧ 0 < (b:ℝ)-a*ratio ∧ ((b:ℝ)-a*ratio)*log 2*3^r < 3 at v
  have d : 0 < log 2 := log_pos (by norm_num)
  have eq : ((b:ℝ)-a*ratio)*log 2 = b*log 2-a*log 3 := by unfold ratio;field_simp
  have p := mul_pos v.2.1 d
  rw [eq] at p
  have lo := bound a b le bp (sub_pos.mp p)
  have cut : 3*10^13*(a:ℝ)^14 ≤ 3^r := by
    exact_mod_cast (Nat.mul_le_mul_left (3*10^13) (Nat.pow_le_pow_left cap 14)).trans (exponential_cut r hr)
  have u := v.2.2
  rw [eq] at u
  nlinarith only [lo,u,mul_le_mul_of_nonneg_left cut p.le]
#print axioms unique_exception

/-- 对数下界给出的统一下降期限。唯一端点例外 9 在下一步降到 5。 -/
theorem shadow_deadline (bound : LogGap14) {i r x : ℕ} (big : 2 ≤ x) (rp : 0 < r)
    (h : pattern (3*r) (citer i x) = pattern (3*r) 1)
    (small : 3^(i/2+r) < 2^((i+1)/2)*4^r) :
    ∃ t ≤ 3*r+i+1, citer t x < x := by
  by_cases d : citer (3*r+i) x < x
  · exact ⟨_,by omega,d⟩
  obtain ⟨rfl,rfl,rfl⟩ := unique_exception bound big rp h small (by omega)
  exact ⟨14,by decide,by decide +kernel⟩
#print axioms shadow_deadline

private theorem log_shift_half {x o s y M : ℕ} (w : Walk x o s y) (mp : 0 < M)
    (high : ∀ t ≤ 2*o+s, M ≤ citer t x) :
    log ((y:ℝ)+1) - log ((x:ℝ)+1) - (o:ℝ)*(log 3-log 2) + s*log 2 ≤ (s:ℝ)/(2*M) := by
  induction w with
  | done => simp
  | @odd x o s y odd _ ih =>
    have e : citer 2 x = (3*x+1)/2 := by simp [citer,collatz,odd,show (3*x+1)%2=0 by omega]
    have u := ih (fun t ht => by rw [← e,citer_add];exact high _ (by omega))
    have a : 2*(((3*x+1)/2:ℕ):ℝ)+2 = 3*((x:ℝ)+1) := by exact_mod_cast (by omega : 2*((3*x+1)/2)+2=3*(x+1))
    have b := congrArg log (show 2*((((3*x+1)/2:ℕ):ℝ)+1) = 3*((x:ℝ)+1) by linarith)
    rw [log_mul (by norm_num) (by positivity),log_mul (by norm_num) (by positivity)] at b
    push_cast
    linarith only [b,u]
  | @even x o s y even _ ih =>
    have e : citer 1 x = x/2 := by simp [citer,collatz,even]
    have u := ih (fun t ht => by rw [← e,citer_add];exact high _ (by omega))
    have a : 2*((x/2:ℕ):ℝ) = x := by exact_mod_cast (by omega : 2*(x/2)=x)
    have b := log_le_sub_one_of_pos (show (0:ℝ)<2*(((x/2:ℕ):ℝ)+1)/(x+1) by positivity)
    rw [log_div (by positivity) (by positivity),log_mul (by norm_num) (by positivity)] at b
    have z : (M:ℝ)*2 ≤ x := by
      have g := high 1 (by omega)
      rw [e] at g
      exact_mod_cast (by omega : M*2 ≤ x)
    have v : 2*(((x/2:ℕ):ℝ)+1)/(x+1)-1 ≤ 1/(2*(M:ℝ)) := by
      field_simp
      nlinarith only [z,congrArg (fun t : ℝ => t*M) a]
    push_cast
    rw [add_div]
    linarith only [b,u,v]

/-- 只按单独折半计费，与奇数步数及全轨道是否有重复无关。 -/
theorem reset_window_bound {x o s y M : ℕ} (w : Walk x o s y) (mp : 0 < M)
    (high : ∀ t ≤ 2*o+s, M ≤ citer t x) :
    ((resets (o+s) x:ℝ) - resetRate*s - 1)*(log 3-log 2) ≤ ((s:ℝ)+2)/M := by
  have hx : M ≤ x := high 0 (by omega)
  have hy := high (2*o+s) le_rfl
  rw [w.standard.1] at hy
  have pos := mp.trans_le hx
  have py := mp.trans_le hy
  have bal : (dfind 3 (2*y):ℝ) + 2*s = dfind 3 (2*x) + (o:ℝ) + resets (o+s) x := by
    exact_mod_cast index_balance w pos
  have b := congrArg (fun z : ℝ => z*(log 3-log 2)) bal
  have d : 0 < log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have eq : resetRate*(log 3-log 2) = 2*(log 3-log 2)-log 2 := by unfold resetRate;field_simp
  have a := phase_pair x y pos py
  have t := (log_shift_half w mp high).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith : (M:ℝ) ≤ 2*M))
  have u := log_le_sub_one_of_pos (show (0:ℝ)<(x+1)/(x:ℝ) by positivity)
  rw [log_div (by positivity) (by positivity)] at u
  have v := log_le_log (by positivity) (show (y:ℝ) ≤ y+1 by linarith)
  have k : (x+1)/(x:ℝ)-1 ≤ 1/(M:ℝ) := by field_simp;linarith [show (M:ℝ) ≤ x by exact_mod_cast hx]
  have j : (y:ℝ)⁻¹ ≤ 1/(M:ℝ) := by rw [← one_div];exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hy)
  rw [add_div,show (2:ℝ)/M=1/M+1/M by ring]
  linarith only [a,b,t,u,v,k,j,congrArg (fun z : ℝ => z*s) eq]
#print axioms reset_window_bound

/-- 一个多出的约瑟夫重置，迫使窗口内出现显式多项式以下的小值。 -/
theorem reset_spike (bound : LogGap14) {x o s y : ℕ} (w : Walk x o s y) (sp : 0 < s)
    (more : ⌊resetRate*s⌋₊+2 ≤ resets (o+s) x) :
    ∃ t ≤ 2*o+s, citer t x ≤ (s+2)*10^13*(2*s-⌊resetRate*s⌋₊-1)^14 := by
  let m := ⌊resetRate*s⌋₊
  have d : 0 < log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have r : resetRate < 1 := by
    have h := log_lt_log (by positivity) (show (3:ℝ) < 2^2 by norm_num)
    rw [log_pow] at h
    push_cast at h
    unfold resetRate
    have z : 1 < log 2/(log 3-log 2) := (lt_div_iff₀ d).mpr (by linarith)
    linarith
  have p := rate_pos
  have f : (m:ℝ) ≤ resetRate*s := Nat.floor_le (by positivity)
  have ms : m < s := by exact_mod_cast f.trans_lt (mul_lt_of_lt_one_left (by positivity) r)
  let a := 2*s-m-1
  have ap : 1 ≤ a := by unfold a;omega
  have e : (a:ℝ)+m+1=2*s := by exact_mod_cast (show a+m+1=2*s by unfold a;omega)
  have eq : resetRate*(log 3-log 2) = 2*(log 3-log 2)-log 2 := by unfold resetRate;field_simp
  have id : ((m:ℝ)+1-resetRate*s)*(log 3-log 2) = ((a+s:ℕ):ℝ)*log 2-a*log 3 := by
    push_cast
    linarith only [congrArg (fun z : ℝ => z*s) eq,congrArg (fun z : ℝ => z*(log 3-log 2)) e]
  have g := mul_pos (sub_pos.mpr (Nat.lt_floor_add_one (resetRate*s))) d
  rw [show ⌊resetRate*s⌋₊=m from rfl,id] at g
  have lo := bound a (a+s) ap (by omega) (sub_pos.mp g)
  rw [← id] at lo
  let M := (s+2)*10^13*a^14+1
  by_contra! bad
  have u := reset_window_bound w (M:=M) (by unfold M;omega) bad
  have j : (m:ℝ)+2 ≤ resets (o+s) x := by exact_mod_cast more
  have k := (mul_le_mul_of_nonneg_right (show (m:ℝ)+1-resetRate*s ≤ (resets (o+s) x:ℝ)-resetRate*s-1 by linarith) d.le).trans u
  have q := lo.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k (by norm_num : (0:ℝ) ≤ 10^13)) (by positivity))
  have mp : 0 < M := by unfold M;omega
  field_simp at q
  unfold M at q
  push_cast at q
  linarith
#print axioms reset_spike

private def drops (n : ℕ) : ℕ → ℕ → Bool
  | 0, y => decide (y < n)
  | k+1, y => decide (y < n) || drops n k (collatz y)

private theorem drops_sound (n k y : ℕ) (h : drops n k y = true) : ∃ t, citer t y < n := by
  induction k generalizing y with
  | zero => exact ⟨0,of_decide_eq_true h⟩
  | succ k ih =>
    rw [drops,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with lo|more
    · exact ⟨0,lo⟩
    obtain ⟨t,lt⟩ := ih _ more
    exact ⟨t+1,by rw [← citer_add];exact lt⟩

set_option maxHeartbeats 1200000 in
private theorem avoid100000 {x : ℕ} (pos : 0 < x) (avoid : ∀ t, citer t x ≠ 1) : 100000 ≤ x := by
  have test : ∀ a : Fin 100, ∀ b : Fin 250, let n := 4*(a.val*250+b.val)+3; drops n 220 n = true := by decide +kernel
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_contra! small
    have ne : x ≠ 1 := avoid 0
    have down : ∃ t, citer t x < x := by
      by_cases h : x%2=0
      · exact ⟨1,by simp [citer,collatz,h];omega⟩
      by_cases h1 : x%4=1
      · have a : (3*x+1)%2=0 := by omega
        have b : (3*x+1)/2%2=0 := by omega
        exact ⟨3,by simp [citer,collatz,h,a,b];omega⟩
      have v := test ⟨x/1000,by omega⟩ ⟨x/4%250,by omega⟩
      change drops (4*(x/1000*250+x/4%250)+3) 220 (4*(x/1000*250+x/4%250)+3) = true at v
      rw [show 4*(x/1000*250+x/4%250)+3=x by omega] at v
      exact drops_sound _ _ _ v
    obtain ⟨t,lt⟩ := down
    have u := ih _ lt (CycleMinimal.citer_pos x pos t) (fun i => by rw [citer_add];exact avoid _)
    omega
#print axioms avoid100000

/-- 25 块至多比基准多一次，26 块至少多一次。 -/
theorem reset_band_25 {x o y : ℕ} (w : Walk x o (25*38) y) (pos : 0 < x)
    (avoid : ∀ t, citer t x ≠ 1) : resets (o+25*38) x ≤ 276 := by
  have high : ∀ t ≤ 2*o+25*38, 67000 ≤ citer t x := by
    intro t _
    exact (show 67000 ≤ 100000 by decide).trans (avoid100000 (CycleMinimal.citer_pos _ pos t) (fun i => by rw [citer_add];exact avoid _))
  have u := reset_window_bound w (by decide : 0 < 67000) high
  have d : 0 < log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have eq : resetRate*(log 3-log 2) = 2*(log 3-log 2)-log 2 := by unfold resetRate;field_simp
  have g := log_le_sub_one_of_pos (show (0:ℝ)<3^1624/2^2574 by positivity)
  rw [log_div (by positivity) (by positivity),log_pow,log_pow] at g
  by_contra! many
  have v := mul_le_mul_of_nonneg_right (show (277:ℝ) ≤ resets (o+25*38) x by exact_mod_cast many) d.le
  have r : (3:ℝ)^1624/2^2574 < 9857/10000 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (by decide +kernel : (3:ℕ)^1624*10000 < 9857*2^2574)
  push_cast at g
  norm_num at u v
  have l := g.trans_lt (sub_lt_sub_right r 1)
  linarith only [u,v,l,eq]
#print axioms reset_band_25

private theorem base38 (k : ℕ) : 11*k ≤ ⌊resetRate*((k*38:ℕ):ℝ)⌋₊ := by
  have h := (Nat.floor_le (show 0 ≤ resetRate*38 by have := rate_pos;positivity))
  rw [floor38] at h
  apply Nat.le_floor
  push_cast at *
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) k)]

theorem short_band {x o y k : ℕ} (w : Walk x o (k*38) y) (pos : 0 < x)
    (avoid : ∀ t, citer t x ≠ 1) (hk : k ≤ 25) :
    11*k ≤ resets (o+k*38) x ∧ resets (o+k*38) x ≤ 11*k+1 := by
  refine ⟨(base38 k).trans (reset_floor w pos),?_⟩
  obtain ⟨b,z,q⟩ := blocks ((25-k)*38) y
  have py : 0 < y := w.standard.1 ▸ CycleMinimal.citer_pos _ pos _
  have u := (base38 _).trans (reset_floor q py)
  have h := chain_walk w q
  have e := resets_add w q pos
  rw [show k*38+(25-k)*38=25*38 by omega] at h e
  have := reset_band_25 h pos avoid
  omega
#print axioms short_band

private theorem rate26 : (11:ℝ)*26+1 < resetRate*(26*38) := by
  have d : 0 < log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have v := log_lt_log (by positivity) (show (2:ℝ)^2677 < 3^1689 by exact_mod_cast (by decide +kernel : (2:ℕ)^2677 < 3^1689))
  rw [log_pow,log_pow] at v
  push_cast at v
  unfold resetRate;field_simp;linarith only [v]

/-- 不命中 1 时，相邻两块只能是 (11,11)、(11,12)、(12,11)。 -/
theorem isolated_twelve {x a z b y : ℕ} (p : Walk x a 38 z) (q : Walk z b 38 y)
    (pos : 0 < x) (avoid : ∀ t, citer t x ≠ 1) :
    11 ≤ resets (a+38) x ∧ 11 ≤ resets (b+38) z ∧
    resets (a+38) x + resets (b+38) z ≤ 23 := by
  have pz : 0 < z := p.standard.1 ▸ CycleMinimal.citer_pos _ pos _
  have h : ⌊resetRate*(38:ℕ)⌋₊ = 11 := by simpa using floor38
  refine ⟨h ▸ reset_floor p pos,h ▸ reset_floor q pz,?_⟩
  have v := chain_walk p q
  have u := short_band (k:=2) v pos avoid (by decide)
  rw [← resets_add p q pos]
  exact u.2
#print axioms isolated_twelve

/-- 每 26 个 38 折半块中至少一次出现 12；此下限仅用整数幂比较。 -/
theorem forced_twelve {x : ℕ} (pos : 0 < x) (avoid : ∀ t, citer t x ≠ 1) :
    ∃ j < 26, ∃ a z b y, Walk x a (j*38) z ∧ Walk z b 38 y ∧ resets (b+38) z = 12 := by
  by_contra! bad
  have aux (k : ℕ) (le : k ≤ 26) : ∃ a z, Walk x a (k*38) z ∧ resets (a+k*38) x = k*11 := by
    induction k with
    | zero => exact ⟨0,x,by simpa using Walk.done x,rfl⟩
    | succ k ih =>
      obtain ⟨a,z,p,e⟩ := ih (by omega)
      obtain ⟨b,y,q⟩ := blocks 38 z
      obtain ⟨c,u,r⟩ := blocks 38 y
      have pz := CycleMinimal.citer_pos x pos (2*a+k*38)
      rw [p.standard.1] at pz
      have no (t : ℕ) : citer t z ≠ 1 := by rw [← p.standard.1,citer_add];exact avoid _
      have f := isolated_twelve q r pz no
      have g := bad k le a z b y p q
      rw [Nat.succ_mul]
      exact ⟨_,_,chain_walk p q,by rw [resets_add p q pos];omega⟩
  obtain ⟨a,z,p,e⟩ := aux 26 le_rfl
  have u := strict_lower p pos
  rw [e] at u
  push_cast at u
  linarith only [u,rate26]
#print axioms forced_twelve

/-- 两个 12 块之间若全是 11 块，则中间恰有 24 或 25 块。 -/
theorem twelve_spacing {x a z b y c u k : ℕ} (p : Walk x a 38 z)
    (q : Walk z b (k*38) y) (r : Walk y c 38 u)
    (pos : 0 < x) (avoid : ∀ t, citer t x ≠ 1)
    (left : resets (a+38) x = 12) (mid : resets (b+k*38) z = 11*k)
    (right : resets (c+38) y = 12) : k=24 ∨ k=25 := by
  have pz : 0 < z := p.standard.1 ▸ CycleMinimal.citer_pos _ pos _
  have lo : 24 ≤ k := by
    by_contra! small
    have h := chain_walk (chain_walk p q) r
    have e := resets_add (chain_walk p q) r pos
    rw [resets_add p q pos,left,mid,right] at e
    rw [show 38+k*38+38=(k+2)*38 by omega] at e h
    have u := short_band h pos avoid (by omega)
    omega
  have u₁ := strict_lower q pz
  rw [mid] at u₁
  push_cast at u₁
  have rate := rate26
  by_cases hi : 26 ≤ k
  · have j : (26:ℝ) ≤ k := by exact_mod_cast hi
    nlinarith only [u₁,j,mul_lt_mul_of_pos_right rate (show (0:ℝ)<k by linarith)]
  omega
#print axioms twelve_spacing

/-- 任一 12 块之后，下一次 12 在 25 或 26 块后，中间段只取基准。 -/
theorem twelve_return {x a z : ℕ} (p : Walk x a 38 z) (pos : 0 < x)
    (avoid : ∀ t, citer t x ≠ 1) (left : resets (a+38) x = 12) :
    ∃ k b y c u, (k=24 ∨ k=25) ∧ Walk z b (k*38) y ∧ Walk y c 38 u ∧
      resets (b+k*38) z = 11*k ∧ resets (c+38) y = 12 := by
  have pz : 0 < z := p.standard.1 ▸ CycleMinimal.citer_pos _ pos _
  have no (t : ℕ) : citer t z ≠ 1 := by rw [← p.standard.1,citer_add];exact avoid _
  obtain ⟨b,y,q⟩ := blocks (24*38) z
  obtain ⟨c,u,r⟩ := blocks 38 y
  have h := chain_walk p q
  have m := reset_band_25 h pos avoid
  have e := resets_add p q pos
  have v := short_band q pz no (by decide)
  change resets (a+b+(38+24*38)) x ≤ 276 at m
  have mid : resets (b+24*38) z = 11*24 := by omega
  by_cases one : resets (c+38) y = 12
  · exact ⟨24,b,y,c,u,Or.inl rfl,q,r,mid,one⟩
  obtain ⟨d,t,s⟩ := blocks 38 u
  have py : 0 < y := q.standard.1 ▸ CycleMinimal.citer_pos _ pz _
  have ny (i : ℕ) : citer i y ≠ 1 := by rw [← q.standard.1,citer_add];exact no _
  have f := isolated_twelve r s py ny
  have q' := chain_walk q r
  have g := resets_add q r pz
  have j := resets_add q' s pz
  have l := strict_lower (chain_walk q' s) pz
  have big : (287:ℝ) < resetRate*(((24*38+38+38:ℕ):ℝ)) := by norm_num;linarith only [rate26]
  have hi : 287 ≤ resets (b+c+d+(24*38+38+38)) z := by
    have vv := big.trans l
    have hh : 287 < resets (b+c+d+(24*38+38+38)) z + 1 := by exact_mod_cast vv
    omega
  exact ⟨25,b+c,u,d,t,Or.inr rfl,q',s,by rw [show 25*38=24*38+38 by decide,g];omega,by omega⟩
#print axioms twelve_return

/-- 同一起点的所有短前缀同时达到约瑟夫重置下界。 -/
def FloorRun (x N : ℕ) : Prop := ∀ s ≤ N, ∀ o y, Walk x o s y →
    resets (o+s) x = ⌊resetRate*s⌋₊

private theorem longer_record (N : ℕ) : ∃ b > N, ∀ s ≤ N,
    resetRate*s-⌊resetRate*s⌋₊ < resetRate*b-⌊resetRate*b⌋₊ := by
  let f (s : ℕ) := resetRate*s-⌊resetRate*s⌋₊
  have pos := rate_pos
  obtain ⟨j,hj,maxj⟩ := exists_max_image (range (N+2)) f (by exact ⟨1,mem_range.mpr (by omega)⟩)
  have lt : f j < 1 := by unfold f;linarith [Nat.lt_floor_add_one (resetRate*j)]
  obtain ⟨b,a,h,g⟩ := tiny reset_irrational (sub_pos.mpr lt)
  have v : (⌊resetRate*b⌋₊:ℤ) < a := by
    have u := Nat.floor_le (show 0 ≤ resetRate*b by positivity)
    exact_mod_cast (show (⌊resetRate*b⌋₊:ℝ) < a by linarith)
  have better : f j < f b := by
    have w : (⌊resetRate*b⌋₊:ℝ)+1 ≤ a := by exact_mod_cast (show (⌊resetRate*b⌋₊:ℤ)+1 ≤ a by omega)
    unfold f at *
    linarith only [w,g]
  exact ⟨b,by by_contra! small;exact better.not_ge (maxj _ (mem_range.mpr (by omega))),fun s hs => (maxj s (mem_range.mpr (by omega))).trans_lt better⟩

private theorem run_of_record {x N a b z : ℕ} (pos : 0 < x) (lt : N < b)
    (recb : ∀ s ≤ N, resetRate*s-⌊resetRate*s⌋₊ < resetRate*b-⌊resetRate*b⌋₊)
    (q : Walk x a b z) (eq : resets (a+b) x = ⌊resetRate*b⌋₊) : FloorRun x N := by
  intro s le o y p
  have h := prefix_excess p q pos (le.trans_lt lt)
  rw [eq] at h
  have v : (resets (o+s) x:ℝ) < ⌊resetRate*s⌋₊ + (1:ℝ) := by linarith only [h,recb s le]
  norm_cast at v
  exact le_antisymm (by omega) (reset_floor p pos)

/-- 每条无界轨道都实现任意长的同相最小前缀；反之亦然。 -/
theorem unbounded_iff_runs {x : ℕ} (pos : 0 < x) :
    (¬ ∃ C, ∀ t, citer t x ≤ C) ↔ ∀ N, ∃ i, FloorRun (citer i x) N := by
  rw [unbounded_iff_minima pos]
  constructor
  · intro all N
    obtain ⟨b,lt,recb⟩ := longer_record N
    obtain ⟨i,a,z,q,e⟩ := all b
    exact ⟨i,run_of_record (CycleMinimal.citer_pos _ pos _) lt recb q e⟩
  intro all s
  obtain ⟨i,u⟩ := all s
  obtain ⟨o,y,w⟩ := blocks s (citer i x)
  exact ⟨i,o,y,w,u s le_rfl o y w⟩
#print axioms unbounded_iff_runs

/-- 任何正整数的纯折半前史都能实现任意长的相同前缀。 -/
theorem dyadic_runs (N x L : ℕ) (pos : 0 < x) : ∃ k ≥ L, N < k ∧ FloorRun (2^k*x) N := by
  obtain ⟨b,lt,recb⟩ := longer_record N
  obtain ⟨j,hj,e⟩ := floor_attained b x L pos
  refine ⟨b+j,by omega,by omega,?_⟩
  rw [pow_add,mul_assoc]
  exact run_of_record (by positivity) lt recb (dyadic_walk b _) (by simpa using e)
#print axioms dyadic_runs

private theorem phase_run_one {x o s y B : ℕ} (w : Walk x o s y) (sp : 0 < s)
    (large : 5*3^(2*s)*2^s*(B+1) ≤ x) (front : 3*x ≤ D 3 (dfind 3 (2*x))+B) :
    resets (o+s) x = ⌊resetRate*s⌋₊ := by
  have pos : 0 < x := lt_of_lt_of_le (by positivity) large
  have py : 0 < y := w.standard.1 ▸ CycleMinimal.citer_pos _ pos _
  have d : 0 < log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have r : resetRate < 1 := by
    have h := log_lt_log (by positivity) (show (3:ℝ) < 2^2 by norm_num)
    rw [log_pow] at h
    push_cast at h
    unfold resetRate
    have z : 1 < log 2/(log 3-log 2) := (lt_div_iff₀ d).mpr (by linarith)
    linarith
  let m := ⌊resetRate*s⌋₊
  have p := rate_pos
  have ms : m < s := by
    exact_mod_cast (Nat.floor_le (show 0 ≤ resetRate*s by positivity)).trans_lt (mul_lt_of_lt_one_left (by positivity) r)
  let h := 2*s-m-1
  have e : (h:ℝ)+m+1=2*s := by exact_mod_cast (show h+m+1=2*s by unfold h;omega)
  have eq : resetRate*(log 3-log 2) = 2*(log 3-log 2)-log 2 := by unfold resetRate;field_simp
  have g := mul_pos (sub_pos.mpr (Nat.lt_floor_add_one (resetRate*s))) d
  have gap : 3^h < 2^(s+h) := by
    suffices (3:ℝ)^h < 2^(s+h) by exact_mod_cast this
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,log_pow,Nat.cast_add]
    change 0 < ((m:ℝ)+1-resetRate*s)*(log 3-log 2) at g
    linarith only [g,congrArg (fun z : ℝ => z*s) eq,congrArg (fun z : ℝ => z*(log 3-log 2)) e]
  apply le_antisymm _ (reset_floor w pos)
  by_contra! bad
  let i := dfind 3 (2*x)
  let j := dfind 3 (2*y)
  have bal := index_balance w pos
  have le : i+o ≤ j+h := by unfold i j h m;omega
  let k := j+h-o
  have ix : k+o=j+h := by unfold k;omega
  have mono : D 3 i ≤ D 3 k := by
    have u := D_mono_iter 3 (by decide) i (k-i)
    rw [Nat.add_sub_of_le (by omega : i ≤ k)] at u
    exact u
  have b : D 3 j ≤ 3*y := D_dfind_le_qmul 3 _ (by decide) py
  have a := (move_phase w ix).1
  have xy : x ≤ 2^s*y := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^o)
    rw [← mul_assoc,← pow_add]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤3) o)).trans (walk_bounds w).1
  have f : 3*x ≤ D 3 k+B := front.trans (Nat.add_le_add_right mono _)
  have l : 5*3^h*2^s*(B+1) ≤ x := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<3) (by unfold h;omega : h≤2*s))))).trans large
  have v : 2^s ≤ x := by exact (Nat.le_mul_of_pos_left _ (by positivity : 0<5*3^h)).trans ((Nat.le_mul_of_pos_right _ (by positivity : 0<B+1)).trans l)
  have u := Nat.mul_le_mul_right y (Nat.mul_le_mul_right (D 3 k) (Nat.succ_le_of_lt gap))
  have t := Nat.mul_le_mul_right (x+2^s) (Nat.mul_le_mul_left (3^h) (Nat.add_le_add_right b 1))
  have z := Nat.mul_le_mul_right y (Nat.mul_le_mul_left (3^h+1) f)
  have r₁ := Nat.mul_le_mul_left (3^h) xy
  have r₂ := Nat.mul_le_mul_left (3^h) v
  have r₃ := Nat.mul_le_mul_right y l
  have r₄ := Nat.mul_le_mul_right y (Nat.mul_le_mul_right (B+1) (Nat.le_mul_of_pos_right (3^h) (by positivity : 0<2^s)))
  have r₅ := Nat.mul_le_mul_right (B*y) (show 1 ≤ 3^h from Nat.one_le_pow _ _ (by decide))
  nlinarith only [a,u,t,z,r₁,r₂,r₃,r₄,r₅,Nat.mul_pos pos py]

/-- 预定中心余数后，整段相邻整数共用约瑟夫指标和最小重置记录。 -/
theorem run_band (N M r L H : ℕ) (mp : 0 < M) (small : r < M) :
    ∃ x ≥ L, H < x ∧ x%M = r ∧ ∀ z, x ≤ z+H → z ≤ x+H →
      dfind 3 (2*z) = dfind 3 (2*x) ∧ FloorRun z N := by
  let B := 6*M+6*H+3
  let A := 5*3^(2*N)*2^N*(B+1)
  let i := 1000*(M+L+A+H+10)
  let d := D 3 (i+1)
  let t := (d+2)/3+H
  let x := M*(t/M+1)+r
  have u : 1000*(M+L+A+H+10)+2 ≤ d := D_ge_succ 3 (by decide) (i+1)
  have v := Nat.mod_add_div t M
  have rem := Nat.mod_lt t mp
  have bounds : t ≤ x ∧ x ≤ t+2*M := by unfold x; rw [mul_add,mul_one];omega
  have e : d = (3*D 3 i+1)/2 := rfl
  have bx : L ≤ x ∧ H < x ∧ D 3 i ≤ 2*x ∧ 2*x < d := by unfold t at bounds;omega
  refine ⟨x,bx.1,bx.2.1,?_,?_⟩
  · unfold x;rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
  intro z lo hi
  have b : 3*z ≤ d+B ∧ D 3 i ≤ 2*z ∧ 2*z < d ∧ A ≤ z := by
    unfold t at bounds;unfold B;omega
  have ix := next_index z i b.2.1 b.2.2.1
  refine ⟨ix.trans (next_index x i bx.2.2.1 bx.2.2.2).symm,?_⟩
  · intro s hs o y w
    by_cases sp : 0 < s
    · apply phase_run_one (B:=B) w sp
      · apply le_trans _ b.2.2.2
        unfold A
        gcongr
      · rw [ix];exact b.1
    have hz : s = 0 := by omega
    subst s
    rw [zero_resets w];simp
#print axioms run_band

/-- 固定任意同余类和长度，存在任意大的起点，同步实现全部最小前缀。 -/
theorem run_residue (N M r L : ℕ) (mp : 0 < M) (small : r < M) :
    ∃ x ≥ L, 0 < x ∧ FloorRun x N ∧ x%M = r := by
  obtain ⟨x,h,p,e,f⟩ := run_band N M r L 0 mp small
  exact ⟨x,h,p,(f x (by omega) (by omega)).2,e⟩
#print axioms run_residue

/-- 有限重置前缀无法判别方向：相同的每一项计数，既容许纯下降又容许持续高于起点。 -/
theorem opposite_runs (N L : ℕ) :
    ∃ x ≥ L, ∃ y ≥ L, 0 < x ∧ 0 < y ∧ FloorRun x N ∧ FloorRun y N ∧
      (∀ s ≤ N, ∃ u v, Walk x 0 s u ∧ Walk y (2*s) s v ∧
        resets s x = resets (2*s+s) y ∧ (0 < s → u < x ∧ y < v)) ∧
      (∃ t, citer t x = 1) ∧ ∀ t, 0 < t → t ≤ 5*N → y < citer t y := by
  obtain ⟨k,hk,gt,rx⟩ := dyadic_runs N 1 L (by decide)
  let M := 8^(N+1)
  have large : 8 ≤ M := Nat.pow_le_pow_right (by decide : 0<8) (by omega : 1 ≤ N+1)
  obtain ⟨y,hy,yp,ry,mod⟩ := run_residue N M (M-5) L (by omega) (by omega)
  have d : M ∣ y+5 := by
    refine ⟨y/M+1,?_⟩
    rw [mul_add,mul_one]
    have := Nat.mod_add_div y M
    omega
  have rise := tall_prefix (k:=N+1) d
  have xl : L ≤ 2^k*1 := by rw [mul_one];exact hk.trans (Nat.lt_two_pow_self).le
  refine ⟨_,xl,y,hy,by positivity,yp,rx,ry,?_,⟨k,strip k 1⟩,fun t ht le => rise t ht (by omega)⟩
  intro s hs
  let u := 2^(k-s)*1
  have e : 2^k*1 = 2^s*u := by unfold u;rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega : s≤k)]
  have p : Walk (2^k*1) 0 s u := e.symm ▸ dyadic_walk s u
  obtain ⟨v,q,_⟩ := ladder (k:=s) (dvd_trans (pow_dvd_pow 8 (by omega : s ≤ N+1)) d)
  refine ⟨u,v,p,q,by simpa only [zero_add] using (rx s hs 0 u p).trans (ry s hs _ _ q).symm,?_⟩
  intro h
  constructor
  · rw [e];exact lt_mul_of_one_lt_left (by unfold u;positivity) (one_lt_pow₀ (by decide) h.ne')
  · rw [← q.standard.1];exact rise _ (by omega) (by omega)
#print axioms opposite_runs

/-- 任意真实有限奇偶字与最小重置前缀可同时实现。 -/
theorem run_pattern (N p z L : ℕ) : ∃ x ≥ L, 0 < x ∧ FloorRun x N ∧ pattern p z = pattern p x := by
  let m := 2^bits p z
  have mp : 0 < m := by unfold m;positivity
  obtain ⟨x,h,pos,r,e⟩ := run_residue N m (z%m) L mp (Nat.mod_lt _ mp)
  exact ⟨x,h,pos,r,(pattern_iff_bits p z x).mpr e.symm⟩
#print axioms run_pattern

private theorem shift_margin {x o s y : ℕ} (w : Walk x o s y) (sp : 0 < s) :
    3^o*(3*x+1) < 2^(o+s)*(3*y+1) := by
  induction w with
  | done => omega
  | @odd x o s y odd _ ih =>
    rw [show o+1+s=o+s+1 by omega,pow_succ,pow_succ]
    have h := Nat.mul_le_mul_left (3^o) (show 3*(3*x+1) ≤ 2*(3*((3*x+1)/2)+1) by omega)
    nlinarith only [h,ih sp]
  | @even x o s y even q _ =>
    rw [← add_assoc,pow_succ]
    have h := Nat.mul_lt_mul_of_pos_left (show 3*x+1 < 2*(3*(x/2)+1) by omega) (by positivity : 0 < 3^o)
    nlinarith only [h,shifted_lower q]

private theorem margin_cost {x o s y a b z : ℕ} (p : Walk x o s y) (q : Walk y a b z)
    (pos : 0 < x) :
    log (2^(o+s)*(3*(y:ℝ)+1)) - log (3^o*(3*(x:ℝ)+1)) <
      ((resets (o+a+(s+b)) x:ℝ)+1-resetRate*(s+b:ℕ))*(log 3-log 2) := by
  have w := chain_walk p q
  have pz : 0 < z := w.standard.1 ▸ CycleMinimal.citer_pos _ pos _
  have bal : (dfind 3 (2*z):ℝ) + 2*(s+b:ℕ) = dfind 3 (2*x) + ((o+a:ℕ):ℝ) + resets (o+a+(s+b)) x := by
    exact_mod_cast index_balance w pos
  have e := congrArg (fun u : ℝ => u*(log 3-log 2)) bal
  have d : 0 < log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have eq : resetRate*(log 3-log 2) = 2*(log 3-log 2)-log 2 := by unfold resetRate;field_simp
  have f := shift_pair z x pz pos
  have m := log_le_log (by positivity) (show (3:ℝ)^a*(3*y+1) ≤ 2^(a+b)*(3*z+1) by exact_mod_cast shifted_lower q)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow,log_pow] at m ⊢
  push_cast at m e ⊢
  linarith only [m,e,f,congrArg (fun u : ℝ => u*(s+b)) eq]

/-- 固定正整数不可能永远维持最小前缀，一旦某个前缀超标，所有更长的同步要求都失效。 -/
theorem run_breaks {x : ℕ} (pos : 0 < x) : ∃ s, ∀ N ≥ s, ¬ FloorRun x N := by
  obtain ⟨o,y,p⟩ := blocks 1 x
  let E := log (2^(o+1)*(3*(y:ℝ)+1)) - log (3^o*(3*(x:ℝ)+1))
  have ep : 0 < E := sub_pos.mpr (log_lt_log (by positivity) (by exact_mod_cast shift_margin p (by decide)))
  have d : 0 < log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  obtain ⟨s,a,h,g⟩ := tiny reset_irrational (lt_min (div_pos ep d) zero_lt_one)
  have sp : 1 ≤ s := by
    by_contra! bad
    have : s = 0 := by omega
    subst s
    have l := (lt_min_iff.mp g).2
    simp only [Nat.cast_zero,zero_mul,sub_zero] at h l
    norm_cast at h l
    omega
  refine ⟨s,?_⟩
  intro N hn run
  obtain ⟨b,z,q⟩ := blocks (s-1) y
  have t := margin_cost p q pos
  have w := chain_walk p q
  rw [Nat.add_sub_of_le sp] at t w
  rw [run s hn _ _ w] at t
  have hp := rate_pos
  have v : (⌊resetRate*s⌋₊:ℤ) < a := by
    have u := Nat.floor_le (show 0 ≤ resetRate*s by positivity)
    exact_mod_cast (show (⌊resetRate*s⌋₊:ℝ) < a by linarith)
  have j : (⌊resetRate*s⌋₊:ℝ)+1 ≤ a := by exact_mod_cast (show (⌊resetRate*s⌋₊:ℤ)+1 ≤ a by omega)
  have u := (lt_div_iff₀ d).mp (lt_min_iff.mp g).1
  unfold E at u
  linarith only [t,u,mul_le_mul_of_nonneg_right j d.le]
#print axioms run_breaks

/-- 无界轨道需要在任意晚的尾部重新开始，不能固定某个起点。 -/
theorem moving_runs {x : ℕ} (pos : 0 < x) :
    (¬ ∃ C, ∀ t, citer t x ≤ C) ↔
    ∀ N L, ∃ i ≥ L, L < citer i x ∧ FloorRun (citer i x) N := by
  constructor
  · intro h N L
    have inj : Function.Injective fun t => citer t x := by
      by_contra ne
      exact h (PeriodBridge.bounded_of_repeat ne)
    have lim := inj.tendsto_cofinite
    rw [Nat.cofinite_eq_atTop] at lim
    obtain ⟨M,high⟩ := eventually_atTop.mp (tendsto_atTop.mp lim (L+1))
    have u : ¬ ∃ C, ∀ t, citer t (citer (M+L) x) ≤ C := by
      rintro ⟨C,cap⟩
      obtain ⟨K,hK⟩ := eventually_atTop.mp (tendsto_atTop.mp lim (C+1))
      have v := cap K
      rw [citer_add] at v
      exact (hK (K+(M+L)) (by omega)).not_gt (Nat.lt_succ_of_le v)
    obtain ⟨i,r⟩ := (unbounded_iff_runs (CycleMinimal.citer_pos _ pos _)).mp u N
    rw [citer_add] at r
    exact ⟨i+(M+L),by omega,high _ (by omega),r⟩
  intro h
  apply (unbounded_iff_runs pos).mpr
  intro N
  obtain ⟨i,_,_,r⟩ := h N 0
  exact ⟨i,r⟩
#print axioms moving_runs

/-- 将无界分支精确化为逐点中断能否升级成同轨道一致中断。 -/
theorem collatz_iff_uniform_break :
    (∀ x : ℕ, 0 < x → ∃ t, citer t x = 1) ↔
    (∀ m d : ℕ, 0 < m → 0 < d → citer d m = m → ∃ k, citer k m = 1) ∧
    (∀ x : ℕ, 0 < x → ∃ N, ∀ i, ¬ FloorRun (citer i x) N) := by
  have iffB (x : ℕ) (pos : 0 < x) :
      (∃ C, ∀ t, citer t x ≤ C) ↔ ∃ N, ∀ i, ¬ FloorRun (citer i x) N := by
    rw [← not_iff_not,unbounded_iff_runs pos]
    push Not
    rfl
  constructor
  · intro all
    refine ⟨fun m _ p _ _ => all m p,?_⟩
    intro x p
    apply (iffB x p).mp
    obtain ⟨i,h⟩ := all x p
    apply PeriodBridge.bounded_of_repeat
    intro inj
    have e : citer (i+3) x = citer i x := by rw [Nat.add_comm,← citer_add,h];decide
    exact (by omega : i+3 ≠ i) (inj e)
  rintro ⟨cycles,uniform⟩ x p
  obtain ⟨C,h⟩ := (iffB x p).mpr (uniform x p)
  obtain ⟨i,d,hd,back⟩ := CollatzBoundedOrbit.bounded_orbit_has_cycle x C h
  obtain ⟨k,hit⟩ := cycles _ d (CycleMinimal.citer_pos x p i) hd back
  exact ⟨k+i,by rw [← citer_add,hit]⟩
#print axioms collatz_iff_uniform_break

/-! ## 尾部重置字的相位与精确复杂度 -/

/-- 一条轨道上各前缀的重置偏差。 -/
def resetOffsets (x : ℕ) : Set ℝ :=
  {v | ∃ o s y, Walk x o s y ∧ v = (resets (o+s) x:ℝ)-resetRate*s}

noncomputable def resetPhase (x : ℕ) := sSup (resetOffsets x)

private theorem offsets_zero (x : ℕ) : 0 ∈ resetOffsets x := by
  exact ⟨0,0,x,.done x,by simp [resets]⟩

private theorem offsets_bdd {x : ℕ} (pos : 0 < x) (inj : Function.Injective fun t => citer t x) :
    BddAbove (resetOffsets x) := by
  refine ⟨(221*2^181+log 3)/(log 3-log 2),?_⟩
  rintro _ ⟨o,s,y,w,rfl⟩
  exact (le_abs_self _).trans (discrepancy w pos inj)

private theorem same_count {x o s y a z : ℕ} (p : Walk x o s y) (q : Walk x a s z) :
    resets (o+s) x = resets (a+s) x := by
  induction p generalizing a with
  | done => exact (zero_resets q).symm
  | @odd x o s y h w ih =>
    cases q with
    | done => exact zero_resets (.odd h w)
    | even => omega
    | @odd _ a b _ _ v =>
      rw [show o+1+s=o+s+1 by omega,show a+1+s=a+s+1 by omega,resets,resets,ite_eq_right (by omega),ite_eq_right (by omega)]
      exact ih v
  | @even x o s y h _ ih =>
    cases q with
    | odd => omega
    | @even _ a b _ _ v =>
      rw [← add_assoc,← add_assoc a,resets,resets,ite_eq_left h,ite_eq_left h,ih v]

private theorem offset_after {x o s y a b z : ℕ} (p : Walk x o s y) (q : Walk x a b z)
    (pos : 0 < x) (le : s ≤ b) :
    (resets (a+b) x:ℝ)-resetRate*b-((resets (o+s) x:ℝ)-resetRate*s) ∈ resetOffsets y := by
  obtain ⟨d,u,w⟩ := blocks (b-s) y
  have v := chain_walk p w
  have e := resets_add p w pos
  rw [Nat.add_sub_of_le le] at e v
  have h := same_count q v
  refine ⟨d,b-s,u,w,?_⟩
  rw [h,e,Nat.cast_add,Nat.cast_sub le]
  ring

private theorem inj_walk {x o s y : ℕ} (p : Walk x o s y)
    (inj : Function.Injective fun t => citer t x) : Function.Injective fun t => citer t y := by
  intro i j h
  change citer i y = citer j y at h
  rw [← p.standard.1,citer_add,citer_add] at h
  exact Nat.add_right_cancel (inj h)

private theorem phase_above {x o s y : ℕ} (p : Walk x o s y) (pos : 0 < x)
    (inj : Function.Injective fun t => citer t x) :
    (resets (o+s) x:ℝ)-resetRate*s < resetPhase x := by
  have py : 0 < y := p.standard.1 ▸ CycleMinimal.citer_pos _ pos _
  obtain ⟨n,h⟩ := run_breaks py
  have bad := h n le_rfl
  unfold FloorRun at bad
  push Not at bad
  obtain ⟨b,_,a,z,q,ne⟩ := bad
  have lo := lt_of_le_of_ne (reset_floor q py) (Ne.symm ne)
  have hp := rate_pos
  have e := (Nat.floor_lt (by positivity : 0 ≤ resetRate*b)).mp lo
  refine lt_of_lt_of_le ?_ (le_csSup (offsets_bdd pos inj) (show (resets (o+a+(s+b)) x:ℝ)-resetRate*(s+b:ℕ) ∈ resetOffsets x from ⟨_,_,_,chain_walk p q,rfl⟩))
  rw [resets_add p q pos]
  push_cast
  linarith

private theorem phase_nonneg {x : ℕ} (pos : 0 < x) (inj : Function.Injective fun t => citer t x) :
    0 < resetPhase x := by simpa [resets] using phase_above (.done x) pos inj

private theorem offset_cofinal {x : ℕ} (pos : 0 < x) (inj : Function.Injective fun t => citer t x)
    (n : ℕ) {u : ℝ} (lt : u < resetPhase x) :
    ∃ a b z, n ≤ b ∧ Walk x a b z ∧ u < (resets (a+b) x:ℝ)-resetRate*b := by
  choose o y w using (fun s => blocks s x)
  obtain ⟨j,_,best⟩ := exists_max_image (range (n+1)) (fun s => (resets (o s+s) x:ℝ)-resetRate*s)
    (by exact ⟨0,mem_range.mpr (by omega)⟩)
  obtain ⟨v,⟨a,b,z,q,rfl⟩,hi⟩ := exists_lt_of_lt_csSup (s:=resetOffsets x) ⟨0,offsets_zero x⟩
    (max_lt lt (phase_above (w j) pos inj))
  refine ⟨a,b,z,?_,q,(max_lt_iff.mp hi).1⟩
  by_contra! small
  rw [same_count q (w b)] at hi
  exact (max_lt_iff.mp hi).2.not_ge (best b (mem_range.mpr (by omega)))

/-- 无重复轨道的精确相位转移。这里只用计数，未作渐近近似。 -/
theorem phase_transport {x o s y : ℕ} (p : Walk x o s y) (pos : 0 < x)
    (inj : Function.Injective fun t => citer t x) :
    resetPhase y = resetPhase x + resetRate*s - resets (o+s) x := by
  have py : 0 < y := p.standard.1 ▸ CycleMinimal.citer_pos _ pos _
  have jy := inj_walk p inj
  apply le_antisymm
  · apply csSup_le (show (resetOffsets y).Nonempty from ⟨0,offsets_zero y⟩)
    rintro _ ⟨a,b,z,q,rfl⟩
    have e := phase_above (chain_walk p q) pos inj
    rw [resets_add p q pos] at e
    push_cast at e
    linarith
  by_contra! lt
  obtain ⟨a,b,z,le,q,g⟩ := offset_cofinal pos inj s
    (show resetPhase y + (resets (o+s) x:ℝ)-resetRate*s < resetPhase x by linarith)
  have h : _ ≤ resetPhase y := le_csSup (offsets_bdd py jy) (offset_after p q pos le)
  linarith
#print axioms phase_transport

/-- 对任意 ε>0，相位最终不超过 1+ε。 -/
theorem phase_tail {x : ℕ} (pos : 0 < x) (inj : Function.Injective fun t => citer t x)
    {ε : ℝ} (ep : 0 < ε) : ∃ N, ∀ t ≥ N, 0 < resetPhase (citer t x) ∧ resetPhase (citer t x) ≤ 1+ε := by
  obtain ⟨N,h⟩ := tail_error pos inj ep
  refine ⟨N,fun t ht => ⟨phase_nonneg (CycleMinimal.citer_pos _ pos _) ?_,?_⟩⟩
  · intro i j e
    change citer i (citer t x) = citer j (citer t x) at e
    rw [citer_add,citer_add] at e
    exact Nat.add_right_cancel (inj e)
  apply csSup_le (show (resetOffsets (citer t x)).Nonempty from ⟨0,offsets_zero _⟩)
  rintro _ ⟨o,s,y,w,rfl⟩
  exact (abs_lt.mp (h t ht o s y w)).2.le
#print axioms phase_tail

/-- 相位达到或超过 1 的位置称为例外。不同单独折半计数上的例外最终任意远离。 -/
theorem phase_separation {x : ℕ} (pos : 0 < x) (inj : Function.Injective fun t => citer t x)
    (K : ℕ) : ∃ N, ∀ i ≥ N, ∀ o s y, Walk (citer i x) o s y →
    1 ≤ resetPhase (citer i x) → 1 ≤ resetPhase y → 0 < s → K < s := by
  let f (s : ℕ) := resetRate*(s+1:ℕ)-⌊resetRate*(s+1:ℕ)⌋₊
  let g (s : ℕ) := min (f s) (1-f s)
  have gp (s : ℕ) : 0 < g s := by
    have hp := rate_pos
    unfold g f
    apply lt_min
    · apply sub_pos.mpr
      refine (Nat.floor_le (by positivity)).lt_of_ne ?_
      intro e
      apply reset_irrational.ne_rational (⌊resetRate*(s+1:ℕ)⌋₊:ℤ) ((s+1:ℕ):ℤ)
      rw [Int.cast_natCast,Int.cast_natCast,eq_div_iff (by positivity)]
      exact e.symm
    · linarith [Nat.lt_floor_add_one (resetRate*(s+1:ℕ))]
  obtain ⟨j,_,best⟩ := exists_min_image (range (K+1)) g (by exact ⟨0,mem_range.mpr (by omega)⟩)
  obtain ⟨N,h⟩ := phase_tail pos inj (half_pos (gp j))
  refine ⟨N,?_⟩
  intro i hi o s y w u v sp
  by_contra! le
  have hp := (h i hi).2
  have hy := (h (2*o+s+i) (by omega)).2
  rw [← citer_add,w.standard.1] at hy
  have jt : Function.Injective fun t => citer t (citer i x) := by
    intro a b e
    change citer a (citer i x) = citer b (citer i x) at e
    rw [citer_add,citer_add] at e
    exact Nat.add_right_cancel (inj e)
  have eq := phase_transport w (CycleMinimal.citer_pos _ pos _) jt
  have m := best (s-1) (mem_range.mpr (by omega))
  change g j ≤ min (f (s-1)) (1-f (s-1)) at m
  unfold f at m
  rw [Nat.sub_add_cancel sp] at m
  have a := (le_min_iff.mp m).1
  have b := (le_min_iff.mp m).2
  by_cases small : resets (o+s) (citer i x) ≤ ⌊resetRate*s⌋₊
  · have r : (resets (o+s) (citer i x):ℝ) ≤ ⌊resetRate*s⌋₊ := by exact_mod_cast small
    linarith only [r,a,u,hy,eq,gp j]
  have r : (⌊resetRate*s⌋₊:ℝ)+1 ≤ resets (o+s) (citer i x) := by exact_mod_cast Nat.lt_of_not_ge small
  linarith only [r,b,v,hp,eq,gp j]
#print axioms phase_separation

/-- 同一个截距控制全轨道的重置前缀。误差是 0 或少一次，例外彼此远离。 -/
theorem sparse_rotation {x : ℕ} (pos : 0 < x) (inj : Function.Injective fun t => citer t x) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ K : ℕ, ∃ N, ∀ o s y, Walk x o s y → N ≤ s →
    let F := fun k : ℕ => ⌊θ+resetRate*k⌋₊
    F s = resets (o+s) x ∨ (F s = resets (o+s) x+1 ∧
      ∀ a b z, Walk y a b z → 0 < b → b ≤ K → F (s+b) = resets (o+a+(s+b)) x) := by
  refine ⟨resetPhase x,phase_nonneg pos inj,?_⟩
  intro K
  obtain ⟨M,h⟩ := phase_tail pos inj (by norm_num : (0:ℝ)<1/2)
  obtain ⟨L,g⟩ := phase_separation pos inj K
  refine ⟨max M L,?_⟩
  intro o s y w late F
  have hp := rate_pos
  have p := h (2*o+s) (by omega)
  rw [w.standard.1] at p
  have e := phase_transport w pos inj
  have nz := phase_nonneg pos inj
  by_cases small : resetPhase y < 1
  · left
    apply (Nat.floor_eq_iff (by positivity)).mpr
    constructor <;> linarith only [e,p.1,small]
  right
  constructor
  · apply (Nat.floor_eq_iff (by positivity)).mpr
    push_cast
    constructor <;> linarith only [e,p.2,small]
  intro a b z q bp le
  have t := chain_walk w q
  have v := phase_transport t pos inj
  have zp := phase_nonneg (show 0 < z from t.standard.1 ▸ CycleMinimal.citer_pos _ pos _) (inj_walk t inj)
  have r := g (2*o+s) (by omega)
  rw [w.standard.1] at r
  have low : resetPhase z < 1 := by
    by_contra! big
    exact le.not_gt (r a b z q (le_of_not_gt small) big bp)
  apply (Nat.floor_eq_iff (by positivity)).mpr
  constructor <;> linarith only [v,zp,low]
#print axioms sparse_rotation

/-- 每个开子区间都在任意晚的折半位置被命中。 -/
theorem phase_dense {x : ℕ} (pos : 0 < x) (inj : Function.Injective fun t => citer t x)
    {u v : ℝ} (hu : 0 ≤ u) (lt : u < v) (hv : v ≤ 1) (N : ℕ) :
    ∃ o s y, N ≤ s ∧ Walk x o s y ∧ u < resetPhase y ∧ resetPhase y < v := by
  obtain ⟨b,m,g,f⟩ := tiny reset_irrational (half_pos (sub_pos.mpr lt))
  let d := (m:ℝ)-b*resetRate
  let k := ⌊(1-v)/d⌋₊+1
  have dp : 0 < d := g
  have small : d < (v-u)/2 := f
  have lo : 1-v < (k:ℝ)*d := (div_lt_iff₀ dp).mp (by unfold k;push_cast;exact Nat.lt_floor_add_one _)
  have hi : (k:ℝ)*d ≤ 1-v+d := by
    have t := (le_div_iff₀ dp).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hv) dp.le))
    unfold k;push_cast;linarith
  obtain ⟨o,s,y,le,p,h⟩ := offset_cofinal pos inj N
    (show resetPhase x-((k:ℝ)*d-(1-v)) < resetPhase x by linarith)
  have e := phase_transport p pos inj
  have py : 0 < y := p.standard.1 ▸ CycleMinimal.citer_pos _ pos _
  have jy := inj_walk p inj
  obtain ⟨a,z,q⟩ := blocks (k*b) y
  refine ⟨_,_,z,by exact le.trans (Nat.le_add_right s (k*b)),chain_walk p q,?_⟩
  have t := phase_transport q py jy
  have wp := phase_nonneg py jy
  have h₁ := phase_above q py jy
  have h₂ := strict_lower q py
  have id : (k:ℝ)*d = (k:ℝ)*m-resetRate*(k*b:ℕ) := by unfold d;push_cast;ring
  have a₁ : (resets (a+k*b) y:ℤ) < (k:ℤ)*m := by
    exact_mod_cast (show (resets (a+k*b) y:ℝ) < (k:ℝ)*m by linarith)
  have a₂ : (k:ℤ)*m < (resets (a+k*b) y:ℤ)+2 := by
    exact_mod_cast (show (k:ℝ)*m < (resets (a+k*b) y:ℝ)+2 by linarith)
  have j : (resets (a+k*b) y:ℝ)+1 = (k:ℝ)*m := by
    exact_mod_cast (show (resets (a+k*b) y:ℤ)+1 = (k:ℤ)*m by omega)
  constructor <;> linarith
#print axioms phase_dense

/-- 每种下取整旋转的有限前缀都在任意晚的真实窗口里出现。 -/
theorem rotation_factors {x : ℕ} (pos : 0 < x) (inj : Function.Injective fun t => citer t x)
    (N L : ℕ) {α : ℝ} (ha : 0 ≤ α) (hb : α < 1) :
    ∃ o s y, L ≤ s ∧ Walk x o s y ∧ ∀ b ≤ N, ∀ a z, Walk y a b z →
      resets (a+b) y = ⌊α+resetRate*b⌋₊ := by
  let f (b : ℕ) := α+resetRate*b-⌊α+resetRate*b⌋₊
  obtain ⟨j,_,best⟩ := exists_max_image (range (N+1)) f (by exact ⟨0,mem_range.mpr (by omega)⟩)
  have l : f j < 1 := by unfold f;linarith [Nat.lt_floor_add_one (α+resetRate*j)]
  let d := min (1-α) (1-f j)/3
  have dp : 0 < d := by unfold d;exact div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
  obtain ⟨M,t⟩ := phase_tail pos inj dp
  obtain ⟨o,s,y,le,p,u,v⟩ := phase_dense pos inj (show 0 ≤ α+d by linarith)
    (show α+d < α+2*d by linarith) (by unfold d;linarith [min_le_left (1-α) (1-f j)]) (max M L)
  refine ⟨o,s,y,by omega,p,?_⟩
  intro b h a z q
  have hp := rate_pos
  have py : 0 < y := p.standard.1 ▸ CycleMinimal.citer_pos _ pos _
  have eq := phase_transport q py (inj_walk p inj)
  have r := chain_walk p q
  have w := t (2*(o+a)+(s+b)) (by omega)
  rw [r.standard.1] at w
  have e := best b (mem_range.mpr (by omega))
  have gap : f b + 2*d < 1 := by unfold d;linarith [min_le_right (1-α) (1-f j)]
  unfold f at gap
  have lo : (⌊α+resetRate*b⌋₊:ℝ) < (resets (a+b) y:ℝ)+1 := by
    linarith only [eq,u,w.2,Nat.floor_le (by positivity : 0 ≤ α+resetRate*b)]
  have hi : (resets (a+b) y:ℝ) < (⌊α+resetRate*b⌋₊:ℝ)+1 := by linarith only [eq,v,w.1,gap]
  norm_cast at lo hi
  omega
#print axioms rotation_factors

private theorem late_upper {x : ℕ} (pos : 0 < x) (inj : Function.Injective fun t => citer t x)
    (N : ℕ) : ∃ M, ∀ i ≥ M, ∀ o s y, Walk (citer i x) o s y → s ≤ N →
      (resets (o+s) (citer i x):ℝ)-resetRate*s < 1 := by
  let f (s : ℕ) := 1+(⌊resetRate*s⌋₊:ℝ)-resetRate*s
  obtain ⟨j,_,best⟩ := exists_min_image (range (N+1)) f (by exact ⟨0,mem_range.mpr (by omega)⟩)
  have fp : 0 < f j := by unfold f;linarith [Nat.lt_floor_add_one (resetRate*j)]
  obtain ⟨M,h⟩ := tail_error pos inj fp
  refine ⟨M,?_⟩
  intro i hi o s y w le
  by_cases hz : s=0
  · subst s;rw [zero_resets w];norm_num
  have a := (abs_lt.mp (h i hi o s y w)).2
  have b := best s (mem_range.mpr (by omega))
  unfold f at a b
  have v : (resets (o+s) (citer i x):ℝ) < (⌊resetRate*s⌋₊:ℝ)+2 := by linarith
  norm_cast at v
  have l := rate_nonintegral (by omega : 0 < s)
  have q : (resets (o+s) (citer i x):ℝ) ≤ (⌊resetRate*s⌋₊:ℝ)+1 := by exact_mod_cast (by omega : resets (o+s) (citer i x) ≤ ⌊resetRate*s⌋₊+1)
  linarith

private theorem rotation_of_upper {x N M : ℕ} (pos : 0<x)
    (h : ∀ i ≥ M, ∀ o s y, Walk (citer i x) o s y → s≤N →
      (resets (o+s) (citer i x):ℝ)-resetRate*s < 1) :
    ∀ i ≥ M, ∃ α : ℝ, 0 ≤ α ∧ α < 1 ∧ ∀ s ≤ N, ∀ o y,
      Walk (citer i x) o s y → resets (o+s) (citer i x) = ⌊α+resetRate*s⌋₊ := by
  intro i hi
  let u := citer i x
  have pu := CycleMinimal.citer_pos x pos i
  choose a z w using (fun s => blocks s u)
  let f (s : ℕ) := (resets (a s+s) u:ℝ)-resetRate*s
  obtain ⟨j,hj,best⟩ := exists_max_image (range (N+1)) f (by exact ⟨0,mem_range.mpr (by omega)⟩)
  have jn := Nat.le_of_lt_succ (mem_range.mp hj)
  have nz : 0 ≤ f j := by
    have k := best 0 (mem_range.mpr (by omega))
    unfold f at k
    rw [zero_resets (w 0)] at k
    simpa [f] using k
  refine ⟨f j,nz,h i hi _ _ _ (w j) jn,?_⟩
  intro s le o y p
  have hp := rate_pos
  apply Eq.symm
  apply (Nat.floor_eq_iff (by positivity)).mpr
  constructor
  · have v := best s (mem_range.mpr (by omega))
    change Walk u o s y at p
    unfold f at v ⊢
    rw [same_count (w s) p] at v
    unfold u at *
    linarith only [v]
  by_cases lt : j < s
  · have g := prefix_excess (w j) p pu lt
    unfold f u
    unfold u at g
    linarith only [g]
  obtain ⟨d,v,q⟩ := blocks (j-s) y
  have r := chain_walk p q
  have e := resets_add p q pu
  rw [Nat.add_sub_of_le (by omega : s ≤ j)] at r e
  have a₁ := h (2*o+s+i) (by omega)
  rw [← citer_add,p.standard.1] at a₁
  have g := a₁ _ _ _ q (by omega)
  unfold f u
  rw [same_count (w j) r,e,Nat.cast_add]
  rw [Nat.cast_sub (by omega : s ≤ j)] at g
  linarith only [g]

/-- 反方向：所有充分晚的固定长度窗口都可由一个局部截距精确表示。 -/
theorem late_rotation {x : ℕ} (pos : 0 < x) (inj : Function.Injective fun t => citer t x)
    (N : ℕ) : ∃ M, ∀ i ≥ M, ∃ α : ℝ, 0 ≤ α ∧ α < 1 ∧ ∀ s ≤ N, ∀ o y,
      Walk (citer i x) o s y → resets (o+s) (citer i x) = ⌊α+resetRate*s⌋₊ := by
  obtain ⟨M,h⟩ := late_upper pos inj N
  exact ⟨M,rotation_of_upper pos h⟩
#print axioms late_rotation

/-- 长度 N 的累计重置读数，包括第 0 项。 -/
def lateProfiles (x N L : ℕ) : Set (Fin (N+1) → ℕ) :=
  {f | ∃ i ≥ L, ∀ j : Fin (N+1), ∀ a z, Walk (citer i x) a j.val z →
    resets (a+j.val) (citer i x) = f j}

private noncomputable def phaseCut (j : ℕ) : ℝ := if j=0 then 0 else
  (⌊resetRate*j⌋₊:ℝ)+1-resetRate*j

private theorem cut_range (j : ℕ) : 0 ≤ phaseCut j ∧ phaseCut j < 1 ∧
    ∃ m : ℕ, phaseCut j + resetRate*j = m := by
  by_cases h : j = 0
  · subst j; simp [phaseCut];exact ⟨0,by simp⟩
  have hp := rate_pos
  have l : (⌊resetRate*j⌋₊:ℝ) < resetRate*j := by
    refine (Nat.floor_le (by positivity)).lt_of_ne ?_
    intro e
    apply reset_irrational.ne_rational (⌊resetRate*j⌋₊:ℤ) j
    rw [Int.cast_natCast,Int.cast_natCast,eq_div_iff (by positivity)]
    exact e.symm
  rw [phaseCut,ite_eq_right h]
  refine ⟨by linarith [Nat.lt_floor_add_one (resetRate*j)],by linarith,⌊resetRate*j⌋₊+1,?_⟩
  push_cast;ring

private theorem cut_inj : Function.Injective phaseCut := by
  intro i j h
  by_contra ne
  obtain ⟨_,_,a,ha⟩ := cut_range i
  obtain ⟨_,_,b,hb⟩ := cut_range j
  apply reset_irrational.ne_rational ((a:ℤ)-b) ((i:ℤ)-j)
  rw [eq_div_iff (by exact_mod_cast (sub_ne_zero.mpr (show (i:ℤ)≠j by exact_mod_cast ne)))]
  push_cast;linarith

private noncomputable def cutProfile (N : ℕ) (i j : Fin (N+1)) : ℕ :=
  ⌊phaseCut i.val+resetRate*j.val⌋₊

private theorem cutProfile_inj (N : ℕ) : Function.Injective (cutProfile N) := by
  have sep (i j : Fin (N+1)) (lt : phaseCut i.val < phaseCut j.val) :
      cutProfile N i j < cutProfile N j j := by
    obtain ⟨_,_,m,e⟩ := cut_range j.val
    have hp := rate_pos
    have hi := (cut_range i.val).1
    unfold cutProfile
    rw [e,Nat.floor_natCast,Nat.floor_lt (by positivity)]
    linarith
  intro i j h
  rcases lt_trichotomy (phaseCut i.val) (phaseCut j.val) with l|e|g
  · exact False.elim ((sep i j l).ne (congrFun h j))
  · exact Fin.ext (cut_inj e)
  · exact False.elim ((sep j i g).ne (congrFun h.symm i))

private theorem choose_cut (N : ℕ) {α : ℝ} (lo : 0 ≤ α) (hi : α < 1) :
    ∃ i : Fin (N+1), ∀ j : Fin (N+1), ⌊α+resetRate*j.val⌋₊ = cutProfile N i j := by
  let A := univ.filter (fun i : Fin (N+1) => phaseCut i.val ≤ α)
  have nz : A.Nonempty := ⟨0,by simp [A,phaseCut,lo]⟩
  obtain ⟨i,mem,best⟩ := exists_max_image A (fun j => phaseCut j.val) nz
  have li := (mem_filter.mp mem).2
  refine ⟨i,?_⟩
  intro j
  have hp := rate_pos
  have p := (cut_range i.val).1
  unfold cutProfile
  refine le_antisymm ?_ (Nat.floor_mono (by linarith))
  by_cases h : j.val=0
  · rw [h];simp [Nat.floor_eq_zero.mpr hi]
  by_cases v : phaseCut j.val ≤ α
  · have b := best j (mem_filter.mpr ⟨mem_univ _,v⟩)
    rw [phaseCut,ite_eq_right h] at b
    have t : ⌊resetRate*j.val⌋₊+1 ≤ ⌊phaseCut i.val+resetRate*j.val⌋₊ := by
      apply Nat.le_floor;push_cast;linarith
    apply le_trans _ t
    rw [← Nat.floor_add_one (by positivity)]
    exact Nat.floor_mono (by linarith)
  · rw [phaseCut,ite_eq_right h] at v
    have t : ⌊α+resetRate*j.val⌋₊ < ⌊resetRate*j.val⌋₊+1 := by
      apply (Nat.floor_lt (by positivity)).mpr;push_cast;linarith
    exact (Nat.le_of_lt_succ t).trans (Nat.floor_mono (by linarith))

/-- 无重复轨道的尾部长度 N 重置字恰好有 N+1 种，每一种都反复出现。 -/
theorem profile_complexity {x : ℕ} (pos : 0 < x) (inj : Function.Injective fun t => citer t x)
    (N : ℕ) : ∃ M, ∀ L ≥ M, (lateProfiles x N L).ncard = N+1 := by
  obtain ⟨M,h⟩ := late_rotation pos inj N
  refine ⟨M,?_⟩
  intro L le
  have e : lateProfiles x N L = Set.range (cutProfile N) := by
    ext f
    constructor
    · rintro ⟨i,hi,r⟩
      obtain ⟨α,lo,hα,q⟩ := h i (le.trans hi)
      obtain ⟨j,v⟩ := choose_cut N lo hα
      refine ⟨j,?_⟩
      funext b
      obtain ⟨a,z,w⟩ := blocks b.val (citer i x)
      rw [← v b,← q b.val (by omega) a z w,r b a z w]
    rintro ⟨j,rfl⟩
    obtain ⟨lo,hi,_⟩ := cut_range j.val
    obtain ⟨o,s,y,hs,p,g⟩ := rotation_factors pos inj N L lo hi
    refine ⟨2*o+s,by omega,?_⟩
    rw [p.standard.1]
    exact fun b => g b.val (by omega)
  rw [e,Set.ncard_range_of_injective (cutProfile_inj N)]
  simp
#print axioms profile_complexity

/-- 只数不同读数表即可判别无界性，不需要知道无理斜率或截距。 -/
theorem unbounded_iff_complexity {x : ℕ} (pos : 0 < x) :
    (¬ ∃ C, ∀ t, citer t x ≤ C) ↔
    ∀ N, ∃ M, ∀ L ≥ M, (lateProfiles x N L).ncard = N+1 := by
  constructor
  · intro h
    exact profile_complexity pos (by by_contra ne;exact h (PeriodBridge.bounded_of_repeat ne))
  rintro all ⟨C,cap⟩
  obtain ⟨M,h⟩ := all (C+1)
  choose a z w using (fun u s => blocks s u)
  let F := fun (u : Fin (C+1)) (j : Fin (C+1+1)) => resets (a u.val j.val+j.val) u.val
  have sub : lateProfiles x (C+1) M ⊆ Set.range F := by
    rintro f ⟨i,_,v⟩
    refine ⟨⟨citer i x,Nat.lt_succ_of_le (cap i)⟩,?_⟩
    funext j
    exact v j _ _ (w _ _)
  have b := Set.ncard_le_ncard sub (Set.finite_range F)
  have g := Set.ncard_image_le (f:=F) (Set.finite_univ : (Set.univ : Set (Fin (C+1))).Finite)
  rw [Set.image_univ,Set.ncard_univ,Nat.card_fin] at g
  rw [h M le_rfl] at b
  omega
#print axioms unbounded_iff_complexity

/-! ## 约瑟夫获胜位置的统一窗口分布 -/

/-- 从约瑟夫获胜位置直接读出的对数坐标，不使用未来轨道。 -/
noncomputable def winnerLog (x : ℕ) := log (3*(x:ℝ)) - log (3*(x:ℝ)-J 3 x)

private theorem winner_index {x : ℕ} (p : 0 < x) :
    winnerLog x = log (3*(x:ℝ)) - log (D 3 (dfind 3 (2*x))) := by
  unfold winnerLog
  rw [J_ow 3 (by decide) x p]
  change log _ - log (3*(x:ℝ)-((3*x-D 3 (dfind 3 (2*x)):ℕ):ℝ)) = _
  rw [Nat.cast_sub (D_dfind_le_qmul 3 _ (by decide) p),Nat.cast_mul,Nat.cast_ofNat,sub_sub_cancel]

theorem winner_range {x : ℕ} (p : 0 < x) : 0 ≤ winnerLog x ∧ winnerLog x < log 3-log 2 := by
  have a : 2*x+1 ≤ D 3 (dfind 3 (2*x)) := dfind_spec 3 _ (by decide)
  have pd : 0 < D 3 (dfind 3 (2*x)) := by omega
  have b := D_dfind_le_qmul 3 x (by decide) p
  rw [winner_index p]
  constructor
  · exact sub_nonneg.mpr (log_le_log (by positivity) (by exact_mod_cast b))
  have t := log_lt_log (by positivity) (show 2*(x:ℝ)<D 3 (dfind 3 (2*x)) by exact_mod_cast a)
  rw [log_mul (by norm_num) (by positivity)] at t
  rw [log_mul (by norm_num) (by positivity)]
  linarith

private theorem winner_round {x y : ℕ} (px : 0 < x) (py : 0 < y) :
    (dfind 3 (2*y):ℝ)*(log 3-log 2)-log (D 3 (dfind 3 (2*y))) -
    ((dfind 3 (2*x):ℝ)*(log 3-log 2)-log (D 3 (dfind 3 (2*x)))) ≤ (y:ℝ)⁻¹ := by
  let i := dfind 3 (2*x)
  let j := dfind 3 (2*y)
  have a : 2*x+1 ≤ D 3 i := dfind_spec 3 _ (by decide)
  have b : 2*y+1 ≤ D 3 j := dfind_spec 3 _ (by decide)
  have pi : 0 < D 3 i := by omega
  have pj : 0 < D 3 j := by omega
  have e := D_three_recover i j
  have f := D_three_recover j i
  rw [add_comm j i] at f
  have h := (Nat.le_div_iff_mul_le (by positivity : 0<3^j)).mp e.ge
  have g := (Nat.div_lt_iff_lt_mul (by positivity : 0<3^i)).mp (Nat.lt_succ_of_le f.le)
  have u : D 3 i*3^j*2^i ≤ (D 3 j+1)*3^i*2^j := by
    nlinarith only [Nat.mul_le_mul_right (2^i) h,Nat.mul_le_mul_right (2^j) g.le]
  have m := log_le_log (by positivity) (show (D 3 i:ℝ)*3^j*2^i ≤ (D 3 j+1)*3^i*2^j by exact_mod_cast u)
  have n := log_le_sub_one_of_pos (show (0:ℝ)<(D 3 j+1)/(D 3 j:ℝ) by positivity)
  rw [log_div (by positivity) (by positivity)] at n
  have v : (D 3 j+1)/(D 3 j:ℝ)-1 ≤ (y:ℝ)⁻¹ := by
    field_simp
    linarith [show (y:ℝ) ≤ D 3 j by exact_mod_cast (by omega : y ≤ D 3 j)]
  repeat rw [log_mul (by positivity) (by positivity)] at m
  repeat rw [log_pow] at m
  change (j:ℝ)*(log 3-log 2)-log (D 3 j) - ((i:ℝ)*(log 3-log 2)-log (D 3 i)) ≤ _
  linarith only [m,n,v]

private theorem winner_drift {x o s y : ℕ} (w : Walk x o s y) (pos : 0 < x)
    (inj : Function.Injective fun t => citer t x) :
    -(x:ℝ)⁻¹ ≤ winnerLog y-winnerLog x-(resetPhase y-resetPhase x)*(log 3-log 2) ∧
    winnerLog y-winnerLog x-(resetPhase y-resetPhase x)*(log 3-log 2) ≤
      ∑ i ∈ range (2*o+s+1), (citer i x:ℝ)⁻¹ := by
  have py : 0 < y := w.standard.1 ▸ CycleMinimal.citer_pos _ pos _
  have bal : (dfind 3 (2*y):ℝ) + 2*s = dfind 3 (2*x) + (o:ℝ) + resets (o+s) x := by
    exact_mod_cast index_balance w pos
  have b := congrArg (fun z : ℝ => z*(log 3-log 2)) bal
  have d : 0 < log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have eq : resetRate*(log 3-log 2) = 2*(log 3-log 2)-log 2 := by unfold resetRate;field_simp
  have e := congrArg (fun z : ℝ => z*s) eq
  obtain ⟨g,h⟩ := segment_mass w pos py
  rw [winner_index pos,winner_index py,phase_transport w pos inj,log_mul (by norm_num) (by positivity),log_mul (by norm_num) (by positivity),sum_range_succ,w.standard.1]
  constructor
  · linarith only [b,e,g,winner_round py pos]
  · linarith only [b,e,h,winner_round pos py]

/-- 相位与约瑟夫对数坐标的误差夹在单点倒数和全轨道倒数和之间。 -/
theorem winner_phase {x : ℕ} (pos : 0 < x) (inj : Function.Injective fun t => citer t x) :
    -(x:ℝ)⁻¹ ≤ resetPhase x*(log 3-log 2)-winnerLog x ∧
    resetPhase x*(log 3-log 2)-winnerLog x ≤ ∑' i, (citer i x:ℝ)⁻¹ := by
  let d := log 3-log 2
  have dp : 0 < d := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  constructor
  · by_contra! bad
    let r := (winnerLog x-(x:ℝ)⁻¹)/d-resetPhase x
    have rp : 0 < r := by unfold r;rw [sub_pos,lt_div_iff₀ dp];unfold d;linarith
    obtain ⟨o,s,y,_,w,lo,_⟩ := phase_dense pos inj (le_max_left 0 (1-r)) (max_lt (by norm_num) (by linarith)) le_rfl 0
    have l := (lt_div_iff₀ dp).mp (show 1-resetPhase y+resetPhase x < (winnerLog x-(x:ℝ)⁻¹)/d by unfold r at lo;linarith [(max_lt_iff.mp lo).2])
    unfold d at l
    have py : 0 < y := w.standard.1 ▸ CycleMinimal.citer_pos _ pos _
    linarith only [l,(winner_drift w pos inj).1,(winner_range py).2]
  · by_contra! bad
    let S := ∑' i, (citer i x:ℝ)⁻¹
    obtain ⟨o,s,y,_,w,h⟩ := offset_cofinal pos inj 0
      (show (S+winnerLog x)/d < resetPhase x by rw [div_lt_iff₀ dp];unfold d S;linarith)
    have l := (div_lt_iff₀ dp).mp h
    have py : 0 < y := w.standard.1 ▸ CycleMinimal.citer_pos _ pos _
    have v := (winner_drift w pos inj).2.trans ((reciprocal_summable x inj).sum_le_tsum _ (fun _ _ => by positivity))
    rw [phase_transport w pos inj] at v
    unfold d S at l
    linarith only [l,v,(winner_range py).1]
#print axioms winner_phase

/-- 在无重复轨道上，直接观测量与未来相位之差趋于零。 -/
theorem winner_tracking {x : ℕ} (pos : 0 < x) (inj : Function.Injective fun t => citer t x)
    {ε : ℝ} (ep : 0 < ε) : ∃ N, ∀ i ≥ N,
      |resetPhase (citer i x)*(log 3-log 2)-winnerLog (citer i x)| < ε := by
  let f := fun t => (citer t x:ℝ)⁻¹
  obtain ⟨N,h⟩ := eventually_atTop.mp ((tendsto_sum_nat_add f).eventually (gt_mem_nhds ep))
  refine ⟨N,?_⟩
  intro i hi
  have ji : Function.Injective fun t => citer t (citer i x) := by
    intro a b e
    change citer a (citer i x) = citer b (citer i x) at e
    rw [citer_add,citer_add] at e
    exact Nat.add_right_cancel (inj e)
  obtain ⟨a,b⟩ := winner_phase (CycleMinimal.citer_pos x pos i) ji
  have u : (citer i x:ℝ)⁻¹ ≤ ∑' t, (citer t (citer i x):ℝ)⁻¹ := by
    simpa only [citer] using (reciprocal_summable _ ji).le_tsum 0 (fun _ _ => by positivity)
  have v : (∑' t, (citer t (citer i x):ℝ)⁻¹) < ε := by simp only [citer_add];exact h i hi
  exact abs_lt.mpr ⟨by linarith,b.trans_lt v⟩
#print axioms winner_tracking

private theorem cut_near {u v : ℝ} (hu : 0 ≤ u) (lt : u < v) :
    ∃ k : ℕ, ∃ m : ℤ, u < (m:ℝ)-resetRate*k ∧ (m:ℝ)-resetRate*k < v := by
  obtain ⟨b,m,g,f⟩ := tiny reset_irrational (sub_pos.mpr lt)
  let d := (m:ℝ)-b*resetRate
  let k := ⌊u/d⌋₊+1
  have dp : 0 < d := g
  have lo : u < (k:ℝ)*d := (div_lt_iff₀ dp).mp (by unfold k;push_cast;exact Nat.lt_floor_add_one _)
  have hi : (k:ℝ)*d ≤ u+d := by
    have t := (le_div_iff₀ dp).mp (Nat.floor_le (div_nonneg hu dp.le))
    unfold k;push_cast;linarith
  refine ⟨k*b,k*m,?_⟩
  push_cast
  unfold d at lo hi
  constructor <;> linarith only [lo,hi,f]

private theorem sum_shift_error (f : ℕ → ℝ) (k n : ℕ) (bound : ∀ s, 0 ≤ f s ∧ f s ≤ 2) :
    |∑ i ∈ range n, (f (i+k)-f i)| ≤ 2*k := by
  have h (j : ℕ) : 0 ≤ ∑ i ∈ range k, f (j+i) ∧ ∑ i ∈ range k, f (j+i) ≤ 2*k := by
    refine ⟨sum_nonneg (fun i _ => (bound _).1),?_⟩
    calc
      _ ≤ ∑ _i ∈ range k, (2:ℝ) := sum_le_sum (fun i _ => (bound _).2)
      _ = _ := by simp [mul_comm]
  have e := sum_range_add f k n
  rw [Nat.add_comm k n,sum_range_add f n k] at e
  simp only [Nat.add_comm k] at e
  have v := h 0
  simp only [zero_add] at v
  rw [sum_sub_distrib,abs_le]
  constructor <;> linarith only [v.1,v.2,(h n).1,(h n).2,e]

private theorem rotation_count (f : ℕ → ℝ) (k n : ℕ) {δ ε : ℝ}
    (dp : ε < δ) (dl : δ+ε < 1) (ep : 0 < ε)
    (bound : ∀ i, 0 < f i ∧ f i ≤ 1+ε)
    (step : ∀ i, ∃ m : ℤ, f (i+k)-f i+δ = m) :
    (∑ i ∈ range n, (if f i < δ then (1:ℝ) else 0)) ≤ n*δ+2*k ∧
    n*δ-2*k ≤ ∑ i ∈ range n, (if f i ≤ δ+ε then (1:ℝ) else 0) := by
  have point (i : ℕ) : (if f i < δ then (1:ℝ) else 0) ≤ f (i+k)-f i+δ ∧
      f (i+k)-f i+δ ≤ (if f i ≤ δ+ε then (1:ℝ) else 0) := by
    obtain ⟨m,h⟩ := step i
    obtain ⟨a,b⟩ := bound i
    obtain ⟨u,v⟩ := bound (i+k)
    have lo : (-1:ℤ) < m := by exact_mod_cast (show (-1:ℝ) < m by linarith)
    have hi : m < 2 := by exact_mod_cast (show (m:ℝ) < 2 by linarith)
    interval_cases m <;> norm_num at h <;> constructor <;> split <;> linarith
  have z := abs_le.mp (sum_shift_error f k n (fun i => ⟨(bound i).1.le,by linarith [(bound i).2]⟩))
  have a := sum_le_sum (s:=range n) (fun i _ => (point i).1)
  have b := sum_le_sum (s:=range n) (fun i _ => (point i).2)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at a b
  constructor <;> linarith only [a,b,z.1,z.2]

private theorem phase_counts {x : ℕ} (pos : 0 < x) (inj : Function.Injective fun t => citer t x)
    (a y : ℕ → ℕ) (w : ∀ s, Walk x (a s) s (y s)) (L k n : ℕ) (m : ℤ) {ε : ℝ}
    (dp : ε < (m:ℝ)-resetRate*k) (dl : (m:ℝ)-resetRate*k+ε < 1) (ep : 0 < ε)
    (bound : ∀ i, 0 < resetPhase (y (L+i)) ∧ resetPhase (y (L+i)) ≤ 1+ε) :
    (∑ i ∈ range n, (if resetPhase (y (L+i)) < (m:ℝ)-resetRate*k then (1:ℝ) else 0)) ≤ n*((m:ℝ)-resetRate*k)+2*k ∧
    n*((m:ℝ)-resetRate*k)-2*k ≤ ∑ i ∈ range n, (if resetPhase (y (L+i)) ≤ (m:ℝ)-resetRate*k+ε then (1:ℝ) else 0) := by
  apply rotation_count (fun i => resetPhase (y (L+i))) k n dp dl ep bound
  intro i
  refine ⟨m+resets (a (L+i)+(L+i)) x-resets (a (L+(i+k))+(L+(i+k))) x,?_⟩
  rw [phase_transport (w (L+(i+k))) pos inj,phase_transport (w (L+i)) pos inj]
  push_cast
  ring

/-- 按单独折半次数抽样，约瑟夫对数坐标在任意足够长的窗口中均匀分布。 -/
theorem winner_uniform {x : ℕ} (pos : 0 < x) (inj : Function.Injective fun t => citer t x)
    {u ε : ℝ} (up : 0 < u) (ul : u < 1) (ep : 0 < ε) :
    ∃ B : ℕ, ∀ a y : ℕ → ℕ, (∀ s, Walk x (a s) s (y s)) → ∀ L n : ℕ, B ≤ n →
    |(∑ i ∈ range n, (if winnerLog (y (L+i)) < u*(log 3-log 2) then (1:ℝ) else 0)) - n*u| < n*ε := by
  obtain ⟨k,m,lo,hi⟩ := cut_near (le_max_left 0 (u-ε/2)) (max_lt up (by linarith))
  obtain ⟨j,r,lo',hi'⟩ := cut_near up.le (lt_min ul (show u < u+ε/2 by linarith))
  let d := (m:ℝ)-resetRate*k
  let e := (r:ℝ)-resetRate*j
  have dp : 0 < d := (max_lt_iff.mp lo).1
  have dl : u-ε/2 < d := (max_lt_iff.mp lo).2
  have eh : e < 1 := (lt_min_iff.mp hi').1
  have el : e < u+ε/2 := (lt_min_iff.mp hi').2
  change d < u at hi
  change u < e at lo'
  let δ := min (min d (1-e)) (min (u-d) (e-u))/3
  have small : 0 < δ ∧ δ < d ∧ e+δ < 1 ∧ d+2*δ < u ∧ u+δ < e := by
    unfold δ
    have g := lt_min (lt_min dp (sub_pos.mpr eh)) (lt_min (sub_pos.mpr hi) (sub_pos.mpr lo'))
    rcases le_min_iff.mp (le_refl (min (min d (1-e)) (min (u-d) (e-u)))) with ⟨p,q⟩
    rcases le_min_iff.mp p with ⟨p₁,p₂⟩
    rcases le_min_iff.mp q with ⟨q₁,q₂⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
  obtain ⟨hp,h₁,h₂,h₃,h₄⟩ := small
  have lg : 0 < log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  obtain ⟨M,t⟩ := winner_tracking pos inj (mul_pos hp lg)
  obtain ⟨P,v⟩ := phase_tail pos inj hp
  let H := max M P
  obtain ⟨B,hB⟩ := exists_nat_gt ((2*(k:ℝ)+2*j+2*H)/(ε/2))
  refine ⟨B,?_⟩
  intro a y w L n big
  have size := (div_lt_iff₀ (half_pos ep)).mp (hB.trans_le (show (B:ℝ) ≤ n by exact_mod_cast big))
  let F (i : ℕ) := if winnerLog (y (L+i)) < u*(log 3-log 2) then (1:ℝ) else 0
  have sh := abs_le.mp (sum_shift_error F H n (by intro i;unfold F;split <;> norm_num))
  rw [sum_sub_distrib] at sh
  have tail (i : ℕ) : 0 < resetPhase (y (L+H+i)) ∧ resetPhase (y (L+H+i)) ≤ 1+δ := by
    rw [← (w _).standard.1];apply v;unfold H;omega
  have tr (i : ℕ) := t (2*a (L+H+i)+(L+H+i)) (by unfold H;omega)
  have low := (phase_counts pos inj a y w (L+H) k n m h₁ (by change d+δ < 1;linarith) hp tail).2
  have high := (phase_counts pos inj a y w (L+H) j n r (by change δ < e;linarith) h₂ hp tail).1
  have p : (n:ℝ)*d-2*k ≤ ∑ i ∈ range n, F (i+H) := by
    apply low.trans
    apply sum_le_sum
    intro i _
    have g := (abs_lt.mp (tr i)).1
    rw [(w _).standard.1] at g
    unfold F
    rw [show L+(i+H)=L+H+i by omega]
    change (if resetPhase (y (L+H+i)) ≤ d+δ then (1:ℝ) else 0) ≤ _
    split <;> split <;> first | norm_num1;done | nlinarith
  have q : (∑ i ∈ range n, F (i+H)) ≤ (n:ℝ)*e+2*j := by
    apply le_trans _ high
    apply sum_le_sum
    intro i _
    have g := (abs_lt.mp (tr i)).2
    rw [(w _).standard.1] at g
    unfold F
    rw [show L+(i+H)=L+H+i by omega]
    change _ ≤ (if resetPhase (y (L+H+i)) < e then (1:ℝ) else 0)
    split <;> split <;> first | norm_num1;done | nlinarith
  change |(∑ i ∈ range n, F i) - n*u| < n*ε
  rw [abs_lt]
  constructor <;> linarith only [p,q,size,sh.1,sh.2,mul_le_mul_of_nonneg_left dl.le (Nat.cast_nonneg (α:=ℝ) n),mul_le_mul_of_nonneg_left el.le (Nat.cast_nonneg (α:=ℝ) n),Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) j]
#print axioms winner_uniform

noncomputable def winnerCDF (r : ℝ) := (log 3-log (3-r))/(log 3-log 2)

private theorem cdf_range {r : ℝ} (p : 0 < r) (h : r < 1) :
    0 < winnerCDF r ∧ winnerCDF r < 1 := by
  have d : 0 < log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have v : 2 < 3-r := by linarith
  have a := log_lt_log (by norm_num) v
  have b := log_lt_log (by linarith : (0:ℝ)<3-r) (by linarith : 3-r<3)
  unfold winnerCDF
  exact ⟨div_pos (by linarith) d,(div_lt_iff₀ d).mpr (by linarith)⟩

private theorem winner_cut {x : ℕ} (pos : 0 < x) {r : ℝ} (h : r < 1) :
    winnerLog x < winnerCDF r*(log 3-log 2) ↔ (J 3 x:ℝ) < r*x := by
  have d : 0 < log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have p : 0 < 3-r := by linarith
  have j := JosephusStep.J_lt 3 _ pos
  have q : 0 < 3*(x:ℝ)-J 3 x := by linarith [show (J 3 x:ℝ) < x by exact_mod_cast j]
  unfold winnerLog winnerCDF
  rw [div_mul_cancel₀ _ d.ne',log_mul (by norm_num) (by positivity)]
  have e := log_lt_log_iff (show 0 < (3-r)*(x:ℝ) by positivity) q
  rw [log_mul (by positivity) (by positivity)] at e
  constructor
  · intro u
    linarith [e.mp (by linarith)]
  · intro u
    linarith [e.mpr (by linarith)]

/-- 用获胜位置而非未来信息写出的统一窗口分布律。 -/
def WinnerLaw (x : ℕ) : Prop := ∀ r : ℝ, 0 < r → r < 1 → ∀ ε : ℝ, 0 < ε →
    ∃ B : ℕ, ∀ a y : ℕ → ℕ, (∀ s, Walk x (a s) s (y s)) → ∀ L n : ℕ, B ≤ n →
    |(∑ i ∈ range n, (if (J 3 (y (L+i)):ℝ) < r*y (L+i) then (1:ℝ) else 0)) - n*winnerCDF r| < n*ε

theorem winner_law {x : ℕ} (pos : 0 < x) (inj : Function.Injective fun t => citer t x) : WinnerLaw x := by
  intro r rp h ε ep
  obtain ⟨u,v⟩ := cdf_range rp h
  obtain ⟨B,b⟩ := winner_uniform pos inj u v ep
  refine ⟨B,?_⟩
  intro a y w L n big
  have py (s : ℕ) : 0 < y s := (w s).standard.1 ▸ CycleMinimal.citer_pos _ pos _
  simpa only [winner_cut (py _) h] using b a y w L n big
#print axioms winner_law

/-- 分布律反过来也排除有界轨道。 -/
theorem unbounded_iff_winner_law {x : ℕ} (pos : 0 < x) :
    (¬ ∃ C, ∀ t, citer t x ≤ C) ↔ WinnerLaw x := by
  constructor
  · intro h
    exact winner_law pos (by by_contra ne;exact h (PeriodBridge.bounded_of_repeat ne))
  intro law
  rintro ⟨C,cap⟩
  let r := (C:ℝ)/(C+1)
  have cp : 0 < C := pos.trans_le (cap 0)
  have rp : 0 < r := by unfold r;positivity
  have h : r < 1 := (div_lt_iff₀ (by positivity : 0 < (C:ℝ)+1)).mpr (by linarith)
  have gap := sub_pos.mpr (cdf_range rp h).2
  obtain ⟨B,b⟩ := law r rp h _ gap
  choose a y w using (fun s => blocks s x)
  have f (s : ℕ) : (J 3 (y s):ℝ) < r*y s := by
    have p : 0 < y s := (w s).standard.1 ▸ CycleMinimal.citer_pos _ pos _
    have m : y s ≤ C := (w s).standard.1 ▸ cap _
    have g := JosephusStep.J_lt 3 _ p
    unfold r
    rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
    exact_mod_cast (show J 3 (y s)*(C+1) < C*y s by nlinarith [Nat.mul_le_mul_left C g])
  have v := b a y w 0 (B+1) (by omega)
  simp only [f,ite_true,sum_const,card_range,nsmul_eq_mul,mul_one] at v
  linarith only [(abs_lt.mp v).2]
#print axioms unbounded_iff_winner_law

private theorem cdf_third : winnerCDF (1/3) = resetRate := by
  have d : 0 < log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  unfold winnerCDF resetRate
  rw [show (3:ℝ)-1/3 = 2^3/3 by norm_num,log_div (by positivity) (by norm_num),log_pow]
  push_cast;field_simp;ring

private theorem periodic_samples {x : ℕ} (cap : ∃ C, ∀ t, citer t x ≤ C) :
    ∃ a y : ℕ → ℕ, (∀ s, Walk x (a s) s (y s)) ∧ ∃ b d : ℕ, 0 < d ∧
      ∀ i, y (b+(d+i)) = y (b+i) := by
  obtain ⟨a,b,u,o,d,p,q,dp⟩ := loop_exists cap
  choose h z w using (fun s => blocks s u)
  choose g v t using (fun s => blocks s x)
  let A (s : ℕ) := if s < b then g s else a + ((s-b)/d*o+h ((s-b)%d))
  let Y (s : ℕ) := if s < b then v s else z ((s-b)%d)
  refine ⟨A,Y,?_,b,d,dp,?_⟩
  · intro s
    unfold A Y
    split
    · exact t _
    · have r := chain_walk p (chain_walk (traverse q ((s-b)/d)) (w ((s-b)%d)))
      rw [Nat.mul_comm ((s-b)/d) d,add_comm (d*_),Nat.mod_add_div,Nat.add_sub_of_le (by omega : b≤s)] at r
      exact r
  intro i
  simp [Y,Nat.add_mod_left]

private theorem repeat_count (f : ℕ → ℝ) (d : ℕ) (p : ∀ i, f (d+i)=f i) (n : ℕ) :
    ∑ i ∈ range (n*d), f i = n * ∑ i ∈ range d, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,add_comm (n*d),sum_range_add]
    simp only [p,ih,Nat.cast_add,Nat.cast_one]
    ring

/-- 只观测获胜位置是否落在前三分之一，就能用频率区分有界和无界。 -/
theorem unbounded_iff_third {x : ℕ} (pos : 0 < x) :
    (¬ ∃ C, ∀ t, citer t x ≤ C) ↔
    ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ a y : ℕ → ℕ, (∀ s, Walk x (a s) s (y s)) →
      ∀ L n : ℕ, B ≤ n →
        |(∑ i ∈ range n, (if 3*J 3 (y (L+i)) < y (L+i) then (1:ℝ) else 0)) - n*resetRate| < n*ε := by
  constructor
  · intro un ε ep
    have g := (unbounded_iff_winner_law pos).mp un (1/3) (by norm_num) (by norm_num) ε ep
    have eq (v : ℕ) : (J 3 v:ℝ) < 1/3*v ↔ 3*J 3 v < v := by
      rw [show (1:ℝ)/3*v=v/3 by ring,lt_div_iff₀ (by norm_num),mul_comm]
      norm_cast
    simpa only [eq,cdf_third] using g
  intro freq cap
  obtain ⟨a,y,w,b,d,dp,h⟩ := periodic_samples cap
  let f (i : ℕ) : ℕ := if 3*J 3 (y (b+i)) < y (b+i) then 1 else 0
  let m := ∑ i ∈ range d, f i
  have nz : (m:ℝ)-d*resetRate ≠ 0 := by
    intro e
    apply reset_irrational.ne_rational m d
    push_cast
    rw [eq_div_iff (by positivity)];linarith
  obtain ⟨B,g⟩ := freq (|(m:ℝ)-d*resetRate|/d) (div_pos (abs_pos.mpr nz) (by positivity))
  have s := g a y w b ((B+1)*d) (by nlinarith)
  have r := repeat_count (fun i => (f i:ℝ)) d (by intro i;unfold f;rw [h]) (B+1)
  have e : (∑ i ∈ range ((B+1)*d), (if 3*J 3 (y (b+i)) < y (b+i) then (1:ℝ) else 0)) = ((B+1:ℕ):ℝ)*m := by
    simpa [m,f] using r
  rw [e,Nat.cast_mul, mul_assoc,mul_assoc, mul_div_cancel₀ _ (by positivity : (d:ℝ)≠0),← mul_sub,abs_mul,abs_of_pos (by positivity : (0:ℝ)<(B+1:ℕ))] at s
  exact lt_irrefl _ s
#print axioms unbounded_iff_third

/-! ## 获胜边界的精确转移及两次末位获胜之间的下降 -/
/-- 单独折半后的获胜位置恰在前三分之一，当且仅当这一步重置。 -/
theorem reset_iff_third {x : ℕ} (pos : 0 < x) : reset x ↔ 3*J 3 x < x := by
  let i := dfind 3 (2*x)
  let j := dfind 3 (2*(2*x))
  have eq := (half_index x pos).1
  have step : D 3 (i+1) = (3*D 3 i+1)/2 := rfl
  have lo : 4*x < D 3 j := by simpa [j,mul_assoc,← mul_assoc] using dfind_spec 3 (2*(2*x)) (by decide)
  have hi : D 3 i ≤ 3*x := D_dfind_le_qmul 3 _ (by decide) pos
  rw [J_ow 3 (by decide) x pos]
  change reset x ↔ 3*(3*x-D 3 i) < x
  change i+(if ((4*x+1+miss (2*x))*2/3)*2/3 ≤ 2*x then 1 else 2) = j at eq
  unfold reset
  split at eq
  · rw [← eq] at lo;omega
  · have h := dfind_min 3 (2*(2*x)) (i+1) (by change i+1<j;omega)
    omega
#print axioms reset_iff_third


/-- 前三分之一的整数余量；界外统一记零。 -/
def thirdMargin (x : ℕ) := x-3*J 3 x

theorem third_odd {x : ℕ} (odd : x%2=1) :
    thirdMargin ((3*x+1)/2) = 3*((thirdMargin x+1)/2)-4 := by
  have a := JosephusStep.J_lt 3 _ (by omega : 0<x)
  have b := JosephusStep.J_lt 3 _ (by omega : 0<(3*x+1)/2)
  have h := miss_odd odd
  unfold miss at h
  unfold thirdMargin
  omega
#print axioms third_odd

theorem third_pure {x o y : ℕ} (w : Walk x o 0 y) :
    3*J 3 y < y ↔ 3*J 3 x+2*min o 2 < x := by
  generalize e : 0=s at w
  induction w with
  | done => simp
  | @odd x o s y odd q ih =>
    have u := third_odd odd
    unfold thirdMargin at u
    rw [ih e]
    rcases o with _|(_|o) <;> omega
  | even => omega
#print axioms third_pure

/-- 重置前的队尾距离等于折半后前三分之一余量减一再折半。 -/
theorem third_tail {x : ℕ} (pos : 0 < x) (h : reset x) :
    miss (2*x) = (thirdMargin x-1)/2 := by
  have a := (half_index x pos).1
  unfold reset at h
  rw [ite_eq_left h] at a
  have v := miss_eq (by omega : 0 < 2*x)
  rw [← a,show D 3 (dfind 3 (2*x)+1) = (3*D 3 (dfind 3 (2*x))+1)/2 by rfl] at v
  have u := miss_eq pos
  have b := JosephusStep.J_lt 3 _ pos
  unfold thirdMargin
  unfold miss at u
  omega
#print axioms third_tail
theorem exact_tail_iff {x : ℕ} (pos : 0 < x) :
    J 3 (2*x) = 2*x-1 ↔ 1 ≤ thirdMargin x ∧ thirdMargin x ≤ 2 := by
  have b := JosephusStep.J_lt 3 _ (by omega : 0 < 2*x)
  constructor
  · intro eq
    have z : miss (2*x)=0 := by unfold miss;omega
    have r : reset x := by unfold reset;omega
    have h := third_tail pos r
    have q := (reset_iff_third pos).mp r
    unfold thirdMargin at *
    omega
  intro h
  have r := (reset_iff_third pos).mpr (by unfold thirdMargin at h;omega)
  have e := third_tail pos r
  unfold miss at e
  omega
#print axioms exact_tail_iff

/-- 对所有正整数，人数翻倍时恰好末位获胜，等价于人数变为 3x+1 时首位获胜。 -/
theorem last_first {x : ℕ} (pos : 0 < x) : J 3 (2*x) = 2*x-1 ↔ J 3 (3*x+1) = 0 := by
  let i := dfind 3 (2*(2*x))
  let j := dfind 3 (2*(3*x+1))
  have a : D 3 i ≤ 3*(2*x) := D_dfind_le_qmul 3 _ (by decide) (by omega)
  have b : D 3 j ≤ 3*(3*x+1) := D_dfind_le_qmul 3 _ (by decide) (by omega)
  rw [J_ow 3 (by decide) _ (by omega),J_ow 3 (by decide) _ (by omega)]
  change 3*(2*x)-D 3 i = 2*x-1 ↔ 3*(3*x+1)-D 3 j = 0
  constructor
  · intro eq
    have u : D 3 (i+1) = (3*D 3 i+1)/2 := rfl
    have v : D 3 (i+2) = (3*D 3 (i+1)+1)/2 := rfl
    have h : j = i+2 := next_index _ (i+1) (by omega) (by change 2*(3*x+1) < D 3 (i+2);omega)
    rw [h];omega
  intro eq
  have low : 3 ≤ j := by
    by_contra! lt
    generalize j=k at b eq lt
    interval_cases k <;> norm_num [D] at eq b <;> omega
  obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le low
  rw [add_comm] at h
  rw [h] at b eq
  have u : D 3 (k+1) = (3*D 3 k+1)/2 := rfl
  have v : D 3 (k+2) = (3*D 3 (k+1)+1)/2 := rfl
  have t : D 3 (k+3) = (3*D 3 (k+2)+1)/2 := rfl
  have ix : i = k+1 := next_index _ k (by omega) (by omega)
  rw [ix];omega
#print axioms last_first

/-- 若 x 为奇数，前三分之一信号在一个合并步中消失，当且仅当中间的 3x+1 首位获胜。 -/
theorem third_exit {x : ℕ} (odd : x%2=1) :
    (3*J 3 x < x ∧ (3*x+1)/2 ≤ 3*J 3 ((3*x+1)/2)) ↔ J 3 (3*x+1) = 0 := by
  have p : 0<x := by omega
  rw [← last_first p,exact_tail_iff p]
  have u := third_odd odd
  unfold thirdMargin at *
  omega
#print axioms third_exit


private theorem reset_le_halves {x o s y : ℕ} (p : Walk x o s y) : resets (o+s) x ≤ s := by
  induction p with
  | done => simp [resets]
  | @odd x o s y odd _ ih =>
    rw [show o+1+s=o+s+1 by omega,resets,ite_eq_right (by omega)]
    exact ih
  | @even x o s y even _ ih =>
    rw [← add_assoc,resets,ite_eq_left even]
    split <;> omega



private theorem track_upper {x o s y : ℕ} (w : Walk x o s y) (k b : ℕ) (h : D 3 k ≤ 2^b*(2*x+1)) :
    D 3 (k+o) ≤ 2^(b+s)*(2*y+1) := by
  induction w generalizing k b with
  | done => exact h
  | @odd x o s y odd p ih =>
    rw [show k+(o+1)=k+1+o by omega]
    apply ih
    rw [show D 3 (k+1)=(3*D 3 k+1)/2 by rfl]
    have u := Nat.mul_le_mul_left (2^b) (show 3*(2*x+1) ≤ 2*(2*((3*x+1)/2)+1) by omega)
    rw [mul_left_comm (2^b) 3,mul_left_comm (2^b) 2] at u
    omega
  | @even x o s y even p ih =>
    rw [show b+(s+1)=b+1+s by omega]
    apply ih
    rw [pow_succ,mul_assoc]
    exact h.trans (Nat.mul_le_mul_left _ (by omega))

private theorem pair_exponent {x o s y : ℕ} (p : Walk x o s y) (pos : 0 < x) (sp : 0 < s)
    (first : J 3 x = x-1) (last : J 3 y = y-1) :
    3^(2*s-resets (o+s) x) < (2:ℕ)^(s+(2*s-resets (o+s) x)) := by
  have py : 0 < y := p.standard.1 ▸ CycleMinimal.citer_pos _ pos _
  let i := dfind 3 (2*x)
  let j := dfind 3 (2*y)
  let a := 2*s-resets (o+s) x
  have ix : D 3 i = 2*x+1 := by rw [show i=dfind 3 (2*x) by rfl,miss_eq pos];unfold miss;omega
  have jy : D 3 j = 2*y+1 := by rw [show j=dfind 3 (2*y) by rfl,miss_eq py];unfold miss;omega
  have h := track_upper p i 0 (by simpa using ix.le)
  have e : i+o=j+a := by unfold i j a;have := index_balance p pos;have := reset_le_halves p;omega
  rw [e,zero_add] at h
  have u := (Nat.le_div_iff_mul_le (by positivity : 0<3^a)).mp (D_three_recover j a).ge
  rw [jy] at u
  have g := u.trans (Nat.mul_le_mul_right (2^a) h)
  rw [Nat.mul_comm (2^s),Nat.mul_assoc,← Nat.pow_add] at g
  apply Nat.lt_of_le_of_ne (Nat.le_of_mul_le_mul_left g (by omega))
  intro eq
  have odd : (3^a)%2 = 1 := by rw [Nat.pow_mod];simp
  change 3^a = 2^(s+a) at eq
  rw [eq,show s+a=s+a-1+1 by omega,pow_succ] at odd
  omega

private theorem tail_log {x : ℕ} (p : 0 < x) (last : J 3 x = x-1) :
    0 ≤ log (D 3 (dfind 3 (2*x))) - log (2*(x:ℝ)) ∧
    log (D 3 (dfind 3 (2*x))) - log (2*(x:ℝ)) ≤ (x:ℝ)⁻¹ := by
  have e := miss_eq p
  rw [show miss x = 0 by unfold miss;omega,add_zero] at e
  rw [e];push_cast
  have a := log_le_sub_one_of_pos (show (0:ℝ)<(2*x+1)/(2*x:ℝ) by positivity)
  rw [log_div (by positivity) (by positivity)] at a
  exact ⟨sub_nonneg.mpr (log_le_log (by positivity) (by linarith)),a.trans (by field_simp;linarith)⟩


/-- 片段的获胜坐标误差：反向误差只依赖起点，不随长度积累。 -/
theorem winner_segment {x o s y M : ℕ} (p : Walk x o s y) (mp : 0 < M)
    (high : ∀ t ≤ 2*o+s, M ≤ citer t x) :
    let g := (s:ℝ)*log 2 - (2*s-(resets (o+s) x:ℝ))*(log 3-log 2);
    -(1/(M:ℝ)) ≤ g+winnerLog y-winnerLog x ∧
    g+winnerLog y-winnerLog x ≤ ((s:ℝ)+4)/(2*M) := by
  have hx : M ≤ x := high 0 (by omega)
  have hy := high (2*o+s) le_rfl
  rw [p.standard.1] at hy
  have px := mp.trans_le hx
  have py := mp.trans_le hy
  have v := winner_round px py
  have u := winner_round py px
  have bal : (dfind 3 (2*y):ℝ)+2*s=dfind 3 (2*x)+(o:ℝ)+resets (o+s) x := by exact_mod_cast index_balance p px
  have d := congrArg (fun t : ℝ => t*(log 3-log 2)) bal
  have low := (segment_mass p px py).1
  have top := log_shift_half p mp high
  have g := log_le_sub_one_of_pos (show (0:ℝ)<(x+1)/(x:ℝ) by positivity)
  rw [log_div (by positivity) (by positivity)] at g
  have j := log_le_log (by positivity) (show (y:ℝ) ≤ y+1 by linarith)
  have k : (x+1)/(x:ℝ)-1 ≤ 1/(M:ℝ) := by field_simp;linarith [show (M:ℝ) ≤ x by exact_mod_cast hx]
  have r : (y:ℝ)⁻¹ ≤ 1/(M:ℝ) := by rw [← one_div];exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hy)
  have t : (x:ℝ)⁻¹ ≤ 1/(M:ℝ) := by rw [← one_div];exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hx)
  dsimp only
  rw [winner_index px,winner_index py,log_mul (by norm_num) (by positivity),log_mul (by norm_num) (by positivity)]
  rw [add_div,show (4:ℝ)/(2*M)=1/M+1/M by ring]
  constructor <;> linarith only [d,u,v,top,low,j,k,g,r,t]
#print axioms winner_segment

private theorem tail_log_half {x o s y M : ℕ} (p : Walk x o s y) (mp : 0 < M)
    (first : J 3 x = x-1) (last : J 3 y = y-1)
    (high : ∀ t ≤ 2*o+s, M ≤ citer t x) :
    |(s:ℝ)*log 2 - (2*s-(resets (o+s) x:ℝ))*(log 3-log 2)| ≤ ((s:ℝ)+6)/(2*M) := by
  have hx : M ≤ x := high 0 (by omega)
  have hy := high (2*o+s) le_rfl
  rw [p.standard.1] at hy
  have px := mp.trans_le hx
  have py := mp.trans_le hy
  have a := tail_log px first
  have b := tail_log py last
  rw [log_mul (by norm_num) (by positivity)] at a b
  obtain ⟨l,u⟩ := winner_segment p mp high
  rw [winner_index px,winner_index py,log_mul (by norm_num) (by positivity),log_mul (by norm_num) (by positivity)] at l u
  have r : (y:ℝ)⁻¹ ≤ 1/(M:ℝ) := by rw [← one_div];exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hy)
  have t : (x:ℝ)⁻¹ ≤ 1/(M:ℝ) := by rw [← one_div];exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hx)
  rw [add_div,show (6:ℝ)/(2*M)=1/M+1/M+1/M by ring,abs_le]
  rw [add_div,show (4:ℝ)/(2*M)=1/M+1/M by ring] at u
  constructor <;> linarith only [a.1,a.2,b.1,b.2,l,u,r,t,show (0:ℝ)≤s/(2*M) by positivity,show (0:ℝ)≤1/M by positivity]


/-- 两个末位获胜点之间必有多项式小值，奇数合并步数不受限。 -/
theorem last_pair_dip (bound : LogGap14) {x o s y : ℕ} (p : Walk x o s y) (sp : 0 < s)
    (first : J 3 x = x-1) (last : J 3 y = y-1) :
    ∃ t ≤ 2*o+s, citer t x ≤ (s+6)*10^13*(2*s-resets (o+s) x)^14 := by
  let a := 2*s-resets (o+s) x
  have r := reset_le_halves p
  have ap : 1 ≤ a := by unfold a;omega
  let M := (s+6)*10^13*a^14+1
  have mp : 0 < M := by unfold M;omega
  by_contra! high
  have v := tail_log_half p mp first last high
  have pw : (3:ℝ)^a < 2^(s+a) := by exact_mod_cast pair_exponent p (by have := high 0 (by omega);change _ < x at this;omega) sp first last
  have lg := log_lt_log (by positivity) pw
  rw [log_pow,log_pow,add_comm s a] at lg
  have lo := bound a (a+s) ap (by omega) lg
  have e : ((a+s:ℕ):ℝ)*log 2-a*log 3 = (s:ℝ)*log 2-(2*s-(resets (o+s) x:ℝ))*(log 3-log 2) := by
    have g : (a:ℝ)+resets (o+s) x=2*s := by exact_mod_cast (show a+resets (o+s) x=2*s by unfold a;omega)
    rw [Nat.cast_add]
    linarith only [congrArg (fun z : ℝ => z*(log 3-log 2)) g]
  rw [e] at lo
  have z := (le_abs_self _).trans v
  have q := lo.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right z (by norm_num : (0:ℝ) ≤ 10^13)) (by positivity))
  field_simp at q
  unfold M at q
  push_cast at q
  linarith only [q,show (0:ℝ) ≤ (s+6)*10^13*(a:ℝ)^14 by positivity]
#print axioms last_pair_dip

/-- 若从起点到第二次末位获胜从未下降，则起点本身满足多项式上界。 -/
theorem last_pair_floor (bound : LogGap14) {x o s y : ℕ} (p : Walk x o s y) (sp : 0 < s)
    (first : J 3 x = x-1) (last : J 3 y = y-1) (floorX : ∀ t ≤ 2*o+s, x ≤ citer t x) :
    x ≤ (s+6)*10^13*(2*s)^14 := by
  obtain ⟨t,le,h⟩ := last_pair_dip bound p sp first last
  exact (floorX t le).trans (h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _)))
#print axioms last_pair_floor


private theorem gap179 : 102/100000 < 485*log 2-306*log 3 ∧ 485*log 2-306*log 3 < 1023/1000000 := by
  have a := log_le_sub_one_of_pos (show (0:ℝ)<3^306/2^485 by positivity)
  have b := log_le_sub_one_of_pos (show (0:ℝ)<2^485/3^306 by positivity)
  rw [log_div (by positivity) (by positivity),log_pow,log_pow] at a b
  have u : (3:ℝ)^306/2^485 < 99898/100000 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (by decide +kernel : (3:ℕ)^306*100000 < 99898*2^485)
  have v : (2:ℝ)^485/3^306 < 1001023/1000000 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (by decide +kernel : (2:ℕ)^485*1000000 < 1001023*3^306)
  have e := a.trans_lt (sub_lt_sub_right u 1)
  have f := b.trans_lt (sub_lt_sub_right v 1)
  push_cast at e f
  constructor <;> linarith only [e,f]



private theorem gap389 : 436/10000000 < 665*log 3-1054*log 2 ∧ 665*log 3-1054*log 2 < 437/10000000 := by
  have a := log_le_sub_one_of_pos (show (0:ℝ)<2^1054/3^665 by positivity)
  have b := log_le_sub_one_of_pos (show (0:ℝ)<3^665/2^1054 by positivity)
  rw [log_div (by positivity) (by positivity),log_pow,log_pow] at a b
  have u : (2:ℝ)^1054/3^665 < 9999564/10000000 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (by decide +kernel : (2:ℕ)^1054*10000000 < 9999564*3^665)
  have v : (3:ℝ)^665/2^1054 < 10000437/10000000 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (by decide +kernel : (3:ℕ)^665*10000000 < 10000437*2^1054)
  have e := a.trans_lt (sub_lt_sub_right u 1)
  have f := b.trans_lt (sub_lt_sub_right v 1)
  push_cast at e f
  constructor <;> linarith only [e,f]

private theorem farey_gap {a s : ℕ} (sp : 0 < s) (short : s < 568)
    (lo : -(4/100000:ℝ) ≤ (s:ℝ)*log 2 - a*(log 3-log 2)) : 179*a ≤ 306*s := by
  have t : 1054*log 2-665*log 3 < 99996/100000-1 := by linarith only [gap389.1]
  have d : 1/3 ≤ log 3-log 2 := by
    have r := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2/3)
    rw [log_div (by norm_num) (by norm_num)] at r
    linarith
  by_contra! bad
  have le : 665*s ≤ 389*a := by omega
  by_cases h : 389 ≤ s
  · have v := mul_le_mul_of_nonneg_right (show 665*(s:ℝ) ≤ 389*a by exact_mod_cast le)
      (show 0 ≤ log 3-log 2 by linarith)
    linarith only [lo,v,mul_lt_mul_of_pos_left t (by positivity : (0:ℝ)<s),show (389:ℝ) ≤ s by exact_mod_cast h]
  have q : 665*s+1 ≤ 389*a := by omega
  have v := mul_le_mul_of_nonneg_right (show 665*(s:ℝ)+1 ≤ 389*a by exact_mod_cast q)
    (show 0 ≤ log 3-log 2 by linarith)
  linarith only [lo,v,d,mul_lt_mul_of_pos_left t (by positivity : (0:ℝ)<s),show (0:ℝ)<s by positivity]

private theorem short_gap_cost {s a : ℕ} (sp : 0<s) (short : s<568)
    (lo : -(4/100000:ℝ) ≤ (s:ℝ)*log 2-a*(log 3-log 2))
    (v : (s:ℝ)*log 2-a*(log 3-log 2) ≤ ((s:ℝ)+10)/200000) : False := by
  have u : 179*a ≤ 306*s := farey_gap sp short lo
  have t : 485*log 2-306*log 3 > 1/1000 := by linarith only [gap179.1]
  have d := mul_le_mul_of_nonneg_right (show 179*(a:ℝ) ≤ 306*s by exact_mod_cast u)
    (show 0 ≤ log 3-log 2 from sub_nonneg.mpr (log_le_log (by norm_num) (by norm_num)))
  by_cases big : 88 ≤ s
  · linarith only [v,d,mul_lt_mul_of_pos_left t (by positivity : (0:ℝ)<s),show (88:ℝ) ≤ s by exact_mod_cast big]
  have q : 179*a+1 ≤ 306*s := by omega
  have d' := mul_le_mul_of_nonneg_right (show 179*(a:ℝ)+1 ≤ 306*s by exact_mod_cast q)
    (show 0 ≤ log 3-log 2 from sub_nonneg.mpr (log_le_log (by norm_num) (by norm_num)))
  have r := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2/3)
  rw [log_div (by norm_num) (by norm_num)] at r
  linarith only [v,d',r,mul_lt_mul_of_pos_left t (by positivity : (0:ℝ)<s),show (0:ℝ)<s by positivity]

/-- 不要求命中末位：对数坐标相近的两个端点也不能短距离重现。 -/
theorem winner_close_dip {x o s y : ℕ} (p : Walk x o s y) (sp : 0 < s) (short : s < 568)
    (close : |winnerLog y-winnerLog x| ≤ 3/100000) : ∃ t ≤ 2*o+s, citer t x < 100000 := by
  by_contra! high
  obtain ⟨l₀,u₀⟩ := winner_segment p (by decide : 0 < 100000) high
  let a := 2*s-resets (o+s) x
  have e : (a:ℝ) = 2*s-(resets (o+s) x:ℝ) := by unfold a;rw [Nat.cast_sub (by have := reset_le_halves p;omega)];push_cast;rfl
  rw [← e] at l₀ u₀
  exact short_gap_cost (a:=a) sp short (by linarith only [l₀,(abs_le.mp close).2])
    (by linarith only [u₀,(abs_le.mp close).1])
#print axioms winner_close_dip

private theorem winner_lipschitz {x y : ℕ} (px : 0 < x) (py : 0 < y)
    (h : 100000*(x*J 3 y) ≤ 100000*(y*J 3 x)+6*(x*y)) :
    winnerLog y-winnerLog x ≤ 3/100000 := by
  have a : (J 3 x:ℝ) < x := by exact_mod_cast JosephusStep.J_lt 3 x px
  have b : (J 3 y:ℝ) < y := by exact_mod_cast JosephusStep.J_lt 3 y py
  have u : 0 < 3*(x:ℝ)-J 3 x := by linarith
  have v : 0 < 3*(y:ℝ)-J 3 y := by linarith
  have g := log_le_sub_one_of_pos (show (0:ℝ)<(y*(3*(x:ℝ)-J 3 x))/(x*(3*(y:ℝ)-J 3 y)) by positivity)
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at g
  have s : (y*(3*(x:ℝ)-J 3 x))/(x*(3*(y:ℝ)-J 3 y))-1 ≤ 3/100000 := by
    rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
    have t : 100000*((x:ℝ)*J 3 y) ≤ 100000*(y*(J 3 x:ℝ))+6*(x*(y:ℝ)) := by exact_mod_cast h
    linarith only [t,mul_lt_mul_of_pos_left b (by positivity : (0:ℝ)<x)]
  unfold winnerLog
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
  linarith only [g,s]

/-- 比例差至多 0.00006 即可，不必是末位获胜或同一名次。 -/
theorem ratio_close_dip {x o s y : ℕ} (p : Walk x o s y) (sp : 0 < s) (short : s < 568)
    (close : 50000*((x*J 3 y-y*J 3 x)+(y*J 3 x-x*J 3 y)) ≤ 3*(x*y)) :
    ∃ t ≤ 2*o+s, citer t x < 100000 := by
  by_contra! high
  have px : 0 < x := lt_of_lt_of_le (by decide : 0<100000) (high 0 (by omega))
  have py : 0 < y := p.standard.1 ▸ CycleMinimal.citer_pos _ px _
  have r := winner_lipschitz px py (by omega)
  have t := winner_lipschitz py px (by rw [mul_comm y x];omega)
  obtain ⟨i,le,h⟩ := winner_close_dip p sp short (abs_le.mpr ⟨by linarith,r⟩)
  exact h.not_ge (high i le)
#print axioms ratio_close_dip

/-- 前后末位的旧判据是比例判据的特例。 -/
theorem short_pair_dip {x o s y : ℕ} (p : Walk x o s y) (sp : 0 < s) (short : s < 568)
    (first : J 3 x = x-1) (last : J 3 y = y-1) : ∃ t ≤ 2*o+s, citer t x < 100000 := by
  by_contra! high
  have hx : 100000 ≤ x := high 0 (by omega)
  have hy := high (2*o+s) le_rfl
  rw [p.standard.1] at hy
  apply (ratio_close_dip p sp short ?_).elim
  · rintro t ⟨le,h⟩;exact h.not_ge (high t le)
  rw [first,last,Nat.mul_sub,Nat.mul_sub,mul_one,mul_one,mul_comm y x]
  have a := Nat.mul_le_mul_left x hy
  have b := Nat.mul_le_mul_right y hx
  rw [mul_comm x 100000] at a
  omega
#print axioms short_pair_dip


/-- 未命中 1 时，两个末位获胜点若跨越单独折半，至少跨越 568 次。 -/
theorem last_spacing568 {x o s y : ℕ} (p : Walk x o s y) (pos : 0 < x)
    (avoid : ∀ t, citer t x ≠ 1) (first : J 3 x = x-1) (last : J 3 y = y-1) :
    s = 0 ∨ 568 ≤ s := by
  by_contra! bad
  obtain ⟨t,_,small⟩ := short_pair_dip p (by omega) bad.2 first last
  exact small.not_ge (avoid100000 (CycleMinimal.citer_pos x pos t) (fun i => by rw [citer_add];exact avoid _))
#print axioms last_spacing568

/-- 从 x 到 2y 的轨道段，两端对应的 3x+1、3y+1 都是首位获胜时的间距。 -/
theorem first_spacing {x a s y : ℕ} (w : Walk x a s (2*y)) (pos : 0 < x)
    (avoid : ∀ t, citer t x ≠ 1) (first : J 3 (3*x+1) = 0) (last : J 3 (3*y+1) = 0) :
    568 ≤ s+1 := by
  have py : 0 < 2*y := w.standard.1 ▸ CycleMinimal.citer_pos _ pos _
  have v : Walk (2*x) a (s+1) (2*y) := .even (by omega) (by rw [show 2*x/2=x by omega];exact w)
  have no (t : ℕ) : citer t (2*x) ≠ 1 := by
    cases t with
    | zero => change 2*x ≠ 1;omega
    | succ t => rw [← citer_add,show citer 1 (2*x)=x by simp [citer,collatz]];exact avoid _
  exact (last_spacing568 v (by omega) no ((last_first pos).mpr first) ((last_first (by omega)).mpr last)).resolve_left (by omega)
#print axioms first_spacing

/-! ## 179 折半块的强制边界穿越 -/
/-- 每个 179 折半段，要么对数坐标下降，要么从最前端绕回最后端。 -/
theorem turn179 {x o y : ℕ} (w : Walk x o 179 y)
    (high : ∀ t ≤ 2*o+179, 100000 ≤ citer t x) :
    (resets (o+179) x=52 ∧ 21/200000 < winnerLog x-winnerLog y ∧ winnerLog x-winnerLog y < 12/10000) ∨
    (resets (o+179) x=51 ∧ 21/200000 < winnerLog x-winnerLog y+(log 3-log 2) ∧
      winnerLog x-winnerLog y+(log 3-log 2) < 12/10000) := by
  have px : 0<x := lt_of_lt_of_le (by decide : 0<100000) (high 0 (by omega))
  have py : 0<y := w.standard.1 ▸ CycleMinimal.citer_pos _ px _
  have a := winner_range px
  have b := winner_range py
  obtain ⟨l,u⟩ := winner_segment w (by decide : 0 < 100000) high
  norm_num at l u
  have d : 1/3 ≤ log 3-log 2 := by
    have r := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2/3)
    rw [log_div (by norm_num) (by norm_num)] at r
    linarith
  have lo : 51 ≤ resets (o+179) x := by
    by_contra! small
    have h := mul_le_mul_of_nonneg_right (show (resets (o+179) x:ℝ) ≤ 50 by exact_mod_cast (by omega : resets (o+179) x ≤ 50)) (show 0 ≤ log 3-log 2 by linarith)
    linarith only [h,l,d,a.1,b.2,gap179.2]
  have hi : resets (o+179) x ≤ 52 := by
    by_contra! big
    have h := mul_le_mul_of_nonneg_right (show (53:ℝ) ≤ resets (o+179) x by exact_mod_cast big) (show 0 ≤ log 3-log 2 by linarith)
    linarith only [h,u,a.2,b.1,gap179.1]
  rcases (show resets (o+179) x=52 ∨ resets (o+179) x=51 by omega) with h|h
  · left;refine ⟨h,?_⟩;rw [h] at l u;norm_num at l u;constructor <;> linarith only [l,u,gap179.1,gap179.2]
  · right;refine ⟨h,?_⟩;rw [h] at l u;norm_num at l u;constructor <;> linarith only [l,u,gap179.1,gap179.2]
#print axioms turn179

private theorem high_path {x : ℕ} (pos : 0 < x) (avoid : ∀ t, citer t x ≠ 1) (t : ℕ) :
    100000 ≤ citer t x :=
  avoid100000 (CycleMinimal.citer_pos _ pos t) (fun i => by rw [citer_add];exact avoid _)

/-- 只要没有到达 1，每 3300 个不重叠的 179 折半块中必有一次绕回。 -/
theorem forced_turn {x : ℕ} (pos : 0 < x) (avoid : ∀ t, citer t x ≠ 1) :
    ∃ j < 3300, ∃ a z b y, Walk x a (j*179) z ∧ Walk z b 179 y ∧
      winnerLog z < 12/10000 ∧ log 3-log 2-12/10000 < winnerLog y := by
  by_contra! bad
  have aux (j : ℕ) (le : j ≤ 3300) : ∃ a z, Walk x a (j*179) z ∧
      resets (a+j*179) x = j*52 := by
    induction j with
    | zero => exact ⟨0,x,by simpa using Walk.done x,by simp [resets]⟩
    | succ j ih =>
      obtain ⟨a,z,p,e⟩ := ih (by omega)
      obtain ⟨b,y,q⟩ := blocks 179 z
      have pz : 0 < z := p.standard.1 ▸ CycleMinimal.citer_pos _ pos _
      have py : 0 < y := q.standard.1 ▸ CycleMinimal.citer_pos _ pz _
      have high (t : ℕ) : 100000 ≤ citer t z := by
        rw [← p.standard.1,citer_add];exact high_path pos avoid _
      rcases turn179 q (fun t _ => high t) with h|h
      · rw [Nat.succ_mul]
        exact ⟨_,_,chain_walk p q,by rw [resets_add p q pos];omega⟩
      have r := bad j le a z b y p q (by linarith only [h.2.2,(winner_range py).2])
      linarith only [h.2.2,(winner_range pz).1,r]
  obtain ⟨a,z,p,e⟩ := aux 3300 le_rfl
  have pz : 0 < z := p.standard.1 ▸ CycleMinimal.citer_pos _ pos _
  have v := (winner_segment p (by decide : 0<100000) (fun t _ => high_path pos avoid t)).2
  rw [e] at v
  norm_num at v
  have d := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(3/2)^12/2^7)
  rw [log_div (by positivity) (by positivity),log_pow,log_pow,log_div (by norm_num) (by norm_num)] at d
  norm_num at d
  linarith only [v,(winner_range pos).2,(winner_range pz).1,gap179.1,d]
#print axioms forced_turn

private theorem winner_edges {x y : ℕ} (px : 0 < x) (py : 0 < y)
    (front : winnerLog x < 12/10000) (back : log 3-log 2-12/10000 < winnerLog y) :
    2500*J 3 x < 9*x ∧ 400*J 3 y > 399*y := by
  have a : (J 3 x:ℝ) < x := by exact_mod_cast JosephusStep.J_lt 3 x px
  have b : (J 3 y:ℝ) < y := by exact_mod_cast JosephusStep.J_lt 3 y py
  have u : 0 < 3*(x:ℝ)-J 3 x := by linarith
  have v : 0 < 3*(y:ℝ)-J 3 y := by linarith
  have g := log_le_sub_one_of_pos (show (0:ℝ)<(3*(x:ℝ)-J 3 x)/(3*x) by positivity)
  have h := log_le_sub_one_of_pos (show (0:ℝ)<(2*(y:ℝ))/(3*y-J 3 y) by positivity)
  rw [log_div (by positivity) (by positivity)] at g h
  unfold winnerLog at front back
  rw [log_mul (by norm_num) (by positivity)] at back h
  have l : 9988/10000 < (3*(x:ℝ)-J 3 x)/(3*x) := by linarith
  have r : 9988/10000 < (2*(y:ℝ))/(3*y-J 3 y) := by linarith
  rw [lt_div_iff₀ (by positivity)] at l r
  constructor
  · exact_mod_cast (show 2500*(J 3 x:ℝ) < 9*x by linarith)
  · exact_mod_cast (show 399*(y:ℝ) < 400*J 3 y by linarith)

/-- 在任意轨道尾部强制从前 0.36% 到后 0.25%，不要求轨道无重复。 -/
theorem edge_crossing {x : ℕ} (pos : 0 < x) (avoid : ∀ t, citer t x ≠ 1) (T : ℕ) :
    ∃ j < 3300, ∃ a z b y, Walk (citer T x) a (j*179) z ∧ Walk z b 179 y ∧
      100000 ≤ z ∧ 2500*J 3 z < 9*z ∧ 400*J 3 y > 399*y := by
  have pT := CycleMinimal.citer_pos x pos T
  have no (t : ℕ) : citer t (citer T x) ≠ 1 := by rw [citer_add];exact avoid _
  obtain ⟨j,h,a,z,b,y,p,q,u,v⟩ := forced_turn pT no
  have big : 100000 ≤ z := p.standard.1 ▸ high_path pT no _
  have pz : 0 < z := by omega
  have py : 0 < y := q.standard.1 ▸ CycleMinimal.citer_pos _ pz _
  exact ⟨j,h,a,z,b,y,p,q,big,winner_edges pz py u v⟩
#print axioms edge_crossing

theorem collatz_iff_edge_crossing :
    (∀ x : ℕ, 0 < x → ∃ t, citer t x = 1) ↔
    ∀ z b y, 100000 ≤ z → 2500*J 3 z < 9*z → Walk z b 179 y →
      400*J 3 y > 399*y → ∃ t, citer t z = 1 := by
  constructor
  · intro all z b y big _ _ _;exact all z (by omega)
  intro all x pos
  by_contra! avoid
  obtain ⟨j,_,a,z,b,y,p,q,big,u,v⟩ := edge_crossing pos avoid 0
  obtain ⟨t,e⟩ := all z b y big u q v
  apply avoid (t+(2*a+j*179))
  rw [← citer_add]
  change Walk x a (j*179) z at p
  rw [p.standard.1,e]
#print axioms collatz_iff_edge_crossing

private theorem turn_floor {x o y : ℕ} (p : Walk x o 179 y) (run : FloorRun x 179) :
    resets (o+179) x < 52 := by
  rw [run 179 le_rfl _ _ p]
  have hp := rate_pos
  apply (Nat.floor_lt (by positivity)).mpr
  have d : 0 < log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  unfold resetRate;push_cast;field_simp;linarith only [gap179.1]


private theorem high_ladder (k L T : ℕ) (kp : 0 < k) :
    ∃ x ≥ L, ∃ y, 100000 ≤ x ∧ FloorRun x k ∧ Walk x (2*k) k y ∧
      (∀ t ≤ 2*(2*k)+k, 100000 ≤ citer t x) ∧ ∀ t, 0 < t → t ≤ T → x < citer t x := by
  let M := 8^(k+T)
  have large : 8 ≤ M := Nat.pow_le_pow_right (by decide : 0<8) (by omega : 1≤k+T)
  obtain ⟨x,big,px,run,rem⟩ := run_residue k M (M-5) (L+100000) (by omega) (by omega)
  have fac : M ∣ x+5 := by
    refine ⟨x/M+1,?_⟩
    rw [mul_add,mul_one]
    have := Nat.mod_add_div x M
    omega
  have up := tall_prefix (k:=k+T) fac
  obtain ⟨y,p,_⟩ := ladder (k:=k) (dvd_trans (pow_dvd_pow 8 (by omega : k≤k+T)) fac)
  have py : 0 < y := p.standard.1 ▸ CycleMinimal.citer_pos _ px _
  have high (t : ℕ) (h : t ≤ 2*(2*k)+k) : 100000 ≤ citer t x := by
    by_cases e : t=0
    · subst t;change 100000 ≤ x;omega
    have := up t (by omega) (by omega)
    omega
  exact ⟨x,by omega,y,by omega,run,p,high,fun t ht le => up t ht (by omega)⟩

/-- 窄边界穿越不能保证在任意预设观察期内下降。 -/
theorem edge_delay (L T : ℕ) : ∃ x ≥ L, ∃ y, 100000 ≤ x ∧ 2500*J 3 x < 9*x ∧
    Walk x (2*179) 179 y ∧ 400*J 3 y > 399*y ∧ ∀ t, 0 < t → t ≤ T → x < citer t x := by
  obtain ⟨x,big,y,hx,run,p,high,up⟩ := high_ladder 179 L T (by decide)
  have px : 0 < x := by omega
  have py : 0 < y := p.standard.1 ▸ CycleMinimal.citer_pos _ px _
  have h := (turn179 p high).resolve_left (fun r => (turn_floor p run).ne r.1)
  have u := winner_edges px py (by linarith only [h.2.2,(winner_range py).2]) (by linarith only [h.2.2,(winner_range px).1])
  exact ⟨x,big,y,hx,u.1,p,u.2,up⟩
#print axioms edge_delay

/-! ## 高位短片段的严格排序与闭路整数坐标 -/

/-- 不限制长度：若高位片段未下降，奇数轮数必须严格高于 306/179 斜率。 -/
theorem growth_cone {x o s y : ℕ} (p : Walk x o s y) (sp : 0 < s)
    (high : ∀ t ≤ 2*o+s, 100000 ≤ citer t x) (rise : x ≤ y) : 306*s < 179*o := by
  have g := log_shift_half p (by decide : 0<100000) high
  have r := log_le_log (by positivity) (show (x:ℝ)+1 ≤ y+1 by exact_mod_cast Nat.add_le_add_right rise 1)
  by_contra! bad
  have d := mul_le_mul_of_nonneg_right (show 179*(o:ℝ) ≤ 306*s by exact_mod_cast bad)
    (show 0 ≤ log 3-log 2 from sub_nonneg.mpr (log_le_log (by norm_num) (by norm_num)))
  linarith only [g,r,d,mul_lt_mul_of_pos_left gap179.1 (by positivity : (0:ℝ)<s),show (0:ℝ)<s by positivity]
#print axioms growth_cone


/-- 高位片段中，名义倍率小于一但终点未下降，计数必落在两个基向量的正锥中。 -/
theorem mismatch_lattice {x o s y : ℕ} (p : Walk x o s y) (sp : 0 < s)
    (high : ∀ t ≤ 2*o+s, 100000 ≤ citer t x) (rise : x ≤ y) (contract : 3^o < 2^(o+s)) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u < 16*v ∧ 2*v < 47*u ∧ s=179*u+389*v ∧ o=306*u+665*v := by
  have lo := growth_cone p sp high rise
  have g := log_le_log (by positivity) (show (3:ℝ)^o ≤ 2^(o+s) by exact_mod_cast contract.le)
  have t := log_shift_half p (by decide : 0<100000) high
  have r := log_le_log (by positivity) (show (x:ℝ)+1 ≤ y+1 by exact_mod_cast Nat.add_le_add_right rise 1)
  rw [log_pow,log_pow] at g
  push_cast at g
  have hi : 389*o < 665*s := by
    suffices 389*(o:ℝ) < 665*s by exact_mod_cast this
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ log 3-log 2 from sub_nonneg.mpr (log_le_log (by norm_num) (by norm_num)))
    linarith only [g,mul_lt_mul_of_pos_left gap389.1 (by positivity : (0:ℝ)<s),show (0:ℝ)<s by positivity]
  let u := 665*s-389*o
  let v := 179*o-306*s
  have up : 0 < u := by unfold u;omega
  have vp : 0 < v := by unfold v;omega
  have se : s=179*u+389*v := by unfold u v;omega
  have oe : o=306*u+665*v := by unfold u v;omega
  rw [se,oe] at t g
  push_cast at t g
  have r : u < 16*v := by
    suffices (u:ℝ) < 16*v by exact_mod_cast this
    linarith only [t,r,mul_lt_mul_of_pos_left gap179.1 (by positivity : (0:ℝ)<u),mul_lt_mul_of_pos_left gap389.2 (by positivity : (0:ℝ)<v),show (0:ℝ)<v by positivity]
  have l : 2*v < 47*u := by
    suffices 2*(v:ℝ) < 47*u by exact_mod_cast this
    linarith only [g,mul_lt_mul_of_pos_left gap179.2 (by positivity : (0:ℝ)<u),mul_lt_mul_of_pos_left gap389.1 (by positivity : (0:ℝ)<v),show (0:ℝ)<u by positivity]
  exact ⟨u,v,up,vp,r,l,se,oe⟩
#print axioms mismatch_lattice
/-- 闭路的两种整数坐标：正系数的相邻 Farey 基底。 -/
theorem cycle_lattice {x o s : ℕ} (p : Walk x o s x) (sp : 0 < s)
    (high : ∀ t ≤ 2*o+s, 100000 ≤ citer t x) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u < 16*v ∧ 2*v < 47*u ∧ s=179*u+389*v ∧ o=306*u+665*v ∧
      resets (o+s) x = 52*u+113*v ∧ 2*o+s=791*u+1719*v := by
  have px : 0 < x := lt_of_lt_of_le (by decide : 0<100000) (high 0 (by omega))
  have b := (walk_bounds p).1
  have e := Nat.le_of_mul_le_mul_right b px
  have strict : 3^o < 2^(o+s) := by
    apply e.lt_of_ne
    intro eq
    have odd : (3^o)%2=1 := by rw [Nat.pow_mod];simp
    rw [eq,show o+s=o+s-1+1 by omega,pow_succ] at odd
    omega
  obtain ⟨u,v,up,vp,r,l,se,oe⟩ := mismatch_lattice p sp high le_rfl strict
  have idx := index_balance p px
  exact ⟨u,v,up,vp,r,l,se,oe,by omega,by omega⟩
#print axioms cycle_lattice

/-- 对所有短窗口，真实升降与忽略加一项的倍率方向一致，且有统一间隔。 -/
theorem short_size {x o s y : ℕ} (p : Walk x o s y) (sp : 0 < s) (short : s < 568)
    (high : ∀ t ≤ 2*o+s, 100000 ≤ citer t x) :
    (179*o ≤ 306*s ∧ 8001*(y+1) < 8000*(x+1)) ∨
    (665*s ≤ 389*o ∧ 25001*x < 25000*y) := by
  have px : 0 < x := lt_of_lt_of_le (by decide : 0<100000) (high 0 (by omega))
  have py : 0 < y := p.standard.1 ▸ CycleMinimal.citer_pos _ px _
  by_cases small : 179*o ≤ 306*s
  · refine Or.inl ⟨small,?_⟩
    have g := log_shift_half p (by decide : 0<100000) high
    have d := mul_le_mul_of_nonneg_right (show 179*(o:ℝ) ≤ 306*s by exact_mod_cast small)
      (show 0 ≤ log 3-log 2 from sub_nonneg.mpr (log_le_log (by norm_num) (by norm_num)))
    have a := log_le_sub_one_of_pos (show (0:ℝ)<8001/8000 by norm_num)
    rw [log_div (by norm_num) (by norm_num)] at a
    suffices (8001:ℝ)*(y+1)<8000*(x+1) by exact_mod_cast this
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by norm_num) (by positivity),log_mul (by norm_num) (by positivity)]
    have t := mul_lt_mul_of_pos_left gap179.1 (by positivity : (0:ℝ)<s)
    by_cases big : 179 ≤ s
    · linarith only [a,g,d,t,show (179:ℝ) ≤ s by exact_mod_cast big]
    have q : 179*o+1 ≤ 306*s := by omega
    have j := mul_le_mul_of_nonneg_right (show 179*(o:ℝ)+1 ≤ 306*s by exact_mod_cast q)
      (show 0 ≤ log 3-log 2 from sub_nonneg.mpr (log_le_log (by norm_num) (by norm_num)))
    have r := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2/3)
    rw [log_div (by norm_num) (by norm_num)] at r
    linarith only [a,g,j,t,r,show (0:ℝ)<s by positivity]
  refine Or.inr ⟨by omega,?_⟩
  have v := lt_of_not_ge (mt (farey_gap (a:=o) sp short) small)
  have g := log_le_log (by positivity) (show (3:ℝ)^o*x ≤ 2^(o+s)*y by exact_mod_cast (walk_bounds p).1)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow,log_pow] at g
  push_cast at g
  have a := log_le_sub_one_of_pos (show (0:ℝ)<25001/25000 by norm_num)
  rw [log_div (by norm_num) (by norm_num)] at a
  suffices (25001:ℝ)*x<25000*y by exact_mod_cast this
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by norm_num) (by positivity),log_mul (by norm_num) (by positivity)]
  linarith only [a,g,v]
#print axioms short_size

/-- 每个高位短窗口的数值方向，由约瑟夫指标和重置次数决定。 -/
theorem short_direction {x o s y : ℕ} (p : Walk x o s y) (sp : 0 < s) (short : s < 568)
    (high : ∀ t ≤ 2*o+s, 100000 ≤ citer t x) :
    (x < y ↔ 389*(dfind 3 (2*x)+resets (o+s) x) ≤ 389*dfind 3 (2*y)+113*s) ∧
    (y < x ↔ 179*dfind 3 (2*y)+52*s ≤ 179*(dfind 3 (2*x)+resets (o+s) x)) := by
  have px : 0 < x := lt_of_lt_of_le (by decide : 0<100000) (high 0 (by omega))
  have h := index_balance p px
  rcases short_size p sp short high with v|v <;> omega
#print axioms short_direction

/-- 179 次单独折半时，上升分支至少增长 49.84%。 -/
theorem size179 {x o y : ℕ} (p : Walk x o 179 y)
    (high : ∀ t ≤ 2*o+179, 100000 ≤ citer t x) :
    (o ≤ 306 ∧ 8001*(y+1) < 8000*(x+1)) ∨ (307 ≤ o ∧ 14984*x < 10000*y) := by
  have px : 0 < x := lt_of_lt_of_le (by decide : 0<100000) (high 0 (by omega))
  rcases short_size p (by decide) (by decide) high with v|v
  · exact Or.inl ⟨by omega,v.2⟩
  have small : ¬o ≤ 306 := by omega
  refine Or.inr ⟨by omega,?_⟩
  obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le (by omega : 307 ≤ o)
  have u := (walk_bounds p).1
  rw [h,show 307+k+179=486+k by omega,pow_add,pow_add] at u
  have t : 14984*2^486 < 10000*3^307 := by decide +kernel
  apply Nat.lt_of_mul_lt_mul_left (a:=2^486*2^k)
  have a := Nat.mul_lt_mul_of_pos_right t (by positivity : 0 < 2^k*x)
  have b := Nat.mul_le_mul_left (10000*3^307) (Nat.mul_le_mul_right x (Nat.pow_le_pow_left (by decide : 2 ≤ 3) k))
  have u₁ := Nat.mul_le_mul_left 10000 u
  calc
    _ = 14984*2^486*(2^k*x) := by ac_rfl
    _ < 10000*3^307*(2^k*x) := a
    _ ≤ 10000*3^307*(3^k*x) := b
    _ = 10000*(3^307*3^k*x) := by ac_rfl
    _ ≤ 10000*(2^486*2^k*y) := u₁
    _ = _ := by ac_rfl
#print axioms size179

/-- 任意标准闭路（无需预设奇数起点）的返回时间与重置总数。 -/
theorem return_lattice {x n : ℕ} (pos : 0 < x) (avoid : ∀ t, citer t x ≠ 1)
    (np : 0 < n) (back : citer n x=x) :
    ∃ u v i : ℕ, 0 < u ∧ 0 < v ∧ u < 16*v ∧ 2*v < 47*u ∧ n=791*u+1719*v ∧
      Walk (citer i x) (306*u+665*v) (179*u+389*v) (citer i x) ∧
      resets (485*u+1054*v) (citer i x) = 52*u+113*v := by
  have ex (z : ℕ) (p : 0<z) : ∃ i, citer i z%2=1 := by
    induction z using Nat.strong_induction_on with
    | _ z ih =>
      by_cases odd : z%2=1
      · exact ⟨0,odd⟩
      obtain ⟨i,h⟩ := ih (z/2) (by omega) (by omega)
      exact ⟨i+1,by rw [← citer_add,show citer 1 z=z/2 by simp [citer,collatz,show z%2=0 by omega]];exact h⟩
  obtain ⟨i,odd⟩ := ex x pos
  have ret : citer n (citer i x) = citer i x := by rw [citer_add,Nat.add_comm,← citer_add,back]
  obtain ⟨o,s,p,e⟩ := odd_end_walk n (citer i x) (by rw [ret];exact odd)
  rw [ret] at p
  have hi (t : ℕ) : 100000 ≤ citer t (citer i x) := by rw [citer_add];exact high_path pos avoid _
  have sp : 0<s := by
    by_contra! h
    have := index_balance p (CycleMinimal.citer_pos x pos i)
    omega
  obtain ⟨u,v,up,vp,r,l,se,oe,m,t⟩ := cycle_lattice p sp (fun t _ => hi t)
  refine ⟨u,v,i,up,vp,r,l,by omega,by rwa [← oe,← se],?_⟩
  rw [show 485*u+1054*v=o+s by omega];exact m
#print axioms return_lattice

/-- 返回时间的前两个可能区间之间有空档；不主张端点真的可实现。 -/
theorem return_gap {x n : ℕ} (pos : 0 < x) (avoid : ∀ t, citer t x ≠ 1)
    (np : 0 < n) (back : citer n x=x) :
    n=2510 ∨ n=3301 ∨ n=4092 ∨ n=4229 ∨ 4883 ≤ n := by
  obtain ⟨u,v,i,up,vp,_,_,e,_⟩ := return_lattice pos avoid np back
  by_cases large : 4883 ≤ n
  · exact Or.inr (Or.inr (Or.inr (Or.inr large)))
  have : v ≤ 2 := by omega
  interval_cases v <;> omega
#print axioms return_gap

/-- 未命中时，短窗口的严格排序只由两种步数决定。 -/
theorem short_rank {x o s y : ℕ} (p : Walk x o s y) (pos : 0 < x)
    (avoid : ∀ t, citer t x ≠ 1) (sp : 0 < s) (short : s < 568) :
    (x < y ↔ 665*s ≤ 389*o) ∧ (y < x ↔ 179*o ≤ 306*s) ∧
    (8001*(y+1)<8000*(x+1) ∨ 25001*x<25000*y) := by
  rcases short_size p sp short (fun t _ => high_path pos avoid t) with h|h <;> omega
#print axioms short_rank

/-! ## 永久正倍率点与约瑟夫指标屏障 -/

/-- 所有非空前缀的乘法系数都严格大于 1。 -/
def PureGain (x : ℕ) : Prop := ∀ n : ℕ, 0<n → 2^countEven n x < 3^countOdd n x

private theorem gain_strict {x : ℕ} (pos : 0<x) (gain : PureGain x) (n : ℕ) (np : 0<n) :
    x < citer n x := by
  apply Nat.lt_of_mul_lt_mul_left (a:=2^countEven n x)
  rw [iterate_cOf]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (gain n np) pos) (Nat.le_add_right _ _)


/-- 标准步净倍率，仅作证明坐标。 -/
noncomputable def coeff (x t : ℕ) : ℝ := (3:ℝ)^countOdd t x / 2^countEven t x

private theorem coeff_add (x i n : ℕ) : coeff x (i+n) = coeff x i * coeff (citer i x) n := by
  have e : countEven (i+n) x = countEven i x + countEven n (citer i x) := by
    have := count_add x (i+n);have := count_add x i;have := count_add (citer i x) n
    have := odd_partition x i n;omega
  unfold coeff
  rw [odd_partition,e,pow_add,pow_add,mul_div_mul_comm]

private theorem gain_iff_coeff (x : ℕ) : PureGain x ↔ ∀ n : ℕ, 0<n → 1 < coeff x n := by
  unfold PureGain coeff
  simp only [one_lt_div (by positivity : (0:ℝ)<2^countEven _ x)]
  norm_cast


private theorem coeff_strict {x n : ℕ} (np : 0<n) (h : 1 ≤ coeff x n) : 1 < coeff x n := by
  unfold coeff at h ⊢
  rw [one_lt_div (by positivity)]
  rw [one_le_div (by positivity)] at h
  apply h.lt_of_ne
  intro e
  have eq : (2:ℕ)^countEven n x = 3^countOdd n x := by exact_mod_cast e
  have odd' : (3^countOdd n x)%2=1 := by rw [Nat.pow_mod];simp
  rw [← eq] at odd'
  cases k : countEven n x with
  | zero =>
    rw [k,pow_zero] at eq
    have g := count_add x n
    exact (one_lt_pow₀ (by decide : (1:ℕ)<3) (by omega : countOdd n x ≠ 0)).ne eq
  | succ u => rw [k,pow_succ] at odd';omega

private theorem coeff_min {x : ℕ} (pos : 0<x) (inj : Function.Injective fun t => citer t x)
    (N : ℕ) : ∃ i ≥ N, PureGain (citer i x) ∧ ∀ n ≥ N, coeff x i ≤ coeff x n := by
  let f := coeff x
  obtain ⟨C,hC⟩ := exists_nat_gt (f N)
  obtain ⟨B,hB⟩ := escape x pos inj C
  have high (t : ℕ) (ht : B ≤ t) : f N < f t := by
    refine hC.trans ?_
    unfold f coeff
    rw [lt_div_iff₀ (by positivity)]
    exact_mod_cast hB t ht
  have nb : N < B := by by_contra! bad;exact (high N bad).false
  obtain ⟨i,hi,best⟩ := exists_min_image (Ico N B) f (by exact ⟨N,mem_Ico.mpr ⟨le_rfl,nb⟩⟩)
  have lo := (mem_Ico.mp hi).1
  have least (t : ℕ) (ht : N ≤ t) : coeff x i ≤ coeff x t := by
    by_cases small : t<B
    · exact best _ (mem_Ico.mpr ⟨ht,small⟩)
    exact (best N (mem_Ico.mpr ⟨le_rfl,nb⟩)).trans (high _ (by omega)).le
  refine ⟨i,lo,?_,least⟩
  intro n np
  have le := least (i+n) (by omega)
  rw [coeff_add] at le
  have h : 1 ≤ coeff (citer i x) n := le_of_mul_le_mul_left (by simpa only [mul_one] using le) (by unfold coeff;positivity : 0 < coeff x i)
  have t := coeff_strict np h
  unfold coeff at t
  rw [one_lt_div (by positivity)] at t
  exact_mod_cast t

#print axioms coeff_min


/-- 轨道无界当且仅当任意晚都能重新选到永久正倍率起点。 -/
theorem unbounded_iff_gain_tail {x : ℕ} (pos : 0 < x) :
    (¬ ∃ C, ∀ t, citer t x ≤ C) ↔ ∀ N, ∃ i ≥ N, PureGain (citer i x) := by
  constructor
  · intro h N
    obtain ⟨i,le,g,_⟩ := coeff_min pos (by by_contra ne;exact h (PeriodBridge.bounded_of_repeat ne)) N
    exact ⟨i,le,g⟩
  intro all
  rintro ⟨C,cap⟩
  have aux (k : ℕ) : ∃ i, k ≤ citer i x ∧ PureGain (citer i x) := by
    induction k with
    | zero => obtain ⟨i,_,h⟩ := all 0;exact ⟨i,Nat.zero_le _,h⟩
    | succ k ih =>
      obtain ⟨i,le,h⟩ := ih
      obtain ⟨j,lt,g⟩ := all (i+1)
      have v := gain_strict (CycleMinimal.citer_pos _ pos _) h (j-i) (by omega)
      rw [citer_add,Nat.sub_add_cancel (by omega : i≤j)] at v
      exact ⟨j,by omega,g⟩
  obtain ⟨i,h,_⟩ := aux (C+1)
  exact (cap i).not_gt h
#print axioms unbounded_iff_gain_tail

/-- 从无限正倍率起点出发，每段都有奇数轮计数的精确下界。 -/
theorem gain_count {x o s y : ℕ} (p : Walk x o s y) (sp : 0<s) (gain : PureGain x) :
    2^(o+s) < 3^o := by
  have h := gain (2*o+s) (by omega)
  have e : countEven (2*o+s) x=o+s := by have := count_add x (2*o+s);have := p.standard.2;omega
  rwa [p.standard.2,e] at h
#print axioms gain_count


/-- 高度坐标必须覆盖重置的全部超额；没有取整损失。 -/
theorem gain_barrier {x o s y : ℕ} (p : Walk x o s y) (pos : 0 < x) (sp : 0 < s) :
    2^(o+s) < 3^o ↔ dfind 3 (2*x) + resets (o+s) x ≤ dfind 3 (2*y) + ⌊resetRate*s⌋₊ := by
  have b := index_balance p pos
  have d : 0 < log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have eq : resetRate*(log 3-log 2)=2*(log 3-log 2)-log 2 := by unfold resetRate;field_simp
  have ne := rate_nonintegral sp
  have id : 2^(o+s) < 3^o ↔ 2*(s:ℝ) < o+resetRate*s := by
    rw [show (2:ℕ)^(o+s)<3^o ↔ (2:ℝ)^(o+s)<3^o by norm_cast,
      ← log_lt_log_iff (by positivity) (by positivity),log_pow,log_pow,Nat.cast_add]
    conv_rhs => rw [← mul_lt_mul_iff_of_pos_right d]
    constructor <;> intro h <;> linarith only [h,congrArg (fun z : ℝ => z*s) eq]
  rw [id]
  constructor
  · intro h
    by_contra! bad
    have v : (o:ℝ)+⌊resetRate*s⌋₊+1 ≤ 2*s := by exact_mod_cast (show o+⌊resetRate*s⌋₊+1 ≤ 2*s by omega)
    linarith only [v,h,Nat.lt_floor_add_one (resetRate*s)]
  intro h
  have v : 2*(s:ℝ) ≤ o+⌊resetRate*s⌋₊ := by exact_mod_cast (show 2*s ≤ o+⌊resetRate*s⌋₊ by omega)
  linarith
#print axioms gain_barrier


/-- 整数屏障只需在包含单独折半的窗口检查。 -/
def IndexBarrier (x : ℕ) : Prop := ∀ o s y, Walk x o s y → 0 < s →
  dfind 3 (2*x) + resets (o+s) x ≤ dfind 3 (2*y) + ⌊resetRate*s⌋₊



private theorem trim_walk (n x : ℕ) :
    (∃ o s y, Walk x o s y ∧ 2*o+s=n) ∨
    (∃ o s y, Walk x o s y ∧ 2*o+s+1=n ∧ y%2=1) := by
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    cases n with
    | zero => exact Or.inl ⟨0,0,x,.done _,rfl⟩
    | succ n =>
      by_cases e : x%2=0
      · rcases ih n (by omega) (x/2) with ⟨o,s,y,p,h⟩|⟨o,s,y,p,h,g⟩
        · exact Or.inl ⟨o,s+1,y,.even e p,by omega⟩
        · exact Or.inr ⟨o,s+1,y,.even e p,by omega,g⟩
      have a : x%2=1 := by omega
      cases n with
      | zero => exact Or.inr ⟨0,0,x,.done _,rfl,a⟩
      | succ n =>
        rcases ih n (by omega) ((3*x+1)/2) with ⟨o,s,y,p,h⟩|⟨o,s,y,p,h,g⟩
        · exact Or.inl ⟨o+1,s,y,.odd a p,by omega⟩
        · exact Or.inr ⟨o+1,s,y,.odd a p,by omega,g⟩

theorem barrier_iff_gain {x : ℕ} (pos : 0<x) : IndexBarrier x ↔ PureGain x := by
  constructor
  · intro bar n hn
    have h {o s y : ℕ} (p : Walk x o s y) (np : 0 < 2*o+s) :
        2^countEven (2*o+s) x < 3^countOdd (2*o+s) x := by
      have e : countEven (2*o+s) x=o+s := by have := count_add x (2*o+s);have := p.standard.2;omega
      rw [e,p.standard.2]
      by_cases sp : 0 < s
      · exact (gain_barrier p pos sp).mpr (bar _ _ _ p sp)
      rw [show s=0 by omega,add_zero]
      exact pow_lt_pow_left₀ (by decide) (by decide) (by omega)
    rcases trim_walk n x with ⟨o,s,y,p,rfl⟩|⟨o,s,y,p,rfl,odd⟩
    · exact h p hn
    by_cases e : 2*o+s=0
    · have u := p.standard.1
      rw [e] at u ⊢
      change x=y at u
      subst y
      simp [countEven,countOdd,show x%2≠0 by omega]
    have a := odd_partition x (2*o+s) 1
    rw [p.standard.1,show countOdd 1 y=1 by simp [countOdd,show y%2≠0 by omega]] at a
    have b : countEven (2*o+s+1) x=countEven (2*o+s) x := by
      have := count_add x (2*o+s+1);have := count_add x (2*o+s);omega
    rw [a,b,pow_succ]
    have := h p (by omega)
    omega
  intro g o s y p sp
  exact (gain_barrier p pos sp).mp (gain_count p sp g)
#print axioms barrier_iff_gain


/-- 只要有一个永久正倍率起点，该轨道就不可能有界。 -/
theorem gain_unbounded {x : ℕ} (pos : 0 < x) (gain : PureGain x) :
    ¬ ∃ C, ∀ t, citer t x ≤ C := by
  rintro ⟨C,cap⟩
  obtain ⟨o,s,y,w,h⟩ := (bounded_iff_positive_excess pos).mp ⟨C,cap⟩ (dfind 3 (2*C):ℝ)
  have le : y ≤ C := w.standard.1 ▸ cap _
  have i : dfind 3 (2*y) ≤ dfind 3 (2*C) := by
    by_contra! lt
    have := dfind_min 3 (2*y) _ lt
    have := dfind_spec 3 (2*C) (by decide)
    omega
  have u := index_balance w pos
  have sp : 0 < s := by
    by_contra! small
    have v : resets (o+s) x ≤ dfind 3 (2*C) := by omega
    rw [show s=0 by omega,Nat.cast_zero,mul_zero,sub_zero] at h
    rw [show s=0 by omega] at v
    exact h.not_ge (by exact_mod_cast v)
  have g := log_lt_log (by positivity) (show (2:ℝ)^(o+s) < 3^o by exact_mod_cast gain_count w sp gain)
  rw [log_pow,log_pow] at g
  push_cast at g
  have d : 0 < log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have t : (resets (o+s) x:ℝ)+o ≤ dfind 3 (2*C)+2*(s:ℝ) := by exact_mod_cast (show resets (o+s) x+o ≤ dfind 3 (2*C)+2*s by omega)
  unfold resetRate at h
  field_simp at h
  linarith only [g,h,mul_le_mul_of_nonneg_right t d.le]
#print axioms gain_unbounded


/-- 无界当且仅当轨道中存在一个从不穿破整数屏障的点。 -/
theorem unbounded_iff_barrier {x : ℕ} (pos : 0 < x) :
    (¬ ∃ C, ∀ t, citer t x ≤ C) ↔ ∃ i, IndexBarrier (citer i x) := by
  constructor
  · intro h
    obtain ⟨i,_,g⟩ := (unbounded_iff_gain_tail pos).mp h 0
    exact ⟨i,(barrier_iff_gain (CycleMinimal.citer_pos _ pos _)).mpr g⟩
  rintro ⟨i,b⟩ ⟨C,h⟩
  have p := CycleMinimal.citer_pos x pos i
  exact gain_unbounded p ((barrier_iff_gain p).mp b) ⟨C,fun t => by rw [citer_add];exact h _⟩
#print axioms unbounded_iff_barrier

/-- 分离两类障碍：无需由一次倍率收缩直接推出实际下降。 -/
theorem collatz_iff_barrier :
    (∀ x : ℕ, 0 < x → ∃ t, citer t x = 1) ↔
    (∀ m d : ℕ, 0 < m → 0 < d → citer d m = m → ∃ k, citer k m = 1) ∧
    (∀ x : ℕ, 0 < x → ¬ IndexBarrier x) := by
  constructor
  · intro all
    refine ⟨fun m _ p _ _ => all m p,?_⟩
    intro x p b
    have g := (barrier_iff_gain p).mp b
    obtain ⟨t,h⟩ := all x p
    have e : citer (3+t) x = 1 := by rw [← citer_add,h];decide
    have := gain_strict p g (3+t) (by omega)
    omega
  rintro ⟨cycles,no⟩ x p
  have bounded : ∃ C, ∀ t, citer t x ≤ C := by
    by_contra ne
    obtain ⟨i,b⟩ := (unbounded_iff_barrier p).mp ne
    exact no _ (CycleMinimal.citer_pos _ p _) b
  obtain ⟨C,h⟩ := bounded
  obtain ⟨i,d,hd,back⟩ := CollatzBoundedOrbit.bounded_orbit_has_cycle x C h
  obtain ⟨k,hit⟩ := cycles _ d (CycleMinimal.citer_pos x p i) hd back
  exact ⟨k+i,by rw [← citer_add,hit]⟩
#print axioms collatz_iff_barrier


private theorem gain_odd {x : ℕ} (gain : PureGain x) : x%2=1 := by
  by_contra! ne
  have h := gain 1 (by decide)
  norm_num [countEven,countOdd,show x%2=0 by omega] at h

/-- 下一个永久正倍率点是所有正时刻中的倍率最低点。 -/
theorem next_gain {x : ℕ} (pos : 0 < x) (gain : PureGain x) :
    ∃ j > 0, PureGain (citer j x) ∧ (∀ n, 0<n → n<j → ¬PureGain (citer n x)) ∧
      (∀ n > 0, coeff x j ≤ coeff x n) ∧ 1 < coeff x j ∧ coeff x j ≤ 3/2 := by
  have inj : Function.Injective fun t => citer t x := by
    by_contra ne;exact gain_unbounded pos gain (PeriodBridge.bounded_of_repeat ne)
  obtain ⟨j,jp,h,m⟩ := coeff_min pos inj 1
  have odd := gain_odd gain
  have e : coeff x 2 = 3/2 := by
    have g : collatz x%2=0 := by rw [collatz_odd odd];omega
    simp [coeff,countEven,countOdd,g,show x%2≠0 by omega]
  refine ⟨j,jp,h,?_,m,(gain_iff_coeff x).mp gain j jp,(m 2 (by decide)).trans e.le⟩
  intro n np lt bad
  have t := (gain_iff_coeff _).mp bad (j-n) (by omega)
  have v := mul_lt_mul_of_pos_left t (by unfold coeff;positivity : 0<coeff x n)
  rw [mul_one,← coeff_add,Nat.add_sub_of_le lt.le] at v
  exact v.not_ge (m n np)
#print axioms next_gain



/-- 第一次回到永久正倍率集合，必使整数屏障取等号（纯奇数轮除外）。 -/
theorem next_contact {x : ℕ} (pos : 0 < x) (gain : PureGain x) :
    ∃ o s y, 0 < 2*o+s ∧ Walk x o s y ∧ PureGain y ∧
      (∀ n, 0<n → n<2*o+s → ¬PureGain (citer n x)) ∧
      ((s=0 ∧ o=1) ∨ (0<s ∧ o+⌊resetRate*s⌋₊=2*s ∧
        dfind 3 (2*x)+resets (o+s) x = dfind 3 (2*y)+⌊resetRate*s⌋₊)) := by
  obtain ⟨j,jp,h,first,_,_,up⟩ := next_gain pos gain
  obtain ⟨o,s,w,e⟩ := odd_end_walk j x (gain_odd h)
  subst j
  refine ⟨o,s,_,jp,w,h,first,?_⟩
  have ev : countEven (2*o+s) x=o+s := by have := count_add x (2*o+s);have := w.standard.2;omega
  unfold coeff at up
  rw [w.standard.2,ev,div_le_div_iff₀ (by positivity) (by norm_num)] at up
  have g := log_le_log (by positivity) up
  rw [log_mul (by positivity) (by norm_num),log_mul (by norm_num) (by positivity),log_pow,log_pow] at g
  push_cast at g
  have d : 0 < log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have eq : resetRate*(log 3-log 2)=2*(log 3-log 2)-log 2 := by unfold resetRate;field_simp
  have le : (o:ℝ)+resetRate*s ≤ 2*s+1 := by
    apply le_of_mul_le_mul_right _ d
    linarith only [g,congrArg (fun z : ℝ => z*s) eq]
  by_cases sp : 0<s
  · right
    have a := (gain_barrier w pos sp).mp (gain_count w sp gain)
    have b := index_balance w pos
    have l := rate_nonintegral sp
    have u : o+⌊resetRate*s⌋₊ < 2*s+1 := by exact_mod_cast (show (o:ℝ)+⌊resetRate*s⌋₊ < 2*s+1 by linarith)
    omega
  left
  rw [show s=0 by omega] at le
  norm_num at le
  omega
#print axioms next_contact


/-- 从任何永久正倍率点开始，可抽出无限严格递增子序列，逐段倍率至多 3/2。 -/
theorem gain_chain {x : ℕ} (pos : 0<x) (gain : PureGain x) :
    ∃ t : ℕ → ℕ, t 0=0 ∧ StrictMono t ∧ StrictMono (fun k => citer (t k) x) ∧
    (∀ k, PureGain (citer (t k) x)) ∧
    (∀ k, 1 < coeff (citer (t k) x) (t (k+1)-t k) ∧
      coeff (citer (t k) x) (t (k+1)-t k) ≤ 3/2) ∧
    (∀ i, PureGain (citer i x) ↔ ∃ k, t k=i) := by
  let S := {i : ℕ // PureGain (citer i x)}
  have ex (i : S) : ∃ j > 0, PureGain (citer (i.val+j) x) ∧
      (∀ n, 0<n → n<j → ¬PureGain (citer (i.val+n) x)) ∧
      1 < coeff (citer i.val x) j ∧ coeff (citer i.val x) j ≤ 3/2 := by
    obtain ⟨j,jp,h,b,_,l,r⟩ := next_gain (CycleMinimal.citer_pos _ pos _) i.property
    refine ⟨j,jp,by rw [add_comm,← citer_add];exact h,?_,l,r⟩
    intro n np lt;rw [add_comm,← citer_add];exact b n np lt
  choose d hd using ex
  let step (i : S) : S := ⟨i.val+d i,(hd i).2.1⟩
  let seq (k : ℕ) := step^[k] (⟨0,gain⟩ : S)
  let t (k : ℕ) := (seq k).val
  have e (k : ℕ) : t (k+1)=t k+d (seq k) := by unfold t seq;rw [Function.iterate_succ_apply']
  have mono : StrictMono t := strictMono_nat_of_lt_succ (fun k => by rw [e];exact Nat.lt_add_of_pos_right (hd _).1)
  refine ⟨t,rfl,mono,strictMono_nat_of_lt_succ ?_,fun k => (seq k).property,?_,?_⟩
  · intro k
    change citer (t k) x < citer (t (k+1)) x
    rw [e,add_comm,← citer_add]
    exact gain_strict (CycleMinimal.citer_pos _ pos _) (seq k).property _ (hd _).1
  · intro k;rw [e,Nat.add_sub_cancel_left];exact (hd (seq k)).2.2.2
  intro i
  constructor
  · intro h
    obtain ⟨k,mem,best⟩ := exists_max_image ((range (i+1)).filter (fun n => t n ≤ i)) id
      (by exact ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.zero_le i⟩⟩)
    have le := (mem_filter.mp mem).2
    have lt : i < t (k+1) := by
      by_contra! bad
      have u : k+1 ≤ t (k+1) := mono.id_le (k+1)
      have v := best (k+1) (mem_filter.mpr ⟨mem_range.mpr (by omega),bad⟩)
      exact (Nat.lt_succ_self k).not_ge v
    refine ⟨k,?_⟩
    by_contra ne
    rw [e] at lt
    have v := (hd (seq k)).2.2.1 (i-t k) (by omega) (by omega)
    change ¬PureGain (citer (t k+(i-t k)) x) at v
    rw [Nat.add_sub_of_le le] at v
    exact v h
  rintro ⟨k,rfl⟩
  exact (seq k).property
#print axioms gain_chain


/-- 任意晚都有包含单独折半的首次接触，不可能永远只接一个奇数轮。 -/
theorem nontrivial_contacts {x : ℕ} (pos : 0<x) (gain : PureGain x) (N : ℕ) :
    ∃ i ≥ N, ∃ o s y, PureGain (citer i x) ∧ 0<s ∧ Walk (citer i x) o s y ∧ PureGain y ∧
      (∀ n, 0<n → n<2*o+s → ¬PureGain (citer n (citer i x))) ∧
      o+⌊resetRate*s⌋₊=2*s ∧
      dfind 3 (2*(citer i x))+resets (o+s) (citer i x) = dfind 3 (2*y)+⌊resetRate*s⌋₊ := by
  obtain ⟨i,hi,g⟩ := (unbounded_iff_gain_tail pos).mp (gain_unbounded pos gain) N
  by_contra! bad
  have aux (k : ℕ) : ∃ y, Walk (citer i x) k 0 y ∧ y=citer (2*k+i) x ∧ PureGain y := by
    induction k with
    | zero => exact ⟨_,.done _,by simp,g⟩
    | succ k ih =>
      obtain ⟨z,p,rfl,hz⟩ := ih
      obtain ⟨o,s,y,_,w,r,b,h⟩ := next_contact (CycleMinimal.citer_pos x pos (2*k+i)) hz
      rcases h with ⟨rfl,rfl⟩|⟨sp,a,e⟩
      · have u := w.standard.1
        rw [citer_add] at u
        exact ⟨y,chain_walk p w,by rw [show 2*(k+1)+i=2*1+0+(2*k+i) by omega,u],r⟩
      exact (bad _ (by omega : N≤2*k+i) o s y hz sp w r b a e).elim
  obtain ⟨y,w,_,_⟩ := aux (citer i x+1)
  obtain ⟨m,h,_⟩ := pure_entry w
  have p : 0<m := by by_contra! z;rw [show m=0 by omega,mul_zero] at h;omega
  have le := Nat.le_mul_of_pos_right (2^(citer i x+1)) p
  have t : citer i x+1 < 2^(citer i x+1) := Nat.lt_two_pow_self
  omega
#print axioms nontrivial_contacts


/-- 从无界轨道足够晚的任一点起，所有未来时长的实际比值与净倍率之比统一趋近 1。 -/
theorem uniform_gain_error {x : ℕ} (pos : 0<x) (inj : Function.Injective fun t => citer t x)
    {ε : ℝ} (ep : 0<ε) : ∃ N, ∀ i ≥ N, ∀ n : ℕ,
    (citer (n+i) x:ℝ) < (1+ε)*coeff (citer i x) n*citer i x := by
  let f := fun t => (citer t x:ℝ)⁻¹
  obtain ⟨N,h⟩ := eventually_atTop.mp ((tendsto_sum_nat_add f).eventually (gt_mem_nhds (log_pos (by linarith : (1:ℝ)<1+ε))))
  refine ⟨N,?_⟩
  intro i hi n
  have v : Summable (fun k => f (k+i)) := (reciprocal_summable x inj).comp_injective (i:=fun k => k+i) (by intro a b e;exact Nat.add_right_cancel e)
  have a : (∑ k ∈ range n, (citer k (citer i x):ℝ)⁻¹) < log (1+ε) := by
    simp only [citer_add]
    exact (v.sum_le_tsum _ (fun _ _ => by positivity)).trans_lt (h i hi)
  have u := exp_lt_exp.mpr a
  rw [exp_log (by positivity)] at u
  have p := CycleMinimal.citer_pos x pos i
  rw [← citer_add]
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 2^countEven n (citer i x))
  apply lt_of_le_of_lt (compare n _ p)
  have g := mul_lt_mul_of_pos_left u (by positivity : (0:ℝ)<3^countOdd n (citer i x)*(citer i x:ℝ))
  unfold coeff
  convert g using 1
  field_simp
#print axioms uniform_gain_error

/-- 即使相邻正倍率点的时间间隔极长，实际增长的渐近上界仍为 3/2。 -/
theorem gain_step_ceiling {x : ℕ} (pos : 0<x) (inj : Function.Injective fun t => citer t x)
    {ε : ℝ} (ep : 0<ε) : ∃ N, ∀ i ≥ N, PureGain (citer i x) →
    ∃ j > 0, PureGain (citer (j+i) x) ∧ (∀ n, 0<n → n<j → ¬PureGain (citer (n+i) x)) ∧
      citer i x < citer (j+i) x ∧ (citer (j+i) x:ℝ) < (3/2+ε)*citer i x := by
  obtain ⟨N,h⟩ := uniform_gain_error pos inj (by positivity : 0 < 2*ε/3)
  refine ⟨N,?_⟩
  intro i hi gain
  have p := CycleMinimal.citer_pos x pos i
  obtain ⟨j,jp,g,b,_,_,v⟩ := next_gain p gain
  refine ⟨j,jp,by rwa [← citer_add],fun n np lt => by rw [← citer_add];exact b n np lt,
    by rw [← citer_add];exact gain_strict p gain j jp,?_⟩
  apply lt_of_lt_of_le (h i hi j)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith only [v,mul_le_mul_of_nonneg_left v ep.le]
#print axioms gain_step_ceiling


/-- 起点只要具有永久正倍率，真正发生单独折半的首次接触就反复出现。 -/
theorem escape_contacts {x : ℕ} (pos : 0<x) :
    (¬ ∃ C, ∀ t, citer t x ≤ C) ↔
    ∀ N, ∃ i ≥ N, ∃ o s y, 0<s ∧ Walk (citer i x) o s y ∧
      (∀ t > 0, citer i x < citer (t+i) x) ∧ (∀ t > 0, y < citer t y) ∧
      dfind 3 (2*(citer i x))+resets (o+s) (citer i x) = dfind 3 (2*y)+⌊resetRate*s⌋₊ := by
  constructor
  · intro h N
    obtain ⟨i,hi,g⟩ := (unbounded_iff_gain_tail pos).mp h N
    obtain ⟨j,_,o,s,y,a,sp,w,b,_,_,e⟩ := nontrivial_contacts (CycleMinimal.citer_pos _ pos _) g 0
    rw [citer_add] at a w e
    have p := CycleMinimal.citer_pos x pos (j+i)
    have py : 0<y := w.standard.1 ▸ CycleMinimal.citer_pos _ p _
    exact ⟨j+i,by omega,o,s,y,sp,w,fun t ht => by rw [← citer_add t (j+i)];exact gain_strict p a t ht,
      gain_strict py b,e⟩
  rintro all ⟨C,cap⟩
  obtain ⟨i,d,dp,back⟩ := CollatzBoundedOrbit.bounded_orbit_has_cycle x C cap
  obtain ⟨j,le,o,s,y,_,_,a,_⟩ := all i
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  have v := a d dp
  rw [show d+(i+k)=k+(d+i) by omega,← citer_add k (d+i),← citer_add d i,back,citer_add,add_comm k i] at v
  exact lt_irrefl _ v
#print axioms escape_contacts

/-! ## 正倍率字的有限自由拼接与无限唯一性 -/

/-- 首次接触的有限证书：终点倍率大于一，且小于所有内部前缀的倍率。 -/
def GainWord (x n : ℕ) : Prop := 0<n ∧ 1 < coeff x n ∧
    ∀ i, 0 < i → i < n → coeff x n < coeff x i

def GainLink (x n : ℕ) : Prop := 0<n ∧ PureGain x ∧ PureGain (citer n x) ∧
    ∀ i, 0 < i → i < n → ¬PureGain (citer i x)

private theorem gain_join {x n : ℕ} (word : GainWord x n) (g : PureGain (citer n x)) : PureGain x := by
  apply (gain_iff_coeff _).mpr
  intro i ip
  rcases lt_trichotomy i n with h|rfl|h
  · exact word.2.1.trans (word.2.2 i ip h)
  · exact word.2.1
  have e := (gain_iff_coeff _).mp g (i-n) (by omega)
  have u := mul_lt_mul_of_pos_left e (lt_trans zero_lt_one word.2.1)
  rw [mul_one,← coeff_add,Nat.add_sub_of_le h.le] at u
  exact word.2.1.trans u

theorem link_iff_word {x n : ℕ} (pos : 0<x) : GainLink x n ↔ GainWord x n ∧ PureGain (citer n x) := by
  constructor
  · rintro ⟨np,g,h,b⟩
    obtain ⟨j,jp,u,v,m,_,_⟩ := next_gain pos g
    have eq : j=n := by
      rcases lt_trichotomy j n with l|e|r
      · exact (b j jp l u).elim
      · exact e
      · exact (v n np r h).elim
    subst j
    refine ⟨⟨np,(gain_iff_coeff _).mp g n np,?_⟩,h⟩
    intro i ip lt
    apply (m i ip).lt_of_ne
    intro eq
    apply b i ip lt
    apply (gain_iff_coeff _).mpr
    intro k kp
    have r := m (i+k) (by omega)
    rw [eq,coeff_add] at r
    have t : 1 ≤ coeff (citer i x) k := le_of_mul_le_mul_left (by simpa using r) (by unfold coeff;positivity : 0<coeff x i)
    exact coeff_strict kp t
  rintro ⟨word,g⟩
  refine ⟨word.1,gain_join word g,g,?_⟩
  intro i ip lt bad
  have v := (gain_iff_coeff _).mp bad (n-i) (by omega)
  have u := mul_lt_mul_of_pos_left v (by unfold coeff;positivity : 0<coeff x i)
  rw [mul_one,← coeff_add,Nat.add_sub_of_le lt.le] at u
  exact (word.2.2 i ip lt).not_gt u
#print axioms link_iff_word


private theorem coeff_pattern {x y n : ℕ} (h : pattern n x = pattern n y) : coeff x n = coeff y n := by
  have o := countOdd_pattern n h
  have e : countEven n x = countEven n y := by have := count_add x n;have := count_add y n;omega
  unfold coeff;rw [o,e]

/-- 有限证书只取决于前缀奇偶字。 -/
theorem word_lift {x y n : ℕ} (word : GainWord x n) (same : x ≡ y [MOD 2^bits n x]) :
    GainWord y n := by
  have h := (pattern_iff_bits _ _ _).mpr same
  have e := coeff_pattern h
  refine ⟨word.1,e ▸ word.2.1,?_⟩
  intro i ip lt
  have p : pattern i x = pattern i y := by
    rw [← Nat.add_sub_of_le lt.le,pattern_join,pattern_join] at h
    exact (List.append_inj h (by rw [pattern_length,pattern_length])).1
  rw [← e,← coeff_pattern p]
  exact word.2.2 i ip lt
#print axioms word_lift

/-- 同一字的全部二进平移，终点同步按三进幂平移。 -/
theorem word_ray {x n : ℕ} (word : GainWord x n) (k : ℕ) :
    let z := x+2^bits n x*k
    GainWord z n ∧ citer n z = citer n x+3^countOdd n x*(2^(bits n x-countEven n x)*k) := by
  intro z
  have m : x ≡ z [MOD 2^bits n x] := by unfold z Nat.ModEq;rw [Nat.add_mul_mod_self_left]
  have h := (pattern_iff_bits _ _ _).mpr m
  have o := countOdd_pattern n h
  have e : countEven n x = countEven n z := by have := count_add x n;have := count_add z n;omega
  refine ⟨word_lift word m,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^countEven n x)
  rw [mul_add,iterate_cOf,e,iterate_cOf,← o,← cOf_pattern n h,← e]
  have t : 2^bits n x = 2^countEven n x*2^(bits n x-countEven n x) := by
    rw [← pow_add,Nat.add_sub_of_le (by unfold bits;omega : countEven n x ≤ bits n x)]
  unfold z
  rw [t];ring
#print axioms word_ray


/-- 只用有限证书的无限拼接，不把永久正倍率当作每条边的前提。 -/
def GainTiling (x : ℕ) (t : ℕ → ℕ) : Prop := t 0=0 ∧ StrictMono t ∧
  ∀ k, GainWord (citer (t k) x) (t (k+1)-t k)

private theorem tiling_gain {x : ℕ} {t : ℕ → ℕ} (til : GainTiling x t) (k : ℕ) :
    PureGain (citer (t k) x) := by
  apply (gain_iff_coeff _).mpr
  intro n
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    intro np
    have w := til.2.2 k
    let d := t (k+1)-t k
    have dp : 0<d := w.1
    rcases lt_trichotomy n d with lt|rfl|gt
    · exact w.2.1.trans (w.2.2 n np lt)
    · exact w.2.1
    have a := ih (n-d) (by omega) (k+1) (by omega)
    have v := mul_lt_mul_of_pos_left a (lt_trans zero_lt_one w.2.1)
    have e : citer (t (k+1)) x = citer d (citer (t k) x) := by
      rw [citer_add,Nat.sub_add_cancel (til.2.1 (Nat.lt_succ_self k)).le]
    rw [e,mul_one,← coeff_add,Nat.add_sub_of_le gt.le] at v
    exact w.2.1.trans v

private theorem tile_link {x : ℕ} (pos : 0<x) {t : ℕ → ℕ} (til : GainTiling x t) (k : ℕ) :
    GainLink (citer (t k) x) (t (k+1)-t k) := by
  apply (link_iff_word (CycleMinimal.citer_pos _ pos _)).mpr
  rw [citer_add,Nat.sub_add_cancel (til.2.1 (Nat.lt_succ_self k)).le]
  exact ⟨til.2.2 k,tiling_gain til _⟩

/-- 有限证书若能无限拼接，则切分唯一。 -/
theorem tiling_unique {x : ℕ} (pos : 0<x) {t u : ℕ → ℕ} (a : GainTiling x t) (b : GainTiling x u) : t=u := by
  funext k
  induction k with
  | zero => exact a.1.trans b.1.symm
  | succ k ih =>
    have h := tile_link pos a k
    have g := tile_link pos b k
    rw [ih] at h
    have lt : t k < t (k+1) := a.2.1 (Nat.lt_succ_self k)
    have gt : u k < u (k+1) := b.2.1 (Nat.lt_succ_self k)
    rcases lt_trichotomy (t (k+1)) (u (k+1)) with l|e|r
    · exact (g.2.2.2 _ h.1 (by omega) h.2.2.1).elim
    · exact e
    · exact (h.2.2.2 _ g.1 (by omega) g.2.2.1).elim
#print axioms tiling_unique

theorem gain_iff_tiling {x : ℕ} (pos : 0<x) : PureGain x ↔ ∃! t, GainTiling x t := by
  constructor
  · intro gain
    obtain ⟨t,z,mono,_,all,_,cover⟩ := gain_chain pos gain
    have til : GainTiling x t := by
      refine ⟨z,mono,?_⟩
      intro k
      apply ((link_iff_word (CycleMinimal.citer_pos _ pos _)).mp ?_).1
      have lt : t k < t (k+1) := mono (Nat.lt_succ_self k)
      refine ⟨by omega,all k,?_,?_⟩
      · rw [citer_add,Nat.sub_add_cancel lt.le];exact all _
      intro i ip small h
      rw [citer_add] at h
      obtain ⟨j,e⟩ := (cover _).mp h
      by_cases le : j ≤ k
      · have := mono.monotone le;omega
      have := mono.monotone (show k+1 ≤ j by omega);omega
    exact ⟨t,til,fun u h => tiling_unique pos h til⟩
  rintro ⟨t,til,_⟩
  have h := tiling_gain til 0
  rw [til.1] at h
  exact h
#print axioms gain_iff_tiling


/-- 有限拼接只要求首尾值能接上。 -/
inductive GainPath : ℕ → ℕ → ℕ → Prop where
  | stop (x : ℕ) : GainPath x 0 x
  | step {x n k y : ℕ} (w : GainWord x n) (tail : GainPath (citer n x) k y) : GainPath x (k+1) y

private theorem path_prefix {x k y : ℕ} (p : GainPath x k y) :
    ∀ i, 0 < i → i ≤ k → 1 < coeff x i := by
  induction p with
  | stop => intros;omega
  | @step x n k y w _ ih =>
    intro i ip le
    have np := w.1
    rcases lt_trichotomy i n with h|rfl|h
    · exact w.2.1.trans (w.2.2 i ip h)
    · exact w.2.1
    have v := ih (i-n) (by omega) (by omega)
    have u := mul_lt_mul_of_pos_left v (lt_trans zero_lt_one w.2.1)
    rw [mul_one,← coeff_add,Nat.add_sub_of_le h.le] at u
    exact w.2.1.trans u

theorem gain_iff_paths {x : ℕ} (pos : 0<x) : PureGain x ↔ ∀ k, ∃ y, GainPath x k y := by
  constructor
  · intro g k
    induction k generalizing x with
    | zero => exact ⟨x,.stop x⟩
    | succ k ih =>
      obtain ⟨j,jp,h,no,_⟩ := next_gain pos g
      have w := ((link_iff_word pos).mp (show GainLink x j from ⟨jp,g,h,no⟩)).1
      obtain ⟨y,v⟩ := ih (CycleMinimal.citer_pos x pos j) h
      exact ⟨y,.step w v⟩
  intro all
  apply (gain_iff_coeff _).mpr
  intro n np
  obtain ⟨y,h⟩ := all n
  exact path_prefix h n np le_rfl
#print axioms gain_iff_paths

theorem collatz_iff_path_cut :
    (∀ x : ℕ, 0 < x → ∃ t, citer t x = 1) ↔
    (∀ m d : ℕ, 0 < m → 0 < d → citer d m = m → ∃ k, citer k m = 1) ∧
    (∀ x : ℕ, 0 < x → ∃ k, ∀ y, ¬GainPath x k y) := by
  rw [collatz_iff_barrier]
  apply and_congr_right
  intro _
  apply forall_congr';intro x
  apply forall_congr';intro p
  rw [barrier_iff_gain p,gain_iff_paths p]
  push Not
  rfl
#print axioms collatz_iff_path_cut


/-- 可接续的证书不能停在半个奇数轮上。 -/
def FullWord (x n : ℕ) : Prop := GainWord x n ∧ citer (n-1) x%2=0

private theorem full_bits {x n : ℕ} (h : FullWord x n) : bits n x=countEven n x := by
  simp [bits,h.2]

private theorem odd_target {A : ℕ} (co : Nat.Coprime A 2) (ap : 0<A) (y b r L : ℕ) :
    ∃ k ≥ L, y+A*k ≡ r [MOD 2^b] := by
  have co' := co.pow_right b
  obtain ⟨u,h,g⟩ := Nat.chineseRemainder co' y r
  let v := u+A*2^b*(L+y)
  have a : v ≡ y [MOD A] := by unfold v;rw [mul_assoc,Nat.ModEq,Nat.add_mul_mod_self_left];exact h
  have m : v ≡ r [MOD 2^b] := by unfold v;rw [mul_comm A,mul_assoc,Nat.ModEq,Nat.add_mul_mod_self_left];exact g
  have le : A*(L+y) ≤ v := by
    unfold v
    exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity : 0<2^b))).trans (Nat.le_add_left _ _)
  have lo := Nat.le_mul_of_pos_left (L+y) ap
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' (by omega : y≤v)).mp a.symm
  have kl : L ≤ k := by
    apply Nat.le_of_mul_le_mul_left _ ap
    rw [mul_add] at le
    have := Nat.le_mul_of_pos_left y ap
    omega
  exact ⟨k,kl,by rw [show y+A*k=v by omega];exact m⟩


/-- 任一完整证书都可平移到任意指定的二进终点类。 -/
theorem full_extension {x n : ℕ} (w : FullWord x n) (b r L : ℕ) :
    ∃ z ≥ L, pattern n z = pattern n x ∧ GainWord z n ∧ citer n z ≡ r [MOD 2^b] := by
  let A := 3^countOdd n x
  let y := citer n x
  obtain ⟨k,kl,m⟩ := odd_target (A:=A) ((show Nat.Coprime 3 2 by decide).pow_left _) (by unfold A;positivity) y b r L
  let z := x+2^bits n x*k
  have ze : x ≡ z [MOD 2^bits n x] := by unfold z Nat.ModEq;rw [Nat.add_mul_mod_self_left]
  obtain ⟨cert,e⟩ := word_ray w.1 k
  have eq : citer n z=y+A*k := by
    rw [full_bits w,Nat.sub_self,pow_zero,one_mul] at e
    unfold z;rw [full_bits w,e]
  exact ⟨z,kl.trans ((Nat.le_mul_of_pos_left _ (by positivity : 0<2^bits n x)).trans (Nat.le_add_left _ _)),
    ((pattern_iff_bits _ _ _).mpr ze).symm,cert,eq.symm ▸ m⟩
#print axioms full_extension


/-- 参考起点只指定字，不要求参考起点之间首尾相接。 -/
def Spells : List (ℕ × ℕ) → ℕ → Prop
  | [], _ => True
  | (a,n)::l, z => pattern n z = pattern n a ∧ Spells l (citer n z)

private theorem spells_transfer {l : List (ℕ × ℕ)} {x y : ℕ} (s : Spells l x)
    (p : pattern (l.map Prod.snd).sum x = pattern (l.map Prod.snd).sum y) : Spells l y := by
  induction l generalizing x y with
  | nil => trivial
  | cons a l ih =>
    rcases a with ⟨a,n⟩
    simp only [List.map_cons,List.sum_cons,pattern_join] at p
    obtain ⟨h,t⟩ := List.append_inj p (by rw [pattern_length,pattern_length])
    exact ⟨h.symm.trans s.1,ih s.2 t⟩

/-- 任意有限完整字序列均有任意大的正整数实现。 -/
theorem finite_spelling (l : List (ℕ × ℕ)) (ok : ∀ a ∈ l, FullWord a.1 a.2) (L : ℕ) :
    ∃ x > L, Spells l x ∧ ∃ y, GainPath x l.length y := by
  suffices aux : ∀ l : List (ℕ × ℕ), (∀ a ∈ l, FullWord a.1 a.2) → ∀ z, Spells l z → ∃ y, GainPath z l.length y by
    suffices ex : ∃ x > L, Spells l x by
      obtain ⟨x,h,s⟩ := ex
      exact ⟨x,h,s,aux l ok x s⟩
    induction l with
    | nil => exact ⟨L+1,by omega,trivial⟩
    | cons a l ih =>
      rcases a with ⟨a,n⟩
      obtain ⟨y,_,s⟩ := ih (fun b h => ok b (List.mem_cons_of_mem _ h))
      obtain ⟨z,h,p,_,m⟩ := full_extension (x:=a) (n:=n) (ok (a,n) (by simp))
        (bits (l.map Prod.snd).sum y) y (L+1)
      exact ⟨z,h,p,spells_transfer s ((pattern_iff_bits _ _ _).mpr m.symm)⟩
  intro u
  induction u with
  | nil => exact fun _ z _ => ⟨z,.stop z⟩
  | cons a l ih =>
    rcases a with ⟨a,n⟩
    intro good z s
    obtain ⟨y,p⟩ := ih (fun b h => good b (List.mem_cons_of_mem _ h)) _ s.2
    have w : FullWord a n := good (a,n) (by simp)
    exact ⟨y,.step (word_lift w.1 ((pattern_iff_bits _ _ _).mp s.1.symm)) p⟩
#print axioms finite_spelling


private theorem spells_same {l : List (ℕ × ℕ)} {x y : ℕ} (a : Spells l x) (b : Spells l y) :
    pattern (l.map Prod.snd).sum x = pattern (l.map Prod.snd).sum y := by
  induction l generalizing x y with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨p,n⟩
    simp only [List.map_cons,List.sum_cons,pattern_join]
    rw [a.1,b.1,ih a.2 b.2]

/-- 任意长的共同拼写唯一确定整数起点，不保证存在。 -/
theorem spelling_rigidity {x y : ℕ} (common : ∀ N : ℕ, ∃ l : List (ℕ × ℕ),
    N ≤ (l.map Prod.snd).sum ∧ Spells l x ∧ Spells l y) : x=y := by
  obtain ⟨l,le,a,b⟩ := common (2*(x+y))
  have big := Nat.lt_two_pow_self (n:=((l.map Prod.snd).sum+1)/2)
  have same := spells_same a b
  rcases lt_trichotomy x y with h|e|h
  · have := word_separation h same;omega
  · exact e
  · have := word_separation h same.symm;omega
#print axioms spelling_rigidity


/-! ## 约瑟夫整数屏障的等差筛与永久点间距 -/

private theorem accel_walk (k x : ℕ) : ∃ s, Walk x (oddCount k x) s (TcIter k x) ∧ oddCount k x+s=k := by
  induction k with
  | zero => exact ⟨0,.done _,rfl⟩
  | succ k ih =>
    obtain ⟨s,w,e⟩ := ih
    rw [oddCount_succ,TcIter_succ,Tc]
    split
    · next h => exact ⟨s+1,chain_walk w (.even h (.done _)),by omega⟩
    · next h => exact ⟨s,chain_walk w (.odd (by omega) (.done _)),by omega⟩

/-- 每 27j 个加速步筛掉除至多 2^(-j) 比例外的起点。 -/
theorem progression_sieve (a d j : ℕ) (od : d%2=1) (S : Finset ℕ)
    (small : ∀ i ∈ S, i < 2^(27*j))
    (survive : ∀ i ∈ S, 2^(27*j) ≤ 3^oddCount (27*j) (a+d*i)) :
    S.card ≤ 2^(26*j) := by
  have lb (i : ℕ) (hi : i ∈ S) : 17*j ≤ oddCount (27*j) (a+d*i) := by
    apply (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 3)).mp
    apply le_trans _ (survive i hi)
    rw [pow_mul,pow_mul];exact Nat.pow_le_pow_left (by decide +kernel) _
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<2^(17*j))
  calc
    _ ≤ 3^(27*j) := progression_tail a d _ _ od S small lb
    _ ≤ _ := by rw [pow_mul,pow_mul,pow_mul,← mul_pow];exact Nat.pow_le_pow_left (by decide +kernel) _
#print axioms progression_sieve


/-- 幸存者必须通过指定长度的约瑟夫整数屏障。 -/
def PassAt (x k : ℕ) : Prop := ∀ o s y, Walk x o s y → o+s=k → 0<s →
  dfind 3 (2*x) + resets k x ≤ dfind 3 (2*y) + ⌊resetRate*s⌋₊

private theorem pass_bound {x k : ℕ} (pos : 0<x) (pass : PassAt x k) :
    2^k ≤ 3^oddCount k x := by
  obtain ⟨s,w,h⟩ := accel_walk k x
  by_cases sp : 0<s
  · have v := pass _ _ _ w h sp
    have z : resets k x = resets (oddCount k x+s) x := congrArg (fun t => resets t x) h.symm
    rw [z] at v
    have e := (gain_barrier w pos sp).mpr v
    rw [h] at e; exact e.le
  have e : oddCount k x=k := by omega
  rw [e];exact Nat.pow_le_pow_left (by decide) _

/-- 固定任意完整字，在其起点同余类内对终点再筛；不要求长期独立性。 -/
theorem full_word_sieve {x n : ℕ} (pos : 0<x) (w : FullWord x n) (L j : ℕ)
    (S : Finset ℕ) (small : ∀ i ∈ S, i < 2^(27*j))
    (pass : ∀ i ∈ S, PassAt (citer n (x+2^countEven n x*(L+i))) (27*j)) :
    S.card ≤ 2^(26*j) := by
  let d := 3^countOdd n x
  have od : d%2=1 := by unfold d;rw [Nat.pow_mod];simp
  apply progression_sieve (citer n x+d*L) d j od S small
  intro i hi
  have e := (word_ray w.1 (L+i)).2
  have b : bits n x=countEven n x := by simp [bits,w.2]
  rw [b,Nat.sub_self,pow_zero,one_mul,mul_add (3^countOdd n x),← add_assoc (citer n x)] at e
  have v := pass_bound (CycleMinimal.citer_pos _ (by omega : 0<x+2^countEven n x*(L+i)) n) (pass i hi)
  rw [e] at v;exact v
#print axioms full_word_sieve


/-- 任意平移区间内的永久正倍率点稀疏，不局限于某条轨道。 -/
theorem gain_spacing (a j : ℕ) (p : 0<a) (S : Finset ℕ)
    (small : ∀ i ∈ S, i < 2^(27*j)) (g : ∀ i ∈ S, PureGain (a+i)) :
    S.card ≤ 2^(26*j) := by
  apply progression_sieve a 1 j (by decide) S small
  intro i hi
  rw [one_mul]
  apply pass_bound (by omega)
  intro o s y w e sp
  rw [← e]
  exact (barrier_iff_gain (by omega : 0<a+i)).mpr (g i hi) _ _ _ w sp
#print axioms gain_spacing

/-- 在链的任意位置开始，前 2^(26j) 次跳跃的总距离至少为 2^(27j)。 -/
theorem chain_spread (v : ℕ → ℕ) (mono : StrictMono v) (pos : 0<v 0)
    (g : ∀ k, PureGain (v k)) (k j : ℕ) : v k + 2^(27*j) ≤ v (k+2^(26*j)) := by
  let f (i : ℕ) := v (k+i)-v k
  have lo (i : ℕ) : v k ≤ v (k+i) := mono.monotone (by omega)
  have inj : Function.Injective f := by
    intro a b h
    unfold f at h
    have e : v (k+a)=v (k+b) := by have := lo a;have := lo b;omega
    exact Nat.add_left_cancel (mono.injective e)
  by_contra! lt
  have b := gain_spacing (v k) j (pos.trans_le (mono.monotone (Nat.zero_le _)))
    ((range (2^(26*j)+1)).image f) (by
      intro i hi
      obtain ⟨r,h,rfl⟩ := mem_image.mp hi
      have z := mem_range.mp h
      have := mono.monotone (show k+r ≤ k+2^(26*j) by omega)
      have := lo r;unfold f;omega) (by
      intro i hi
      obtain ⟨r,_,rfl⟩ := mem_image.mp hi
      unfold f;rw [Nat.add_sub_of_le (lo r)];exact g _)
  rw [card_image_of_injective _ inj,card_range] at b
  omega
#print axioms chain_spread


/-- 任意长的有限完整字也不能使其整个起点类都通过下一段屏障。 -/
theorem full_word_failure {x n : ℕ} (pos : 0<x) (w : FullWord x n) (L : ℕ) :
    ∃ i < 2^27, ¬PassAt (citer n (x+2^countEven n x*(L+i))) 27 := by
  by_contra! all
  have bad := full_word_sieve pos w L 1 (range (2^27))
    (fun _ hi => mem_range.mp hi) (fun i hi => all i (mem_range.mp hi))
  rw [card_range] at bad
  norm_num at bad
#print axioms full_word_failure


/-! ## 固定任意二进前缀后的实际下降 -/

/-- 实际下降筛：命中 1 或把平移高度压到原来的 (4/9)^j。 -/
def FastDrop (x j : ℕ) : Prop :=
  (∃ t < 82*j+130, citer t x=1) ∨ 9^j*(TcIter (41*j) x+1) ≤ 4^j*(x+1)

private theorem low_drop {x j : ℕ} (p : 0<x) (lo : oddCount (41*j) x ≤ 25*j) : FastDrop x j := by
  unfold FastDrop
  by_cases hit : ∃ t < 82*j+130, citer t x=1
  · exact Or.inl hit
  right
  push Not at hit
  obtain ⟨s,w,h⟩ := accel_walk (41*j) x
  have bound := cost w p (fun t ht => hit t (by omega))
  have g : 0 < log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have ar : 16*(oddCount (41*j) x:ℝ)+32*j ≤ 27*s := by
    exact_mod_cast (show 16*oddCount (41*j) x+32*j ≤ 27*s by omega)
  have u := mul_le_mul_of_nonneg_right ar g.le
  have r : (9:ℝ)^j*((TcIter (41*j) x:ℝ)+1) ≤ 4^j*((x:ℝ)+1) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,show (9:ℝ)=3^2 by norm_num,show (4:ℝ)=2^2 by norm_num,log_pow,log_pow]
    push_cast
    linarith only [u,bound]
  exact_mod_cast r
#print axioms low_drop


/-- 对任意奇公差，每个完整参数块上直接筛实际值，不要求无界或无重复。 -/
theorem fast_drop_sieve (a d j : ℕ) (pa : 0<a) (od : d%2=1) (S : Finset ℕ)
    (small : ∀ i ∈ S, i < 2^(41*j)) (bad : ∀ i ∈ S, ¬FastDrop (a+d*i) j) :
    2*S.card ≤ 2^(40*j) := by
  have h := progression_tail a d (41*j) (25*j+1) od S small (by
    intro i hi
    by_contra! e
    exact bad i hi (low_drop (by omega) (by omega)))
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<2^(25*j))
  rw [mul_comm 2 S.card,mul_assoc,← pow_succ']
  exact h.trans (by rw [pow_mul,pow_mul,pow_mul,← mul_pow];exact Nat.pow_le_pow_left (by decide +kernel) _)
#print axioms fast_drop_sieve

/-- 从实际下降转回原始标准步。 -/
theorem fast_drop_descent {x j : ℕ} (big : 1<x) (jp : 0<j) (h : FastDrop x j) :
    ∃ t < 82*j+130, citer t x < x := by
  rcases h with ⟨t,b,e⟩|h
  · exact ⟨t,b,by omega⟩
  have steep := Nat.pow_lt_pow_left (by decide : 4<9) jp.ne'
  have e := h.trans_lt (Nat.mul_lt_mul_of_pos_right steep (Nat.succ_pos _))
  have v := Nat.lt_of_mul_lt_mul_left e
  obtain ⟨s,_,eq⟩ := accel_walk (41*j) x
  rw [TcIter_eq_citer] at v
  exact ⟨41*j+oddCount (41*j) x,by omega,by omega⟩
#print axioms fast_drop_descent


/-- 任意固定的 k 轮前缀之后，实际下降到原起点以下；j 必须足以抵消前缀增长。 -/
theorem prefix_descent_sieve (x k L j : ℕ) (big : 1<x) (short : k < 2*j)
    (S : Finset ℕ) (small : ∀ i ∈ S, i < 2^(41*j))
    (bad : ∀ i ∈ S, ∀ t < 2*k+82*j+130,
      x+2^k*(L+i) ≤ citer t (x+2^k*(L+i))) :
    2*S.card ≤ 2^(40*j) := by
  let d := 3^oddCount k x
  have od : d%2=1 := by unfold d;rw [Nat.pow_mod];simp
  have px : 0<TcIter k x := by rw [TcIter_eq_citer];exact CycleMinimal.citer_pos _ (by omega) _
  apply fast_drop_sieve (TcIter k x+d*L) d j (by omega) od S small
  intro i hi drop
  let z := x+2^k*(L+i)
  have ez : TcIter k z = TcIter k x+d*L+d*i := by
    rw [(shift k x (L+i)).2,mul_add,← add_assoc]
  rw [← ez] at drop
  have pz : 1<z := by unfold z;omega
  obtain ⟨s,_,e⟩ := accel_walk k z
  have lower (t : ℕ) (lt : t < 82*j+130) : z ≤ citer t (TcIter k z) := by
    rw [TcIter_eq_citer,citer_add];exact bad i hi _ (by omega)
  rcases drop with ⟨t,lt,hit⟩|drop
  · have := lower t lt;omega
  obtain ⟨u,_,eq⟩ := accel_walk (41*j) (TcIter k z)
  have fin : z ≤ TcIter (41*j) (TcIter k z) := by
    rw [TcIter_eq_citer];apply lower;omega
  have cap (n : ℕ) : 2^n*(TcIter n z+1) ≤ 3^n*(z+1) := by
    induction n with
    | zero => simp [TcIter]
    | succ n ih =>
      have one : 2*(TcIter (n+1) z+1) ≤ 3*(TcIter n z+1) := by rw [TcIter_succ,Tc];split <;> omega
      rw [pow_succ,mul_assoc,pow_succ' 3,mul_assoc]
      exact (Nat.mul_le_mul_left _ one).trans (by rw [mul_left_comm];exact Nat.mul_le_mul_left _ ih)
  have v := (Nat.mul_le_mul_left (9^j) (Nat.add_le_add_right fin 1)).trans drop
  have high := Nat.mul_le_mul_left (4^j) (cap k)
  have cmp : 2^k*9^j ≤ 4^j*3^k := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos z)
    rw [mul_assoc,mul_assoc (4^j)]
    exact (Nat.mul_le_mul_left _ v).trans (by rw [mul_left_comm];exact high)
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_lt short
  rw [show (9:ℕ)=3^2 by decide,show (4:ℕ)=2^2 by decide,← pow_mul,← pow_mul,hr] at cmp
  rw [add_assoc k r 1,pow_add 3 k,pow_add 2 k] at cmp
  have lt := Nat.pow_lt_pow_left (by decide : 2<3) (by omega : r+1 ≠ 0)
  nlinarith only [cmp,Nat.mul_lt_mul_of_pos_left lt (by positivity : 0<2^k*3^k)]
#print axioms prefix_descent_sieve


/-! ## 外部素数对数命题的条件推论 -/

/-- OpenAI 第 382 组中 π 与素数对数的目标命题。作为显式前提，不另设公理。 -/
def PrimeLogInput : Prop := AlgebraicIndependent (algebraicClosure ℚ ℂ)
    (fun i : Option Nat.Primes => Option.elim i (Real.pi : ℂ) (fun p => ↑(Real.log (p.val : ℝ))))

theorem reset_transcendental_of_primeLogs (h : PrimeLogInput) : Transcendental ℚ resetRate := by
  intro alg
  let f : Fin 2 → Option Nat.Primes := ![some ⟨2,by decide⟩,some ⟨3,by decide⟩]
  have inj : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have li := AlgebraicIndependent.linearIndependent h |>.comp f inj
  have q := (linearIndependent_fin2.mp li).2
  have d : log 3-log 2 ≠ 0 := (sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))).ne'
  let K := algebraicClosure ℚ ℂ
  let g : ℝ →ₐ[ℚ] ℂ := { Complex.ofRealHom with commutes' := fun r => by simp }
  let r : K := ⟨(resetRate : ℂ),mem_algebraicClosure_iff.mpr (alg.algHom g)⟩
  have eq : (2-resetRate)*log 3=(3-resetRate)*log 2 := by
    unfold resetRate;field_simp;ring
  have ne : 3-resetRate ≠ 0 := by
    intro z
    rw [z,zero_mul,show (2:ℝ)-resetRate= -1 by linarith] at eq
    have := log_pos (by norm_num : (1:ℝ)<3);linarith
  apply q ((2-r)/(3-r))
  change ((2-r)/(3-r) : K) • (↑(log 3):ℂ) = (↑(log 2):ℂ)
  rw [Algebra.smul_def]
  change (↑((2-r)/(3-r) : K) : ℂ) * ↑(log 3) = ↑(log 2)
  push_cast
  change (2-(resetRate:ℂ))/(3-(resetRate:ℂ)) * ↑(log 3) = ↑(log 2)
  exact_mod_cast (show (2-resetRate)/(3-resetRate)*log 3=log 2 by field_simp;linarith)
#print axioms reset_transcendental_of_primeLogs


/-- 前半区的频率不能从前三分之一的频率通过代数系数的仿射变换得到。 -/
theorem winner_no_affine_of_primeLogs (h : PrimeLogInput) (a b : ℝ)
    (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) : winnerCDF (1/2) ≠ a*resetRate+b := by
  intro eq
  let f : Fin 3 → Option Nat.Primes := ![some ⟨2,by decide⟩,some ⟨3,by decide⟩,some ⟨5,by decide⟩]
  have inj : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have li := AlgebraicIndependent.linearIndependent h |>.comp f inj
  have d : log 3-log 2 ≠ 0 := (sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))).ne'
  unfold winnerCDF resetRate at eq
  rw [show (3:ℝ)-1/2=5/2 by norm_num,log_div (by norm_num) (by norm_num)] at eq
  field_simp at eq
  have v : (1+3*a+b)*log 2+(1-2*a-b)*log 3-log 5=0 := by linarith only [eq]
  let K := algebraicClosure ℚ ℂ
  let g : ℝ →ₐ[ℚ] ℂ := { Complex.ofRealHom with commutes' := fun r => by simp }
  let u : K := ⟨(a : ℂ),mem_algebraicClosure_iff.mpr (ha.algHom g)⟩
  let w : K := ⟨(b : ℂ),mem_algebraicClosure_iff.mpr (hb.algHom g)⟩
  let c : Fin 3 → K := ![1+3*u+w,1-2*u-w,-1]
  have bad := (Fintype.linearIndependent_iff.mp li) c
  have z : c 2=0 := by
    apply bad _ 2
    rw [Fin.sum_univ_three]
    change (1+3*u+w : K) • (↑(log 2):ℂ) + (1-2*u-w : K) • (↑(log 3):ℂ) + (-1 : K) • (↑(log 5):ℂ) = 0
    simp only [Algebra.smul_def,map_add,map_one,map_mul,map_ofNat,map_sub,map_neg,neg_mul,one_mul,← sub_eq_add_neg]
    change (1+3*(a:ℂ)+b)*↑(log 2)+(1-2*(a:ℂ)-b)*↑(log 3)-↑(log 5)=0
    exact_mod_cast v
  exact neg_ne_zero.mpr one_ne_zero (show (-1:K)=0 from z)
#print axioms winner_no_affine_of_primeLogs


/-! ## 最小反例：相邻起点消去长奇数段后的汇合筛 -/
open LeastCounterexample

/-- 两个相邻起点消去共同的长奇数段后，标准时间只差一步。 -/
theorem adjacent_ports {x k q : ℕ} (big : 1<x) (e : x+1=2^(k+1)*q) :
    citer (2*k+1) (x-1)=3^k*q-1 ∧ citer (2*k+2) x=3*(3^k*q)-1 := by
  obtain ⟨u,a,b⟩ := odd_lift (k+1) q x e
  rw [pow_succ',mul_assoc] at e b
  obtain ⟨v,c,d⟩ := odd_lift k q ((x-1)/2) (by omega)
  have w : Walk (x-1) k 1 v := .even (by omega) c
  have h := a.standard.1
  rw [show 2*(k+1)+0=2*k+2 by omega] at h
  exact ⟨w.standard.1.trans (by omega),h.trans (by omega)⟩
#print axioms adjacent_ports

/-- 一个同余类的汇合证书，左边比右边多走一个奇数轮。 -/
def TwinCert (r n : ℕ) : Prop := 0<r ∧
  TcIter n (r-1)=TcIter n (3*r-1) ∧ oddCount n (r-1)=oddCount n (3*r-1)+1

theorem twin_lift {r n m : ℕ} (cert : TwinCert r n) (e : m%2^n=r) :
    ∃ t, citer (t+1) (m-1)=citer t (3*m-1) := by
  obtain ⟨p,h,o⟩ := cert
  have eq : m=r+2^n*(m/2^n) := by rw [← e,Nat.mod_add_div]
  let u := m/2^n
  have a : m-1=r-1+2^n*u := by unfold u;omega
  have b : 3*m-1=3*r-1+2^n*(3*u) := by rw [mul_left_comm];unfold u;omega
  have t : TcIter n (m-1)=TcIter n (3*m-1) := by
    rw [a,b,(shift _ _ _).2,(shift _ _ _).2,h,o,pow_succ,mul_assoc]
  have z : oddCount n (m-1)=oddCount n (3*m-1)+1 := by
    rw [a,b,(shift _ _ _).1,(shift _ _ _).1,o]
  rw [TcIter_eq_citer,TcIter_eq_citer,z,← add_assoc] at t
  exact ⟨_,t⟩
#print axioms twin_lift



/-- 汇合排除不要求轨道下降，也不限制最早相遇的时刻。 -/
theorem least_no_shared {x u a b : ℕ} (least : LeastCounterexample.IsLeast x)
    (pu : 0<u) (lt : u<x) (merge : citer a u=citer b x) : False := by
  obtain ⟨d,hd⟩ := least.2 u pu lt
  have hit : citer (3*a) 1=1 := by
    suffices aux : ∀ j : ℕ, citer (3*j) 1=1 from aux a
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.mul_succ,← citer_add];exact ih
  apply least.1.2 (2*a+d+b)
  rw [← citer_add,← merge,citer_add,show 2*a+d+a=3*a+d by omega,← citer_add,hd,hit]
#print axioms least_no_shared


theorem least_no_twin {x k q : ℕ} (least : LeastCounterexample.IsLeast x)
    (e : x+1=2^(k+1)*q) (n : ℕ) : ¬TwinCert (3^k*q%2^n) n := by
  intro cert
  have big := least_gt_four x least
  obtain ⟨a,b⟩ := adjacent_ports (by omega : 1<x) e
  obtain ⟨t,h⟩ := twin_lift cert (rfl : 3^k*q%2^n=_)
  rw [← a,← b,citer_add,citer_add,show t+1+(2*k+1)=t+(2*k+2) by omega] at h
  exact least_no_shared least (by omega : 0<x-1) (by omega) h
#print axioms least_no_twin

def TwinResidues : List (ℕ × ℕ) := [(3,2),(185,8),(121,9),(237,9),(473,10),(761,10),(877,10),
  (265,11),(505,11),(1453,11),(1645,11),(1753,11),(1757,11)]

private theorem twins_ok : ∀ z ∈ TwinResidues, TwinCert z.1 z.2 := by
  simp only [TwinResidues,List.mem_cons,List.not_mem_nil,or_false]
  intro z hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold TwinCert <;> decide +kernel

theorem least_twin_sieve {x k q : ℕ} (least : LeastCounterexample.IsLeast x)
    (e : x+1=2^(k+1)*q) : ∀ z ∈ TwinResidues, 3^k*q%2^z.2 ≠ z.1 := by
  intro z hz eq
  apply least_no_twin least e z.2
  rw [eq];exact twins_ok z hz
#print axioms least_twin_sieve


/-- 最小反例在开头的连续奇数轮之后，恰好只做一次单独折半。 -/
theorem least_first_run {x : ℕ} (least : LeastCounterexample.IsLeast x) :
    ∃ k q y, 0<k ∧ q%2=1 ∧ x+1=2^(k+1)*q ∧ 3^k*q%4=1 ∧
      Walk x (k+1) 0 (2*y) ∧ y%2=1 ∧ x<y ∧ 2*y+1=3^(k+1)*q := by
  obtain ⟨l,q,odd,e⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : x+1 ≠ 0)
  have h4 := least_mod_four x least
  have oq := Nat.odd_iff.mp odd
  cases l with
  | zero => simp at e;omega
  | succ k =>
    have kp : 0<k := by by_contra! z;rw [show k=0 by omega] at e;norm_num at e;omega
    have m := least_twin_sieve least e (3,2) (by simp [TwinResidues])
    change 3^k*q%4 ≠ 3 at m
    have o : 3^k*q%2=1 := by rw [Nat.mul_mod,Nat.pow_mod,oq];simp
    have r : 3^k*q%4=1 := by omega
    obtain ⟨z,w,t⟩ := odd_lift (k+1) q x e
    have v : 3^(k+1)*q=3*(3^k*q) := by rw [pow_succ',mul_assoc]
    have p : 0<q := by omega
    have big : 2*2^(k+1)<3^(k+1) := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero kp.ne'
      have h := Nat.pow_le_pow_left (by decide : 2≤3) j
      rw [pow_succ,pow_succ,pow_succ 3,pow_succ 3];have : 0<2^j := by positivity
      omega
    have up := Nat.mul_lt_mul_of_pos_right big p
    rw [mul_assoc,e.symm] at up
    refine ⟨k,q,z/2,kp,oq,e,r,?_,by omega,by omega,by omega⟩
    rwa [show 2*(z/2)=z by omega]
#print axioms least_first_run


/-- 固定任意初始奇数轮长度后，对奇数参数的 1024 个类排除 540 个。 -/
theorem twin_count : ((List.range 1024).filter (fun i => TwinResidues.any
    (fun z => (2*i+1)%2^z.2 == z.1))).length = 540 := by decide +kernel
#print axioms twin_count


/-! ## 两次单独折半的同计数汇合边界 -/

/-- 每次单独折半，在归一化平移高度中增加一个确定的权重。 -/
private theorem two_offsets {x o y : ℕ} (w : Walk x o 2 y) :
    ∃ a b, a ≤ b ∧ b ≤ o ∧ (∃ z, Walk x a 0 (2*z) ∧ (a=b → z%2=0)) ∧
      2^(o+2)*(y+1)=3^o*(x+1)+2^a*3^(o-a)+2*(2^b*3^(o-b)) := by
  suffices aux : ∀ s, Walk x o s y → 2=s → ∃ a b, a ≤ b ∧ b ≤ o ∧ (∃ z, Walk x a 0 (2*z) ∧ (a=b → z%2=0)) ∧
      2^(o+2)*(y+1)=3^o*(x+1)+2^a*3^(o-a)+2*(2^b*3^(o-b)) from aux 2 w rfl
  clear w
  intro s w
  induction w with
  | done => intro;omega
  | @odd x o s y odd _ ih =>
    intro e
    obtain ⟨a,b,ab,bo,⟨z,h,even⟩,eq⟩ := ih e
    refine ⟨a+1,b+1,by omega,by omega,⟨z,.odd odd h,fun t => even (by omega)⟩,?_⟩
    have v : 2*((3*x+1)/2+1)=3*(x+1) := by omega
    rw [show o+1+2=o+2+1 by omega,pow_succ 2 (o+2),pow_succ 3 o,pow_succ 2 a,pow_succ 2 b,
      Nat.add_sub_add_right,Nat.add_sub_add_right]
    nlinarith only [eq,congrArg (fun t => 3^o*t) v]
  | @even x o s y ev w _ =>
    intro e
    rw [show s=1 by omega] at w
    obtain ⟨a,b,z,rfl,h,v⟩ := split_one w
    obtain ⟨u,e1,e2⟩ := pure_entry h
    obtain ⟨r,e3,e4⟩ := pure_entry v
    refine ⟨0,a,by omega,by omega,⟨x/2,by rw [show 2*(x/2)=x by omega];exact .done _,?_⟩,?_⟩
    · intro eq;have := h.standard.1;rw [← eq] at this;change x/2=2*z at this;omega
    have ex : x+2=2*(2^a*u) := by omega
    have ez : 3^a*u+1=2*(2^b*r) := by omega
    rw [Nat.add_sub_cancel_left,Nat.sub_zero,pow_zero,one_mul,e4,pow_add 2 (a+b),pow_add,pow_add]
    nlinarith only [congrArg (fun t => 2^a*3^b*2*t) ez,congrArg (fun t => 3^a*3^b*t) ex]


private def wt (o a : ℕ) := 2^a*3^(o-a)

private theorem wt_div {o a b : ℕ} (lt : a<b) (le : b ≤ o) : 3^(o-b+1) ∣ wt o a := by
  exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow _ (by omega)) _

private theorem wt_ndiv {o b : ℕ} (_le : b ≤ o) : ¬ 3^(o-b+1) ∣ 2*wt o b := by
  unfold wt
  rw [pow_succ,← mul_assoc,mul_comm (2*2^b),Nat.mul_dvd_mul_iff_left (by positivity)]
  rw [← pow_succ']
  intro h
  have cop := (show Nat.Coprime 3 2 by decide).pow_right (b+1)
  have := cop.gcd_eq_one
  rw [Nat.gcd_eq_left h] at this;contradiction

private theorem wt_strict {o a b : ℕ} (lt : a<b) (le : b ≤ o) : wt o b < wt o a := by
  unfold wt
  rw [show o-a=(b-a)+(o-b) by omega,pow_add,← mul_assoc]
  apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
  calc
    2^b = 2^a*2^(b-a) := by rw [← pow_add,Nat.add_sub_of_le lt.le]
    _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by decide) (by omega)) (by positivity)

private theorem wt_rigid {o a b c d x u : ℕ} (ab : a<b) (bo : b ≤ o) (cd : c<d) (do' : d ≤ o)
    (eq : 3^o*(x+1)+wt o a+2*wt o b=3^o*(u+1)+wt o c+2*wt o d) : b=d := by
  have aux (a b c d x u : ℕ) (ab : a<b) (cd : c<d) (do' : d ≤ o)
      (eq : 3^o*(x+1)+wt o a+2*wt o b=3^o*(u+1)+wt o c+2*wt o d) (lt : b<d) : False := by
    have v (m : ℕ) : 3^(o-d+1) ∣ 3^o*m := dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ (by omega)) _
    apply wt_ndiv do'
    apply (Nat.dvd_add_iff_right (dvd_add (v (u+1)) (wt_div cd do'))).mpr
    rw [← eq]
    exact dvd_add (dvd_add (v _) (wt_div (ab.trans lt) do')) (dvd_mul_of_dvd_right (wt_div lt do') _)
  exact le_antisymm (le_of_not_gt (aux c d a b u x cd ab bo eq.symm)) (le_of_not_gt (aux a b c d x u ab cd do' eq))


private theorem wt_cap {o a : ℕ} (le : a ≤ o) : wt o a ≤ 3^o := by
  rcases le.eq_or_lt with rfl|lt
  · simp [wt,Nat.pow_le_pow_left (by decide : 2≤3) a]
  by_cases h : a=0
  · simp [h,wt]
  simpa [wt] using (wt_strict (by omega : 0<a) le).le

/-- 若两次单独折半分开，则同计数同终点的另一条路径不能从更小的整数出发。 -/
theorem separated_bottom {o a b c d x u : ℕ} (ab : a<b) (bo : b ≤ o) (cd : c ≤ d) (do' : d ≤ o)
    (eq : 3^o*(x+1)+2^a*3^(o-a)+2*(2^b*3^(o-b))=3^o*(u+1)+2^c*3^(o-c)+2*(2^d*3^(o-d))) : x ≤ u := by
  change 3^o*(x+1)+wt o a+2*wt o b=3^o*(u+1)+wt o c+2*wt o d at eq
  by_contra! lt
  have lo := Nat.mul_le_mul_left (3^o) (show u+1+1 ≤ x+1 by omega)
  rw [mul_add _ (u+1),mul_one] at lo
  have p : 0<wt o a := by unfold wt;positivity
  rcases cd.eq_or_lt with rfl|cd
  · have v : c<b := by
      by_contra! h
      have le : wt o c ≤ wt o b := by
        rcases h.eq_or_lt with rfl|hb
        · exact le_rfl
        exact (wt_strict hb do').le
      have := wt_strict ab bo;have := wt_cap do';omega
    have h (m : ℕ) : 3^(o-b+1) ∣ 3^o*m := dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ (by omega)) _
    apply wt_ndiv bo
    apply (Nat.dvd_add_iff_right (dvd_add (h (x+1)) (wt_div ab bo))).mpr
    rw [eq]
    exact dvd_add (dvd_add (h _) (wt_div v bo)) (dvd_mul_of_dvd_right (wt_div v bo) _)
  have := wt_rigid ab bo cd do' eq
  subst d
  have := wt_cap (cd.le.trans do');omega
#print axioms separated_bottom


/-- 首次单独折半后到奇数，则任何等计数的两折半汇合均不能降低起点。 -/
theorem two_half_min {x o y u k z : ℕ} (first : Walk x k 0 (2*z)) (odd : z%2=1)
    (w : Walk x o 2 y) (v : Walk u o 2 y) : x ≤ u := by
  obtain ⟨a,b,ab,bo,⟨t,p,h⟩,eq⟩ := two_offsets w
  obtain ⟨c,d,cd,do',_,e⟩ := two_offsets v
  have r := (unique_half first p).2
  exact separated_bottom (ab.lt_of_ne (fun g => by have := h g;omega)) bo cd do' (eq.symm.trans e)
#print axioms two_half_min

/-- 反向：若首折后仍偶，前一个整数就给出同计数汇合。 -/
theorem double_half_neighbor {x k z : ℕ} (big : 1<x) (first : Walk x (k+1) 0 (4*z)) :
    Walk x (k+1) 2 z ∧ Walk (x-1) (k+1) 2 z := by
  obtain ⟨q,a,b⟩ := pure_entry first
  rw [pow_succ',mul_assoc] at a b
  obtain ⟨v,h,e⟩ := odd_lift k q ((x-1)/2) (by omega)
  have p : Walk x (k+1) 2 z := by
    have u : Walk (4*z) 0 2 z := .even (by omega) (.even (by omega) (by rw [show 4*z/2/2=z by omega];exact .done _))
    exact chain_walk first u
  refine ⟨p,.even (by omega) ?_⟩
  have tail : Walk v 1 1 z := .even (by omega) (.odd (by omega) (by rw [show (3*(v/2)+1)/2=z by omega];exact .done _))
  exact chain_walk h tail
#print axioms double_half_neighbor


/-- 两次单独折半的同计数逆向筛有精确边界，不限制奇数轮数。 -/
theorem two_half_iff {x k y : ℕ} (big : 1<x) (first : Walk x (k+1) 0 (2*y)) :
    (∃ u o z, 0<u ∧ u<x ∧ Walk x o 2 z ∧ Walk u o 2 z) ↔ y%2=0 := by
  constructor
  · rintro ⟨u,o,z,_,lt,w,v⟩
    by_contra! h
    exact lt.not_ge (two_half_min first (by omega) w v)
  intro ev
  rw [show 2*y=4*(y/2) by omega] at first
  obtain ⟨p,q⟩ := double_half_neighbor big first
  exact ⟨x-1,k+1,y/2,by omega,by omega,p,q⟩
#print axioms two_half_iff


/-- 五次单独折半时即使开头两次折半分开，也可从更小的奇数汇合。 -/
theorem five_half_example : Walk 187 2 0 (2*211) ∧ Walk 187 7 5 101 ∧ Walk 185 7 5 101 := by
  have a : Walk 187 2 0 (2*211) := .odd (by decide) (.odd (by decide) (.done _))
  have aux (x : ℕ) (o : oddCount 12 x=7) (e : TcIter 12 x=101) : Walk x 7 5 101 := by
    obtain ⟨s,w,h⟩ := accel_walk 12 x
    rwa [o,e,show s=5 by omega] at w
  exact ⟨a,aux _ (by decide +kernel) (by decide +kernel),aux _ (by decide +kernel) (by decide +kernel)⟩
#print axioms five_half_example


/-! ## 同计数汇合：逆向进位与精确五次门槛 -/

/-- 归一化差值：两侧分别补回此前单独折半的倍数。 -/
private def carryGap (i j x u : ℕ) : ℤ := (2:ℤ)^i*x-2^j*u

private def states4 : List (ℕ × ℕ × ℤ) :=
  [(0,0,-2),(0,0,0),(0,1,-1),(1,0,-3),(1,0,-1),(1,0,1),(1,1,0),(1,2,-2),
   (1,2,2),(1,3,2),(2,0,-1),(2,1,-2),(2,1,2),(2,2,0),(2,3,4),(2,4,4),
   (3,0,-5),(3,1,-2),(3,2,-4),(3,3,0),(4,0,-5),(4,2,-4),(4,4,0)]

private theorem carry_step {p q i j : ℕ} {v d : ℤ} (mem : (p,q,v) ∈ states4)
    (a : i ≤ p) (b : j ≤ q) (guard : i=0 → p≤1)
    (eq : 3*d=2*v-(2:ℤ)^i+2^j) : (i,j,d) ∈ states4 := by
  have check : ∀ z ∈ states4, ∀ i j : Fin 5, i.val ≤ z.1 → j.val ≤ z.2.1 → (i.val=0 → z.1≤1) →
      let t := 2*z.2.2-(2:ℤ)^i.val+2^j.val
      t%3=0 → (i.val,j.val,t/3) ∈ states4 := by decide +kernel
  have bounds : ∀ z ∈ states4, z.1<5 ∧ z.2.1<5 := by decide +kernel
  obtain ⟨hp,hq⟩ := bounds _ mem
  have r := check _ mem ⟨i,a.trans_lt hp⟩ ⟨j,b.trans_lt hq⟩ a b guard
  change (2*v-(2:ℤ)^i+2^j)%3=0 → (i,j,(2*v-(2:ℤ)^i+2^j)/3) ∈ states4 at r
  rw [← eq,show 3*d/3=d by omega] at r
  exact r (by omega)


private theorem peel_halves {x o s y : ℕ} (w : Walk x (o+1) s y) :
    ∃ r b z, r+b=s ∧ x=2^r*z ∧ z%2=1 ∧ Walk ((3*z+1)/2) o b y := by
  generalize e : o+1=a at w
  induction w with
  | done => omega
  | @odd x t s y h w _ => exact ⟨0,s,x,by omega,by simp,h,by rwa [Nat.succ.inj e]⟩
  | @even x a b y h _ ih =>
    obtain ⟨r,s,z,eq,f,t,w⟩ := ih e
    exact ⟨r+1,s,z,by omega,by rw [pow_succ',mul_assoc,← f];omega,t,w⟩

private theorem only_halves {x s y : ℕ} (w : Walk x 0 s y) : x=2^s*y := by
  generalize e : 0=a at w
  induction w with
  | done => simp
  | odd => omega
  | even h _ ih => rw [pow_succ',mul_assoc,← ih e];omega

private theorem carry_odd {p q x u : ℕ} (a : x%2=1) (b : u%2=1) :
    3*carryGap p q x u=2*carryGap p q ((3*x+1)/2) ((3*u+1)/2)-(2:ℤ)^p+2^q := by
  unfold carryGap
  have h : 2*(((3*x+1)/2:ℕ):ℤ)=3*x+1 := by omega
  have g : 2*(((3*u+1)/2:ℕ):ℤ)=3*u+1 := by omega
  linear_combination (2:ℤ)^q*g - (2:ℤ)^p*h

private theorem carry_scale (i j r s x u : ℕ) :
    carryGap i j (2^r*x) (2^s*u)=carryGap (i+r) (j+s) x u := by
  unfold carryGap;push_cast;rw [pow_add,pow_add];ring


private theorem carry_reach {x u o s t y i j : ℕ} (w : Walk x o s y) (v : Walk u o t y)
    (bal : i+s=j+t) (cap : i+s≤4) (guard : i=0 → ∀ z, 4*z ≠ x)
    (sep : i=0 → ∀ k z, Walk x k 0 (2*z) → z%2=1) :
    ∃ p q, i≤p ∧ j≤q ∧ (i=0 → p≤1) ∧ (x%2=1 → p=i) ∧ (p,q,carryGap i j x u) ∈ states4 := by
  induction o generalizing i j x u s t with
  | zero =>
    have r := only_halves w
    have z := only_halves v
    refine ⟨i+s,j+t,by omega,by omega,?_,?_,?_⟩
    · intro e
      by_contra! bad
      apply guard e (2^(s-2)*y)
      rw [r,← mul_assoc,show (4:ℕ)=2^2 by decide,← pow_add,Nat.add_sub_of_le (by omega : 2≤s)]
    · intro hx;cases s with
      | zero => rfl
      | succ s => rw [pow_succ',mul_assoc] at r;omega
    rw [r,z,carry_scale,← bal,show carryGap (i+s) (i+s) y y=0 by simp [carryGap]]
    have b : ∀ n : Fin 5, (n.val,n.val,(0:ℤ)) ∈ states4 := by decide +kernel
    exact b ⟨i+s,by omega⟩
  | succ o ih =>
    obtain ⟨a,b,m,h,r,odd,hw⟩ := peel_halves w
    obtain ⟨c,d,n,g,z,odd',hv⟩ := peel_halves v
    have small : i=0 → i+a≤1 := by
      intro e
      by_contra! bad
      apply guard e (2^(a-2)*m)
      rw [r,← mul_assoc,show (4:ℕ)=2^2 by decide,← pow_add,Nat.add_sub_of_le (by omega : 2≤a)]
    have pre (e : i+a=0) : x=m := by rw [r,show a=0 by omega];simp
    obtain ⟨p,q,hp,hq,guard',_,mem⟩ := ih (i:=i+a) (j:=j+c) hw hv (by omega) (by omega) (by
      intro e l eq
      have hit : Walk x 1 0 (2*(2*l)) := by
        rw [pre e];exact .odd odd (by rw [← eq,show 4*l=2*(2*l) by omega];exact .done _)
      have := sep (by omega) _ _ hit;omega) (by
      intro e k l f
      apply sep (by omega) (k+1) l
      rw [pre e];exact .odd odd f)
    refine ⟨i+a,j+c,by omega,by omega,small,?_,?_⟩
    · intro hx;cases a with
      | zero => rfl
      | succ a => rw [pow_succ',mul_assoc] at r;omega
    rw [r,z,carry_scale]
    exact carry_step mem hp hq guard' (carry_odd odd odd')


/-- 至多四次单独折半，同计数同终点时，另一侧起点只能相等或大 1、2。 -/
theorem four_gap {x u o s y k z : ℕ} (first : Walk x (k+1) 0 (2*z)) (odd : z%2=1)
    (cap : s≤4) (w : Walk x o s y) (v : Walk u o s y) : u=x ∨ u=x+1 ∨ u=x+2 := by
  have ox : x%2=1 := by cases first;assumption
  obtain ⟨p,q,_,_,_,h,mem⟩ := carry_reach (i:=0) (j:=0) w v rfl (by omega)
    (fun _ _ => by omega) (by
      intro _ a b f
      have := (unique_half first f).2;omega)
  have ep := h ox
  have endcheck : ∀ r ∈ states4, r.1=0 → -2 ≤ r.2.2 ∧ r.2.2 ≤ 0 := by decide +kernel
  have b := endcheck _ mem ep
  simp [carryGap] at b;omega
#print axioms four_gap


/-- 三种起点可同时实现，四次界不能缩小。 -/
theorem four_gap_sharp : Walk 49 1 0 (2*37) ∧ Walk 49 3 4 11 ∧ Walk 50 3 4 11 ∧ Walk 51 3 4 11 := by
  have aux (x : ℕ) (o : oddCount 7 x=3) (e : TcIter 7 x=11) : Walk x 3 4 11 := by
    obtain ⟨s,w,h⟩ := accel_walk 7 x
    rwa [o,e,show s=4 by omega] at w
  exact ⟨.odd (by decide) (.done _),aux _ (by decide +kernel) (by decide +kernel),
    aux _ (by decide +kernel) (by decide +kernel),aux _ (by decide +kernel) (by decide +kernel)⟩
#print axioms four_gap_sharp

def EarlierMerge (s : ℕ) : Prop := ∃ x k z u o y : ℕ, 1<x ∧ 0<u ∧ u<x ∧
  Walk x (k+1) 0 (2*z) ∧ z%2=1 ∧ Walk x o s y ∧ Walk u o s y

/-- 初始奇数段结束后只折半一次就回到奇数时，五是更小同计数起点首次可能出现的折半次数。 -/
theorem first_earlier_merge : _root_.IsLeast {s | EarlierMerge s} 5 := by
  obtain ⟨f,w,v⟩ := five_half_example
  refine ⟨⟨187,1,211,185,7,101,by decide,by decide,by decide,f,by decide,w,v⟩,?_⟩
  rintro s ⟨x,k,z,u,o,y,_,_,lt,p,h,a,b⟩
  by_contra! small
  have := four_gap p h (by omega) a b;omega
#print axioms first_earlier_merge


/-- 汇合后可同步追加任意多次单独折半，故五以后的每个计数都可实现。 -/
theorem earlier_merge_iff (s : ℕ) : EarlierMerge s ↔ 5 ≤ s := by
  refine ⟨fun h => first_earlier_merge.2 h,?_⟩
  intro le
  induction s, le using Nat.le_induction with
  | base => exact first_earlier_merge.1
  | succ s _ ih =>
    obtain ⟨x,k,z,u,o,y,b,p,l,f,h,w,v⟩ := ih
    obtain ⟨r,a,q⟩ := next_half y
    have last : Walk (2*r) 0 1 r := .even (by omega) (by rw [show 2*r/2=r by omega];exact .done _)
    have ext : Walk y a 1 r := chain_walk q last
    exact ⟨x,k,z,u,o+a,r,b,p,l,f,h,chain_walk w ext,chain_walk v ext⟩
#print axioms earlier_merge_iff


/-! ## 短前缀不下降时，同计数汇合的最小门槛升至六次 -/

private def lanes : ℕ → List (ℕ × ℕ × ℤ)
  | 0 => [(0,0,0)]
  | 1 => [(0,0,0),(0,0,4),(0,1,5),(0,0,2),(0,0,-2)]
  | 2 => [(0,0,0),(1,1,0),(1,0,-1),(1,0,1),(1,2,2),(0,1,5),(0,0,6),
    (0,2,7),(0,0,4),(0,0,2),(0,1,3),(1,0,-3),(0,0,-2),(0,1,-1)]
  | 3 => [(0,0,0),(1,1,0),(1,0,-1),(1,0,1),(1,2,2),(0,1,7),(0,3,9),
    (0,5,17),(0,0,-2),(0,1,-1),(0,1,5),(0,0,6),(0,2,7),(1,0,3),
    (0,0,4),(0,2,5),(1,1,4),(1,0,-5),(1,1,-4),(1,0,-3),(1,2,-2),
    (0,0,2),(0,1,3)]
  | 4 => [(0,0,0),(1,1,0),(2,0,-1),(2,2,0),(1,3,2),(2,4,4),(1,5,10),
    (1,0,-1),(1,0,1),(1,2,2),(2,1,-2),(2,1,2),(2,3,4),(1,0,-3),
    (1,2,-2),(0,1,7),(0,3,9),(0,5,17),(1,0,5),(1,2,6),(1,4,10),
    (1,0,-7),(2,1,-6),(2,3,-4),(0,0,-2),(0,1,-1),(0,1,5),(0,0,6),
    (0,2,7),(1,0,3),(0,0,4),(0,2,5),(1,1,4),(2,0,1),(1,0,-5),
    (2,0,-7),(1,1,-4),(2,0,-5),(0,0,2),(0,1,3)]
  | _ => [(0,0,0),(1,1,0),(2,2,0),(3,3,0),(4,4,0),(5,5,0),(2,0,-1),
    (1,3,2),(3,1,-2),(2,4,4),(4,0,-5),(4,2,-4),(1,5,10),(3,5,8),
    (5,1,-10),(5,3,-8),(1,0,-1),(1,0,1),(1,2,2),(2,1,-2),(2,1,2),
    (2,3,4),(1,0,-3),(1,2,-2),(3,0,-5),(3,2,-4),(0,1,7),(0,3,9),
    (0,5,17),(1,0,5),(1,2,6),(1,4,10),(3,0,3),(3,2,4),(3,4,8),
    (1,0,-7),(3,0,-9),(5,0,-17),(2,1,-6),(2,3,-4),(4,1,-10),(4,3,-8),
    (0,0,-2),(0,1,-1),(0,1,5),(0,0,6),(0,2,7),(1,0,3),(0,0,4),
    (0,2,5),(1,1,4),(2,0,1),(1,0,-5),(2,0,-7),(1,1,-4),(2,0,-5),
    (0,0,2),(0,1,3)]

private def quota (n : ℕ) : ℕ := if n<2 then 0 else if n<4 then 1 else if n=4 then 2 else 5

set_option maxHeartbeats 2000000 in
private theorem lane_step {p q i j : ℕ} {v d : ℤ} (n : ℕ) (mem : (p,q,v) ∈ lanes (n+1))
    (a : i ≤ p) (b : j ≤ q) (guard : i=0 → p≤1) (lim : i ≤ quota n)
    (eq : 3*d=2*v-(2:ℤ)^i+2^j) : (i,j,d) ∈ lanes n := by
  have check : ∀ l : Fin 6, ∀ z ∈ lanes (l.val+1), z.1<6 ∧ z.2.1<6 ∧
      ∀ i j : Fin 6, i.val ≤ z.1 → j.val ≤ z.2.1 → (i.val=0 → z.1≤1) → i.val ≤ quota l.val →
      let t := 2*z.2.2-(2:ℤ)^i.val+2^j.val
      t%3=0 → (i.val,j.val,t/3) ∈ lanes l.val := by decide +kernel
  have clamp (u : ℕ) : lanes (min u 5)=lanes u ∧ lanes (min u 5+1)=lanes (u+1) ∧ quota (min u 5)=quota u := by
    by_cases h : u≤5
    · rw [min_eq_left h];simp
    rw [min_eq_right (by omega : 5≤u)]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 5≤u)
    rw [add_comm 5 k];simp [lanes,quota]
  obtain ⟨a1,a2,a3⟩ := clamp n
  rw [← a2] at mem;rw [← a1];rw [← a3] at lim
  obtain ⟨hp,hq,test⟩ := check ⟨min n 5,by omega⟩ _ mem
  have r := test ⟨i,a.trans_lt hp⟩ ⟨j,b.trans_lt hq⟩ a b guard lim
  change (2*v-(2:ℤ)^i+2^j)%3=0 → (i,j,(2*v-(2:ℤ)^i+2^j)/3) ∈ lanes (min n 5) at r
  rw [← eq,show 3*d/3=d by omega] at r
  exact r (by omega)


private theorem lane_limit {X x n i : ℕ} (w : Walk X n i x) (big : 16≤X) (lo : X≤x) (cap : i≤5) : i≤quota n := by
  have h := (walk_bounds w).2
  have a := (Nat.mul_le_mul_left (2^(n+i)) (Nat.add_le_add_right lo 1)).trans h
  unfold quota
  by_cases b : 5≤n
  · split_ifs <;> omega
  interval_cases n <;> interval_cases i <;> norm_num at a ⊢ <;> omega

private theorem lane_reach {x u o s t y i j X n : ℕ} (w : Walk x o s y) (v : Walk u o t y)
    (bal : i+s=j+t) (cap : i+s≤5) (big : 16≤X) (low : ∀ l ≤ 13, X ≤ citer l X) (path : Walk X n i x) (guard : i=0 → ∀ z, 4*z ≠ x)
    (sep : i=0 → ∀ k z, Walk x k 0 (2*z) → z%2=1) :
    ∃ p q, i≤p ∧ j≤q ∧ (i=0 → p≤1) ∧ (x%2=1 → p=i) ∧ (p,q,carryGap i j x u) ∈ (lanes n) := by
  induction o generalizing n i j x u s t with
  | zero =>
    have r := only_halves w
    have z := only_halves v
    refine ⟨i+s,j+t,by omega,by omega,?_,?_,?_⟩
    · intro e
      by_contra! bad
      apply guard e (2^(s-2)*y)
      rw [r,← mul_assoc,show (4:ℕ)=2^2 by decide,← pow_add,Nat.add_sub_of_le (by omega : 2≤s)]
    · intro hx;cases s with
      | zero => rfl
      | succ s => rw [pow_succ',mul_assoc] at r;omega
    rw [r,z,carry_scale,← bal,show carryGap (i+s) (i+s) y y=0 by simp [carryGap]]
    have ext : Walk X n (i+s) y := chain_walk path w
    have lim : i+s ≤ quota n := by
      by_cases h : 5≤n
      · unfold quota;split_ifs <;> omega
      exact lane_limit ext big (by rw [← ext.standard.1];exact low _ (by omega)) cap
    by_cases t : 5≤n
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le t
      rw [add_comm 5 j];have test : ∀ r : Fin 6, (r.val,r.val,(0:ℤ)) ∈ lanes 5 := by decide +kernel
      exact test ⟨i+s,by omega⟩
    unfold quota at lim
    generalize i+s=l at cap lim ⊢
    interval_cases n <;> interval_cases l <;> first | decide +kernel | norm_num at lim
  | succ o ih =>
    obtain ⟨a,b,m,h,r,odd,hw⟩ := peel_halves w
    obtain ⟨c,d,n₂,g,z,odd',hv⟩ := peel_halves v
    have small : i=0 → i+a≤1 := by
      intro e
      by_contra! bad
      apply guard e (2^(a-2)*m)
      rw [r,← mul_assoc,show (4:ℕ)=2^2 by decide,← pow_add,Nat.add_sub_of_le (by omega : 2≤a)]
    have pre (e : i+a=0) : x=m := by rw [r,show a=0 by omega];simp
    have half : Walk x 0 a m := by rw [r];exact dyadic_walk _ _
    have mid : Walk X n (i+a) m := chain_walk path half
    have lim : i+a ≤ quota n := by
      by_cases hn : 5≤n
      · unfold quota;split_ifs <;> omega
      exact lane_limit mid big (by rw [← mid.standard.1];exact low _ (by omega)) (by omega)
    have step : Walk X (n+1) (i+a) ((3*m+1)/2) := chain_walk (b:=0) mid (.odd odd (.done _))
    obtain ⟨p,q,hp,hq,guard',_,mem⟩ := ih (i:=i+a) (j:=j+c) hw hv (by omega) (by omega) step (by
      intro e l eq
      have hit : Walk x 1 0 (2*(2*l)) := by
        rw [pre e];exact .odd odd (by rw [← eq,show 4*l=2*(2*l) by omega];exact .done _)
      have := sep (by omega) _ _ hit;omega) (by
      intro e k l f
      apply sep (by omega) (k+1) l
      rw [pre e];exact .odd odd f)
    refine ⟨i+a,j+c,by omega,by omega,small,?_,?_⟩
    · intro hx;cases a with
      | zero => rfl
      | succ a => rw [pow_succ',mul_assoc] at r;omega
    rw [r,z,carry_scale]
    exact lane_step n mem hp hq guard' lim (carry_odd odd odd')


/-- 若第一串奇数轮后只折半一次就回到奇数，且前十三个标准步不降到起点以下，五次以内同计数汇合只能是自身。 -/
theorem five_singleton {x u o s y k z : ℕ} (first : Walk x (k+1) 0 (2*z)) (odd : z%2=1)
    (big : 16≤x) (low : ∀ l ≤ 13, x ≤ citer l x) (cap : s≤5)
    (w : Walk x o s y) (v : Walk u o s y) : u=x := by
  have ox : x%2=1 := by cases first;assumption
  obtain ⟨p,q,_,_,_,_,mem⟩ := lane_reach (i:=0) (j:=0) w v rfl (by omega) big low (.done _) (fun _ _ => by omega) (by
    intro _ a b f
    have := (unique_half first f).2;omega)
  simp [lanes,carryGap] at mem;omega
#print axioms five_singleton

theorem least_five_singleton {x u o s y : ℕ} (least : LeastCounterexample.IsLeast x) (cap : s≤5)
    (w : Walk x o s y) (v : Walk u o s y) : u=x := by
  obtain ⟨_,_,_,_,_,_,_,f,h,_,_⟩ := least_first_run least
  have big : 16 ≤ x := by
    by_contra! small
    obtain ⟨t,_,hit⟩ := small_hit x least.1.1 (by omega)
    exact least.1.2 t hit
  exact five_singleton f h big (fun l _ => not_lt.mp (least_not_descend x least l)) cap w v
#print axioms least_five_singleton


/-- 六次单独折半可在始终高于起点时与三个更小的整数同时汇合。 -/
theorem six_merge : Walk 121471 7 0 (2*1037731) ∧
    (∀ t : Fin 30, 121471 < citer (t.val+1) 121471) ∧
    ∀ x ∈ [121468,121469,121470,121471], Walk x 12 6 246260 := by
  have lift (x k o y : ℕ) (count : oddCount k x=o) (e : TcIter k x=y) : Walk x o (k-o) y := by
    obtain ⟨s,w,h⟩ := accel_walk k x
    rw [count] at h
    rwa [count,e,show s=k-o by omega] at w
  refine ⟨lift 121471 7 7 _ (by decide +kernel) (by decide +kernel),?_,?_⟩
  · decide +kernel
  intro x hx
  apply lift x 18 12
  · simp at hx;rcases hx with rfl|rfl|rfl|rfl <;> decide +kernel
  · simp at hx;rcases hx with rfl|rfl|rfl|rfl <;> decide +kernel
#print axioms six_merge


/-! ## 单独折半全部隔开时的汇合与任意长增长 -/

/-- 加速前缀中没有连续的两次单独折半。 -/
def Spaced (x k : ℕ) : Prop := ∀ i, i+1<k → TcIter i x%2=0 → TcIter (i+1) x%2=1

private theorem spaced_lift {x k : ℕ} (u : ℕ) (g : Spaced x k) : Spaced (x+2^k*u) k := by
  have par (i : ℕ) (lt : i<k) : TcIter i (x+2^k*u)%2=TcIter i x%2 := by
    obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ k by omega)
    rw [e,pow_add,pow_succ,mul_assoc,mul_assoc,(shift _ _ _).2,mul_left_comm (3^oddCount i x) 2]
    omega
  intro i h
  rw [par i (by omega),par _ h]
  exact g _ h

private theorem lift_growth {x k : ℕ} (pos : 0<x) (u : ℕ)
    (g : ∀ i : Fin k, 2^(i.val+1)<3^oddCount (i.val+1) x) :
    ∀ i : Fin k, x+2^k*u < TcIter (i.val+1) (x+2^k*u) := by
  intro i
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (show i.val+1 ≤ k from i.isLt)
  have h := g i
  obtain ⟨s,w,b⟩ := accel_walk (i.val+1) x
  have base : x < TcIter (i.val+1) x := by
    have f := (walk_bounds w).1
    rw [b] at f
    exact Nat.lt_of_mul_lt_mul_left ((Nat.mul_lt_mul_of_pos_right h pos).trans_le f)
  have v : x+2^k*u=x+2^(i.val+1)*(2^d*u) := by rw [← mul_assoc,← pow_add,← e]
  rw [v,(shift _ _ _).2]
  exact Nat.add_lt_add_of_lt_of_le base (Nat.mul_le_mul_right _ h.le)


/-- 同余类中每个起点都严格高于起点直至汇合，无连续单独折半。 -/
theorem spaced_merge_family (u : ℕ) :
    let x := 16906889895+2^34*u
    let y := 30882430712+3^22*u
    Spaced x 34 ∧ (∀ i : Fin 34, x < TcIter (i.val+1) x) ∧
      Walk x 22 12 y ∧ Walk (x-2) 22 12 y := by
  intro x y
  have base : Spaced 16906889895 34 := by
    have t : ∀ i : Fin 33, TcIter i.val 16906889895%2=0 → TcIter (i.val+1) 16906889895%2=1 := by decide +kernel
    exact fun i h => t ⟨i,by omega⟩
  have lift (a : ℕ) (o : oddCount 34 a=22) (e : TcIter 34 a=30882430712) :
      Walk (a+2^34*u) 22 12 y := by
    obtain ⟨s,w,h⟩ := accel_walk 34 (a+2^34*u)
    obtain ⟨g,v⟩ := shift 34 a u
    rw [g,o] at h
    rw [g,o,v,e,o,show s=12 by omega] at w
    exact w
  refine ⟨spaced_lift u base,lift_growth (by decide : 0<16906889895) u (by decide +kernel),
    lift _ (by decide +kernel) (by decide +kernel),?_⟩
  rw [show x-2=16906889893+2^34*u by unfold x;omega]
  exact lift _ (by decide +kernel) (by decide +kernel)
#print axioms spaced_merge_family


/-- 这个同余类中不可能有最小反例。 -/
theorem spaced_least_exclusion {x : ℕ} (least : LeastCounterexample.IsLeast x) :
    x%2^34 ≠ 16906889895 := by
  intro r
  have e : x=16906889895+2^34*(x/2^34) := by rw [← r,Nat.mod_add_div]
  obtain ⟨_,_,p,q⟩ := spaced_merge_family (x/2^34)
  rw [← e] at p q
  exact least_no_shared least (by omega : 0<x-2) (by omega) (q.standard.1.trans p.standard.1.symm)
#print axioms spaced_least_exclusion

theorem spaced_balance (u : ℕ) :
    let x := 16906889895+2^34*u
    dfind 3 (2*x) + resets 34 x = dfind 3 (2*(x-2)) + resets 34 (x-2) := by
  intro x
  obtain ⟨_,_,p,q⟩ := spaced_merge_family u
  have a := index_balance p (by omega)
  have b := index_balance q (by omega)
  unfold x;norm_num at a b ⊢;omega
#print axioms spaced_balance



/-- 中心附近所有起点共用初始约瑟夫指标，各自每个折半前缀都达到下界。 -/
def FloorBand (x H R : ℕ) : Prop := H < x ∧ ∀ z, x ≤ z+H → z ≤ x+H →
    dfind 3 (2*z) = dfind 3 (2*x) ∧ FloorRun z R
theorem band_odd_extension (x k N R L H : ℕ) :
    ∃ u ≥ L, FloorBand (x+2^k*u) H R ∧ 2^N ∣ TcIter k (x+2^k*u)+1 := by
  let A := 3^oddCount k x
  obtain ⟨v,_,hit⟩ := odd_target (A:=A) ((show Nat.Coprime 3 2 by decide).pow_left _) (by unfold A;positivity)
    (TcIter k x+1) N 0 0
  let M := 2^k*2^N
  let r := x+2^k*v
  have mp : 0<M := by unfold M;positivity
  obtain ⟨z,lo,big,h,run⟩ := run_band R M (r%M) (r+2^k*L) H mp (Nat.mod_lt _ mp)
  obtain ⟨d,hd⟩ := (Nat.modEq_iff_dvd' (by omega : r≤z)).mp (show r ≡ z [MOD M] from h.symm)
  let u := v+2^N*d
  have eq : z=x+2^k*u := by
    unfold u;rw [mul_add,← add_assoc,← mul_assoc];change z=r+M*d;omega
  have lu : L≤u := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^k)
    unfold r at lo;omega
  refine ⟨u,lu,eq ▸ (show FloorBand z H R from ⟨big,run⟩),?_⟩
  rw [(shift k x u).2,show TcIter k x+A*u+1=TcIter k x+1+A*v+2^N*(A*d) by unfold u;ring]
  exact dvd_add (Nat.modEq_zero_iff_dvd.mp hit) (dvd_mul_right _ _)
#print axioms band_odd_extension

/-- 任意指定的加速前缀都能接上任意长纯奇数轮，同时在任意长的重置窗口达到下界。 -/
theorem floor_odd_extension (x k N R L : ℕ) :
    ∃ u ≥ L, FloorRun (x+2^k*u) R ∧ 2^N ∣ TcIter k (x+2^k*u)+1 := by
  obtain ⟨u,h,⟨_,f⟩,e⟩ := band_odd_extension x k N R L 0
  exact ⟨u,h,(f _ (by simp) (by simp)).2,e⟩
#print axioms floor_odd_extension

/-- 任意同轮、同奇数计数的汇合都能在任意长的最小重置前缀中重现，保留起点差。 -/
theorem floor_merge_extension {x a k : ℕ} (lt : a<x) (pa : 0<a)
    (same : oddCount k a=oddCount k x) (meet : TcIter k a=TcIter k x) (N R L : ℕ) :
    ∃ u ≥ L, FloorRun (x+2^k*u) R ∧ 2^N ∣ TcIter k (x+2^k*u)+1 ∧
      TcIter k (a+2^k*u)=TcIter k (x+2^k*u) ∧
      ¬LeastCounterexample.IsLeast (x+2^k*u) := by
  obtain ⟨u,ul,f,h⟩ := floor_odd_extension x k N R L
  have e : TcIter k (a+2^k*u)=TcIter k (x+2^k*u) := by
    rw [(shift k a u).2,(shift k x u).2,same,meet]
  refine ⟨u,ul,f,h,e,?_⟩
  intro bad
  rw [TcIter_eq_citer,TcIter_eq_citer] at e
  exact least_no_shared bad (by omega : 0<a+2^k*u) (by omega) e
#print axioms floor_merge_extension

theorem spaced_band_rise (N R L H : ℕ) : ∃ x ≥ L, 2<x ∧ FloorBand x (H+2) R ∧ Spaced x 34 ∧
    (∀ i : Fin 34, x < TcIter (i.val+1) x) ∧
    ∃ y z, Walk x 22 12 y ∧ Walk (x-2) 22 12 y ∧ Walk y N 0 z ∧ x<y ∧ 2^N*(z+1)=3^N*(y+1) := by
  let A := 3^22
  let b := 30882430712
  obtain ⟨u,ul,f,dv⟩ := band_odd_extension 16906889895 34 N R L (H+2)
  rw [(shift _ _ _).2,show oddCount 34 16906889895=22 by decide +kernel,
      show TcIter 34 16906889895=30882430712 by decide +kernel] at dv
  obtain ⟨q,hq⟩ := dv
  obtain ⟨z,w,t⟩ := odd_lift N q (b+A*u) hq
  obtain ⟨s,p,hx,hy⟩ := spaced_merge_family u
  refine ⟨_,by omega,by omega,f,s,p,_,z,hx,hy,w,?_,?_⟩
  · norm_num;omega
  · change 2^N*(z+1)=3^N*(b+A*u+1)
    rw [hq,t,mul_left_comm]
#print axioms spaced_band_rise
theorem spaced_floor_rise (N R L : ℕ) : ∃ x ≥ L, 2<x ∧ FloorRun x R ∧ Spaced x 34 ∧
    (∀ i : Fin 34, x < TcIter (i.val+1) x) ∧
    ∃ y z, Walk x 22 12 y ∧ Walk (x-2) 22 12 y ∧ Walk y N 0 z ∧ x<y ∧ 2^N*(z+1)=3^N*(y+1) := by
  obtain ⟨x,l,p,⟨_,f⟩,q⟩ := spaced_band_rise N R L 0
  exact ⟨x,l,p,(f x (by omega) (by omega)).2,q⟩
#print axioms spaced_floor_rise

/-- 同一指标、同一重置下界记录内，连续四数同轮汇合，右邻却已下降。 -/
theorem band_four_contrast (N R L H : ℕ) : ∃ x ≥ L, FloorBand x (H+3) R ∧
    (∀ i : Fin 34, x < TcIter (i.val+1) x) ∧ TcIter 34 (x+1) < x ∧
    (∀ j : Fin 4, Walk (x-j.val) 22 12 (TcIter 34 x)) ∧ 2^N ∣ TcIter 34 x+1 := by
  obtain ⟨u,ul,f,h⟩ := band_odd_extension 16906889895 34 N R L (H+3)
  obtain ⟨_,g,_,_⟩ := spaced_merge_family u
  refine ⟨_,by omega,f,g,?_,?_,h⟩
  · rw [show 16906889895+2^34*u+1=16906889896+2^34*u by omega,(shift _ _ _).2,
        show oddCount 34 16906889896=9 by decide +kernel,
        show TcIter 34 16906889896=19372 by decide +kernel]
    norm_num;omega
  intro j
  have data : ∀ i : Fin 4, oddCount 34 (16906889895-i.val)=22 ∧
      TcIter 34 (16906889895-i.val)=30882430712 := by decide +kernel
  have sz := j.isLt
  rw [show 16906889895+2^34*u-j.val=16906889895-j.val+2^34*u by omega]
  obtain ⟨s,w,e⟩ := accel_walk 34 (16906889895-j.val+2^34*u)
  rw [(shift _ _ _).1,(data j).1] at e
  rw [(shift _ _ _).1,(shift _ _ _).2,(data j).1,(data j).2,show s=12 by omega] at w
  rw [(shift 34 16906889895 u).2,show oddCount 34 16906889895=22 by decide +kernel,
      show TcIter 34 16906889895=30882430712 by decide +kernel]
  exact w
#print axioms band_four_contrast

/-- 任意长的持续增长都可和第 34 轮的较小起点汇合并存。 -/
theorem spaced_arbitrary_rise (N L : ℕ) : ∃ x ≥ L, 2<x ∧ Spaced x 34 ∧
    (∀ i : Fin 34, x < TcIter (i.val+1) x) ∧
    ∃ y z, Walk x 22 12 y ∧ Walk (x-2) 22 12 y ∧ Walk y N 0 z ∧ x<y ∧ 2^N*(z+1)=3^N*(y+1) := by
  obtain ⟨x,h,b,_,t⟩ := spaced_floor_rise N 0 L
  exact ⟨x,h,b,t⟩
#print axioms spaced_arbitrary_rise



/-- 无界轨道按单独折半采样，任一获胜比例左闭右开区间都有统一的等待上界。 -/
theorem winner_interval {x : ℕ} (p : 0<x) (unb : ¬ ∃ C, ∀ t, citer t x ≤ C)
    {r t : ℝ} (rp : 0<r) (lt : r<t) (hi : t<1) :
    ∃ B : ℕ, ∀ a y : ℕ → ℕ, (∀ s, Walk x (a s) s (y s)) → ∀ L : ℕ,
    ∃ i < B, r*y (L+i) ≤ (J 3 (y (L+i)):ℝ) ∧ (J 3 (y (L+i)):ℝ) < t*y (L+i) := by
  have law := (unbounded_iff_winner_law p).mp unb
  have d : 0 < log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have g : winnerCDF r < winnerCDF t := by
    unfold winnerCDF
    exact div_lt_div_of_pos_right (sub_lt_sub_left (log_lt_log (by linarith : 0<3-t) (by linarith : 3-t<3-r)) _) d
  let e := (winnerCDF t-winnerCDF r)/2
  have ep : 0<e := half_pos (sub_pos.mpr g)
  obtain ⟨A,f⟩ := law r rp (lt.trans hi) e ep
  obtain ⟨B,h⟩ := law t (rp.trans lt) hi e ep
  refine ⟨A+B,fun a y w L => ?_⟩
  by_contra! bad
  have v := (abs_lt.mp (f a y w L (A+B) (by omega))).2
  have u := (abs_lt.mp (h a y w L (A+B) (by omega))).1
  have comp : (∑ i ∈ range (A+B), if (J 3 (y (L+i)):ℝ) < t*y (L+i) then (1:ℝ) else 0) ≤
      ∑ i ∈ range (A+B), if (J 3 (y (L+i)):ℝ) < r*y (L+i) then (1:ℝ) else 0 := by
    apply sum_le_sum
    intro i hi'
    have b := bad i (mem_range.mp hi')
    split_ifs with h₁ h₂ <;> try norm_num
    exact (not_lt.mpr (b (le_of_not_gt h₂)) h₁).elim
  unfold e at v u
  linarith only [v,u,comp]
#print axioms winner_interval

private theorem band_of_winner {x H R : ℕ}
    (low : 3*H+1 ≤ J 3 x)
    (high : 5*3^(2*R)*2^R*(J 3 x+3*H+1)+H ≤ x) : FloorBand x H R := by
  let B := J 3 x+3*H
  let A := 5*3^(2*R)*2^R
  have large : A*(B+1)+H ≤ x := high
  have base : 5 ≤ A := by unfold A;exact (Nat.le_mul_of_pos_right 5 (by positivity : 0<3^(2*R))).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have e := Nat.mul_le_mul_right (B+1) base
  have bx : 5*(J 3 x+3*H+1)+H ≤ x := by unfold B at *;omega
  have pos : 0<x := by omega
  obtain ⟨i,ix⟩ := Nat.exists_eq_succ_of_ne_zero (show dfind 3 (2*x) ≠ 0 by
    intro q;have g := dfind_spec 3 (2*x) (by decide);rw [q] at g;change 2*x<1 at g;omega)
  have d : D 3 (i+1) = (3*D 3 i+1)/2 := rfl
  have j := J_ow 3 (by decide) x pos
  change J 3 x=3*x-D 3 (dfind 3 (2*x)) at j
  rw [ix] at j
  change J 3 x=3*x-D 3 (i+1) at j
  have up := D_dfind_le_qmul 3 _ (by decide) pos
  rw [ix] at up
  change D 3 (i+1) ≤ 3*x at up
  refine ⟨by omega,?_⟩
  intro z lo hi
  have iz := next_index z i (by omega) (by omega)
  refine ⟨iz.trans ix.symm,?_⟩
  intro s hs o y w
  by_cases sp : 0<s
  · apply phase_run_one (B:=B) w sp
    · apply le_trans _ (show A*(B+1) ≤ z by omega)
      unfold A;gcongr
    · rw [iz];unfold B;omega
  have hs' : s=0 := by omega
  subst s;rw [zero_resets w];simp

/-- 对任意固定重置长度，无界轨道必以有界等待进入半径与中心成比例的最小重置区。 -/
theorem unbounded_wide_windows {x : ℕ} (p : 0<x) (unb : ¬ ∃ C, ∀ t, citer t x ≤ C)
    (R : ℕ) : ∃ B : ℕ, ∀ a y : ℕ → ℕ, (∀ s, Walk x (a s) s (y s)) → ∀ L : ℕ,
    ∃ i < B, FloorBand (y (L+i)) (y (L+i)/(80*18^R)) R := by
  let A := 5*3^(2*R)*2^R
  let K := 4*A
  have ap : 0<A := by unfold A;positivity
  have kp : 0<(K:ℝ) := by unfold K;positivity
  have kt : 2<(K:ℝ) := by exact_mod_cast (show 2<K by unfold K;omega)
  obtain ⟨B,b⟩ := winner_interval p unb (r:=1/K) (t:=2/K) (by positivity)
    (div_lt_div_of_pos_right (by norm_num) kp) ((div_lt_one kp).mpr kt)
  have inj : Function.Injective (fun t => citer t x) := by
    by_contra ne;exact unb (PeriodBridge.bounded_of_repeat ne)
  have lim := inj.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at lim
  obtain ⟨M,m⟩ := eventually_atTop.mp (tendsto_atTop.mp lim (4*K))
  have denom : 80*18^R = 4*K := by
    unfold K A;rw [pow_mul,show 18=3^2*2 by decide,mul_pow];ring
  rw [denom]
  refine ⟨M+B,fun a y w L => ?_⟩
  obtain ⟨i,ib,l,h⟩ := b a y w (L+M)
  rw [add_assoc] at l h
  let z := y (L+(M+i))
  have gz : 4*K ≤ z := by
    unfold z;rw [← (w (L+(M+i))).standard.1];exact m _ (by omega)
  let H := z/(4*K)
  have big : K*(3*H+1) ≤ z := by
    have v : 4*K*H ≤ z := Nat.mul_div_le z (4*K)
    have h : 1 ≤ H := (Nat.le_div_iff_mul_le (by unfold K;positivity : 0<4*K)).mpr (by simpa using gz)
    exact (Nat.mul_le_mul_left K (show 3*H+1 ≤ 4*H by omega)).trans (by rw [← mul_assoc,mul_comm K];exact v)
  rw [div_mul_eq_mul_div,div_le_iff₀ kp,one_mul,mul_comm _ (K:ℝ)] at l
  rw [div_mul_eq_mul_div,lt_div_iff₀ kp,mul_comm _ (K:ℝ)] at h
  have lo : z ≤ K*J 3 z := by exact_mod_cast l
  have hi : K*J 3 z < 2*z := by exact_mod_cast h
  have low := Nat.le_of_mul_le_mul_left (big.trans lo) (by unfold K;omega : 0<K)
  refine ⟨M+i,by omega,band_of_winner low ?_⟩
  change A*(J 3 z+3*H+1)+H ≤ z
  have v := Nat.le_mul_of_pos_left (3*H+1) ap
  unfold K at hi big
  rw [mul_assoc] at hi big
  rw [add_assoc,mul_add];omega
#print axioms unbounded_wide_windows

/-- 无界性等价于：每个精度都有统一窗口，窗口中出现相对宽的整段最小记录。 -/
theorem unbounded_iff_wide_windows {x : ℕ} (p : 0<x) :
    (¬ ∃ C, ∀ t, citer t x ≤ C) ↔ ∀ R : ℕ, ∃ B : ℕ, ∀ a y : ℕ → ℕ,
    (∀ s, Walk x (a s) s (y s)) → ∀ L : ℕ,
    ∃ i < B, FloorBand (y (L+i)) (y (L+i)/(80*18^R)) R := by
  refine ⟨unbounded_wide_windows p,fun h => (unbounded_iff_runs p).mpr ?_⟩
  intro R
  choose a y w using (fun s => blocks s x)
  obtain ⟨B,b⟩ := h R
  obtain ⟨i,_,_,f⟩ := b a y w 0
  refine ⟨2*a (0+i)+(0+i),?_⟩
  rw [(w (0+i)).standard.1]
  exact (f (y (0+i)) (Nat.le_add_right _ _) (Nat.le_add_right _ _)).2
#print axioms unbounded_iff_wide_windows

/-! ## 重叠重置窗口的周期与单侧逼近 -/

/-- 同一轨道上两个最小重置窗口重叠，当且仅当平移后各前缀取整均无进位。 -/
theorem floor_overlap {x o s y R : ℕ} (pos : 0<x) (w : Walk x o s y)
    (f : FloorRun x R) (le : s≤R) : FloorRun y (R-s) ↔
    ∀ j ≤ R-s, ⌊resetRate*(s+j:ℕ)⌋₊ = ⌊resetRate*s⌋₊ + ⌊resetRate*j⌋₊ := by
  constructor
  · intro g j hj
    obtain ⟨a,z,v⟩ := blocks j y
    have t := resets_add w v pos
    rwa [f _ (by omega) _ _ (chain_walk w v),f _ le _ _ w,g _ hj _ _ v] at t
  intro h j hj a z v
  have t := resets_add w v pos
  rw [f _ (by omega) _ _ (chain_walk w v),f _ le _ _ w,h j hj] at t
  omega
#print axioms floor_overlap

/-- 一次重叠迫使整段中每个整倍数都没有进位。 -/
theorem overlap_multiples {x o s y R : ℕ} (pos : 0<x) (w : Walk x o s y)
    (f : FloorRun x R) (g : FloorRun y (R-s)) (le : s≤R) (k : ℕ) (cap : k*s≤R) :
    ⌊resetRate*(k*s:ℕ)⌋₊ = k*⌊resetRate*s⌋₊ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,add_comm] at cap
    rw [Nat.succ_mul,add_comm, (floor_overlap pos w f le).mp g (k*s) (by omega),ih (by omega),Nat.succ_mul,add_comm]
#print axioms overlap_multiples

/-- 不要求轨道无界。若重叠覆盖 k 个间距，则重置率有一个单侧有理逼近。 -/
theorem overlap_error {x o s y R k : ℕ} (pos : 0<x) (w : Walk x o s y)
    (f : FloorRun x R) (g : FloorRun y (R-s)) (sp : 0<s) (kp : 0<k) (cap : k*s≤R) :
    0 < resetRate-(⌊resetRate*s⌋₊:ℝ)/s ∧ resetRate-(⌊resetRate*s⌋₊:ℝ)/s < 1/(k*s:ℕ) := by
  have p := rate_pos
  have t := Nat.lt_floor_add_one (resetRate*(k*s:ℕ))
  rw [overlap_multiples pos w f g ((Nat.le_mul_of_pos_left _ kp).trans cap) k cap] at t
  push_cast at t ⊢
  constructor
  · refine sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr ((Nat.floor_le (by positivity)).lt_of_ne ?_))
    intro e
    apply reset_irrational.ne_rational (⌊resetRate*s⌋₊:ℤ) s
    push_cast;exact (eq_div_iff (by positivity)).mpr e.symm
  · rw [lt_div_iff₀ (by positivity)]
    rw [mul_comm (k:ℝ),← mul_assoc,sub_mul,div_mul_cancel₀ _ (by positivity)]
    linarith only [t]
#print axioms overlap_error

/-- OpenAI 第 382 组周期域逼近接口的应用；这里没有无条件假定外部结果。 -/
theorem overlap_of_sharp (sharp : Sharp resetRate) {v : ℝ} (hv : 2<v) :
    ∃ N : ℕ, ∀ {x o s y R k : ℕ}, 0<x → Walk x o s y → FloorRun x R → FloorRun y (R-s) →
      N ≤ s → 0<k → k*s≤R → ((k*s:ℕ):ℝ) < (s:ℝ)^v := by
  obtain ⟨N,h⟩ := eventually_atTop.mp (sharp_bound sharp hv)
  refine ⟨N+1,?_⟩
  intro x o s y R k pos w f g big kp cap
  have sp : 0<s := by omega
  obtain ⟨l,u⟩ := overlap_error pos w f g sp kp cap
  have b := h s (by omega) (⌊resetRate*s⌋₊:ℤ)
  rw [Int.cast_natCast] at b
  specialize b (sub_pos.mp l).ne'
  rw [abs_of_pos l,Real.rpow_neg (by positivity)] at b
  rw [one_div] at u
  exact (inv_lt_inv₀ (by positivity) (by positivity)).mp (b.trans_lt u)
#print axioms overlap_of_sharp

/-- 周期域包含两个对数就包含重置率。 -/
theorem reset_sharp_via_field (F : Subfield ℂ)
    (logs : ∀ z : ℂ, IsAlgebraic ℚ (Complex.exp z) → z ∈ F)
    (approx : ∀ ξ : ℝ, (ξ : ℂ) ∈ F → Irrational ξ → Sharp ξ) : Sharp resetRate := by
  have l (n : ℕ) (p : 0<n) : ((log n:ℝ):ℂ) ∈ F := by
    apply logs
    rw [← Complex.ofReal_exp,Real.exp_log (by positivity)]
    simpa using (isAlgebraic_algebraMap (A:=ℂ) (n:ℚ))
  apply approx _ _ reset_irrational
  unfold resetRate
  rw [Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_ofNat]
  have a : ((log 2:ℝ):ℂ) ∈ F := by simpa using l 2 (by decide)
  have b : ((log 3:ℝ):ℂ) ∈ F := by simpa using l 3 (by decide)
  exact F.sub_mem (by norm_num) (F.div_mem a (F.sub_mem b a))
#print axioms reset_sharp_via_field

/-- 一个有限记录的两个周期若长度之和不超过记录长度加一，则每周期平均增量相同。 -/
private theorem period_slopes (F : ℕ → ℕ) (R s t : ℕ) (sp : 0<s) (tp : 0<t) (cap : s+t≤R+1)
    (u : ∀ j ≤ R-s, F (s+j) = F s + F j) (v : ∀ j ≤ R-t, F (t+j) = F t + F j) :
    F s*t = F t*s := by
  rcases lt_trichotomy s t with lt|eq|gt
  · have diff (j : ℕ) (le : j ≤ R-s-(t-s)) : F (t-s+j) = F (t-s) + F j := by
      have b := u (t-s+j) (by omega)
      rw [← add_assoc,Nat.add_sub_of_le lt.le] at b
      have c := u (t-s) (by omega)
      rw [Nat.add_sub_of_le lt.le] at c
      have := v j (by omega)
      omega
    have q := period_slopes F (R-s) s (t-s) sp (by omega) (by omega) (fun j hj => u j (by omega)) diff
    have c := u (t-s) (by omega)
    rw [Nat.add_sub_of_le lt.le] at c
    rw [c,add_mul,← q,← mul_add,Nat.add_sub_of_le lt.le]
  · rw [eq]
  · exact (period_slopes F R t s tp sp (by omega) v u).symm
termination_by 2*s+t
decreasing_by all_goals omega

/-- 两个重叠窗口即使不覆盖公倍数，仍然锁定相同的平均重置率。 -/
theorem overlap_rigidity {x o s y a t z R : ℕ} (pos : 0<x)
    (u : Walk x o s y) (v : Walk x a t z) (f : FloorRun x R)
    (g : FloorRun y (R-s)) (h : FloorRun z (R-t))
    (sp : 0<s) (tp : 0<t) (cap : s+t≤R+1) :
    ⌊resetRate*s⌋₊ * t = ⌊resetRate*t⌋₊ * s := by
  exact period_slopes (fun i => ⌊resetRate*i⌋₊) R s t sp tp cap
    ((floor_overlap pos u f (by omega)).mp g) ((floor_overlap pos v f (by omega)).mp h)
#print axioms overlap_rigidity

/-! ## 任意旋转前缀的纯折半复制与统一等待 -/

/-- 以单独折半为时钟的有限旋转记录。 -/
def RotationRun (x N : ℕ) (α : ℝ) : Prop := ∀ s ≤ N, ∀ o y, Walk x o s y →
    resets (o+s) x = ⌊α+resetRate*s⌋₊

private theorem rotation_offset (N : ℕ) {α : ℝ} (ha : 0≤α) (hb : α<1) :
    ∃ j : ℕ, ∀ s ≤ N, ⌊resetRate*(j+s:ℕ)⌋₊ = ⌊resetRate*j⌋₊ + ⌊α+resetRate*s⌋₊ := by
  let f (s : ℕ) := α+resetRate*s-⌊α+resetRate*s⌋₊
  obtain ⟨i,_,best⟩ := exists_max_image (range (N+1)) f (by exact ⟨0,mem_range.mpr (by omega)⟩)
  have l : f i < 1 := by unfold f;linarith [Nat.lt_floor_add_one (α+resetRate*i)]
  obtain ⟨j,m,lo,hi⟩ := cut_near (le_max_left 0 (f i-α)) (max_lt (show 0<1-α by linarith) (by linarith))
  have p := rate_pos
  have eq : (⌊resetRate*j⌋₊:ℝ) = m-1 := by
    have a := Nat.floor_le (by positivity : 0 ≤ resetRate*j)
    have b := Nat.lt_floor_add_one (resetRate*j)
    have u : (⌊resetRate*j⌋₊:ℤ) < m := by exact_mod_cast (show (⌊resetRate*j⌋₊:ℝ)<m by linarith [(max_lt_iff.mp lo).1])
    have v : m < (⌊resetRate*j⌋₊:ℤ)+2 := by exact_mod_cast (show (m:ℝ)<(⌊resetRate*j⌋₊:ℝ)+2 by linarith)
    exact_mod_cast (show (⌊resetRate*j⌋₊:ℤ)=m-1 by omega)
  refine ⟨j,fun s hs => ?_⟩
  have b := (best s (mem_range.mpr (by omega))).trans_lt ((max_lt_iff.mp lo).2 |> fun h => show f i < (m:ℝ)-resetRate*j+α by linarith)
  unfold f at b
  apply (Nat.floor_eq_iff (by positivity)).mpr
  push_cast;rw [eq];constructor <;> linarith [Nat.floor_le (by positivity : 0 ≤ α+resetRate*s)]

private theorem rotation_from_floor {N j x : ℕ} {α : ℝ} (pos : 0<x)
    (h : ∀ s ≤ N, ⌊resetRate*(j+s:ℕ)⌋₊ = ⌊resetRate*j⌋₊ + ⌊α+resetRate*s⌋₊)
    (run : FloorRun (2^j*x) (j+N)) : RotationRun x N α := by
  intro s hs o y w
  have u := dyadic_walk j x
  have t := resets_add u w (by positivity)
  rw [run _ (by omega) _ _ (chain_walk u w),run _ (by omega) _ _ u,h s hs] at t
  omega


/-- 固定长度后，一个统一上界适用于全部截距、全部正整数终点、所有起始指数。 -/
theorem uniform_dyadic_rotation (N : ℕ) : ∃ B : ℕ, ∀ x L : ℕ, 0<x → ∀ α : ℝ, 0≤α → α<1 →
    ∃ k ≥ L, k≤L+B ∧ N<k ∧ citer k (2^k*x)=x ∧ RotationRun (2^k*x) N α := by
  have finite (i : Fin (N+1)) : ∃ j : ℕ, ∀ s : Fin (N+1),
      ⌊resetRate*(j+s.val:ℕ)⌋₊ = ⌊resetRate*j⌋₊ + cutProfile N i s := by
    obtain ⟨lo,hi,_⟩ := cut_range i.val
    obtain ⟨j,h⟩ := rotation_offset N lo hi
    exact ⟨j,fun s => h _ (by omega)⟩
  choose j hj using finite
  obtain ⟨m,_,best⟩ := exists_max_image univ j (by exact ⟨0,mem_univ _⟩)
  obtain ⟨b,lt,recb⟩ := longer_record (j m+N)
  obtain ⟨B,h⟩ := floor_wait b
  refine ⟨B+b,fun x L pos α ha hb => ?_⟩
  obtain ⟨i,f⟩ := choose_cut N ha hb
  have le := best i (mem_univ _)
  obtain ⟨k,kl,ku,eq⟩ := h x L pos
  have run := run_of_record (by positivity) lt recb (dyadic_walk b (2^k*x)) (by simpa using eq)
  refine ⟨b+k-j i,by omega,by omega,by omega,strip _ _,rotation_from_floor (j:=j i) (by positivity) ?_ ?_⟩
  · intro s hs
    let t : Fin (N+1) := ⟨s,by omega⟩
    have e := hj i t
    rw [← f t] at e
    exact e
  · rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega : j i≤b+k),pow_add,mul_assoc]
    exact fun s hs => run s (by omega)
#print axioms uniform_dyadic_rotation
/-- 任意有限旋转记录都出现在纯折半至 1 的轨道上。 -/
theorem rotation_dyadic (N L : ℕ) {α : ℝ} (ha : 0≤α) (hb : α<1) :
    ∃ k ≥ L, N<k ∧ citer k (2^k)=1 ∧ RotationRun (2^k) N α := by
  obtain ⟨_,b⟩ := uniform_dyadic_rotation N
  obtain ⟨k,h,_,f,r,d⟩ := b 1 L (by decide) α ha hb
  rw [mul_one] at r d
  exact ⟨k,h,f,r,d⟩
#print axioms rotation_dyadic

/-- 中心余数与整段重置记录独立指定。 -/
theorem rotation_band (N M r L H : ℕ) (mp : 0<M) (small : r<M) {α : ℝ} (ha : 0≤α) (hb : α<1) :
    ∃ x ≥ L, H<x ∧ x%M=r ∧ ∀ y, x≤y+H → y≤x+H → RotationRun y N α := by
  obtain ⟨j,h⟩ := rotation_offset N ha hb
  have jp : 0<2^j := by positivity
  obtain ⟨z,l,p,e,g⟩ := run_band (j+N) (2^j*M) (2^j*r) (2^j*L) (2^j*H)
    (by positivity) (Nat.mul_lt_mul_of_pos_left small jp)
  obtain ⟨x,rfl⟩ : 2^j ∣ z := by
    have q := Nat.mod_add_div z (2^j*M)
    rw [e,mul_assoc,← mul_add] at q
    exact ⟨_,q.symm⟩
  have b := Nat.lt_of_mul_lt_mul_left p
  refine ⟨x,Nat.le_of_mul_le_mul_left l jp,b,?_,?_⟩
  · rw [Nat.mul_mod_mul_left] at e
    exact Nat.eq_of_mul_eq_mul_left jp e
  intro y lo hi
  apply rotation_from_floor (by omega) h
  apply (g (2^j*y) _ _).2 <;> rw [← mul_add] <;> exact Nat.mul_le_mul_left _ (by omega)
#print axioms rotation_band

/-- 只比较同样多次单独折半后的累计读数，不要求奇偶字或实际步数相同。 -/
def DyadicCopy (u N k : ℕ) : Prop := N≤k ∧ ∀ s ≤ N, ∀ a z, Walk u a s z →
    resets (a+s) u = resets s (2^k)

private theorem copy_of_rotation {u N k : ℕ} {α : ℝ} (h : RotationRun u N α)
    (q : RotationRun (2^k) N α) (big : N≤k) : DyadicCopy u N k := by
  refine ⟨big,fun s hs a z w => ?_⟩
  have d : Walk (2^k) 0 s (2^(k-s)) := by
    simpa only [← pow_add,Nat.add_sub_of_le (hs.trans big)] using dyadic_walk s (2^(k-s))
  simpa only [zero_add] using (h _ hs a z w).trans (q _ hs 0 _ d).symm

/-- 有界轨道存在统一的禁止复制长度，起点沿轨道任意移动也不例外。 -/
theorem bounded_copy_cap {x : ℕ} (pos : 0<x) (bound : ∃ C, ∀ t, citer t x ≤ C) :
    ∃ N, ∀ i k, ¬ DyadicCopy (citer i x) N k := by
  obtain ⟨C,cap⟩ := bound
  let D := log 3-log 2
  have dp : 0<D := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have ex (u : ℕ) : ∃ n, (∃ i, citer i x=u) → ∃ a z, Walk u a n z ∧
      log 3/D < (resets (a+n) u:ℝ)-resetRate*n := by
    by_cases e : ∃ i, citer i x=u
    · obtain ⟨i,rfl⟩ := e
      obtain ⟨a,n,z,w,g⟩ := (bounded_iff_positive_excess (CycleMinimal.citer_pos x pos i)).mp
        ⟨C,fun t => by rw [citer_add];exact cap _⟩ (log 3/D)
      exact ⟨n,fun _ => ⟨a,z,w,g⟩⟩
    exact ⟨0,fun g => (e g).elim⟩
  choose n hn using ex
  refine ⟨(range (C+1)).sup n,fun M k => ?_⟩
  rintro ⟨kn,f⟩
  let u := citer M x
  have le : n u ≤ (range (C+1)).sup n := le_sup (f:=n) (mem_range.mpr (Nat.lt_succ_of_le (cap M)))
  obtain ⟨a,z,w,g⟩ := hn u ⟨M,rfl⟩
  rw [f _ le _ _ w] at g
  have t := (div_lt_iff₀ dp).mp g
  unfold resetRate D at t
  rw [sub_mul,sub_mul,div_mul_eq_mul_div,sub_mul,div_mul_cancel₀ _ dp.ne'] at t
  have e := index_balance (dyadic_walk (n u) (2^(k-n u))) (by positivity)
  rw [← pow_add,Nat.add_sub_of_le (le.trans kn),zero_add] at e
  have v := congrArg (fun j : ℕ => (j:ℝ)) e
  have lo := (phase_log (2^k) (by positivity)).1
  have hi := (phase_log (2^(k-n u)) (by positivity)).2
  push_cast at lo hi v
  rw [log_pow] at lo hi
  rw [Nat.cast_sub (le.trans kn)] at hi
  linarith only [lo,hi,t,congrArg (fun r : ℝ => r*(log 3-log 2)) v]
#print axioms bounded_copy_cap

/-- 无界当且仅当每种固定长度的充分晚窗口都能在纯折半到 1 的轨道上复现。 -/
theorem unbounded_iff_dyadic_copy {x : ℕ} (pos : 0<x) :
    (¬ ∃ C, ∀ t, citer t x ≤ C) ↔ ∀ N : ℕ, ∃ M B : ℕ, ∀ i ≥ M, ∀ L : ℕ,
      ∃ k ≥ L, k≤L+B ∧ DyadicCopy (citer i x) N k := by
  constructor
  · intro h N
    have inj : Function.Injective fun i => citer i x := by
      by_contra ne;exact h (bounded_of_repeat ne)
    obtain ⟨M,m⟩ := late_rotation pos inj N
    obtain ⟨B,b⟩ := uniform_dyadic_rotation N
    refine ⟨M,B,fun i hi L => ?_⟩
    obtain ⟨α,l,r,q⟩ := m i hi
    obtain ⟨k,u,v,w,_,d⟩ := b 1 L (by decide) α l r
    rw [mul_one] at d
    exact ⟨k,u,v,copy_of_rotation q d w.le⟩
  intro h
  rintro ⟨C,cap⟩
  obtain ⟨N,g⟩ := bounded_copy_cap pos ⟨C,cap⟩
  obtain ⟨M,_,b⟩ := h N
  obtain ⟨k,_,_,q⟩ := b M le_rfl 0
  exact g M k q
#print axioms unbounded_iff_dyadic_copy

/-- 甚至只要求每种长度能复制一次，起点、指数都不受限制。 -/
theorem unbounded_iff_one_copy {x : ℕ} (pos : 0<x) :
    (¬ ∃ C, ∀ t, citer t x ≤ C) ↔ ∀ N, ∃ i k, DyadicCopy (citer i x) N k := by
  constructor
  · intro h N
    obtain ⟨M,_,b⟩ := (unbounded_iff_dyadic_copy pos).mp h N
    obtain ⟨k,_,_,q⟩ := b M le_rfl 0
    exact ⟨M,k,q⟩
  intro h bd
  obtain ⟨N,g⟩ := bounded_copy_cap pos bd
  obtain ⟨i,k,q⟩ := h N
  exact g i k q
#print axioms unbounded_iff_one_copy

/-- 既能复现任意真实奇偶字，也能在纯折半到 1 的轨道复现完全相同的重置字。 -/
theorem rotation_pattern (N p z L : ℕ) {α : ℝ} (ha : 0≤α) (hb : α<1) :
    ∃ x ≥ L, 0<x ∧ pattern p z = pattern p x ∧ RotationRun x N α ∧
    ∃ k ≥ L, N<k ∧ citer k (2^k)=1 ∧ DyadicCopy x N k := by
  let m := 2^bits p z
  have mp : 0<m := by unfold m;positivity
  obtain ⟨x,h,pos,e,f⟩ := rotation_band N m (z%m) L 0 mp (Nat.mod_lt _ mp) ha hb
  obtain ⟨k,l,b,r,d⟩ := rotation_dyadic N L ha hb
  have q := f x (by omega) (by omega)
  exact ⟨x,h,pos,(pattern_iff_bits p z x).mpr e.symm,q,k,l,b,r,copy_of_rotation q d b.le⟩
#print axioms rotation_pattern

/-! ## 固定长度的复制判据与短记录复杂度 -/


/-- 单独折半不足 568 次时，若整个片段保持高位，累计偏差严格小于 1。 -/
theorem short_rotation_upper {x o s y : ℕ} (p : Walk x o s y) (short : s < 568)
    (high : ∀ t ≤ 2*o+s, 100000 ≤ citer t x) :
    (resets (o+s) x:ℝ)-resetRate*s < 1 := by
  by_cases h : s=0
  · subst s;rw [zero_resets p];norm_num
  have sp : 0<s := by omega
  have px : 0<x := lt_of_lt_of_le (by decide : 0<100000) (high 0 (by omega))
  have py : 0<y := p.standard.1 ▸ CycleMinimal.citer_pos _ px _
  have dp : 0<log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  by_contra! bad
  have r := mul_le_mul_of_nonneg_right bad dp.le
  unfold resetRate at r
  rw [sub_mul,sub_mul,div_mul_eq_mul_div,sub_mul,div_mul_cancel₀ _ dp.ne'] at r
  let a := 2*s+1-resets (o+s) x
  have e : (a:ℝ) = 2*s+1-(resets (o+s) x:ℝ) := by
    unfold a;rw [Nat.cast_sub (by have := reset_le_halves p;omega)];push_cast;rfl
  have lo : 0 ≤ (s:ℝ)*log 2-a*(log 3-log 2) := by rw [e];linarith only [r]
  have v : (s:ℝ)*log 2-a*(log 3-log 2) ≤ ((s:ℝ)+10)/200000 := by
    rw [e];linarith only [(winner_segment p (by decide : 0<100000) high).2,(winner_range px).2,(winner_range py).1]
  exact short_gap_cost sp short (by linarith only [lo]) v
#print axioms short_rotation_upper

/-- 只要全程保持高位，重置记录的总计数就不能与短周期的 100000 次重复吻合。 -/
theorem no_short_rate {x o s y r : ℕ} (w : Walk x o (100000*s) y)
    (sp : 0<s) (short : s<568) (high : ∀ t ≤ 2*o+100000*s, 100000 ≤ citer t x) :
    resets (o+100000*s) x ≠ 100000*r := by
  intro e
  have le := reset_le_halves w
  let a := 2*s-r
  have eq : (a:ℝ) = 2*s-(r:ℝ) := by unfold a;rw [Nat.cast_sub (by omega)];push_cast;rfl
  have px : 0<x := lt_of_lt_of_le (by decide : 0<100000) (high 0 (by omega))
  have py : 0<y := w.standard.1 ▸ CycleMinimal.citer_pos _ px _
  have l := strict_lower w px
  rw [e] at l
  have dp : 0<log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have u := (winner_segment w (by decide : 0<100000) high).2
  rw [e] at u
  push_cast at u l
  have d := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/2)
  rw [log_div (by norm_num) (by norm_num)] at d
  apply short_gap_cost (a:=a) sp short
  · have v := mul_lt_mul_of_pos_right l dp
    unfold resetRate at v
    field_simp at v
    rw [eq];linarith only [v,d]
  · rw [eq];linarith only [u,d,(winner_range px).2,(winner_range py).1]
#print axioms no_short_rate

/-- 避开 1 的轨道，包括潜在非平凡周期，处处可用 567 长旋转记录。 -/
theorem avoiding_rotation {x : ℕ} (high : ∀ t, 100000 ≤ citer t x) (i : ℕ) :
    ∃ α : ℝ, 0≤α ∧ α<1 ∧ RotationRun (citer i x) 567 α := by
  have p : 0<x := lt_of_lt_of_le (by decide : 0<100000) (high 0)
  apply rotation_of_upper (N:=567) (M:=0) p _ i (Nat.zero_le i)
  intro j _ o s y w le
  exact short_rotation_upper w (by omega) (fun t _ => by rw [citer_add];exact high _)
#print axioms avoiding_rotation

private theorem dyadic_two (k : ℕ) (h : 2≤k) : resets 2 (2^k) < 2 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  let u := 2^j
  have up : 0<u := by unfold u;positivity
  have q : Walk (2*u) 0 0 (2*u) := .done _
  have e : 2^(2+j)=2*(2*u) := by unfold u;rw [pow_add];ring
  rw [e,resets,ite_eq_left (by omega),show 2*(2*u)/2=2*u by omega,resets,
    ite_eq_left (by omega : 2*u%2=0),show 2*u/2=u by omega,resets]
  have t := fun r => (forced_shrink q (by omega) r).1
  unfold reset at t
  split_ifs <;> omega

/-- 到达 1 当且仅当某一处的固定长度重置记录无法由纯折半轨道复制。 -/
theorem hit_iff_missing_copy {x : ℕ} (pos : 0<x) :
    (∃ t, citer t x=1) ↔ ∃ i, ∀ k, ¬DyadicCopy (citer i x) 567 k := by
  constructor
  · rintro ⟨t,e⟩
    refine ⟨t,fun k => ?_⟩
    rw [e]
    rintro ⟨big,f⟩
    have q : Walk 1 2 2 1 := .odd (by decide) (.even (by decide) (.odd (by decide) (.even (by decide) (.done _))))
    have a := f 2 (by decide) 2 1 q
    have r : resets (2+2) 1=2 := by decide +kernel
    have := dyadic_two k (by omega)
    omega
  rintro ⟨i,h⟩
  by_contra! avoid
  obtain ⟨α,l,u,r⟩ := avoiding_rotation (high_path pos avoid) i
  obtain ⟨k,_,b,_,d⟩ := rotation_dyadic 567 0 l u
  exact h k (copy_of_rotation r d b.le)
#print axioms hit_iff_missing_copy

/-- 第三种可能：有界但永不到 1，当且仅当处处能复制 567 次折半记录，而某个长记录出现统一复制障碍。 -/
theorem bounded_avoid_iff_copy_break {x : ℕ} (pos : 0<x) :
    ((∃ C, ∀ t, citer t x ≤ C) ∧ ∀ t, citer t x ≠ 1) ↔
      (∀ i, ∃ k, DyadicCopy (citer i x) 567 k) ∧
      ∃ N > 567, ∀ i k, ¬DyadicCopy (citer i x) N k := by
  have e : (∀ t, citer t x ≠ 1) ↔ ∀ i, ∃ k, DyadicCopy (citer i x) 567 k := by
    have v := not_congr (hit_iff_missing_copy pos)
    push Not at v
    exact v
  rw [e]
  constructor
  · rintro ⟨bd,h⟩
    obtain ⟨N,g⟩ := bounded_copy_cap pos bd
    refine ⟨h,N,?_,g⟩
    by_contra! le
    obtain ⟨k,a,b⟩ := h 0
    exact g 0 k ⟨by omega,fun s hs => b s (by omega)⟩
  rintro ⟨h,N,_,g⟩
  refine ⟨?_,h⟩
  by_contra unb
  obtain ⟨i,k,c⟩ := (unbounded_iff_one_copy pos).mp unb N
  exact g i k c
#print axioms bounded_avoid_iff_copy_break

private def segmentCode (F : ℕ → ℕ) (n i : ℕ) (j : Fin (n+1)) := F (i+j.val)-F i

private theorem code_growth {D : ℕ} (F : ℕ → ℕ) (mono : Monotone F)
    (aper : ∀ i d : ℕ, 0<d → d<D → ∃ k, F (i+d+k)-F (i+d) ≠ F (i+k)-F i)
    (n : ℕ) (short : n<D) (fin : ∀ m ≤ n, (Set.range (segmentCode F m)).Finite) :
    n+1 ≤ (Set.range (segmentCode F n)).ncard := by
  induction n with
  | zero => exact Set.ncard_pos (fin 0 le_rfl) |>.mpr (Set.range_nonempty _)
  | succ n ih =>
    have h := ih (by omega) (fun m hm => fin _ (by omega))
    let A := Set.range (segmentCode F (n+1))
    let B := Set.range (segmentCode F n)
    let proj := fun (f : Fin (n+1+1) → ℕ) (j : Fin (n+1)) => f j.castSucc
    have e : proj '' A = B := by unfold A B;rw [← Set.range_comp];rfl
    have fa := fin (n+1) le_rfl
    have fb := fin n (by omega)
    by_contra! small
    have eq : (proj '' A).ncard = A.ncard := by
      have le := Set.ncard_image_le (f:=proj) fa
      rw [e] at le ⊢;unfold A B at *;omega
    have inj := (Set.ncard_image_iff (s:=A) (f:=proj) fa).mp eq
    have step (i j : ℕ) (same : segmentCode F n i=segmentCode F n j) :
        segmentCode F n (i+1)=segmentCode F n (j+1) := by
      have g : segmentCode F (n+1) i=segmentCode F (n+1) j := inj (Set.mem_range_self _) (Set.mem_range_self _) same
      funext b
      have v := congrFun g b.succ
      have w := congrFun g ⟨1,by omega⟩
      simp only [segmentCode,Fin.val_succ] at v w ⊢
      rw [show i+1+b.val=i+(b.val+1) by omega,show j+1+b.val=j+(b.val+1) by omega]
      have := mono (show i ≤ i+1 by omega)
      have := mono (show j ≤ j+1 by omega)
      omega
    let G (i : Fin (n+2)) := segmentCode F n i.val
    have ng : ¬ Function.Injective G := by
      intro gi
      have sub : Set.range G ⊆ B := by rintro _ ⟨i,rfl⟩;exact Set.mem_range_self _
      have g := Set.ncard_le_ncard sub fb
      change (Set.range G).ncard ≤ B.ncard at g
      rw [Set.ncard_range_of_injective gi,Nat.card_fin,← e,eq] at g
      unfold A at g;omega
    unfold Function.Injective at ng
    push Not at ng
    obtain ⟨i,j,v,ne⟩ := ng
    change segmentCode F n i.val=segmentCode F n j.val at v
    have neq : i.val≠j.val := fun g => ne (Fin.ext g)
    suffices aux : ∀ a b : ℕ, a<b → b<n+2 → segmentCode F n a=segmentCode F n b → False by
      rcases lt_or_gt_of_ne neq with p|p
      · exact aux _ _ p j.isLt v
      · exact aux _ _ p i.isLt v.symm
    intro a b ab lt q
    obtain ⟨k,bad⟩ := aper a (b-a) (by omega) (by omega)
    rw [Nat.add_sub_of_le ab.le] at bad
    apply bad
    suffices res : ∀ m, F (b+m)-F b=F (a+m)-F a ∧ segmentCode F n (a+m)=segmentCode F n (b+m) from (res k).1
    intro m
    induction m with
    | zero => simp [q]
    | succ m ih =>
      have g : segmentCode F (n+1) (a+m)=segmentCode F (n+1) (b+m) := inj (Set.mem_range_self _) (Set.mem_range_self _) ih.2
      have z := congrFun g ⟨1,by omega⟩
      simp only [segmentCode] at z
      rw [Nat.add_succ,Nat.add_succ,Nat.succ_eq_add_one (b+m),Nat.succ_eq_add_one (a+m)]
      refine ⟨?_,step _ _ ih.2⟩
      have := mono (Nat.le_add_right b m)
      have := mono (Nat.le_add_right a m)
      have := mono (Nat.le_add_right (b+m) 1)
      have := mono (Nat.le_add_right (a+m) 1)
      omega
private theorem complexity_from_windows {x D K : ℕ} (pos : 0<x) (n L : ℕ) (short : n<D)
    (rot : ∀ i, ∃ α : ℝ, 0≤α ∧ α<1 ∧ RotationRun (citer i x) (D-1) α)
    (rate : ∀ i o s y r, Walk (citer i x) o (K*s) y → 0<s → s<D →
      resets (o+K*s) (citer i x) ≠ K*r) :
    (lateProfiles x n L).ncard=n+1 := by
  have sub (m : ℕ) (le : m≤n) : lateProfiles x m L ⊆ Set.range (cutProfile m) := by
    rintro f ⟨i,_,r⟩
    obtain ⟨α,lo,hα,q⟩ := rot i
    obtain ⟨j,v⟩ := choose_cut m lo hα
    refine ⟨j,?_⟩
    funext b
    obtain ⟨a,z,w⟩ := blocks b.val (citer i x)
    rw [← v b,← q b.val (by omega) a z w,r b a z w]
  have fin (m : ℕ) (le : m≤n) := (Set.finite_range (cutProfile m)).subset (sub m le)
  have u := Set.ncard_le_ncard (sub n le_rfl) (Set.finite_range _)
  refine le_antisymm (u.trans ?_) ?_
  · have t := Set.ncard_image_le (f:=cutProfile n) (Set.finite_univ : (Set.univ : Set (Fin (n+1))).Finite)
    rwa [Set.image_univ,Set.ncard_univ,Nat.card_fin] at t
  let y := citer L x
  have py : 0<y := CycleMinimal.citer_pos _ pos L
  choose a z w using (fun i => blocks i y)
  let F (i : ℕ) := resets (a i+i) y
  have add (i d o v : ℕ) (p : Walk (z i) o d v) : F (i+d)=F i+resets (o+d) (z i) := by
    exact (same_count (w _) (chain_walk (w i) p)).trans (resets_add (w i) p py)
  have mono : Monotone F := by
    intro i j le
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
    obtain ⟨o,v,p⟩ := blocks d (z i)
    rw [add _ _ _ _ p];omega
  have inc (m : ℕ) : Set.range (segmentCode F m) ⊆ lateProfiles x m L := by
    rintro _ ⟨i,rfl⟩
    refine ⟨2*a i+i+L,by omega,?_⟩
    rw [← citer_add];change ∀ j : Fin (m+1), ∀ a' z', Walk (citer (2*a i+i) y) a' j.val z' → _
    rw [(w i).standard.1]
    intro j o v p
    unfold segmentCode;rw [add _ _ _ _ p];omega
  apply le_trans _ (Set.ncard_le_ncard (inc n) (fin n le_rfl))
  refine code_growth F mono ?_ n short (fun m hm => (fin m hm).subset (inc m))
  intro i d dp dl
  by_contra! rep
  let r := F (i+d)-F i
  have mult (k : ℕ) : F (i+k*d)=F i+k*r := by
    induction k with
    | zero => simp
    | succ k ih =>
      have e := rep (k*d)
      rw [Nat.succ_mul,Nat.succ_mul,show i+(k*d+d)=i+d+k*d by omega]
      have := mono (Nat.le_add_right i d)
      have := mono (Nat.le_add_right (i+d) (k*d))
      unfold r at *;omega
  obtain ⟨o,v,p⟩ := blocks (K*d) (z i)
  have h := rate (2*a i+i+L) o d v r
  rw [← citer_add] at h
  unfold y at w
  rw [(w i).standard.1] at h
  apply h p dp dl
  exact Nat.add_left_cancel ((add _ _ _ _ p).symm.trans (mult K))

/-- 处处保持高位时，即使存在周期，每个尾部的每种短记录都恰有 n+1 种。 -/
theorem high_complexity {x : ℕ} (high : ∀ t, 100000 ≤ citer t x) (n L : ℕ) (short : n<568) :
    (lateProfiles x n L).ncard=n+1 := by
  apply complexity_from_windows (K:=100000) (lt_of_lt_of_le (by decide : 0<100000) (high 0)) n L short (avoiding_rotation high)
  intro i o s y r p sp lt
  exact no_short_rate p sp lt (fun t _ => by rw [citer_add];exact high _)
#print axioms high_complexity

/-! ## 最短越界窗口的回文结构、长度筛与尾部判据 -/
/-- 在同一轨道的所有起点中，某个长度出现了超过旋转上界的窗口。 -/
def Overrun (x s : ℕ) : Prop := ∃ i o y, Walk (citer i x) o s y ∧
    ⌊resetRate*s⌋₊+2 ≤ resets (o+s) (citer i x)

private theorem no_overrun_bound {x s : ℕ} (h : ¬Overrun x s) (i : ℕ) {o y : ℕ}
    (w : Walk (citer i x) o s y) : resets (o+s) (citer i x) ≤ ⌊resetRate*s⌋₊+1 := by
  by_contra! g
  exact h ⟨i,o,y,w,by omega⟩

/-- 首个越界长度的每一种非平凡切分，两个子段都取上整，且没有取整进位。 -/
theorem first_overrun_split {x s i o y : ℕ} (pos : 0<x)
    (w : Walk (citer i x) o s y) (bad : ⌊resetRate*s⌋₊+2 ≤ resets (o+s) (citer i x))
    (first : ∀ t<s, ¬Overrun x t) {j a z : ℕ} (jp : 0<j) (lt : j<s) (u : Walk (citer i x) a j z)
    {b v : ℕ} (q : Walk z b (s-j) v) :
    resets (o+s) (citer i x) = ⌊resetRate*s⌋₊+2 ∧
    resets (a+j) (citer i x) = ⌊resetRate*j⌋₊+1 ∧
    resets (b+(s-j)) z = ⌊resetRate*(s-j:ℕ)⌋₊+1 ∧
    ⌊resetRate*j⌋₊ + ⌊resetRate*(s-j:ℕ)⌋₊ = ⌊resetRate*s⌋₊ := by
  have p := CycleMinimal.citer_pos _ pos i
  have l := no_overrun_bound (first j lt) i u
  have r : resets (b+(s-j)) z ≤ ⌊resetRate*(s-j:ℕ)⌋₊+1 := by
    by_contra! g
    apply first (s-j) (by omega)
    refine ⟨2*a+j+i,b,v,?_⟩
    rw [← citer_add,u.standard.1];exact ⟨q,by omega⟩
  have h := chain_walk u q
  have e := resets_add u q p
  rw [Nat.add_sub_of_le lt.le] at h e
  have t := same_count w h
  have f : ⌊resetRate*j⌋₊+⌊resetRate*(s-j:ℕ)⌋₊ ≤ ⌊resetRate*s⌋₊ := by
    have hp := rate_pos
    apply Nat.le_floor
    rw [Nat.cast_add]
    have g := Nat.floor_le (show 0≤resetRate*(s-j:ℕ) by positivity)
    rw [Nat.cast_sub lt.le] at g ⊢
    linarith only [g,Nat.floor_le (show 0≤resetRate*j by positivity)]
  omega
#print axioms first_overrun_split

/-- 越界的最短长度必把重置率的小数部分推到严格新高。 -/
theorem first_overrun_record {x s : ℕ} (pos : 0<x) (bad : Overrun x s)
    (first : ∀ t<s, ¬Overrun x t) (j : ℕ) (jp : 0<j) (lt : j<s) :
    resetRate*j-⌊resetRate*j⌋₊ < resetRate*s-⌊resetRate*s⌋₊ := by
  obtain ⟨i,o,y,w,h⟩ := bad
  obtain ⟨a,z,u⟩ := blocks j (citer i x)
  obtain ⟨b,v,q⟩ := blocks (s-j) z
  have e := (first_overrun_split pos w h first jp lt u q).2.2.2
  have t := rate_nonintegral (by omega : 0<s-j)
  rw [Nat.cast_sub lt.le] at t
  rw [← e,Nat.cast_add,Nat.cast_sub lt.le];linarith only [t]
#print axioms first_overrun_record


private theorem record_coordinates {s c : ℕ} (big : 179<s)
    (p : 0 < (c:ℝ)-resetRate*s) (h : (c:ℝ)-resetRate*s < 52-resetRate*179) :
    ∃ u v : ℕ, 0<u ∧ 0<v ∧ 23*(u-1)<v ∧ v<24*u ∧ s=179*u+389*v ∧ c=52*u+113*v := by
  let A := 52-resetRate*179
  let B := resetRate*389-113
  have dp : 0<log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have ab : 0<B ∧ 23*B<A ∧ A<24*B := by
    unfold A B resetRate
    refine ⟨?_,?_,?_⟩ <;> field_simp <;> linarith only [gap179.1,gap179.2,gap389.1,gap389.2]
  have up : 113*s < 389*c := by
    suffices 113*(s:ℝ)<389*c by exact_mod_cast this
    have b := mul_pos ab.1 (show 0<(s:ℝ) by positivity)
    unfold B at b;linarith only [b,p]
  have vp : 179*c < 52*s := by
    suffices 179*(c:ℝ)<52*s by exact_mod_cast this
    have b := mul_pos (h.trans' p) (show 0<(s:ℝ)-179 by exact sub_pos.mpr (by exact_mod_cast big))
    linarith only [b,h]
  let u := 389*c-113*s
  let v := 52*s-179*c
  have pu : 0<u := by unfold u;omega
  have pv : 0<v := by unfold v;omega
  have se : s=179*u+389*v := by unfold u v;omega
  have ce : c=52*u+113*v := by unfold u v;omega
  refine ⟨u,v,pu,pv,?_,?_,se,ce⟩
  · have g : ((u:ℝ)-1)*A < v*B := by
      rw [se,ce] at h;push_cast at h;unfold A B;linarith only [h]
    have m : 23*((u:ℝ)-1)<v := by
      apply lt_of_mul_lt_mul_right _ ab.1.le
      linarith only [g,mul_le_mul_of_nonneg_left ab.2.1.le (sub_nonneg.mpr (show (1:ℝ)≤u by exact_mod_cast pu))]
    exact_mod_cast (show 23*((u-1:ℕ):ℝ)<v by rw [Nat.cast_sub pu,Nat.cast_one];exact m)
  · have g : (v:ℝ)*B < u*A := by
      rw [se,ce] at p;push_cast at p;unfold A B;linarith only [p]
    suffices (v:ℝ)<24*u by exact_mod_cast this
    apply lt_of_mul_lt_mul_right _ ab.1.le
    linarith only [g,mul_lt_mul_of_pos_left ab.2.2 (show (0:ℝ)<u by positivity)]

/-- 第一个异常长度在下一次换方向前，只能沿一条等差数列出现。 -/
theorem first_overrun_lattice {x s : ℕ} (high : ∀ t, 100000 ≤ citer t x) (bad : Overrun x s)
    (first : ∀ t<s, ¬Overrun x t) :
    ∃ u v : ℕ, 0<u ∧ 0<v ∧ 23*(u-1)<v ∧ v<24*u ∧ s=179*u+389*v ∧
      ⌊resetRate*s⌋₊+1=52*u+113*v := by
  have pos : 0<x := lt_of_lt_of_le (by decide : 0<100000) (high 0)
  have hp := rate_pos
  have big : 179<s := by
    by_contra! small
    obtain ⟨i,o,y,w,e⟩ := bad
    have t := short_rotation_upper w (by omega) (fun j _ => by rw [citer_add];exact high _)
    have g : (⌊resetRate*s⌋₊:ℝ)+2 ≤ resets (o+s) (citer i x) := by exact_mod_cast e
    linarith only [t,g,Nat.lt_floor_add_one (resetRate*s)]
  have a := first_overrun_record pos bad first 179 (by decide) big
  have l : ⌊resetRate*179⌋₊ < 52 := by
    apply (Nat.floor_lt (by positivity)).mpr
    have dp : 0<log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
    unfold resetRate;push_cast;field_simp;linarith only [gap179.1]
  norm_num at a
  apply record_coordinates big
  · push_cast;linarith only [Nat.lt_floor_add_one (resetRate*s)]
  · push_cast;linarith only [a,show (⌊resetRate*179⌋₊:ℝ) ≤ 51 by exact_mod_cast (by omega : ⌊resetRate*179⌋₊ ≤ 51)]
#print axioms first_overrun_lattice

/-- 在 9515 之前只有 23 个候选，计数也随之确定。 -/
theorem first_overrun_list {x s : ℕ} (high : ∀ t, 100000 ≤ citer t x) (bad : Overrun x s)
    (first : ∀ t<s, ¬Overrun x t) (small : s<9515) :
    ∃ v : ℕ, 1≤v ∧ v≤23 ∧ s=179+389*v ∧ ⌊resetRate*s⌋₊+2=53+113*v := by
  obtain ⟨u,v,_,_,_,_,_,_⟩ := first_overrun_lattice high bad first
  exact ⟨v,by omega⟩
#print axioms first_overrun_list


/-- 所有偏差越界只须在小数部分创纪录的长度检查。 -/
def UpperRecord (s : ℕ) : Prop := ∀ j, 0<j → j<s →
    resetRate*j-⌊resetRate*j⌋₊ < resetRate*s-⌊resetRate*s⌋₊

theorem overrun_reduction {x s : ℕ} (pos : 0<x) (bad : Overrun x s) :
    ∃ t ≤ s, Overrun x t ∧ UpperRecord t ∧ ∀ j<t, ¬Overrun x j := by
  classical
  have ex : ∃ j, Overrun x j := ⟨s,bad⟩
  have f := Nat.find_spec ex
  have g := fun j (h : j<Nat.find ex) => Nat.find_min ex h
  exact ⟨_,Nat.find_min' ex bad,f,first_overrun_record pos f g,g⟩
#print axioms overrun_reduction

/-- 无界当且仅当每个固定的创纪录长度在原轨道的某个尾部不再越界。 -/
theorem unbounded_iff_records {x : ℕ} (pos : 0<x) :
    (¬ ∃ C, ∀ i, citer i x ≤ C) ↔ ∀ s, UpperRecord s → ∃ L, ¬Overrun (citer L x) s := by
  constructor
  · intro h s _
    have inj : Function.Injective fun i => citer i x := by
      by_contra ne;exact h (bounded_of_repeat ne)
    obtain ⟨M,g⟩ := late_rotation pos inj s
    refine ⟨M,?_⟩
    rintro ⟨i,o,y,w,b⟩
    rw [citer_add] at w b
    obtain ⟨α,lo,hi,q⟩ := g (i+M) (by omega)
    rw [q s le_rfl _ _ w] at b
    have hp := rate_pos
    have t := Nat.floor_le (show 0≤α+resetRate*s by positivity)
    have v : (⌊resetRate*s⌋₊:ℝ)+2 ≤ ⌊α+resetRate*s⌋₊ := by exact_mod_cast b
    linarith [Nat.lt_floor_add_one (resetRate*s)]
  intro h bd
  obtain ⟨N,g⟩ := bounded_copy_cap pos bd
  have t (s : ℕ) : ∃ L, UpperRecord s → ¬Overrun (citer L x) s := by
    by_cases p : UpperRecord s
    · obtain ⟨L,l⟩ := h s p;exact ⟨L,fun _ => l⟩
    exact ⟨0,fun q => (p q).elim⟩
  choose L l using t
  let M := (range (N+1)).sup L
  have pm := CycleMinimal.citer_pos _ pos M
  have free (s : ℕ) (le : s≤N) : ¬Overrun (citer M x) s := by
    intro b
    obtain ⟨j,lt,⟨i,o,y,w,r⟩,recj,_⟩ := overrun_reduction pm b
    have lj : L j≤M := le_sup (f:=L) (mem_range.mpr (by omega))
    apply l j recj
    refine ⟨i+M-L j,o,y,?_⟩
    rw [citer_add,Nat.sub_add_cancel (by omega : L j ≤ i+M),← citer_add];exact ⟨w,r⟩
  have up : ∀ i ≥ 0, ∀ o s y, Walk (citer i (citer M x)) o s y → s≤N →
      (resets (o+s) (citer i (citer M x)):ℝ)-resetRate*s < 1 := by
    intro i _ o s y w le
    by_cases z : s=0
    · subst s;rw [zero_resets w];norm_num
    have v := no_overrun_bound (free s le) i w
    have b : (resets (o+s) (citer i (citer M x)):ℝ) ≤ (⌊resetRate*s⌋₊:ℝ)+1 := by exact_mod_cast v
    linarith [rate_nonintegral (by omega : 0<s)]
  obtain ⟨α,lo,hi,q⟩ := rotation_of_upper pm up 0 le_rfl
  obtain ⟨k,_,b,_,d⟩ := rotation_dyadic N 0 lo hi
  exact g M k (copy_of_rotation q d b.le)
#print axioms unbounded_iff_records

/-- 最短越界窗口的重置增量字是回文；这里用互补前缀的和表示。 -/
theorem overrun_palindrome {x s i o y : ℕ} (pos : 0<x)
    (w : Walk (citer i x) o s y) (bad : ⌊resetRate*s⌋₊+2 ≤ resets (o+s) (citer i x))
    (first : ∀ t<s, ¬Overrun x t) {j a z b v : ℕ} (le : j≤s)
    (p : Walk (citer i x) a j z) (q : Walk (citer i x) b (s-j) v) :
    resets (a+j) (citer i x)+resets (b+(s-j)) (citer i x)=resets (o+s) (citer i x) := by
  by_cases h : j=0
  · subst j;rw [zero_resets p,zero_add];exact same_count q w
  by_cases e : j=s
  · subst j;rw [Nat.sub_self] at q ⊢;rw [zero_resets q,add_zero];exact same_count p w
  obtain ⟨d,r,u⟩ := blocks (s-j) z
  obtain ⟨c,t,g⟩ := blocks (s-(s-j)) v
  obtain ⟨m,l,_,f⟩ := first_overrun_split pos w bad first (by omega) (by omega) p u
  have a' := (first_overrun_split pos w bad first (by omega) (by omega) q g).2.1
  omega
#print axioms overrun_palindrome

/-- 有界轨道必有一个固定的最短反复越界长度；删去有限开头后，更短的越界全部消失。 -/
theorem bounded_recurring_overrun {x : ℕ} (pos : 0<x) (bd : ∃ C, ∀ i, citer i x ≤ C) :
    ∃ s M, UpperRecord s ∧ (∀ L, Overrun (citer L x) s) ∧
      ∀ j<s, ¬Overrun (citer M x) j := by
  classical
  have ex : ∃ s, ∀ L, Overrun (citer L x) s := by
    by_contra! h
    exact (unbounded_iff_records pos).mpr (fun s _ => h s) bd
  let s := Nat.find ex
  have live : ∀ L, Overrun (citer L x) s := Nat.find_spec ex
  have dead (j : ℕ) : ∃ L, j<s → ¬Overrun (citer L x) j := by
    by_cases lt : j<s
    · have d := Nat.find_min ex lt
      push Not at d
      obtain ⟨L,g⟩ := d;exact ⟨L,fun _ => g⟩
    exact ⟨0,fun e => (lt e).elim⟩
  choose L h using dead
  let M := (range s).sup L
  have free (j : ℕ) (lt : j<s) : ¬Overrun (citer M x) j := by
    rintro ⟨i,o,y,w,r⟩
    have lj : L j ≤ M := le_sup (f:=L) (mem_range.mpr lt)
    apply h j lt
    refine ⟨i+M-L j,o,y,?_⟩
    rw [citer_add,Nat.sub_add_cancel (by omega : L j ≤ i+M),← citer_add];exact ⟨w,r⟩
  exact ⟨s,M,first_overrun_record (CycleMinimal.citer_pos _ pos _) (live M) free,live,free⟩
#print axioms bounded_recurring_overrun


/-- 短晶格分支的越界计数迫使窗口内出现一个有显式上界的值。 -/
theorem short_overrun_low {x o y v : ℕ} (p : Walk x o (179+389*v) y)
    (pos : 0<x) (hv : v≤23) (r : resets (o+(179+389*v)) x=53+113*v) :
    ∃ t ≤ 2*o+(179+389*v),
      2*(10200-437*v)*citer t x < 10000000*(179+389*v+4) := by
  let s := 179+389*v
  let K := 10200-437*v
  let M := (10000000*(s+4)+2*K-1)/(2*K)
  have kp : 0<K := by unfold K; omega
  have mp : 0<M := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0<2*K)).mpr
    omega
  by_contra! h
  have high : ∀ t ≤ 2*o+s, M ≤ citer t x := by
    intro t ht
    by_contra! lt
    have upper : M * (2*K) ≤ 10000000*(s+4)+2*K-1 := Nat.div_mul_le_self _ _
    have delta := Nat.mul_le_mul_right (2*K) (Nat.succ_le_of_lt lt)
    rw [Nat.succ_mul] at delta
    have q := h t ht
    change 10000000*(s+4) ≤ 2*K*citer t x at q
    rw [mul_comm (2*K)] at q
    omega
  have hy : 0<y := p.standard.1 ▸ CycleMinimal.citer_pos _ pos _
  have A := (winner_segment p mp high).2
  rw [r] at A
  push_cast at A
  have z := mul_le_mul_of_nonneg_left gap389.2.le (Nat.cast_nonneg v : 0≤(v:ℝ))
  have k : (K:ℝ) = 10200-437*(v:ℝ) := by
    unfold K; rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have lower : (K:ℝ)/10000000 < ((s:ℝ)+4)/(2*M) := by
    unfold s
    push_cast
    linarith only [A,z,gap179.1,(winner_range pos).2,(winner_range hy).1,k]
  have u := (lt_div_iff₀ (by positivity : 0<2*(M:ℝ))).mp lower
  have q : 10000000*(s+4) ≤ 2*K*M := by
    have e := Nat.mod_add_div (10000000*(s+4)+2*K-1) (2*K)
    have f := Nat.mod_lt (10000000*(s+4)+2*K-1) (by positivity : 0<2*K)
    change _ + 2*K*M = _ at e
    omega
  have qr : (10000000:ℝ)*((s:ℝ)+4) ≤ 2*(K:ℝ)*M := by exact_mod_cast q
  linarith only [u,qr]
#print axioms short_overrun_low


/-- 有限收敛输入独立列出，不把外部程序的成功当成内核证明。 -/
def LowConvergence : Prop := ∀ n : ℕ, 0<n → n≤306375838 → ∃ t, citer t n=1

/-- 在这项有限输入下，永不到 1 的轨道在 9515 以下没有越界。 -/
theorem low_excludes_overrun (finite : LowConvergence) {x : ℕ} (pos : 0<x)
    (avoid : ∀ t, citer t x ≠ 1) {s : ℕ} (small : s<9515) : ¬Overrun x s := by
  have high (t : ℕ) : 306375839 ≤ citer t x := by
    by_contra! lt
    obtain ⟨j,g⟩ := finite _ (CycleMinimal.citer_pos x pos t) (by omega)
    rw [citer_add] at g;exact avoid _ g
  intro bad
  obtain ⟨m,ms,e,_,f⟩ := overrun_reduction pos bad
  obtain ⟨v,vp,cap,eq,count⟩ := first_overrun_list (x:=x) (fun t => (by decide : 100000≤306375839).trans (high t)) e f (by omega)
  obtain ⟨i,o,y,w,r⟩ := e
  obtain ⟨a,z,u⟩ := blocks 1 (citer i x)
  obtain ⟨b,l,q⟩ := blocks (m-1) z
  have c := (first_overrun_split pos w r f (by decide : 0<1) (by omega) u q).1.trans count
  subst m
  obtain ⟨t,_,h⟩ := short_overrun_low w (CycleMinimal.citer_pos _ pos _) cap c
  rw [citer_add] at h
  have k := Nat.mul_le_mul_left (2*(10200-437*v)) (high (t+i))
  rw [mul_comm _ 306375839] at k
  omega
#print axioms low_excludes_overrun

theorem low_rotation (finite : LowConvergence) {x : ℕ} (pos : 0<x)
    (avoid : ∀ t, citer t x ≠ 1) (i : ℕ) : ∃ α : ℝ, 0≤α ∧ α<1 ∧ RotationRun (citer i x) 9514 α := by
  apply rotation_of_upper (N:=9514) (M:=0) pos _ i (Nat.zero_le i)
  intro j _ o s y w le
  by_cases e : s=0
  · subst s;rw [zero_resets w];norm_num
  have u := no_overrun_bound (low_excludes_overrun finite pos avoid (s:=s) (by omega)) j w
  have b : (resets (o+s) (citer j x):ℝ) ≤ (⌊resetRate*s⌋₊:ℝ)+1 := by exact_mod_cast u
  linarith [rate_nonintegral (by omega : 0<s)]
#print axioms low_rotation

private theorem frac389 {j : ℕ} (jp : 0<j) (lt : j<9515) (ne : j≠389) :
    resetRate*389-113 < resetRate*j-⌊resetRate*j⌋₊ := by
  let f := ⌊resetRate*j⌋₊
  let B := resetRate*389-113
  have dp : 0<log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have g : 0<B ∧ 389*B<1 ∧ 9126*B<1 := by
    unfold B resetRate
    refine ⟨?_,?_,?_⟩ <;> field_simp <;> linarith only [gap389.1,gap389.2,gap179.1,gap179.2]
  by_contra! h
  have a : (389:ℝ)*f < 113*j+1 := by
    have r := mul_lt_mul_of_pos_right g.2.2 (show (0:ℝ)<j by positivity)
    unfold B at r
    have e : (389:ℝ)*f < 113*j+2 := by
      unfold f;linarith only [r,rate_nonintegral jp,show (j:ℝ)<9515 by exact_mod_cast lt]
    have k : 389*f < 113*j+2 := by exact_mod_cast e
    by_contra! w
    have z : 113*j+1 ≤ 389*f := by exact_mod_cast w
    have t : j≤9126 := by omega
    unfold f at w;linarith only [w,r,rate_nonintegral jp,show (j:ℝ)≤9126 by exact_mod_cast t]
  have b : (113:ℝ)*j < 389*f+1 := by
    have r := mul_pos g.1 (show (0:ℝ)<j by positivity)
    have d := g.2.1
    unfold B at r d;unfold f;linarith only [r,d,h]
  have c : 389*f=113*j := by
    have t : 389*f<113*j+1 := by exact_mod_cast a
    have u : 113*j<389*f+1 := by exact_mod_cast b
    omega
  have v : (j:ℝ) ≤ 389 := by
    apply le_of_mul_le_mul_right _ g.1
    have e : (389:ℝ)*f=113*j := by exact_mod_cast c
    unfold f at e;unfold B;linarith only [e,h]
  have : j≤389 := by exact_mod_cast v
  omega

/-- 前缀计数函数的首尾相同：末段任意前 j 项之和等于首段前 j 项之和。 -/
def ResetBorder (F : ℕ → ℕ) (s l : ℕ) : Prop := 0<l ∧ l<s ∧
    ∀ j≤l, F (s-l+j)=F (s-l)+F j

private theorem border_criterion {F : ℕ → ℕ} {s l : ℕ} (z : F 0=0)
    (pal : ∀ j≤s, F j+F (s-j)=F s)
    (pref : ∀ j, 0<j → j<s → F j=⌊resetRate*j⌋₊+1) (lp : 0<l) (ls : l<s) :
    ResetBorder F s l ↔ ∀ j, 0<j → j<l →
      resetRate*l-⌊resetRate*l⌋₊ < resetRate*j-⌊resetRate*j⌋₊ := by
  have e (j : ℕ) (jp : 0<j) (jl : j<l) : F (s-l+j)=F (s-l)+F j ↔
      resetRate*l-⌊resetRate*l⌋₊ < resetRate*j-⌊resetRate*j⌋₊ := by
    have a := pal l ls.le
    have b := pal (l-j) (by omega)
    rw [show s-(l-j)=s-l+j by omega] at b
    rw [pref l lp ls] at a
    rw [pref (l-j) (by omega) (by omega)] at b
    rw [pref j jp (by omega)]
    have p := rate_nonintegral (by omega : 0<l-j)
    have q := Nat.lt_floor_add_one (resetRate*(l-j:ℕ))
    constructor
    · intro r
      have v : ⌊resetRate*j⌋₊+⌊resetRate*(l-j:ℕ)⌋₊+1=⌊resetRate*l⌋₊ := by omega
      rw [← v,Nat.cast_add,Nat.cast_add,Nat.cast_one,Nat.cast_sub jl.le]
      rw [Nat.cast_sub jl.le] at q;linarith only [q]
    intro r
    have v : (⌊resetRate*l⌋₊:ℝ) < ⌊resetRate*j⌋₊+⌊resetRate*(l-j:ℕ)⌋₊+2 := by
      have hp := rate_pos
      rw [Nat.cast_sub jl.le] at q ⊢
      linarith only [Nat.floor_le (show 0≤resetRate*l by positivity),Nat.lt_floor_add_one (resetRate*j),q]
    have u : (⌊resetRate*j⌋₊:ℝ)+⌊resetRate*(l-j:ℕ)⌋₊ < ⌊resetRate*l⌋₊ := by
      rw [Nat.cast_sub jl.le] at p ⊢;linarith only [r,p]
    norm_cast at v u;omega
  constructor
  · exact fun h j jp jl => (e j jp jl).mp (h.2.2 j jl.le)
  intro h
  refine ⟨lp,ls,fun j le => ?_⟩
  by_cases a : j=0
  · simp [a,z]
  by_cases b : j=l
  · subst j;rw [Nat.sub_add_cancel ls.le];have := pal l ls.le;omega
  exact (e j (by omega) (by omega)).mpr (h j (by omega) (by omega))

/-- 每个候选越界窗口的最长真首尾重合段恰为 389。 -/
theorem longest_overrun_border {x s i o y : ℕ} (high : ∀ t, 100000 ≤ citer t x)
    (w : Walk (citer i x) o s y) (bad : ⌊resetRate*s⌋₊+2 ≤ resets (o+s) (citer i x))
    (first : ∀ t<s, ¬Overrun x t) (small : s<9515)
    (a z : ℕ → ℕ) (p : ∀ j, Walk (citer i x) (a j) j (z j)) :
    let F := fun j => resets (a j+j) (citer i x)
    IsGreatest {l | ResetBorder F s l} 389 := by
  intro F
  have pos : 0<x := lt_of_lt_of_le (by decide : 0<100000) (high 0)
  obtain ⟨v,_,_,_,_⟩ := first_overrun_list high ⟨i,o,y,w,bad⟩ first small
  have big : 389<s := by omega
  have pal (j : ℕ) (le : j≤s) : F j+F (s-j)=F s := by
    unfold F;rw [same_count (p s) w];exact overrun_palindrome pos w bad first le (p j) (p _)
  have pref (j : ℕ) (jp : 0<j) (lt : j<s) : F j=⌊resetRate*j⌋₊+1 := by
    obtain ⟨b,t,q⟩ := blocks (s-j) (z j)
    exact (first_overrun_split pos w bad first jp lt (p j) q).2.1
  have base : F 0=0 := zero_resets (p 0)
  have num : ⌊resetRate*(389:ℕ)⌋₊=113 := by
    have dp : 0<log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
    have t := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2/3)
    rw [log_div (by norm_num) (by norm_num)] at t
    have hp := rate_pos
    apply (Nat.floor_eq_iff (by positivity)).mpr
    unfold resetRate;push_cast;constructor <;> field_simp <;> linarith only [gap389.1,gap389.2,t]
  constructor
  · apply (border_criterion base pal pref (by decide : 0<389) big).mpr
    intro j jp lt
    rw [num];push_cast;exact frac389 jp (by omega) (by omega)
  intro l hl
  change ResetBorder F s l at hl
  by_contra! gt
  have t := (border_criterion base pal pref hl.1 hl.2.1).mp hl 389 (by decide) gt
  rw [num] at t;push_cast at t
  exact t.not_ge (frac389 hl.1 (hl.2.1.trans small) gt.ne').le
#print axioms longest_overrun_border

/-! ## 任意尺度的纪录递推、互素重合与低点界 -/

noncomputable def resetFrac (n : ℕ) : ℝ := resetRate*n-⌊resetRate*n⌋₊

private theorem frac_inj : Function.Injective resetFrac := by
  intro i j h
  by_contra ne
  apply reset_irrational.ne_rational ((⌊resetRate*i⌋₊:ℤ)-⌊resetRate*j⌋₊) ((i:ℤ)-j)
  rw [eq_div_iff (by exact_mod_cast (sub_ne_zero.mpr (show (i:ℤ)≠j by exact_mod_cast ne)))]
  unfold resetFrac at h
  push_cast;linarith

private theorem frac_complement {s j : ℕ} (r : UpperRecord s) (jp : 0<j) (lt : j<s) :
    resetFrac (s-j)=resetFrac s-resetFrac j := by
  have g := r j jp lt
  have a := rate_nonintegral jp
  have b := Nat.lt_floor_add_one (resetRate*s)
  have c := rate_nonintegral (show 0<s-j by omega)
  have d := Nat.lt_floor_add_one (resetRate*(s-j:ℕ))
  have e : (⌊resetRate*(s-j:ℕ)⌋₊:ℝ)+⌊resetRate*j⌋₊ < ⌊resetRate*s⌋₊+1 := by
    rw [Nat.cast_sub lt.le] at c ⊢;linarith only [a,b,c]
  have f : (⌊resetRate*s⌋₊:ℝ) < ⌊resetRate*(s-j:ℕ)⌋₊+⌊resetRate*j⌋₊+1 := by
    rw [Nat.cast_sub lt.le] at d ⊢;linarith only [d,g]
  norm_cast at e f
  have t : ⌊resetRate*s⌋₊=⌊resetRate*(s-j:ℕ)⌋₊+⌊resetRate*j⌋₊ := by omega
  unfold resetFrac;rw [t,Nat.cast_add,Nat.cast_sub lt.le];ring

/-- s 之前的最后一个上纪录。 -/
def PrevUpper (s u : ℕ) : Prop := 0<u ∧ u<s ∧ ∀ j, 0<j → j<s → j≠u → resetFrac j < resetFrac u

theorem record_duality {s u : ℕ} (r : UpperRecord s) (p : PrevUpper s u) :
    ∀ j, 0<j → j<s → j≠s-u → resetFrac (s-u) < resetFrac j := by
  intro j jp lt ne
  have h := p.2.2 (s-j) (by omega) (by omega) (by have := p.2.1;omega)
  rw [frac_complement r jp lt] at h
  rw [frac_complement r p.1 p.2.1];linarith only [h]
#print axioms record_duality

theorem prev_upper_exists {s : ℕ} (big : 1<s) : ∃ u, PrevUpper s u := by
  obtain ⟨u,mem,h⟩ := exists_max_image (Ico 1 s) resetFrac ⟨1,mem_Ico.mpr ⟨le_rfl,big⟩⟩
  obtain ⟨a,b⟩ := mem_Ico.mp mem
  exact ⟨u,a,b,fun j jp lt ne => (h j (mem_Ico.mpr ⟨jp,lt⟩)).lt_of_ne (fun e => ne (frac_inj e))⟩
#print axioms prev_upper_exists

/-- 不限窗口长度。最短越界字的最短内部重复间隔等于上一次上纪录的长度。 -/
theorem overrun_border_law {x s i o y : ℕ} (pos : 0<x)
    (w : Walk (citer i x) o s y) (bad : ⌊resetRate*s⌋₊+2 ≤ resets (o+s) (citer i x))
    (first : ∀ t<s, ¬Overrun x t)
    (a z : ℕ → ℕ) (p : ∀ j, Walk (citer i x) (a j) j (z j)) :
    let F := fun j => resets (a j+j) (citer i x)
    ∃ u, PrevUpper s u ∧ IsGreatest {l | ResetBorder F s l} (s-u) ∧
      _root_.IsLeast {d | d<s ∧ ResetBorder F s (s-d)} u := by
  intro F
  have big : 1<s := by have := reset_le_halves w;omega
  obtain ⟨u,h⟩ := prev_upper_exists big
  have r : UpperRecord s := first_overrun_record pos ⟨i,o,y,w,bad⟩ first
  have low := record_duality r h
  have pal (j : ℕ) (le : j≤s) : F j+F (s-j)=F s := by
    unfold F;rw [same_count (p s) w];exact overrun_palindrome pos w bad first le (p j) (p _)
  have pref (j : ℕ) (jp : 0<j) (lt : j<s) : F j=⌊resetRate*j⌋₊+1 := by
    obtain ⟨b,t,q⟩ := blocks (s-j) (z j)
    exact (first_overrun_split pos w bad first jp lt (p j) q).2.1
  have base : F 0=0 := zero_resets (p 0)
  have up := h.1
  have us := h.2.1
  have g : IsGreatest {l | ResetBorder F s l} (s-u) := by
    constructor
    · apply (border_criterion base pal pref (by omega : 0<s-u) (by omega)).mpr
      intro j jp jl;exact low j jp (by omega) jl.ne
    intro l hl
    change ResetBorder F s l at hl
    by_contra! gt
    have v := (border_criterion base pal pref hl.1 hl.2.1).mp hl (s-u) (by omega) gt
    exact (low l hl.1 hl.2.1 gt.ne').not_ge v.le
  refine ⟨u,h,g,⟨us,g.1⟩,?_⟩
  intro d hd
  have e := g.2 hd.2
  change s-d ≤ s-u at e
  omega
#print axioms overrun_border_law

/-- 在 1 到 max u l 之间，两个端点分别给出最大和最小小数部分。 -/
def RecordPair (u l : ℕ) : Prop := 0<u ∧ 0<l ∧ ∀ j, 0<j → j≤max u l →
    resetFrac l ≤ resetFrac j ∧ resetFrac j ≤ resetFrac u

private theorem rf_bounds {j : ℕ} (p : 0<j) : 0<resetFrac j ∧ resetFrac j<1 := by
  unfold resetFrac;exact ⟨sub_pos.mpr (rate_nonintegral p),by linarith [Nat.lt_floor_add_one (resetRate*j)]⟩

private theorem rf_add (u l : ℕ) : resetFrac (u+l)=resetFrac u+resetFrac l ∨
    resetFrac (u+l)=resetFrac u+resetFrac l-1 := by
  have p := rate_pos
  have a := Nat.floor_le (show 0≤resetRate*u by positivity)
  have b := Nat.floor_le (show 0≤resetRate*l by positivity)
  have c := Nat.floor_le (show 0≤resetRate*(u+l:ℕ) by positivity)
  have d := Nat.lt_floor_add_one (resetRate*u)
  have e := Nat.lt_floor_add_one (resetRate*l)
  have f := Nat.lt_floor_add_one (resetRate*(u+l:ℕ))
  have lo : (⌊resetRate*u⌋₊:ℝ)+⌊resetRate*l⌋₊ < ⌊resetRate*(u+l:ℕ)⌋₊+1 := by
    rw [Nat.cast_add] at f ⊢;linarith
  have hi : (⌊resetRate*(u+l:ℕ)⌋₊:ℝ) < ⌊resetRate*u⌋₊+⌊resetRate*l⌋₊+2 := by
    rw [Nat.cast_add] at c ⊢;linarith
  norm_cast at lo hi
  unfold resetFrac
  rcases (show ⌊resetRate*(u+l:ℕ)⌋₊=⌊resetRate*u⌋₊+⌊resetRate*l⌋₊ ∨
      ⌊resetRate*(u+l:ℕ)⌋₊=⌊resetRate*u⌋₊+⌊resetRate*l⌋₊+1 by omega) with h|h
  · left;rw [h];push_cast;ring
  · right;rw [h];push_cast;ring

/-- 下一次刷新极值只能在两个纪录长度之和处。 -/
theorem record_gap {u l : ℕ} (p : RecordPair u l) (j : ℕ) (jp : 0<j) (lt : j<u+l) :
    resetFrac l ≤ resetFrac j ∧ resetFrac j ≤ resetFrac u := by
  obtain ⟨up,lp,h⟩ := p
  by_cases e : j≤max u l
  · exact h j jp e
  have a := h (j-u) (by omega) (by omega)
  have b := h (j-l) (by omega) (by omega)
  have c := rf_add (j-u) u
  have d := rf_add (j-l) l
  rw [Nat.sub_add_cancel (by omega : u≤j)] at c
  rw [Nat.sub_add_cancel (by omega : l≤j)] at d
  have f := (rf_bounds (by omega : 0<j-u)).2
  have g := (rf_bounds (by omega : 0<j-l)).1
  have t := a.1.lt_of_ne (fun eq => by have := frac_inj eq;omega)
  rcases c with c|c <;> rcases d with d|d <;> constructor <;> linarith
#print axioms record_gap

theorem record_step {u l : ℕ} (p : RecordPair u l) :
    (resetFrac u + resetFrac l < 1 ∧ UpperRecord (u+l) ∧ RecordPair (u+l) l) ∨
    (1 < resetFrac u + resetFrac l ∧ resetFrac (u+l) < resetFrac l ∧ RecordPair u (u+l)) := by
  have up := p.1
  have lp := p.2.1
  have a := rf_bounds up
  have b := rf_bounds lp
  have c := rf_bounds (by omega : 0<u+l)
  rcases rf_add u l with e|e
  · have t : resetFrac u < resetFrac (u+l) := by linarith
    refine Or.inl ⟨by linarith,fun j jp lt => ((record_gap p j jp lt).2.trans_lt t),by omega,lp,?_⟩
    intro j jp le
    by_cases f : j=u+l
    · subst j;exact ⟨by linarith,le_rfl⟩
    have g := record_gap p j jp (by omega)
    exact ⟨g.1,g.2.trans t.le⟩
  · have t : resetFrac (u+l) < resetFrac l := by linarith
    refine Or.inr ⟨by linarith,t,up,by omega,?_⟩
    intro j jp le
    by_cases f : j=u+l
    · subst j;exact ⟨le_rfl,by linarith⟩
    have g := record_gap p j jp (by omega)
    exact ⟨t.le.trans g.1,g.2⟩
#print axioms record_step

/-- 每个长度截断都有一对互素极值下标，其和越过截断。 -/
theorem record_cover (N : ℕ) (np : 0<N) : ∃ u l, RecordPair u l ∧ Nat.Coprime u l ∧
    max u l ≤ N ∧ N < u+l := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases z : n=0
    · subst n
      refine ⟨1,1,⟨by decide,by decide,?_⟩,by decide,by decide,by decide⟩
      intro j jp le;rw [show j=1 by omega];exact ⟨le_rfl,le_rfl⟩
    obtain ⟨u,l,p,co,lo,hi⟩ := ih (by omega)
    by_cases e : n+1<u+l
    · exact ⟨u,l,p,co,by omega,e⟩
    have up := p.1
    have lp := p.2.1
    rcases record_step p with h|h
    · exact ⟨u+l,l,h.2.2,by simpa [Nat.Coprime,Nat.gcd_add_self_left] using co,by omega,by omega⟩
    · exact ⟨u,u+l,h.2.2,by simpa [Nat.Coprime,Nat.gcd_add_self_right] using co,by omega,by omega⟩
#print axioms record_cover

theorem overrun_coprime {s u : ℕ} (r : UpperRecord s) (p : PrevUpper s u) :
    Nat.Coprime u (s-u) := by
  have up := p.1
  have us := p.2.1
  obtain ⟨a,b,q,co,lo,hi⟩ := record_cover (s-1) (by omega)
  have ap := q.1
  have bp := q.2.1
  have eau : a=u := by
    by_contra ne
    exact (p.2.2 a ap (by omega) ne).not_ge (record_gap q u up (by omega)).2
  have eb : b=s-u := by
    by_contra ne
    exact (record_duality r p b bp (by omega) ne).not_ge (record_gap q (s-u) (by omega) (by omega)).1
  rwa [← eau,show s-a=b by omega]
#print axioms overrun_coprime

/-- 任意越界窗口都有低点。界由离下一个整数的距离决定，不限晶格分支。 -/
theorem overrun_minimum {x o s y M : ℕ} (w : Walk x o s y) (mp : 0<M)
    (high : ∀ t ≤ 2*o+s, M ≤ citer t x) (bad : ⌊resetRate*s⌋₊+2 ≤ resets (o+s) x) :
    2*(M:ℝ)*(1-resetFrac s)*(log 3-log 2) < s+4 := by
  have px : 0<x := mp.trans_le (high 0 (by omega))
  have py : 0<y := w.standard.1 ▸ CycleMinimal.citer_pos _ px _
  have d : 0<log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have a := (winner_segment w mp high).2
  have b : (⌊resetRate*s⌋₊:ℝ)+2 ≤ resets (o+s) x := by exact_mod_cast bad
  have e : resetRate*(log 3-log 2) = 2*(log 3-log 2)-log 2 := by unfold resetRate;field_simp
  have t : (1-resetFrac s)*(log 3-log 2) < ((s:ℝ)+4)/(2*M) := by
    unfold resetFrac
    linarith only [a,(winner_range px).2,(winner_range py).1,mul_le_mul_of_nonneg_right b d.le,
      congrArg (fun r : ℝ => r*s) e]
  have z := (lt_div_iff₀ (by positivity : 0<2*(M:ℝ))).mp t
  linarith only [z]
#print axioms overrun_minimum

/-! ## 换向后的双边对数界与精确短记录复杂度 -/

set_option exponentiation.threshold 80000 in
private theorem gap27767 : 109/10000000 < 75235*log 2-47468*log 3 := by
  have h := log_le_sub_one_of_pos (show (0:ℝ)<3^47468/2^75235 by positivity)
  rw [log_div (by positivity) (by positivity),log_pow,log_pow] at h
  have u : (3:ℝ)^47468/2^75235 < 9999891/10000000 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (by decide +kernel : (3:ℕ)^47468*10000000 < 9999891*2^75235)
  push_cast at h;linarith only [h,u]

set_option exponentiation.threshold 80000 in
private theorem gap18641 : 72/10000000 < 31867*log 3-50508*log 2 := by
  have h := log_le_sub_one_of_pos (show (0:ℝ)<2^50508/3^31867 by positivity)
  rw [log_div (by positivity) (by positivity),log_pow,log_pow] at h
  have u : (2:ℝ)^50508/3^31867 < 9999928/10000000 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (by decide +kernel : (2:ℕ)^50508*10000000 < 9999928*3^31867)
  push_cast at h;linarith only [h,u]

private theorem next_gap_cost {s a : ℕ} (sp : 0<s) (short : s<46408)
    (lo : -(1/1000000:ℝ) ≤ (s:ℝ)*log 2-a*(log 3-log 2))
    (v : (s:ℝ)*log 2-a*(log 3-log 2) ≤ ((s:ℝ)+10)/2800000000) : False := by
  have d : 1/3 ≤ log 3-log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2/3)
    rw [log_div (by norm_num) (by norm_num)] at h;linarith
  have dp : 0 ≤ log 3-log 2 := by linarith
  have u : 27767*a ≤ 47468*s := by
    by_contra! h
    have q : 31867*s ≤ 18641*a := by omega
    have g := mul_lt_mul_of_pos_left gap18641 (show (0:ℝ)<s by positivity)
    by_cases big : 18641 ≤ s
    · have e := mul_le_mul_of_nonneg_right (show 31867*(s:ℝ)≤18641*a by exact_mod_cast q) dp
      linarith only [e,g,lo,show (18641:ℝ)≤s by exact_mod_cast big]
    have f : 31867*s+1 ≤ 18641*a := by omega
    have e := mul_le_mul_of_nonneg_right (show 31867*(s:ℝ)+1≤18641*a by exact_mod_cast f) dp
    linarith only [e,g,lo,d,show (0:ℝ)<s by positivity]
  have g := mul_lt_mul_of_pos_left gap27767 (show (0:ℝ)<s by positivity)
  by_cases big : 27767 ≤ s
  · have e := mul_le_mul_of_nonneg_right (show 27767*(a:ℝ) ≤ 47468*s by exact_mod_cast u) dp
    linarith only [e,g,v,show (27767:ℝ)≤s by exact_mod_cast big]
  have f : 27767*a+1 ≤ 47468*s := by omega
  have e := mul_le_mul_of_nonneg_right (show 27767*(a:ℝ)+1 ≤ 47468*s by exact_mod_cast f) dp
  linarith only [e,g,v,d,show (0:ℝ)<s by positivity]
#print axioms next_gap_cost

theorem next_rotation_upper {x o s y : ℕ} (p : Walk x o s y) (short : s < 46408)
    (high : ∀ t ≤ 2*o+s, 1400000000 ≤ citer t x) :
    (resets (o+s) x:ℝ)-resetRate*s < 1 := by
  by_cases h : s=0
  · subst s;rw [zero_resets p];norm_num
  have sp : 0<s := by omega
  have px : 0<x := lt_of_lt_of_le (by decide : 0<1400000000) (high 0 (by omega))
  have py : 0<y := p.standard.1 ▸ CycleMinimal.citer_pos _ px _
  have dp : 0<log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  by_contra! bad
  have r := mul_le_mul_of_nonneg_right bad dp.le
  unfold resetRate at r
  rw [sub_mul,sub_mul,div_mul_eq_mul_div,sub_mul,div_mul_cancel₀ _ dp.ne'] at r
  let a := 2*s+1-resets (o+s) x
  have e : (a:ℝ) = 2*s+1-(resets (o+s) x:ℝ) := by
    unfold a;rw [Nat.cast_sub (by have := reset_le_halves p;omega)];push_cast;rfl
  have lo : 0 ≤ (s:ℝ)*log 2-a*(log 3-log 2) := by rw [e];linarith only [r]
  have v : (s:ℝ)*log 2-a*(log 3-log 2) ≤ ((s:ℝ)+10)/2800000000 := by
    rw [e];linarith only [(winner_segment p (by decide : 0<1400000000) high).2,(winner_range px).2,(winner_range py).1]
  exact next_gap_cost sp short (by linarith only [lo]) v
#print axioms next_rotation_upper
theorem next_no_rate {x o s y r : ℕ} (w : Walk x o (1400000000*s) y)
    (sp : 0<s) (short : s<46408) (high : ∀ t ≤ 2*o+1400000000*s, 1400000000 ≤ citer t x) :
    resets (o+1400000000*s) x ≠ 1400000000*r := by
  intro e
  have le := reset_le_halves w
  let a := 2*s-r
  have eq : (a:ℝ) = 2*s-(r:ℝ) := by unfold a;rw [Nat.cast_sub (by omega)];push_cast;rfl
  have px : 0<x := lt_of_lt_of_le (by decide : 0<1400000000) (high 0 (by omega))
  have py : 0<y := w.standard.1 ▸ CycleMinimal.citer_pos _ px _
  have l := strict_lower w px
  rw [e] at l
  have dp : 0<log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have u := (winner_segment w (by decide : 0<1400000000) high).2
  rw [e] at u
  push_cast at u l
  have d := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/2)
  rw [log_div (by norm_num) (by norm_num)] at d
  apply next_gap_cost (a:=a) sp short
  · have v := mul_lt_mul_of_pos_right l dp
    unfold resetRate at v
    field_simp at v
    rw [eq];linarith only [v,d]
  · rw [eq];linarith only [u,d,(winner_range px).2,(winner_range py).1]
#print axioms next_no_rate
theorem next_rotation {x : ℕ} (high : ∀ t, 1400000000 ≤ citer t x) (i : ℕ) :
    ∃ α : ℝ, 0≤α ∧ α<1 ∧ RotationRun (citer i x) 46407 α := by
  have p : 0<x := lt_of_lt_of_le (by decide : 0<1400000000) (high 0)
  apply rotation_of_upper (N:=46407) (M:=0) p _ i (Nat.zero_le i)
  intro j _ o s y w le
  exact next_rotation_upper w (by omega) (fun t _ => by rw [citer_add];exact high _)
#print axioms next_rotation

theorem next_complexity {x : ℕ} (high : ∀ t, 1400000000 ≤ citer t x) (n L : ℕ) (short : n<46408) :
    (lateProfiles x n L).ncard=n+1 := by
  apply complexity_from_windows (K:=1400000000) (lt_of_lt_of_le (by decide : 0<1400000000) (high 0)) n L short (next_rotation high)
  intro i o s y r p sp lt
  exact next_no_rate p sp lt (fun t _ => by rw [citer_add];exact high _)
#print axioms next_complexity

/-- 有限计算单独作为输入，不使用原生求值公理。 -/
theorem avoiding_complexity_46407 (finite : ∀ n : ℕ, 0<n → n<1400000000 → ∃ t, citer t n=1)
    {x : ℕ} (pos : 0<x) (avoid : ∀ i, citer i x ≠ 1) (n L : ℕ) (short : n≤46407) :
    (lateProfiles x n L).ncard=n+1 := by
  apply next_complexity _ n L (by omega)
  intro i
  by_contra! lt
  obtain ⟨j,h⟩ := finite _ (CycleMinimal.citer_pos x pos i) lt
  rw [citer_add] at h;exact avoid _ h
#print axioms avoiding_complexity_46407

/-! ## 单侧逼近与任意尺度的高度—复杂度判据 -/

/-- 只用单侧逼近误差定义高度门槛，不涉及轨道或待证明的复杂度。 -/
def WindowHeight (M N : ℕ) : Prop := ∀ s : ℕ, 0<s → s≤N →
    (s:ℝ)+4 ≤ 2*(M:ℝ)*(1-resetFrac s)*(log 3-log 2)

theorem height_rotation {x M N : ℕ} (mp : 0<M) (high : ∀ t, M ≤ citer t x)
    (gap : WindowHeight M N) (i : ℕ) : ∃ α : ℝ, 0≤α ∧ α<1 ∧ RotationRun (citer i x) N α := by
  have pos : 0<x := mp.trans_le (high 0)
  apply rotation_of_upper (N:=N) (M:=0) pos _ i (Nat.zero_le i)
  intro j _ o s y w le
  by_cases e : s=0
  · subst s;rw [zero_resets w];norm_num
  have u : resets (o+s) (citer j x) ≤ ⌊resetRate*s⌋₊+1 := by
    by_contra! bad
    exact (gap s (by omega) le).not_gt (overrun_minimum w mp (fun t _ => by rw [citer_add];exact high _) (by omega))
  have b : (resets (o+s) (citer j x):ℝ) ≤ (⌊resetRate*s⌋₊:ℝ)+1 := by exact_mod_cast u
  linarith [rate_nonintegral (by omega : 0<s)]
#print axioms height_rotation

private theorem height_rate {x M N K o s y r : ℕ} (mp : 0<M) (high : ∀ t, M ≤ citer t x)
    (gap : WindowHeight M N) (sp : 0<s) (le : s≤N) (big : M+2≤K)
    (far : 1 ≤ (K:ℝ)*resetFrac s) (w : Walk x o (K*s) y) : resets (o+K*s) x ≠ K*r := by
  intro e
  have px : 0<x := mp.trans_le (high 0)
  have py : 0<y := w.standard.1 ▸ CycleMinimal.citer_pos _ px _
  have d : 0<log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have kp : (0:ℝ)<K := by exact_mod_cast (by omega : 0<K)
  have l := strict_lower w px
  rw [e] at l;push_cast at l
  have t : ⌊resetRate*s⌋₊+1 ≤ r := by
    by_contra! h
    have b : (r:ℝ) ≤ ⌊resetRate*s⌋₊ := by exact_mod_cast (by omega : r≤⌊resetRate*s⌋₊)
    unfold resetFrac at far
    linarith only [l,far,mul_le_mul_of_nonneg_left b kp.le]
  have u := (winner_segment w mp (fun i _ => high i)).2
  rw [e] at u;push_cast at u
  have upper := (le_div_iff₀ (by positivity : 0<2*(M:ℝ))).mp u
  have rate : resetRate*(log 3-log 2) = 2*(log 3-log 2)-log 2 := by unfold resetRate;field_simp
  have a := gap s sp le
  unfold resetFrac at a
  have c := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/2)
  rw [log_div (by norm_num) (by norm_num)] at c
  have margin : winnerLog x-winnerLog y < 1 := by linarith only [c,(winner_range px).2,(winner_range py).1]
  have b : (⌊resetRate*s⌋₊:ℝ)+1 ≤ r := by exact_mod_cast t
  have m : (M:ℝ)+2≤K := by exact_mod_cast big
  linarith only [upper,m,mul_lt_mul_of_pos_left margin (by positivity : (0:ℝ)<2*M),
    mul_le_mul_of_nonneg_left a kp.le,congrArg (fun z : ℝ => z*(2*M*K*s)) rate,
    mul_le_mul_of_nonneg_left b (by positivity : 0≤2*(M:ℝ)*K*(log 3-log 2)),kp]


/-- 高度门槛同时给出旋转记录的上下界，允许轨道重复。 -/
theorem height_complexity {x M N : ℕ} (mp : 0<M) (high : ∀ t, M ≤ citer t x)
    (gap : WindowHeight M N) (n L : ℕ) (le : n≤N) : (lateProfiles x n L).ncard=n+1 := by
  obtain ⟨j,_,best⟩ := exists_min_image (range (N+1)) (fun j => resetFrac (j+1))
    (by exact ⟨0,mem_range.mpr (by omega)⟩)
  have p := (rf_bounds (by omega : 0<j+1)).1
  obtain ⟨k,h⟩ := exists_nat_gt (1/resetFrac (j+1))
  let K := M+2+k
  have cap : M+2≤K := by unfold K;omega
  have pos : 0<x := mp.trans_le (high 0)
  apply complexity_from_windows (D:=N+1) (K:=K) pos n L (by omega) (height_rotation mp high gap)
  intro i o s y r w sp lt
  have lo := best (s-1) (mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel sp] at lo
  have far : 1 ≤ (K:ℝ)*resetFrac s := by
    apply le_trans ((div_lt_iff₀ p).mp h).le
    exact mul_le_mul (by exact_mod_cast (by unfold K;omega : k≤K)) lo p.le (by positivity)
  exact height_rate mp (fun t => by rw [citer_add];exact high _) gap sp (by omega) cap far w
#print axioms height_complexity

/-- 已知一对小数部分极值下标，只需检查上纪录处的余量。 -/
theorem pair_height {M N u l : ℕ} (pair : RecordPair u l) (short : N<u+l)
    (h : (N:ℝ)+4 ≤ 2*(M:ℝ)*(1-resetFrac u)*(log 3-log 2)) : WindowHeight M N := by
  intro s sp le
  have d : 0<log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have hi := (record_gap pair s sp (by omega)).2
  exact (show (s:ℝ)+4 ≤ N+4 by exact_mod_cast Nat.add_le_add_right le 4).trans (h.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_left hi 1) (by positivity)) d.le))
#print axioms pair_height


private theorem height_single_of_sharp (sharp : Sharp resetRate) {v : ℝ} (hv : 2<v) :
    ∃ S : ℕ, ∀ s ≥ S, (s:ℝ)+4 ≤ 2*(8*(s:ℝ)^v)*(1-resetFrac s)*(log 3-log 2) := by
  obtain ⟨S,h⟩ := eventually_atTop.mp (sharp_bound sharp hv)
  refine ⟨S+1,fun s le => ?_⟩
  have sp : 0<s := by omega
  have g := h s (by omega) ((⌊resetRate*s⌋₊:ℤ)+1)
  push_cast at g
  have lt : resetRate < ((⌊resetRate*s⌋₊:ℝ)+1)/s :=
    (lt_div_iff₀ (by positivity)).mpr (Nat.lt_floor_add_one _)
  specialize g lt.ne
  rw [abs_sub_comm,abs_of_pos (sub_pos.mpr lt),Real.rpow_neg (by positivity)] at g
  have e := mul_le_mul_of_nonneg_right g (Nat.cast_nonneg s)
  rw [sub_mul,div_mul_cancel₀ _ (by positivity),inv_mul_eq_div] at e
  have t : (s:ℝ) ≤ (1-resetFrac s)*(s:ℝ)^v := by
    apply (div_le_iff₀ (by positivity)).mp
    unfold resetFrac;linarith only [e]
  have d := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2/3)
  rw [log_div (by norm_num) (by norm_num)] at d
  have u := mul_le_mul_of_nonneg_left (show 1/3 ≤ log 3-log 2 by linarith only [d])
    (show 0 ≤ (1-resetFrac s)*(s:ℝ)^v from (Nat.cast_nonneg s).trans t)
  linarith only [u,t,show (1:ℝ)≤s by exact_mod_cast sp]

/-- 周期域逼近假设只影响高度随长度的增长率，不参与高度判据的证明。 -/
theorem height_of_sharp (sharp : Sharp resetRate) {v : ℝ} (hv : 2<v) :
    ∃ B : ℕ, ∀ N M : ℕ, B≤M → 8*(N:ℝ)^v ≤ M → WindowHeight M N := by
  obtain ⟨S,h⟩ := height_single_of_sharp sharp hv
  let cost (s : ℕ) := ((s:ℝ)+4)/(2*(1-resetFrac s)*(log 3-log 2))
  obtain ⟨j,_,best⟩ := exists_max_image (range (S+1)) cost ⟨0,mem_range.mpr (by omega)⟩
  obtain ⟨B,b⟩ := exists_nat_gt (cost j)
  refine ⟨B,fun N M big cap s sp le => ?_⟩
  have d : 0<log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have p := sub_pos.mpr (rf_bounds sp).2
  by_cases e : S≤s
  · have l : 8*(s:ℝ)^v ≤ M := le_trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast le : (s:ℝ)≤N) (by linarith : 0≤v)) (by norm_num)) cap
    exact (h s e).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left l (by norm_num)) p.le) d.le)
  have t : cost s ≤ M := ((best s (mem_range.mpr (by omega))).trans b.le).trans (by exact_mod_cast big)
  have u := (div_le_iff₀ (by positivity : 0<2*(1-resetFrac s)*(log 3-log 2))).mp t
  linarith only [u]
#print axioms height_of_sharp

private theorem height_power_gap {s : ℕ} (sp : 0<s) :
    ∃ h : ℕ, 0<h ∧ h≤2*s ∧ 3^h<2^(s+h) ∧
      (1-resetFrac s)*(log 3-log 2)=(s+h:ℕ)*log 2-h*log 3 := by
  have d : 0 < log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have r : resetRate < 1 := by
    have h := log_lt_log (by positivity) (show (3:ℝ) < 2^2 by norm_num)
    rw [log_pow] at h
    push_cast at h
    unfold resetRate
    have z : 1 < log 2/(log 3-log 2) := (lt_div_iff₀ d).mpr (by linarith)
    linarith
  let m := ⌊resetRate*s⌋₊
  have p := rate_pos
  have ms : m < s := by
    exact_mod_cast (Nat.floor_le (show 0 ≤ resetRate*s by positivity)).trans_lt (mul_lt_of_lt_one_left (by positivity) r)
  let h := 2*s-m-1
  have e : (h:ℝ)+m+1=2*s := by exact_mod_cast (show h+m+1=2*s by unfold h;omega)
  have eq : resetRate*(log 3-log 2) = 2*(log 3-log 2)-log 2 := by unfold resetRate;field_simp
  have g := mul_pos (sub_pos.mpr (Nat.lt_floor_add_one (resetRate*s))) d
  have gap : 3^h < 2^(s+h) := by
    suffices (3:ℝ)^h < 2^(s+h) by exact_mod_cast this
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,log_pow,Nat.cast_add]
    change 0 < ((m:ℝ)+1-resetRate*s)*(log 3-log 2) at g
    linarith only [g,congrArg (fun z : ℝ => z*s) eq,congrArg (fun z : ℝ => z*(log 3-log 2)) e]
  refine ⟨h,by unfold h;omega,by unfold h;omega,gap,?_⟩
  unfold resetFrac;unfold m at e;rw [Nat.cast_add]
  linarith only [congrArg (fun r : ℝ => r*s) eq,congrArg (fun r : ℝ => r*(log 3-log 2)) e]

/-- 从 2 与 3 的整数幂不相等得到不含外部输入的通用高度界。 -/
theorem height_exponential {M N : ℕ} (big : (N+4)*8^N ≤ 2*M) : WindowHeight M N := by
  intro s sp le
  obtain ⟨h,hp,hl,gap,f⟩ := height_power_gap sp
  have d : 0<log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have t := log_le_sub_one_of_pos (show (0:ℝ)<3^h/2^(s+h) by positivity)
  rw [log_div (by positivity) (by positivity),log_pow,log_pow,Nat.cast_add] at t
  have b : (3:ℝ)^h+1 ≤ 2^(s+h) := by exact_mod_cast gap
  have k : 1 ≤ (2:ℝ)^(s+h)*((1-resetFrac s)*(log 3-log 2)) := by
    have u := mul_le_mul_of_nonneg_right t (by positivity : (0:ℝ)≤2^(s+h))
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ (by positivity)] at u
    rw [Nat.cast_add] at f
    rw [f];linarith only [u,b]
  have a : 2^(s+h) ≤ (8:ℕ)^N := by
    rw [show 8=2^3 by decide,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have v : ((s:ℝ)+4)*2^(s+h) ≤ 2*M := by
    exact_mod_cast (Nat.mul_le_mul (Nat.add_le_add_right le 4) a).trans big
  have z := mul_le_mul_of_nonneg_right v (mul_nonneg (sub_nonneg.mpr (rf_bounds sp).2.le) d.le)
  linarith only [z,mul_le_mul_of_nonneg_left k (by positivity : 0≤(s:ℝ)+4)]
#print axioms height_exponential

/-- 与有效双对数估计的桥，常数完全显式。 -/
theorem height_of_log_gap (bound : LogGap14) {M N : ℕ}
    (big : (N+4)*10^13*(2*N)^14 ≤ 2*M) : WindowHeight M N := by
  intro s sp le
  obtain ⟨h,hp,hl,gap,f⟩ := height_power_gap sp
  have d : 0<log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have u := log_lt_log (by positivity) (show (3:ℝ)^h < 2^(s+h) by exact_mod_cast gap)
  rw [log_pow,log_pow] at u
  have k := bound h (s+h) (by omega) (by omega) u
  rw [← f] at k
  have v : ((s:ℝ)+4)*10^13*(h:ℝ)^14 ≤ 2*M := by
    exact_mod_cast (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.add_le_add_right le 4))
      (Nat.pow_le_pow_left (show h≤2*N by omega) 14)).trans big
  have z := mul_le_mul_of_nonneg_right v (mul_nonneg (sub_nonneg.mpr (rf_bounds sp).2.le) d.le)
  linarith only [z,mul_le_mul_of_nonneg_left k (by positivity : 0≤(s:ℝ)+4)]
#print axioms height_of_log_gap


/-- 每个上纪录前一刻，所有较短分母与下一个整数的距离至少是纪录长度的倒数。 -/
theorem before_record_gap {s j : ℕ} (recS : UpperRecord s) (jp : 0<j) (lt : j<s) :
    1 < (s:ℝ)*(1-resetFrac j) := by
  have cmp : 1-resetFrac s < 1-resetFrac j := sub_lt_sub_left (recS j jp lt) 1
  have sp := jp.trans lt
  have p := sub_pos.mpr (rf_bounds sp).2
  have q := mul_lt_mul_of_pos_left cmp (show (0:ℝ)<s by positivity)
  have a := mul_lt_mul_of_pos_right (show (j:ℝ)<s by exact_mod_cast lt) p
  have l : (j:ℝ)*((⌊resetRate*s⌋₊:ℝ)+1) < s*((⌊resetRate*j⌋₊:ℝ)+1) := by
    unfold resetFrac at a q;linarith only [a,q]
  have k : j*(⌊resetRate*s⌋₊+1)+1 ≤ s*(⌊resetRate*j⌋₊+1) := Nat.succ_le_of_lt (by exact_mod_cast l)
  have t : (j:ℝ)*((⌊resetRate*s⌋₊:ℝ)+1)+1 ≤ s*((⌊resetRate*j⌋₊:ℝ)+1) := by exact_mod_cast k
  have b := mul_pos (show (0:ℝ)<j by positivity) p
  unfold resetFrac at b ⊢;linarith only [b,t]
#print axioms before_record_gap

/-- 每个上纪录之前的整个观察范围，都有无条件的二次高度门槛。 -/
theorem record_quadratic {s M : ℕ} (recS : UpperRecord s) (big : 3*s*(s+3) ≤ 2*M) :
    WindowHeight M (s-1) := by
  intro j jp le
  have lt : j<s := by omega
  have g := before_record_gap recS jp lt
  have p := sub_pos.mpr (rf_bounds jp).2
  have d := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2/3)
  rw [log_div (by norm_num) (by norm_num)] at d
  have m : 3*(s:ℝ)*(s+3) ≤ 2*M := by exact_mod_cast big
  have t := mul_le_mul_of_nonneg_right m p.le
  have a := mul_lt_mul_of_pos_right g (show (0:ℝ)<s+3 by positivity)
  have b := mul_le_mul_of_nonneg_left (show 1/3 ≤ log 3-log 2 by linarith only [d])
    (show 0≤2*(M:ℝ)*(1-resetFrac j) by positivity)
  linarith only [a,b,t,show (j:ℝ)+1≤s by exact_mod_cast lt]
#print axioms record_quadratic

/-- 上纪录长度没有上限；取第一个超过 L 的长度。 -/
theorem upper_record_after (L : ℕ) : ∃ s>L, UpperRecord s := by
  classical
  obtain ⟨b,_,h⟩ := longer_record L
  let P := fun b => ∀ j≤L, resetFrac j < resetFrac b
  have ex : ∃ b, P b := ⟨b,h⟩
  let s := Nat.find ex
  have r : P s := Nat.find_spec ex
  refine ⟨s,by by_contra! le;exact (r s le).false,?_⟩
  intro j _ lt
  change resetFrac j < resetFrac s
  by_contra! g
  exact Nat.find_min ex lt (fun i le => (r i le).trans_le g)
#print axioms upper_record_after

/-- 对任意起始尺度都能找到更大尺度，二次高度就足以保证精确复杂度。 -/
theorem quadratic_scales (L : ℕ) : ∃ N ≥ L, ∀ x : ℕ,
    (∀ i, 3*(N+1)*(N+4) ≤ 2*citer i x) →
    ∀ n ≤ N, ∀ j, (lateProfiles x n j).ncard=n+1 := by
  obtain ⟨s,lt,h⟩ := upper_record_after L
  let M := (3*s*(s+3)+1)/2
  have sp : 0<s := by omega
  have p : 0<3*s*(s+3) := by positivity
  have t : s-1+1=s := by omega
  refine ⟨s-1,by omega,fun x high n le j => ?_⟩
  apply height_complexity (M:=M) (N:=s-1) (by unfold M;omega) _ (record_quadratic h (by unfold M;omega)) n j le
  intro i
  have g := high i
  rw [t,show s-1+4=s+3 by omega] at g
  unfold M;omega
#print axioms quadratic_scales

/-- 失败见证：若种类数不对，必有一项单侧门槛被突破。 -/
theorem complexity_dip {x n L : ℕ} (pos : 0<x)
    (bad : (lateProfiles x n L).ncard ≠ n+1) :
    ∃ i s : ℕ, 0<s ∧ s≤n ∧ 2*(citer i x:ℝ)*(1-resetFrac s)*(log 3-log 2)<s+4 := by
  classical
  have e : ∃ m, ∃ j, citer j x=m := ⟨x,0,rfl⟩
  obtain ⟨i,hi⟩ := Nat.find_spec e
  have high (j : ℕ) : citer i x ≤ citer j x := by rw [hi];exact Nat.find_min' e ⟨j,rfl⟩
  have ng : ¬ WindowHeight (citer i x) n := fun gap => bad (height_complexity (CycleMinimal.citer_pos _ pos i) high gap n L le_rfl)
  unfold WindowHeight at ng
  push Not at ng
  exact ⟨i,ng⟩
#print axioms complexity_dip

/-! ## 单点高度检验、真实端点次序与闭路限制 -/

/-- 若 u 在截断 N 内给出最大小数部分，则它也给出最小的单位长度上逼近误差。 -/
theorem record_slope {u N : ℕ} (up : 0<u)
    (best : ∀ j, 0<j → j≤N → resetFrac j ≤ resetFrac u) {s : ℕ} (sp : 0<s) (le : s≤N) :
    (s:ℝ)*(1-resetFrac u) ≤ u*(1-resetFrac s) := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    have a := best s sp le
    by_cases sm : s≤u
    · exact mul_le_mul (by exact_mod_cast sm) (sub_le_sub_left a 1)
        (sub_nonneg.mpr (rf_bounds up).2.le) (Nat.cast_nonneg _)
    have e : 0<s-u := by omega
    have v := ih (s-u) (by omega) e (by omega)
    rw [Nat.cast_sub (by omega : u≤s)] at v
    have q := rf_add (s-u) u
    rw [Nat.sub_add_cancel (by omega : u≤s)] at q
    rcases q with q|q
    · linarith only [q,a,(rf_bounds e).1]
    · linarith only [v,congrArg (fun r : ℝ => u*r) q]
#print axioms record_slope

/-- 全部高度判据等价于一条：只看上纪录，左端也是 u+4 而非 N+4。 -/
theorem height_iff_record {M N u : ℕ} (up : 0<u) (un : u≤N)
    (best : ∀ j, 0<j → j≤N → resetFrac j ≤ resetFrac u) :
    WindowHeight M N ↔ (u:ℝ)+4 ≤ 2*(M:ℝ)*(1-resetFrac u)*(log 3-log 2) := by
  refine ⟨fun h => h u up un,?_⟩
  intro h s sp le
  have d : 0<log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have g := sub_pos.mpr (rf_bounds up).2
  have t := record_slope up best sp le
  have a := best s sp le
  apply le_of_mul_le_mul_right _ g
  linarith only [t,a,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (rf_bounds sp).2.le)]
#print axioms height_iff_record


theorem record_area_cover (N : ℕ) (np : 0<N) : ∃ u l, RecordPair u l ∧ (u:ℝ)*resetFrac l+l*(1-resetFrac u)=1 ∧
    max u l ≤ N ∧ N < u+l := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases z : n=0
    · subst n
      refine ⟨1,1,⟨by decide,by decide,?_⟩,by push_cast;ring,by decide,by decide⟩
      intro j jp le;rw [show j=1 by omega];exact ⟨le_rfl,le_rfl⟩
    obtain ⟨u,l,p,co,lo,hi⟩ := ih (by omega)
    by_cases e : n+1<u+l
    · exact ⟨u,l,p,co,by omega,e⟩
    have up := p.1
    have lp := p.2.1
    rcases record_step p with h|h
    · have r : resetFrac (u+l)=resetFrac u+resetFrac l := by
        rcases rf_add u l with e|e
        · exact e
        linarith [h.1,(rf_bounds (by omega : 0<u+l)).1]
      refine ⟨u+l,l,h.2.2,?_,by omega,by omega⟩
      rw [r,Nat.cast_add];linarith only [co]
    · have r : resetFrac (u+l)=resetFrac u+resetFrac l-1 := by
        rcases rf_add u l with e|e
        · linarith [h.1,(rf_bounds (by omega : 0<u+l)).2]
        exact e
      refine ⟨u,u+l,h.2.2,?_,by omega,by omega⟩
      rw [r,Nat.cast_add];linarith only [co]
#print axioms record_area_cover


/-- 相邻上纪录 u<s 的误差满足精确恒等式，因此要求的高度由相邻长度乘积控制。 -/
theorem upper_gap_identity {s u : ℕ} (r : UpperRecord s) (p : PrevUpper s u) :
    (s:ℝ)*(1-resetFrac u)=1+u*(1-resetFrac s) := by
  have up := p.1
  have us := p.2.1
  obtain ⟨a,b,q,area,lo,hi⟩ := record_area_cover (s-1) (by omega)
  have ap := q.1
  have bp := q.2.1
  have eau : a=u := by
    by_contra ne
    exact (p.2.2 a ap (by omega) ne).not_ge (record_gap q u up (by omega)).2
  have eb : b=s-u := by
    by_contra ne
    exact (record_duality r p b bp (by omega) ne).not_ge (record_gap q (s-u) (by omega) (by omega)).1
  rw [eau,eb,frac_complement r up us,Nat.cast_sub us.le] at area
  linarith only [area]
#print axioms upper_gap_identity

/-- 相邻上纪录之间，完整的高度判据不变。 -/
theorem height_plateau {s u N M : ℕ} (p : PrevUpper s u) (lo : u≤N) (hi : N<s) :
    WindowHeight M N ↔ (u:ℝ)+4 ≤ 2*(M:ℝ)*(1-resetFrac u)*(log 3-log 2) := by
  apply height_iff_record p.1 lo
  intro j jp le
  by_cases e : j=u
  · exact e ▸ le_rfl
  exact (p.2.2 j jp (by omega) e).le
#print axioms height_plateau

theorem height_product {s u M : ℕ} (r : UpperRecord s) (p : PrevUpper s u)
    (big : 3*s*(u+4) ≤ 2*M) : WindowHeight M (s-1) := by
  have up := p.1
  have us := p.2.1
  apply (height_plateau p (by omega : u≤s-1) (by omega)).mpr
  have a := before_record_gap r up us
  have b : 3*(s:ℝ)*(u+4) ≤ 2*M := by exact_mod_cast big
  have d := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2/3)
  rw [log_div (by norm_num) (by norm_num)] at d
  have z := sub_pos.mpr (rf_bounds up).2
  linarith only [mul_lt_mul_of_pos_right a (by positivity : (0:ℝ)<u+4),
    mul_le_mul_of_nonneg_right b z.le,mul_le_mul_of_nonneg_left (show 1/3 ≤ log 3-log 2 by linarith only [d])
      (show 0≤2*(M:ℝ)*(1-resetFrac u) by positivity)]
#print axioms height_product


/-- 同一门槛还控制真实轨道的大小次序，而非仅仅控制重置记录。 -/
theorem height_order {x o s y M N : ℕ} (w : Walk x o s y) (mp : 0<M)
    (high : ∀ t ≤ 2*o+s, M ≤ citer t x) (gap : WindowHeight M N) (sp : 0<s) (le : s≤N) :
    (x<y ∧ 2^(o+s)<3^o) ∨ (y<x ∧ 3^o<2^(o+s)) := by
  have pos : 0<x := mp.trans_le (high 0 (by omega))
  by_cases g : 2^(o+s)<3^o
  · exact Or.inl ⟨Nat.lt_of_mul_lt_mul_left ((Nat.mul_lt_mul_of_pos_right g pos).trans_le (walk_bounds w).1),g⟩
  have h : 3^o < 2^(o+s) := by
    apply (not_lt.mp g).lt_of_ne
    intro eq
    have odd : (3^o)%2=1 := by rw [Nat.pow_mod];simp
    rw [eq,show o+s=o+s-1+1 by omega,pow_succ] at odd;omega
  refine Or.inr ⟨?_,h⟩
  by_contra! rise
  have d : 0<log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have e : resetRate*(log 3-log 2)=2*(log 3-log 2)-log 2 := by unfold resetRate;field_simp
  have l := log_lt_log (by positivity) (show (3:ℝ)^o<2^(o+s) by exact_mod_cast h)
  rw [log_pow,log_pow,Nat.cast_add] at l
  have u : (⌊resetRate*s⌋₊:ℝ)+o < 2*s := by
    apply lt_of_mul_lt_mul_right _ d.le
    linarith only [l,mul_lt_mul_of_pos_right (rate_nonintegral sp) d,congrArg (fun t : ℝ => t*s) e]
  have v : (⌊resetRate*s⌋₊:ℝ)+o+1 ≤ 2*s := by
    exact_mod_cast (Nat.succ_le_of_lt (by exact_mod_cast u : ⌊resetRate*s⌋₊+o<2*s))
  have b : (1-resetFrac s)*(log 3-log 2) ≤ (s:ℝ)/(2*M) := by
    have a := log_le_log (by positivity) (show (x:ℝ)+1≤y+1 by exact_mod_cast Nat.add_le_add_right rise 1)
    unfold resetFrac
    linarith only [a,log_shift_half w mp high,mul_le_mul_of_nonneg_right v d.le,congrArg (fun t : ℝ => t*s) e]
  have t := (le_div_iff₀ (by positivity : 0<2*(M:ℝ))).mp b
  linarith only [t,gap s sp le]
#print axioms height_order

/-- 高度门槛之内，直接用约瑟夫指标比较真实端点，等号返回不可能。 -/
theorem height_josephus_order {x o s y M N : ℕ} (w : Walk x o s y) (mp : 0<M)
    (high : ∀ t ≤ 2*o+s, M ≤ citer t x) (gap : WindowHeight M N) (sp : 0<s) (le : s≤N) :
    x≠y ∧ (x<y ↔ dfind 3 (2*x) + resets (o+s) x ≤ dfind 3 (2*y) + ⌊resetRate*s⌋₊) := by
  rw [← gain_barrier w (mp.trans_le (high 0 (by omega))) sp]
  rcases height_order w mp high gap sp le with h|h <;> omega
#print axioms height_josephus_order


/-- 对闭路消去端点误差，获得不含常数补偿项的单侧门槛。 -/
theorem cycle_record_bound {x o n M u : ℕ} (w : Walk x o n x) (np : 0<n)
    (mp : 0<M) (high : ∀ t ≤ 2*o+n, M ≤ citer t x)
    (up : 0<u) (best : ∀ j, 0<j → j≤n → resetFrac j ≤ resetFrac u) :
    2*(M:ℝ)*(1-resetFrac u)*(log 3-log 2) ≤ u := by
  have pos : 0<x := mp.trans_le (high 0 (by omega))
  have l := loop_gap w pos np
  have b : (⌊resetRate*n⌋₊:ℝ)+1 ≤ resets (o+n) x := by
    exact_mod_cast (Nat.succ_le_of_lt (show ⌊resetRate*n⌋₊ < resets (o+n) x by
      exact_mod_cast ((rate_nonintegral np).trans (sub_pos.mp l))))
  have t := index_balance w pos
  have v : (resets (o+n) x:ℝ)+o=2*n := by exact_mod_cast (by omega : resets (o+n) x+o=2*n)
  have d : 0<log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have e : resetRate*(log 3-log 2)=2*(log 3-log 2)-log 2 := by unfold resetRate;field_simp
  have q : (1-resetFrac n)*(log 3-log 2) ≤ (n:ℝ)/(2*M) := by
    unfold resetFrac
    linarith only [log_shift_half w mp high,mul_le_mul_of_nonneg_right (show (⌊resetRate*n⌋₊:ℝ)+1+o ≤ 2*n by linarith only [v,b]) d.le,congrArg (fun r : ℝ => r*n) e]
  have h := (le_div_iff₀ (by positivity : 0<2*(M:ℝ))).mp q
  have a := record_slope up best np le_rfl
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<n by positivity)
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg u),mul_le_mul_of_nonneg_right a (by positivity : 0≤2*(M:ℝ)*(log 3-log 2))]
#print axioms cycle_record_bound

/-- 任意闭路的最低值受相邻两次上纪录的长度乘积约束。 -/
theorem cycle_record_product {x o n M s u : ℕ} (w : Walk x o n x) (np : 0<n)
    (mp : 0<M) (high : ∀ t ≤ 2*o+n, M ≤ citer t x)
    (r : UpperRecord s) (p : PrevUpper s u) (lt : n<s) : 2*M < 3*s*u := by
  have best (j : ℕ) (jp : 0<j) (le : j≤n) : resetFrac j ≤ resetFrac u := by
    by_cases eq : j=u
    · rw [eq]
    exact (p.2.2 j jp (by omega) eq).le
  have h := cycle_record_bound w np mp high p.1 best
  have g := before_record_gap r p.1 p.2.1
  have d := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2/3)
  rw [log_div (by norm_num) (by norm_num)] at d
  have z := mul_le_mul_of_nonneg_left (show 1/3 ≤ log 3-log 2 by linarith only [d])
    (mul_nonneg (show 0≤2*(M:ℝ) by positivity) (sub_nonneg.mpr (rf_bounds p.1).2.le))
  suffices 2*(M:ℝ)<3*s*u by exact_mod_cast this
  linarith only [mul_le_mul_of_nonneg_right (z.trans h) (Nat.cast_nonneg s),mul_lt_mul_of_pos_left g (show (0:ℝ)<M by positivity)]
#print axioms cycle_record_product


/-- 纪录向量与候选计数之间的行列式为非负整数；为零要求长度整除。 -/
theorem gap_lattice {n u s J : ℕ} (rp : 0 < resetRate) (r : UpperRecord s) (p : PrevUpper s u)
    (np : 0 < n) (lt : n < s) (pos : resetRate*n < (J:ℝ)) :
    ∃ k : ℕ, u*J = n*(⌊resetRate*u⌋₊+1)+k ∧
      (k=0 → u ∣ n) ∧
      (u:ℝ)*(J-resetRate*n) = n*(1-resetFrac u)+k := by
  let A := ⌊resetRate*u⌋₊+1
  let B := ⌊resetRate*s⌋₊+1
  have det : s*A=1+u*B := by
    have g := upper_gap_identity r p
    unfold resetFrac at g
    suffices (s:ℝ)*A=1+u*(B:ℝ) by exact_mod_cast this
    unfold A B
    push_cast
    linarith only [g]
  have best (j : ℕ) (jp : 0<j) (le : j≤n) : resetFrac j ≤ resetFrac u := by
    by_cases eq : j=u
    · rw [eq]
    exact (p.2.2 j jp (by omega) eq).le
  have fl : ⌊resetRate*n⌋₊+1 ≤ J := Nat.succ_le_of_lt (Nat.floor_lt (by
    positivity) |>.mpr pos)
  have sl := record_slope p.1 best np le_rfl
  unfold resetFrac at sl
  have h : n*A ≤ u*J := by
    suffices (n:ℝ)*A ≤ u*(J:ℝ) by exact_mod_cast this
    have e : (⌊resetRate*n⌋₊:ℝ)+1 ≤ J := by exact_mod_cast fl
    unfold A
    push_cast
    linarith only [sl,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg u)]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
  refine ⟨k,hk,?_,?_⟩
  · intro z
    rw [z,add_zero] at hk
    have e : n+u*(n*B)=u*(s*J) := by
      calc
        _ = n*(1+u*B) := by ring
        _ = s*(n*A) := by rw [← det];ring
        _ = _ := by rw [← hk];ring
    exact (Nat.dvd_add_iff_left (dvd_mul_right u (n*B))).mpr (e.symm ▸ dvd_mul_right u (s*J))
  · have v : (u:ℝ)*J = n*(A:ℝ)+k := by exact_mod_cast hk
    unfold resetFrac A at *
    push_cast at v
    linarith only [v]

/-- 非整倍情形必须额外支付至少一单位行列式。 -/
theorem lattice_bound {n u s J M : ℕ} (rp : 0 < resetRate) (r : UpperRecord s) (p : PrevUpper s u)
    (np : 0 < n) (lt : n < s) (pos : resetRate*n < (J:ℝ)) (mp : 0<M)
    (bound : ((J:ℝ)-resetRate*n)*(log 3-log 2) ≤ (n:ℝ)/(2*M)) :
    u ∣ n ∨ 2*M*(s+n) < 3*s*u*n := by
  obtain ⟨k,_,div,e⟩ := gap_lattice rp r p np lt pos
  by_cases z : k=0
  · exact Or.inl (div z)
  right
  have a := before_record_gap r p.1 p.2.1
  have b : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hn : (0:ℝ)<n := by positivity
  have hm : (0:ℝ)<M := by positivity
  have v : (s:ℝ)+n < s*(u*((J:ℝ)-resetRate*n)) := by
    rw [e]
    linarith only [mul_lt_mul_of_pos_left a hn,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg s)]
  have d := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2/3)
  rw [log_div (by norm_num) (by norm_num)] at d
  have low : 1/3 ≤ log 3-log 2 := by linarith
  have hi := (le_div_iff₀ (by positivity : 0 < 2*(M:ℝ))).mp bound
  have j := mul_le_mul_of_nonneg_left low (sub_nonneg.mpr pos.le)
  have c : 2*(M:ℝ)*(J-resetRate*n) ≤ 3*n := by linarith only [hi,mul_le_mul_of_nonneg_left j hm.le]
  suffices 2*(M:ℝ)*(s+n)<3*s*u*n by exact_mod_cast this
  linarith only [mul_lt_mul_of_pos_left v hm,mul_le_mul_of_nonneg_left c (show 0 ≤ (s:ℝ)*u by positivity)]

/-- 闭路的单独折半次数若非前一上纪录的倍数，则高度乘积界至少缩小一半。 -/
theorem cycle_record_lattice {x o n M s u : ℕ} (w : Walk x o n x) (np : 0<n)
    (mp : 0<M) (high : ∀ t ≤ 2*o+n, M ≤ citer t x)
    (r : UpperRecord s) (p : PrevUpper s u) (lt : n<s) :
    u ∣ n ∨ 2*M*(s+n) < 3*s*u*n := by
  have pos : 0<x := mp.trans_le (high 0 (by omega))
  have j := sub_pos.mp (loop_gap w pos np)
  apply lattice_bound rate_pos r p np lt j mp
  have t := index_balance w pos
  have v : (resets (o+n) x:ℝ)+o=2*n := by exact_mod_cast (by omega : resets (o+n) x+o=2*n)
  have d : 0<log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have e : resetRate*(log 3-log 2)=2*(log 3-log 2)-log 2 := by unfold resetRate;field_simp
  linarith only [log_shift_half w mp high,congrArg (fun z : ℝ => z*(log 3-log 2)) v,
    congrArg (fun z : ℝ => z*n) e]

/-- 达到旧乘积界一半时，折半数必为上纪录的整倍数。 -/
theorem cycle_multiple {x o n M s u : ℕ} (w : Walk x o n x) (np : 0<n)
    (mp : 0<M) (high : ∀ t ≤ 2*o+n, M ≤ citer t x)
    (r : UpperRecord s) (p : PrevUpper s u) (lt : n<s) (h : 3*s*u ≤ 4*M) : u ∣ n := by
  rcases cycle_record_lattice w np mp high r p lt with d|a
  · exact d
  exfalso
  have b := Nat.mul_le_mul_right n h
  have c := Nat.mul_lt_mul_of_pos_left (by omega : 2*n < s+n) (show 0 < 2*M by omega)
  linarith only [a,b,c]
#print axioms gap_lattice
#print axioms lattice_bound
#print axioms cycle_record_lattice
#print axioms cycle_multiple

/-- 保留完整行列式：余量同时受同余和高度限制。 -/
theorem lattice_refined {n u s J M : ℕ} (rp : 0 < resetRate) (r : UpperRecord s) (p : PrevUpper s u)
    (np : 0 < n) (lt : n < s) (pos : resetRate*n < (J:ℝ)) (mp : 0<M)
    (bound : ((J:ℝ)-resetRate*n)*(log 3-log 2) ≤ (n:ℝ)/(2*M)) :
    ∃ k : ℕ, u*J = n*(⌊resetRate*u⌋₊+1)+k ∧ u ∣ n+s*k ∧
      2*M*(s*k+n) < 3*s*u*n := by
  obtain ⟨k,hk,_,e⟩ := gap_lattice rp r p np lt pos
  refine ⟨k,hk,?_,?_⟩
  · let A := ⌊resetRate*u⌋₊+1
    let B := ⌊resetRate*s⌋₊+1
    have det : s*A=1+u*B := by
      have g := upper_gap_identity r p
      unfold resetFrac at g
      suffices (s:ℝ)*A=1+u*(B:ℝ) by exact_mod_cast this
      unfold A B
      push_cast
      linarith only [g]
    have eq : n+s*k+u*(n*B) = u*(s*J) := by
      calc
        _ = n*(1+u*B)+s*k := by ring
        _ = s*(n*A+k) := by rw [← det];ring
        _ = _ := by unfold A;rw [← hk];ring
    apply (Nat.dvd_add_iff_left (dvd_mul_right u (n*B))).mpr
    rw [eq];exact dvd_mul_right _ _
  have a := before_record_gap r p.1 p.2.1
  have hn : (0:ℝ)<n := by positivity
  have hm : (0:ℝ)<M := by positivity
  have v : (s:ℝ)*k+n < s*(u*((J:ℝ)-resetRate*n)) := by
    rw [e]
    linarith only [mul_lt_mul_of_pos_left a hn]
  have d := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2/3)
  rw [log_div (by norm_num) (by norm_num)] at d
  have low : 1/3 ≤ log 3-log 2 := by linarith
  have hi := (le_div_iff₀ (by positivity : 0 < 2*(M:ℝ))).mp bound
  have j := mul_le_mul_of_nonneg_left low (sub_nonneg.mpr pos.le)
  have c : 2*(M:ℝ)*(J-resetRate*n) ≤ 3*n := by linarith only [hi,mul_le_mul_of_nonneg_left j hm.le]
  suffices 2*(M:ℝ)*(s*k+n)<3*s*u*n by exact_mod_cast this
  linarith only [mul_lt_mul_of_pos_left v hm,mul_le_mul_of_nonneg_left c (show 0 ≤ (s:ℝ)*u by positivity)]


/-- 若纪录整除长度而高度足够，重置数也按同一倍数缩放。 -/
theorem locked_counts {n u s J M : ℕ} (rp : 0 < resetRate) (r : UpperRecord s) (p : PrevUpper s u)
    (np : 0 < n) (lt : n < s) (pos : resetRate*n < (J:ℝ)) (mp : 0<M)
    (bound : ((J:ℝ)-resetRate*n)*(log 3-log 2) ≤ (n:ℝ)/(2*M))
    (large : 3*n ≤ 2*M) (mult : u ∣ n) :
    ∃ t : ℕ, n = t*u ∧ J = t*(⌊resetRate*u⌋₊+1) ∧ n.gcd J = t := by
  obtain ⟨k,hk,_,b⟩ := lattice_refined rp r p np lt pos mp bound
  let A := ⌊resetRate*u⌋₊+1
  let B := ⌊resetRate*s⌋₊+1
  have det : s*A=1+u*B := by
    have g := upper_gap_identity r p
    unfold resetFrac at g
    suffices (s:ℝ)*A=1+u*(B:ℝ) by exact_mod_cast this
    unfold A B
    push_cast
    linarith only [g]
  have cop : u.Coprime A := by
    apply Nat.coprime_of_dvd'
    intro q _ a d
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left a B)).mpr
    rw [← det];exact dvd_mul_of_dvd_right d s
  have dk : u ∣ k := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left mult A)).mpr (by
    unfold A;rw [← hk];exact dvd_mul_right _ _)
  have z : k=0 := by
    by_contra h
    have le := Nat.le_of_dvd (Nat.pos_of_ne_zero h) dk
    have f := Nat.mul_le_mul_left (s*u) large
    have g := Nat.mul_le_mul_left (2*M) (Nat.mul_le_mul_left s le)
    linarith only [b,f,g,Nat.zero_le (2*M*n)]
  obtain ⟨t,et⟩ := mult
  have nt : n=t*u := by rw [et,Nat.mul_comm]
  have jt : J=t*A := by
    apply Nat.mul_left_cancel p.1
    rw [hk,z,add_zero,nt];unfold A;ring
  exact ⟨t,nt,jt,by rw [nt,jt,Nat.gcd_mul_left,cop.gcd_eq_one,mul_one]⟩

/-- 由计数平衡，奇数轮和重置数与折半数有相同的公约数。 -/
theorem count_gcd {n o J : ℕ} (e : J+o=2*n) : n.gcd o = n.gcd J := by
  have f : ∀ k : ℕ, k ∣ n → (k ∣ J ↔ k ∣ o) := by
    intro k h
    have a : k ∣ J+o := by rw [e];exact dvd_mul_of_dvd_right h 2
    exact ⟨fun j => (Nat.dvd_add_iff_right j).mpr a,fun z => (Nat.dvd_add_iff_left z).mpr a⟩
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((f _ (Nat.gcd_dvd_left _ _)).mpr (Nat.gcd_dvd_right _ _))
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((f _ (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _))

/-- 在高闭路的整倍分支，计数的公因子由相邻上纪录决定；不推出步序重复。 -/
theorem cycle_locked {x o n M s u : ℕ} (w : Walk x o n x) (np : 0<n)
    (mp : 0<M) (high : ∀ t ≤ 2*o+n, M ≤ citer t x)
    (r : UpperRecord s) (p : PrevUpper s u) (lt : n<s) (large : 3*n ≤ 2*M) (mult : u ∣ n) :
    n = n.gcd o * u ∧ resets (o+n) x = n.gcd o * (⌊resetRate*u⌋₊+1) := by
  have pos : 0<x := mp.trans_le (high 0 (by omega))
  have j := sub_pos.mp (loop_gap w pos np)
  have t := index_balance w pos
  have b : ((resets (o+n) x:ℝ)-resetRate*n)*(log 3-log 2) ≤ (n:ℝ)/(2*M) := by
    have v : (resets (o+n) x:ℝ)+o=2*n := by exact_mod_cast (by omega : resets (o+n) x+o=2*n)
    have d : 0<log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
    have e : resetRate*(log 3-log 2)=2*(log 3-log 2)-log 2 := by unfold resetRate;field_simp
    linarith only [log_shift_half w mp high,congrArg (fun z : ℝ => z*(log 3-log 2)) v,
      congrArg (fun z : ℝ => z*n) e]
  obtain ⟨k,e,f,g⟩ := locked_counts rate_pos r p np lt j mp b large mult
  rw [count_gcd (show resets (o+n) x + o = 2*n by omega),g]
  exact ⟨e,f⟩
#print axioms lattice_refined
#print axioms locked_counts
#print axioms count_gcd
#print axioms cycle_locked

end OrbitMass

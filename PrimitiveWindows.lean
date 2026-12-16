import OrbitMass
open MixedGap CollatzIterate CollatzC Accelerated
namespace OrbitMass.PrimitiveWindows

/-- 标准步遇到奇数记 1，偶数记 0。 -/
def oddBit (x : ℕ) := if x%2=0 then 0 else 1

/-- 窗口移一位时的计数守恒。 -/
theorem slide (p x : ℕ) : countOdd p x + oddBit (citer p x) =
    oddBit x + countOdd p (collatz x) := by
  induction p generalizing x with
  | zero => simp [countOdd,citer]
  | succ p ih =>
    have h : citer (p+1) x = citer p (collatz x) := by
      rw [← Accelerated.citer_add];rfl
    rw [h]
    change (oddBit x + countOdd p (collatz x)) + _ = oddBit x + (oddBit (collatz x) + countOdd p (collatz (collatz x)))
    rw [add_assoc,ih]

/-- 相邻窗口计数不变，就能对齐两条奇偶字。 -/
theorem flat_word (N p x : ℕ)
    (h : ∀ i<N, countOdd p (citer i x) = countOdd p (citer (i+1) x)) :
    pattern N x = pattern N (citer p x) := by
  induction N generalizing x with
  | zero => rfl
  | succ N ih =>
    have e : countOdd p x = countOdd p (collatz x) := h 0 (by omega)
    have v := slide p x
    rw [e] at v
    have b : (x%2 == 0) = (citer p x%2 == 0) := by
      unfold oddBit at v
      have z : x%2 = citer p x%2 := by split_ifs at v <;> omega
      rw [z]
    have c (i : ℕ) : citer i (collatz x) = citer (i+1) x := Accelerated.citer_add i 1 x
    simp only [pattern]
    rw [b,show collatz (citer p x)=citer p (collatz x) from (c p).symm]
    congr 1
    apply ih
    intro i hi
    rw [c,c];exact h (i+1) (by omega)

/-- 同长同字的两个闭路起点相同；不要求周期最小。 -/
theorem same_return {N x y : ℕ} (np : 0<N) (a : citer N x=x) (b : citer N y=y)
    (same : pattern N x=pattern N y) : x=y := by
  have h := countOdd_pattern N same
  have e : countEven N x=countEven N y := by have := count_add x N;have := count_add y N;omega
  have u := iterate_cOf x N
  have v := iterate_cOf y N
  rw [a,h,e,cOf_pattern N same] at u
  rw [b] at v
  have ne : 2^countEven N y ≠ 3^countOdd N y := by
    intro z
    have c := (show Nat.Coprime 2 3 by decide).pow (countEven N y) (countOdd N y)
    have f := c.eq_one_of_dvd (dvd_of_eq z)
    have g := count_add y N
    by_cases q : countEven N y=0
    · have := Nat.one_lt_pow (by omega : countOdd N y ≠ 0) (by decide : 1<3);omega
    · have := Nat.one_lt_pow q (by decide : 1<2);omega
  have eq : ((2:ℤ)^countEven N y-3^countOdd N y)*((x:ℤ)-y) = 0 := by
    zify at u v
    linarith only [u,v]
  rcases mul_eq_zero.mp eq with z|z
  · exact False.elim (ne (by exact_mod_cast sub_eq_zero.mp z))
  · exact_mod_cast sub_eq_zero.mp z

/-- 闭路上的滑窗计数恒定，当且仅当窗长本身是返回时间。 -/
theorem flat_iff {N p x : ℕ} (np : 0<N) (loop : citer N x=x) :
    (∀ i<N, countOdd p (citer i x) = countOdd p (citer (i+1) x)) ↔ citer p x=x := by
  constructor
  · intro h
    have b : citer N (citer p x)=citer p x := by
      rw [Accelerated.citer_add,Nat.add_comm,← Accelerated.citer_add,loop]
    exact (same_return np loop b (flat_word N p x h)).symm
  · intro h i _
    have e : citer p (citer i x)=citer i x := by
      rw [Accelerated.citer_add,Nat.add_comm,← Accelerated.citer_add,h]
    have q := slide p (citer i x)
    rw [e] at q
    change countOdd p (citer i x) = countOdd p (collatz (citer i x))
    omega


open Finset

/-- 环形窗口总和：每个奇数步恰被计入 p 次，允许跨多圈。 -/
theorem window_total {N x : ℕ} (loop : citer N x=x) (p : ℕ) :
    (∑ i ∈ range N, countOdd p (citer i x)) = p*countOdd N x := by
  have shift (f : ℕ → ℕ) : (∑ i ∈ range N, f (collatz (citer i x))) = ∑ i ∈ range N, f (citer i x) := by
    have h := sum_range_succ' (fun i => f (citer i x)) N
    rw [sum_range_succ,loop] at h
    simp only [citer] at h
    omega
  have bit : (∑ i ∈ range N, oddBit (citer i x)) = countOdd N x := by
    clear shift loop
    induction N generalizing x with
    | zero => simp [countOdd]
    | succ N ih =>
      rw [sum_range_succ']
      have e (i : ℕ) : citer (i+1) x = citer i (collatz x) := (Accelerated.citer_add i 1 x).symm
      simp only [e,ih]
      rw [Nat.add_comm];rfl
  induction p with
  | zero => simp [countOdd]
  | succ p ih =>
    change (∑ i ∈ range N, (oddBit (citer i x)+countOdd p (collatz (citer i x)))) = _
    rw [sum_add_distrib,bit,shift (countOdd p),ih,Nat.succ_mul,Nat.add_comm]

/-- 平均为整数但窗口没有闭合，必有严格低于及严格高于平均的窗口。 -/
theorem straddle {N p x a : ℕ} (np : 0<N) (loop : citer N x=x) (ne : citer p x ≠ x)
    (mean : p*countOdd N x=N*a) :
    (∃ i<N, countOdd p (citer i x)<a) ∧ (∃ i<N, a<countOdd p (citer i x)) := by
  let f := fun i => countOdd p (citer i x)
  have h : (∑ i ∈ range N, f i) = ∑ _i ∈ range N, a := by
    unfold f;rw [window_total loop,mean,sum_const,card_range,smul_eq_mul]
  have diff : ∃ i ∈ range N, f i ≠ a := by
    by_contra! all
    apply ne
    apply (flat_iff np loop).mp
    intro i hi
    change f i = f (i+1)
    rw [all i (mem_range.mpr hi)]
    by_cases z : i+1=N
    · have q : f N=f 0 := by simp [f,loop,citer]
      rw [z,q,all 0 (mem_range.mpr np)]
    exact (all _ (mem_range.mpr (by omega))).symm
  obtain ⟨i,hi,d⟩ := diff
  constructor
  · change ∃ j<N, f j<a
    by_contra! g
    exact (ne_of_lt (sum_lt_sum (s:=range N) (f:=fun _ => a) (g:=f) (fun j hj => g j (mem_range.mp hj))
      ⟨i,hi,lt_of_le_of_ne (g i (mem_range.mp hi)) d.symm⟩)) h.symm
  · change ∃ j<N, a<f j
    by_contra! g
    exact (ne_of_lt (sum_lt_sum (s:=range N) (f:=f) (g:=fun _ => a) (fun j hj => g j (mem_range.mp hj))
      ⟨i,hi,lt_of_le_of_ne (g i (mem_range.mp hi)) d⟩)) h

/-- 最小周期的两类计数有公因子时，约分窗长处的奇数步数必跨过均值。 -/
theorem primitive_windows {x o n t a u : ℕ} (w : Walk x o n x)
    (least : ∀ j, 0<j → j<2*o+n → citer j x ≠ x)
    (ht : 1<t) (hu : 0<u) (hn : n=t*u) (ho : o=t*a) :
    (∃ i<2*o+n, countOdd (2*a+u) (citer i x)<a) ∧
    (∃ i<2*o+n, a<countOdd (2*a+u) (citer i x)) := by
  have e : 2*o+n=t*(2*a+u) := by rw [ho,hn];ring
  have h : 2*a+u < 2*o+n := by rw [e];exact lt_mul_of_one_lt_left (by omega) ht
  apply straddle (by omega) w.standard.1 (least _ (by omega) h)
  rw [w.standard.2,e,ho];ring
/-- 标准步拼接时，奇数步数相加。 -/
theorem odd_append (p q x : ℕ) :
    countOdd (p+q) x = countOdd p x+countOdd q (citer p x) := by
  induction p generalizing x with
  | zero => simp [citer,countOdd]
  | succ p ih =>
    rw [Nat.succ_add]
    change oddBit x + countOdd (p+q) (collatz x) =
      (oddBit x + countOdd p (collatz x)) + countOdd q (citer (p+1) x)
    rw [ih,show citer p (collatz x) = citer (p+1) x from Accelerated.citer_add p 1 x,add_assoc]

/-- 对整段作不重叠等分，分块计数之和等于总计数。 -/
theorem partition_total (t p x : ℕ) :
    (∑ j ∈ range t, countOdd p (citer (j*p) x)) = countOdd (t*p) x := by
  induction t with
  | zero => simp [countOdd]
  | succ t ih => rw [sum_range_succ,ih,Nat.succ_mul,odd_append]

/-- 闭路全长的奇数计数不随起点改变。 -/
theorem odd_shift {N x : ℕ} (loop : citer N x=x) (i : ℕ) :
    countOdd N (citer i x) = countOdd N x := by
  have h := odd_append N i x
  rw [loop,Nat.add_comm] at h
  rw [odd_append] at h
  omega

/-- 同一相位的等分窗中，有一个偏离均值就必须有正负两种偏差。 -/
theorem phase_straddle {t p x a : ℕ} (loop : citer (t*p) x=x)
    (avg : countOdd (t*p) x=t*a) {i j : ℕ} (hj : j<t)
    (dev : countOdd p (citer (j*p+i) x) ≠ a) :
    (∃ k<t, countOdd p (citer (k*p+i) x)<a) ∧
    (∃ k<t, a<countOdd p (citer (k*p+i) x)) := by
  let f := fun k => countOdd p (citer (k*p+i) x)
  have h : (∑ k ∈ range t, f k) = ∑ _k ∈ range t, a := by
    unfold f
    simp_rw [← Accelerated.citer_add]
    rw [partition_total,odd_shift loop,avg,sum_const,card_range,smul_eq_mul]
  change f j ≠ a at dev
  constructor
  · change ∃ k<t, f k<a
    by_contra! all
    exact (ne_of_lt (sum_lt_sum (s:=range t) (f:=fun _ => a) (g:=f)
      (fun k hk => all k (mem_range.mp hk))
      ⟨j,mem_range.mpr hj,lt_of_le_of_ne (all j hj) dev.symm⟩)) h.symm
  · change ∃ k<t, a<f k
    by_contra! all
    exact (ne_of_lt (sum_lt_sum (s:=range t) (f:=f) (g:=fun _ => a)
      (fun k hk => all k (mem_range.mp hk))
      ⟨j,mem_range.mpr hj,lt_of_le_of_ne (all j hj) dev⟩)) h

/-- 在非返回的等分窗长，存在同一相位内的一低一高。 -/
theorem phase_exists {t p x a : ℕ} (np : 0<t*p) (loop : citer (t*p) x=x)
    (avg : countOdd (t*p) x=t*a) (ne : citer p x ≠ x) :
    ∃ i<p, (∃ k<t, countOdd p (citer (k*p+i) x)<a) ∧
      (∃ k<t, a<countOdd p (citer (k*p+i) x)) := by
  have mean : p*countOdd (t*p) x=t*p*a := by rw [avg];ring
  obtain ⟨⟨i,hi,lo⟩,_⟩ := straddle np loop ne mean
  have hp : 0<p := by by_contra! e; simp [show p=0 by omega] at np
  have decomp : i/p*p+i%p=i := by
    rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  have hj : i/p < t := (Nat.div_lt_iff_lt_mul hp).mpr hi
  exact ⟨i%p,Nat.mod_lt _ hp,phase_straddle loop avg hj (by rw [decomp];omega)⟩
/-- 在整均值的等分问题中，同相位双向偏差恰好检测非返回。 -/
theorem phase_iff_nonreturn {t p x a : ℕ} (np : 0<t*p) (loop : citer (t*p) x=x)
    (avg : countOdd (t*p) x=t*a) :
    (∃ i<p, (∃ k<t, countOdd p (citer (k*p+i) x)<a) ∧
      (∃ k<t, a<countOdd p (citer (k*p+i) x))) ↔ citer p x ≠ x := by
  refine ⟨?_, phase_exists np loop avg⟩
  rintro ⟨i, hi, ⟨k,hk,lo⟩, ⟨l,hl,high⟩⟩ ret
  have flat := (flat_iff np loop).mpr ret
  have at_zero (j : ℕ) (h : j ≤ t*p) : countOdd p (citer j x)=countOdd p x := by
    induction j with
    | zero => rfl
    | succ j ih => exact (flat j (by omega)).symm.trans (ih (by omega))
  have inside (j : ℕ) (hj : j<t) : j*p+i ≤ t*p := calc
    j*p+i ≤ (j+1)*p := by rw [Nat.succ_mul]; omega
    _ ≤ t*p := Nat.mul_le_mul_right p (by omega)
  rw [at_zero _ (inside k hk)] at lo
  rw [at_zero _ (inside l hl)] at high
  omega
#print axioms phase_iff_nonreturn

#print axioms phase_straddle
#print axioms phase_exists

#print axioms slide
#print axioms flat_word
#print axioms same_return
#print axioms flat_iff
#print axioms window_total
#print axioms straddle
#print axioms primitive_windows
end OrbitMass.PrimitiveWindows

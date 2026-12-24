import CollatzC
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace PeriodBridge
open CollatzIterate CollatzC Filter

/-- 与 OpenAI 第 382 组的无理性指数结论对齐；这里只是定义，不假设它成立。 -/
def Sharp (ξ : ℝ) : Prop :=
  (⨆ w : ℝ, ⨆ (_ : ∃ᶠ n : ℕ in atTop, ∃ m : ℤ,
    ξ ≠ m / n ∧ |ξ - m / n| < (n:ℝ) ^ (-w)), (w : EReal)) = 2

theorem sharp_bound {ξ w : ℝ} (h : Sharp ξ) (hw : 2 < w) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℤ, ξ ≠ m/n → (n:ℝ)^(-w) ≤ |ξ-m/n| := by
  unfold Sharp at h
  have hn : ¬ ∃ᶠ n : ℕ in atTop, ∃ m : ℤ, ξ ≠ m/n ∧ |ξ-m/n| < (n:ℝ)^(-w) := by
    intro bad
    have le : (w : EReal) ≤ 2 := by
      rw [← h]
      exact le_iSup_of_le w (le_iSup_of_le bad le_rfl)
    exact hw.not_ge (by apply EReal.coe_le_coe_iff.mp; rw [show ((2:ℝ):EReal) = 2 by rw [show (2:ℝ)=1+1 by norm_num,EReal.coe_add,EReal.coe_one]; norm_num]; exact le)
  filter_upwards [not_frequently.mp hn] with n h m ne
  exact le_of_not_gt fun lt => h ⟨m,ne,lt⟩

private theorem cap (p n L : ℕ) (pos : 0 < L) (floor : ∀ t, L ≤ citer t n) :
    (2:ℝ)^countEven p n * (citer p n : ℝ) ≤ (3+1/(L:ℝ))^countOdd p n * n := by
  induction p generalizing n with
  | zero => simp [countEven,countOdd,citer]
  | succ p ih =>
    have v := ih (collatz n) (fun t => by rw [← citer_comm]; exact floor (t+1))
    have lo : (L:ℝ) ≤ n := by exact_mod_cast (show L ≤ n from floor 0)
    rw [citer,citer_comm,countEven,countOdd]
    by_cases e : n%2=0
    · simp only [e,ite_true,zero_add,pow_add,pow_one]
      have eq : 2*(collatz n:ℝ) = n := by exact_mod_cast (show 2*collatz n=n by rw [collatz_even e]; omega)
      nlinarith only [v,congrArg (fun a : ℝ => (3+1/(L:ℝ))^countOdd p (collatz n) * a) eq]
    · simp only [e,ite_false,zero_add,pow_add,pow_one]
      have up : (collatz n:ℝ) ≤ (3+1/(L:ℝ))*n := by
        rw [collatz_odd (by omega : n%2=1)]
        push_cast
        have le : 1 ≤ (n:ℝ)/L := (one_le_div (by positivity)).mpr lo
        rw [add_mul,one_div,inv_mul_eq_div]
        exact add_le_add_right le _
      exact v.trans (by rw [mul_comm (3+1/(L:ℝ)),mul_assoc]; exact mul_le_mul_of_nonneg_left up (by positivity))

noncomputable def ratio := Real.log 3 / Real.log 2


theorem ratio_irrational : Irrational ratio := by
  rintro ⟨q,h⟩
  have den : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  have two : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have three : 0 < Real.log 3 := Real.log_pos (by norm_num)
  unfold ratio at h
  rw [Rat.cast_def] at h
  have num : (0:ℝ) < q.num := (div_pos_iff_of_pos_right den).mp (h.symm ▸ div_pos three two : (0:ℝ) < (q.num:ℝ)/q.den)
  have ip : 0 < q.num := by exact_mod_cast num
  have eq : (q.num.toNat:ℝ)*Real.log 2 = (q.den:ℝ)*Real.log 3 := by
    rw [show (q.num.toNat:ℝ) = q.num by exact_mod_cast Int.toNat_of_nonneg ip.le]
    nlinarith only [(div_eq_div_iff den.ne' two.ne').mp h]
  have v := congrArg Real.exp eq
  rw [Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by norm_num),Real.exp_log (by norm_num)] at v
  have pow : (2:Nat)^q.num.toNat = 3^q.den := by exact_mod_cast v
  have even : (2:Nat)^q.num.toNat % 2 = 0 := by
    rw [Nat.pow_mod]; simp [Nat.ne_of_gt (show 0 < q.num.toNat by omega)]
  rw [pow,Nat.pow_mod] at even
  simp at even
#print axioms ratio_irrational

/-- 适配含有代数数对数的周期域。两项输入都保留为前提，不导入外部结论。 -/
theorem via_field (F : Subfield ℂ)
    (logs : ∀ z : ℂ, IsAlgebraic ℚ (Complex.exp z) → z ∈ F)
    (approx : ∀ ξ : ℝ, (ξ : ℂ) ∈ F → Irrational ξ → Sharp ξ) : Sharp ratio := by
  apply approx ratio _ ratio_irrational
  unfold ratio
  rw [Complex.ofReal_div]
  apply F.div_mem
  · apply logs
    rw [← Complex.ofReal_exp,Real.exp_log (by norm_num)]
    norm_num
    simpa using (isAlgebraic_algebraMap (A:=ℂ) (3:ℚ))
  · apply logs
    rw [← Complex.ofReal_exp,Real.exp_log (by norm_num)]
    norm_num
    simpa using (isAlgebraic_algebraMap (A:=ℂ) (2:ℚ))
#print axioms via_field

theorem cycle_window {n p L : ℕ} (pos : 0 < L) (floor : ∀ t, L ≤ citer t n)
    (hp : 0 < p) (back : citer p n = n) (odd : 0 < countOdd p n) :
    ratio < (countEven p n:ℝ)/countOdd p n ∧
    (countEven p n:ℝ)/countOdd p n - ratio < 1/(L:ℝ) := by
  have hn : 0 < n := pos.trans_le (floor 0)
  have lg : (1:ℝ)/2 ≤ Real.log 2 := by
    have v := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
    rw [Real.log_inv] at v
    linarith
  have lp : 0 < Real.log 2 := by linarith
  have a := cap p n L pos floor
  rw [back] at a
  have b := Real.log_le_log (by positivity) (le_of_mul_le_mul_right a (by positivity))
  rw [Real.log_pow,Real.log_pow] at b
  have u := Real.log_le_sub_one_of_pos (show (0:ℝ)<(3+1/(L:ℝ))/3 by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at u
  have g := cycle_count_pow_gt n p hn hp back
  have lower := Real.log_lt_log (by positivity) (show (3:ℝ)^countOdd p n < 2^countEven p n by exact_mod_cast g)
  rw [Real.log_pow,Real.log_pow] at lower
  unfold ratio
  constructor
  · rw [div_lt_div_iff₀ lp (by positivity)]
    nlinarith only [lower]
  · have top : (countEven p n:ℝ)/countOdd p n ≤ Real.log (3+1/(L:ℝ))/Real.log 2 := by
      rw [div_le_div_iff₀ (by positivity) lp]
      nlinarith only [b]
    apply lt_of_le_of_lt (sub_le_sub top (le_refl _))
    rw [← sub_div,div_lt_iff₀ lp]
    have v := mul_le_mul_of_nonneg_left lg (by positivity : (0:ℝ) ≤ 1/(L:ℝ))
    linarith [show (0:ℝ) < 1/(L:ℝ) by positivity]

/-- 条件桥：指数二假设只给渐近门槛，不提供有效的具体起算点。 -/
theorem cycle_floor_of_sharp (sharp : Sharp ratio) {w : ℝ} (hw : 2 < w) :
    ∃ N : ℕ, ∀ n p L : ℕ, 0 < L → (∀ t, L ≤ citer t n) → 0 < p → citer p n = n →
      N ≤ countOdd p n → (L:ℝ) < (countOdd p n:ℝ)^w := by
  obtain ⟨N,h⟩ := eventually_atTop.1 (sharp_bound sharp hw)
  refine ⟨N+1,?_⟩
  intro n p L pos floor hp back big
  have odd : 0 < countOdd p n := by omega
  obtain ⟨lo,hi⟩ := cycle_window pos floor hp back odd
  have err := h (countOdd p n) (by omega) (countEven p n : ℤ)
  push_cast at err
  specialize err lo.ne
  rw [abs_sub_comm,abs_of_pos (sub_pos.mpr lo),Real.rpow_neg (by positivity)] at err
  have cmp := err.trans_lt hi
  rw [one_div] at cmp
  exact (inv_lt_inv₀ (by positivity) (by positivity)).mp cmp
#print axioms cycle_window
#print axioms cycle_floor_of_sharp

/-- 对接周期域定理的最终接口。无条件部分是 cycle_window，不能省略这里的输入。 -/
theorem cycle_floor_via_field (F : Subfield ℂ)
    (logs : ∀ z : ℂ, IsAlgebraic ℚ (Complex.exp z) → z ∈ F)
    (approx : ∀ ξ : ℝ, (ξ : ℂ) ∈ F → Irrational ξ → Sharp ξ)
    {w : ℝ} (hw : 2 < w) :
    ∃ N : ℕ, ∀ n p L : ℕ, 0 < L → (∀ t, L ≤ citer t n) → 0 < p → citer p n = n →
      N ≤ countOdd p n → (L:ℝ) < (countOdd p n:ℝ)^w :=
  cycle_floor_of_sharp (via_field F logs approx) hw
#print axioms cycle_floor_via_field

private theorem factor (a : ℕ) (ha : 1 < a) : (a-1)*(3*a+1)^6 ≤ (a+1)*(3*a)^6 := by
  obtain ⟨b,h⟩ := Nat.exists_eq_add_of_le (show 1 ≤ a by omega)
  rw [h,Nat.add_sub_cancel_left]
  ring_nf
  omega

/-- Partitioning arguments use the same spacing budget regardless of the orbit
or of the power used in the multiplicative correction. -/
theorem height_product_bound_of_spacing (S : Finset ℕ) (stride offset : ℕ)
    (up down : ℕ → ℕ)
    (dom : ∀ a, offset < a → down a ≤ up a)
    (factor : ∀ a, offset < a → (a-offset)*up a ≤ (a-offset+stride)*down a)
    (space : ∀ a ∈ S, ∀ b ∈ S, a < b → a+stride ≤ b) :
    ∀ L, offset < L → (∀ a ∈ S, L ≤ a) →
      (L-offset)*(∏ a ∈ S, up a) ≤
        (L-offset+stride*S.card)*(∏ a ∈ S, down a) := by
  induction S using Finset.induction_on_min with
  | empty => simp
  | insert a S low ih =>
    intro L pos H
    have ha := H a (Finset.mem_insert_self _ _)
    have ap : offset < a := by omega
    have out : a ∉ S := fun h => (low a h).false
    have ih' := ih (fun u hu v hv uv ↦ space u (Finset.mem_insert_of_mem hu)
      v (Finset.mem_insert_of_mem hv) uv) (L+stride) (by omega) (fun z hz ↦
        le_trans (Nat.add_le_add_right ha _) (space a (Finset.mem_insert_self ..)
          z (Finset.mem_insert_of_mem hz) (low z hz)))
    have bound : (L-offset)*up a ≤ (L-offset+stride)*down a := by
      have h := factor a ap
      have g := Nat.mul_le_mul_left (a-L) (dom a ap)
      rw [show a-offset = (a-L)+(L-offset) by omega,
        show (a-L)+(L-offset)+stride = (a-L)+(L-offset+stride) by omega,
        add_mul,add_mul] at h
      omega
    rw [Finset.prod_insert out,Finset.prod_insert out,Finset.card_insert_of_notMem out,
      Nat.mul_succ,show L-offset+ (stride*S.card+stride) =
        (L+stride-offset)+stride*S.card by omega]
    calc
      _ ≤ (L-offset+stride)*down a*(∏ a ∈ S, up a) := by
        simpa only [mul_assoc] using Nat.mul_le_mul_right _ bound
      _ ≤ _ := by
        rw [show L-offset+stride = L+stride-offset by omega]
        simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_left (down a) ih'

/-- Odd heights are spaced by at least two. -/
theorem odd_height_product_bound (S : Finset ℕ) (L : ℕ) (pos : 1 < L)
    (good : ∀ a ∈ S, L ≤ a ∧ a%2=1) :
    (L-1)*(∏ x ∈ S, (3*x+1)^6) ≤ (L-1+2*S.card)*(∏ x ∈ S, (3*x)^6) := by
  apply height_product_bound_of_spacing S 2 1
  · exact fun a _ ↦ Nat.pow_le_pow_left (by omega) _
  · intro a ha
    simpa only [show a-1+2 = a+1 by omega] using factor a ha
  · intro a ha b hb ab
    have ma := (good a ha).2
    have mb := (good b hb).2
    omega
  · exact pos
  · exact fun a h ↦ (good a h).1

private theorem six_gap_factor (a : ℕ) (ha : 3 ≤ a) :
    (a-3)*(3*a+1)^18 ≤ (a+3)*(3*a)^18 := by
  let b : ℤ := (a : ℤ)-3
  have hb : 0 ≤ b := by dsimp [b]; omega
  have aux : 0 ≤ (b+6)*(3*b+9)^18-b*(3*b+10)^18 := by ring_nf; positivity
  have aux' := sub_nonneg.mp aux
  have hb1 : b+6 = (a : ℤ)+3 := by dsimp [b]; ring
  have hb2 : 3*b+9 = 3*(a : ℤ) := by dsimp [b]; ring
  have hb3 : 3*b+10 = 3*(a : ℤ)+1 := by dsimp [b]; ring
  rw [hb1,hb2,hb3] at aux'
  have hcast : ((a-3 : ℕ) : ℤ) = b := by rw [Int.ofNat_sub ha]; rfl
  rw [← hcast] at aux'
  exact_mod_cast aux'


theorem odd_mod_six_height_product_bound (S : Finset ℕ) (r L : ℕ) (Lpos : 3 < L)
    (good : ∀ a ∈ S, L ≤ a ∧ a % 6 = r) :
    (L-3)*(∏ a ∈ S, (3*a+1)^18) ≤ (L-3+6*S.card)*(∏ a ∈ S, (3*a)^18) := by
  apply height_product_bound_of_spacing S 6 3
  · exact fun a _ ↦ Nat.pow_le_pow_left (by omega) _
  · intro a ha
    simpa only [show a-3+6 = a+3 by omega] using six_gap_factor a ha.le
  · intro a ha b hb ab
    have ma := (good a ha).2
    have mb := (good b hb).2
    omega
  · exact Lpos
  · exact fun a h ↦ (good a h).1

/-- Splitting the odd heights into the two classes not divisible by 3
retains the product of the two correction budgets before averaging. -/
theorem coprime_odd_height_class_budget (S : Finset ℕ) (L : ℕ) (Lpos : 3 < L)
    (good : ∀ a ∈ S, L ≤ a ∧ (a % 6 = 1 ∨ a % 6 = 5)) :
    (L-3)^2*(∏ a ∈ S, (3*a+1)^18) ≤ ((L-3+6*(S.filter (· % 6 = 1)).card)*(L-3+6*(S.filter (· % 6 ≠ 1)).card))*(∏ a ∈ S, (3*a)^18) := by
  let p := fun a : ℕ ↦ a % 6 = 1
  let U := S.filter p
  let V := S.filter (fun a ↦ ¬ p a)
  have lo := odd_mod_six_height_product_bound U 1 L Lpos (by
    intro a h
    obtain ⟨mem,e⟩ := Finset.mem_filter.mp h
    exact ⟨(good a mem).1,e⟩)
  have hi := odd_mod_six_height_product_bound V 5 L Lpos (by
    intro a h
    obtain ⟨mem,ne⟩ := Finset.mem_filter.mp h
    obtain ⟨v,r | r⟩ := good a mem
    · exact (ne r).elim
    · exact ⟨v,r⟩)
  have prod (f : ℕ → ℕ) : (∏ a ∈ U, f a)*(∏ a ∈ V, f a) = ∏ a ∈ S, f a :=
    Finset.prod_filter_mul_prod_filter_not S p f
  calc
    _ = ((L-3)*(∏ a ∈ U, (3*a+1)^18))*((L-3)*(∏ a ∈ V, (3*a+1)^18)) := by
      rw [← prod,pow_two]
      ring
    _ ≤ ((L-3+6*U.card)*(∏ a ∈ U, (3*a)^18))*
        ((L-3+6*V.card)*(∏ a ∈ V, (3*a)^18)) := Nat.mul_le_mul lo hi
    _ = ((L-3+6*U.card)*(L-3+6*V.card))*(∏ a ∈ S, (3*a)^18) := by
      rw [← prod]
      ring

/-- The averaging loss is exactly the square of the class imbalance. -/
theorem class_budget_imbalance (D u v : ℤ) :
    (D+3*(u+v))^2 = (D+6*u)*(D+6*v) + 9*(u-v)^2 := by ring

theorem class_budget_le_average (D u v : ℕ) :
    (D+6*u)*(D+6*v) ≤ (D+3*(u+v))^2 := by
  have h : ((D:ℤ)+6*u)*((D:ℤ)+6*v) ≤ ((D:ℤ)+3*((u:ℤ)+v))^2 := by
    rw [class_budget_imbalance]
    nlinarith [sq_nonneg ((D:ℤ)*0+(u-v))]
  exact_mod_cast h

/-- The averaged ninth-power bound follows by discarding the class imbalance. -/
theorem coprime_odd_height_product_bound (S : Finset ℕ) (L : ℕ) (Lpos : 3 < L)
    (good : ∀ a ∈ S, L ≤ a ∧ (a % 6 = 1 ∨ a % 6 = 5)) :
    (L-3)^2*(∏ a ∈ S, (3*a+1)^18) ≤ (L-3+3*S.card)^2*(∏ a ∈ S, (3*a)^18) := by
  let p := fun a : ℕ ↦ a % 6 = 1
  let U := S.filter p
  let V := S.filter (fun a ↦ ¬ p a)
  have counts : U.card+V.card = S.card := Finset.card_filter_add_card_filter_not p
  exact (coprime_odd_height_class_budget S L Lpos good).trans (by
    rw [← counts]
    exact Nat.mul_le_mul_right _ (class_budget_le_average _ _ _))

private def odds (p n : ℕ) := ((Finset.range p).filter fun t => citer t n % 2 = 1).image (fun t => citer t n)
private theorem odds_step (p n : ℕ) : odds (p+1) n = if n%2=0 then odds p (collatz n) else insert n (odds p (collatz n)) := by
  ext x
  have eq (t : ℕ) : citer (t+1) n = citer t (collatz n) := citer_comm t n
  unfold odds
  split <;> simp only [Finset.mem_insert,Finset.mem_image,Finset.mem_filter,Finset.mem_range]
  · constructor
    · rintro ⟨_|t,⟨lt,h⟩,rfl⟩
      · rw [citer] at h; omega
      · exact ⟨t,⟨by omega,eq t ▸ h⟩,(eq t).symm⟩
    · rintro ⟨t,⟨lt,h⟩,rfl⟩
      exact ⟨t+1,⟨by omega,by rw [eq,h]⟩,eq t⟩
  · constructor
    · rintro ⟨_|t,⟨lt,h⟩,rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨t,⟨by omega,eq t ▸ h⟩,(eq t).symm⟩
    · rintro (rfl|⟨t,⟨lt,h⟩,rfl⟩)
      · exact ⟨0,⟨by omega,by rw [citer]; omega⟩,rfl⟩
      · exact ⟨t+1,⟨by omega,by rw [eq,h]⟩,eq t⟩

private theorem account (p n : ℕ) (inj : ∀ i j, i < j → j < p → citer i n ≠ citer j n) :
    (odds p n).card = countOdd p n ∧
    (2^countEven p n*citer p n)^6 * (∏ x ∈ odds p n, (3*x)^6) =
    (3^countOdd p n*n)^6 * (∏ x ∈ odds p n, (3*x+1)^6) := by
  induction p generalizing n with
  | zero => simp [odds,citer,countEven,countOdd]
  | succ p ih =>
    have eq (t : ℕ) : citer (t+1) n = citer t (collatz n) := citer_comm t n
    obtain ⟨card,h⟩ := ih (collatz n) (fun i j lt hi => by
      rw [← eq,← eq]; exact inj _ _ (by omega) (by omega))
    rw [odds_step,countEven,countOdd,eq]
    by_cases e : n%2=0
    · simp only [e,ite_true,zero_add,card,pow_add,pow_one,true_and]
      have hn : 2*collatz n = n := by rw [collatz_even e]; omega
      calc
        _ = 2^6*((2^countEven p (collatz n)*citer p (collatz n))^6 * (∏ x ∈ odds p (collatz n), (3*x)^6)) := by ring
        _ = _ := by rw [h,← mul_assoc,← mul_pow,show 2*(3^countOdd p (collatz n)*collatz n) = 3^countOdd p (collatz n)*n by rw [Nat.mul_left_comm,hn]]
    · have out : n ∉ odds p (collatz n) := by
        intro mem
        obtain ⟨t,m,z⟩ := Finset.mem_image.mp mem
        have lt := Finset.mem_range.mp (Finset.mem_filter.mp m).1
        exact inj 0 (t+1) (by omega) (by omega) ((eq t).trans z).symm
      simp only [e,ite_false,zero_add,Finset.card_insert_of_notMem out,card,Finset.prod_insert out,pow_add,pow_one]
      refine ⟨by omega,?_⟩
      have hn := collatz_odd (by omega : n%2=1)
      calc
        _ = (3*n)^6*((2^countEven p (collatz n)*citer p (collatz n))^6 * (∏ x ∈ odds p (collatz n), (3*x)^6)) := by ring
        _ = _ := by rw [h,hn]; ring


/-- 按二倍区间分块。最后一块不设上限。 -/
private def budget (S : Finset ℕ) (L : ℕ) : ℕ → ℕ × ℕ
  | 0 => (L-1+2*S.card,L-1)
  | k+1 =>
    let b := budget (S.filter fun x => ¬ x < 2*L) (2*L) k
    ((L-1+2*(S.filter fun x => x < 2*L).card)*b.1,(L-1)*b.2)

private theorem budget_ok (S : Finset ℕ) (L k : ℕ) (pos : 1 < L)
    (good : ∀ x ∈ S, L ≤ x ∧ x%2=1) :
    (budget S L k).2 * (∏ x ∈ S, (3*x+1)^6) ≤ (budget S L k).1 * (∏ x ∈ S, (3*x)^6) := by
  induction k generalizing S L with
  | zero => exact odd_height_product_bound S L pos good
  | succ k ih =>
    have lo := odd_height_product_bound (S.filter fun x => x < 2*L) L pos (fun x h => good x (Finset.mem_filter.mp h).1)
    have hi := ih (S.filter fun x => ¬ x < 2*L) (2*L) (by omega) (fun x h => by
      obtain ⟨m,hx⟩ := Finset.mem_filter.mp h
      exact ⟨by omega,(good x m).2⟩)
    rw [budget,← Finset.prod_filter_mul_prod_filter_not (s:=S) (p:=fun x => x < 2*L) (f:=fun x => (3*x+1)^6),
      ← Finset.prod_filter_mul_prod_filter_not (s:=S) (p:=fun x => x < 2*L) (f:=fun x => (3*x)^6)]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul lo hi

def band (p n L k : ℕ) := budget (odds p n) L k

theorem band_error (k : ℕ) {p n L : ℕ} (pos : 1 < L)
    (floor : ∀ i < p, L ≤ citer i n)
    (inj : ∀ i j, i < j → j < p → citer i n ≠ citer j n) :
    (band p n L k).2*(2^countEven p n*citer p n)^6 ≤ (band p n L k).1*(3^countOdd p n*n)^6 := by
  unfold band
  have good : ∀ x ∈ odds p n, L ≤ x ∧ x%2=1 := by
    intro x mem
    obtain ⟨t,m,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨lt,e⟩ := Finset.mem_filter.mp m
    exact ⟨floor _ (Finset.mem_range.mp lt),e⟩
  have nz : 0 < ∏ x ∈ odds p n, (3*x)^6 := by
    apply Finset.prod_pos
    intro x mem
    have : 0 < x := by have := (good x mem).1; omega
    positivity
  obtain ⟨_,eq⟩ := account p n inj
  have h := budget_ok (odds p n) L k pos good
  apply Nat.le_of_mul_le_mul_right _ nz
  rw [mul_assoc,eq]
  simpa only [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul_left ((3^countOdd p n*n)^6) h
#print axioms band_error

/-- 任意无重复前缀的误差，按奇数步数的六次根增长。终点可以等于起点。 -/
theorem distinct_error {p n L : ℕ} (pos : 1 < L)
    (floor : ∀ i < p, L ≤ citer i n)
    (inj : ∀ i j, i < j → j < p → citer i n ≠ citer j n) :
    (L-1)*(2^countEven p n*citer p n)^6 ≤ (L-1+2*countOdd p n)*(3^countOdd p n*n)^6 := by
  have h := band_error 0 pos floor inj
  simpa only [band,budget,(account p n inj).1] using h
#print axioms distinct_error

/-- 第一次回到 n 之前允许任意上升；只要消去因子大到超过预算就必定下降。 -/
theorem band_descent (k : ℕ) {p n L : ℕ} (pos : 1 < L) (hn : 0 < n)
    (floor : ∀ i < p, L ≤ citer i n)
    (inj : ∀ i j, i < j → j < p → citer i n ≠ citer j n)
    (margin : (band p n L k).1*(3^countOdd p n)^6 < (band p n L k).2*(2^countEven p n)^6) :
    citer p n < n := by
  have h := band_error k pos floor inj
  rw [mul_pow,mul_pow,← mul_assoc,← mul_assoc] at h
  by_contra! le
  exact (Nat.not_lt_of_ge h) (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right margin (by positivity : 0 < n^6))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 6)))
#print axioms band_descent

/-- 第一次回到 n 之前允许任意上升；只要消去因子大到超过预算就必定下降。 -/
theorem descent_certificate {p n L : ℕ} (pos : 1 < L) (hn : 0 < n)
    (floor : ∀ i < p, L ≤ citer i n)
    (inj : ∀ i j, i < j → j < p → citer i n ≠ citer j n)
    (margin : (L-1+2*countOdd p n)*(3^countOdd p n)^6 < (L-1)*(2^countEven p n)^6) :
    citer p n < n := by
  apply band_descent 0 pos hn floor inj
  simpa only [band,budget,(account p n inj).1] using margin
#print axioms descent_certificate

/-- 不能把充分条件倒过来。两个起点有同样的奇偶步数，第一次下降时均未过线。 -/
theorem margin_not_necessary : ∀ n ∈ [47,63],
    (∀ t < 88, n ≤ citer t n) ∧ citer 88 n < n ∧
    countOdd 88 n = 34 ∧ countEven 88 n = 54 ∧
    (n-1)*((2:ℕ)^54)^6 ≤ (n-1+2*34)*(3^34)^6 := by decide +kernel
#print axioms margin_not_necessary

/-- 按二倍区间切分六次后，两例在原来的首降点都通过。 -/
theorem band_examples : ∀ n ∈ [47,63],
    (band 88 n n 6).1 * (3^34)^6 < (band 88 n n 6).2 * (2^54)^6 := by decide +kernel
#print axioms band_examples

/-- 若轨道一直不低于起点且不重复，偶步相对奇步的超额至多为对数级。 -/
theorem no_drop_log {p n : ℕ} (big : 1 < n) (floor : ∀ t, n ≤ citer t n)
    (inj : Function.Injective fun i => citer i n) :
    6*((countEven p n:ℝ)*Real.log 2 - (countOdd p n:ℝ)*Real.log 3) ≤
      Real.log (1 + 2*(countOdd p n:ℝ)/(n-1:ℝ)) := by
  have h := distinct_error (p:=p) big (fun i _ => floor i) (fun i j lt _ e => lt.ne (inj e))
  have cmp : (n-1)*(2^countEven p n)^6 ≤ (n-1+2*countOdd p n)*(3^countOdd p n)^6 := by
    rw [mul_pow,mul_pow,← mul_assoc,← mul_assoc] at h
    exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (floor p) 6)).trans h) (by positivity)
  have bn : (1:ℝ) < n := by exact_mod_cast big
  have r : ((n:ℝ)-1)*((2:ℝ)^countEven p n)^6 ≤ (n-1+2*(countOdd p n:ℝ))*((3:ℝ)^countOdd p n)^6 := by
    rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub big.le]
    exact_mod_cast cmp
  have d : 0 < (n:ℝ)-1 := by linarith
  have v := Real.log_le_log (by positivity) r
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow] at v
  rw [show (1:ℝ)+2*(countOdd p n:ℝ)/(n-1:ℝ) = (n-1+2*(countOdd p n:ℝ))/(n-1:ℝ) by rw [add_div,div_self d.ne'], Real.log_div (by positivity) d.ne']
  norm_num at v
  linarith only [v]
#print axioms no_drop_log


/-- 非重复且不经过 1 的轨道必须在每个足够长的窗口内出现高倍率前缀。 -/
theorem gap_in_window {n : ℕ} (high : ∀ i, 2 ≤ citer i n)
    (inj : Function.Injective fun i => citer i n) (a B : ℕ) :
    ∃ p, a ≤ p ∧ p ≤ a+B ∧
      B^6 * (2^countEven p n)^6 ≤ (1+2*(a+B))*(3^countOdd p n*n)^6 := by
  have hit : ∃ i ≤ B, B ≤ citer (a+i) n := by
    by_contra! low
    have v := Finset.card_le_card_of_injOn (s:=Finset.range (B+1)) (t:=Finset.range B)
      (fun i => citer (a+i) n) (fun i hi => Finset.mem_range.mpr (low i (by simpa using hi)))
      (fun i _ j _ eq => Nat.add_left_cancel (inj eq))
    simp at v
  obtain ⟨i,le,h⟩ := hit
  refine ⟨a+i,by omega,by omega,?_⟩
  have v := distinct_error (p:=a+i) (L:=2) (by decide) (fun t _ => high t)
    (fun u w lt _ e => lt.ne (inj e))
  rw [show 2-1=1 by decide,one_mul,mul_comm (2^_),mul_pow] at v
  have sum := count_add n (a+i)
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 6)).trans
    (v.trans (Nat.mul_le_mul_right _ (by omega)))
#print axioms gap_in_window

/-- 每个二倍窗口内，净倍率的六次方至少达到 B^5/(5 n^6)。 -/
theorem dyadic_drift {n B : ℕ} (high : ∀ i, 2 ≤ citer i n)
    (inj : Function.Injective fun i => citer i n) (pos : 0 < B) :
    ∃ p, B ≤ p ∧ p ≤ 2*B ∧ B^5*(2^countEven p n)^6 ≤ 5*(3^countOdd p n*n)^6 := by
  obtain ⟨p,lo,hi,h⟩ := gap_in_window high inj B B
  refine ⟨p,lo,by omega,?_⟩
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← mul_assoc,← pow_succ',← mul_assoc]
  exact h.trans (Nat.mul_le_mul_right _ (by omega))

/-- 如果任意晚仍有一个整段二倍窗口净倍率有共同上界，则轨道必然重复。 -/
theorem repeat_of_quiet_windows {n : ℕ} (high : ∀ i, 2 ≤ citer i n) (C : ℕ)
    (quiet : ∀ N : ℕ, ∃ B ≥ N, ∀ p, B ≤ p → p ≤ 2*B → 3^countOdd p n ≤ C*2^countEven p n) :
    ¬ Function.Injective (fun i => citer i n) := by
  intro inj
  obtain ⟨B,big,flat⟩ := quiet (5*(C*n)^6+1)
  obtain ⟨p,lo,hi,h⟩ := dyadic_drift high inj (by omega : 0 < B)
  have v := Nat.mul_le_mul_right n (flat p lo hi)
  rw [mul_right_comm] at v
  have w := h.trans (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left v 6))
  rw [mul_pow,← mul_assoc] at w
  have e := Nat.le_of_mul_le_mul_right w (by positivity)
  have g : B^1 ≤ B^5 := Nat.pow_le_pow_right (by omega) (by decide)
  rw [pow_one] at g
  omega
#print axioms dyadic_drift
#print axioms repeat_of_quiet_windows

/-- 反方向不需要误差估计，直接使用已有的仿射恒等式。 -/
theorem quiet_of_bounded {n C : ℕ} (pos : 0 < n) (bound : ∀ t, citer t n ≤ C) :
    ∀ p, 3^countOdd p n ≤ C*2^countEven p n := by
  intro p
  have lower : 3^countOdd p n*n ≤ 2^countEven p n*citer p n := by
    rw [CollatzC.iterate_cOf n p]; omega
  rw [mul_comm C]
  exact (Nat.le_mul_of_pos_right _ pos).trans (lower.trans (Nat.mul_le_mul_left _ (bound p)))
#print axioms quiet_of_bounded

private theorem high_of_inj {n : ℕ} (inj : Function.Injective fun i => citer i n) :
    ∀ i, 2 ≤ citer i n := by
  intro i
  by_contra! lt
  have small : citer i n = 0 ∨ citer i n = 1 := by omega
  have e : citer (i+3) n = citer i n := by
    rw [citer,citer,citer]
    rcases small with z|z <;> rw [z] <;> decide
  exact (by omega : i+3 ≠ i) (inj e)

theorem bounded_of_repeat {n : ℕ} (dup : ¬ Function.Injective fun i => citer i n) :
    ∃ C, ∀ t, citer t n ≤ C := by
  unfold Function.Injective at dup
  push Not at dup
  obtain ⟨i,j,eq,ne⟩ := dup
  suffices aux : ∀ a b : ℕ, a < b → citer a n = citer b n → ∃ D, ∀ t, citer t n ≤ D by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact aux _ _ lt eq
    · exact aux _ _ gt eq.symm
  intro a b lt same
  have shift (t : ℕ) : citer (a+t) n = citer (b+t) n := by
    induction t with
    | zero => exact same
    | succ t ih => rw [← Nat.add_assoc,← Nat.add_assoc,citer,citer,ih]
  refine ⟨(Finset.range b).sup (fun t => citer t n),?_⟩
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases small : t < b
    · exact Finset.le_sup (f:=fun t => citer t n) (Finset.mem_range.mpr small)
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (by omega : b ≤ t)
    rw [← shift]
    exact ih _ (by omega)

/-- 在正轨道上，任意晚的平静窗口与有界性等价。 -/
theorem bounded_iff_quiet {n : ℕ} (pos : 0 < n) :
    (∃ C, ∀ t, citer t n ≤ C) ↔
    ∃ C : ℕ, ∀ N : ℕ, ∃ B ≥ N, ∀ p, B ≤ p → p ≤ 2*B → 3^countOdd p n ≤ C*2^countEven p n := by
  constructor
  · rintro ⟨C,h⟩
    exact ⟨C,fun N => ⟨N,le_rfl,fun p _ _ => quiet_of_bounded pos h p⟩⟩
  rintro ⟨C,h⟩
  exact bounded_of_repeat (fun inj => repeat_of_quiet_windows (high_of_inj inj) C h inj)
#print axioms bounded_iff_quiet

/-- 统计从时间 0 到 T 的低倍率前缀，不要求连续。 -/
def visits (n C T : ℕ) := (Finset.range (T+1)).filter fun p =>
  3^countOdd p n ≤ C*2^countEven p n

theorem sparse_prefix {n : ℕ} (C T : ℕ) (high : ∀ i ≤ T, 2 ≤ citer i n)
    (inj : ∀ i ≤ T, ∀ j ≤ T, citer i n = citer j n → i = j) :
    (visits n C T).card^6 ≤ (1+2*T)*(C*n)^6 := by
  let S := visits n C T
  by_cases empty : S = ∅
  · change S.card^6 ≤ _; simp [empty]
  have idx {i : ℕ} (m : i ∈ S) : i ≤ T := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp m).1)
  have large : ∃ i ∈ S, S.card ≤ citer i n := by
    by_contra! small
    have v := Finset.card_le_card_of_injOn (s:=S) (t:=Finset.range (S.card-1))
      (fun i => citer i n - 1) (fun i hi => Finset.mem_range.mpr (by dsimp only; have := high i (idx hi); have := small i hi; omega))
      (fun i hi j hj eq => inj i (idx hi) j (idx hj) (by dsimp only at eq; have := high i (idx hi); have := high j (idx hj); omega))
    rw [Finset.card_range] at v
    have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
    omega
  obtain ⟨i,m,ge⟩ := large
  obtain ⟨lt,low⟩ := Finset.mem_filter.mp m
  have it := Finset.mem_range.mp lt
  have b := distinct_error (p:=i) (L:=2) (by decide) (fun t l => high t (by omega))
    (fun u w l _ e => l.ne (inj u (by omega) w (by omega) e))
  rw [show 2-1=1 by decide,one_mul,mul_comm (2^_),mul_pow] at b
  have sum := count_add n i
  have v := Nat.mul_le_mul_right n low
  rw [mul_right_comm] at v
  have w := b.trans (Nat.mul_le_mul (by omega : 1+2*countOdd i n ≤ 1+2*T) (Nat.pow_le_pow_left v 6))
  rw [mul_pow,← mul_assoc] at w
  exact (Nat.pow_le_pow_left ge 6).trans (Nat.le_of_mul_le_mul_right w (by positivity))
#print axioms sparse_prefix

/-- 超过门槛时，样本内已发生重复或已触及 0、1。 -/
theorem visits_limit {n C T : ℕ} (hit : (1+2*T)*(C*n)^6 < (visits n C T).card^6) :
    (∃ t ≤ T, citer t n ≤ 1) ∨ ∃ i j, i < j ∧ j ≤ T ∧ citer i n = citer j n := by
  by_contra! h
  apply hit.not_ge
  apply sparse_prefix C T (fun i le => h.1 i le)
  intro i li j lj eq
  rcases lt_trichotomy i j with lt|e|gt
  · exact False.elim (h.2 i j lt lj eq)
  · exact e
  · exact False.elim (h.2 j i gt li eq.symm)
#print axioms visits_limit

theorem sparse {n : ℕ} (high : ∀ i, 2 ≤ citer i n)
    (inj : Function.Injective fun i => citer i n) (C T : ℕ) :
    (visits n C T).card^6 ≤ (1+2*T)*(C*n)^6 := by
  exact sparse_prefix C T (fun i _ => high i) (fun _ _ _ _ e => inj e)
#print axioms sparse

/-- 只要一个有限样本中的低倍率次数超过显式阈值，就能证明整个未来有界。 -/
theorem bounded_iff_visits {n : ℕ} (pos : 0 < n) :
    (∃ C, ∀ t, citer t n ≤ C) ↔
    ∃ C T : ℕ, (1+2*T)*(C*n)^6 < (visits n C T).card^6 := by
  constructor
  · rintro ⟨C,h⟩
    let T := 3*(C*n)^6+1
    refine ⟨C,T,?_⟩
    have all : visits n C T = Finset.range (T+1) :=
      Finset.filter_true_of_mem (fun i _ => quiet_of_bounded pos h i)
    rw [all,Finset.card_range]
    have v := Nat.pow_le_pow_right (by omega : 0 < T+1) (by decide : 2 ≤ 6)
    have u : 3*(C*n)^6 < T := by unfold T; omega
    nlinarith only [v,u,Nat.mul_lt_mul_of_pos_left u (by omega : 0 < T)]
  · rintro ⟨C,T,h⟩
    exact bounded_of_repeat (fun inj => h.not_ge (sparse (high_of_inj inj) inj C T))
#print axioms bounded_iff_visits

end PeriodBridge

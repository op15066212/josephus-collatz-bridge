import ChainReadingCollatz
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

namespace ChainReading

open Accelerated Filter Topology

/-- Logarithmic contribution of the additive +1 in one accelerated step. -/
noncomputable def forwardLogCorrection (y : ℕ) : ℝ :=
  if y % 2 = 0 then 0 else Real.log (1 + (3 * (y : ℝ))⁻¹)

private theorem forward_log_step {y : ℕ} (hy : 0 < y) :
    Real.log (Tc y : ℝ) =
      Real.log (y : ℝ) + (if y % 2 = 0 then 0 else Real.log 3) - Real.log 2 +
      forwardLogCorrection y := by
  have h : 0 < (y : ℝ) := by exact_mod_cast hy
  unfold Tc forwardLogCorrection
  split_ifs with e
  · have eq : 2 * (y / 2) = y := by have z := Nat.div_add_mod y 2; omega
    have cast : ((y / 2 : ℕ) : ℝ) = (y : ℝ) / 2 := by
      apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).2
      rw [mul_comm]
      exact_mod_cast eq
    rw [cast,Real.log_div h.ne' (by norm_num)]
    ring
  · have ez : (3 * y + 1) % 2 = 0 := by omega
    have eq : 2 * ((3*y+1)/2) = 3*y+1 := by have z := Nat.div_add_mod (3*y+1) 2; omega
    have cast : (((3*y+1) / 2 : ℕ) : ℝ) = (3*(y : ℝ)+1) / 2 := by
      apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).2
      rw [mul_comm]
      exact_mod_cast eq
    have fact : 3*(y : ℝ)+1 = (3*(y : ℝ)) * (1+(3*(y : ℝ))⁻¹) := by
      field_simp
    rw [cast, Real.log_div (by positivity) (by norm_num),fact,
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) h.ne']
    ring

/-- Exact additive log ledger, with an explicit correction (one term per step). -/
theorem forward_log_growth_identity {x : ℕ} (hx : 0 < x) (K : ℕ) :
    Real.log (TcIter K x : ℝ) - Real.log (x : ℝ) =
      (oddCount K x : ℝ) * Real.log 3 - (K : ℝ) * Real.log 2 +
      ∑ i ∈ Finset.range K, forwardLogCorrection (TcIter i x) := by
  induction K with
  | zero => simp [TcIter, oddCount]
  | succ k ih =>
    have hp : 0 < TcIter k x := by
      rw [TcIter_eq_citer]
      exact CycleMinimal.citer_pos x hx _
    rw [TcIter_succ,forward_log_step hp,oddCount_succ,Finset.sum_range_succ,
      Nat.cast_add,Nat.cast_succ]
    split_ifs <;> norm_num <;> linarith

private theorem forward_log_correction_bounds {y : ℕ} :
    0 ≤ forwardLogCorrection y ∧ forwardLogCorrection y ≤ (3 * (y : ℝ))⁻¹ := by
  unfold forwardLogCorrection
  split_ifs
  · exact ⟨le_rfl, by positivity⟩
  · constructor
    · apply Real.log_nonneg
      have h : 0 ≤ (3 * (y : ℝ))⁻¹ := by positivity
      linarith
    · simpa using Real.log_le_sub_one_of_pos (show 0 < 1 + (3 * (y : ℝ))⁻¹ by positivity)

private theorem forward_log_correction_average_zero {x : ℕ}
    (escape : ∀ B, ∃ N, ∀ n ≥ N, B ≤ TcIter n x) :
    Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹ * ∑ i ∈ Finset.range K,
        forwardLogCorrection (TcIter i x)) atTop (𝓝 0) := by
  have h : Tendsto (fun n ↦ (TcIter n x : ℝ)) atTop atTop := by
    refine Filter.tendsto_atTop.mpr (fun B ↦ ?_)
    obtain ⟨M,hM⟩ := exists_nat_ge B
    obtain ⟨N,hN⟩ := escape M
    exact Filter.eventually_atTop.2 ⟨N,fun n hn ↦ hM.trans (by exact_mod_cast hN n hn)⟩
  have inv : Tendsto (fun n ↦ (3 * (TcIter n x : ℝ))⁻¹) atTop (𝓝 0) := by
    have aux := h.inv_tendsto_atTop.const_mul (3:ℝ)⁻¹
    simpa only [mul_inv_rev, mul_comm, mul_zero, zero_mul, Pi.inv_apply] using aux
  have corr : Tendsto (fun n ↦ forwardLogCorrection (TcIter n x)) atTop (𝓝 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ forward_log_correction_bounds.1)
      (Filter.Eventually.of_forall fun _ ↦ forward_log_correction_bounds.2) inv
  exact corr.cesaro

/-- On an escaping orbit, normalized log growth and the odd-step law
differ by a term tending to zero. No convergence of odd density is assumed. -/
theorem forward_escape_log_growth_asymptotic {x : ℕ} (hx : 0 < x)
    (escape : ∀ B, ∃ N, ∀ n ≥ N, B ≤ TcIter n x) :
    Tendsto (fun K : ℕ ↦
      Real.log (TcIter K x : ℝ) / (K : ℝ) -
        ((oddCount K x : ℝ) / (K : ℝ) * Real.log 3 - Real.log 2)) atTop (𝓝 0) := by
  have c := forward_log_correction_average_zero escape
  have z := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.const_mul (Real.log (x : ℝ))
  have h := z.add c
  rw [mul_zero,zero_add] at h
  apply h.congr'
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with k hk
  have ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have led := forward_log_growth_identity hx k
  dsimp
  field_simp
  linarith

/-- An escaping orbit grows subexponentially (in normalized log height)
exactly when its odd density converges to the critical value. -/
theorem forward_escape_subexponential_iff_critical {x : ℕ} (hx : 0 < x)
    (escape : ∀ B, ∃ N, ∀ n ≥ N, B ≤ TcIter n x) :
    Tendsto (fun K : ℕ ↦ Real.log (TcIter K x : ℝ) / (K : ℝ)) atTop (𝓝 0) ↔
    Tendsto (fun K : ℕ ↦ (oddCount K x : ℝ) / (K : ℝ)) atTop
      (𝓝 (Real.log 2 / Real.log 3)) := by
  let a : ℕ → ℝ := fun K ↦ Real.log (TcIter K x : ℝ) / (K : ℝ)
  let b : ℕ → ℝ := fun K ↦ (oddCount K x : ℝ) / (K : ℝ)
  have ne : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have error : Tendsto (fun K ↦ a K - (b K * Real.log 3 - Real.log 2)) atTop (𝓝 0) :=
    forward_escape_log_growth_asymptotic hx escape
  change Tendsto a atTop (𝓝 0) ↔ Tendsto b atTop (𝓝 _)
  constructor
  · intro subexp
    have h := ((subexp.sub error).add_const (Real.log 2)).div_const (Real.log 3)
    simp only [sub_self,zero_add] at h
    apply h.congr'
    exact Filter.Eventually.of_forall (fun k ↦ by dsimp; field_simp; ring)
  · intro critical
    have h := error.add ((critical.mul_const (Real.log 3)).sub_const (Real.log 2))
    simp only [div_mul_cancel₀ _ ne,sub_self,add_zero] at h
    apply h.congr'
    exact Filter.Eventually.of_forall (fun k ↦ by dsimp; ring)

/-- Express the same subexponential criterion using only the ratio of
the original-seat clock to the number of accelerated rounds. -/
theorem forward_escape_subexponential_iff_seat_clock {x : ℕ} (hx : 0 < x)
    (escape : ∀ B, ∃ N, ∀ n ≥ N, B ≤ TcIter n x) :
    Tendsto (fun K : ℕ ↦ Real.log (TcIter K x : ℝ) / (K : ℝ)) atTop (𝓝 0) ↔
    Tendsto (fun K : ℕ ↦ (adaptiveRawOrderClock x K : ℝ) / (K : ℝ)) atTop
      (𝓝 (1 + Real.log 2 / Real.log 3)) := by
  rw [forward_escape_subexponential_iff_critical hx escape]
  have eq : (fun K : ℕ ↦ 1 + (oddCount K x : ℝ) / (K : ℝ)) =ᶠ[atTop]
      (fun K : ℕ ↦ (adaptiveRawOrderClock x K : ℝ) / (K : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with k hk
    have ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    simp only [adaptiveRawOrderClock_eq,Nat.cast_add,add_div,div_self ne]
  constructor
  · intro h
    exact (tendsto_const_nhds.add h).congr' eq
  · intro h
    have v := (h.congr' eq.symm).sub_const 1
    simpa only [add_sub_cancel_left] using v

/-- Critical odd density is itself an escape certificate. This is a
conditional criterion, not a construction of an escaping positive orbit. -/
theorem forward_escape_of_critical_odd_density {x : ℕ} (hx : 0 < x)
    (lim : Tendsto (fun K : ℕ ↦ (oddCount K x : ℝ) / (K : ℝ)) atTop
      (𝓝 (Real.log 2 / Real.log 3))) :
    ∀ B, ∃ N, ∀ n ≥ N, B ≤ TcIter n x := by
  apply (forward_escape_iff_all_subcritical_ratios hx).2
  intro p d gap
  have dp : 0 < d := by
    by_contra! zero
    have h : d = 0 := by omega
    simp [h] at gap
  have pwr : (3:ℝ)^p < (2:ℝ)^d := by exact_mod_cast gap
  have logs := Real.log_lt_log (by positivity) pwr
  simp only [Real.log_pow] at logs
  have below : (p : ℝ) / (d : ℝ) < Real.log 2 / Real.log 3 :=
    (div_lt_div_iff₀ (by exact_mod_cast dp) (Real.log_pos (by norm_num))).2 (by simpa only [mul_comm (Real.log 2)] using logs)
  obtain ⟨N,hi⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 lim).1 _ below)
  refine ⟨max 1 N,fun K hk ↦ ?_⟩
  have kp : 0 < K := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left ..).trans hk)
  have h := (div_lt_div_iff₀ (by exact_mod_cast dp : (0:ℝ) < d)
    (by exact_mod_cast kp : (0:ℝ) < K)).1 (hi K ((le_max_right ..).trans hk))
  rw [Nat.mul_comm d]
  exact_mod_cast h

/-- A clock with the critical rate exactly characterizes escape with
subexponential height growth. No escape hypothesis is needed on the clock side. -/
theorem forward_critical_seat_clock_iff_subexponential_escape {x : ℕ} (hx : 0 < x) :
    Tendsto (fun K : ℕ ↦ (adaptiveRawOrderClock x K : ℝ) / (K : ℝ)) atTop
      (𝓝 (1 + Real.log 2 / Real.log 3)) ↔
    (∀ B, ∃ N, ∀ n ≥ N, B ≤ TcIter n x) ∧
      Tendsto (fun K : ℕ ↦ Real.log (TcIter K x : ℝ) / (K : ℝ)) atTop (𝓝 0) := by
  constructor
  · intro clock
    have h := clock.sub_const 1
    have lim : Tendsto (fun K : ℕ ↦ (oddCount K x : ℝ) / (K : ℝ)) atTop
        (𝓝 (Real.log 2 / Real.log 3)) := by
      rw [add_sub_cancel_left] at h
      apply h.congr'
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with k hk
      have ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      simp only [adaptiveRawOrderClock_eq,Nat.cast_add,add_div,div_self ne,add_sub_cancel_left]
    have escape := forward_escape_of_critical_odd_density hx lim
    exact ⟨escape,(forward_escape_subexponential_iff_seat_clock hx escape).2 clock⟩
  · rintro ⟨escape,growth⟩
    exact (forward_escape_subexponential_iff_seat_clock hx escape).1 growth

end ChainReading

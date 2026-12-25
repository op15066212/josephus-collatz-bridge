import CircleScreenedMillion
import Mathlib.Tactic.Linarith

namespace JosephusCircleRecovery.CircleCycleNormalization

/-- Consecutive shortcut-odd states cannot both lie just above the common
floor. At one halving the successor is large; at two or more the source
must already be large. -/
theorem adjacent_odd_above_one_floor {L M n m k : Nat}
    (nl : L ≤ n) (ml : L ≤ m) (lower : 3 * M ≤ 4 * L)
    (upper : 2 * M ≤ 3 * L + 1) (positive : 0 < k)
    (step : 2 ^ k * m = 3 * n + 1) : M ≤ n ∨ M ≤ m := by
  by_cases h : k = 1
  · right
    simp [h] at step
    omega
  · left
    have hp : (4 : Nat) ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : 2 ≤ k)
    have hg := Nat.mul_le_mul hp ml
    omega

private theorem odd_gain_at_floor {L n : Nat} (h : L ≤ n) :
    (3 * n + 1) * L ≤ (3 * L + 1) * n := by nlinarith only [h]

/-- Upper bound for the product of two consecutive odd gains. This is an
integer comparison, with neither logarithms nor floating-point rounding. -/
theorem adjacent_odd_product_bound {L M n m k : Nat}
    (nl : L ≤ n) (ml : L ≤ m) (lower : 3*M ≤ 4*L)
    (upper : 2*M ≤ 3*L+1) (positive : 0 < k)
    (step : 2^k*m = 3*n+1) :
    (3*n+1)*(3*m+1)*(L*M) ≤ (3*L+1)*(3*M+1)*(n*m) := by
  rcases adjacent_odd_above_one_floor nl ml lower upper positive step with a | b
  · calc
      _ = ((3*n+1)*M)*((3*m+1)*L) := by ring
      _ ≤ ((3*M+1)*n)*((3*L+1)*m) :=
        Nat.mul_le_mul (odd_gain_at_floor a) (odd_gain_at_floor ml)
      _ = _ := by ring
  · calc
      _ = ((3*n+1)*L)*((3*m+1)*M) := by ring
      _ ≤ ((3*L+1)*n)*((3*M+1)*m) :=
        Nat.mul_le_mul (odd_gain_at_floor nl) (odd_gain_at_floor b)
      _ = _ := by ring

open scoped BigOperators

private theorem prod_shift (g : Nat → Nat) (q : Nat) (h : g q = g 0)
    (pos : 0 < g 0) :
    (∏ i ∈ Finset.range q, g (i+1)) = (∏ i ∈ Finset.range q, g i) := by
  have a := Finset.prod_range_succ g q
  have b := Finset.prod_range_succ' g q
  rw [h] at a
  apply Nat.eq_of_mul_eq_mul_left pos
  simpa only [Nat.mul_comm (g 0)] using b.symm.trans a

/-- Multiply the paired gain bound around a cyclic list of odd states.
The square lets each adjacent pair be used, including the wraparound pair,
without assuming even word length. -/
theorem paired_cycle_gain {L M q : Nat} (n k : Nat → Nat)
    (lpos : 0 < L) (qpos : 0 < q) (floor : ∀ i ≤ q, L ≤ n i)
    (lower : 3*M ≤ 4*L) (upper : 2*M ≤ 3*L+1)
    (positive : ∀ i ≤ q, 0 < k i)
    (step : ∀ i ≤ q, 2^k i * n (i+1) = 3*n i+1)
    (ends : n q = n 0) :
    2^(2*(∑ i ∈ Finset.range q, k i)) * (L*M)^q ≤ ((3*L+1)*(3*M+1))^q := by
  let N := ∏ i ∈ Finset.range q, n i
  let G := ∏ i ∈ Finset.range q, (3*n i+1)
  let K := ∑ i ∈ Finset.range q, k i
  have nshift : (∏ i ∈ Finset.range q, n (i+1)) = N :=
    prod_shift n q ends (lpos.trans_le (floor 0 (by omega)))
  have gshift : (∏ i ∈ Finset.range q, (3*n (i+1)+1)) = G :=
    prod_shift (fun i => 3*n i+1) q (by rw [ends]) (by omega)
  have npos : 0 < N := Finset.prod_pos (fun i hi => lpos.trans_le (floor i
    (Nat.le_of_lt (Finset.mem_range.mp hi))))
  have exactG : 2^K * N = G := by
    calc
      _ = (∏ i ∈ Finset.range q, (2:Nat)^k i) * (∏ i ∈ Finset.range q, n (i+1)) := by
        rw [nshift, ← Finset.prod_pow_eq_pow_sum]
      _ = (∏ i ∈ Finset.range q, ((2:Nat)^k i * n (i+1))) := by rw [Finset.prod_mul_distrib]
      _ = G := Finset.prod_congr rfl (fun i hi => step i (Nat.le_of_lt (Finset.mem_range.mp hi)))
  have h := Finset.prod_le_prod (s := Finset.range q) (fun i hi =>
    adjacent_odd_product_bound (floor i (by have := Finset.mem_range.mp hi; omega))
      (floor (i+1) (by have := Finset.mem_range.mp hi; omega)) lower upper
      (positive i (by have := Finset.mem_range.mp hi; omega))
      (step i (by have := Finset.mem_range.mp hi; omega)))
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at h
  change G * _ * _ ≤ _ * (N * _) at h
  rw [nshift, gshift, ← exactG] at h
  change 2^(2*K) * (L*M)^q ≤ _
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos npos npos)
  rw [mul_pow L M, mul_pow (3*L+1) (3*M+1)]
  calc
    _ = (2^K*N)*(2^K*N)*(L^q*M^q) := by rw [two_mul, pow_add]; ring
    _ ≤ _ := h

/-- Farey transfer for a squared gain, with an arbitrary rational bound. -/
theorem squared_growth_farey {X Y q K A B C D : Nat}
    (qpos : 0 < q) (bpos : 0 < B)
    (strict : 3^q < 2^K) (growth : 2^(2*K)*X^q ≤ Y^q)
    (low : 2^A ≤ 3^B) (high : Y^D < 2^(2*C)*X^D)
    (adjacent : B*C = D*A+1) :
    B+D ≤ q ∧ A*q < B*K ∧ D*K < C*q := by
  have lo : A*q < B*K := by
    have chain : (2 : Nat)^(A*q) < 2^(B*K) := by
      calc
        _ = (2^A)^q := pow_mul _ _ _
        _ ≤ ((3 : Nat)^B)^q := Nat.pow_le_pow_left low q
        _ = ((3 : Nat)^q)^B := by simp only [← pow_mul, Nat.mul_comm B q]
        _ < (2^K)^B := Nat.pow_lt_pow_left strict (by omega : B ≠ 0)
        _ = _ := by rw [← pow_mul, Nat.mul_comm K B]
    by_contra! le
    exact (Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) le)) chain
  have hi : D*K < C*q := by
    have h : (2:Nat)^(2*(D*K))*X^(D*q) < 2^(2*(C*q))*X^(D*q) := by
      calc
        _ = (2^(2*K)*X^q)^D := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring
        _ ≤ (Y^q)^D := Nat.pow_le_pow_left growth D
        _ = (Y^D)^q := by rw [← pow_mul, ← pow_mul, Nat.mul_comm q D]
        _ < (2^(2*C)*X^D)^q := Nat.pow_lt_pow_left high (by omega : q ≠ 0)
        _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_assoc]
    have e := Nat.lt_of_mul_lt_mul_right h
    by_contra! le
    exact (Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) (by omega))) e
  have gap : D*(A*q+1)+B ≤ B*(C*q) := by
    calc
      _ ≤ D*(B*K)+B := Nat.add_le_add_right (Nat.mul_le_mul_left D (Nat.succ_le_of_lt lo)) _
      _ = B*(D*K+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left B (Nat.succ_le_of_lt hi)
  rw [show D*(A*q+1)+B = (D*A)*q+(B+D) by ring,
    show B*(C*q) = (D*A)*q+q by rw [← Nat.mul_assoc, adjacent, Nat.add_mul, one_mul]] at gap
  exact ⟨by omega, lo, hi⟩

set_option exponentiation.threshold 110000 in
theorem paired_million_conditional_clock {q K : Nat}
    (pos : 0 < q) (strict : 3^q < 2^K)
    (growth : 2^(2*K)*(1048576*1398101)^q ≤ ((3*1048576+1)*(3*1398101+1))^q) :
    3631 ≤ q ∧ 5755 ≤ K := by
  obtain ⟨big, lo, _⟩ := squared_growth_farey
    (A := 1054) (B := 665) (C := 4701) (D := 2966)
    pos (by decide) strict growth (by decide) (by decide) (by decide)
  exact ⟨big, by omega⟩

end JosephusCircleRecovery.CircleCycleNormalization

namespace JosephusCircleRecovery.CircleCycleNormalization
open Accelerated ChainReading
open scoped BigOperators

theorem shortcut_oddCount_split (a b n : Nat) :
    oddCount (a+b) n = oddCount a n + oddCount b (TcIter a n) := by
  induction b with
  | zero => simp [oddCount]
  | succ b ih =>
    rw [Nat.add_succ, oddCount_succ, oddCount_succ, ih, TcIter_add_bridge, Nat.add_assoc]

/-- A segment beginning at an odd state with no intervening odd state has
one multiplication by three, and one exact division per shortcut step. -/
theorem one_odd_shortcut_segment {n K : Nat} (odd : n%2 = 1) (positive : 0 < K)
    (interior : ∀ i, 0 < i → i < K → TcIter i n % 2 = 0) :
    2^K * TcIter K n = 3*n+1 ∧ oddCount K n = 1 := by
  induction K with
  | zero => omega
  | succ K ih =>
    cases K with
    | zero =>
      constructor
      · change 2 * Tc n = 3*n+1
        unfold Tc
        split <;> omega
      · simp [oddCount, TcIter, show ¬n%2=0 by omega]
    | succ K =>
      have e := interior (K+1) (by omega) (by omega)
      have prev := ih (by omega) (fun i ip il => interior i ip (by omega))
      rw [TcIter_succ, oddCount_succ, ite_eq_left e, Nat.add_zero]
      refine ⟨?_, prev.2⟩
      have step : 2 * Tc (TcIter (K+1) n) = TcIter (K+1) n := by
        unfold Tc
        rw [ite_eq_left e]
        omega
      rw [pow_succ, Nat.mul_assoc, step]
      exact prev.1

/-- Compress a shortcut prefix with odd endpoints into consecutive odd
segments. The sum of the lengths is the real shortcut clock, and each
compressed state retains its occurrence on the original orbit. -/
theorem shortcut_odd_segment_table (K x : Nat) (odd : x%2 = 1)
    (last : TcIter K x %2 = 1) :
    let q := oddCount K x
    ∃ n k : Nat → Nat,
      n 0 = x ∧ n q = TcIter K x ∧
      (∀ i ≤ q, ∃ t ≤ K, n i = TcIter t x) ∧
      (∀ i < q, 0 < k i ∧ 2^k i * n (i+1) = 3*n i+1) ∧
      (∑ i ∈ Finset.range q, k i) = K := by
  induction K using Nat.strongRecOn generalizing x with
  | ind K ih =>
    by_cases zero : K = 0
    · subst K
      refine ⟨fun _ => x, fun _ => 0, rfl, rfl, ?_, ?_, by simp [oddCount]⟩
      · exact fun _ _ => ⟨0, by omega, rfl⟩
      · intro i h
        have : oddCount 0 x = 0 := rfl
        omega
    · let P (j : Nat) := 0 < j ∧ TcIter j x % 2 = 1
      have yes : ∃ j, P j := ⟨K, by omega, last⟩
      let d := Nat.find yes
      have dprop : P d := Nat.find_spec yes
      have dp : 0 < d := dprop.1
      have dK : d ≤ K := Nat.find_min' yes ⟨by omega,last⟩
      have run := one_odd_shortcut_segment odd dp (fun i ip il => by
        have no := Nat.find_min yes il
        change ¬(0 < i ∧ TcIter i x % 2 = 1) at no
        omega)
      have clock : d + (K-d) = K := Nat.add_sub_cancel' dK
      have endeq : TcIter (K-d) (TcIter d x) = TcIter K x := by
        rw [← TcIter_add_bridge, clock]
      have count : oddCount K x = oddCount (K-d) (TcIter d x)+1 := by
        calc
          _ = oddCount (d+(K-d)) x := by rw [clock]
          _ = _ := by rw [shortcut_oddCount_split, run.2, Nat.add_comm]
      obtain ⟨n,k,first,endpoint,trace,step,total⟩ :=
        ih (K-d) (by omega) (TcIter d x) dprop.2 (by rw [endeq]; exact last)
      let nn : Nat → Nat | 0 => x | i+1 => n i
      let kk : Nat → Nat | 0 => d | i+1 => k i
      dsimp only
      rw [count]
      refine ⟨nn, kk, rfl, endpoint.trans endeq, ?_, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => exact ⟨0, by omega, rfl⟩
        | succ i =>
          obtain ⟨t, bound, state⟩ := trace i (by omega)
          refine ⟨d+t, by omega, ?_⟩
          exact state.trans (TcIter_add_bridge d t x).symm
      · intro i hi
        cases i with
        | zero => exact ⟨dp, by change 2^d*n 0 = 3*x+1; rw [first]; exact run.1⟩
        | succ i => exact step i (by omega)
      · rw [Finset.sum_range_succ']
        change (∑ i ∈ Finset.range (oddCount (K-d) (TcIter d x)), k i) + d = K
        rw [total]
        omega

theorem shortcut_has_odd_of_count_positive (K x : Nat)
    (positive : 0 < oddCount K x) : ∃ t < K, TcIter t x % 2 = 1 := by
  induction K with
  | zero => simp [oddCount] at positive
  | succ K ih =>
    by_cases e : TcIter K x % 2 = 0
    · rw [oddCount_succ, ite_eq_left e, Nat.add_zero] at positive
      obtain ⟨t,lt,odd⟩ := ih positive
      exact ⟨t, by omega, odd⟩
    · exact ⟨K, by omega, by omega⟩

theorem shortcut_closed_shift {K x : Nat} (closed : TcIter K x = x) (t : Nat) :
    TcIter K (TcIter t x) = TcIter t x ∧ oddCount K (TcIter t x) = oddCount K x := by
  have state_split := TcIter_add_bridge t K x
  rw [Nat.add_comm t K, TcIter_add_bridge, closed] at state_split
  have count_split := shortcut_oddCount_split t K x
  rw [Nat.add_comm t K, shortcut_oddCount_split, closed] at count_split
  exact ⟨state_split.symm, by omega⟩

end JosephusCircleRecovery.CircleCycleNormalization
namespace JosephusCircleRecovery.CircleCycleNormalization
open CollatzIterate ChainReading Accelerated
open scoped BigOperators

theorem screened_word_growth_paired {L M : Nat} (Lpos : 0 < L)
    (lo : 3*M ≤ 4*L) (hi : 2*M ≤ 3*L+1)
    (screen : ∀ x, 0 < x → (∀ j, x ≤ TcIter j x) → (∀ j, TcIter j x ≠ 1) → L ≤ x)
    {w : List Nat} {x : Nat} (nontrivial : ∃ k ∈ w, k ≠ 1)
    (found : oddWordCycleStart w = some x) :
    0 < w.sum ∧ 3^w.sum < 2^(w.length+w.sum) ∧
      2^(2*(w.length+w.sum))*(L*M)^w.sum ≤ ((3*L+1)*(3*M+1))^w.sum := by
  obtain ⟨positive, strict, _⟩ := screened_word_growth screen nontrivial found
  obtain ⟨ne, pos, even, path⟩ := (oddWordCycleStart_eq_some w x).mp found
  obtain ⟨k, km, kn⟩ := nontrivial
  have x2 : x ≠ 2 := fun eq => kn ((oddWordPath_two_iff_all_one w).mp (eq ▸ path) k km)
  have avoids (t : Nat) : citer t x ≠ 1 := fun hit =>
    x2 (closedOddWord_eq_two_of_hits_one ne even path ⟨t, hit⟩)
  let K := w.length + w.sum
  let q := w.sum
  obtain ⟨closed, exactCount⟩ := word_shortcut_counts path
  change TcIter K x = x at closed
  change oddCount K x = q at exactCount
  have floor (j : Nat) : L ≤ TcIter j x := by
    rw [TcIter_eq_citer]
    exact CircleReduction.screened_floor_along_orbit_avoiding_one screen pos avoids _
  obtain ⟨t, _, odd⟩ := shortcut_has_odd_of_count_positive K x (by rw [exactCount]; exact positive)
  let z := TcIter t x
  have shifted := shortcut_closed_shift closed t
  have zodd : z % 2 = 1 := odd
  have zend : TcIter K z = z := shifted.1
  have zcount : oddCount K z = q := shifted.2.trans exactCount
  have endodd : TcIter K z %2 = 1 := by rw [zend]; exact zodd
  have table := shortcut_odd_segment_table K z zodd endodd
  dsimp only at table
  rw [zcount] at table
  obtain ⟨n,g,n0,nq,trace,steps,total⟩ := table
  have ends : n q = n 0 := (nq.trans zend).trans n0.symm
  let nn i := if i = q+1 then n 1 else n i
  let gg i := if i = q then g 0 else g i
  have nn_eq {i : Nat} (i' : i ≤ q) : nn i = n i := by
    have neq : i ≠ q+1 := by omega
    simp [nn, neq]
  have gg_eq {i : Nat} (i' : i < q) : gg i = g i := by
    simp [gg, Nat.ne_of_lt i']
  have all_steps (i : Nat) (le : i ≤ q) :
      0 < gg i ∧ 2^gg i * nn (i+1) = 3*nn i+1 := by
    rcases Nat.lt_or_eq_of_le le with lt | eq
    · rw [gg_eq lt, nn_eq (by omega : i+1 ≤ q), nn_eq le]
      exact steps i lt
    · subst i
      simpa [gg, nn, show q ≠ q+1 by omega, ends] using steps 0 positive
  have sum : (∑ i ∈ Finset.range q, gg i) = K := by
    rw [← total]
    exact Finset.sum_congr rfl (fun i h => gg_eq (Finset.mem_range.mp h))
  have bounds : ∀ i ≤ q, L ≤ nn i := by
    intro i h
    obtain ⟨j, _, state⟩ := trace i h
    rw [nn_eq h, state, ← TcIter_add_bridge]
    exact floor _
  have growth := paired_cycle_gain nn gg Lpos positive bounds lo hi
    (fun i l => (all_steps i l).1) (fun i l => (all_steps i l).2)
    (by rw [nn_eq le_rfl, nn_eq (by omega : 0 ≤ q), ends])
  rw [sum] at growth
  exact ⟨positive, strict, growth⟩

theorem nontrivial_word_standard_clock_ge_9386 {w : List Nat} {x : Nat}
    (nontrivial : ∃ k ∈ w, k ≠ 1) (found : oddWordCycleStart w = some x) :
    9386 ≤ standardWordClock w := by
  obtain ⟨positive, strict, growth⟩ := screened_word_growth_paired (L := 1048576) (M := 1398101)
    (by decide) (by decide) (by decide)
    (fun _ => forward_minimum_avoiding_one_floor1048576) nontrivial found
  obtain ⟨a,b⟩ := paired_million_conditional_clock positive strict growth
  unfold standardWordClock
  omega

theorem standardCycleClockCheck_clear_before_9386 {B : Nat} (small : B < 9386) :
    standardCycleClockCheck B = false := by
  cases h : standardCycleClockCheck B with
  | false => rfl
  | true =>
    obtain ⟨r, p, odd, big, pos, bound, ret⟩ := (standardCycleClockCheck_iff B).mp h
    obtain ⟨w, x, clk, nontrivial, found⟩ := exact_word_of_nontrivial_return odd big pos ret
    have lower := nontrivial_word_standard_clock_ge_9386 nontrivial found
    unfold standardWordClock at lower
    omega

end JosephusCircleRecovery.CircleCycleNormalization

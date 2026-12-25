import CircleReduction
import CycleWordNormalForm
import CollatzBoundedOrbit
import CycleMinimal

/-! The same cycle obstruction as the finite-circle checker, expressed solely
in canonical folded label words. This changes the form of the universal
obligation; it does not discharge it. -/
namespace JosephusCircleRecovery.CircleCycleNormalization

open CollatzIterate ChainReading ChainReading.CycleWordNormalForm

/-- The normalized exact checker rejects every word with a nontrivial label. -/
def ExcludesNontrivialWords : Prop :=
  ∀ w : List Nat, (∃ k ∈ w, k ≠ 1) → oddWordCycleStart (normalize w) = none

private theorem return_at_tail {x p : Nat} (ret : citer p x = x) (a : Nat) :
    citer p (citer a x) = citer a x := by
  rw [← CollatzLeastCounterexample.citer_add, Nat.add_comm a p,
    CollatzLeastCounterexample.citer_add, ret]

private theorem return_at_mul {x p : Nat} (ret : citer p x = x) (k : Nat) :
    citer (p * k) x = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, CollatzLeastCounterexample.citer_add, ih, ret]

/-- An exact nontrivial word witness forces one finite circle to report a cycle. -/
theorem circle_detects_word {w : List Nat} {x : Nat}
    (nontrivial : ∃ k ∈ w, k ≠ 1) (found : oddWordCycleStart w = some x) :
    ∃ N, circleOddCycleCheck N = true := by
  obtain ⟨nonempty, pos, even, path⟩ := (oddWordCycleStart_eq_some w x).mp found
  obtain ⟨k, hk, hk1⟩ := nontrivial
  have nx : x ≠ 2 := by
    intro eq
    subst x
    exact hk1 ((oddWordPath_two_iff_all_one w).mp path k hk)
  let p := w.length + 2 * w.sum
  have hp : 0 < p := by
    have := List.length_pos_iff.mpr nonempty
    dsimp [p]
    omega
  have ret : citer p x = x := (oddWordPath_standard_counts path).1
  obtain ⟨a, odd⟩ := circleCycle_hits_odd x pos
  let r := citer a x
  have rb : 1 < r := by
    by_contra! small
    have r1 : r = 1 := by change r % 2 = 1 at odd; omega
    exact nx (closedOddWord_eq_two_of_hits_one nonempty even path ⟨a, r1⟩)
  have retR : citer p r = r := return_at_tail ret a
  refine ⟨circleOddSeatSegmentCapacity r p, (circleOddCycleCheck_iff _).mpr
    ⟨r, p, odd, rb, hp, retR, ?_⟩⟩
  intro t ht ot
  have mem : t ∈ Finset.range (p + 1) := Finset.mem_range.mpr (by omega)
  simpa only [circleOddSeatSegmentCapacity, ite_eq_left ot] using
    Finset.le_sup (f := fun i => if citer i r % 2 = 1 then firstSweepSeat 3 (citer i r) else 0) mem


section ExactStandardClock

open Accelerated

/-- The two cyclic predecessors of an orbit minimum are both halvings.
Starting at the second-to-last state therefore exposes a genuine even
shortcut boundary with the full original standard return clock. -/
theorem even_boundary_of_standard_return {n p : Nat} (pos : 0 < n) (hp : 0 < p)
    (ret : citer p n = n) :
    ∃ m t, 0 < m ∧ m % 2 = 1 ∧ t < p ∧ citer t n = 2 * m ∧
      citer p (2 * m) = 2 * m ∧ citer (p - 1) (2 * m) = 4 * m := by
  obtain ⟨m, i, j, ip, jp, im, jpval, minimal, _, _, mp, mo, jEven⟩ :=
    CycleMinimal.minimal_cycle_endpoints n p pos hp ret
  obtain ⟨j', _, j'val, stepJ⟩ := CycleMinimal.pred_value n p i ip hp ret
  have jEq : citer j' n = citer j n := j'val.trans jpval.symm
  rw [jEq, im, collatz_even jEven] at stepJ
  have jVal : citer j n = 2 * m := by omega
  obtain ⟨k, kp, _, stepK⟩ := CycleMinimal.pred_value n p j jp hp ret
  rw [jVal] at stepK
  have minK := minimal _ (CycleMinimal.orbit_mem p n k kp)
  have ke : citer k n % 2 = 0 := by
    by_contra! hn
    have ko : citer k n % 2 = 1 := by omega
    rw [collatz_odd ko] at stepK
    omega
  have kVal : citer k n = 4 * m := by
    rw [collatz_even ke] at stepK
    omega
  refine ⟨m, j, mp, mo, jp, jVal, ?_, ?_⟩
  · rw [← jVal]
    exact CycleMinimal.orbit_fixed n p j ret
  · have starts : citer 1 (citer k n) = 2 * m := stepK
    rw [← starts, ← CollatzLeastCounterexample.citer_add,
      show 1 + (p - 1) = p by omega, CycleMinimal.orbit_fixed n p k ret, kVal]

private theorem edge_interior_odd {x y k : Nat} (h : NextWithOddCount x y k)
    {j : Nat} (jk : j < k) : citer (2 * j + 1) x % 2 = 1 := by
  have count (i : Nat) (ij : i ≤ j) : Accelerated.oddCount i (Tc x) = i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Accelerated.oddCount_succ, ih (by omega), ite_eq_right (by
        have := h.2.2.2.2 i (by omega)
        omega)]
  have odd := h.2.2.2.2 j jk
  rw [TcIter_eq_citer, count j le_rfl, Tc_eq_collatz_of_even h.2.1,
    ← citer_one, Accelerated.citer_add] at odd
  simpa only [two_mul] using odd

/-- An even-to-even segment whose last step is an ordinary halving ends
on a word boundary. Decomposition preserves its original standard clock. -/
theorem exact_word_of_even_boundary (t x : Nat) (pos : 0 < x) (even : x % 2 = 0)
    (last : citer t x % 2 = 0) (halving : t = 0 ∨ citer (t - 1) x % 2 = 0) :
    ∃ w, w.length + 2 * w.sum = t ∧ OddWordPath w x (citer t x) := by
  induction t using Nat.strong_induction_on generalizing x with
  | h t ih =>
    by_cases tz : t = 0
    · subst t
      exact ⟨[], rfl, rfl, even⟩
    have half := halving.resolve_left tz
    obtain ⟨y, next⟩ := next_exists pos even
    obtain ⟨k, edge⟩ := next_iff_exists_odd_count.mp next
    let c := 2 * k + 1
    have cpos : 0 < c := by dsimp [c]; omega
    have c_le : c ≤ t := by
      by_contra! lt
      by_cases odd : t % 2 = 1
      · let j := t / 2
        have te : t = 2 * j + 1 := by dsimp [j]; omega
        have jk : j < k := by dsimp [c] at lt; dsimp [j]; omega
        have inside := edge_interior_odd edge jk
        rw [te] at last
        omega
      · let j := (t - 1) / 2
        have te : t - 1 = 2 * j + 1 := by dsimp [j]; omega
        have jk : j < k := by dsimp [c] at lt; dsimp [j]; omega
        have inside := edge_interior_odd edge jk
        rw [te] at half
        omega
    have reach : citer c x = y := nextWithOddCount_citer edge
    let u := t - c
    have cut : c + u = t := by dsimp [u]; omega
    have finish : citer u y = citer t x := by
      rw [← reach, ← CollatzLeastCounterexample.citer_add, cut]
    have tailHalf : u = 0 ∨ citer (u - 1) y % 2 = 0 := by
      by_cases uz : u = 0
      · exact Or.inl uz
      · right
        rw [← reach, ← CollatzLeastCounterexample.citer_add,
          show c + (u - 1) = t - 1 by omega]
        exact half
    obtain ⟨w, hw, path⟩ := ih u (by dsimp [u]; omega) y
      ((reach ▸ CycleMinimal.citer_pos x pos c)) edge.2.2.1 (finish ▸ last) tailHalf
    refine ⟨k :: w, ?_, ⟨y, edge, finish ▸ path⟩⟩
    simp only [List.length_cons, List.sum_cons]
    dsimp [c] at cut
    omega

/-- A nontrivial standard cycle gives an accepted word with exactly the
same standard clock. No pigeonhole over clock residues is needed. -/
theorem exact_word_of_nontrivial_return {n p : Nat} (odd : n % 2 = 1)
    (big : 1 < n) (hp : 0 < p) (ret : citer p n = n) :
    ∃ w x, w.length + 2 * w.sum = p ∧ (∃ k ∈ w, k ≠ 1) ∧
      oddWordCycleStart w = some x := by
  obtain ⟨m, t, pos, _, tp, reaches, cycle, prev⟩ :=
    even_boundary_of_standard_return (by omega) hp ret
  obtain ⟨w, clock, path⟩ :=
    exact_word_of_even_boundary p (2 * m) (by omega) (by omega)
      (by rw [cycle]; omega) (by right; rw [prev]; omega)
  rw [cycle] at path
  have nonempty : w ≠ [] := by
    intro nil
    simp [nil] at clock
    omega
  have accept := (oddWordCycleStart_eq_some w (2 * m)).mpr
    ⟨nonempty, by omega, by omega, path⟩
  refine ⟨w, 2 * m, clock, ?_, accept⟩
  by_contra! all
  have base : oddWordCycleStart w = some 2 :=
    (oddWordCycleStart_eq_some w 2).mpr
      ⟨nonempty, by decide, by decide, (oddWordPath_two_iff_all_one w).mpr all⟩
  have eq : 2 * m = 2 := Option.some.inj (accept.symm.trans base)
  apply circleCycle_never_one odd big hp ret (t + 1)
  rw [CollatzLeastCounterexample.citer_add, reaches, eq]
  decide

end ExactStandardClock

/-- The exact-clock witness in particular bounds the number of folded edges. -/
theorem word_of_standard_return_bounded {r p : Nat} (odd : r % 2 = 1) (big : 1 < r)
    (hp : 0 < p) (returns : citer p r = r) :
    ∃ w x, w.length ≤ p ∧ (∃ k ∈ w, k ≠ 1) ∧ oddWordCycleStart w = some x := by
  obtain ⟨w, x, clock, nontrivial, accept⟩ := exact_word_of_nontrivial_return odd big hp returns
  exact ⟨w, x, by omega, nontrivial, accept⟩

/-- A positive finite-circle cycle provides a legal nontrivial word, and
the word-length estimate is available from the returned standard clock. -/
theorem word_detects_circle {N : Nat} (found : circleOddCycleCheck N = true) :
    ∃ r p w x, r % 2 = 1 ∧ 1 < r ∧ 0 < p ∧ citer p r = r ∧
      w.length ≤ p ∧ (∃ k ∈ w, k ≠ 1) ∧ oddWordCycleStart w = some x := by
  obtain ⟨r, p, odd, big, hp, ret, _⟩ := (circleOddCycleCheck_iff N).mp found
  obtain ⟨w, x, bounded, nontrivial, accepted⟩ :=
    word_of_standard_return_bounded odd big hp ret
  exact ⟨r, p, w, x, odd, big, hp, ret, bounded, nontrivial, accepted⟩

/-- No information about nontrivial cycles is lost by canonicalizing words,
including when quantifying over all circle capacities and word lengths. -/
theorem clear_iff_excludes_normalized_words :
    (∀ N, circleOddCycleCheck N = false) ↔ ExcludesNontrivialWords := by
  constructor
  · intro clear w nontrivial
    cases h : oddWordCycleStart (normalize w) with
    | none => rfl
    | some x =>
      obtain ⟨k, hk, hk1⟩ := nontrivial
      obtain ⟨N, report⟩ := circle_detects_word
        ⟨k, (mem_normalize_iff w k).mpr hk, hk1⟩ h
      rw [clear N] at report
      contradiction
  · intro excludes N
    cases h : circleOddCycleCheck N with
    | false => rfl
    | true =>
      obtain ⟨r, p, w, x, _, _, _, _, _, hn, replay⟩ := word_detects_circle h
      obtain ⟨y, ok⟩ := (cycle_iff_normalize w).mp ⟨x, replay⟩
      rw [excludes w hn] at ok
      contradiction

/-- Exact final interface: the coverage and canonical cycle obligations are
both hypotheses. This is not an unconditional Collatz result. -/
theorem collatz_iff_coverage_and_normalized_words :
    (∀ n, 0 < n → ∃ t, citer t n = 1) ↔
    (∀ r, r % 2 = 1 → ∃ N, circleOddSeatStayCheck N r = true) ∧
      ExcludesNontrivialWords := by
  rw [collatz_iff_circleOddCoverage_and_cycleClear, clear_iff_excludes_normalized_words]

/-- Fits is propagated by well-founded induction on the seed. The hypotheses
remain the exhaustive reduction step and the exclusion of all nontrivial words. -/
theorem collatz_of_reduction_and_normalized_words
    (step : ∀ n, 0 < n → CircleReduction.Fits n ∨ ∃ m, CircleReduction.Reduces n m)
    (excludes : ExcludesNontrivialWords) :
    ∀ n, 0 < n → ∃ t, citer t n = 1 := by
  apply collatz_iff_coverage_and_normalized_words.mpr
  refine ⟨?_, excludes⟩
  intro r odd
  exact (CircleReduction.fits_iff_stay odd).mp
    (CircleReduction.global_fits_of_step step r (by omega))

end JosephusCircleRecovery.CircleCycleNormalization

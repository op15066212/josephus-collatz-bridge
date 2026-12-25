import CircleReduction
import CycleWordNormalForm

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
  obtain ⟨obs, fits⟩ := (exists_circleSweepRealizesOrbit_iff_eventually_periodic r).mpr
    ⟨0, p, hp, retR.symm, fun m => by
      rw [CollatzLeastCounterexample.citer_add, retR, Nat.zero_add]⟩
  have stay := ((circleSweepRealizesOrbit_iff_check odd).mp fits).2
  exact ⟨_, (circleOddCycleCheck_iff _).mpr
    ⟨r, p, odd, rb, hp, retR, fun t _ h => (circleOddSeatStayCheck_iff odd).mp stay t h⟩⟩

/-- Conversely, a positive result of a circle check yields a legal folded
return word with a label different from 1. -/
theorem word_detects_circle {N : Nat} (found : circleOddCycleCheck N = true) :
    ∃ w x, (∃ k ∈ w, k ≠ 1) ∧ oddWordCycleStart w = some x := by
  obtain ⟨r, p, odd, big, hp, ret, _⟩ := (circleOddCycleCheck_iff N).mp found
  let e := citer 1 r
  have ee : e = 3 * r + 1 := collatz_odd odd
  obtain ⟨v, v0, edge⟩ := chain_from (x := e) (by rw [ee]; omega) (by rw [ee]; omega)
  let label (i : Nat) := Classical.choose (next_iff_exists_odd_count.mp (edge i))
  have goes (i : Nat) : NextWithOddCount (v i) (v (i + 1)) (label i) :=
    Classical.choose_spec (next_iff_exists_odd_count.mp (edge i))
  have miss : ¬ ∃ t, citer t (v 0) = 1 := by
    rintro ⟨t, ht⟩
    apply circleCycle_never_one odd big hp ret (1 + t)
    rw [CollatzLeastCounterexample.citer_add]
    change citer t e = 1
    rwa [← v0]
  have disj := (avoids_one_iff_long_period_or_standard_escape goes).mp miss
  have retV : citer p (v 0) = v 0 := v0 ▸ return_at_tail ret 1
  rcases disj with ⟨a, len, hl, neTwo, per⟩ | escape
  · let w := oddLabelPrefix (fun j => label (a + j)) len
    have closed : v (a + len) = v a :=
      (eventually_periodic_odd_labels_iff v label goes a len).mp per a le_rfl
    have path : OddWordPath w (v a) (v a) := closed ▸ oddLabelPrefix_window goes a len
    have hn : w ≠ [] := by
      have hwl : w.length = len := by simp [w, oddLabelPrefix]
      intro eq
      rw [eq, List.length_nil] at hwl
      omega
    have accept := (oddWordCycleStart_eq_some w (v a)).mpr
      ⟨hn, (goes a).1, (goes a).2.1, path⟩
    refine ⟨w, v a, ?_, accept⟩
    by_contra! all
    have base : oddWordCycleStart w = some 2 := (oddWordCycleStart_eq_some w 2).mpr
      ⟨hn, by decide, by decide, (oddWordPath_two_iff_all_one w).mpr all⟩
    exact neTwo (Option.some.inj (accept.symm.trans base))
  · obtain ⟨T, above⟩ := escape (v 0)
    have bound := Nat.le_mul_of_pos_left (T + 1) hp
    have exceeds := above (p * (T + 1)) (by omega)
    rw [return_at_mul retV] at exceeds
    omega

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
      obtain ⟨w, x, hn, replay⟩ := word_detects_circle h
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

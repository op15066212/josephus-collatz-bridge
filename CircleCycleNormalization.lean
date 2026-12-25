import CircleReduction
import CycleWordNormalForm
import CollatzBoundedOrbit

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


private theorem iterate_mod_of_return {x p : Nat} (h : citer p x = x) (t : Nat) :
    citer t x = citer (t % p) x := by
  have atMul (q : Nat) : citer (p * q) x = x := by
    induction q with
    | zero => rfl
    | succ q ih =>
      rw [Nat.mul_succ, CollatzLeastCounterexample.citer_add, ih, h]
  calc
    citer t x = citer (p * (t / p) + t % p) x := by rw [Nat.add_comm, Nat.mod_add_div]
    _ = _ := by rw [CollatzLeastCounterexample.citer_add, atMul]

private theorem clock_collision (p : Nat) (hp : 0 < p) (clk : Nat → Nat) :
    ∃ i j, i < j ∧ j ≤ p ∧ clk i % p = clk j % p := by
  cases p with
  | zero => omega
  | succ k =>
    let f : Fin (k + 2) → Fin (k + 1) := fun i =>
      ⟨clk i.val % (k + 1), Nat.mod_lt _ (by omega)⟩
    obtain ⟨i, j, h, eq⟩ := CollatzBoundedOrbit.pigeon k f
    exact ⟨i.val, j.val, h, by have := j.isLt; omega, congrArg Fin.val eq⟩

/-- A standard period of length p at a nontrivial odd seed yields a legal
folded cycle word of length at most p. No assumption on periodic label
streams or an a priori folded clock is needed. -/
theorem word_of_standard_return_bounded {r p : Nat} (odd : r % 2 = 1) (big : 1 < r)
    (hp : 0 < p) (returns : citer p r = r) :
    ∃ w x, w.length ≤ p ∧ (∃ k ∈ w, k ≠ 1) ∧ oddWordCycleStart w = some x := by
  let e := citer 1 r
  have ee : e = 3 * r + 1 := collatz_odd odd
  obtain ⟨v, init, edge⟩ := chain_from (x := e) (by rw [ee]; omega) (by rw [ee]; omega)
  let label (i : Nat) := Classical.choose (next_iff_exists_odd_count.mp (edge i))
  have goes (i : Nat) : NextWithOddCount (v i) (v (i + 1)) (label i) :=
    Classical.choose_spec (next_iff_exists_odd_count.mp (edge i))
  let clk (i : Nat) := i + 2 * (oddLabelPrefix label i).sum
  have visit (i : Nat) : citer (clk i) e = v i := by
    have h := (oddWordPath_standard_counts (oddLabelPrefix_window goes 0 i)).1
    simpa [clk, init, oddLabelPrefix] using h
  have cycleE : citer p e = e := by
    dsimp [e]
    rw [← CollatzLeastCounterexample.citer_add, Nat.add_comm 1 p,
      CollatzLeastCounterexample.citer_add, returns]
  obtain ⟨i, j, ij, jp, same⟩ := clock_collision p hp clk
  have eq : v j = v i := by
    rw [← visit j, ← visit i, iterate_mod_of_return cycleE (clk j),
      iterate_mod_of_return cycleE (clk i), same]
  let w := oddLabelPrefix (fun k => label (i + k)) (j - i)
  have hlen : w.length = j - i := by simp [w, oddLabelPrefix]
  have path : OddWordPath w (v i) (v i) := by
    simpa [w, show i + (j - i) = j by omega, eq] using oddLabelPrefix_window goes i (j - i)
  have hn : w ≠ [] := by
    intro e'
    rw [e', List.length_nil] at hlen
    omega
  have accept := (oddWordCycleStart_eq_some w (v i)).mpr
    ⟨hn, (goes i).1, (goes i).2.1, path⟩
  have neTwo : v i ≠ 2 := by
    intro h
    apply circleCycle_never_one odd big hp returns (1 + clk i + 1)
    rw [CollatzLeastCounterexample.citer_add (1 + clk i) 1,
      CollatzLeastCounterexample.citer_add 1 (clk i), visit i, h]
    decide
  refine ⟨w, v i, by omega, ?_, accept⟩
  by_contra! all
  have base : oddWordCycleStart w = some 2 :=
    (oddWordCycleStart_eq_some w 2).mpr
      ⟨hn, by decide, by decide, (oddWordPath_two_iff_all_one w).mpr all⟩
  exact neTwo (Option.some.inj (accept.symm.trans base))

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

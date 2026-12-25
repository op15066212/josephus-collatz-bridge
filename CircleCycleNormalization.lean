import CircleReduction
import ForwardSeatCycleBound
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

/-- A nontrivial accepted word gives an odd cycle at its own standard clock,
not merely some unspecified return of the same orbit. -/
theorem standard_return_of_nontrivial_word {w : List Nat} {x : Nat}
    (nontrivial : ∃ k ∈ w, k ≠ 1) (found : oddWordCycleStart w = some x) :
    ∃ r, r % 2 = 1 ∧ 1 < r ∧ 0 < w.length + 2 * w.sum ∧
      citer (w.length + 2 * w.sum) r = r := by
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
  exact ⟨r, odd, rb, hp, return_at_tail ret a⟩

/-- An exact nontrivial word witness forces one finite circle to report a cycle. -/
theorem circle_detects_word {w : List Nat} {x : Nat}
    (nontrivial : ∃ k ∈ w, k ≠ 1) (found : oddWordCycleStart w = some x) :
    ∃ N, circleOddCycleCheck N = true := by
  obtain ⟨r, odd, rb, hp, retR⟩ := standard_return_of_nontrivial_word nontrivial found
  let p := w.length + 2 * w.sum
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
private theorem exact_word_of_nontrivial_return_at_clock {n p : Nat} (odd : n % 2 = 1)
    (big : 1 < n) (hp : 0 < p) (ret : citer p n = n) :
    ∃ w x t, w.length + 2 * w.sum = p ∧ (∃ k ∈ w, k ≠ 1) ∧
      oddWordCycleStart w = some x ∧ t < p ∧ citer t n = x := by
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
  refine ⟨w, 2 * m, t, clock, ?_, accept, tp, reaches⟩
  by_contra! all
  have base : oddWordCycleStart w = some 2 :=
    (oddWordCycleStart_eq_some w 2).mpr
      ⟨nonempty, by decide, by decide, (oddWordPath_two_iff_all_one w).mpr all⟩
  have eq : 2 * m = 2 := Option.some.inj (accept.symm.trans base)
  apply circleCycle_never_one odd big hp ret (t + 1)
  rw [CollatzLeastCounterexample.citer_add, reaches, eq]
  decide

/-- Extract a nontrivial folded cycle without changing the standard clock. -/
theorem exact_word_of_nontrivial_return {n p : Nat} (odd : n % 2 = 1)
    (big : 1 < n) (hp : 0 < p) (ret : citer p n = n) :
    ∃ w x, w.length + 2 * w.sum = p ∧ (∃ k ∈ w, k ≠ 1) ∧
      oddWordCycleStart w = some x := by
  obtain ⟨w, x, _, clk, nontrivial, accept, _, _⟩ :=
    exact_word_of_nontrivial_return_at_clock odd big hp ret
  exact ⟨w, x, clk, nontrivial, accept⟩


end ExactStandardClock

/-- The exact-clock witness in particular bounds the number of folded edges. -/
theorem word_of_standard_return_bounded {r p : Nat} (odd : r % 2 = 1) (big : 1 < r)
    (hp : 0 < p) (returns : citer p r = r) :
    ∃ w x, w.length ≤ p ∧ (∃ k ∈ w, k ≠ 1) ∧ oddWordCycleStart w = some x := by
  obtain ⟨w, x, clock, nontrivial, accept⟩ := exact_word_of_nontrivial_return odd big hp returns
  exact ⟨w, x, by omega, nontrivial, accept⟩

/-- The ordinary Collatz clock counts one initial halving and two steps
for each odd shortcut in every folded edge. -/
def standardWordClock (w : List Nat) : Nat := w.length + 2 * w.sum

private theorem standardWordClock_append (u v : List Nat) :
    standardWordClock (u ++ v) = standardWordClock u + standardWordClock v := by
  simp only [standardWordClock, List.length_append, List.sum_append]
  omega

private theorem standardWordClock_power (u : List Nat) (k : Nat) :
    standardWordClock (oddWordPower u k) = standardWordClock u * k := by
  induction k with
  | zero => simp [oddWordPower, standardWordClock]
  | succ k ih => rw [oddWordPower, standardWordClock_append, ih, Nat.mul_succ, Nat.add_comm]

private theorem standardWordClock_rotate (u : List Nat) (i : Nat) :
    standardWordClock (u.rotate i) = standardWordClock u := by
  by_cases h : u = []
  · subst u
    simp
  have pos : 0 < u.length := List.length_pos_iff.mpr h
  have le : i % u.length ≤ u.length := (Nat.mod_lt _ pos).le
  calc
    _ = standardWordClock (u.drop (i % u.length) ++ u.take (i % u.length)) := by
      rw [← List.rotate_mod u i, List.rotate_eq_drop_append_take le]
    _ = standardWordClock (u.take (i % u.length) ++ u.drop (i % u.length)) := by
      rw [standardWordClock_append, standardWordClock_append, Nat.add_comm]
    _ = _ := by rw [List.take_append_drop]

/-- The normal form of an exact nontrivial return has positive clock dividing
the original clock. If the original clock is least, normalization preserves
it exactly; a proper repetition would imply an earlier return. -/
theorem normalized_word_of_standard_return {n p : Nat} (odd : n % 2 = 1)
    (big : 1 < n) (hp : 0 < p) (ret : citer p n = n) :
    ∃ w y, (∃ k ∈ normalize w, k ≠ 1) ∧ oddWordCycleStart (normalize w) = some y ∧
      0 < standardWordClock (normalize w) ∧ standardWordClock (normalize w) ∣ p ∧
      ((∀ d, 0 < d → citer d n = n → p ≤ d) → standardWordClock (normalize w) = p) := by
  obtain ⟨v, x, t, clk, nontrivial, accept, tp, hit⟩ :=
    exact_word_of_nontrivial_return_at_clock odd big hp ret
  have ne := ((oddWordCycleStart_eq_some v x).mp accept).1
  have sp := rootLength_spec ne
  let k := v.length / rootLength v
  have kp : 0 < k := Nat.div_pos sp.2.1 sp.1
  have factor : oddWordPower (root v) k = v := sp.2.2.1.2
  have atRoot : oddWordCycleStart (root v) = some x := by
    apply (oddWordCycleStart_power_eq_some (root v) (k - 1) x).mp
    rwa [show k - 1 + 1 = k by omega, factor]
  have rootPath := (oddWordCycleStart_eq_some (root v) x).mp atRoot
  have rootClock := (oddWordPath_standard_counts rootPath.2.2.2).1
  change citer (standardWordClock (root v)) x = x at rootClock
  have dp : 0 < standardWordClock (root v) := by
    have l := List.length_pos_iff.mpr rootPath.1
    unfold standardWordClock
    omega
  have lifted : citer (standardWordClock (root v)) n = n := by
    let d := standardWordClock (root v)
    have hback : citer (p - t) x = n := by
      rw [← hit, ← CollatzLeastCounterexample.citer_add, show t + (p - t) = p by omega, ret]
    calc
      citer d n = citer d (citer (p - t) x) := by rw [hback]
      _ = citer (p - t) (citer d x) := by
        rw [← CollatzLeastCounterexample.citer_add, ← CollatzLeastCounterexample.citer_add,
          Nat.add_comm (p - t) d]
      _ = n := by rw [rootClock, hback]
  obtain ⟨i, rotation⟩ := (leastRotation_spec (root v)).1
  have same : standardWordClock (normalize v) = standardWordClock (root v) := by
    unfold CycleWordNormalForm.normalize
    rw [rotation, standardWordClock_rotate]
  change standardWordClock v = p at clk
  have exact : p = standardWordClock (root v) * k := by
    calc
      p = standardWordClock v := clk.symm
      _ = standardWordClock (oddWordPower (root v) k) :=
        congrArg standardWordClock factor.symm
      _ = _ := standardWordClock_power _ _
  have lower : standardWordClock (root v) ≤ p := by
    rw [exact]
    simpa using Nat.mul_le_mul_left (standardWordClock (root v)) (show 1 ≤ k by omega)
  obtain ⟨y, canonCycle⟩ := (cycle_iff_normalize v).mp ⟨x, accept⟩
  obtain ⟨j, jm, j1⟩ := nontrivial
  refine ⟨v, y, ⟨j, (mem_normalize_iff v j).mpr jm, j1⟩, canonCycle,
    same.symm ▸ dp, ⟨k, by rwa [same]⟩, ?_⟩
  intro least
  rw [same]
  exact le_antisymm lower (least _ dp lifted)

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

/-- Normalizing a nonempty word removes only whole repetitions from
its standard clock. No exact-return hypothesis is needed for this bound. -/
theorem standardWordClock_normalize_le (w : List Nat) (ne : w ≠ []) :
    standardWordClock (normalize w) ≤ standardWordClock w := by
  have s := rootLength_spec ne
  let k := w.length / rootLength w
  have kp : 1 ≤ k := Nat.div_pos s.2.1 s.1
  have factor : oddWordPower (root w) k = w := s.2.2.1.2
  obtain ⟨i, rot⟩ := (leastRotation_spec (root w)).1
  have clock : standardWordClock w = standardWordClock (root w) * k :=
    (congrArg standardWordClock factor.symm).trans (standardWordClock_power _ _)
  have normal : standardWordClock (normalize w) = standardWordClock (root w) := by
    unfold CycleWordNormalForm.normalize
    rw [rot, standardWordClock_rotate]
  rw [normal, clock]
  simpa using Nat.mul_le_mul_left (standardWordClock (root w)) kp

/-- All candidate words with weight at most the standard-clock budget. -/
def standardClockCatalogue (B : Nat) : List (List Nat) :=
  (List.range (B + 1)).flatMap fun n => oddWordsWithin n ((B - n) / 2)

theorem mem_standardClockCatalogue {B : Nat} {w : List Nat}
    (clock : standardWordClock w ≤ B) : w ∈ standardClockCatalogue B := by
  unfold standardWordClock at clock
  exact List.mem_flatMap.mpr ⟨w.length, List.mem_range.mpr (by omega), mem_oddWordsWithin w _ (by omega)⟩

def standardCycleCandidate (B : Nat) (w : List Nat) : Bool :=
  let v := normalize w
  decide (standardWordClock v ≤ B) &&
    v.any (fun k => decide (k ≠ 1)) && (oddWordCycleStart v).isSome

theorem standardCycleCandidate_iff (B : Nat) (w : List Nat) :
    standardCycleCandidate B w = true ↔
      standardWordClock (normalize w) ≤ B ∧
        (∃ k ∈ normalize w, k ≠ 1) ∧ ∃ x, oddWordCycleStart (normalize w) = some x := by
  simp only [standardCycleCandidate, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    Option.isSome_iff_exists, and_assoc]

/-- The clock checker has no seed or circle-capacity cutoff. -/
def standardCycleClockCheck (B : Nat) : Bool :=
  (standardClockCatalogue B).any (standardCycleCandidate B)

/-- Exact reflection for nontrivial returns at any odd seed, with only
the standard clock bounded. Normalization precedes the integer test. -/
theorem standardCycleClockCheck_iff (B : Nat) :
    standardCycleClockCheck B = true ↔
      ∃ r p, r % 2 = 1 ∧ 1 < r ∧ 0 < p ∧ p ≤ B ∧ citer p r = r := by
  rw [standardCycleClockCheck, List.any_eq_true]
  constructor
  · rintro ⟨w, _, hit⟩
    obtain ⟨bound, nontrivial, x, found⟩ := (standardCycleCandidate_iff B w).mp hit
    obtain ⟨r, odd, big, pos, ret⟩ := standard_return_of_nontrivial_word nontrivial found
    exact ⟨r, standardWordClock (normalize w), odd, big, pos, bound, ret⟩
  · rintro ⟨r, p, odd, big, pos, bound, ret⟩
    obtain ⟨w, x, clock, nontrivial, found⟩ := exact_word_of_nontrivial_return odd big pos ret
    have ne := ((oddWordCycleStart_eq_some w x).mp found).1
    change standardWordClock w = p at clock
    have wt : standardWordClock w ≤ B := clock ▸ bound
    have canon := (cycle_iff_normalize w).mp ⟨x, found⟩
    obtain ⟨k, km, k1⟩ := nontrivial
    exact ⟨w, mem_standardClockCatalogue wt, (standardCycleCandidate_iff B w).mpr
      ⟨(standardWordClock_normalize_le w ne).trans wt, ⟨k, (mem_normalize_iff w k).mpr km, k1⟩, canon⟩⟩

/-- Every clock bound must clear to exclude all nontrivial cycles.
A finite number of successful checks does not discharge this hypothesis. -/
theorem all_standardCycleClockChecks_clear_iff :
    (∀ B, standardCycleClockCheck B = false) ↔ ExcludesNontrivialWords := by
  rw [← clear_iff_excludes_normalized_words]
  constructor
  · intro clear N
    cases h : circleOddCycleCheck N with
    | false => rfl
    | true =>
      obtain ⟨r, p, odd, big, pos, ret, _⟩ := (circleOddCycleCheck_iff N).mp h
      have yes := (standardCycleClockCheck_iff p).mpr ⟨r, p, odd, big, pos, le_rfl, ret⟩
      rw [clear p] at yes
      nomatch yes
  · intro clear B
    cases h : standardCycleClockCheck B with
    | false => rfl
    | true =>
      obtain ⟨r, p, odd, big, pos, _, ret⟩ := (standardCycleClockCheck_iff B).mp h
      obtain ⟨w, x, _, nontrivial, found⟩ := exact_word_of_nontrivial_return odd big pos ret
      obtain ⟨N, yes⟩ := circle_detects_word nontrivial found
      rw [clear N] at yes
      nomatch yes

section AcceleratedWordCounts

open Accelerated

private theorem shortcut_oddCount_add (a b x : Nat) :
    Accelerated.oddCount (a + b) x =
      Accelerated.oddCount a x + Accelerated.oddCount b (TcIter a x) := by
  induction b with
  | zero => simp [Accelerated.oddCount]
  | succ b ih =>
    rw [Nat.add_succ, Accelerated.oddCount_succ, Accelerated.oddCount_succ,
      ih, TcIter_add_bridge, Nat.add_assoc]

private theorem edge_shortcut_oddCount {x y k : Nat} (edge : NextWithOddCount x y k) :
    Accelerated.oddCount (k + 1) x = k := by
  have interior := (nextWithOddCount_TcIter edge).2
  have run (i : Nat) (hi : i ≤ k) : Accelerated.oddCount (i + 1) x = i := by
    induction i with
    | zero => simp [Accelerated.oddCount_succ, Accelerated.oddCount, TcIter, edge.2.1]
    | succ i ih =>
      rw [Accelerated.oddCount_succ, ih (by omega), if_neg (by
        have := interior i (by omega)
        omega)]
  exact run k le_rfl

private theorem word_shortcut_counts {w : List Nat} {x y : Nat} (path : OddWordPath w x y) :
    TcIter (w.length + w.sum) x = y ∧ Accelerated.oddCount (w.length + w.sum) x = w.sum := by
  induction w generalizing x with
  | nil =>
    have h : x = y := path.1
    simpa [h, TcIter, Accelerated.oddCount]
  | cons k w ih =>
    obtain ⟨z, edge, tail⟩ := path
    obtain ⟨reach, count⟩ := ih tail
    have clk : (k :: w).length + (k :: w).sum = (k + 1) + (w.length + w.sum) := by
      simp only [List.length_cons, List.sum_cons]
      omega
    constructor
    · rw [clk, TcIter_add_bridge, (nextWithOddCount_TcIter edge).1, reach]
    · rw [clk, shortcut_oddCount_add, (nextWithOddCount_TcIter edge).1, edge_shortcut_oddCount edge,
        count, List.sum_cons]

/-- Transports the strengthened screened bound on accelerated cycles to the
weighted standard clock of every accepted nontrivial word. -/
theorem nontrivial_word_standard_clock_ge_4229 {w : List Nat} {x : Nat}
    (nontrivial : ∃ k ∈ w, k ≠ 1) (found : oddWordCycleStart w = some x) :
    4229 ≤ standardWordClock w := by
  obtain ⟨ne, pos, even, path⟩ := (oddWordCycleStart_eq_some w x).mp found
  obtain ⟨k, km, kn⟩ := nontrivial
  have x2 : x ≠ 2 := fun hx => kn ((oddWordPath_two_iff_all_one w).mp (hx ▸ path) k km)
  obtain ⟨close, count⟩ := word_shortcut_counts path
  let K := w.length + w.sum
  have Kp : 0 < K := by
    have l := List.length_pos_iff.mpr ne
    dsimp [K]; omega
  have avoids : ∀ j < K, TcIter j x ≠ 1 := by
    intro j _ h
    apply x2
    rw [TcIter_eq_citer] at h
    exact closedOddWord_eq_two_of_hits_one ne even path ⟨_, h⟩
  obtain ⟨oddBound, lengthBound⟩ := forward_nonterminal_return_screened_clock_bounds_4229 pos Kp close avoids
  rw [adaptiveRawOrderClock_eq, Nat.add_sub_cancel_left, count] at oddBound
  dsimp [K] at lengthBound
  unfold standardWordClock
  omega

/-- This is a transport of the existing Lean bound, not a brute force
enumeration of the catalogue at budget 4228. -/
theorem standardCycleClockCheck_clear_before_4229 {B : Nat} (small : B < 4229) :
    standardCycleClockCheck B = false := by
  cases h : standardCycleClockCheck B with
  | false => rfl
  | true =>
    obtain ⟨r, p, odd, big, pos, bound, ret⟩ := (standardCycleClockCheck_iff B).mp h
    obtain ⟨w, x, clk, nontrivial, found⟩ := exact_word_of_nontrivial_return odd big pos ret
    have lower := nontrivial_word_standard_clock_ge_4229 nontrivial found
    unfold standardWordClock at lower
    omega

theorem nontrivial_word_standard_clock_ge_2510 {w : List Nat} {x : Nat}
    (nontrivial : ∃ k ∈ w, k ≠ 1) (found : oddWordCycleStart w = some x) :
    2510 ≤ standardWordClock w :=
  (by decide : 2510 ≤ 4229).trans (nontrivial_word_standard_clock_ge_4229 nontrivial found)

theorem standardCycleClockCheck_clear_before_2510 {B : Nat} (small : B < 2510) :
    standardCycleClockCheck B = false :=
  standardCycleClockCheck_clear_before_4229 (by omega)

/-- The earlier bound is retained as a compatible corollary. -/
theorem nontrivial_word_standard_clock_ge_791 {w : List Nat} {x : Nat}
    (nontrivial : ∃ k ∈ w, k ≠ 1) (found : oddWordCycleStart w = some x) :
    791 ≤ standardWordClock w :=
  (by decide : 791 ≤ 2510).trans (nontrivial_word_standard_clock_ge_2510 nontrivial found)

theorem standardCycleClockCheck_clear_through_790 {B : Nat} (small : B < 791) :
    standardCycleClockCheck B = false :=
  standardCycleClockCheck_clear_before_2510 (by omega)

end AcceleratedWordCounts

end JosephusCircleRecovery.CircleCycleNormalization

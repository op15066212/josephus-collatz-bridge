import ChainReadingCollatz
import JosephusCircleRecovery
import CircleCycleNormalization
import CycleActualCounts

namespace JosephusCircleRecovery.CycleWordActualWindow

open CollatzIterate ChainReading ChainReading.CycleWordNormalForm JosephusCircleRecovery.CircleCycleNormalization

/-- A closed folded word transfers the actual standard-clock power window
to its label length and label sum. -/
theorem closed_word_actual_power_window {w : List Nat} {x F : Nat}
    (path : OddWordPath w x x) (nonempty : w ≠ [])
    (hx : 0 < x)
    (floor : ∀ t < w.length + 2*w.sum,
      citer t x % 2 = 1 → F ≤ citer t x) :
    3 ^ w.sum < 2 ^ (w.length+w.sum) ∧
      F ^ w.sum * 2 ^ (w.length+w.sum) ≤ (3*F+1)^w.sum := by
  let p := w.length + 2*w.sum
  have hp : 0<p := by
    dsimp [p]
    cases w with
    | nil => contradiction
    | cons k tail => simp only [List.length_cons,List.sum_cons]; omega
  have hcounts := oddWordPath_standard_counts path
  have ret : citer p x=x := by
    dsimp [p]
    exact hcounts.1
  have ho : countOdd p x=w.sum := by
    dsimp [p]
    exact hcounts.2.1
  have he : countEven p x=w.length+w.sum := by
    dsimp [p]
    exact hcounts.2.2
  have window := CollatzIterate.cycle_actual_counts_power_window hx hp ret (by
    intro t ht odd
    exact floor t (by simpa [p] using ht) odd)
  rw [ho,he] at window
  exact window

/-- Every accepted closed word inherits a stronger odd-label-sum density
bound from the actual standard-clock branch counts. -/
theorem cycle_word_sum_lt_53_length {w : List Nat} {x : Nat}
    (found : oddWordCycleStart w = some x) : 31*w.sum < 53*w.length := by
  obtain ⟨nonempty, hx, _, path⟩ := (oddWordCycleStart_eq_some w x).mp found
  let p := w.length + 2*w.sum
  have hp : 0<p := by
    dsimp [p]
    cases w with
    | nil => contradiction
    | cons k tail => simp only [List.length_cons,List.sum_cons]; omega
  have counts := oddWordPath_standard_counts path
  have ret : citer p x=x := by dsimp [p]; exact counts.1
  have ho : countOdd p x=w.sum := by dsimp [p]; exact counts.2.1
  have he : countEven p x=w.length+w.sum := by dsimp [p]; exact counts.2.2
  have bound := CollatzIterate.cycle_actual_odd_density_137 hx hp ret
  rw [ho] at bound
  dsimp [p] at bound
  omega

/-- Every positive nontrivial-cycle witness admitted by the circle checker
inherits the strict actual-count density constraint. -/
theorem circle_check_cycle_density {N : Nat} (found : circleOddCycleCheck N = true) :
    ∃ r p, r%2=1 ∧ 1<r ∧ 0<p ∧ citer p r=r ∧
      137*countOdd p r < 53*p := by
  obtain ⟨r,p,hr,h1,hp,ret,_⟩ :=
    (JosephusCircleRecovery.circleOddCycleCheck_iff N).mp found
  refine ⟨r,p,hr,h1,hp,ret,?_⟩
  have hrpos : 0<r := by omega
  exact CollatzIterate.cycle_actual_odd_density_137 hrpos hp ret
/-- Every nontrivial circle-check witness yields an accepted word satisfying
the strict count-density obstruction. -/
theorem circle_check_has_density_word {N : Nat} (found : circleOddCycleCheck N = true) :
    ∃ r p w x, r%2=1 ∧ 1<r ∧ 0<p ∧ citer p r=r ∧
      w.length ≤ p ∧ (∃ k ∈ w, k ≠ 1) ∧
      oddWordCycleStart w = some x ∧ 31*w.sum < 53*w.length := by
  obtain ⟨r,p,w,x,odd,big,hp,ret,len,nontrivial,accepted⟩ :=
    JosephusCircleRecovery.CircleCycleNormalization.word_detects_circle found
  refine ⟨r,p,w,x,odd,big,hp,ret,len,nontrivial,accepted,?_⟩
  exact cycle_word_sum_lt_53_length accepted


/-- A least or nonleast odd return admits a normalized nontrivial word
whose clock divides the return period and whose labels satisfy the density bound. -/
theorem normalized_cycle_density_window {n p : Nat}
    (odd : n%2=1) (big : 1<n) (hp : 0<p) (ret : citer p n=n) :
    ∃ w y, (∃ k ∈ normalize w, k≠1) ∧
      oddWordCycleStart (normalize w)=some y ∧
      0 < standardWordClock (normalize w) ∧
      standardWordClock (normalize w) ∣ p ∧
      31*(normalize w).sum < 53*(normalize w).length ∧
      ((∀ d, 0<d → citer d n=n → p≤d) →
        standardWordClock (normalize w)=p) := by
  obtain ⟨w,y,nontrivial,accepted,clockPos,divides,least⟩ :=
    JosephusCircleRecovery.CircleCycleNormalization.normalized_word_of_standard_return
      odd big hp ret
  exact ⟨w,y,nontrivial,accepted,clockPos,divides,
    cycle_word_sum_lt_53_length accepted,least⟩
/-- The density inequality and nontrivial-label condition alone admit
words of arbitrarily large length; they cannot by themselves give a finite
search bound for the normalized cycle obstruction. These words are not
asserted to be accepted closed paths. -/
theorem density_bound_alone_has_unbounded_nontrivial_words :
    ∀ B : Nat, ∃ w : List Nat, B < w.length ∧
      (∃ k ∈ w, k ≠ 1) ∧ 31*w.sum < 53*w.length := by
  intro B
  refine ⟨List.replicate (B+1) 0, ?_, ?_, ?_⟩
  · simp
  · exact ⟨0, by simp, by decide⟩
  · simp


/-- A sharper label-sum density bound inherited by every accepted closed word. -/
theorem cycle_word_sum_lt_665_389 {w : List Nat} {x : Nat}
    (found : oddWordCycleStart w = some x) : 389*w.sum < 665*w.length := by
  obtain ⟨nonempty, hx, _, path⟩ := (oddWordCycleStart_eq_some w x).mp found
  let p := w.length + 2*w.sum
  have hp : 0<p := by
    dsimp [p]
    cases w with
    | nil => contradiction
    | cons k tail => simp only [List.length_cons,List.sum_cons]; omega
  have counts := oddWordPath_standard_counts path
  have ret : citer p x=x := by dsimp [p]; exact counts.1
  have ho : countOdd p x=w.sum := by dsimp [p]; exact counts.2.1
  have bound := CollatzIterate.cycle_actual_odd_density_1719 hx hp ret
  rw [ho] at bound
  dsimp [p] at bound
  omega

end JosephusCircleRecovery.CycleWordActualWindow

#print axioms JosephusCircleRecovery.CycleWordActualWindow.closed_word_actual_power_window
#print axioms JosephusCircleRecovery.CycleWordActualWindow.cycle_word_sum_lt_53_length
#print axioms JosephusCircleRecovery.CycleWordActualWindow.circle_check_cycle_density
#print axioms JosephusCircleRecovery.CycleWordActualWindow.circle_check_has_density_word
#print axioms JosephusCircleRecovery.CycleWordActualWindow.normalized_cycle_density_window
#print axioms JosephusCircleRecovery.CycleWordActualWindow.density_bound_alone_has_unbounded_nontrivial_words
#print axioms JosephusCircleRecovery.CycleWordActualWindow.cycle_word_sum_lt_665_389

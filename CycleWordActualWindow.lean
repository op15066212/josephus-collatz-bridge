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

/-- For a fixed odd seed, admission of every odd orbit state to some
finite report-three circle is equivalent to boundedness of the odd subsequence. -/
theorem fixed_odd_orbit_fits_some_circle_iff_bounded {r : Nat} (odd : r%2=1) :
    (∃ N, circleOddSeatStayCheck N r = true) ↔
      ∃ B, ∀ t, citer t r % 2 = 1 → citer t r ≤ B := by
  constructor
  · rintro ⟨N,check⟩
    refine ⟨N,?_⟩
    intro t ht
    have fits := (circleOddSeatStayCheck_iff odd).mp check t ht
    change citer t r + (citer t r - 1)/2 ≤ N at fits
    omega
  · rintro ⟨B,bounded⟩
    refine ⟨2*B, (circleOddSeatStayCheck_iff odd).mpr ?_⟩
    intro t ht
    have h := bounded t ht
    change citer t r + (citer t r - 1)/2 ≤ 2*B
    omega

/-- For a fixed odd seed, some finite report-three circle contains every
odd-state readout exactly when the entire standard Collatz orbit is bounded. -/
theorem fixed_odd_orbit_circle_iff_orbit_bounded {r : Nat} (odd : r%2=1) :
    (∃ N, circleOddSeatStayCheck N r = true) ↔
      ∃ B, ∀ t, citer t r ≤ B := by
  constructor
  · rintro ⟨N,check⟩
    refine ⟨3*N+1,?_⟩
    intro t
    induction t with
    | zero =>
        have fits := (circleOddSeatStayCheck_iff odd).mp check 0 odd
        change r+(r-1)/2 ≤ N at fits
        change r ≤ 3*N+1
        omega
    | succ t ih =>
        by_cases ho : citer t r % 2 = 1
        · have fits := (circleOddSeatStayCheck_iff odd).mp check t ho
          change citer t r+(citer t r-1)/2 ≤ N at fits
          rw [show citer (t+1) r=collatz (citer t r) from rfl, collatz_odd ho]
          omega
        · have he : citer t r % 2 = 0 := by omega
          rw [show citer (t+1) r=collatz (citer t r) from rfl, collatz_even he]
          omega
  · rintro ⟨B,bounded⟩
    apply (fixed_odd_orbit_fits_some_circle_iff_bounded odd).mpr
    exact ⟨B, fun t ht => bounded t⟩

/-- Any finite-circle cover of a fixed odd seed forces its standard orbit
to become periodic, by boundedness and finite-state pigeonhole. -/
theorem fixed_circle_forces_eventual_periodic {r : Nat} (odd : r%2=1)
    (covered : ∃ N, circleOddSeatStayCheck N r = true) :
    ∃ i j, i<j ∧ citer i r=citer j r ∧
      ∀ m, citer (j+m) r=citer (i+m) r := by
  obtain ⟨B,bounded⟩ :=
    (fixed_odd_orbit_circle_iff_orbit_bounded odd).mp covered
  exact CollatzBoundedOrbit.bounded_orbit_eventually_periodic r B bounded

/-- For a fixed odd seed, a finite circle covers the standard orbit exactly
when that orbit is eventually periodic. -/
theorem fixed_odd_circle_iff_eventually_periodic {r : Nat} (odd : r%2=1) :
    (∃ N, circleOddSeatStayCheck N r = true) ↔
      ∃ i j, i<j ∧ citer i r=citer j r ∧
        ∀ m, citer (j+m) r=citer (i+m) r := by
  constructor
  · exact fixed_circle_forces_eventual_periodic odd
  · intro periodic
    obtain ⟨obs,realizes⟩ :=
      (exists_circleSweepRealizesOrbit_iff_eventually_periodic r).mpr periodic
    obtain ⟨_,check⟩ := (circleSweepRealizesOrbit_iff_check odd).mp realizes
    exact ⟨circleSweepDecode 3 obs,check⟩

/-- On positive odd states, the report-three survivor seat plus one is
exactly the state after two standard Collatz steps. -/
theorem firstSweepSeat_three_succ_eq_citer_two_of_odd {x : Nat}
    (odd : x%2=1) : firstSweepSeat 3 x + 1 = citer 2 x := by
  have hp : 0<x := by omega
  rw [ChainReading.firstSweepSeat_three_succ_eq_jnext (r:=x) hp]
  simpa [citer] using JnextC.jnext_odd x odd

/-- On positive even states, the same Josephus successor is three times
one Collatz step, so the odd-state two-step correspondence does not extend. -/
theorem firstSweepSeat_three_succ_eq_three_collatz_of_even {x : Nat}
    (hp : 0<x) (even : x%2=0) :
    firstSweepSeat 3 x + 1 = 3 * collatz x := by
  rw [ChainReading.firstSweepSeat_three_succ_eq_jnext (r:=x) hp]
  exact JnextC.jnext_even x even

/-- The global Collatz claim decomposes into eventual periodicity of every
odd-seed orbit and absence of any nontrivial finite-circle cycle witness. -/
theorem collatz_iff_all_odd_eventually_periodic_and_cycle_clear :
    (∀ n, 0<n → ∃ t, citer t n=1) ↔
      ((∀ r, r%2=1 →
          ∃ i j, i<j ∧ citer i r=citer j r ∧
            ∀ m, citer (j+m) r=citer (i+m) r) ∧
        ∀ N, circleOddCycleCheck N=false) := by
  rw [JosephusCircleRecovery.collatz_iff_circleOddCoverage_and_cycleClear]
  constructor
  · rintro ⟨covered,clear⟩
    refine ⟨?_,clear⟩
    intro r odd
    exact (fixed_odd_circle_iff_eventually_periodic odd).mp (covered r odd)
  · rintro ⟨periodic,clear⟩
    refine ⟨?_,clear⟩
    intro r odd
    exact (fixed_odd_circle_iff_eventually_periodic odd).mpr (periodic r odd)

/-- Global Collatz convergence is equivalent to eventual periodicity from
every odd seed plus rejection of every nontrivial normalized cycle word. -/
theorem collatz_iff_all_odd_periodic_and_no_normalized_cycle_word :
    (∀ n, 0<n → ∃ t, citer t n=1) ↔
      ((∀ r, r%2=1 →
          ∃ i j, i<j ∧ citer i r=citer j r ∧
            ∀ m, citer (j+m) r=citer (i+m) r) ∧
        JosephusCircleRecovery.CircleCycleNormalization.ExcludesNontrivialWords) := by
  rw [collatz_iff_all_odd_eventually_periodic_and_cycle_clear]
  rw [← JosephusCircleRecovery.CircleCycleNormalization.clear_iff_excludes_normalized_words]

/-- A noncontracting prefix in the accelerated Tc clock implies the same
noncontracting prefix in the standard Collatz clock. Odd Tc steps skip only
the intermediate value 3y+1, which is larger than the odd state y. -/
theorem accelerated_prefix_noncontractive_implies_standard_prefix
    {x N : Nat} (hacc : ∀ j≤N, x≤Accelerated.TcIter j x) :
    ∀ t≤N, x≤citer t x := by
  let clk : Nat → Nat := fun j => j + Accelerated.oddCount j x
  have clock_eq (j : Nat) : citer (clk j) x = Accelerated.TcIter j x := by
    simpa [clk] using (Accelerated.TcIter_eq_citer j x).symm
  have step (a : Nat) : citer (a+1) x = collatz (citer a x) := by rfl
  have step2 (a : Nat) : citer (a+2) x = collatz (collatz (citer a x)) := by
    have h : a+2=(a+1)+1 := by omega
    rw [h,step,step]
  have clock_step (j : Nat) :
      clk (j+1) = clk j +
        (if Accelerated.TcIter j x % 2 = 0 then 1 else 2) := by
    unfold clk
    rw [Accelerated.oddCount_succ]
    by_cases he : Accelerated.TcIter j x % 2 = 0 <;> simp [he] <;> omega
  have all (j : Nat) (hj : j≤N) : ∀ t≤clk j, x≤citer t x := by
    induction j with
    | zero =>
        intro t ht
        have hz : t=0 := by simp [clk,Accelerated.oddCount] at ht; omega
        subst t
        simp [citer]
    | succ j ih =>
        intro t ht
        have prev := ih (by omega)
        by_cases hprev : t≤clk j
        · exact prev t hprev
        · by_cases he : Accelerated.TcIter j x % 2 = 0
          · have hstep := clock_step j
            simp [he] at hstep
            have ht1 : t=clk j+1 := by omega
            have hjb : j+1≤N := by omega
            have hval := hacc (j+1) hjb
            have hstate : citer (clk j+1) x = Accelerated.TcIter (j+1) x := by
              rw [step (clk j),clock_eq]
              calc
                collatz (Accelerated.TcIter j x) = Accelerated.Tc (Accelerated.TcIter j x) :=
                  (Accelerated.Tc_eq_collatz_of_even he).symm
                _ = Accelerated.TcIter (j+1) x := (Accelerated.TcIter_succ j x).symm
            rw [ht1,hstate]
            exact hval
          · have ho : Accelerated.TcIter j x % 2 = 1 := by omega
            have hstep := clock_step j
            simp [he] at hstep
            have htcase : t=clk j+1 ∨ t=clk j+2 := by omega
            have hjb : j+1≤N := by omega
            have hval := hacc (j+1) hjb
            rcases htcase with ht1 | ht2
            · rw [ht1,step (clk j),clock_eq,CollatzIterate.collatz_odd ho]
              have hy := hacc j (by omega)
              omega
            · have hstate : citer (clk j+2) x = Accelerated.TcIter (j+1) x := by
                rw [step2 (clk j),clock_eq]
                calc
                  collatz (collatz (Accelerated.TcIter j x)) =
                      Accelerated.Tc (Accelerated.TcIter j x) :=
                    (Accelerated.Tc_eq_collatz_collatz_of_odd ho).symm
                  _ = Accelerated.TcIter (j+1) x :=
                    (Accelerated.TcIter_succ j x).symm
              rw [ht2,hstate]
              exact hval
  intro t ht
  exact all N (Nat.le_refl N) t (by dsimp [clk]; omega)

/-- The accelerated and standard clocks agree on the global property of never
dropping below the starting value. The forward implication inserts skipped odd
intermediate states; the reverse implication samples the standard orbit at the
exact accelerated clock. -/
theorem accelerated_never_below_iff_standard_never_below {x : Nat} :
    (∀ j, x ≤ Accelerated.TcIter j x) ↔ (∀ t, x ≤ citer t x) := by
  constructor
  · intro hacc t
    exact accelerated_prefix_noncontractive_implies_standard_prefix
      (N := t) (fun j _ => hacc j) t (Nat.le_refl t)
  · intro hstd j
    rw [Accelerated.TcIter_eq_citer]
    exact hstd (j + Accelerated.oddCount j x)

/-- Collatz convergence is equivalent to every start above 1 eventually
visiting a state strictly below that same start. The reverse direction is
well-founded descent on the starting value. -/
theorem collatz_iff_every_start_has_strict_drop :
    (∀ x : Nat, 0 < x → ∃ t, citer t x = 1) ↔
    (∀ x : Nat, 1 < x → ∃ t, citer t x < x) := by
  constructor
  · intro h x hx
    obtain ⟨t, ht⟩ := h x (by omega)
    exact ⟨t, by rw [ht]; omega⟩
  · intro h x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro hx
      by_cases hx1 : x = 1
      · subst x
        exact ⟨0, rfl⟩
      · obtain ⟨t, ht⟩ := h x (by omega)
        obtain ⟨s, hs⟩ := ih (citer t x) ht (CycleMinimal.citer_pos x hx t)
        exact ⟨s+t, (Accelerated.citer_add s t x).symm.trans hs⟩

/-- An individual start drops below itself in one clock exactly when it does
so in the other. Negating either existential gives the all-time lower bound,
which is equivalent across clocks. -/
theorem accelerated_drop_iff_standard_drop {x : Nat} :
    (∃ j, Accelerated.TcIter j x < x) ↔ (∃ t, citer t x < x) := by
  constructor
  · intro ⟨j, hj⟩
    by_contra hstd
    have hall : ∀ t, x ≤ citer t x := by
      intro t
      exact Nat.le_of_not_gt ((not_exists.mp hstd) t)
    have hacc :=
      accelerated_never_below_iff_standard_never_below (x := x) |>.mpr hall
    have h := hacc j
    omega
  · intro ⟨t, ht⟩
    by_contra hacc
    have hall : ∀ j, x ≤ Accelerated.TcIter j x := by
      intro j
      exact Nat.le_of_not_gt ((not_exists.mp hacc) j)
    have hstd :=
      accelerated_never_below_iff_standard_never_below (x := x) |>.mp hall
    have h := hstd t
    omega

/-- The global conjecture is equivalent to strict descent in the accelerated
clock at every start above one. -/
theorem collatz_iff_every_accelerated_start_has_strict_drop :
    (∀ x : Nat, 0 < x → ∃ t, citer t x = 1) ↔
    (∀ x : Nat, 1 < x → ∃ j, Accelerated.TcIter j x < x) := by
  rw [collatz_iff_every_start_has_strict_drop]
  constructor
  · intro h x hx
    exact (accelerated_drop_iff_standard_drop (x := x)).2 (h x hx)
  · intro h x hx
    exact (accelerated_drop_iff_standard_drop (x := x)).1 (h x hx)

/-- Josephus split descent and global accelerated-clock descent are equivalent.
Thus the unresolved universal obligation can be stated in either orbit language. -/
theorem accelerated_drop_iff_josephus_split_descent :
    (∀ x : Nat, 1 < x → ∃ j, Accelerated.TcIter j x < x) ↔
    (∀ x : Nat, 1 < x → ∀ k : Nat, 2 ^ k ∣ x + 1 →
      JnextC.jiter k x % 2 = 0 →
      ∃ s, citer s (JnextC.jiter k x / 2) < x) := by
  calc
    (∀ x : Nat, 1 < x → ∃ j, Accelerated.TcIter j x < x) ↔
        (∀ x : Nat, 0 < x → ∃ t, citer t x = 1) :=
      collatz_iff_every_accelerated_start_has_strict_drop.symm
    _ ↔
        (∀ x : Nat, 1 < x → ∀ k : Nat, 2 ^ k ∣ x + 1 →
          JnextC.jiter k x % 2 = 0 →
          ∃ s, citer s (JnextC.jiter k x / 2) < x) :=
      CollatzBridgeNoMeet.reaches_one_iff_split_descent

end JosephusCircleRecovery.CycleWordActualWindow

#print axioms JosephusCircleRecovery.CycleWordActualWindow.closed_word_actual_power_window
#print axioms JosephusCircleRecovery.CycleWordActualWindow.cycle_word_sum_lt_53_length
#print axioms JosephusCircleRecovery.CycleWordActualWindow.circle_check_cycle_density
#print axioms JosephusCircleRecovery.CycleWordActualWindow.circle_check_has_density_word
#print axioms JosephusCircleRecovery.CycleWordActualWindow.normalized_cycle_density_window
#print axioms JosephusCircleRecovery.CycleWordActualWindow.density_bound_alone_has_unbounded_nontrivial_words
#print axioms JosephusCircleRecovery.CycleWordActualWindow.cycle_word_sum_lt_665_389
#print axioms JosephusCircleRecovery.CycleWordActualWindow.fixed_odd_orbit_fits_some_circle_iff_bounded
#print axioms JosephusCircleRecovery.CycleWordActualWindow.fixed_odd_orbit_circle_iff_orbit_bounded
#print axioms JosephusCircleRecovery.CycleWordActualWindow.fixed_circle_forces_eventual_periodic
#print axioms JosephusCircleRecovery.CycleWordActualWindow.fixed_odd_circle_iff_eventually_periodic
#print axioms JosephusCircleRecovery.CycleWordActualWindow.collatz_iff_all_odd_eventually_periodic_and_cycle_clear
#print axioms JosephusCircleRecovery.CycleWordActualWindow.collatz_iff_all_odd_periodic_and_no_normalized_cycle_word
#print axioms JosephusCircleRecovery.CycleWordActualWindow.accelerated_prefix_noncontractive_implies_standard_prefix
#print axioms JosephusCircleRecovery.CycleWordActualWindow.firstSweepSeat_three_succ_eq_citer_two_of_odd
#print axioms JosephusCircleRecovery.CycleWordActualWindow.firstSweepSeat_three_succ_eq_three_collatz_of_even

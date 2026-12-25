import AffineMeeting
import ForwardSeatCycleBound
import CircleClockSystem
import ShortcutClockBarrier

/-! A direct drop and a clocked meeting with a smaller seed both transfer coverage
back to the starting seed. The induction uses the seed, not the clock or the circle size. -/
namespace JosephusCircleRecovery.CircleReduction

open CollatzIterate ChainReading

/-- All odd states on this orbit fit in some single circle. The initial
seed may be even; for an odd seed this is exactly the existing stay check. -/
def Fits (n : Nat) : Prop :=
  ∃ N, ∀ t, citer t n % 2 = 1 → firstSweepSeat 3 (citer t n) ≤ N

theorem fits_iff_stay {n : Nat} (odd : n % 2 = 1) :
    Fits n ↔ ∃ N, circleOddSeatStayCheck N n = true := by
  constructor <;> rintro ⟨N, h⟩
  · exact ⟨N, (circleOddSeatStayCheck_iff odd).mpr h⟩
  · exact ⟨N, (circleOddSeatStayCheck_iff odd).mp h⟩

/-- Pull back the common tail and enlarge its circle by the actual prefix capacity. -/
theorem fits_of_meeting {n m a b : Nat} (meet : citer a n = citer b m)
    (covered : Fits m) : Fits n := by
  obtain ⟨N, hm⟩ := covered
  have tail := ((circleOddOrbitFit_add_iff (a := b)).mp hm).2
  rw [← meet] at tail
  exact ⟨max N (circleOddPrefixCapacity n a),
    (circleOddOrbitFit_add_iff (a := a)).mpr
      ⟨le_max_right _ _, fun t odd => (tail t odd).trans (le_max_left _ _)⟩⟩

def Reduces (n m : Nat) : Prop :=
  0 < m ∧ m < n ∧ ∃ a b, citer a n = citer b m

theorem reduces_of_descent {n t : Nat} (pos : 0 < citer t n) (drop : citer t n < n) :
    Reduces n (citer t n) :=
  ⟨pos, drop, t, 0, rfl⟩

theorem reduces_of_affine {c : AffineMeeting.Certificate} (checked : c.check = true)
    (q : Nat) : Reduces (c.large.eval q) (c.small.eval q) := by
  obtain ⟨pos, smaller, _, meet⟩ := c.sound checked q
  exact ⟨pos, smaller, c.left.length, c.right.length, meet⟩

/-- A single concrete meeting whose gain order is compatible gives a
well-founded reduction for every member of its balanced affine family. -/
theorem reduces_of_liftMeeting {n m a b : Nat}
    (pos : 0 < m) (small : m < n) (clocks : a ≠ b) (hit : citer a n = citer b m)
    (gain : 3^countOdd a n * 2^countEven b m ≤ 3^countOdd b m * 2^countEven a n)
    (q : Nat) :
    Reduces ((AffineMeeting.liftMeeting n m a b).large.eval q)
      ((AffineMeeting.liftMeeting n m a b).small.eval q) :=
  reduces_of_affine (AffineMeeting.liftMeeting_check_of_gain pos small clocks hit gain) q

theorem fits_of_reduces {n m : Nat} (reduce : Reduces n m) (covered : Fits m) : Fits n := by
  obtain ⟨_, _, a, b, meet⟩ := reduce
  exact fits_of_meeting meet covered

/-- Isolate the remaining universal obligation: each positive seed must either
come with a coverage proof or reduce to a smaller positive seed. -/
theorem global_fits_of_step
    (step : ∀ n, 0 < n → Fits n ∨ ∃ m, Reduces n m) :
    ∀ n, 0 < n → Fits n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro pos
    rcases step n pos with covered | ⟨m, reduce⟩
    · exact covered
    · exact fits_of_reduces reduce (ih m reduce.2.1 reduce.1)

/-- The proof above does not supply its universal premise. In fact, no single
pair of clock bounds works for the reduction alternative on all odd seeds. -/
theorem bounded_clock_reductions_fail (A B : Nat) :
    ∃ n > 1, n % 2 = 1 ∧
      ¬ ∃ m, 0 < m ∧ m < n ∧ ∃ a ≤ A, ∃ b ≤ B, citer a n = citer b m := by
  obtain ⟨n, hn, odd, noMeeting⟩ := ShortcutClockBarrier.no_uniform_standard_clocks A B
  refine ⟨n, hn, odd, ?_⟩
  rintro ⟨m, _, hm, a, ha, b, hb, meet⟩
  exact noMeeting a ha b hb m hm meet

/-- For a competing orbit meeting an all-odd shortcut prefix from a multiple
of three, the earlier odd spike costs a seat. Its following even spike does not. -/
theorem competing_prefix_capacity_lower_bound {a b n m : Nat}
    (small : m < n) (dyadic : 2 ^ a ∣ n + 1) (triadic : n % 3 = 0)
    (meet : (CollatzShortcut.step^[a]) n = (CollatzShortcut.step^[b]) m) :
    6 * n + 1 ≤ circleOddSeatSegmentCapacity m (b + CollatzShortcut.stepOddCount b m) := by
  obtain ⟨t, beforeEnd, odd, high, _⟩ :=
    ShortcutClockBarrier.smaller_meeting_standard_spike small dyadic triadic meet
  unfold circleOddSeatSegmentCapacity
  have cap := Finset.le_sup
    (f := fun i ↦ if citer i m % 2 = 1 then firstSweepSeat 3 (citer i m) else 0)
    (Finset.mem_range.mpr (by omega :
      t < b + CollatzShortcut.stepOddCount b m + 1))
  rw [if_pos odd] at cap
  have seat : 6 * n + 1 ≤ firstSweepSeat 3 (citer t m) := by
    unfold firstSweepSeat
    omega
  exact seat.trans cap

/-- The sharp capacity obstruction for these smaller-orbit meetings. -/
theorem competing_prefix_capacity_sharp_lower_bound {a b n m : Nat}
    (small : m < n) (dyadic : 2 ^ a ∣ n + 1) (triadic : n % 3 = 0)
    (meet : (CollatzShortcut.step^[a]) n = (CollatzShortcut.step^[b]) m) :
    8 * n + 1 ≤ circleOddSeatSegmentCapacity m (b + CollatzShortcut.stepOddCount b m) := by
  obtain ⟨t, beforeEnd, odd, high⟩ :=
    ShortcutClockBarrier.smaller_meeting_odd_height small dyadic triadic meet
  have seat : 8 * n + 1 ≤ firstSweepSeat 3 (citer t m) := by
    unfold firstSweepSeat
    omega
  unfold circleOddSeatSegmentCapacity
  have cap := Finset.le_sup
    (f := fun i ↦ if citer i m % 2 = 1 then firstSweepSeat 3 (citer i m) else 0)
    (Finset.mem_range.mpr (by omega :
      t < b + CollatzShortcut.stepOddCount b m + 1))
  rw [if_pos odd] at cap
  exact seat.trans cap

/-- Attainment at the exact meeting `111 → 167 ← 47` (clocks 1 and 22
in shortcut time). This computes the entire relevant odd-seat prefix. -/
theorem competing_prefix_capacity_sharp_fixture :
    (CollatzShortcut.step^[1]) 111 = (CollatzShortcut.step^[22]) 47 ∧
      circleOddSeatSegmentCapacity 47 (22 + CollatzShortcut.stepOddCount 22 47) =
        8 * 111 + 1 := by decide

/-- Using the exact standard clock, no rounding or extra seat is needed
in the smaller prefix's capacity bound. -/
theorem standard_competing_prefix_capacity_lower_bound {a t b n m : Nat}
    (small : m < n) (dyadic : 2 ^ a ∣ n + 1) (triadic : n % 3 = 0)
    (within : t ≤ 2 * a) (meet : citer t n = citer b m) :
    8 * n + 1 ≤ circleOddSeatSegmentCapacity m b := by
  obtain ⟨u, ub, odd, high⟩ :=
    ShortcutClockBarrier.smaller_standard_meeting_odd_height small dyadic triadic within meet
  have seat : 8 * n + 1 ≤ firstSweepSeat 3 (citer u m) := by
    unfold firstSweepSeat
    omega
  unfold circleOddSeatSegmentCapacity
  have cap := Finset.le_sup
    (f := fun i ↦ if citer i m % 2 = 1 then firstSweepSeat 3 (citer i m) else 0)
    (Finset.mem_range.mpr (by omega : u < b + 1))
  rw [if_pos odd] at cap
  exact seat.trans cap

/-- A finite-circle meeting retains both original clocks; the required seat
obstruction applies directly at its stage. -/
theorem standard_meeting_stage_lower_bound (p q : CircleClockSystem.Path) {N a : Nat}
    (small : q.source < p.source) (dyadic : 2 ^ a ∣ p.source + 1)
    (triadic : p.source % 3 = 0) (within : p.clock ≤ 2 * a)
    (meet : CircleClockSystem.Meeting p q N) : 8 * p.source + 1 ≤ N := by
  obtain ⟨target, hp, hq, cap⟩ := (CircleClockSystem.meeting_iff p q N).mp meet
  have eq : citer p.clock p.source = citer q.clock q.source :=
    hp.trans (target.trans hq.symm)
  exact (standard_competing_prefix_capacity_lower_bound small dyadic triadic within eq).trans
    ((le_max_right p.capacity q.capacity).trans cap)

/-- With an even common endpoint, the left prefix can stop inside an odd
shortcut and still attain the capacity bound at the original right clock. -/
theorem standard_sharp_interior_fixture :
    citer 1 111 = citer 36 47 ∧
      circleOddSeatSegmentCapacity 47 36 = 8 * 111 + 1 := by decide

section SharpCapacityFamily

open AffineMeeting

private def start : Form := ⟨9565938,111⟩
private def rival : Form := ⟨4194304,47⟩
private def peak : Form := ⟨51018336,593⟩

private def shortWord : List Bool := [true, false]
private def rivalWord : List Bool := [true, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, false, true, false, false, false]
private def witness : Certificate := ⟨start,rival,shortWord,rivalWord⟩

/-- The sharp seat bound is attained for an unbounded affine family,
at exact standard clocks 2 and 37. The constants are certified by replaying
every step and checking the maximum of all odd-state affine forms. -/
theorem sharp_capacity_family (q : Nat) :
    0 < rival.eval q ∧ rival.eval q < start.eval q ∧
    citer 2 (start.eval q) = citer 37 (rival.eval q) ∧
    circleOddSeatSegmentCapacity (rival.eval q) 37 = 8 * start.eval q + 1 := by
  obtain ⟨pos, lt, _, join⟩ := Certificate.sound (c := witness) (by decide) q
  change 0 < rival.eval q at pos
  change rival.eval q < start.eval q at lt
  change citer 2 (start.eval q) = citer 37 (rival.eval q) at join
  refine ⟨pos, lt, join, le_antisymm ?_ ?_⟩
  · unfold circleOddSeatSegmentCapacity
    apply Finset.sup_le_iff.mpr
    intro i hi
    by_cases p : citer i (rival.eval q) % 2 = 1
    · rw [if_pos p]
      have clock : i ≤ rivalWord.length := by
        change i ≤ 37
        have := Finset.mem_range.mp hi
        omega
      have h := oddHeightCheck_sound (u := peak) (f := rival) (w := rivalWord) (by decide) q i clock p
      unfold firstSweepSeat
      dsimp [Form.eval, start, peak] at h ⊢
      omega
    · simp [p]
  · have reached := replay_sound (f := rival) (g := peak) (w := rivalWord.take 30) (by decide) q
    change citer 30 (rival.eval q) = peak.eval q at reached
    have odd : peak.eval q % 2 = 1 := by dsimp [Form.eval, peak]; omega
    have seat : firstSweepSeat 3 (peak.eval q) = 8 * start.eval q + 1 := by
      unfold firstSweepSeat
      dsimp [Form.eval, start, peak]
      omega
    unfold circleOddSeatSegmentCapacity
    have h := Finset.le_sup (f := fun i ↦ if citer i (rival.eval q) % 2 = 1 then
        firstSweepSeat 3 (citer i (rival.eval q)) else 0)
      (Finset.mem_range.mpr (by decide : 30 < 37 + 1))
    rw [reached, if_pos odd, seat] at h
    exact h

end SharpCapacityFamily

section ScreenedCoverage

open Accelerated

/-- A lower bound on a forward minimum avoiding one applies to the
minimum of any orbit that avoids one, not just the minimum of a cycle. -/
theorem reaches_one_below_screened_floor {M n : Nat} (pos : 0 < n) (small : n < M)
    (screen : ∀ x, 0 < x → (∀ j, x ≤ TcIter j x) → (∀ j, TcIter j x ≠ 1) → M ≤ x) :
    ∃ t, citer t n = 1 := by
  classical
  by_contra! none
  have h : ∃ m, ∃ i, TcIter i n = m := ⟨n, 0, rfl⟩
  let m := Nat.find h
  obtain ⟨i, hit⟩ := Nat.find_spec h
  change TcIter i n = m at hit
  have below : m ≤ n := Nat.find_min' h ⟨0, rfl⟩
  have mp : 0 < m := by
    rw [← hit, TcIter_eq_citer]
    exact CycleMinimal.citer_pos n pos _
  have least (j : Nat) : m ≤ TcIter j m := by
    apply Nat.find_min' h
    exact ⟨i + j, by rw [TcIter_add_bridge, hit]⟩
  have avoids (j : Nat) : TcIter j m ≠ 1 := by
    rw [← hit, ← TcIter_add_bridge, TcIter_eq_citer]
    exact none _
  exact (Nat.not_le_of_gt (lt_of_le_of_lt below small)) (screen m mp least avoids)

/-- A screened finite range is forbidden to every orbit avoiding one,
at every standard time, including interior states of odd shortcuts. -/
theorem screened_floor_along_orbit_avoiding_one {M : Nat}
    (screen : ∀ x, 0 < x → (∀ j, x ≤ TcIter j x) → (∀ j, TcIter j x ≠ 1) → M ≤ x)
    {n : Nat} (pos : 0 < n) (no : ∀ t, citer t n ≠ 1) :
    ∀ t, M ≤ citer t n := by
  intro t
  by_contra! small
  obtain ⟨u, hit⟩ := reaches_one_below_screened_floor (CycleMinimal.citer_pos n pos t) small screen
  exact no (t + u) (by rw [CollatzLeastCounterexample.citer_add, hit])

theorem reaches_one_below_330752 {n : Nat} (pos : 0 < n) (small : n < 330752) :
    ∃ t, citer t n = 1 :=
  reaches_one_below_screened_floor pos small (fun _ => forward_minimum_avoiding_one_floor330752)

/-- A finite standard path to one supplies a fixed covering circle for its
entire orbit, using exact common-tail coverage. -/
theorem fits_of_reaches_one {n t : Nat} (reach : citer t n = 1) : Fits n := by
  have one : Fits 1 := (fits_iff_stay (by decide : 1 % 2 = 1)).mpr ⟨1, by decide⟩
  exact fits_of_meeting (a := t) (b := 0) (m := 1) reach one

/-- A screened floor certifies circle coverage for every positive seed
below it, without assuming that the trajectory is periodic. -/
theorem fits_below_screened_floor {M : Nat}
    (screen : ∀ x, 0 < x → (∀ j, x ≤ TcIter j x) → (∀ j, TcIter j x ≠ 1) → M ≤ x)
    {n : Nat} (pos : 0 < n) (small : n < M) : Fits n := by
  obtain ⟨t, hit⟩ := reaches_one_below_screened_floor pos small screen
  exact fits_of_reaches_one hit

theorem fits_below_330752 {n : Nat} (pos : 0 < n) (small : n < 330752) : Fits n :=
  fits_below_screened_floor (fun _ => forward_minimum_avoiding_one_floor330752) pos small

end ScreenedCoverage

end JosephusCircleRecovery.CircleReduction

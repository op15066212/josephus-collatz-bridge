import CircleClockSystem
import CollatzBridgeNoMeet

open ChainReading CollatzIterate JosephusCircleRecovery

namespace OddMeetingCapacity

abbrev cap := circleOddSeatSegmentCapacity

private theorem step_add (a b n : Nat) :
    citer (a+b) n = citer b (citer a n) :=
  CollatzLeastCounterexample.citer_add a b n

theorem capacity_iff (n a N : Nat) :
    cap n a ≤ N ↔
      ∀ i ≤ a, citer i n % 2 = 1 → firstSweepSeat 3 (citer i n) ≤ N := by
  unfold cap circleOddSeatSegmentCapacity
  rw [Finset.sup_le_iff]
  constructor
  · intro h i hi ho
    simpa only [ho, ite_true] using h i (Finset.mem_range.mpr (by omega))
  · intro h i hi
    have le : i ≤ a := by have := Finset.mem_range.mp hi; omega
    by_cases odd : citer i n % 2 = 1
    · simpa only [odd, ite_true] using h i le odd
    · simp [odd]

theorem capacity_mono (n : Nat) {a b : Nat} (h : a ≤ b) : cap n a ≤ cap n b :=
  (capacity_iff n a _).mpr fun i hi =>
    (capacity_iff n b _).mp le_rfl i (hi.trans h)

theorem capacity_add (n a b : Nat) :
    cap n (a+b) = max (cap n a) (cap (citer a n) b) := by
  have all (N : Nat) : cap n (a+b) ≤ N ↔
      max (cap n a) (cap (citer a n) b) ≤ N := by
    simp only [max_le_iff, capacity_iff]
    constructor
    · intro h
      refine ⟨fun i le => h i (by omega), ?_⟩
      intro j hj ho
      rw [← step_add] at ho ⊢
      exact h (a+j) (by omega) ho
    · rintro ⟨prefixBound, suffixBound⟩ i hi ho
      by_cases pre : i ≤ a
      · exact prefixBound i pre ho
      · have split : a+(i-a) = i := by omega
        rw [← split, step_add] at ho ⊢
        exact suffixBound (i-a) (by omega) ho
  exact le_antisymm ((all _).mpr le_rfl) ((all _).mp le_rfl)

private theorem seat_mono {x y : Nat} (h : x ≤ y) :
    firstSweepSeat 3 x ≤ firstSweepSeat 3 y := by
  unfold firstSweepSeat
  omega

/-- An even endpoint of an odd-start prefix is no higher than the
odd transition which began its final even run. -/
private theorem even_endpoint_bound {n : Nat} (no : n % 2 = 1) (a : Nat)
    (he : citer a n % 2 = 0) :
    ∃ i ≤ a, citer i n % 2 = 1 ∧ citer a n ≤ 3*citer i n+1 := by
  induction a with
  | zero =>
    change n % 2 = 0 at he
    omega
  | succ a ih =>
    rcases Nat.mod_two_eq_zero_or_one (citer a n) with prior | prior
    · obtain ⟨i, hi, oi, bound⟩ := ih prior
      refine ⟨i, by omega, oi, ?_⟩
      change collatz (citer a n) ≤ _
      rw [collatz_even prior]
      omega
    · refine ⟨a, by omega, prior, ?_⟩
      change collatz (citer a n) ≤ _
      rw [collatz_odd prior]

private theorem no_odd_nonincreasing (v t : Nat)
    (no : ∀ j < t, citer j v % 2 = 0) : citer t v ≤ v := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    have bound := ih (fun j hj => no j (by omega))
    change collatz (citer t v) ≤ v
    rw [collatz_even (no t (by omega))]
    omega

private theorem first_odd_after_even {v : Nat} (vp : 0 < v) (even : v % 2 = 0) :
    ∃ t, citer t v % 2 = 1 ∧ citer t v ≤ v/2 ∧ cap v t = firstSweepSeat 3 (citer t v) := by
  let h := circleCycle_hits_odd v vp
  let t := Nat.find h
  have ho := Nat.find_spec h
  have pre (j : Nat) (hj : j < t) : citer j v % 2 = 0 := by
    have hn := Nat.find_min h hj
    omega
  have tp : 0 < t := by
    by_contra! no
    have z : t = 0 := by omega
    change citer t v % 2 = 1 at ho
    rw [z] at ho
    change v % 2 = 1 at ho
    omega
  have small : citer t v ≤ v/2 := by
    have z : t = 1+(t-1) := by omega
    have le := no_odd_nonincreasing (collatz v) (t-1) (by
      intro j hj
      have q := pre (1+j) (by omega)
      rwa [step_add] at q)
    rw [collatz_even even] at le
    conv_lhs => rw [z, step_add]
    change citer (t-1) (collatz v) ≤ v/2
    rw [collatz_even even]
    exact le
  refine ⟨t, ho, small, le_antisymm ?_ ?_⟩
  · apply (capacity_iff v t _).mpr
    intro i hi oi
    have eq : i = t := by
      by_contra neq
      have h0 := pre i (by omega)
      omega
    rw [eq]
  · exact (capacity_iff v t _).mp le_rfl t le_rfl ho

/-- Two standard prefixes from odd seeds can meet at an odd state in
the same joint seat capacity. The new clocks need not be bounded by
the clocks of the original certificate. -/
theorem exists_odd_meeting_same_capacity {n m : Nat}
    (no : n % 2 = 1) (mo : m % 2 = 1) (a b N : Nat)
    (an : cap n a ≤ N) (bm : cap m b ≤ N)
    (h : citer a n = citer b m) :
    ∃ i j, citer i n = citer j m ∧ citer i n % 2 = 1 ∧
      cap n i ≤ N ∧ cap m j ≤ N := by
  induction a generalizing b with
  | zero => exact ⟨0, b, h, no, an, bm⟩
  | succ a ih =>
    rcases Nat.mod_two_eq_zero_or_one (citer (a+1) n) with he | ho
    · cases b with
      | zero =>
        change citer (a+1) n = m at h
        rw [h, mo] at he
        contradiction
      | succ b =>
        by_cases eq : citer a n = citer b m
        · exact ih b ((capacity_mono n (Nat.le_succ a)).trans an)
            ((capacity_mono m (Nat.le_succ b)).trans bm) eq
        · have matchStep : collatz (citer a n) = collatz (citer b m) := h
          let v := citer (a+1) n
          have vp : 0 < v := CycleMinimal.citer_pos n (by omega) _
          obtain ⟨t, odd, small, cost⟩ := first_odd_after_even vp he
          have newCost : cap v t ≤ N := by
            rw [cost]
            have left (even : citer a n % 2 = 0) : firstSweepSeat 3 (citer t v) ≤ N := by
              obtain ⟨i, hi, io, bound⟩ := even_endpoint_bound no a even
              have hv : citer a n = 2*v := by
                have p : collatz (citer a n) = v := rfl
                rw [collatz_even even] at p
                omega
              have pos := CycleMinimal.citer_pos n (by omega) i
              exact (seat_mono (by omega : citer t v ≤ citer i n)).trans
                ((capacity_iff n (a+1) N).mp an i (by omega) io)
            have right (even : citer b m % 2 = 0) : firstSweepSeat 3 (citer t v) ≤ N := by
              obtain ⟨i, hi, io, bound⟩ := even_endpoint_bound mo b even
              have hv : citer b m = 2*v := by
                change v = collatz (citer b m) at h
                rw [collatz_even even] at h
                omega
              have pos := CycleMinimal.citer_pos m (by omega) i
              exact (seat_mono (by omega : citer t v ≤ citer i m)).trans
                ((capacity_iff m (b+1) N).mp bm i (by omega) io)
            rcases Nat.mod_two_eq_zero_or_one (citer a n) with ae | ao
            · exact left ae
            · rcases Nat.mod_two_eq_zero_or_one (citer b m) with be | bo
              · exact right be
              · rw [collatz_odd ao, collatz_odd bo] at matchStep
                exact (eq (by omega)).elim
          refine ⟨a+1+t, b+1+t, ?_, ?_, ?_, ?_⟩
          · rw [step_add (a+1) t n, step_add (b+1) t m, h]
          · rw [step_add]
            exact odd
          · rw [capacity_add, max_le_iff]
            exact ⟨an, newCost⟩
          · rw [capacity_add, max_le_iff, ← h]
            exact ⟨bm, newCost⟩
    · exact ⟨a+1, b, h, ho, an, bm⟩

open CircleClockSystem

/-- An integer meeting with a joint odd-seat budget is precisely a
meeting in the circle at that capacity, retaining the two odd seeds. -/
theorem circle_meeting_iff_standard_budget {n m N : Nat}
    (no : n % 2 = 1) (mo : m % 2 = 1) :
    (∃ p q : Path, p.source = n ∧ q.source = m ∧ Meeting p q N) ↔
      ∃ i j, citer i n = citer j m ∧ cap n i ≤ N ∧ cap m j ≤ N := by
  constructor
  · rintro ⟨p,q,pn,qm,meet⟩
    obtain ⟨e,pa,qa,both⟩ := (meeting_iff p q N).mp meet
    have h : citer p.clock n = citer q.clock m := by
      rw [← pn, ← qm]
      exact pa.trans (e.trans qa.symm)
    obtain ⟨pc,qc⟩ := max_le_iff.mp both
    exact ⟨p.clock,q.clock,h,pn ▸ pc,qm ▸ qc⟩
  · rintro ⟨i,j,meet,pi,qj⟩
    obtain ⟨i,j,h,odd,a,b⟩ := exists_odd_meeting_same_capacity no mo i j N pi qj meet
    let p : Path := ⟨n,citer i n,i,no,odd⟩
    let q : Path := ⟨m,citer j m,j,mo,h ▸ odd⟩
    exact ⟨p,q,rfl,rfl,(meeting_iff p q N).mpr ⟨h,rfl,rfl,max_le_iff.mpr ⟨a,b⟩⟩⟩

/-- A returning segment has the same minimal capacity at every
positive repetition, with no extra boundary seat. -/
theorem capacity_repeat {r a : Nat} (ret : citer a r = r) (k : Nat) :
    cap r ((k+1)*a) = cap r a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have split : (k+1+1)*a = a+(k+1)*a := by ring
    rw [split, capacity_add, ret, ih, max_self]

/-- A cheaper even seed can be replaced by its first odd state.
If the meeting precedes that state, following the even suffix uses no
more capacity: its first odd value is below the original odd seed. -/
theorem smaller_positive_meeting_to_circle {n m a b N : Nat}
    (no : n % 2 = 1) (mp : 0 < m) (lt : m < n)
    (an : cap n a ≤ N) (bm : cap m b ≤ N)
    (meet : citer a n = citer b m) :
    ∃ p q : Path, p.source = n ∧ q.source < n ∧ Meeting p q N := by
  let h := circleCycle_hits_odd m mp
  let t := Nat.find h
  let r := citer t m
  have ro : r % 2 = 1 := Nat.find_spec h
  have pre (j : Nat) (hj : j < t) : citer j m % 2 = 0 := by
    have notOdd := Nat.find_min h hj
    omega
  have small : r ≤ m := no_odd_nonincreasing m t pre
  have rn := lt_of_le_of_lt small lt
  have enough : firstSweepSeat 3 r ≤ N :=
    (seat_mono rn.le).trans ((capacity_iff n a N).mp an 0 (Nat.zero_le _) no)
  by_cases late : t ≤ b
  · have bb : t+(b-t) = b := by omega
    have rcap : cap r (b-t) ≤ N := by
      have new := bm
      rw [← bb, capacity_add, max_le_iff] at new
      exact new.2
    have eq : citer a n = citer (b-t) r := by
      calc
        citer a n = citer b m := meet
        _ = citer (t+(b-t)) m := congrArg (fun clock => citer clock m) bb.symm
        _ = citer (b-t) r := step_add t (b-t) m
    obtain ⟨p,q,ps,qs,meeting⟩ := (circle_meeting_iff_standard_budget no ro).mpr
      ⟨a,b-t,eq,an,rcap⟩
    exact ⟨p,q,ps,qs ▸ rn,meeting⟩
  · let d := t-b
    have split : b+d = t := by dsimp [d]; omega
    have finish : citer (a+d) n = r := by
      rw [step_add, meet, ← step_add, split]
    have side : cap (citer b m) d ≤ N := by
      apply (capacity_iff _ _ _).mpr
      intro j hi odd
      have isEnd : j = d := by
        by_contra diff
        have even := pre (b+j) (by omega)
        rw [step_add] at even
        omega
      rw [isEnd, ← step_add, split]
      exact enough
    have endcap : cap n (a+d) ≤ N := by
      rw [capacity_add, meet, max_le_iff]
      exact ⟨an,side⟩
    have rootcap : cap r 0 ≤ N := by
      apply (capacity_iff _ _ _).mpr
      intro j hj _
      have zero : j = 0 := by omega
      subst j
      exact enough
    obtain ⟨p,q,ps,qs,meeting⟩ := (circle_meeting_iff_standard_budget no ro).mpr
      ⟨a+d,0,finish,endcap,rootcap⟩
    exact ⟨p,q,ps,qs ▸ rn,meeting⟩

/-- The resulting circle reduction is sufficient and necessary if
postulated for every odd seed greater than one. Existence of these
reductions is the remaining universal premise, not a corollary. -/
theorem collatz_iff_exhaustive_circle_meetings :
    (∀ n : Nat, 0 < n → ∃ t, citer t n = 1) ↔
      ∀ n : Nat, 1 < n → n % 2 = 1 →
        ∃ (N : Nat) (p q : Path), p.source = n ∧ q.source < n ∧ Meeting p q N := by
  constructor
  · intro total n bn odd
    obtain ⟨t, stop⟩ := total n (by omega)
    let N := max (cap n t) (cap 1 0)
    obtain ⟨p,q,pn,qn,h⟩ := smaller_positive_meeting_to_circle odd (by decide : 0 < 1)
      bn (le_max_left .. : cap n t ≤ N) (le_max_right .. : cap 1 0 ≤ N) stop
    exact ⟨N,p,q,pn,qn,h⟩
  · intro reduce n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro pos
      by_cases one : n = 1
      · subst n
        exact ⟨0, rfl⟩
      · rcases Nat.mod_two_eq_zero_or_one n with even | odd
        · have smaller : n/2 < n := by omega
          obtain ⟨t, h⟩ := ih (n/2) smaller (by omega)
          refine ⟨1+t, ?_⟩
          rw [step_add]
          change citer t (collatz n) = 1
          rwa [collatz_even even]
        · obtain ⟨N,p,q,pn,smaller,meet⟩ := reduce n (by omega) odd
          obtain ⟨target, hp, hq, _⟩ := (meeting_iff p q N).mp meet
          have mpos : 0 < q.source := by have := q.sourceOdd; omega
          have same : citer p.clock n = citer q.clock q.source := by
            rw [← pn]
            exact hp.trans (target.trans hq.symm)
          exact CollatzBridgeNoMeet.reaches_one_of_common_iterate n q.source p.clock q.clock
            same (ih q.source smaller mpos)


theorem replay_clock_need :
    citer 1 3 = 10 ∧ citer 3 13 = 10 ∧
    (∀ (i : Fin 2) (j : Fin 4), ¬ (citer i.val 3 = citer j.val 13 ∧ citer i.val 3 % 2 = 1)) ∧
    citer 2 3 = 5 ∧ citer 4 13 = 5 ∧
    max (cap 3 1) (cap 13 3) = max (cap 3 2) (cap 13 4) := by decide


end OddMeetingCapacity
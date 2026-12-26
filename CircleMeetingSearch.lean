import OddMeetingCapacity

/-! Completeness of finite odd-circle meeting scans at any fixed capacity. -/
open CollatzIterate JosephusCircleRecovery JosephusCircleRecovery.CircleClockSystem OddMeetingCapacity

namespace CircleMeetingSearch

/-- The envelope horizon retains a representative of each state of
any prefix that fits the given capacity. -/
theorem representative_at_horizon {n N t : Nat} (odd : n % 2 = 1)
    (fits : cap n t ≤ N) :
    ∃ u ≤ circleOddSeatEnvelopeHorizon N,
      citer u n = citer t n ∧ cap n u ≤ N := by
  let H := circleOddSeatEnvelopeHorizon N
  by_cases short : t ≤ H
  · exact ⟨t,short,rfl,fits⟩
  · have pref : ∀ i ≤ H, citer i n % 2 = 1 → ChainReading.firstSweepSeat 3 (citer i n) ≤ N :=
      fun i hi => (capacity_iff n t N).mp fits i (by omega)
    obtain ⟨i,j,ij,jH,eq⟩ := circleOddSeatPrefix_envelope_repeat odd pref
    obtain ⟨u,uj,he⟩ := circleRepeat_representative ij eq t
    have uH : u ≤ H := (Nat.le_of_lt uj).trans jH
    exact ⟨u,uH,he,(capacity_mono n (show u ≤ t by omega)).trans fits⟩

def horizonClocks (N : Nat) : List Nat := List.range (circleOddSeatEnvelopeHorizon N + 1)

def boundedCircleMeeting (N n m : Nat) : Bool :=
  (horizonClocks N).any fun i =>
    (horizonClocks N).any fun j =>
      decide (citer i n = citer j m ∧ cap n i ≤ N ∧ cap m j ≤ N)

theorem boundedCircleMeeting_iff {n m N : Nat}
    (no : n % 2 = 1) (mo : m % 2 = 1) :
    boundedCircleMeeting N n m = true ↔
      ∃ p q : Path, p.source = n ∧ q.source = m ∧ Meeting p q N := by
  rw [circle_meeting_iff_standard_budget no mo]
  simp only [boundedCircleMeeting, horizonClocks, List.any_eq_true, List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨i, _, j, _, eq, ni, mj⟩
    exact ⟨i,j,eq,ni,mj⟩
  · rintro ⟨i,j,eq,ni,mj⟩
    obtain ⟨i',hi,ei,ni'⟩ := representative_at_horizon no ni
    obtain ⟨j',hj,ej,mj'⟩ := representative_at_horizon mo mj
    exact ⟨i',by omega,j',by omega,ei.trans (eq.trans ej.symm),ni',mj'⟩

/-- No smaller seed is skipped: the finite seed catalogue uses all
positive odd seeds below n, and finite clocks computed from N alone. -/
def boundedSmallerCircleMeeting (N n : Nat) : Bool :=
  (List.range n).any fun m => decide (m % 2 = 1) && boundedCircleMeeting N n m

theorem boundedSmallerCircleMeeting_iff {N n : Nat} (no : n % 2 = 1) :
    boundedSmallerCircleMeeting N n = true ↔
      ∃ p q : Path, p.source = n ∧ q.source < n ∧ Meeting p q N := by
  simp only [boundedSmallerCircleMeeting, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨m, lt, mo, accepted⟩
    obtain ⟨p,q,pn,qm,h⟩ := (boundedCircleMeeting_iff no mo).mp accepted
    exact ⟨p,q,pn,qm ▸ lt,h⟩
  · rintro ⟨p,q,pn,lt,h⟩
    exact ⟨q.source,lt,q.sourceOdd,(boundedCircleMeeting_iff no q.sourceOdd).mpr
      ⟨p,q,pn,rfl,h⟩⟩

/-- The checker is unconditionally correct at each given capacity.
The global conjecture would still require an accepting capacity for
every odd seed greater than one. -/
theorem collatz_iff_exhaustive_capacity_search :
    (∀ n : Nat, 0 < n → ∃ t, citer t n = 1) ↔
      ∀ n : Nat, 1 < n → n % 2 = 1 → ∃ N, boundedSmallerCircleMeeting N n = true := by
  rw [collatz_iff_exhaustive_circle_meetings]
  constructor
  · intro full n gt no
    obtain ⟨N,p,q,pn,smaller,eq⟩ := full n gt no
    exact ⟨N,(boundedSmallerCircleMeeting_iff no).mpr ⟨p,q,pn,smaller,eq⟩⟩
  · intro full n gt no
    obtain ⟨N,h⟩ := full n gt no
    obtain ⟨p,q,pn,smaller,eq⟩ := (boundedSmallerCircleMeeting_iff no).mp h
    exact ⟨N,p,q,pn,smaller,eq⟩

theorem budget_fixtures :
    boundedCircleMeeting 18 13 3 = false ∧
    boundedCircleMeeting 19 13 3 = true ∧
    boundedSmallerCircleMeeting 3 3 = false ∧
    boundedSmallerCircleMeeting 7 3 = true := by decide


end CircleMeetingSearch
namespace CircleMeetingSearch
open ChainReading

def fitsState (N x : Nat) : Bool :=
  decide (x % 2 = 1 → firstSweepSeat 3 x ≤ N)

/-- Scan the standard orbit once, recording every state before the first
unaffordable odd seat. Even states do not consume seats. -/
def scanUntilExit (N : Nat) : Nat → Nat → List Nat
  | 0, x => if fitsState N x then [x] else []
  | k+1, x => if fitsState N x then x :: scanUntilExit N k (collatz x) else []

private theorem shift (t n : Nat) :
    citer (t+1) n = citer t (collatz n) := by
  rw [Nat.add_comm, CollatzLeastCounterexample.citer_add]
  rfl

theorem mem_scanUntilExit_iff (N k n x : Nat) :
    x ∈ scanUntilExit N k n ↔ ∃ t ≤ k, citer t n = x ∧ cap n t ≤ N := by
  induction k generalizing n x with
  | zero =>
    constructor
    · intro h
      by_cases fit : fitsState N n = true
      · have eq : x = n := by simpa [scanUntilExit, fit] using h
        subst x
        refine ⟨0, Nat.le_refl _, rfl, (capacity_iff n 0 N).mpr ?_⟩
        intro i hi
        have z : i = 0 := by omega
        subst i
        exact of_decide_eq_true fit
      · simp [scanUntilExit, fit] at h
    · rintro ⟨t, ht, eq, fit⟩
      have z : t = 0 := by omega
      subst t
      change n = x at eq
      subst x
      have yes : fitsState N n = true :=
        decide_eq_true ((capacity_iff n 0 N).mp fit 0 le_rfl)
      simp [scanUntilExit, yes]
  | succ k ih =>
    by_cases fit : fitsState N n = true
    · simp only [scanUntilExit, fit, ite_true, List.mem_cons, ih]
      constructor
      · rintro (same | ⟨t, bound, eq, st⟩)
        · subst x
          refine ⟨0, Nat.zero_le _, rfl, (capacity_iff n 0 N).mpr ?_⟩
          intro i hi
          have z : i = 0 := by omega
          subst i
          exact of_decide_eq_true fit
        · refine ⟨t+1, by omega, (shift t n).trans eq, (capacity_iff n (t+1) N).mpr ?_⟩
          intro i hi hiOdd
          cases i with
          | zero => exact (of_decide_eq_true fit) hiOdd
          | succ i =>
            rw [shift] at hiOdd ⊢
            exact (capacity_iff (collatz n) t N).mp st i (by omega) hiOdd
      · rintro ⟨t, bound, eq, st⟩
        cases t with
        | zero => exact Or.inl eq.symm
        | succ t =>
          refine Or.inr ⟨t, by omega, (shift t n).symm.trans eq, (capacity_iff (collatz n) t N).mpr ?_⟩
          intro j hj jo
          rw [← shift] at jo ⊢
          exact (capacity_iff n (t+1) N).mp st (j+1) (by omega) jo
    · simp only [scanUntilExit, fit, Bool.false_eq_true, ite_false, List.not_mem_nil, false_iff]
      rintro ⟨t, _, _, st⟩
      exact fit (decide_eq_true ((capacity_iff n t N).mp st 0 (Nat.zero_le _)))

def horizonValues (N n : Nat) : Finset Nat :=
  (scanUntilExit N (circleOddSeatEnvelopeHorizon N) n).toFinset

def meetingScan (N n m : Nat) : Bool :=
  decide ((horizonValues N n ∩ horizonValues N m).Nonempty)

theorem meetingScan_iff {N n m : Nat} (no : n % 2 = 1) (mo : m % 2 = 1) :
    meetingScan N n m = true ↔
      ∃ p q : Path, p.source = n ∧ q.source = m ∧ Meeting p q N := by
  have decideIff : meetingScan N n m = true ↔
      (horizonValues N n ∩ horizonValues N m).Nonempty := by
    unfold meetingScan
    exact ⟨of_decide_eq_true, decide_eq_true⟩
  rw [decideIff, circle_meeting_iff_standard_budget no mo]
  simp only [Finset.Nonempty, Finset.mem_inter,
    horizonValues, List.mem_toFinset, mem_scanUntilExit_iff]
  constructor
  · rintro ⟨x,⟨i,_,ei,ci⟩,⟨j,_,ej,cj⟩⟩
    exact ⟨i,j,ei.trans ej.symm,ci,cj⟩
  · rintro ⟨i,j,eq,ci,cj⟩
    obtain ⟨i',hi,ei,ci'⟩ := representative_at_horizon no ci
    obtain ⟨j',hj,ej,cj'⟩ := representative_at_horizon mo cj
    exact ⟨citer i n, ⟨i',hi,ei,ci'⟩, ⟨j',hj,ej.trans eq.symm,cj'⟩⟩

theorem compact_meeting_fixtures :
    meetingScan 18 13 3 = false ∧ meetingScan 19 13 3 = true ∧
    meetingScan 3 3 1 = false ∧ meetingScan 7 3 1 = true := by decide


end CircleMeetingSearch
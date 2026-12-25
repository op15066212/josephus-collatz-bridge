import JosephusCircleRecovery

/-! The directed system of finite circles is indexed by capacity.
Its transitions do not rename a vertex or change a standard clock. -/
namespace JosephusCircleRecovery.CircleClockSystem
open ChainReading CollatzIterate

/-- A proposed odd-to-odd path, keeping its integer endpoints and standard clock. -/
structure Path where
  source : Nat
  target : Nat
  clock : Nat
  sourceOdd : source % 2 = 1
  targetOdd : target % 2 = 1

def Path.Exact (p : Path) : Prop := citer p.clock p.source = p.target

def Path.capacity (p : Path) : Nat := circleOddSeatSegmentCapacity p.source p.clock

def Path.InStage (p : Path) (N : Nat) : Prop :=
  CircleOddSeatWalk N (firstSweepSeat 3 p.source) (firstSweepSeat 3 p.target) p.clock

theorem Path.inStage_iff (p : Path) (N : Nat) :
    p.InStage N ↔ p.Exact ∧ p.capacity ≤ N := by
  have seatOdd {n : Nat} (h : n % 2 = 1) : firstSweepSeat 3 n % 3 = 1 := by
    unfold firstSweepSeat
    omega
  have count {n : Nat} (h : n % 2 = 1) :
      firstSweepCount 3 (firstSweepSeat 3 n) = n :=
    (firstSweepSeat_spec (by decide) (by omega : 0 < n)).2.2
  constructor
  · intro w
    have hw := (circleOddSeatWalk_iff_segment (seatOdd p.sourceOdd) (seatOdd p.targetOdd)).mp w
    have exactPath : p.Exact := by
      simpa only [Path.Exact, count p.sourceOdd, count p.targetOdd] using hw.1
    have last : citer p.clock p.source % 2 = 1 := by
      unfold Path.Exact at exactPath
      rw [exactPath]
      exact p.targetOdd
    refine ⟨exactPath, (circleOddSeatWalk_exact_size p.sourceOdd last).mp ?_⟩
    unfold Path.Exact at exactPath
    rw [exactPath]
    exact w
  · rintro ⟨e, fits⟩
    unfold Path.Exact at e
    have last : citer p.clock p.source % 2 = 1 := e.symm ▸ p.targetOdd
    have w := (circleOddSeatWalk_exact_size p.sourceOdd last).mpr fits
    rw [e] at w
    exact w

theorem Path.restrict_iff (p : Path) {N M : Nat} (h : N ≤ M) :
    p.InStage N ↔ p.InStage M ∧ p.capacity ≤ N := by
  rw [p.inStage_iff N, p.inStage_iff M]
  exact ⟨fun ⟨e, fit⟩ => ⟨⟨e, fit.trans h⟩, fit⟩, fun ⟨⟨e, _⟩, fit⟩ => ⟨e, fit⟩⟩

theorem Path.lift (p : Path) {N M : Nat} (h : N ≤ M) (w : p.InStage N) : p.InStage M :=
  ((p.restrict_iff h).mp w).1

/-- All members of a finite batch live at a stage iff they are exact and fit its
maximum. In particular any finite batch of exact witnesses lifts to a common stage. -/
theorem batch_iff {ι : Type*} (I : Finset ι) (p : ι → Path) (N : Nat) :
    (∀ i ∈ I, (p i).InStage N) ↔
      (∀ i ∈ I, (p i).Exact) ∧ I.sup (fun i => (p i).capacity) ≤ N := by
  rw [Finset.sup_le_iff]
  exact ⟨fun w => ⟨fun i hi => ((p i).inStage_iff N |>.mp (w i hi)).1,
                  fun i hi => ((p i).inStage_iff N |>.mp (w i hi)).2⟩,
         fun ⟨e, fit⟩ i hi => ((p i).inStage_iff N).mpr ⟨e i hi, fit i hi⟩⟩

theorem batch_cofinal_iff {ι : Type*} (I : Finset ι) (p : ι → Path)
    (size : Nat → Nat) (cofinal : ∀ B, ∃ i, B ≤ size i) :
    (∃ j, ∀ i ∈ I, (p i).InStage (size j)) ↔ ∀ i ∈ I, (p i).Exact := by
  constructor
  · rintro ⟨j, paths⟩
    exact ((batch_iff I p (size j)).mp paths).1
  · intro e
    obtain ⟨j, fit⟩ := cofinal (I.sup (fun i => (p i).capacity))
    exact ⟨j, (batch_iff I p (size j)).mpr ⟨e, fit⟩⟩

/-- Meeting witnesses have the same target but can carry different clocks. -/
def Meeting (p q : Path) (N : Nat) : Prop := p.target = q.target ∧ p.InStage N ∧ q.InStage N

theorem meeting_iff (p q : Path) (N : Nat) :
    Meeting p q N ↔ p.target = q.target ∧ p.Exact ∧ q.Exact ∧ max p.capacity q.capacity ≤ N := by
  simp only [Meeting, Path.inStage_iff, max_le_iff]
  tauto

/-- Keeping target and clock fixed gives the inverse layer in this same system. -/
def inverseLayer (N target clock : Nat) : Set Path :=
  {p | p.target = target ∧ p.clock = clock ∧ p.InStage N}

theorem inverseLayer_restrict {N M : Nat} (h : N ≤ M) (target clock : Nat) :
    inverseLayer N target clock = {p ∈ inverseLayer M target clock | p.capacity ≤ N} := by
  ext p
  change (_ ∧ _ ∧ p.InStage N) ↔ (_ ∧ _ ∧ p.InStage M) ∧ _
  rw [p.restrict_iff h]
  tauto

/-- An exit is a stage boundary on a genuine path: the same clocked segment
exists as soon as the circle reaches its capacity. -/
theorem firstExit_lifts {N r t : Nat} (odd : r % 2 = 1) (exit : CircleOddFirstExit N r t) :
    let p : Path := ⟨r, citer t r, t, odd, exit.2.1⟩
    ¬ p.InStage N ∧ p.InStage (max N p.capacity) := by
  dsimp only
  constructor
  · intro w
    have seatOdd {n : Nat} (h : n % 2 = 1) : firstSweepSeat 3 n % 3 = 1 := by
      unfold firstSweepSeat
      omega
    have count : firstSweepCount 3 (firstSweepSeat 3 r) = r :=
      (firstSweepSeat_spec (by decide) (by omega : 0 < r)).2.2
    have steps := (circleOddSeatWalk_iff_segment (seatOdd odd) (seatOdd exit.2.1)).mp w
    rw [count] at steps
    exact (Nat.not_le_of_lt exit.2.2) (steps.2 t le_rfl exit.2.1)
  · exact (Path.inStage_iff _ _).mpr ⟨rfl, le_max_right _ _⟩

end JosephusCircleRecovery.CircleClockSystem

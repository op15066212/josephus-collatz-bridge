import ForwardSeatScaled

/-! # A physical report-three read with an odd additive parameter

The deletion schedule stays fixed. The policy reads a survivor, undoes
the earlier sweeps, and changes only the odd-branch cursor increment. -/

namespace ChainReading

/-- Read the unlifted survivor as before, adding the parameter's offset
only in the class that would already count as an odd round. -/
def scaledThreeDecode (d z : ℕ) : ℕ :=
  threeSweepDecode z + if z%3=0 then 0 else (d-1)/2

theorem scaledThreeDecode_jnext {d : ℕ} (odd : d%2 = 1) (x : ℕ) :
    scaledThreeDecode d (JosephusW.jnext x) = scaledTc d x := by
  have twice := JnextC.two_jnext x
  unfold scaledThreeDecode
  rw [(threeSweepDecode_jnext x).1]
  by_cases even : x%2=0
  · have mz : JosephusW.jnext x%3 = 0 := by omega
    simp only [mz,ite_true,add_zero,Accelerated.Tc,scaledTc,even]
  · have mz : JosephusW.jnext x%3 = 2 := by omega
    simp only [mz,two_ne_zero,ite_false,Accelerated.Tc,scaledTc,even]
    omega

/-- Parameterized read policy: no parity oracle and no evaluation of the
target recurrence occurs in the definition. -/
def scaledThreeCursor (d x : ℕ) : ℕ → ℕ
  | 0 => x
  | j+1 => scaledThreeDecode d
      (threeSweepUnlift j (stableThreeSeat (j+1) (scaledThreeCursor d x j+1)))

/-- The read policy implements one step of the generalized map. -/
theorem scaledThreeCursor_succ {d x : ℕ} (odd : d%2 = 1) (j : ℕ) :
    scaledThreeCursor d x (j+1) = scaledTc d (scaledThreeCursor d x j) := by
  rw [scaledThreeCursor]
  unfold stableThreeSeat
  rw [liftThreeRank_shift_two,threeSweepUnlift_next,scaledThreeDecode_jnext odd]

/-- The physical read's original seat number. -/
def scaledThreeOriginalSeat (d x j : ℕ) : ℕ :=
  stableThreeSeat (j+1) (scaledThreeCursor d x j+1)

theorem scaledThreeOriginalSeat_eq (d x j : ℕ) :
    scaledThreeOriginalSeat d x j = JnextC.jiter (j+1) (scaledThreeCursor d x j)+2 := by
  unfold scaledThreeOriginalSeat stableThreeSeat
  rw [liftThreeRank_shift_two]

/-- Parameter one agrees with all the earlier ordinary physical reads. -/
theorem scaledThreeOriginalSeat_one (x j : ℕ) :
    scaledThreeOriginalSeat 1 x j = adaptiveOriginalSeat x j := by
  have eq (n : ℕ) : scaledThreeCursor 1 x n = stableThreeCursor x n := by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [scaledThreeCursor_succ (by decide),scaledTc_one,ih,
        stableThreeCursor_eq,stableThreeCursor_eq,Accelerated.TcIter_succ]
  unfold scaledThreeOriginalSeat adaptiveOriginalSeat
  rw [eq]


/-- Consecutive original seats read parity, even after changing the
additive parameter. The raw labels themselves need not form a closed path. -/
theorem scaledThreeOriginalSeat_rises_iff {d x : ℕ} (odd : d%2 = 1) (j : ℕ) :
    scaledThreeOriginalSeat d x j < scaledThreeOriginalSeat d x (j+1) ↔
      scaledThreeCursor d x j%2 = 1 := by
  rw [scaledThreeOriginalSeat_eq,scaledThreeOriginalSeat_eq,scaledThreeCursor_succ odd,
    Nat.add_lt_add_iff_right]
  have eq (u : ℕ) : JnextC.jiter (j+1+1) u =
      JnextC.jiter (j+1) (JosephusW.jnext u) := by
    have e := JnextC.jiter_add_steps (j+1) 1 u
    rw [show 1+(j+1) = j+1+1 by omega] at e
    exact e.symm
  rw [eq,(jiter_strictMono_for_cutoff _).lt_iff_lt]
  unfold JosephusW.jnext scaledTc
  split_ifs <;> omega

private theorem scaledTc_upper (d x : ℕ) : scaledTc d x ≤ 2*x+d := by
  unfold scaledTc
  split <;> omega

private theorem scaledThreeCursor_upper {d : ℕ} (odd : d%2 = 1) (x j : ℕ) :
    scaledThreeCursor d x j+d+2 ≤ 2^j*(x+d+2) := by
  induction j with
  | zero => simp [scaledThreeCursor]
  | succ j ih =>
    rw [scaledThreeCursor_succ odd,pow_succ, mul_right_comm]
    have h := scaledTc_upper d (scaledThreeCursor d x j)
    omega

/-- All reads up to the chosen horizon occur in a single ordinary
finite report-three circle with fixed step size. -/
theorem scaledThreeOriginalSeat_realized {d : ℕ} (odd : d%2=1) (K x j : ℕ) (hj : j < K) :
    let b := 3^(K-(j+1))*(x+d+2)
    (circleRun 3 (alignedThreeFuel (j+1) b) (List.range' 1 (3^K*(x+d+2)))).2[
      scaledThreeCursor d x j+1]? = some (scaledThreeOriginalSeat d x j) := by
  let b := 3^(K-(j+1))*(x+d+2)
  have bound := scaledThreeCursor_upper odd x j
  have pos : 1 ≤ 3^(K-(j+1)) := Nat.succ_le_of_lt (by positivity)
  have base : x+d+2 ≤ b := by
    dsimp [b]
    simpa only [one_mul] using Nat.mul_le_mul_right (x+d+2) pos
  have upto := Nat.mul_le_mul_left (2^j) base
  have p : 0 < 2^j*b := by positivity
  have rank : scaledThreeCursor d x j+1 < 2^(j+1)*b := by
    rw [pow_succ,mul_right_comm]
    omega
  have expand : 3^(j+1)*b = 3^K*(x+d+2) := by
    dsimp [b]
    rw [← mul_assoc,← pow_add,show j+1+(K-(j+1))=K by omega]
  have h := stableThreeSeat_realized rank
  simpa only [scaledThreeOriginalSeat,expand] using h

/-- A positive parameterized cycle can be read in any finite horizon.
The cursor follows the cycle, and physical seat-order comparisons emit
exactly the repeated word. -/
theorem scaledSeatBlockCycle_josephus_read {w : ℕ → Bool} {d K : ℕ} {v : ℕ → ℕ}
    (odd : d%2=1) (cycle : ScaledSeatBlockCycle w K d v) (j : ℕ) :
    scaledThreeCursor d (v 0) j = v j ∧
      ((scaledThreeOriginalSeat d (v 0) j < scaledThreeOriginalSeat d (v 0) (j+1)) ↔
        w (j%K) = true) := by
  have e (i : ℕ) : scaledThreeCursor d (v 0) i = v i := by
    induction i with
    | zero => rfl
    | succ k ih => rw [scaledThreeCursor_succ odd,ih, ← cycle.2.2.2 k]
  refine ⟨e j,?_⟩
  rw [scaledThreeOriginalSeat_rises_iff odd,e,cycle.2.2.1]
  cases w (j%K) <;> decide

/-- Parameter 5: the physical read labels increase and decrease with the
five-bit word while the cursor closes. The labels are not the heights. -/
theorem scaledThree_read_five_cycle :
    (List.range 6).map (scaledThreeCursor 5 37) = [37,58,29,46,23,37] ∧
    (List.range 6).map (scaledThreeOriginalSeat 5 37) = [58,133,101,236,182,428] := by
  decide

end ChainReading

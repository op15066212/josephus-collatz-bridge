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
theorem scaledThreeOriginalSeat_realized_of_bulk {d : ℕ} (odd : d%2=1) (K x j B : ℕ) (hj : j < K)
    (bulk : x+d+2 ≤ B) :
    let b := 3^(K-(j+1))*B
    (circleRun 3 (alignedThreeFuel (j+1) b) (List.range' 1 (3^K*B))).2[
      scaledThreeCursor d x j+1]? = some (scaledThreeOriginalSeat d x j) := by
  let b := 3^(K-(j+1))*B
  have bound := scaledThreeCursor_upper odd x j
  have pos : 1 ≤ 3^(K-(j+1)) := Nat.succ_le_of_lt (by positivity)
  have base : x+d+2 ≤ b := bulk.trans (by
    dsimp [b]
    simpa only [one_mul] using Nat.mul_le_mul_right B pos)
  have upto := Nat.mul_le_mul_left (2^j) base
  have bp : 0 < b := (by omega : 0 < x+d+2).trans_le base
  have p : 0 < 2^j*b := Nat.mul_pos (by positivity) bp
  have rank : scaledThreeCursor d x j+1 < 2^(j+1)*b := by
    rw [pow_succ,mul_right_comm]
    omega
  have expand : 3^(j+1)*b = 3^K*B := by
    dsimp [b]
    rw [← mul_assoc,← pow_add,show j+1+(K-(j+1))=K by omega]
  have h := stableThreeSeat_realized rank
  simpa only [scaledThreeOriginalSeat,expand] using h

/-- The default sufficient size specializes the uniform bulk bound. -/
theorem scaledThreeOriginalSeat_realized {d : ℕ} (odd : d%2=1) (K x j : ℕ) (hj : j < K) :
    let b := 3^(K-(j+1))*(x+d+2)
    (circleRun 3 (alignedThreeFuel (j+1) b) (List.range' 1 (3^K*(x+d+2)))).2[
      scaledThreeCursor d x j+1]? = some (scaledThreeOriginalSeat d x j) :=
  scaledThreeOriginalSeat_realized_of_bulk odd K x j _ hj le_rfl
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

/-- A labelled read together with its sweep index recovers the cursor
without knowing the additive parameter. -/
def scaledThreeSeatHeight (j seat : ℕ) : ℕ :=
  Josephus32.iter (j+1) (seat-2)

theorem scaledThreeSeatHeight_recovers (d x j : ℕ) :
    scaledThreeSeatHeight j (scaledThreeOriginalSeat d x j) = scaledThreeCursor d x j := by
  rw [scaledThreeOriginalSeat_eq,scaledThreeSeatHeight,Nat.add_sub_cancel,undo_jiter]

/-- The first reading recovers the start. -/
theorem scaledThreeSeatHeight_recovers_start (d x : ℕ) :
    scaledThreeSeatHeight 0 (scaledThreeOriginalSeat d x 0) = x :=
  scaledThreeSeatHeight_recovers d x 0

theorem scaledThreeOriginalSeat_eq_iff_cursor_eq (d e x y j : ℕ) :
    scaledThreeOriginalSeat d x j = scaledThreeOriginalSeat e y j ↔
      scaledThreeCursor d x j = scaledThreeCursor e y j := by
  constructor
  · intro h
    have z := congrArg (scaledThreeSeatHeight j) h
    rw [scaledThreeSeatHeight_recovers,scaledThreeSeatHeight_recovers] at z
    exact z
  · intro h
    rw [scaledThreeOriginalSeat_eq,scaledThreeOriginalSeat_eq,h]

/-- Two indexed reads straddling an odd step recover the parameter.
The expression uses natural subtraction and is exact on such a pair. -/
def scaledThreeSeatParameter (j seat nextSeat : ℕ) : ℕ :=
  2*scaledThreeSeatHeight (j+1) nextSeat - 3*scaledThreeSeatHeight j seat

theorem scaledThreeSeatParameter_recovers {d x : ℕ} (odd : d%2=1) {j : ℕ}
    (rise : scaledThreeOriginalSeat d x j < scaledThreeOriginalSeat d x (j+1)) :
    scaledThreeSeatParameter j (scaledThreeOriginalSeat d x j)
      (scaledThreeOriginalSeat d x (j+1)) = d := by
  have parity := (scaledThreeOriginalSeat_rises_iff odd j).mp rise
  rw [scaledThreeSeatParameter,scaledThreeSeatHeight_recovers,scaledThreeSeatHeight_recovers,
    scaledThreeCursor_succ odd,scaledTc,ite_eq_right (by omega)]
  have h := Nat.mod_add_div (3*scaledThreeCursor d x j+d) 2
  omega

/-- If the first J inputs are even, changing the parameter changes no
read up to and including J. This includes the first odd input itself. -/
theorem scaledThreeOriginalSeat_agree_before_first_odd {d e x J : ℕ}
    (oddD : d%2=1) (oddE : e%2=1)
    (even : ∀ i < J, scaledThreeCursor d x i%2=0) :
    ∀ i ≤ J, scaledThreeOriginalSeat d x i = scaledThreeOriginalSeat e x i := by
  have cursors : ∀ i ≤ J, scaledThreeCursor d x i = scaledThreeCursor e x i := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      have eq := ih (by omega)
      have p := even i (by omega)
      rw [scaledThreeCursor_succ oddD,scaledThreeCursor_succ oddE,← eq]
      simp [scaledTc,p]
  exact fun i hi ↦ (scaledThreeOriginalSeat_eq_iff_cursor_eq ..).mpr (cursors i hi)

/-- The first read following the first odd input separates different
positive odd parameters. -/
theorem scaledThreeOriginalSeat_first_difference {d e x J : ℕ}
    (oddD : d%2=1) (oddE : e%2=1) (ne : d ≠ e)
    (even : ∀ i < J, scaledThreeCursor d x i%2=0)
    (rise : scaledThreeCursor d x J%2=1) :
    (∀ i ≤ J, scaledThreeOriginalSeat d x i = scaledThreeOriginalSeat e x i) ∧
      scaledThreeOriginalSeat d x (J+1) ≠ scaledThreeOriginalSeat e x (J+1) := by
  have agree := scaledThreeOriginalSeat_agree_before_first_odd oddD oddE even
  refine ⟨agree,?_⟩
  intro last
  have a := (scaledThreeOriginalSeat_eq_iff_cursor_eq ..).mp (agree J (by omega))
  have b := (scaledThreeOriginalSeat_eq_iff_cursor_eq ..).mp last
  rw [scaledThreeCursor_succ oddD,scaledThreeCursor_succ oddE,← a,scaledTc,scaledTc,
    ite_eq_right (by omega : ¬ scaledThreeCursor d x J%2=0),
    ite_eq_right (by omega : ¬ scaledThreeCursor d x J%2=0)] at b
  apply ne
  have h := Nat.mod_add_div (3*scaledThreeCursor d x J+d) 2
  have k := Nat.mod_add_div (3*scaledThreeCursor d x J+e) 2
  omega

/-- Starting at 8, the first four labels are identical at d=1 and d=5;
the fifth recovers their respective parameters. -/
theorem scaledThree_parameter_recovery_eight :
    (List.range 5).map (scaledThreeOriginalSeat 1 8) = [14,11,10,10,20] ∧
    (List.range 5).map (scaledThreeOriginalSeat 5 8) = [14,11,10,10,34] ∧
    scaledThreeSeatParameter 3 10 20 = 1 ∧ scaledThreeSeatParameter 3 10 34 = 5 := by
  decide

private theorem scaledThree_even_prefix_halves {d x K : ℕ} (odd : d%2=1)
    (even : ∀ i < K, scaledThreeCursor d x i%2=0) :
    2^K*scaledThreeCursor d x K = x := by
  induction K with
  | zero => simp [scaledThreeCursor]
  | succ k ih =>
    have h := even k (by omega)
    have e : 2*scaledTc d (scaledThreeCursor d x k) = scaledThreeCursor d x k := by
      rw [scaledTc,ite_eq_left h]
      omega
    rw [pow_succ,mul_assoc,scaledThreeCursor_succ odd,e]
    exact ih (fun i hi ↦ even i (by omega))

/-- A positive start always has an odd input, before any dependence on
the odd parameter. Thus the first distinguishing read is finite. -/
theorem scaledThree_exists_first_odd {d x : ℕ} (odd : d%2=1) (hx : 0 < x) :
    ∃ j ≤ x, (∀ i < j, scaledThreeCursor d x i%2=0) ∧
      scaledThreeCursor d x j%2=1 := by
  classical
  have hit : ∃ j, j ≤ x ∧ scaledThreeCursor d x j%2=1 := by
    by_contra! no
    have h := scaledThree_even_prefix_halves (x := x) (K := x+1) odd (fun i hi ↦ by
      have p := no i (by omega)
      omega)
    have hp : 0 < scaledThreeCursor d x (x+1) := by
      by_contra! zero
      have z : scaledThreeCursor d x (x+1) = 0 := by omega
      simp [z] at h
      omega
    have b : 2^(x+1) ≤ 2^(x+1)*scaledThreeCursor d x (x+1) := by
      have h₁ : 1 ≤ scaledThreeCursor d x (x+1) := hp
      simpa only [mul_one] using Nat.mul_le_mul_left (2^(x+1)) h₁
    have large : x < 2^(x+1) := (Nat.lt_succ_self x).trans Nat.lt_two_pow_self
    omega
  obtain ⟨le,ho⟩ := Nat.find_spec hit
  refine ⟨Nat.find hit,le,fun i hi ↦ ?_,ho⟩
  by_contra! no
  have bad : Nat.find hit ≤ i := Nat.find_min' hit ⟨by omega,by omega⟩
  omega

/-- For a positive start, equality of all indexed original-seat reads
is exactly equality of the starting height and the additive parameter. -/
theorem scaledThreeOriginalSeat_stream_injective {d e x y : ℕ}
    (oddD : d%2=1) (oddE : e%2=1) (hx : 0 < x)
    (same : ∀ j, scaledThreeOriginalSeat d x j = scaledThreeOriginalSeat e y j) :
    x = y ∧ d = e := by
  have eq : x = y := by
    simpa only [scaledThreeSeatHeight_recovers_start] using
      congrArg (scaledThreeSeatHeight 0) (same 0)
  subst y
  refine ⟨rfl,?_⟩
  by_contra ne
  obtain ⟨J,_,even,rise⟩ := scaledThree_exists_first_odd oddD hx
  exact (scaledThreeOriginalSeat_first_difference oddD oddE ne even rise).2 (same (J+1))

/-- The positive-start restriction is necessary: zero always follows
the even branch and its reads are independent of the parameter. -/
theorem scaledThreeOriginalSeat_zero_parameter_blind {d e : ℕ} (oddD : d%2=1) (oddE : e%2=1)
    (j : ℕ) : scaledThreeOriginalSeat d 0 j = scaledThreeOriginalSeat e 0 j := by
  have z (f : ℕ) (odd : f%2=1) (k : ℕ) : scaledThreeCursor f 0 k = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [scaledThreeCursor_succ odd,ih]; rfl
  exact (scaledThreeOriginalSeat_eq_iff_cursor_eq ..).mpr ((z d oddD j).trans (z e oddE j).symm)

end ChainReading

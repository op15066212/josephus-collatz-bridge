import ChainReadingCollatz

/-! A full Josephus observation includes the ordered remaining circle.
The observed victim and resumed circle retain the counting cursor and
can be inverted; neither a readout height nor a list of victims alone
is a substitute for this observation. -/

namespace JosephusCircleRecovery
open ChainReading

variable {α : Type*}

/-- Insert the last victim into the resumed circle and restore the
previous counting head. Requires a nonempty resumed circle for replay. -/
def circleRestore (q : ℕ) (victim : α) (live : List α) : List α :=
  let i := (q-1)%(live.length+1)
  let cut := live.length-i
  live.drop cut ++ victim :: live.take cut

private theorem circleDelete_split {q : ℕ} {seats live : List α} {a : α}
    (step : circleDelete q seats=some (a,live)) :
    ∃ left right, seats=left++a::right ∧ live=right++left ∧
      (q-1)%seats.length=left.length := by
  let i := (q-1)%seats.length
  have enough : ¬ seats.length<2 := by
    intro small
    rw [circleDelete,ite_eq_left small] at step
    contradiction
  have ilt : i < seats.length := Nat.mod_lt _ (by omega)
  rw [circleDelete,ite_eq_right enough] at step
  change (match seats.drop i with
    | [] => (none : Option (α × List α))
    | b::tail => some (b,tail++seats.take i)) = some (a,live) at step
  cases drop : seats.drop i with
  | nil => simp [drop] at step
  | cons b right =>
    have eq : (b,right++seats.take i)=(a,live) :=
      Option.some.inj (by simpa [drop] using step)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    refine ⟨seats.take i,right,?_,rfl,?_⟩
    · rw [← drop,List.take_append_drop]
    · change i=(seats.take i).length
      rw [List.length_take,Nat.min_eq_left ilt.le]

/-- A successful deletion never loses the pre-deletion state when
the victim and the ordered resumed circle are both retained. -/
theorem circleRestore_delete {q : ℕ} {seats live : List α} {a : α}
    (step : circleDelete q seats=some (a,live)) :
    circleRestore q a live=seats := by
  obtain ⟨left,right,initial,resume,idx⟩ := circleDelete_split step
  have len : (right++left).length+1=seats.length := by
    rw [initial]
    simp only [List.length_append,List.length_cons]
    omega
  have cut : (right++left).length-left.length=right.length := by simp
  rw [circleRestore,resume,len,idx,cut,List.drop_left,List.take_left,← initial]

theorem circleRestore_length (q : ℕ) (a : α) (live : List α) :
    (circleRestore q a live).length=live.length+1 := by
  let cut := live.length-(q-1)%(live.length+1)
  have le : cut≤live.length := Nat.sub_le ..
  change (live.drop cut ++ a :: live.take cut).length=live.length+1
  simp only [List.length_append,List.length_cons,List.length_drop,List.length_take,
    Nat.min_eq_left le]
  omega

/-- Every victim and nonempty resumed circle is a valid deletion
observation, and its predecessor is the explicit restored circle. -/
theorem circleDelete_restore (q : ℕ) (a : α) (live : List α) (h : live ≠ []) :
    circleDelete q (circleRestore q a live)=some (a,live) := by
  let i := (q-1)%(live.length+1)
  let cut := live.length-i
  have ilt : i<live.length+1 := Nat.mod_lt _ (by omega)
  have le : i≤live.length := by omega
  have splitlen : (live.drop cut).length=i := by
    rw [List.length_drop]
    dsimp only [cut]
    omega
  have len : (live.drop cut ++ a :: live.take cut).length=live.length+1 :=
    circleRestore_length q a live
  have positive : 0<live.length := List.length_pos_iff.mpr h
  have idx : (q-1)%(live.drop cut ++ a :: live.take cut).length=(live.drop cut).length := by
    rw [len,splitlen]
  change circleDelete q (live.drop cut ++ a :: live.take cut)=some (a,live)
  rw [circleDelete_of_split q _ _ _ (by omega) idx,List.take_append_drop]

/-- Rewind the emitted victims, last deletion first. -/
def circleRestoreRun (q : ℕ) (victims live : List α) : List α :=
  victims.foldr (circleRestore q) live

theorem circleRestoreRun_length (q : ℕ) (victims live : List α) :
    (circleRestoreRun q victims live).length=victims.length+live.length := by
  induction victims with
  | nil => simp [circleRestoreRun]
  | cons a tail ih =>
    simp only [circleRestoreRun,List.foldr_cons,List.length_cons,circleRestore_length]
    unfold circleRestoreRun at ih
    omega

/-- Rewind any finite recorded run, including an empty run. -/
theorem circleRestoreRun_run (q fuel : ℕ) (seats : List α) :
    circleRestoreRun q (circleRun q fuel seats).1 (circleRun q fuel seats).2=seats := by
  induction fuel generalizing seats with
  | zero => rfl
  | succ fuel ih =>
    cases step : circleDelete q seats with
    | none => simp [circleRun,step,circleRestoreRun]
    | some result =>
      obtain ⟨a,live⟩ := result
      rw [circleRun,step]
      change circleRestore q a (circleRestoreRun q (circleRun q fuel live).1
        (circleRun q fuel live).2)=seats
      rw [ih]
      exact circleRestore_delete step

/-- Conversely every transcript with a nonempty ordered remainder
can be replayed for exactly its number of emitted victims. -/
theorem circleRun_restoreRun (q : ℕ) (victims live : List α) (h : live ≠ []) :
    circleRun q victims.length (circleRestoreRun q victims live)=(victims,live) := by
  induction victims with
  | nil => rfl
  | cons a tail ih =>
    have nonempty : circleRestoreRun q tail live ≠ [] := by
      intro eq
      have len := circleRestoreRun_length q tail live
      rw [eq,List.length_nil] at len
      have hpos := List.length_pos_iff.mpr h
      omega
    change circleRun q (tail.length+1) (circleRestore q a (circleRestoreRun q tail live)) =
      (a::tail,live)
    rw [circleRun,circleDelete_restore _ _ _ nonempty]
    change (match circleRun q tail.length (circleRestoreRun q tail live) with
      | (deleted, survivors) => (a::deleted,survivors))=(a::tail,live)
    rw [ih]

theorem circleRun_injective (q fuel : ℕ) : Function.Injective (circleRun (α := α) q fuel) := by
  intro x y eq
  have h := congrArg (fun p : List α × List α ↦ circleRestoreRun q p.1 p.2) eq
  simpa only [circleRestoreRun_run] using h

/-- Ordered victims alone can forget the final survivor. -/
theorem circle_victims_forget_winner :
    (circleRun 3 1 ([1,2] : List ℕ)).1=(circleRun 3 1 [1,3]).1 ∧
    (circleRun 3 1 ([1,2] : List ℕ)).2≠(circleRun 3 1 [1,3]).2 := by
  decide +kernel

/-- For a fixed counting step, a complete transcript (victims in
order and the winner) comes from exactly one ordered initial circle. -/
theorem circle_full_transcript (q : ℕ) (victims : List α) (winner : α) :
    ∃! seats, circleRun q victims.length seats=(victims,[winner]) := by
  have traces := circleRun_restoreRun q victims [winner] (List.cons_ne_nil _ _)
  exact ⟨circleRestoreRun q victims [winner], traces,
    fun _ h ↦ circleRun_injective q victims.length (h.trans traces.symm)⟩

/-- In the Josephus bridge, remove the known first-sweep prefix
from the victim list. Rewinding the remaining observations recovers
the survivor ranks with the counting cursor in exactly its place. -/
theorem circle_restore_after_first_sweep (q N fuel : ℕ) (hq : 2 ≤ q) :
    let out := circleRun q (N/q+fuel) (List.range' 1 N)
    circleRestoreRun q (out.1.drop (N/q)) out.2 =
      (sweepResumeRanks q N).map (firstSweepSeat q) := by
  dsimp only
  rw [circleRun_after_firstSweep q N fuel hq]
  have prefix_drop (xs : List ℕ) : (List.range' q (N/q) q ++ xs).drop (N/q)=xs := by
    have eq : (List.range' q (N/q) q).length=N/q := by simp
    calc
      _ = (List.range' q (N/q) q ++ xs).drop (List.range' q (N/q) q).length := by rw [eq]
      _ = xs := List.drop_left
  simp only [prefix_drop]
  have h := circleRestoreRun_run q fuel ((sweepResumeRanks q N).map (firstSweepSeat q))
  simpa only [circleRun_map] using h

end JosephusCircleRecovery

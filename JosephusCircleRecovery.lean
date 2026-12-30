import ChainReadingCollatz
import CollatzBoundedOrbit
import AffineMeeting

/-! A full Josephus observation includes the ordered remaining circle.
The observed victim and resumed circle retain the counting cursor and
can be inverted; neither a readout height nor a list of victims alone
is a substitute for this observation. -/

namespace JosephusCircleRecovery
open ChainReading
open CollatzIterate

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
  rw [circleRestore, resume, len, idx]; simp [cut, initial]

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

private def twoResumeRuns (c r : ℕ) : List ℕ :=
  List.range' (c+1) r ++ List.range' 1 c

private theorem resume_head_cases {c r d s : ℕ} (len : c+r=d+s)
    (head : (twoResumeRuns c r).headD 0=(twoResumeRuns d s).headD 0) :
    (c=d ∧ r=s) ∨ (c=0 ∧ s=0 ∧ r=d) ∨ (d=0 ∧ r=0 ∧ s=c) := by
  cases r with
  | zero =>
    cases s with
    | zero => exact Or.inl ⟨by omega,rfl⟩
    | succ s =>
      cases c with
      | zero => omega
      | succ c =>
        have h : 1=d+1 := by simpa [twoResumeRuns,List.range'] using head
        exact Or.inr (Or.inr ⟨by omega,rfl,by omega⟩)
  | succ r =>
    cases s with
    | zero =>
      cases d with
      | zero => omega
      | succ d =>
        have h : c+1=1 := by simpa [twoResumeRuns,List.range'] using head
        exact Or.inr (Or.inl ⟨by omega,rfl,by omega⟩)
    | succ s =>
      have h : c+1=d+1 := by simpa [twoResumeRuns,List.range'] using head
      exact Or.inl ⟨by omega,by omega⟩

private theorem sweep_cross {q N M : ℕ} (hq : 2≤q)
    (leftZero : (q-1)*(N/q)=0) (rightRem : M%q=0)
    (match_ : N%q=(q-1)*(M/q)) :
    N=M ∨ (N=q-1 ∧ M=q) := by
  have factor : 0<q-1 := by omega
  have leftDiv := (Nat.mul_eq_zero.mp leftZero).resolve_left (Nat.ne_of_gt factor)
  have ne := Nat.mod_add_div N q
  have me := Nat.mod_add_div M q
  have rlt := Nat.mod_lt N (by omega : 0<q)
  by_cases md : M/q=0
  · simp only [md,Nat.mul_zero,Nat.add_zero,rightRem,leftDiv] at ne me match_
    exact Or.inl (by omega)
  · have low : q-1≤(q-1)*(M/q) := by
      simpa using Nat.mul_le_mul_left (q-1) (Nat.one_le_iff_ne_zero.mpr md)
    have mul : (q-1)*(M/q)=(q-1)*1 := by rw [Nat.mul_one]; omega
    have md' := Nat.eq_of_mul_eq_mul_left factor mul
    simp only [leftDiv,Nat.mul_zero,Nat.add_zero,md',Nat.mul_one,rightRem,Nat.zero_add]
      at ne me match_
    exact Or.inr ⟨by omega,by omega⟩

/-- The only blind spot of the cursor-aligned remainder is the pair
`q-1` versus `q`: no first-sweep deletion versus one deletion of seat
`q`. The resumed rank lists agree for that pair. -/
theorem sweepResumeRanks_boundary {q : ℕ} (hq : 2≤q) :
    sweepResumeRanks q (q-1)=sweepResumeRanks q q := by
  have pos : 0<q := by omega
  have lt : q-1<q := by omega
  simp [sweepResumeRanks,Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt,Nat.div_self pos]

/-- For fixed counting step, the number of survivors and the
current head rank determine the original circle size, with exactly
one exceptional neighbouring pair. -/
theorem sweep_resume_summary_iff {q N M : ℕ} (hq : 2≤q) :
    ((sweepResumeRanks q N).length=(sweepResumeRanks q M).length ∧
      (sweepResumeRanks q N).headD 0=(sweepResumeRanks q M).headD 0) ↔
      N=M ∨ (N=q-1 ∧ M=q) ∨ (N=q ∧ M=q-1) := by
  constructor
  · rintro ⟨len,head⟩
    have len' : (q-1)*(N/q)+N%q=(q-1)*(M/q)+M%q := by
      simpa only [sweepResumeRanks,List.length_append,List.length_range',Nat.add_comm] using len
    change (twoResumeRuns ((q-1)*(N/q)) (N%q)).headD 0 =
      (twoResumeRuns ((q-1)*(M/q)) (M%q)).headD 0 at head
    rcases resume_head_cases len' head with ⟨mul,rem⟩ | ⟨z,r,m⟩ | ⟨z,r,m⟩
    · have div := Nat.eq_of_mul_eq_mul_left (by omega : 0<q-1) mul
      exact Or.inl (by
        calc N = N%q+q*(N/q) := (Nat.mod_add_div N q).symm
             _ = M := by rw [rem,div,Nat.mod_add_div])
    · rcases sweep_cross hq z r m with eq|exception
      · exact Or.inl eq
      · exact Or.inr (Or.inl exception)
    · rcases sweep_cross hq z r m with eq|exception
      · exact Or.inl eq.symm
      · exact Or.inr (Or.inr ⟨exception.2,exception.1⟩)
  · intro obs
    have eq : sweepResumeRanks q N=sweepResumeRanks q M := by
      rcases obs with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      · exact sweepResumeRanks_boundary hq
      · exact (sweepResumeRanks_boundary hq).symm
    exact ⟨congrArg List.length eq,congrArg (fun xs ↦ xs.headD 0) eq⟩

theorem sweepResumeRanks_eq_iff {q N M : ℕ} (hq : 2≤q) :
    sweepResumeRanks q N=sweepResumeRanks q M ↔
      N=M ∨ (N=q-1 ∧ M=q) ∨ (N=q ∧ M=q-1) := by
  constructor
  · intro eq
    exact (sweep_resume_summary_iff hq).mp ⟨congrArg List.length eq,
      congrArg (fun xs ↦ xs.headD 0) eq⟩
  · rintro (rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · exact sweepResumeRanks_boundary hq
    · exact (sweepResumeRanks_boundary hq).symm

private theorem firstSweepSeat_injective (q : ℕ) : Function.Injective (firstSweepSeat q) :=
  (show StrictMono (firstSweepSeat q) from by
    intro a b less
    have div : (a-1)/(q-1)≤(b-1)/(q-1) :=
      Nat.div_le_div_right (by omega)
    unfold firstSweepSeat
    omega).injective

/-- Keeping the entire later observation, rather than just ranks,
does not introduce further ambiguity in the original circle size.
The boundary ambiguity cannot be removed even by a full replay. -/
theorem circle_after_sweep_observation_iff {q N M : ℕ} (hq : 2≤q) (fuel : ℕ) :
    circleRun q fuel ((sweepResumeRanks q N).map (firstSweepSeat q)) =
      circleRun q fuel ((sweepResumeRanks q M).map (firstSweepSeat q)) ↔
      N=M ∨ (N=q-1 ∧ M=q) ∨ (N=q ∧ M=q-1) := by
  constructor
  · intro eq
    have ranks := (List.map_injective_iff.mpr (firstSweepSeat_injective q))
      (circleRun_injective q fuel eq)
    exact (sweepResumeRanks_eq_iff hq).mp ranks
  · intro h
    rw [(sweepResumeRanks_eq_iff hq).mpr h]

private theorem firstSweepSeat_headD (q : ℕ) (ranks : List ℕ) :
    (ranks.map (firstSweepSeat q)).headD 0=firstSweepSeat q (ranks.headD 0) := by
  cases ranks with
  | nil => simp [firstSweepSeat]
  | cons a tail => rfl

/-- The compact test needs no rank remapping in the observation:
the number of survivors and the head's original seat label
give precisely the same ambiguity as the whole future. -/
theorem circle_after_sweep_summary_iff {q N M : ℕ} (hq : 2≤q) :
    let u := (circleRun q (N/q) (List.range' 1 N)).2
    let v := (circleRun q (M/q) (List.range' 1 M)).2
    (u.length=v.length ∧ u.headD 0=v.headD 0) ↔
      N=M ∨ (N=q-1 ∧ M=q) ∨ (N=q ∧ M=q-1) := by
  simp only [circleRun_firstSweep_by_rank _ _ hq,List.length_map,firstSweepSeat_headD,
    (firstSweepSeat_injective q).eq_iff]
  exact sweep_resume_summary_iff hq

/-- When the resumed circle has at least one full counting step
left, its next actual victim is the survivor of rank `q - N % q`.
This links the arithmetic wrap readout to the concrete replay. -/
theorem circle_next_victim_after_sweep_of_long {q N : ℕ} (hq : 2≤q)
    (long : q≤(sweepResumeRanks q N).length) :
    let live := (circleRun q (N/q) (List.range' 1 N)).2
    (circleDelete q live).map Prod.fst = some (firstSweepSeat q (q-N%q)) := by
  dsimp only
  rw [circleRun_firstSweep_by_rank q N hq,circleDelete_map]
  let r := N%q
  let c := (q-1)*(N/q)
  have lt : r<q := Nat.mod_lt _ (by omega)
  have enough : q≤r+c := by
    simpa only [sweepResumeRanks,List.length_append,List.length_range'] using long
  have index : (q-1)%(sweepResumeRanks q N).length=q-1 :=
    Nat.mod_eq_of_lt (by omega)
  have big : ¬(sweepResumeRanks q N).length<2 := by omega
  have drop : (sweepResumeRanks q N).drop (q-1) =
      (q-r) :: List.range' (q-r+1) (c-(q-1-r)-1) := by
    change ((List.range' (c+1) r) ++ List.range' 1 c).drop (q-1) = _
    rw [List.drop_append,List.drop_range',List.length_range',List.drop_range']
    have empty : r-(q-1)=0 := by omega
    have succ : c-(q-1-r)=(c-(q-1-r)-1)+1 := by omega
    rw [empty,succ,List.range'_succ]
    simp only [List.range'_zero,List.nil_append,Nat.mul_one]
    have rank : 1+(q-1-r)=q-r := by omega
    rw [rank]
    simp only [Nat.add_sub_cancel]
  unfold circleDelete
  rw [ite_eq_right big,index]
  dsimp only
  rw [drop]
  rfl

private theorem sweep_tied_lengths_of_order {q N M : ℕ} (hq : 2≤q)
    (ord : N/q≤M/q) (len : (sweepResumeRanks q N).length=(sweepResumeRanks q M).length) :
    N=M ∨ (N%q=q-1 ∧ M%q=0 ∧ 0<M/q) := by
  let d := M/q-N/q
  have div : M/q=N/q+d := by dsimp only [d]; omega
  have len' : N%q+(q-1)*(N/q)=M%q+(q-1)*(M/q) := by
    simpa only [sweepResumeRanks,List.length_append,List.length_range'] using len
  rw [div,Nat.mul_add] at len'
  have diff : N%q=(q-1)*d+M%q := by omega
  have lt := Nat.mod_lt N (by omega : 0<q)
  by_cases zero : d=0
  · rw [zero,Nat.add_zero] at div
    have rem : N%q=M%q := by simpa [zero] using diff
    left
    calc
      N = N%q+q*(N/q) := (Nat.mod_add_div N q).symm
      _ = M := by rw [rem,← div,Nat.mod_add_div]
  · have dlo : 1≤d := Nat.one_le_iff_ne_zero.mpr zero
    have lo : q-1≤(q-1)*d := by simpa using Nat.mul_le_mul_left (q-1) dlo
    have mp : 0<M/q := by
      rw [div]
      exact lt_of_lt_of_le (Nat.pos_of_ne_zero zero) (Nat.le_add_left d (N/q))
    exact Or.inr ⟨by omega,by omega,mp⟩

/-- The first newly observed victim is optional: empty and
singleton circles have no such victim. -/
def circleSweepVictimSummary (q N : ℕ) : ℕ × Option ℕ :=
  let live := (circleRun q (N/q) (List.range' 1 N)).2
  (live.length,(circleDelete q live).map Prod.fst)

private theorem circleSweepVictimSummary_ordered {q N M : ℕ} (hq : 2≤q)
    (ord : N/q≤M/q) (eq : circleSweepVictimSummary q N=circleSweepVictimSummary q M) :
    N=M ∨ (N=q-1 ∧ M=q) := by
  have obs := eq
  simp only [circleSweepVictimSummary,circleRun_firstSweep_by_rank _ _ hq,List.length_map,
    Prod.mk.injEq] at obs
  rcases sweep_tied_lengths_of_order hq ord obs.1 with same | ⟨nr,mr,mp⟩
  · exact Or.inl same
  · by_cases long : q≤(sweepResumeRanks q N).length
    · have hN := circle_next_victim_after_sweep_of_long hq long
      have hM := circle_next_victim_after_sweep_of_long hq (obs.1 ▸ long)
      dsimp only at hN hM
      rw [circleRun_firstSweep_by_rank _ _ hq] at hN hM
      rw [hN,hM,nr,mr,Nat.sub_zero,show q-(q-1)=1 by omega] at obs
      have c := (firstSweepSeat_injective q) (Option.some.inj obs.2)
      omega
    · have base : (sweepResumeRanks q M).length=(q-1)*(M/q) := by
        simp [sweepResumeRanks,mr]
      have md : M/q=1 := by
        by_contra diff
        have ge : 2≤M/q := by omega
        have lower := Nat.mul_le_mul_left (q-1) ge
        rw [Nat.mul_two] at lower
        omega
      have md' := Nat.mod_add_div M q
      rw [mr,md,Nat.mul_one,Nat.zero_add] at md'
      have bound : (q-1)*(N/q)=0 := by
        have len : q-1+(q-1)*(N/q)=q-1 := by
          simpa [sweepResumeRanks,nr,mr,md] using obs.1
        omega
      exact Or.inr ⟨by
        have ndiv := (Nat.mul_eq_zero.mp bound).resolve_left (by omega : q-1≠0)
        simpa [nr,ndiv] using (Nat.mod_add_div N q).symm,md'.symm⟩

/-- A smaller observation works as well: the survivor count and
the original label of just the next victim distinguish every
circle size except the same `q-1` / `q` boundary pair. -/
theorem circle_after_sweep_victim_summary_iff {q N M : ℕ} (hq : 2≤q) :
    circleSweepVictimSummary q N=circleSweepVictimSummary q M ↔
      N=M ∨ (N=q-1 ∧ M=q) ∨ (N=q ∧ M=q-1) := by
  constructor
  · intro eq
    rcases le_total (N/q) (M/q) with h | h
    · rcases circleSweepVictimSummary_ordered hq h eq with same | bound
      · exact Or.inl same
      · exact Or.inr (Or.inl bound)
    · rcases circleSweepVictimSummary_ordered hq h eq.symm with same | bound
      · exact Or.inl same.symm
      · exact Or.inr (Or.inr ⟨bound.2,bound.1⟩)
  · intro h
    rw [circleSweepVictimSummary,circleSweepVictimSummary,
      circleRun_firstSweep_by_rank _ _ hq,circleRun_firstSweep_by_rank _ _ hq,
      (sweepResumeRanks_eq_iff hq).mpr h]

/-- Arithmetic decoder for a genuine post-sweep observation.
It uses only the observed survivor count, the next victim, and the
known counting step. On the exceptional pair it chooses size `q`. -/
def circleSweepDecode (q : ℕ) (obs : ℕ × Option ℕ) : ℕ :=
  let L := obs.1
  let upper := L+L/(q-1)
  if q≤L ∧ obs.2=some 1 then upper-1 else upper

/-- The decoder recovers the true size except at the one
indistinguishable boundary, where both inputs decode to `q`. -/
theorem circleSweepDecode_correct {q N : ℕ} (hq : 2≤q) :
    circleSweepDecode q (circleSweepVictimSummary q N)=
      if N=q-1 then q else N := by
  let L := (circleSweepVictimSummary q N).1
  let m := N/q
  let r := N%q
  have qp : 0<q := by omega
  have pos : 0<q-1 := by omega
  have rlt : r<q := Nat.mod_lt _ qp
  have count : L=r+(q-1)*m := by
    simp [L,circleSweepVictimSummary,circleRun_firstSweep_by_rank _ _ hq,sweepResumeRanks,r,m]
  have factor : (q-1)*m+m=q*m := by
    calc
      _ = (q-1)*m+1*m := by rw [Nat.one_mul]
      _ = _ := by rw [← Nat.add_mul,Nat.sub_add_cancel (by omega : 1≤q)]
  have total : N=L+m := by
    rw [count,Nat.add_assoc,factor]
    exact (Nat.mod_add_div N q).symm
  have victim (h : q≤L) :
      (circleSweepVictimSummary q N).2=some (firstSweepSeat q (q-r)) := by
    have long : q≤(sweepResumeRanks q N).length := by
      simpa only [L,circleSweepVictimSummary,circleRun_firstSweep_by_rank _ _ hq,
        List.length_map] using h
    exact circle_next_victim_after_sweep_of_long hq long
  have one : firstSweepSeat q 1=1 := by simp [firstSweepSeat]
  change (if q≤L ∧ (circleSweepVictimSummary q N).2=some 1
      then L+L/(q-1)-1 else L+L/(q-1)) = _
  by_cases last : r=q-1
  · have quotient : L/(q-1)=m+1 := by
      rw [count,last,Nat.add_comm,← Nat.mul_succ,Nat.mul_div_cancel_left _ pos]
    by_cases long : q≤L
    · have first := victim long
      rw [last,show q-(q-1)=1 by omega,one] at first
      have nlo : L≤N := total.symm ▸ Nat.le_add_right L m
      rw [ite_eq_left ⟨long,first⟩,quotient,ite_eq_right (by omega : N≠q-1),
        ← Nat.add_assoc,Nat.add_sub_cancel,← total]
    · have prod : (q-1)*m=0 := by omega
      have zero := (Nat.mul_eq_zero.mp prod).resolve_left (Nat.ne_of_gt pos)
      have eqN : N=q-1 := by
        simp only [total,count,last,zero,Nat.mul_zero,Nat.add_zero]
      rw [ite_eq_right (fun h ↦ long h.1),quotient,ite_eq_left eqN,
        count,last,zero,Nat.mul_zero,Nat.add_zero]
      exact Nat.sub_add_cancel (by omega)
  · have smaller : r<q-1 := by omega
    have quotient : L/(q-1)=m := by
      rw [count,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt smaller,Nat.zero_add]
    have other : N≠q-1 := by
      intro eq
      apply last
      dsimp only [r]
      rw [eq,Nat.mod_eq_of_lt (by omega : q-1<q)]
    have no : ¬(q≤L ∧ (circleSweepVictimSummary q N).2=some 1) := by
      rintro ⟨long,label⟩
      have eq := Option.some.inj ((victim long).symm.trans label)
      rw [← one] at eq
      have same := firstSweepSeat_injective q eq
      omega
    rw [ite_eq_right no,quotient,ite_eq_right other,← total]

/-- Recover both compatible sizes at the indistinguishable boundary
and the single compatible size everywhere else. -/
def circleSweepDecodeSizes (q : ℕ) (obs : ℕ × Option ℕ) : List ℕ :=
  let size := circleSweepDecode q obs
  if size=q then [q-1,q] else [size]

theorem circleSweepDecodeSizes_spec {q N M : ℕ} (hq : 2≤q) :
    M ∈ circleSweepDecodeSizes q (circleSweepVictimSummary q N) ↔
      circleSweepVictimSummary q M=circleSweepVictimSummary q N := by
  unfold circleSweepDecodeSizes
  dsimp only
  rw [circleSweepDecode_correct hq,circle_after_sweep_victim_summary_iff hq]
  have apart : q≠q-1 := by omega
  by_cases low : N=q-1
  · subst N
    simp [apart.symm,or_comm]
  · by_cases high : N=q
    · subst N
      simp [low,or_comm]
    · simp [low,high]

/-- Keeping just the compact observation and decoding its
representative suffices to recover the entire resumed rank list.
Even at the size ambiguity no post-sweep state is lost. -/
theorem circleSweepDecode_resume {q N : ℕ} (hq : 2≤q) :
    sweepResumeRanks q (circleSweepDecode q (circleSweepVictimSummary q N))=
      sweepResumeRanks q N := by
  rw [circleSweepDecode_correct hq]
  split
  · next h => rw [h,sweepResumeRanks_boundary hq]
  · rfl

private def resumeVictimRank (c r i : ℕ) : ℕ :=
  if i<r then c+1+i else 1+(i-r)

private theorem circleDelete_twoResumeRuns_read (f : ℕ → α) (q c r : ℕ) :
    (circleDelete q (twoResumeRuns c r)).map (fun p ↦ f p.1) =
      if r+c<2 then none else some (f (resumeVictimRank c r ((q-1)%(r+c)))) := by
  have len : (twoResumeRuns c r).length=r+c := by simp [twoResumeRuns]
  by_cases small : r+c<2
  · rw [circleDelete,len,ite_eq_left small,ite_eq_left small]
    rfl
  · let i := (q-1)%(r+c)
    have ilt : i<r+c := Nat.mod_lt _ (by omega)
    rw [circleDelete,len,ite_eq_right small,ite_eq_right small]
    dsimp only
    rw [show (q-1)%(r+c)=i from rfl]
    by_cases early : i<r
    · have drop : (twoResumeRuns c r).drop i =
          (c+1+i)::(List.range' (c+1+i+1) (r-i-1) ++ List.range' 1 c) := by
        unfold twoResumeRuns
        rw [List.drop_append_of_le_length (by simpa using early.le),List.drop_range']
        have succ : r-i=(r-i-1)+1 := by omega
        rw [succ,List.range'_succ]
        simp only [Nat.mul_one,Nat.add_sub_cancel,List.cons_append]
      rw [drop,resumeVictimRank,ite_eq_left early]
      rfl
    · have drop : (twoResumeRuns c r).drop i =
          (1+(i-r))::List.range' (1+(i-r)+1) (c-(i-r)-1) := by
        unfold twoResumeRuns
        rw [List.drop_append,List.drop_range',List.length_range',List.drop_range']
        have zero : r-i=0 := by omega
        have succ : c-(i-r)=(c-(i-r)-1)+1 := by omega
        rw [zero,succ,List.range'_succ]
        simp only [List.range'_zero,List.nil_append,Nat.mul_one,Nat.add_sub_cancel]
      rw [drop,resumeVictimRank,ite_eq_right early]
      rfl

/-- Compute the post-sweep observation without making the circle.
The remainder can be smaller than one counting step; the modulus
in the index handles a second wrap as well as the long case. -/
def circleSweepEncode (q N : ℕ) : ℕ × Option ℕ :=
  let r := N%q
  let c := (q-1)*(N/q)
  let L := r+c
  (L, if L<2 then none else some (firstSweepSeat q (resumeVictimRank c r ((q-1)%L))))

theorem circleSweepEncode_eq {q N : ℕ} (hq : 2≤q) :
    circleSweepEncode q N = circleSweepVictimSummary q N := by
  apply Prod.ext
  · simp [circleSweepEncode,circleSweepVictimSummary,circleRun_firstSweep_by_rank _ _ hq,
      sweepResumeRanks]
  · simp only [circleSweepEncode,circleSweepVictimSummary,circleRun_firstSweep_by_rank _ _ hq,
      circleDelete_map,Option.map_map,Function.comp_def]
    exact (circleDelete_twoResumeRuns_read (firstSweepSeat q) q ((q-1)*(N/q)) (N%q)).symm

/-- An arithmetic recognition test on arbitrary observations, using
only decode followed by encode. No circular replay is needed. -/
def circleSweepValidate (q : ℕ) (obs : ℕ × Option ℕ) : Bool :=
  decide (circleSweepEncode q (circleSweepDecode q obs)=obs)

theorem circleSweepValidate_iff {q : ℕ} (hq : 2≤q) (obs : ℕ × Option ℕ) :
    circleSweepValidate q obs=true ↔ ∃ N, circleSweepVictimSummary q N=obs := by
  simp only [circleSweepValidate,decide_eq_true_eq,circleSweepEncode_eq hq]
  constructor
  · intro h
    exact ⟨_,h⟩
  · rintro ⟨N,rfl⟩
    rw [circleSweepDecode_correct hq,circle_after_sweep_victim_summary_iff hq]
    split
    · next eq => exact Or.inr (Or.inr ⟨rfl,eq⟩)
    · exact Or.inl rfl

/-- Recognize a compatible report-three circle and odd Collatz
readout together. The largest compatible size is sufficient for
the seat-fit test; no eliminations need be replayed. -/
theorem circleSweepValidate_odd_readout_iff (obs : ℕ × Option ℕ) {r s z y : ℕ}
    (odd : r%2=1) :
    (∃ N, circleSweepVictimSummary 3 N=obs ∧ FirstSweepSurvivor 3 N r s ∧
      CollatzIterate.collatz r=z ∧ CollatzIterate.collatz z=y) ↔
    circleSweepValidate 3 obs=true ∧ s=firstSweepSeat 3 r ∧
      s≤circleSweepDecode 3 obs ∧ z=2*(s+1) ∧ y=s+1 := by
  have three : 2≤(3:ℕ) := by decide
  have rp : 0<r := by omega
  constructor
  · rintro ⟨N,eq,surv,hz,hy⟩
    have seat := (firstSweepSurvivor_iff three rp).mp surv
    have clocks := firstSweep_three_odd_clocks odd surv
    have upper : N≤circleSweepDecode 3 obs := by
      rw [← eq,circleSweepDecode_correct three]
      split <;> omega
    have sz := hz.symm.trans clocks.1
    have sy : y=s+1 := by rw [← hy,sz,clocks.2]
    exact ⟨(circleSweepValidate_iff three obs).mpr ⟨N,eq⟩,seat.1,seat.2.trans upper,sz,sy⟩
  · rintro ⟨valid,seat,fit,rfl,rfl⟩
    have eq : circleSweepVictimSummary 3 (circleSweepDecode 3 obs)=obs := by
      simpa only [circleSweepValidate,decide_eq_true_eq,circleSweepEncode_eq three] using valid
    have surv := (firstSweepSurvivor_iff three rp).mpr ⟨seat,fit⟩
    have clocks := firstSweep_three_odd_clocks odd surv
    exact ⟨_,eq,surv,clocks.1,clocks.2⟩

/-- A wrong label is rejected even at a possible survivor count;
a short resumed circle can nevertheless wrap and emit a victim. -/
theorem circleSweepValidate_examples :
    circleSweepValidate 3 (4,some 1)=true ∧
    circleSweepValidate 3 (4,some 4)=true ∧
    circleSweepValidate 3 (4,some 2)=false ∧
    circleSweepValidate 5 (3,some 2)=true := by
  decide +kernel

private theorem sweepThree_rank_fits {r N : ℕ} (hr : 0<r) :
    firstSweepSeat 3 r ≤ N ↔ r≤(circleSweepVictimSummary 3 N).1 := by
  rw [← circleSweepEncode_eq (by decide : 2≤(3:ℕ))]
  simp only [firstSweepSeat,circleSweepEncode]
  omega

/-- A single resumed circle witnesses every odd step of the standard
orbit, with the two following standard clock values read from the seat. -/
def circleSweepRealizesOrbit (x : ℕ) (obs : ℕ × Option ℕ) : Prop :=
  ∃ N, circleSweepVictimSummary 3 N=obs ∧
    ∀ t, (citer t x)%2=1 → ∃ s, FirstSweepSurvivor 3 N (citer t x) s ∧
      citer (t+1) x=2*(s+1) ∧ citer (t+2) x=s+1

theorem circleSweepRealizesOrbit_iff (x : ℕ) (obs : ℕ × Option ℕ) :
    circleSweepRealizesOrbit x obs ↔
      circleSweepValidate 3 obs=true ∧
      ∀ t, (citer t x)%2=1 → citer t x≤obs.1 := by
  have three : 2≤(3:ℕ) := by decide
  constructor
  · rintro ⟨N,eq,trace⟩
    refine ⟨(circleSweepValidate_iff three obs).mpr ⟨N,eq⟩,?_⟩
    intro t odd
    obtain ⟨s,live,_,_⟩ := trace t odd
    obtain ⟨rfl,fit⟩ := (firstSweepSurvivor_iff three (by omega)).mp live
    exact eq ▸ (sweepThree_rank_fits (by omega)).mp fit
  · rintro ⟨valid,trace⟩
    obtain ⟨N,eq⟩ := (circleSweepValidate_iff three obs).mp valid
    refine ⟨N,eq,?_⟩
    intro t odd
    have hr : 0<citer t x := by omega
    have fit := (sweepThree_rank_fits hr).mpr (eq.symm ▸ trace t odd)
    have live := (firstSweepSurvivor_iff three hr).mpr ⟨rfl,fit⟩
    have clock := firstSweep_three_odd_clocks odd live
    refine ⟨firstSweepSeat 3 (citer t x),live,clock.1,?_⟩
    change collatz (collatz (citer t x)) = _
    rw [clock.1,clock.2]

/-- Coverage by one actual circle implies eventual periodicity,
but does not identify the cycle. -/
theorem circleSweepRealizesOrbit_eventually_periodic {x : ℕ}
    {obs : ℕ × Option ℕ} (h : circleSweepRealizesOrbit x obs) :
    ∃ i j, i<j ∧ citer i x=citer j x ∧
      ∀ m, citer (j+m) x=citer (i+m) x := by
  have rank := ((circleSweepRealizesOrbit_iff x obs).mp h).2
  apply CollatzBoundedOrbit.bounded_orbit_eventually_periodic x (max x (3*obs.1+1))
  intro t
  induction t with
  | zero => exact Nat.le_max_left _ _
  | succ t ih =>
    change collatz (citer t x) ≤ _
    by_cases even : (citer t x)%2=0
    · rw [collatz_even even]
      exact (Nat.div_le_self _ _).trans ih
    · have odd : (citer t x)%2=1 := by omega
      rw [collatz_odd odd]
      have b := rank t odd
      exact (show 3*citer t x+1≤3*obs.1+1 by omega).trans (Nat.le_max_right _ _)

/-- A bounded orbit admits a single report-three witness circle
for all its odd steps; one can take a circle of size twice the bound. -/
theorem exists_circleSweepRealizesOrbit_of_bounded {x B : ℕ}
    (h : ∀ t, citer t x≤B) :
    circleSweepRealizesOrbit x (circleSweepVictimSummary 3 (2*B)) := by
  have three : 2≤(3:ℕ) := by decide
  apply (circleSweepRealizesOrbit_iff _ _).mpr
  refine ⟨(circleSweepValidate_iff three _).mpr ⟨_,rfl⟩,?_⟩
  intro t _
  have cap : B≤(circleSweepVictimSummary 3 (2*B)).1 := by
    rw [← circleSweepEncode_eq three]
    simp only [circleSweepEncode]
    omega
  exact (h t).trans cap

/-- This criterion transfers the finite-circle obstruction exactly.
It is not a proof that the only eventual cycle is the familiar one. -/
theorem exists_circleSweepRealizesOrbit_iff_eventually_periodic (x : ℕ) :
    (∃ obs, circleSweepRealizesOrbit x obs) ↔
    ∃ i j, i<j ∧ citer i x=citer j x ∧
      ∀ m, citer (j+m) x=citer (i+m) x := by
  constructor
  · rintro ⟨obs,h⟩
    exact circleSweepRealizesOrbit_eventually_periodic h
  · rintro ⟨i,j,hij,_,tail⟩
    let B := (Finset.range j).sup (fun t ↦ citer t x)
    have small : ∀ t, citer t x≤B := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        by_cases ht : t<j
        · exact Finset.le_sup (f := fun t ↦ citer t x) (Finset.mem_range.mpr ht)
        · let m := t-j
          have eq : j+m=t := by dsimp [m]; omega
          have lt : i+m<t := by omega
          rw [← eq,tail m]
          exact ih (i+m) lt
    exact ⟨_,exists_circleSweepRealizesOrbit_of_bounded small⟩


/-- If the largest odd rank is attained, its original seat is exactly
the least circle size that realizes all odd steps of this orbit. -/
theorem circleSweepRealizesOrbit_minimum_size {x R N : ℕ}
    (peak : ∃ t, (citer t x)%2=1 ∧ citer t x=R)
    (upper : ∀ t, (citer t x)%2=1 → citer t x≤R) :
    circleSweepRealizesOrbit x (circleSweepVictimSummary 3 N) ↔
      firstSweepSeat 3 R≤N := by
  obtain ⟨t,odd,eq⟩ := peak
  have rp : 0<R := by omega
  have valid : circleSweepValidate 3 (circleSweepVictimSummary 3 N)=true :=
    (circleSweepValidate_iff (by decide) _).mpr ⟨N,rfl⟩
  rw [circleSweepRealizesOrbit_iff,sweepThree_rank_fits rp]
  exact ⟨fun h ↦ eq ▸ h.2 t odd, fun fit ↦ ⟨valid,fun i oi ↦ (upper i oi).trans fit⟩⟩

/-- A report-three summary supporting the first odd step from three
need not support the whole orbit: the next odd rank is already five. -/
theorem not_circleSweepRealizesOrbit_three_four (v : Option ℕ) :
    ¬ circleSweepRealizesOrbit 3 (4,v) := by
  intro h
  have small := ((circleSweepRealizesOrbit_iff 3 (4,v)).mp h).2 2 (by decide)
  exact (by decide : ¬ citer 2 3≤4) small

/-- Edge between original seats of odd rank in a report-three circle.
Its clock `e` counts the extra halvings after the first two standard steps. -/
def CircleOddSeatEdge (N s t e : ℕ) : Prop :=
  s≤N ∧ t≤N ∧ s%3=1 ∧ t%3=1 ∧
    s+1=2^e*firstSweepCount 3 t

/-- The first positive-time odd state after an odd source occurs at `e+2`. -/
def CircleFirstOddReturn (r z e : ℕ) : Prop :=
  z%2=1 ∧ citer (e+2) r=z ∧ ∀ k≤e, (citer (k+1) r)%2=0

private theorem citer_even_prefix_factor {x a : ℕ}
    (even : ∀ k<a, (citer k x)%2=0) :
    x=2^a*citer a x := by
  induction a with
  | zero => simp [citer]
  | succ a ih =>
    have ea := even a (by omega)
    have rel : citer a x=2*citer (a+1) x := by
      change citer a x=2*collatz (citer a x)
      rw [collatz_even ea]
      omega
    calc
      x=2^a*citer a x := ih fun k hk ↦ even k (by omega)
      _=2^(a+1)*citer (a+1) x := by rw [rel,pow_succ,Nat.mul_assoc]

private theorem circleFirstOddReturn_iff_factor {r z e : ℕ} :
    CircleFirstOddReturn r z e ↔
      z%2=1 ∧ collatz r=2^(e+1)*z := by
  have split (k : ℕ) : citer (k+1) r=citer k (collatz r) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change collatz (citer (k+1) r)=collatz (citer k (collatz r))
      rw [ih]
  constructor
  · rintro ⟨odd,endpt,even⟩
    refine ⟨odd,?_⟩
    have f := citer_even_prefix_factor (x := collatz r) (a := e+1)
      (fun k hk ↦ (split k) ▸ even k (by omega))
    rwa [← split (e+1),endpt] at f
  · rintro ⟨odd,f⟩
    have start : citer 1 r=2^(e+1)*z := f
    refine ⟨odd,?_,?_⟩
    · rw [show e+2=1+(e+1) by omega]
      exact citer_even_suffix r 1 (e+1) z start
    · intro k hk
      have eq : citer 1 r=2^k*(2^(e+1-k)*z) := by
        rw [← Nat.mul_assoc,← pow_add,show k+(e+1-k)=e+1 by omega]
        exact start
      rw [Nat.add_comm k 1,citer_even_suffix _ _ _ _ eq]
      rw [show e+1-k=(e-k)+1 by omega,pow_succ,Nat.mul_comm (2^(e-k)) 2,Nat.mul_assoc]
      omega

theorem circleOddSeatEdge_iff_clock {N r z e : ℕ} (odd : r%2=1) :
    CircleOddSeatEdge N (firstSweepSeat 3 r) (firstSweepSeat 3 z) e ↔
    firstSweepSeat 3 r≤N ∧ firstSweepSeat 3 z≤N ∧ CircleFirstOddReturn r z e := by
  have rp : 0<r := by omega
  have three : 2≤(3:ℕ) := by decide
  have sr : firstSweepSeat 3 r%3=1 := by unfold firstSweepSeat; omega
  have clk : collatz r=2*(firstSweepSeat 3 r+1) := by rw [collatz_odd odd]; unfold firstSweepSeat; omega
  have zr : firstSweepSeat 3 z%3=1 ↔ z%2=1 := by unfold firstSweepSeat; omega
  constructor
  · rintro ⟨fit,fitz,_,sz,read⟩
    have zo := zr.mp sz
    have zp : 0<z := by omega
    have rank := (firstSweepSeat_spec three zp).2.2
    refine ⟨fit,fitz,circleFirstOddReturn_iff_factor.mpr ⟨zo,?_⟩⟩
    rw [rank] at read
    rw [clk,read,pow_succ,Nat.mul_comm (2^e) 2,Nat.mul_assoc]
  · rintro ⟨fit,fitz,clock⟩
    obtain ⟨zo,read⟩ := circleFirstOddReturn_iff_factor.mp clock
    refine ⟨fit,fitz,sr,zr.mpr zo,?_⟩
    rw [(firstSweepSeat_spec three (by omega : 0<z)).2.2]
    rw [clk,pow_succ,Nat.mul_comm (2^e) 2,Nat.mul_assoc] at read
    omega

theorem circleOddSeatEdge_inverse_iff {N s t e : ℕ} (ht : t≤N) (oddSeat : t%3=1) :
    CircleOddSeatEdge N s t e ↔
      s=2^e*firstSweepCount 3 t-1 ∧
      2^e*firstSweepCount 3 t≤N+1 ∧
      (2^e*firstSweepCount 3 t)%3=2 := by
  have pos : 0<firstSweepCount 3 t := by rw [firstSweepCount_eq]; omega
  have power : 0<2^e := by positivity
  have bp := Nat.mul_pos power pos
  unfold CircleOddSeatEdge
  omega

private theorem two_pow_mod_three_seat (e : ℕ) :
    2^e%3=(if e%2=0 then 1 else 2) := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [pow_succ,Nat.mul_mod,ih]
    by_cases he : e%2=0
    · rw [ite_eq_left he,ite_eq_right (by omega)]
    · rw [ite_eq_right he,ite_eq_left (by omega)]

/-- The inverse branch is unique at each clock, restricted by the
circle boundary and a parity rule depending on the target rank. -/
theorem circleOddSeatEdge_inverse_parity_iff {N s t e : ℕ}
    (ht : t≤N) (oddSeat : t%3=1) :
    CircleOddSeatEdge N s t e ↔
      s=2^e*firstSweepCount 3 t-1 ∧
      2^e*firstSweepCount 3 t≤N+1 ∧
      (firstSweepCount 3 t%3=1 ∧ e%2=1 ∨
        firstSweepCount 3 t%3=2 ∧ e%2=0) := by
  rw [circleOddSeatEdge_inverse_iff ht oddSeat,Nat.mul_mod,two_pow_mod_three_seat]
  by_cases he : e%2=0
  · rw [ite_eq_left he]
    omega
  · rw [ite_eq_right he]
    omega

/-- Enlarging a circle changes only which vertices fit, not
the clocks or edges between the old vertices. -/
theorem circleOddSeatEdge_restrict {N M s t e : ℕ} (h : N≤M) :
    CircleOddSeatEdge N s t e ↔
      CircleOddSeatEdge M s t e ∧ s≤N ∧ t≤N := by
  unfold CircleOddSeatEdge
  constructor
  · rintro ⟨hs,ht,rest⟩
    exact ⟨⟨hs.trans h,ht.trans h,rest⟩,hs,ht⟩
  · rintro ⟨⟨_,_,rest⟩,hs,ht⟩
    exact ⟨hs,ht,rest⟩

/-- A target whose rank is divisible by three has no incoming edge,
regardless of the size of the circle. -/
theorem circleOddSeatEdge_no_incoming_of_three_dvd {N s t e : ℕ}
    (edge : CircleOddSeatEdge N s t e) :
    firstSweepCount 3 t%3≠0 := by
  obtain ⟨hs,ht,os,ot,read⟩ := edge
  intro zero
  have p : (2^e*firstSweepCount 3 t)%3=0 := by
    rw [Nat.mul_mod,zero,Nat.mul_zero,Nat.zero_mod]
  omega

/-- The graph on odd-ranked seats has no spurious edges:
reading the actual two ranks recovers the first odd return. -/
theorem circleOddSeatEdge_iff_actual_ranks {N s t e : ℕ}
    (os : s%3=1) (ot : t%3=1) :
    CircleOddSeatEdge N s t e ↔
      s≤N ∧ t≤N ∧ CircleFirstOddReturn (firstSweepCount 3 s) (firstSweepCount 3 t) e := by
  have three : 2≤(3:ℕ) := by decide
  have ro : firstSweepCount 3 s%2=1 := by rw [firstSweepCount_eq]; omega
  have p := circleOddSeatEdge_iff_clock (N:=N) (z:=firstSweepCount 3 t) (e:=e) ro
  rwa [firstSweepSeat_count three (by omega : s%3≠0),
    firstSweepSeat_count three (by omega : t%3≠0)] at p

private theorem circleFirstOddReturn_clock_unique {r z z' e f : ℕ}
    (a : CircleFirstOddReturn r z e) (b : CircleFirstOddReturn r z' f) : e=f := by
  have notLt {u v g h : ℕ} (p : CircleFirstOddReturn r u g)
      (q : CircleFirstOddReturn r v h) : ¬ g<h := by
    intro lt
    have even := q.2.2 (g+1) (by omega)
    rw [show g+1+1=g+2 by omega,p.2.1,p.1] at even
    omega
  have h₁ := notLt a b
  have h₂ := notLt b a
  omega

/-- If the successor is inside, its seat and clock are uniquely
determined; truncation may remove that successor. -/
theorem circleOddSeatEdge_functional {N s t u e f : ℕ}
    (a : CircleOddSeatEdge N s t e) (b : CircleOddSeatEdge N s u f) :
    t=u ∧ e=f := by
  have p := ((circleOddSeatEdge_iff_actual_ranks a.2.2.1 a.2.2.2.1).mp a).2.2
  have q := ((circleOddSeatEdge_iff_actual_ranks b.2.2.1 b.2.2.2.1).mp b).2.2
  have clocks := circleFirstOddReturn_clock_unique p q
  have rank : firstSweepCount 3 t=firstSweepCount 3 u := by
    rw [clocks] at p
    exact p.2.1.symm.trans q.2.1
  have three : 2≤(3:ℕ) := by decide
  exact ⟨(firstSweepSeat_count three (by have := a.2.2.2.1; omega : t%3≠0)).symm.trans
    (rank ▸ firstSweepSeat_count three (by have := b.2.2.2.1; omega : u%3≠0)),clocks⟩

theorem circleOddSeatEdge_example :
    CircleOddSeatEdge 7 4 7 0 ∧ CircleOddSeatEdge 7 7 1 3 ∧
    ¬ CircleOddSeatEdge 6 4 7 0 := by unfold CircleOddSeatEdge; decide +kernel

/-- A path of genuine edges; weight is elapsed standard Collatz time,
not the number of edges. The zero-edge walk still needs a vertex. -/
inductive CircleOddSeatWalk (N : ℕ) : ℕ → ℕ → ℕ → Prop
  | stop {s} (fit : s≤N) (oddSeat : s%3=1) : CircleOddSeatWalk N s s 0
  | step {s v t e k} (edge : CircleOddSeatEdge N s v e)
      (tail : CircleOddSeatWalk N v t k) : CircleOddSeatWalk N s t (e+2+k)

private theorem oddSeat_rank_odd {s : ℕ} (h : s%3=1) :
    firstSweepCount 3 s%2=1 := by rw [firstSweepCount_eq]; omega

private theorem oddSeat_rank_seat {s : ℕ} (h : s%3=1) :
    firstSweepSeat 3 (firstSweepCount 3 s)=s :=
  firstSweepSeat_count (by decide) (by omega)

private theorem seat_at_odd_rank {r : ℕ} (h : r%2=1) :
    firstSweepSeat 3 r%3=1 := by unfold firstSweepSeat; omega

private theorem count_at_odd_rank {r : ℕ} (h : r%2=1) :
    firstSweepCount 3 (firstSweepSeat 3 r)=r :=
  (firstSweepSeat_spec (by decide) (by omega : 0<r)).2.2

private theorem circleOddSeatWalk_sound {N s t k : ℕ}
    (walk : CircleOddSeatWalk N s t k) :
    citer k (firstSweepCount 3 s)=firstSweepCount 3 t ∧
      ∀ i≤k, (citer i (firstSweepCount 3 s))%2=1 →
        firstSweepSeat 3 (citer i (firstSweepCount 3 s))≤N := by
  induction walk with
  | @stop s fit os =>
    refine ⟨rfl,?_⟩
    intro i hi _
    simpa [Nat.eq_zero_of_le_zero hi,citer,oddSeat_rank_seat os] using fit
  | @step s v t e k edge tail ih =>
    have fit := edge.1
    have os := edge.2.2.1
    have ov := edge.2.2.2.1
    obtain ⟨_,_,_,step,even⟩ := (circleOddSeatEdge_iff_actual_ranks os ov).mp edge
    refine ⟨?_,?_⟩
    · rw [CollatzLeastCounterexample.citer_add,step,ih.1]
    · intro i hi odd
      by_cases small : i<e+2
      · by_cases zero : i=0
        · simpa [zero,citer,oddSeat_rank_seat os] using fit
        · have eo := even (i-1) (by omega)
          rw [show i-1+1=i by omega,odd] at eo
          omega
      · have split : e+2+(i-(e+2))=i := by omega
        have shift : citer i (firstSweepCount 3 s)=citer (i-(e+2)) (firstSweepCount 3 v) := by
          calc
            _ = citer (e+2+(i-(e+2))) (firstSweepCount 3 s) := by rw [split]
            _ = _ := by rw [CollatzLeastCounterexample.citer_add,step]
        rw [shift] at odd ⊢
        exact ih.2 _ (by omega) odd

private theorem circleOddSeatWalk_complete (N k r : ℕ)
    (odd : r%2=1) (last : (citer k r)%2=1)
    (fits : ∀ i≤k, (citer i r)%2=1 → firstSweepSeat 3 (citer i r)≤N) :
    CircleOddSeatWalk N (firstSweepSeat 3 r) (firstSweepSeat 3 (citer k r)) k := by
  induction k using Nat.strong_induction_on generalizing r with
  | _ k ih =>
    have fit := fits 0 (Nat.zero_le _) odd
    by_cases zero : k=0
    · subst k
      exact .stop fit (seat_at_odd_rank odd)
    · have hit : ∃ d, 0<d ∧ (citer d r)%2=1 := ⟨k,by omega,last⟩
      let d := Nat.find hit
      have found : 0<d ∧ (citer d r)%2=1 := Nat.find_spec hit
      have dk : d≤k := Nat.find_min' hit ⟨by omega,last⟩
      have tOne : citer 1 r%2=0 := by
        change collatz r%2=0
        rw [collatz_odd odd]
        omega
      have two : 2≤d := by
        by_contra notTwo
        have one : d=1 := by omega
        rw [one,tOne] at found
        omega
      let e := d-2
      have de : e+2=d := by dsimp [e]; omega
      have first : CircleFirstOddReturn r (citer d r) e := by
        refine ⟨found.2,by rw [de],?_⟩
        intro i hi
        have no := Nat.find_min hit (show i+1<d by omega)
        by_contra notEven
        exact no ⟨by omega,by omega⟩
      have edge := (circleOddSeatEdge_iff_clock odd).mpr
        ⟨fit,fits d dk found.2,first⟩
      have split : d+(k-d)=k := by omega
      have endpt : citer (k-d) (citer d r)=citer k r := by
        rw [← CollatzLeastCounterexample.citer_add,split]
      have tail := ih (k-d) (by omega) (citer d r) found.2
        (endpt.symm ▸ last) (fun i hi oi ↦ by
          rw [← CollatzLeastCounterexample.citer_add] at oi ⊢
          exact fits _ (by omega) oi)
      simpa only [de,split,endpt] using (CircleOddSeatWalk.step edge tail)

/-- Walks between odd-ranked seats preserve the exact clock.
A segment lifts iff its odd instants, including both endpoints,
fit in the same circle. Even clock states need no seats. -/
theorem circleOddSeatWalk_iff_segment {N s t k : ℕ}
    (os : s%3=1) (ot : t%3=1) :
    CircleOddSeatWalk N s t k ↔
    citer k (firstSweepCount 3 s)=firstSweepCount 3 t ∧
      ∀ i≤k, (citer i (firstSweepCount 3 s))%2=1 →
        firstSweepSeat 3 (citer i (firstSweepCount 3 s))≤N := by
  constructor
  · exact circleOddSeatWalk_sound
  · rintro ⟨last,fits⟩
    have w := circleOddSeatWalk_complete N k (firstSweepCount 3 s) (oddSeat_rank_odd os)
      (last.symm ▸ oddSeat_rank_odd ot) fits
    rwa [last,oddSeat_rank_seat os,oddSeat_rank_seat ot] at w

/-- This preserves all return times, in particular the least positive period
when it exists. No assertion is made here that the orbit returns. -/
theorem circleOddSeatWalk_cycle_iff {r k : ℕ} (odd : r%2=1) :
    (∃ N, CircleOddSeatWalk N (firstSweepSeat 3 r) (firstSweepSeat 3 r) k) ↔
    citer k r=r := by
  constructor
  · rintro ⟨N,walk⟩
    simpa only [count_at_odd_rank odd] using (circleOddSeatWalk_sound walk).1
  · intro closed
    let N := (Finset.range (k+1)).sup (fun i ↦ firstSweepSeat 3 (citer i r))
    have w := circleOddSeatWalk_complete N k r odd (closed.symm ▸ odd)
      (fun i hi _ ↦ Finset.le_sup (f := fun i ↦ firstSweepSeat 3 (citer i r))
        (Finset.mem_range.mpr (by omega)))
    rw [closed] at w
    exact ⟨N,w⟩

theorem circleOddSeatWalk_append {N s t u k l : ℕ}
    (a : CircleOddSeatWalk N s t k) (b : CircleOddSeatWalk N t u l) :
    CircleOddSeatWalk N s u (k+l) := by
  induction a with
  | stop _ _ => simpa only [Nat.zero_add] using b
  | step edge _ ih =>
    rw [Nat.add_assoc]
    exact .step edge (ih b)

/-- Only odd instants cost seats. In particular a large intermediate
even value is not a reason to enlarge the circle. -/
def circleOddSeatSegmentCapacity (r k : ℕ) : ℕ :=
  (Finset.range (k+1)).sup fun i ↦
    if citer i r%2=1 then firstSweepSeat 3 (citer i r) else 0

theorem circleOddSeatWalk_exact_size {N r k : ℕ}
    (odd : r%2=1) (last : citer k r%2=1) :
    CircleOddSeatWalk N (firstSweepSeat 3 r) (firstSweepSeat 3 (citer k r)) k ↔
      circleOddSeatSegmentCapacity r k≤N := by
  rw [circleOddSeatWalk_iff_segment (seat_at_odd_rank odd) (seat_at_odd_rank last),
    count_at_odd_rank odd,count_at_odd_rank last,eq_self,true_and]
  unfold circleOddSeatSegmentCapacity
  rw [Finset.sup_le_iff]
  constructor
  · intro fits i hi
    have le : i≤k := by have := Finset.mem_range.mp hi; omega
    by_cases oi : citer i r%2=1
    · simpa only [ite_eq_left oi] using fits i le oi
    · simp [oi]
  · intro fits i hi oi
    have cap := fits i (Finset.mem_range.mpr (by omega))
    simpa only [ite_eq_left oi] using cap


/-- Restriction to a smaller circle is exact: require all visited odd seats
to fit, not just the two endpoint seats. The standard clock does not change. -/
theorem circleOddSeatWalk_restrict {N M s t k : ℕ} (le : N ≤ M)
    (os : s % 3 = 1) (ot : t % 3 = 1) :
    CircleOddSeatWalk N s t k ↔
      CircleOddSeatWalk M s t k ∧
        circleOddSeatSegmentCapacity (firstSweepCount 3 s) k ≤ N := by
  rw [circleOddSeatWalk_iff_segment os ot, circleOddSeatWalk_iff_segment os ot]
  unfold circleOddSeatSegmentCapacity
  rw [Finset.sup_le_iff]
  constructor
  · rintro ⟨last, fits⟩
    refine ⟨⟨last, fun i hi oi ↦ (fits i hi oi).trans le⟩, ?_⟩
    intro i hi
    have ik : i ≤ k := by have := Finset.mem_range.mp hi; omega
    by_cases oi : citer i (firstSweepCount 3 s) % 2 = 1
    · simpa only [ite_eq_left oi] using fits i ik oi
    · simp [oi]
  · rintro ⟨⟨last, _⟩, fits⟩
    refine ⟨last, ?_⟩
    intro i hi oi
    have cap := fits i (Finset.mem_range.mpr (by omega))
    simpa only [ite_eq_left oi] using cap

/-- A finite collection of actual odd-to-odd clock segments fits simultaneously
in exactly the circles whose size is at least the maximum of the individual
capacities. An empty collection imposes no lower bound beyond zero. -/
theorem circleOddSeatWalk_family_exact_size {ι : Type*} (I : Finset ι)
    (r k : ι → ℕ) (N : ℕ)
    (first : ∀ j ∈ I, r j % 2 = 1)
    (last : ∀ j ∈ I, citer (k j) (r j) % 2 = 1) :
    (∀ j ∈ I, CircleOddSeatWalk N (firstSweepSeat 3 (r j))
      (firstSweepSeat 3 (citer (k j) (r j))) (k j)) ↔
    I.sup (fun j ↦ circleOddSeatSegmentCapacity (r j) (k j)) ≤ N := by
  rw [Finset.sup_le_iff]
  constructor
  · intro paths j hj
    exact (circleOddSeatWalk_exact_size (first j hj) (last j hj)).mp (paths j hj)
  · intro fits j hj
    exact (circleOddSeatWalk_exact_size (first j hj) (last j hj)).mpr (fits j hj)
/-- The inverse layer of a fixed endpoint and elapsed clock restricts
by the full capacity of each predecessor path, not just its initial seat. -/
theorem circleOddSeatInverseLayer_restrict {N M t k : ℕ} (le : N ≤ M) (ot : t % 3 = 1) :
    {s : ℕ | CircleOddSeatWalk N s t k} =
      {s : ℕ | CircleOddSeatWalk M s t k ∧
        circleOddSeatSegmentCapacity (firstSweepCount 3 s) k ≤ N} := by
  ext s
  change CircleOddSeatWalk N s t k ↔ CircleOddSeatWalk M s t k ∧
    circleOddSeatSegmentCapacity (firstSweepCount 3 s) k ≤ N
  have sourceOdd {L : ℕ} (w : CircleOddSeatWalk L s t k) : s % 3 = 1 := by
    cases w with
    | stop _ odd => exact odd
    | step edge _ => exact edge.2.2.1
  constructor
  · intro w
    exact (circleOddSeatWalk_restrict le (sourceOdd w) ot).mp w
  · intro w
    exact (circleOddSeatWalk_restrict le (sourceOdd w.1) ot).mpr w

/-- From odd state three to odd state one, both endpoint seats fit in
a four-person circle, but the interior odd state makes seven necessary. -/
theorem circleOddSeatWalk_three_to_one {N : ℕ} :
    CircleOddSeatWalk N 4 1 7 ↔ 7≤N := by
  have eq : firstSweepSeat 3 (citer 7 3)=1 := by decide
  have src : firstSweepSeat 3 3=4 := by decide
  have cap : circleOddSeatSegmentCapacity 3 7=7 := by decide +kernel
  have h := circleOddSeatWalk_exact_size (N:=N) (r:=3) (k:=7) (by decide) (by decide)
  rwa [src,eq,cap] at h

/-- A finite segment is present in a cofinal family of circles exactly when
it is a true integer-clock segment. This union does not assert boundedness
of any entire orbit. -/
theorem circleOddSeatWalk_cofinal_iff {r s k : ℕ}
    (hr : r % 2 = 1) (hs : s % 2 = 1)
    (size : ℕ → ℕ) (cofinal : ∀ B, ∃ i, B ≤ size i) :
    (∃ i, CircleOddSeatWalk (size i) (firstSweepSeat 3 r) (firstSweepSeat 3 s) k) ↔
      citer k r = s := by
  constructor
  · rintro ⟨i, w⟩
    have hw := (circleOddSeatWalk_iff_segment (seat_at_odd_rank hr) (seat_at_odd_rank hs)).mp w
    simpa only [count_at_odd_rank hr, count_at_odd_rank hs] using hw.1
  · intro h
    subst s
    obtain ⟨i, hi⟩ := cofinal (circleOddSeatSegmentCapacity r k)
    exact ⟨i, (circleOddSeatWalk_exact_size hr hs).mpr hi⟩

/-- Two paths that meet at an odd state are realized in a common stage,
with their original, possibly different, clocks. -/
theorem circleOddSeatMeeting_cofinal_iff {r s u a b : ℕ}
    (hr : r % 2 = 1) (hs : s % 2 = 1) (hu : u % 2 = 1)
    (size : ℕ → ℕ) (cofinal : ∀ B, ∃ i, B ≤ size i) :
    (∃ i, CircleOddSeatWalk (size i) (firstSweepSeat 3 r) (firstSweepSeat 3 u) a ∧
          CircleOddSeatWalk (size i) (firstSweepSeat 3 s) (firstSweepSeat 3 u) b) ↔
      citer a r = u ∧ citer b s = u := by
  constructor
  · rintro ⟨i, w, v⟩
    exact ⟨(circleOddSeatWalk_cofinal_iff hr hu size cofinal).mp ⟨i, w⟩,
           (circleOddSeatWalk_cofinal_iff hs hu size cofinal).mp ⟨i, v⟩⟩
  · rintro ⟨h, g⟩
    obtain ⟨i, hi⟩ := cofinal (max (circleOddSeatSegmentCapacity r a)
      (circleOddSeatSegmentCapacity s b))
    have w := (circleOddSeatWalk_exact_size (N := size i) hr (h.symm ▸ hu)).mpr
      ((le_max_left _ _).trans hi)
    have v := (circleOddSeatWalk_exact_size (N := size i) hs (g.symm ▸ hu)).mpr
      ((le_max_right _ _).trans hi)
    rw [h] at w
    rw [g] at v
    exact ⟨i, w, v⟩

/-- The capacity quantifiers cannot be interchanged: the successor path,
unrelated to a putative unbounded Collatz orbit, is already a countermodel. -/
theorem prefixCapacity_quantifier_counterexample :
    (∀ t : ℕ, ∃ N : ℕ, ∀ i ≤ t, i + 1 ≤ N) ∧
      ¬ (∃ N : ℕ, ∀ i : ℕ, i + 1 ≤ N) := by
  constructor
  · intro t
    exact ⟨t + 1, fun i hi ↦ Nat.succ_le_succ hi⟩
  · rintro ⟨N, h⟩
    have := h N
    omega

/-- An actual first-return edge is a loop modulo four but not an
integer return: the odd states five and one are different. -/
theorem circleOddSeat_modFour_loop_not_return :
    CircleOddSeatEdge 7 7 1 3 ∧ 5 % 4 = (1 : ℕ) % 4 ∧ citer 5 5 = 1 ∧
      citer 5 5 ≠ 5 := by
  exact ⟨circleOddSeatEdge_example.2.1, by decide, by decide, by decide⟩

/-- The number of standard clock slots used in the finite-circle test:
one for each odd-ranked seat and at most one for each positive even
value up to twice the largest seat plus two. -/
def circleOddSeatHorizon (N : ℕ) : ℕ := (N+2)/3 + N+1

private def circleOddSeatClockSlot (N x : ℕ) : ℕ :=
  if x%2=1 then x/2 else (N+2)/3 + (x/2-1)

private theorem circleOddSeatClockSlot_lt {N x : ℕ} (_pos : 0<x) (top : x≤2*(N+1))
    (fit : x%2=1 → firstSweepSeat 3 x≤N) :
    circleOddSeatClockSlot N x < circleOddSeatHorizon N := by
  unfold circleOddSeatClockSlot circleOddSeatHorizon
  by_cases odd : x%2=1
  · have atSeat := fit odd
    unfold firstSweepSeat at atSeat
    rw [ite_eq_left odd]
    omega
  · rw [ite_eq_right odd]
    omega

private theorem circleOddSeatClockSlot_inj {N x y : ℕ}
    (xp : 0<x) (yp : 0<y)
    (xf : x%2=1 → firstSweepSeat 3 x≤N)
    (yf : y%2=1 → firstSweepSeat 3 y≤N)
    (eq : circleOddSeatClockSlot N x = circleOddSeatClockSlot N y) : x=y := by
  unfold circleOddSeatClockSlot at eq
  by_cases ox : x%2=1 <;> by_cases oy : y%2=1
  · simp only [ite_eq_left ox,ite_eq_left oy] at eq
    omega
  · have h := xf ox
    unfold firstSweepSeat at h
    rw [ite_eq_left ox,ite_eq_right oy] at eq
    omega
  · have h := yf oy
    unfold firstSweepSeat at h
    rw [ite_eq_right ox,ite_eq_left oy] at eq
    omega
  · rw [ite_eq_right ox,ite_eq_right oy] at eq
    omega

private theorem circleOddSeat_clock_bounds {N r T : ℕ} (odd : r%2=1)
    (fits : ∀ t≤T, citer t r%2=1 → firstSweepSeat 3 (citer t r)≤N) :
    ∀ t≤T, 0<citer t r ∧ citer t r≤2*(N+1) := by
  intro t
  induction t with
  | zero =>
    intro _
    have fit := fits 0 (Nat.zero_le _) odd
    change firstSweepSeat 3 r≤N at fit
    unfold firstSweepSeat at fit
    change 0<r ∧ r≤2*(N+1)
    omega
  | succ t ih =>
    intro ht
    obtain ⟨positive,upper⟩ := ih (by omega)
    change 0<collatz (citer t r) ∧ collatz (citer t r)≤2*(N+1)
    by_cases even : citer t r%2=0
    · rw [collatz_even even]
      omega
    · have ot : citer t r%2=1 := by omega
      have fit := fits t (by omega) ot
      unfold firstSweepSeat at fit
      rw [collatz_odd ot]
      omega

/-- If no odd seat has escaped in this window, two exact standard
clock states already coincide within the window. -/
theorem circleOddSeatPrefix_repeat {N r : ℕ} (odd : r%2=1)
    (fits : ∀ t≤circleOddSeatHorizon N, citer t r%2=1 →
      firstSweepSeat 3 (citer t r)≤N) :
    ∃ i j, i<j ∧ j≤circleOddSeatHorizon N ∧ citer i r=citer j r := by
  let H := circleOddSeatHorizon N
  have hp : 0<H := by unfold H circleOddSeatHorizon; omega
  have add : H-1+1=H := by omega
  have plus : H-1+2=H+1 := by omega
  have bounds := circleOddSeat_clock_bounds odd fits
  let f : Fin (H-1+2) → Fin (H-1+1) := fun t ↦
    have le : t.val≤H := by have := t.isLt; omega
    ⟨circleOddSeatClockSlot N (citer t.val r), by
      rw [add]
      exact circleOddSeatClockSlot_lt (bounds _ le).1 (bounds _ le).2 (fits _ le)⟩
  obtain ⟨i,j,lt,eq⟩ := CollatzBoundedOrbit.pigeon (H-1) f
  have hi : i.val≤H := by have := i.isLt; omega
  have hj : j.val≤H := by have := j.isLt; omega
  have val := congrArg Fin.val eq
  change circleOddSeatClockSlot N (citer i.val r)=circleOddSeatClockSlot N (citer j.val r) at val
  exact ⟨i.val,j.val,lt,hj,
    circleOddSeatClockSlot_inj (bounds _ hi).1 (bounds _ hj).1 (fits _ hi) (fits _ hj) val⟩

private theorem circleOddSeat_no_exit_of_repeat {N r T i j : ℕ}
    (ij : i<j) (jT : j≤T) (eq : citer i r=citer j r)
    (fits : ∀ t≤T, citer t r%2=1 → firstSweepSeat 3 (citer t r)≤N) :
    ∀ t, citer t r%2=1 → firstSweepSeat 3 (citer t r)≤N := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ot
    by_cases before : t<j
    · exact fits t (by omega) ot
    · let m := t-j
      have jm : j+m=t := by dsimp [m]; omega
      have smaller : i+m<t := by omega
      have same : citer (i+m) r=citer t r := by
        rw [← jm,CollatzLeastCounterexample.citer_add,CollatzLeastCounterexample.citer_add,eq]
      rw [← same] at ot ⊢
      exact ih _ smaller ot

/-- The finite test detects *all future escapes* from the fixed circle.
This does not claim there is a large enough finite circle for every seed. -/
theorem circleOddSeat_no_exit_iff_prefix {N r : ℕ} (odd : r%2=1) :
    (∀ t, citer t r%2=1 → firstSweepSeat 3 (citer t r)≤N) ↔
    (∀ t≤circleOddSeatHorizon N, citer t r%2=1 →
      firstSweepSeat 3 (citer t r)≤N) := by
  constructor
  · intro all t _ ot
    exact all t ot
  · intro fits
    obtain ⟨i,j,ij,jH,eq⟩ := circleOddSeatPrefix_repeat odd fits
    exact circleOddSeat_no_exit_of_repeat ij jH eq fits

theorem circleOddSeat_escapes_iff_prefix {N r : ℕ} (odd : r%2=1) :
    (∃ t, citer t r%2=1 ∧ N<firstSweepSeat 3 (citer t r)) ↔
    ∃ t≤circleOddSeatHorizon N, citer t r%2=1 ∧ N<firstSweepSeat 3 (citer t r) := by
  constructor
  · rintro ⟨i,oi,exit⟩
    by_contra no
    have fits : ∀ t≤circleOddSeatHorizon N, citer t r%2=1 →
        firstSweepSeat 3 (citer t r)≤N := by
      intro t cap ot
      by_contra far
      exact no ⟨t,cap,ot,by omega⟩
    have stay := (circleOddSeat_no_exit_iff_prefix odd).mpr fits i oi
    omega
  · rintro ⟨t,_,ot,exit⟩
    exact ⟨t,ot,exit⟩

private def circleOddSeatStayScan (N : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x%2=1 → firstSweepSeat 3 x≤N)
  | k+1, x =>
    decide (x%2=1 → firstSweepSeat 3 x≤N) && circleOddSeatStayScan N k (collatz x)

private theorem circleOddSeatStayScan_iff (N k x : ℕ) :
    circleOddSeatStayScan N k x=true ↔
    ∀ t≤k, citer t x%2=1 → firstSweepSeat 3 (citer t x)≤N := by
  induction k generalizing x with
  | zero =>
    simp only [circleOddSeatStayScan,decide_eq_true_eq]
    constructor
    · intro first t ht
      have eq : t=0 := by omega
      subst t
      exact first
    · intro all
      exact all 0 (by decide)
  | succ k ih =>
    rw [circleOddSeatStayScan,Bool.and_eq_true,decide_eq_true_eq,ih]
    have step (t : ℕ) : citer (t+1) x=citer t (collatz x) := by
      rw [Nat.add_comm t 1,CollatzLeastCounterexample.citer_add]
      rfl
    constructor
    · rintro ⟨first,tail⟩ t ht
      cases t with
      | zero => exact first
      | succ t =>
        rw [step t]
        exact tail t (by omega)
    · intro all
      refine ⟨all 0 (Nat.zero_le _),?_⟩
      intro t ht
      rw [← step t]
      exact all (t+1) (by omega)

/-- Standard clock states allowed before an odd seat leaves the circle.
The two even classes distinguish a direct odd image from its first half. -/
def CircleOddClockEnvelope (N y : ℕ) : Prop :=
  let L := firstSweepCount 3 N
  (y%2=1 ∧ y≤L) ∨ (y%6=4 ∧ y≤3*L+1) ∨ (y%6=2 ∧ 2*y≤3*L+1)

theorem circleOddSeat_clockEnvelope_prefix {N r T : ℕ} (odd : r%2=1)
    (fits : ∀ t≤T, citer t r%2=1 → firstSweepSeat 3 (citer t r)≤N) :
    ∀ t≤T, CircleOddClockEnvelope N (citer t r) := by
  have bound (t : ℕ) (ht : t≤T) (ot : citer t r%2=1) :
      citer t r≤firstSweepCount 3 N := by
    have f := fits t ht ot
    unfold firstSweepSeat at f
    rw [firstSweepCount_eq]
    omega
  intro t
  induction t with
  | zero =>
    intro h
    exact Or.inl ⟨odd,bound 0 h odd⟩
  | succ t ih =>
    intro h
    by_cases ot : citer (t+1) r%2=1
    · exact Or.inl ⟨ot,bound (t+1) h ot⟩
    · have step : citer (t+1) r=collatz (citer t r) := by
        rw [CollatzLeastCounterexample.citer_add]
        rfl
      unfold CircleOddClockEnvelope at *
      rcases ih (by omega) with hOdd | hFour | hTwo
      · rw [step,collatz_odd hOdd.1]
        right
        left
        omega
      · rw [step,collatz_even (by omega)]
        rw [step,collatz_even (by omega)] at ot
        right
        right
        omega
      · rw [step,collatz_even (by omega)]
        rw [step,collatz_even (by omega)] at ot
        right
        left
        omega

/-- The new horizon counts all states in the clock envelope: odd ranks,
direct odd images, and even first halves of those images. -/
def circleOddSeatEnvelopeHorizon (N : ℕ) : ℕ :=
  let L := firstSweepCount 3 N
  2*((L+1)/2)+(L+3)/4

private def circleOddSeatEnvelopeSlot (N y : ℕ) : ℕ :=
  let L := firstSweepCount 3 N
  if y%2=1 then y/2
  else if y%6=4 then (L+1)/2+y/6
  else 2*((L+1)/2)+y/6

private theorem circleOddSeatEnvelopeSlot_lt {N y : ℕ}
    (h : CircleOddClockEnvelope N y) :
    circleOddSeatEnvelopeSlot N y<circleOddSeatEnvelopeHorizon N := by
  unfold CircleOddClockEnvelope at h
  unfold circleOddSeatEnvelopeSlot circleOddSeatEnvelopeHorizon
  dsimp only at h ⊢
  split <;> rename_i p
  · omega
  · split <;> omega

private theorem circleOddSeatEnvelopeSlot_injective {N x y : ℕ}
    (hx : CircleOddClockEnvelope N x) (hy : CircleOddClockEnvelope N y)
    (eq : circleOddSeatEnvelopeSlot N x=circleOddSeatEnvelopeSlot N y) :
    x=y := by
  unfold CircleOddClockEnvelope at hx hy
  unfold circleOddSeatEnvelopeSlot at eq
  dsimp only at hx hy eq
  split at eq <;> split at eq <;> (try split at eq) <;> (try split at eq) <;> omega

/-- Every member of the envelope is actually seen at time 0, 1, or 2,
from some odd seed inside the circle, with no odd exit up to that time. -/
theorem circleOddSeat_clockEnvelope_exact {N y : ℕ} :
    CircleOddClockEnvelope N y ↔
      ∃ r t, r%2=1 ∧ t≤2 ∧ citer t r=y ∧
        ∀ k≤t, citer k r%2=1 → firstSweepSeat 3 (citer k r)≤N := by
  constructor
  · intro hy
    have fit (r : ℕ) (hr : r≤firstSweepCount 3 N) : firstSweepSeat 3 r≤N := by
      rw [firstSweepCount_eq] at hr
      unfold firstSweepSeat
      omega
    unfold CircleOddClockEnvelope at hy
    rcases hy with ⟨odd,le⟩ | ⟨res,le⟩ | ⟨res,le⟩
    · exact ⟨y,0,odd,by omega,rfl,fun k hk _ ↦
        (show k=0 by omega) ▸ fit y le⟩
    · let r := y/3
      have odd : r%2=1 := by dsimp [r]; omega
      have one : citer 1 r=y := by
        change collatz r=y
        rw [collatz_odd odd]
        dsimp [r]
        omega
      refine ⟨r,1,odd,by omega,one,?_⟩
      intro k hk ok
      interval_cases k
      · exact fit r (by dsimp [r]; omega)
      · omega
    · let r := 2*y/3
      have odd : r%2=1 := by dsimp [r]; omega
      have one : citer 1 r=2*y := by
        change collatz r=2*y
        rw [collatz_odd odd]
        dsimp [r]
        omega
      have two : citer 2 r=y := by
        change collatz (citer 1 r)=y
        rw [one,collatz_even (by omega)]
        omega
      refine ⟨r,2,odd,le_rfl,two,?_⟩
      intro k hk ok
      interval_cases k
      · exact fit r (by dsimp [r]; omega)
      · omega
      · omega
  · rintro ⟨r,t,odd,_,eq,fits⟩
    rw [← eq]
    exact circleOddSeat_clockEnvelope_prefix odd fits t le_rfl

/-- The admissible standard states occupy every slot: this is the exact
envelope size, though it need not be the shortest uniform decision horizon. -/
theorem circleOddSeat_clockEnvelope_card (N : ℕ) :
    Nat.card {y // CircleOddClockEnvelope N y}=circleOddSeatEnvelopeHorizon N := by
  let H := circleOddSeatEnvelopeHorizon N
  let L := firstSweepCount 3 N
  let K := (L+1)/2
  let f : {y // CircleOddClockEnvelope N y} → Fin H :=
    fun y ↦ ⟨circleOddSeatEnvelopeSlot N y.val,circleOddSeatEnvelopeSlot_lt y.property⟩
  have injective : Function.Injective f := by
    intro x y h
    exact Subtype.ext (circleOddSeatEnvelopeSlot_injective x.property y.property (congrArg Fin.val h))
  have surjective : Function.Surjective f := by
    intro i
    have hi : i.val<2*K+(L+3)/4 := i.isLt
    by_cases low : i.val<K
    · have h : CircleOddClockEnvelope N (2*i.val+1) := by
        left
        change (2*i.val+1)%2=1 ∧ 2*i.val+1≤L
        dsimp only [K] at low
        omega
      refine ⟨⟨2*i.val+1,h⟩,Fin.ext ?_⟩
      change circleOddSeatEnvelopeSlot N (2*i.val+1)=i.val
      unfold circleOddSeatEnvelopeSlot
      rw [ite_eq_left (by omega)]
      omega
    · by_cases mid : i.val<2*K
      · have h : CircleOddClockEnvelope N (6*(i.val-K)+4) := by
          right
          left
          change (6*(i.val-K)+4)%6=4 ∧ 6*(i.val-K)+4≤3*L+1
          dsimp only [K] at low mid ⊢
          omega
        refine ⟨⟨6*(i.val-K)+4,h⟩,Fin.ext ?_⟩
        change circleOddSeatEnvelopeSlot N (6*(i.val-K)+4)=i.val
        unfold circleOddSeatEnvelopeSlot
        rw [ite_eq_right (by omega),ite_eq_left (by omega)]
        dsimp only [K] at low ⊢
        omega
      · have h : CircleOddClockEnvelope N (6*(i.val-2*K)+2) := by
          right
          right
          change (6*(i.val-2*K)+2)%6=2 ∧ 2*(6*(i.val-2*K)+2)≤3*L+1
          omega
        refine ⟨⟨6*(i.val-2*K)+2,h⟩,Fin.ext ?_⟩
        change circleOddSeatEnvelopeSlot N (6*(i.val-2*K)+2)=i.val
        unfold circleOddSeatEnvelopeSlot
        rw [ite_eq_right (by omega),ite_eq_right (by omega)]
        dsimp only [K] at mid ⊢
        omega
  rw [Nat.card_congr (Equiv.ofBijective f ⟨injective,surjective⟩),Nat.card_fin]

theorem circleOddSeatPrefix_envelope_repeat {N r : ℕ} (odd : r%2=1)
    (fits : ∀ t≤circleOddSeatEnvelopeHorizon N, citer t r%2=1 →
      firstSweepSeat 3 (citer t r)≤N) :
    ∃ i j, i<j ∧ j≤circleOddSeatEnvelopeHorizon N ∧ citer i r=citer j r := by
  let H := circleOddSeatEnvelopeHorizon N
  let f : Fin (H+1) → Fin H := fun t ↦
    ⟨circleOddSeatEnvelopeSlot N (citer t.val r),
      circleOddSeatEnvelopeSlot_lt (circleOddSeat_clockEnvelope_prefix odd fits _
        (by have := t.isLt; omega))⟩
  by_contra no
  have inj : Function.Injective f := by
    intro i j eq
    have val := congrArg Fin.val eq
    change circleOddSeatEnvelopeSlot N (citer i.val r)=
      circleOddSeatEnvelopeSlot N (citer j.val r) at val
    have hi : i.val≤H := by have := i.isLt; omega
    have hj : j.val≤H := by have := j.isLt; omega
    have same := circleOddSeatEnvelopeSlot_injective
      (circleOddSeat_clockEnvelope_prefix odd fits _ hi)
      (circleOddSeat_clockEnvelope_prefix odd fits _ hj) val
    apply Fin.ext
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact no ⟨i.val,j.val,lt,hj,same⟩
    · exact no ⟨j.val,i.val,gt,hi,same.symm⟩
  have impossible := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fin] at impossible
  omega

theorem circleOddSeatEnvelopeHorizon_le (N : ℕ) :
    circleOddSeatEnvelopeHorizon N≤circleOddSeatHorizon N := by
  unfold circleOddSeatEnvelopeHorizon circleOddSeatHorizon
  rw [firstSweepCount_eq]
  dsimp only
  omega

theorem circleOddSeatEnvelopeHorizon_error (N : ℕ) :
    5*N≤6*circleOddSeatEnvelopeHorizon N ∧
      6*circleOddSeatEnvelopeHorizon N≤5*N+13 := by
  unfold circleOddSeatEnvelopeHorizon
  rw [firstSweepCount_eq]
  dsimp only
  omega

/-- The exact envelope gives a shorter decision window, without any
assumption that every odd seed fits in some finite circle. -/
theorem circleOddSeat_no_exit_iff_envelope_prefix {N r : ℕ} (odd : r%2=1) :
    (∀ t, citer t r%2=1 → firstSweepSeat 3 (citer t r)≤N) ↔
    (∀ t≤circleOddSeatEnvelopeHorizon N, citer t r%2=1 →
      firstSweepSeat 3 (citer t r)≤N) := by
  constructor
  · intro all t _ ot
    exact all t ot
  · intro fits
    obtain ⟨i,j,ij,jH,eq⟩ := circleOddSeatPrefix_envelope_repeat odd fits
    exact circleOddSeat_no_exit_of_repeat ij jH eq fits

theorem circleOddSeat_escapes_iff_envelope_prefix {N r : ℕ} (odd : r%2=1) :
    (∃ t, citer t r%2=1 ∧ N<firstSweepSeat 3 (citer t r)) ↔
    ∃ t≤circleOddSeatEnvelopeHorizon N, citer t r%2=1 ∧ N<firstSweepSeat 3 (citer t r) := by
  constructor
  · rintro ⟨t,ot,far⟩
    by_contra no
    have fits : ∀ i≤circleOddSeatEnvelopeHorizon N, citer i r%2=1 →
        firstSweepSeat 3 (citer i r)≤N :=
      fun i hi oi ↦ by
        by_contra out
        exact no ⟨i,hi,oi,by omega⟩
    exact (Nat.not_lt_of_ge ((circleOddSeat_no_exit_iff_envelope_prefix odd).mpr fits t ot)) far
  · rintro ⟨t,_,ot,far⟩
    exact ⟨t,ot,far⟩

theorem circleOddSeatEnvelopeHorizon_examples :
    circleOddSeatEnvelopeHorizon 0=0 ∧ circleOddSeatEnvelopeHorizon 1=3 ∧
    circleOddSeatEnvelopeHorizon 6=5 ∧ circleOddSeatEnvelopeHorizon 7=8 := by
  decide +kernel

/-- Decision test on a prescribed circle, scanning the standard orbit
once and stopping at the first escape. It does not search over sizes. -/
def circleOddSeatStayCheck (N r : ℕ) : Bool :=
  let H := if r%2=1 then circleOddSeatEnvelopeHorizon N else circleOddSeatHorizon N
  circleOddSeatStayScan N H r

theorem circleOddSeatStayCheck_iff {N r : ℕ} (odd : r%2=1) :
    circleOddSeatStayCheck N r=true ↔
    ∀ t, citer t r%2=1 → firstSweepSeat 3 (citer t r)≤N := by
  rw [circleOddSeatStayCheck,ite_eq_left odd,circleOddSeatStayScan_iff,
    ← circleOddSeat_no_exit_iff_envelope_prefix odd]

/-- Realizing the entire orbit from an arbitrary supplied summary
is decidable using only that summary and the finite clock window. -/
theorem circleSweepRealizesOrbit_iff_check {obs : ℕ × Option ℕ} {r : ℕ}
    (odd : r%2=1) :
    circleSweepRealizesOrbit r obs ↔
    circleSweepValidate 3 obs=true ∧ circleOddSeatStayCheck (circleSweepDecode 3 obs) r=true := by
  have three : 2≤(3:ℕ) := by decide
  have replay (valid : circleSweepValidate 3 obs=true) :
      circleSweepVictimSummary 3 (circleSweepDecode 3 obs)=obs := by
    simpa only [circleSweepValidate,decide_eq_true_eq,circleSweepEncode_eq three] using valid
  have fit (valid : circleSweepValidate 3 obs=true) {s : ℕ} (os : s%2=1) :
      firstSweepSeat 3 s≤circleSweepDecode 3 obs ↔ s≤obs.1 := by
    have count : obs.1=(circleSweepEncode 3 (circleSweepDecode 3 obs)).1 :=
      congrArg Prod.fst ((circleSweepEncode_eq three).trans (replay valid)).symm
    rw [count]
    simp only [circleSweepEncode,firstSweepSeat]
    omega
  rw [circleSweepRealizesOrbit_iff,circleOddSeatStayCheck_iff odd]
  constructor
  · rintro ⟨valid,all⟩
    exact ⟨valid,fun t ot ↦ (fit valid ot).mpr (all t ot)⟩
  · rintro ⟨valid,all⟩
    exact ⟨valid,fun t ot ↦ (fit valid ot).mp (all t ot)⟩

theorem circleOddSeatStayCheck_examples :
    circleOddSeatStayCheck 6 3=false ∧ circleOddSeatStayCheck 7 3=true := by
  decide +kernel

/-- A boundary gate is an odd-ranked original seat whose next odd
return will be outside the current report-three circle. -/
def CircleOddSeatExitGate (N s : ℕ) : Prop :=
  firstSweepCount 3 N≤s ∧ s≤N ∧ s%6=4

private theorem odd_citer_two_eq_seat {r : ℕ} (odd : r%2=1) :
    citer 2 r=firstSweepSeat 3 r+1 := by
  change collatz (collatz r)=_
  rw [collatz_odd odd,collatz_even (by omega)]
  unfold firstSweepSeat
  omega

theorem circleOddSeatExitGate_iff_two_clock {N r : ℕ} (odd : r%2=1)
    (fit : firstSweepSeat 3 r≤N) :
    CircleOddSeatExitGate N (firstSweepSeat 3 r) ↔
      citer 2 r%2=1 ∧ N<firstSweepSeat 3 (citer 2 r) := by
  rw [odd_citer_two_eq_seat odd]
  unfold CircleOddSeatExitGate
  rw [firstSweepCount_eq]
  unfold firstSweepSeat at fit ⊢
  omega

/-- For a start inside the circle, the first outside odd instant is
exactly two standard steps after an inside gate. -/
theorem circleOddSeat_first_exit_gate {N r t : ℕ} (odd : r%2=1)
    (fit : firstSweepSeat 3 r≤N)
    (before : ∀ i<t, citer i r%2=1 → firstSweepSeat 3 (citer i r)≤N)
    (outside : citer t r%2=1 ∧ N<firstSweepSeat 3 (citer t r)) :
    2≤t ∧ CircleOddSeatExitGate N (firstSweepSeat 3 (citer (t-2) r)) := by
  have tz : t≠0 := by
    rintro rfl
    exact (Nat.not_lt_of_ge fit) outside.2
  have tone : t≠1 := by
    rintro rfl
    have parity := outside.1
    change collatz r%2=1 at parity
    rw [collatz_odd odd] at parity
    omega
  have ht : 2≤t := by omega
  let i := t-2
  have clock : citer 2 (citer i r)=citer t r := by
    rw [← CollatzLeastCounterexample.citer_add,show i+2=t by dsimp [i]; omega]
  have oi : citer i r%2=1 := by
    by_contra notOdd
    have even : citer i r%2=0 := by omega
    have halfEven : (citer i r/2)%2=0 := by
      by_contra notEven
      have halfOdd : (citer i r/2)%2=1 := by omega
      have eq : citer t r=3*(citer i r/2)+1 := by
        rw [← clock]
        change collatz (collatz (citer i r))=_
        rw [collatz_even even,collatz_odd halfOdd]
      rw [eq] at outside
      omega
    have eq : citer t r=citer i r/2/2 := by
      rw [← clock]
      change collatz (collatz (citer i r))=_
      rw [collatz_even even,collatz_even halfEven]
    have bounds := circleOddSeat_clock_bounds (N:=N) (T:=i) odd
      (fun k hk ok ↦ before k (by dsimp [i] at hk; omega) ok)
    have upper := (bounds i le_rfl).2
    rw [eq] at outside
    unfold firstSweepSeat at outside
    omega
  have inside := before i (by dsimp [i]; omega) oi
  exact ⟨ht,(circleOddSeatExitGate_iff_two_clock oi inside).mpr (clock.symm ▸ outside)⟩

/-- The set of gates can be computed from N alone, before an orbit
is chosen: just one residue class in a final interval of seats. -/
def circleOddSeatExitGates (N : ℕ) : Finset ℕ :=
  (Finset.Icc (firstSweepCount 3 N) N).filter (fun s ↦ s%6=4)

theorem circleOddSeatExitGates_spec {N s : ℕ} :
    s∈circleOddSeatExitGates N ↔ CircleOddSeatExitGate N s := by
  simp only [circleOddSeatExitGates,Finset.mem_filter,Finset.mem_Icc,CircleOddSeatExitGate,and_assoc]

theorem circleOddSeatExitGates_card (N : ℕ) :
    (circleOddSeatExitGates N).card=(N+2)/6-(firstSweepCount 3 N+1)/6 := by
  have rep : circleOddSeatExitGates N =
      (Finset.Ico ((firstSweepCount 3 N+1)/6) ((N+2)/6)).image (fun i ↦ 6*i+4) := by
    ext s
    rw [circleOddSeatExitGates_spec,Finset.mem_image]
    unfold CircleOddSeatExitGate
    simp only [Finset.mem_Ico]
    constructor
    · rintro ⟨low,hi,mod⟩
      exact ⟨s/6,⟨by omega,by omega⟩,by omega⟩
    · rintro ⟨i,⟨lo,hi⟩,rfl⟩
      omega
  rw [rep,Finset.card_image_of_injective _ (fun a b eq ↦ by omega),Nat.card_Ico]

/-- The gate density approaches one eighteenth of the original seats;
the two integer bounds expose the effect of circle endpoints. -/
theorem circleOddSeatExitGates_card_error (N : ℕ) :
    18*(circleOddSeatExitGates N).card≤N+14 ∧
      N≤18*(circleOddSeatExitGates N).card+9 := by
  rw [circleOddSeatExitGates_card,firstSweepCount_eq]
  omega

theorem circleOddSeatExitGates_empty_iff (N : ℕ) :
    circleOddSeatExitGates N=∅ ↔ N≤3 ∨ 7≤N ∧ N≤9 := by
  rw [← Finset.card_eq_zero,circleOddSeatExitGates_card,firstSweepCount_eq]
  omega

/-- If the circle has no gates, no odd orbit starting inside can
escape. This uses the gate description, not an orbit simulation. -/
theorem circleOddSeat_no_exit_of_no_gates {N r : ℕ}
    (odd : r%2=1) (fit : firstSweepSeat 3 r≤N)
    (closed : circleOddSeatExitGates N=∅) :
    ∀ t, citer t r%2=1 → firstSweepSeat 3 (citer t r)≤N := by
  intro t ot
  by_contra exit
  have found : ∃ i, citer i r%2=1 ∧ N<firstSweepSeat 3 (citer i r) := ⟨t,ot,by omega⟩
  have g := (circleOddSeat_first_exit_gate odd fit
    (t:=Nat.find found) (fun i hi oi ↦ by
      have no := Nat.find_min found hi
      by_contra far
      exact no ⟨oi,by omega⟩)
    (Nat.find_spec found)).2
  have mem := circleOddSeatExitGates_spec.mpr g
  rw [closed] at mem
  exact (Finset.notMem_empty _) mem

/-- Finding any escape is equivalent to hitting a boundary gate
early enough for its two-step exit to occur within the finite window. -/
theorem circleOddSeat_escapes_iff_hits_gate {N r : ℕ}
    (odd : r%2=1) (fit : firstSweepSeat 3 r≤N) :
    (∃ t, citer t r%2=1 ∧ N<firstSweepSeat 3 (citer t r)) ↔
    ∃ i, i+2≤circleOddSeatHorizon N ∧
      CircleOddSeatExitGate N (firstSweepSeat 3 (citer i r)) := by
  constructor
  · intro found
    obtain ⟨upper,hH,hodd,far⟩ := (circleOddSeat_escapes_iff_prefix odd).mp found
    have earliest : Nat.find found≤upper := Nat.find_min' found ⟨hodd,far⟩
    have gate := circleOddSeat_first_exit_gate odd fit
      (t:=Nat.find found) (fun t ht ot ↦ by
        by_contra outside
        exact Nat.find_min found ht ⟨ot,by omega⟩)
      (Nat.find_spec found)
    exact ⟨Nat.find found-2,by have := gate.1; omega,gate.2⟩
  · rintro ⟨i,_,gate⟩
    have oi : citer i r%2=1 := by
      have mod := gate.2.2
      unfold firstSweepSeat at mod
      omega
    have ret := (circleOddSeatExitGate_iff_two_clock oi gate.2.1).mp gate
    refine ⟨i+2,?_⟩
    rw [CollatzLeastCounterexample.citer_add]
    exact ret

/-- Exactly the gate-free circles support every odd seed whose
initial seat is inside. This does not ask whether every seed fits. -/
theorem circleOddSeatExitGates_empty_iff_all_stay (N : ℕ) :
    circleOddSeatExitGates N=∅ ↔
    ∀ r, r%2=1 → firstSweepSeat 3 r≤N → circleOddSeatStayCheck N r=true := by
  constructor
  · intro closed r odd fit
    exact (circleOddSeatStayCheck_iff odd).mpr (circleOddSeat_no_exit_of_no_gates odd fit closed)
  · intro stays
    by_contra nonempty
    obtain ⟨s,mem⟩ := Finset.nonempty_iff_ne_empty.mpr nonempty
    have gate := circleOddSeatExitGates_spec.mp mem
    have pos : s%3=1 := by have := gate.2.2; omega
    let r := firstSweepCount 3 s
    have odd : r%2=1 := by dsimp [r]; rw [firstSweepCount_eq]; omega
    have seat : firstSweepSeat 3 r=s := firstSweepSeat_count (by decide) (by omega)
    have fit : firstSweepSeat 3 r≤N := by rw [seat]; exact gate.2.1
    have inside := (circleOddSeatStayCheck_iff odd).mp (stays r odd fit)
    have exits := (circleOddSeatExitGate_iff_two_clock odd fit).mp (seat.symm ▸ gate)
    exact (Nat.not_lt_of_ge (inside 2 exits.1)) exits.2

theorem circleOddSeatExitGates_examples :
    circleOddSeatExitGates 6={4} ∧ circleOddSeatExitGates 7=∅ ∧
    circleOddSeatExitGates 4={4} ∧ circleOddSeatExitGates 9=∅ := by
  decide +kernel

/-- A nontrivial cycle read starting from its largest odd state. The
clock here is the ordinary Collatz clock, not the number of odd returns. -/
def CircleOddCyclePeak (r p : ℕ) : Prop :=
  r%2=1 ∧ 1<r ∧ 0<p ∧ citer p r=r ∧
  ∀ t≤p, citer t r%2=1 → citer t r≤r

private theorem cyclePeak_envelope {r p : ℕ} (h : CircleOddCyclePeak r p) :
    ∀ t≤p, CircleOddClockEnvelope (firstSweepSeat 3 r) (citer t r) := by
  apply circleOddSeat_clockEnvelope_prefix h.1
  intro t ht ot
  have le := h.2.2.2.2 t ht ot
  unfold firstSweepSeat
  omega

private theorem cyclePeak_count {r : ℕ} (odd : r%2=1) :
    firstSweepCount 3 (firstSweepSeat 3 r)=r := by
  rw [firstSweepCount_eq]
  unfold firstSweepSeat
  omega

private theorem cyclePeak_citer_succ (t r : ℕ) :
    citer (t+1) r=collatz (citer t r) := by
  rw [CollatzLeastCounterexample.citer_add]
  rfl

/-- A nontrivial cycle can enter its largest odd state only by the
two-clock rising branch. Its rank is 5 modulo 12, its seat 7 modulo 18. -/
theorem circleOddCyclePeak_structure {r p : ℕ} (h : CircleOddCyclePeak r p) :
    2≤p ∧ r%12=5 ∧ firstSweepSeat 3 r%18=7 ∧
      citer (p-2) r=(2*r-1)/3 ∧ citer (p-1) r=2*r := by
  rcases h with ⟨odd,big,pos,ret,peak⟩
  have one : citer 1 r=3*r+1 := collatz_odd odd
  have two : citer 2 r=(3*r+1)/2 := by
    change collatz (citer 1 r)=_
    rw [one,collatz_even (by omega)]
  have hp : 2≤p := by
    by_contra short
    have p1 : p=1 := by omega
    rw [p1,one] at ret
    omega
  have down : r%4=1 := by
    have : citer 2 r%2≠1 := fun ot ↦ by have := peak 2 hp ot; omega
    omega
  have env := cyclePeak_envelope ⟨odd,big,pos,ret,peak⟩
  let a := citer (p-2) r
  let b := citer (p-1) r
  have toPeak : collatz b=r := by
    change collatz (citer (p-1) r)=r
    rw [← cyclePeak_citer_succ,show p-1+1=p by omega,ret]
  have bEven : b%2=0 := by
    by_contra notEven
    rw [collatz_odd (by omega)] at toPeak
    omega
  have bVal : b=2*r := by
    rw [collatz_even bEven] at toPeak
    omega
  have bEnv : CircleOddClockEnvelope (firstSweepSeat 3 r) b :=
    env (p-1) (by omega)
  unfold CircleOddClockEnvelope at bEnv
  rw [cyclePeak_count odd] at bEnv
  dsimp only at bEnv
  have rMod : r%6=5 := by omega
  have rTwelve : r%12=5 := by omega
  have sMod : firstSweepSeat 3 r%18=7 := by unfold firstSweepSeat; omega
  have toB : collatz a=b := by
    change collatz (citer (p-2) r)=citer (p-1) r
    rw [← cyclePeak_citer_succ,show p-2+1=p-1 by omega]
  have aEnv : CircleOddClockEnvelope (firstSweepSeat 3 r) a :=
    env (p-2) (by omega)
  unfold CircleOddClockEnvelope at aEnv
  rw [cyclePeak_count odd] at aEnv
  dsimp only at aEnv
  have aOdd : a%2=1 := by
    by_contra notOdd
    rw [collatz_even (by omega)] at toB
    omega
  rw [collatz_odd aOdd] at toB
  exact ⟨hp,rTwelve,sMod,by change a=(2*r-1)/3; omega,bVal⟩

/-- Refocus a positive odd periodic seed above one at the cycle's
largest odd state. This selection fixes the same ordinary return time. -/
theorem circleOddCyclePeak_exists {x p : ℕ} (odd : x%2=1) (big : 1<x)
    (pos : 0<p) (ret : citer p x=x) :
    ∃ i<p, x≤citer i x ∧ CircleOddCyclePeak (citer i x) p := by
  let S := (Finset.range p).filter (fun j ↦ citer j x%2=1)
  have mem {j : ℕ} : j∈S ↔ j<p ∧ citer j x%2=1 := by
    simp only [S,Finset.mem_filter,Finset.mem_range]
  have zero : 0∈S := mem.mpr ⟨pos,odd⟩
  obtain ⟨i,hi,maxi⟩ := Finset.exists_max_image S (fun j ↦ citer j x) ⟨0,zero⟩
  have hiP := mem.mp hi
  have xle : x≤citer i x := maxi 0 zero
  refine ⟨i,hiP.1,xle,hiP.2,by omega,pos,?_,?_⟩
  · rw [← CollatzLeastCounterexample.citer_add,Nat.add_comm i p,
      CollatzLeastCounterexample.citer_add,ret]
  · intro t ht ot
    rw [← CollatzLeastCounterexample.citer_add] at ot ⊢
    by_cases small : i+t<p
    · exact maxi (i+t) (mem.mpr ⟨small,ot⟩)
    · have split : i+t=p+(i+t-p) := by omega
      rw [split,CollatzLeastCounterexample.citer_add,ret] at ot ⊢
      exact maxi (i+t-p) (mem.mpr ⟨by omega,ot⟩)

/-- At a cycle peak a first genuine return is already found by the
finite standard-clock envelope of its own smallest circle. -/
theorem circleOddCyclePeak_short_return {r p : ℕ} (h : CircleOddCyclePeak r p) :
    ∃ q≤circleOddSeatEnvelopeHorizon (firstSweepSeat 3 r), CircleOddCyclePeak r q := by
  have h0 : ∃ q, 0<q ∧ citer q r=r := ⟨p,h.2.2.1,h.2.2.2.1⟩
  let q := Nat.find h0
  have qSpec : 0<q ∧ citer q r=r := Nat.find_spec h0
  have qp : q≤p := Nat.find_min' h0 ⟨h.2.2.1,h.2.2.2.1⟩
  have qPeak : CircleOddCyclePeak r q :=
    ⟨h.1,h.2.1,qSpec.1,qSpec.2,fun t ht ot ↦ h.2.2.2.2 t (by omega) ot⟩
  refine ⟨q,?_,qPeak⟩
  by_contra tooLong
  obtain ⟨i,j,ij,jH,eq⟩ := circleOddSeatPrefix_envelope_repeat (N:=firstSweepSeat 3 r) h.1
    (fun t ht ot ↦ by
      have le := qPeak.2.2.2.2 t (by omega) ot
      unfold firstSweepSeat
      omega)
  have split : j+(q-j)=q := by omega
  have smaller : i+(q-j)<q := by omega
  have ret : citer (i+(q-j)) r=r := by
    rw [CollatzLeastCounterexample.citer_add,eq,
      ← CollatzLeastCounterexample.citer_add,split,qSpec.2]
  exact Nat.find_min h0 smaller ⟨by omega,ret⟩

/-- Stop at a larger odd rank, or inside the trivial cycle if r exceeds 4.
The latter cannot return to r, even when the remaining budget is large. -/
private def circleOddCyclePeakScan (r : ℕ) : ℕ → ℕ → Bool
  | 0,_ => false
  | h+1,x =>
      if (x%2=1 ∧ r<x) ∨ (x=1 ∧ 4<r) then false
      else if x=r then true
      else circleOddCyclePeakScan r h (collatz x)

private theorem circleOddCyclePeakScan_iff (r h x : ℕ) :
    circleOddCyclePeakScan r h x=true ↔
      ∃ i<h, citer i x=r ∧ ∀ t ≤ i, citer t x%2=1 → citer t x≤r := by
  induction h generalizing x with
  | zero => simp [circleOddCyclePeakScan]
  | succ h ih =>
    have tail (i : ℕ) : citer (i+1) x=citer i (collatz x) := by
      rw [citer,citer_comm]
    simp only [circleOddCyclePeakScan]
    split
    · rename_i bad
      refine iff_of_false (by decide) ?_
      rintro ⟨i,_,hit,fit⟩
      rcases bad with ⟨odd,gt⟩ | ⟨rfl,big⟩
      · exact (Nat.not_lt_of_ge (fit 0 (by omega) odd)) gt
      · have cycle (j : ℕ) : citer j 1=1 ∨ citer j 1=4 ∨ citer j 1=2 := by
          induction j with
          | zero => exact .inl rfl
          | succ j step =>
            rw [citer]
            rcases step with e|e|e <;> rw [e] <;> decide
        have := cycle i
        omega
    · rename_i ok
      have fit0 (odd : x%2=1) : x≤r :=
        Nat.le_of_not_gt (fun gt => ok (.inl ⟨odd,gt⟩))
      split
      · rename_i eq
        refine iff_of_true rfl ⟨0,by omega,eq,?_⟩
        intro t ht ot
        rw [show t=0 by omega] at ot ⊢
        exact fit0 ot
      · rename_i ne
        rw [ih]
        constructor
        · rintro ⟨i,hi,eq,fit⟩
          refine ⟨i+1,by omega,by rwa [tail],?_⟩
          intro t ht ot
          cases t with
          | zero => exact fit0 ot
          | succ t =>
            rw [tail] at ot ⊢
            exact fit t (by omega) ot
        · rintro ⟨i,hi,eq,fit⟩
          cases i with
          | zero => exact (ne eq).elim
          | succ i =>
            refine ⟨i,by omega,by rwa [tail] at eq,?_⟩
            intro t ht ot
            rw [← tail] at ot ⊢
            exact fit (t+1) (by omega) ot

/-- An executable test for one proposed cycle peak. The congruence
restriction is necessary; return and all intervening odd states are checked. -/
def circleOddCyclePeakCheck (r : ℕ) : Bool :=
  if r%12=5 then circleOddCyclePeakScan r (2*((r+1)/2)+(r+3)/4)
    (collatz r)
  else false

theorem circleOddCyclePeakCheck_iff (r : ℕ) :
    circleOddCyclePeakCheck r=true ↔ ∃ p, CircleOddCyclePeak r p := by
  have tail (i : ℕ) : citer (i+1) r=citer i (collatz r) := by rw [citer,citer_comm]
  have horizon : 0<r → circleOddSeatEnvelopeHorizon (firstSweepSeat 3 r)=2*((r+1)/2)+(r+3)/4 :=
    fun pos => by simp only [circleOddSeatEnvelopeHorizon,(firstSweepSeat_spec (by decide : 2≤3) pos).2.2]
  unfold circleOddCyclePeakCheck
  split
  · rename_i residue
    rw [← horizon (by omega),circleOddCyclePeakScan_iff]
    constructor
    · rintro ⟨i,hi,eq,fit⟩
      refine ⟨i+1,by omega,by omega,by omega,by rwa [tail],?_⟩
      intro t ht ot
      cases t with
      | zero => exact le_rfl
      | succ t =>
        rw [tail] at ot ⊢
        exact fit t (by omega) ot
    · rintro ⟨p,peak⟩
      obtain ⟨q,hq,_,_,pos,eq,fit⟩ := circleOddCyclePeak_short_return peak
      refine ⟨q-1,by omega,?_,?_⟩
      · rw [← tail,show q-1+1=q by omega,eq]
      · intro t ht ot
        rw [← tail] at ot ⊢
        exact fit (t+1) (by omega) ot
  · rename_i ne
    constructor
    · simp
    · rintro ⟨p,peak⟩
      exact (ne (circleOddCyclePeak_structure peak).2.1).elim

/-- The parity branch is uniform while the slope is even. Return true
only on an odd affine state larger than the start throughout the class. -/
private def circleOddPeakAffineReject (A B : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => false
  | h+1,a,b =>
    if a%2≠0 then false
    else if b%2=1 ∧ A≤a ∧ B<b then true
    else if b%2=1 then circleOddPeakAffineReject A B h (3*a) (3*b+1)
    else circleOddPeakAffineReject A B h (a/2) (b/2)

private theorem circleOddPeakAffineReject_sound (A B h a b : ℕ)
    (reject : circleOddPeakAffineReject A B h a b=true) (k : ℕ) :
    ∃ t<h, citer t (a*k+b)%2=1 ∧ A*k+B<citer t (a*k+b) := by
  induction h generalizing a b with
  | zero => simp [circleOddPeakAffineReject] at reject
  | succ h ih =>
    simp only [circleOddPeakAffineReject] at reject
    split at reject
    · contradiction
    · rename_i slope
      have e : a%2=0 := by omega
      have parity : (a*k+b)%2=b%2 := by
        rw [Nat.add_mod,Nat.mul_mod,e]
        omega
      have step (t : ℕ) : citer (1+t) (a*k+b)=citer t (collatz (a*k+b)) := by
        rw [CollatzLeastCounterexample.citer_add]
        rfl
      split at reject
      · rename_i larger
        have mul := Nat.mul_le_mul_right k larger.2.1
        exact ⟨0,by omega,by change (a*k+b)%2=1; omega,
          by change A*k+B<a*k+b; omega⟩
      · split at reject
        · rename_i odd
          obtain ⟨t,ht,op,lt⟩ := ih _ _ reject
          have eq : collatz (a*k+b)=(3*a)*k+(3*b+1) := by
            rw [collatz_odd (parity.trans odd)]
            ring
          exact ⟨1+t,by omega,by rwa [step,eq],by rwa [step,eq]⟩
        · rename_i even
          obtain ⟨t,ht,op,lt⟩ := ih _ _ reject
          have eq : collatz (a*k+b)=(a/2)*k+b/2 := by
            rw [collatz_even (by omega)]
            have term : a*k=2*((a/2)*k) := by
              rw [← Nat.mul_assoc,show 2*(a/2)=a by omega]
            omega
          exact ⟨1+t,by omega,by rwa [step,eq],by rwa [step,eq]⟩

/-- Test one residue of the old candidate index k modulo 256.
The rank family is 3072·u+12·(k mod 256)+5. -/
def circleOddCyclePeakResidueReject (k : ℕ) : Bool :=
  let a := 3072
  let b := 12*(k%256)+5
  circleOddPeakAffineReject a b 16 a b

theorem circleOddCyclePeakResidueReject_witness {k : ℕ}
    (reject : circleOddCyclePeakResidueReject k=true) :
    ∃ t<16, citer t (12*k+5)%2=1 ∧ 12*k+5<citer t (12*k+5) := by
  obtain ⟨t,ht,odd,lt⟩ := circleOddPeakAffineReject_sound _ _ _ _ _ reject (k/256)
  change citer t (3072*(k/256)+(12*(k%256)+5))%2=1 at odd
  change 3072*(k/256)+(12*(k%256)+5)<citer t (3072*(k/256)+(12*(k%256)+5)) at lt
  have eq : 3072*(k/256)+(12*(k%256)+5)=12*k+5 := by omega
  rw [eq] at odd lt
  exact ⟨t,ht,odd,lt⟩

private theorem circleOddCyclePeak_all_odd_le {r p : ℕ} (h : CircleOddCyclePeak r p) :
    ∀ t, citer t r%2=1 → citer t r≤r := by
  rcases h with ⟨_,_,pos,ret,fit⟩
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ot
    by_cases early : t<p
    · exact fit t (by omega) ot
    · have split : t=p+(t-p) := by omega
      rw [split,CollatzLeastCounterexample.citer_add,ret] at ot ⊢
      exact ih (t-p) (by omega) ot

theorem circleOddCyclePeakResidueReject_sound {k p : ℕ}
    (h : CircleOddCyclePeak (12*k+5) p) :
    circleOddCyclePeakResidueReject k=false := by
  cases verdict : circleOddCyclePeakResidueReject k with
  | false => rfl
  | true =>
    obtain ⟨t,_,odd,lt⟩ := circleOddCyclePeakResidueReject_witness verdict
    exact (Nat.not_lt_of_ge (circleOddCyclePeak_all_odd_le h t odd) lt).elim

/-- One modular period has 87 certified rejected classes. The other
169 classes are simply undecided by this particular short test. -/
theorem circleOddCyclePeakResidueReject_count :
    ((List.range 256).filter circleOddCyclePeakResidueReject).length=87 := by
  decide +kernel

/-- Testing one candidate per 18 original seats decides whether any
nontrivial odd cycle is supported by the circle of size N. -/
def circleOddCycleCheck (N : ℕ) : Bool :=
  (List.range ((N+11)/18)).any (fun k ↦
    !circleOddCyclePeakResidueReject k && circleOddCyclePeakCheck (12*k+5))

theorem circleOddCycleCheck_iff (N : ℕ) :
    circleOddCycleCheck N=true ↔
    ∃ r p, r%2=1 ∧ 1<r ∧ 0<p ∧ citer p r=r ∧
      ∀ t≤p, citer t r%2=1 → firstSweepSeat 3 (citer t r)≤N := by
  rw [circleOddCycleCheck,List.any_eq_true]
  constructor
  · rintro ⟨k,hk,found⟩
    simp only [List.mem_range] at hk
    obtain ⟨p,odd,big,pos,ret,peak⟩ := (circleOddCyclePeakCheck_iff _).mp
      (Bool.and_eq_true_iff.mp found).2
    refine ⟨_,p,odd,big,pos,ret,?_⟩
    intro t ht ot
    have le := peak t ht ot
    unfold firstSweepSeat
    omega
  · rintro ⟨r,p,odd,big,pos,ret,fits⟩
    obtain ⟨i,ip,_,peak⟩ := circleOddCyclePeak_exists odd big pos ret
    let R := citer i r
    have res : R%12=5 := (circleOddCyclePeak_structure peak).2.1
    have bound : firstSweepSeat 3 R≤N := fits i (by omega) peak.1
    have seat : firstSweepSeat 3 R=18*(R/12)+7 := by
      unfold firstSweepSeat
      omega
    have eq : 12*(R/12)+5=R := by omega
    refine ⟨R/12,List.mem_range.mpr (by omega),Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
    · have lifted : CircleOddCyclePeak (12*(R/12)+5) p := eq.symm ▸ peak
      simp [circleOddCyclePeakResidueReject_sound lifted]
    · rw [eq]
      exact (circleOddCyclePeakCheck_iff _).mpr ⟨p,peak⟩


/-- Cycle exclusion is downward closed. A cycle witness in a smaller circle
still fits in a larger one, regardless of the implementation's candidate pruning. -/
theorem circleOddCycleCheck_clear_of_le {N M : ℕ} (le : N ≤ M)
    (clear : circleOddCycleCheck M = false) : circleOddCycleCheck N = false := by
  cases h : circleOddCycleCheck N with
  | false => rfl
  | true =>
      obtain ⟨r,p,odd,big,pos,ret,fits⟩ := (circleOddCycleCheck_iff N).mp h
      have hit : circleOddCycleCheck M = true := (circleOddCycleCheck_iff M).mpr
        ⟨r,p,odd,big,pos,ret,fun t ht ot ↦ (fits t ht ot).trans le⟩
      simp [clear] at hit

/-- Any cofinal family of circle sizes suffices for the cycle-exclusion half
of the global bridge; testing only a bounded family does not give this criterion. -/
theorem circleOddCycleCheck_clear_iff_cofinal (size : ℕ → ℕ)
    (cofinal : ∀ N, ∃ k, N ≤ size k) :
    (∀ N, circleOddCycleCheck N = false) ↔
      ∀ k, circleOddCycleCheck (size k) = false := by
  constructor
  · intro clear k
    exact clear (size k)
  · intro clear N
    obtain ⟨k, hk⟩ := cofinal N
    exact circleOddCycleCheck_clear_of_le hk (clear k)
theorem circleOddCycleCheck_examples :
    circleOddCyclePeakCheck 1=false ∧ circleOddCyclePeakCheck 5=false ∧
    circleOddCycleCheck 96=false := by
  decide +kernel

/-- Every positive standard trajectory has an odd state. -/
theorem circleCycle_hits_odd (y : ℕ) (pos : 0<y) :
    ∃ t, citer t y%2=1 := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    by_cases odd : y%2=1
    · exact ⟨0,odd⟩
    · have step : collatz y=y/2 := collatz_even (by omega)
      obtain ⟨t,ht⟩ := ih (y/2) (by omega) (by omega)
      refine ⟨1+t,?_⟩
      rw [CollatzLeastCounterexample.citer_add]
      change citer t (collatz y)%2=1
      rwa [step]

/-- A standard period at an odd state greater than 1 cannot contain 1. -/
theorem circleCycle_never_one {r p : ℕ} (odd : r%2=1) (big : 1<r)
    (pos : 0<p) (ret : citer p r=r) : ∀ t, citer t r≠1 := by
  have mult (k : ℕ) : citer (p*k) r=r := by
    induction k with
    | zero => simp [citer]
    | succ k ih => rw [Nat.mul_succ,CollatzLeastCounterexample.citer_add,ih,ret]
  have one (n : ℕ) : citer n 1=1 ∨ citer n 1=2 ∨ citer n 1=4 := by
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [cyclePeak_citer_succ]
      rcases ih with h | h | h <;> rw [h] <;> decide
  intro t hits
  have bound : t≤p*(t+1) := by
    have := Nat.mul_le_mul_right (t+1) (show 1≤p by omega)
    omega
  let d := p*(t+1)-t
  have same : citer d 1=r := by
    have eq : t+d=p*(t+1) := by dsimp [d]; omega
    rw [← hits,← CollatzLeastCounterexample.citer_add,eq,mult]
  have := one d
  omega

/-- If the finite circle contains no nontrivial cycle, every odd
trajectory that stays inside it hits 1. The converse is exact. -/
theorem circleOddCycleCheck_clear_iff_staying_hits_one (N : ℕ) :
    circleOddCycleCheck N=false ↔
    ∀ r, r%2=1 → circleOddSeatStayCheck N r=true → ∃ t, citer t r=1 := by
  constructor
  · intro clear r odd stay
    have fits := (circleOddSeatStayCheck_iff odd).mp stay
    have fitsH : ∀ t≤circleOddSeatEnvelopeHorizon N, citer t r%2=1 →
        firstSweepSeat 3 (citer t r)≤N := fun t _ ↦ fits t
    obtain ⟨i,j,ij,_,eq⟩ := circleOddSeatPrefix_envelope_repeat odd fitsH
    have pos : 0<citer i r := by
      have all (t : ℕ) : 0<citer t r := by
        induction t with
        | zero => change 0<r; omega
        | succ t ih =>
          rw [cyclePeak_citer_succ]
          by_cases e : citer t r%2=0
          · rw [collatz_even e]; omega
          · rw [collatz_odd (by omega)]; omega
      exact all i
    obtain ⟨k,ok⟩ := circleCycle_hits_odd _ pos
    let x := citer (i+k) r
    have ox : x%2=1 := by
      unfold x
      rwa [CollatzLeastCounterexample.citer_add]
    by_cases one : x=1
    · exact ⟨i+k,one⟩
    · have ret : citer (j-i) x=x := by
        have shift : citer (j-i) (citer i r)=citer i r := by
          rw [← CollatzLeastCounterexample.citer_add,show i+(j-i)=j by omega,eq]
        unfold x
        rw [CollatzLeastCounterexample.citer_add i k,
          ← CollatzLeastCounterexample.citer_add,Nat.add_comm k (j-i),
          CollatzLeastCounterexample.citer_add,shift]
      have found := (circleOddCycleCheck_iff N).mpr ⟨x,j-i,ox,by omega,by omega,ret,
        fun t _ ot ↦ by
          change citer t (citer (i+k) r)%2=1 at ot
          change firstSweepSeat 3 (citer t (citer (i+k) r))≤N
          rw [← CollatzLeastCounterexample.citer_add] at ot ⊢
          exact fits _ ot⟩
      simp [clear] at found
  · intro all
    cases h : circleOddCycleCheck N with
    | false => rfl
    | true =>
      obtain ⟨r,p,odd,big,pos,ret,fit⟩ := (circleOddCycleCheck_iff N).mp h
      have jp : 0<p := pos
      have fits : ∀ t, citer t r%2=1 → firstSweepSeat 3 (citer t r)≤N := by
        intro t
        induction t using Nat.strong_induction_on with
        | _ t ih =>
          intro ot
          by_cases early : t<p
          · exact fit t (by omega) ot
          · have split : t=p+(t-p) := by omega
            rw [split,CollatzLeastCounterexample.citer_add,ret] at ot ⊢
            exact ih (t-p) (by omega) ot
      obtain ⟨t,ht⟩ := all r odd ((circleOddSeatStayCheck_iff odd).mpr fits)
      exact (circleCycle_never_one odd big jp ret t ht).elim

/-- Split the conjecture exactly into finite-circle coverage of each odd
seed and absence of nontrivial cycles in every finite circle. Neither
universal condition is discharged by the finite decision procedures. -/
theorem collatz_iff_circleOddCoverage_and_cycleClear :
    (∀ n, 0<n → ∃ t, citer t n=1) ↔
    (∀ r, r%2=1 → ∃ N, circleOddSeatStayCheck N r=true) ∧
    (∀ N, circleOddCycleCheck N=false) := by
  constructor
  · intro global
    refine ⟨?_,fun N ↦ (circleOddCycleCheck_clear_iff_staying_hits_one N).mpr
      (fun r odd _ ↦ global r (by omega))⟩
    intro r odd
    obtain ⟨t,hit⟩ := global r (by omega)
    have next : citer (t+3) r=1 := by
      rw [CollatzLeastCounterexample.citer_add,hit]
      decide +kernel
    have repeats (m : ℕ) : citer (t+3+m) r=citer (t+m) r := by
      rw [CollatzLeastCounterexample.citer_add (t+3) m,
        CollatzLeastCounterexample.citer_add t m,next,hit]
    obtain ⟨obs,hobs⟩ := (exists_circleSweepRealizesOrbit_iff_eventually_periodic r).mpr
      ⟨t,t+3,by omega,hit.trans next.symm,repeats⟩
    exact ⟨_,((circleSweepRealizesOrbit_iff_check odd).mp hobs).2⟩
  · rintro ⟨coverage,clear⟩ n pos
    obtain ⟨i,odd⟩ := circleCycle_hits_odd n pos
    obtain ⟨N,stay⟩ := coverage (citer i n) odd
    obtain ⟨t,hit⟩ := (circleOddCycleCheck_clear_iff_staying_hits_one N).mp
      (clear N) (citer i n) odd stay
    exact ⟨i+t,by rwa [CollatzLeastCounterexample.citer_add]⟩

theorem circleOddCyclePeakResidueReject_examples :
    circleOddCyclePeakResidueReject 0=false ∧ circleOddCyclePeakCheck 5=false ∧
    circleOddCyclePeakResidueReject 3=true := by
  decide +kernel

/-- Smallest circle accommodating the odd states observed strictly
before standard time t. Even states impose no original seat requirement. -/
def circleOddPrefixCapacity (r t : ℕ) : ℕ :=
  ((Finset.range t).filter (fun i ↦ citer i r%2=1)).sup
    (fun i ↦ firstSweepSeat 3 (citer i r))

theorem circleOddPrefixCapacity_le_iff {r t N : ℕ} :
    circleOddPrefixCapacity r t≤N ↔
    ∀ i<t, citer i r%2=1 → firstSweepSeat 3 (citer i r)≤N := by
  simp only [circleOddPrefixCapacity,Finset.sup_le_iff,Finset.mem_filter,Finset.mem_range]
  constructor
  · intro h i hi oi
    exact h i ⟨hi,oi⟩
  · intro h i hi
    exact h i hi.1 hi.2

/-- An orbit escapes at t, with all earlier odd states in the circle. -/
def CircleOddFirstExit (N r t : ℕ) : Prop :=
  (∀ i<t, citer i r%2=1 → firstSweepSeat 3 (citer i r)≤N) ∧
  citer t r%2=1 ∧ N<firstSweepSeat 3 (citer t r)

/-- Each standard instant labels exactly one half-open interval of
circle sizes (possibly empty), not a different time for each size. -/
theorem circleOddFirstExit_iff_interval {N r t : ℕ} :
    CircleOddFirstExit N r t ↔ citer t r%2=1 ∧
      circleOddPrefixCapacity r t≤N ∧ N<firstSweepSeat 3 (citer t r) := by
  unfold CircleOddFirstExit
  rw [← circleOddPrefixCapacity_le_iff]
  tauto

theorem circleOddFirstExit_unique {N r t u : ℕ}
    (ht : CircleOddFirstExit N r t) (hu : CircleOddFirstExit N r u) : t=u := by
  rcases lt_trichotomy t u with h | h | h
  · exact (Nat.not_lt_of_ge (hu.1 t h ht.2.1) ht.2.2).elim
  · exact h
  · exact (Nat.not_lt_of_ge (ht.1 u h hu.2.1) hu.2.2).elim

theorem circleOddFirstExit_time_mono {M N r t u : ℕ}
    (le : M≤N) (ht : CircleOddFirstExit M r t) (hu : CircleOddFirstExit N r u) : t≤u := by
  by_contra later
  exact Nat.not_lt_of_ge ((ht.1 u (by omega) hu.2.1).trans le) hu.2.2

theorem circleOddFirstExit_exists_iff_check_false {r N : ℕ} (odd : r%2=1) :
    (∃ t, CircleOddFirstExit N r t) ↔ circleOddSeatStayCheck N r=false := by
  constructor
  · rintro ⟨t,earliest⟩
    cases eq : circleOddSeatStayCheck N r with
    | false => rfl
    | true => exact (Nat.not_lt_of_ge
        ((circleOddSeatStayCheck_iff odd).mp eq t earliest.2.1) earliest.2.2).elim
  · intro eq
    have ex : ∃ t, citer t r%2=1 ∧ N<firstSweepSeat 3 (citer t r) := by
      by_contra no
      have yes := (circleOddSeatStayCheck_iff (N:=N) odd).mpr (fun t ot ↦ by
        by_contra lt
        exact no ⟨t,ot,by omega⟩)
      simp [eq] at yes
    refine ⟨Nat.find ex,?_,Nat.find_spec ex⟩
    intro i hi oi
    by_contra gt
    have bad : N<firstSweepSeat 3 (citer i r) := by omega
    exact Nat.find_min ex hi ⟨oi,bad⟩

/-- For every positive-time record, the same penultimate odd seat
is the boundary gate for every circumference in its interval. The
record's landing seat is 7 modulo 9. -/
theorem circleOddFirstExit_gate_band {N r t : ℕ} (odd : r%2=1) (pos : 0<t)
    (exit : CircleOddFirstExit N r t) :
    2≤t ∧ CircleOddSeatExitGate N (firstSweepSeat 3 (citer (t-2) r)) ∧
      firstSweepSeat 3 (citer t r)%9=7 := by
  have fit : firstSweepSeat 3 r≤N := exit.1 0 pos odd
  obtain ⟨ht,gate⟩ := circleOddSeat_first_exit_gate odd fit exit.1 exit.2
  refine ⟨ht,gate,?_⟩
  let a := citer (t-2) r
  have aSeat : firstSweepSeat 3 a%6=4 := gate.2.2
  have ao : a%2=1 := by unfold firstSweepSeat at aSeat; omega
  have twice : citer t r=firstSweepSeat 3 a+1 := by
    rw [← show t-2+2=t by omega,CollatzLeastCounterexample.citer_add]
    change collatz (collatz a)=_
    rw [collatz_odd ao,collatz_even (by omega)]
    unfold firstSweepSeat
    omega
  rw [twice]
  unfold firstSweepSeat at aSeat ⊢
  omega

private theorem repeated_state_gives_circle {r i j : ℕ} (odd : r%2=1)
    (ij : i<j) (same : citer i r=citer j r) :
    ∃ N, circleOddSeatStayCheck N r=true := by
  have tail (m : ℕ) : citer (j+m) r=citer (i+m) r := by
    rw [CollatzLeastCounterexample.citer_add j,CollatzLeastCounterexample.citer_add i,same]
  obtain ⟨obs,h⟩ := (exists_circleSweepRealizesOrbit_iff_eventually_periodic r).mpr ⟨i,j,ij,same,tail⟩
  exact ⟨_,((circleSweepRealizesOrbit_iff_check odd).mp h).2⟩

/-- Failure of global coverage for a given odd seed is exactly
escape to infinity in standard states, not just unbounded limsup. -/
theorem circleOdd_no_coverage_iff_eventually_above {r : ℕ} (odd : r%2=1) :
    (∀ N, circleOddSeatStayCheck N r=false) ↔
      ∀ B, ∃ T, ∀ t≥T, B<citer t r := by
  constructor
  · intro none B
    classical
    let S := Finset.range (B+1)
    let first (b : ℕ) : ℕ :=
      if h : ∃ t, citer t r=b then Nat.find h else 0
    let T := S.sup first+1
    refine ⟨T,?_⟩
    intro t ht
    by_contra notAbove
    let b := citer t r
    have seen : ∃ t, citer t r=b := ⟨t,rfl⟩
    have hb : b∈S := Finset.mem_range.mpr (by dsimp only [b]; omega)
    have early : first b≤S.sup first := Finset.le_sup hb
    have atFirst : citer (first b) r=b := by
      simp only [first,dite_eq_left seen]
      exact Nat.find_spec seen
    obtain ⟨N,yes⟩ := repeated_state_gives_circle odd
      (show first b<t by dsimp [T] at ht; omega) atFirst
    simp [none N] at yes
  · intro escape N
    cases verdict : circleOddSeatStayCheck N r with
    | false => rfl
    | true =>
      have fit := (circleOddSeatStayCheck_iff odd).mp verdict
      have pre : ∀ t≤circleOddSeatEnvelopeHorizon N,
          citer t r%2=1 → firstSweepSeat 3 (citer t r)≤N := fun t _ ↦ fit t
      obtain ⟨i,j,lt,_,same⟩ := circleOddSeatPrefix_envelope_repeat odd pre
      have per : citer (j-i) (citer i r)=citer i r := by
        rw [← CollatzLeastCounterexample.citer_add,show i+(j-i)=j by omega,← same]
      obtain ⟨T,above⟩ := escape (citer i r)
      have mult (k : ℕ) : citer ((j-i)*k) (citer i r)=citer i r := by
        induction k with
        | zero => rfl
        | succ k ih => rw [Nat.mul_succ,CollatzLeastCounterexample.citer_add,ih,per]
      have bound := Nat.mul_le_mul_right T (show 1≤j-i by omega)
      simp only [Nat.one_mul] at bound
      have impossible := above (i+(j-i)*T) (by omega)
      rw [CollatzLeastCounterexample.citer_add,mult] at impossible
      omega

/-- If no circle fits, its size can force the first escape to occur
after any chosen finite time. This gives arbitrarily late record gates. -/
theorem circleOddFirstExit_cofinal {r : ℕ} (odd : r%2=1)
    (none : ∀ N, circleOddSeatStayCheck N r=false) (M T : ℕ) :
    ∃ N≥M, ∃ t>T, CircleOddFirstExit N r t := by
  let N := max M (circleOddPrefixCapacity r (T+1))
  obtain ⟨t,exit⟩ := (circleOddFirstExit_exists_iff_check_false odd).mpr (none N)
  have cap : circleOddPrefixCapacity r (T+1)≤N := Nat.le_max_right _ _
  refine ⟨N,Nat.le_max_left _ _,t,?_,exit⟩
  by_contra early
  exact (Nat.not_lt_of_ge (circleOddPrefixCapacity_le_iff.mp cap t (by omega) exit.2.1)) exit.2.2

/-- Above the initial seat, the first exit intervals partition exactly
the circles that fail the stay test. No exit is counted twice. -/
theorem circleOddFirstExit_partition {N r : ℕ} (odd : r%2=1)
    (inside : firstSweepSeat 3 r≤N) :
    circleOddSeatStayCheck N r=false ↔
    ∃! t, 0<t ∧ citer t r%2=1 ∧ circleOddPrefixCapacity r t≤N ∧
      N<firstSweepSeat 3 (citer t r) := by
  constructor
  · intro no
    obtain ⟨t,exit⟩ := (circleOddFirstExit_exists_iff_check_false odd).mpr no
    have pos : 0<t := by
      by_contra ht
      have tz : t=0 := by omega
      subst t
      exact Nat.not_lt_of_ge inside exit.2.2
    refine ⟨t,⟨pos,circleOddFirstExit_iff_interval.mp exit⟩,?_⟩
    intro u hu
    exact circleOddFirstExit_unique (circleOddFirstExit_iff_interval.mpr hu.2) exit
  · rintro ⟨t,ht,_⟩
    exact (circleOddFirstExit_exists_iff_check_false odd).mp
      ⟨t,circleOddFirstExit_iff_interval.mpr ht.2⟩

/-- If the smallest circle containing the whole orbit is larger than
the seed's own seat, its size is a record landing seat. -/
theorem circleOddSeat_minimal_cover_residue {r N : ℕ} (odd : r%2=1)
    (stay : circleOddSeatStayCheck N r=true)
    (minimal : ∀ M<N, circleOddSeatStayCheck M r=false)
    (grow : firstSweepSeat 3 r<N) : N%9=7 := by
  have pred : N-1<N := by omega
  obtain ⟨t,exit⟩ := (circleOddFirstExit_exists_iff_check_false odd).mpr (minimal _ pred)
  have tpos : 0<t := by
    by_contra ht
    have tz : t=0 := by omega
    subst t
    have gt : N-1<firstSweepSeat 3 r := exit.2.2
    omega
  have hit : firstSweepSeat 3 (citer t r)=N := by
    have low := exit.2.2
    have high := (circleOddSeatStayCheck_iff odd).mp stay t exit.2.1
    omega
  have res := (circleOddFirstExit_gate_band odd tpos exit).2.2
  rwa [hit] at res

theorem circleOddFirstExit_example :
    ∀ N, CircleOddFirstExit N 3 2 ↔ 4≤N ∧ N<7 := by
  intro N
  rw [circleOddFirstExit_iff_interval]
  have cap : circleOddPrefixCapacity 3 2=4 := by decide +kernel
  have out : firstSweepSeat 3 (citer 2 3)=7 := by decide +kernel
  have odd : citer 2 3%2=1 := by decide +kernel
  rw [cap,out]
  exact ⟨fun h ↦ h.2,fun h ↦ ⟨odd,h⟩⟩

/-- Cutting the standard clock at a state splits the seat budget into
 two independent budgets whose join is the maximum. -/
theorem circleOddPrefixCapacity_add (r a b : ℕ) :
    circleOddPrefixCapacity r (a+b)=
      max (circleOddPrefixCapacity r a) (circleOddPrefixCapacity (citer a r) b) := by
  have bounds (N : ℕ) : circleOddPrefixCapacity r (a+b)≤N ↔
      max (circleOddPrefixCapacity r a) (circleOddPrefixCapacity (citer a r) b)≤N := by
    simp only [max_le_iff,circleOddPrefixCapacity_le_iff]
    constructor
    · intro fit
      refine ⟨fun i hi oi ↦ fit i (by omega) oi,?_⟩
      intro i hi oi
      rw [← CollatzLeastCounterexample.citer_add] at oi ⊢
      exact fit (a+i) (by omega) oi
    · rintro ⟨pre,tail⟩ i hi oi
      by_cases before : i<a
      · exact pre i before oi
      · have split : a+(i-a)=i := by omega
        rw [← split,CollatzLeastCounterexample.citer_add] at oi ⊢
        exact tail (i-a) (by omega) oi
  exact le_antisymm ((bounds _).mpr le_rfl) ((bounds _).mp le_rfl)

/-- The suffix's first exit is an exit of the original orbit exactly
when the original prefix fits; the clocks add without any correction. -/
theorem circleOddFirstExit_add_iff {N r a b : ℕ} :
    CircleOddFirstExit N r (a+b) ↔
      circleOddPrefixCapacity r a≤N ∧ CircleOddFirstExit N (citer a r) b := by
  simp only [circleOddFirstExit_iff_interval,circleOddPrefixCapacity_add,max_le_iff,
    CollatzLeastCounterexample.citer_add]
  tauto

/-- At a genuine meeting, the complete first-exit spectrum on the shared
suffix is identical after shifting the clock, above both prefix budgets. -/
theorem circleOddFirstExit_meet_iff {N r s a b t : ℕ}
    (meet : citer a r=citer b s)
    (fit : max (circleOddPrefixCapacity r a) (circleOddPrefixCapacity s b)≤N) :
    CircleOddFirstExit N r (a+t) ↔ CircleOddFirstExit N s (b+t) := by
  obtain ⟨hr,hs⟩ := max_le_iff.mp fit
  rw [circleOddFirstExit_add_iff,circleOddFirstExit_add_iff,meet,and_iff_right hr,
    and_iff_right hs]

/-- Fit the prefix once and reuse the exact all-future suffix condition.
The cut state may be even; there is no oddness assumption here. -/
theorem circleOddOrbitFit_add_iff {N r a : ℕ} :
    (∀ i, citer i r%2=1 → firstSweepSeat 3 (citer i r)≤N) ↔
      circleOddPrefixCapacity r a≤N ∧
        ∀ i, citer i (citer a r)%2=1 → firstSweepSeat 3 (citer i (citer a r))≤N := by
  constructor
  · intro fit
    refine ⟨circleOddPrefixCapacity_le_iff.mpr (fun i _ oi ↦ fit i oi),?_⟩
    intro i oi
    rw [← CollatzLeastCounterexample.citer_add] at oi ⊢
    exact fit (a+i) oi
  · rintro ⟨pre,tail⟩ i oi
    by_cases before : i<a
    · exact circleOddPrefixCapacity_le_iff.mp pre i before oi
    · have split : a+(i-a)=i := by omega
      rw [← split,CollatzLeastCounterexample.citer_add] at oi ⊢
      exact tail (i-a) oi

/-- Above the two prefix budgets the fixed-circle decisions agree.
The tested seeds must be odd, but their meeting state need not be. -/
theorem circleOddSeatStayCheck_meet {N r s a b : ℕ}
    (oddR : r%2=1) (oddS : s%2=1) (meet : citer a r=citer b s)
    (fit : max (circleOddPrefixCapacity r a) (circleOddPrefixCapacity s b)≤N) :
    circleOddSeatStayCheck N r=circleOddSeatStayCheck N s := by
  obtain ⟨hr,hs⟩ := max_le_iff.mp fit
  have iffTrue : circleOddSeatStayCheck N r=true ↔ circleOddSeatStayCheck N s=true := by
    rw [circleOddSeatStayCheck_iff oddR,circleOddSeatStayCheck_iff oddS,
      circleOddOrbitFit_add_iff (r:=r) (a:=a),circleOddOrbitFit_add_iff (r:=s) (a:=b),meet,
      and_iff_right hr,and_iff_right hs]
  cases hR : circleOddSeatStayCheck N r <;> cases hS : circleOddSeatStayCheck N s <;>
    simp_all

/-- A common tail does not rescue a prefix that has already escaped. -/
theorem circleOddMeeting_prefix_condition_example :
    citer 7 3=citer 0 1 ∧ circleOddSeatStayCheck 6 3=false ∧
      circleOddSeatStayCheck 6 1=true ∧ circleOddPrefixCapacity 3 7=7 := by
  decide +kernel

/-- A standard-clock repetition has a finite set of representatives:
every later state occurs strictly before the closing clock. -/
theorem circleRepeat_representative {r i j : ℕ} (lt : i<j)
    (eq : citer i r=citer j r) (t : ℕ) : ∃ k<j, citer k r=citer t r := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases small : t<j
    · exact ⟨t,small,rfl⟩
    · have join : j+(t-j)=t := by omega
      have earlier : i+(t-j)<t := by omega
      obtain ⟨k,hk,hval⟩ := ih _ earlier
      refine ⟨k,hk,hval.trans ?_⟩
      calc
        citer (i+(t-j)) r = citer (t-j) (citer j r) := by
          rw [CollatzLeastCounterexample.citer_add,eq]
        _ = citer t r := by rw [← CollatzLeastCounterexample.citer_add,join]

/-- The first j states of any certified repetition determine the exact
minimal circle, regardless of which repetition was supplied. -/
theorem circleOddSeatStayCheck_iff_repeat_capacity {N r i j : ℕ}
    (odd : r%2=1) (lt : i<j) (eq : citer i r=citer j r) :
    circleOddSeatStayCheck N r=true ↔ circleOddPrefixCapacity r j≤N := by
  rw [circleOddSeatStayCheck_iff odd,circleOddPrefixCapacity_le_iff]
  constructor
  · intro fit t _ ot
    exact fit t ot
  · intro fit t ot
    obtain ⟨k,hk,he⟩ := circleRepeat_representative lt eq t
    rw [← he] at ot ⊢
    exact fit k hk ot

/-- All repetition certificates for one orbit give the same capacity. -/
theorem circleOddPrefixCapacity_repeat_eq {r i j a b : ℕ}
    (odd : r%2=1) (ij : i<j) (ab : a<b)
    (hij : citer i r=citer j r) (hab : citer a r=citer b r) :
    circleOddPrefixCapacity r j=circleOddPrefixCapacity r b := by
  have same (N : ℕ) : circleOddPrefixCapacity r j≤N ↔ circleOddPrefixCapacity r b≤N :=
    (circleOddSeatStayCheck_iff_repeat_capacity odd ij hij).symm.trans
      (circleOddSeatStayCheck_iff_repeat_capacity odd ab hab)
  exact le_antisymm ((same _).mpr le_rfl) ((same _).mp le_rfl)

/-- No visit to 1 can be hidden beyond the closing clock. -/
theorem circleHitsOne_iff_repeat_prefix {r i j : ℕ}
    (lt : i<j) (eq : citer i r=citer j r) :
    (∃ t, citer t r=1) ↔ ∃ k<j, citer k r=1 := by
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨k,hk,he⟩ := circleRepeat_representative lt eq t
    exact ⟨k,hk,he.trans ht⟩
  · rintro ⟨k,_,hk⟩
    exact ⟨k,hk⟩

/-- The first collision is canonical: the prefix is injective and
there is a unique earlier index for the repeated state. Its exact
circle capacity and hit-one verdict are certified by that prefix. -/
theorem circleOddSeatStayCheck_first_collision {N r : ℕ} (odd : r%2=1)
    (stay : circleOddSeatStayCheck N r=true) :
    ∃ i j, i<j ∧ j≤circleOddSeatEnvelopeHorizon N ∧ citer i r=citer j r ∧
      (∀ a b, a<b → b<j → citer a r≠citer b r) ∧
      (∀ k<j, citer k r=citer j r → k=i) ∧
      (∀ M, circleOddSeatStayCheck M r=true ↔ circleOddPrefixCapacity r j≤M) ∧
      ((∃ t, citer t r=1) ↔ ∃ k<j, citer k r=1) := by
  let P (j : ℕ) := ∃ i : Fin j, citer i.val r=citer j r
  let (j : ℕ) : Decidable (P j) := by unfold P; infer_instance
  have fit := (circleOddSeatStayCheck_iff odd).mp stay
  obtain ⟨a,b,ab,hb,eq⟩ := circleOddSeatPrefix_envelope_repeat odd
    (fun t _ ot ↦ fit t ot)
  have found : ∃ j, P j := ⟨b,⟨⟨a,ab⟩,eq⟩⟩
  let j := Nat.find found
  obtain ⟨i,hi⟩ := Nat.find_spec found
  have hj : j≤circleOddSeatEnvelopeHorizon N :=
    (Nat.find_min' found (show P b from ⟨⟨a,ab⟩,eq⟩)).trans hb
  have distinct (a b : ℕ) (ab : a<b) (bj : b<j) : citer a r≠citer b r :=
    fun e ↦ Nat.find_min found bj ⟨⟨a,ab⟩,e⟩
  refine ⟨i.val,j,i.isLt,hj,hi,distinct,?_,
    fun _ ↦ circleOddSeatStayCheck_iff_repeat_capacity odd i.isLt hi,
    circleHitsOne_iff_repeat_prefix i.isLt hi⟩
  intro k hk he
  rcases lt_trichotomy k i.val with less | same | more
  · exact (distinct k i.val less i.isLt (he.trans hi.symm)).elim
  · exact same
  · exact (distinct i.val k more hk (hi.trans he.symm)).elim

/-- Find the first matching earlier clock, if any, for a given closing clock. -/
private def circleClockPrior (r j : ℕ) : Option ℕ :=
  (List.range j).find? fun i ↦ decide (citer i r=citer j r)

private theorem circleClockPrior_none_iff {r j : ℕ} :
    circleClockPrior r j=none ↔ ∀ i<j, citer i r≠citer j r := by
  simp [circleClockPrior,List.find?_eq_none]

private theorem circleClockPrior_sound {r i j : ℕ}
    (found : circleClockPrior r j=some i) : i<j ∧ citer i r=citer j r := by
  change (List.range j).find? (fun k ↦ decide (citer k r=citer j r))=some i at found
  exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some found),
    of_decide_eq_true (@List.find?_some ℕ (fun k ↦ decide (citer k r=citer j r)) i _ found)⟩

/-- Earliest standard-clock collision with closing clock at most H.
The search is bounded and returns the opening and closing clocks, not states. -/
def circleClockFirstCollision (r H : ℕ) : Option (ℕ × ℕ) := do
  let j ← (List.range (H+1)).find? fun j ↦ (circleClockPrior r j).isSome
  let i ← circleClockPrior r j
  return (i,j)

theorem circleClockFirstCollision_some_iff {r H i j : ℕ} :
    circleClockFirstCollision r H=some (i,j) ↔
      i<j ∧ j≤H ∧ citer i r=citer j r ∧
        ∀ a b, a<b → b<j → citer a r≠citer b r := by
  let p (k : ℕ) := (circleClockPrior r k).isSome
  have none_iff (b : ℕ) : p b=false ↔ ∀ a<b, citer a r≠citer b r := by
    change (circleClockPrior r b).isSome=false ↔ _
    rw [← circleClockPrior_none_iff]
    cases circleClockPrior r b <;> simp
  change ((List.range (H+1)).find? p).bind
    (fun k ↦ (circleClockPrior r k).bind fun l ↦ some (l,k))=some (i,j) ↔ _
  have search (k : ℕ) : (List.range (H+1)).find? p=some k ↔
      p k=true ∧ k≤H ∧ ∀ b<k, p b=false := by
    rw [List.find?_eq_some_iff_getElem]
    simp only [List.length_range,List.getElem_range,Bool.not_eq_true_eq_eq_false]
    constructor
    · rintro ⟨ok,l,hl,rfl,earlier⟩
      exact ⟨ok,by omega,earlier⟩
    · rintro ⟨ok,le,earlier⟩
      exact ⟨ok,k,by omega,rfl,earlier⟩
  constructor
  · intro found
    cases hj : (List.range (H+1)).find? p with
    | none => simp [hj] at found
    | some k =>
      rcases search k |>.mp hj with ⟨_,hk,pre⟩
      cases hi : circleClockPrior r k with
      | none => simp [hj,hi] at found
      | some l =>
        simp only [hj,hi,Option.bind_some,Option.some.injEq,Prod.mk.injEq] at found
        rcases found with ⟨rfl,rfl⟩
        obtain ⟨lt,eq⟩ := circleClockPrior_sound hi
        exact ⟨lt,hk,eq,fun a b hab hbk ↦ (none_iff b).mp (pre b hbk) a hab⟩
  · rintro ⟨lt,hj,eq,pre⟩
    cases hi : circleClockPrior r j with
    | none => exact ((circleClockPrior_none_iff.mp hi i lt) eq).elim
    | some k =>
      have same : k=i := by
        obtain ⟨hk,he⟩ := circleClockPrior_sound hi
        rcases lt_trichotomy k i with lower | equal | higher
        · exact (pre k i lower lt (he.trans eq.symm)).elim
        · exact equal
        · exact (pre i k higher hk (eq.trans he.symm)).elim
      subst k
      have found := (search j).mpr ⟨by simp [p,hi],hj,
        fun b hb ↦ (none_iff b).mpr (fun a ha ↦ pre a b ha hb)⟩
      simp [found,hi]

/-- For an odd seed, return a first-collision certificate precisely when
 the supplied circle covers the whole orbit. No circle enlargement is done. -/
def circleOddSeatRepeatCertificate (N r : ℕ) : Option (ℕ × ℕ) :=
  if circleOddSeatStayCheck N r then circleClockFirstCollision r (circleOddSeatEnvelopeHorizon N)
  else none

theorem circleOddSeatRepeatCertificate_none_iff {N r : ℕ} (odd : r%2=1) :
    circleOddSeatRepeatCertificate N r=none ↔ circleOddSeatStayCheck N r=false := by
  cases hs : circleOddSeatStayCheck N r with
  | false => simp [circleOddSeatRepeatCertificate,hs]
  | true =>
    obtain ⟨i,j,hi,hj,eq,pre,_⟩ := circleOddSeatStayCheck_first_collision odd hs
    have cert := circleClockFirstCollision_some_iff.mpr ⟨hi,hj,eq,pre⟩
    simp [circleOddSeatRepeatCertificate,hs,cert]

theorem circleOddSeatRepeatCertificate_sound {N r i j : ℕ} (odd : r%2=1)
    (cert : circleOddSeatRepeatCertificate N r=some (i,j)) :
    i<j ∧ j≤circleOddSeatEnvelopeHorizon N ∧ citer i r=citer j r ∧
      (∀ a b, a<b → b<j → citer a r≠citer b r) ∧
      (∀ M, circleOddSeatStayCheck M r=true ↔ circleOddPrefixCapacity r j≤M) ∧
      ((∃ t, citer t r=1) ↔ ∃ k<j, citer k r=1) := by
  cases hs : circleOddSeatStayCheck N r with
  | false => simp [circleOddSeatRepeatCertificate,hs] at cert
  | true =>
    simp only [circleOddSeatRepeatCertificate,hs,ite_true] at cert
    obtain ⟨hi,hj,eq,pre⟩ := circleClockFirstCollision_some_iff.mp cert
    exact ⟨hi,hj,eq,pre,fun _ ↦ circleOddSeatStayCheck_iff_repeat_capacity odd hi eq,
      circleHitsOne_iff_repeat_prefix hi eq⟩

theorem circleOddSeatRepeatCertificate_examples :
    circleClockFirstCollision 3 7=none ∧
      circleClockFirstCollision 3 8=some (5,8) ∧
      circleOddSeatRepeatCertificate 7 3=some (5,8) ∧
      circleOddSeatRepeatCertificate 6 3=none := by decide +kernel

/-- A minimal covering circle wider than the seed's own seat ends at
an odd rank congruent to 5 modulo 12, hence at a seat congruent to 7 modulo 18. -/
theorem circleOddSeat_minimal_cover_residue_mod18 {r N : ℕ} (odd : r%2=1)
    (stay : circleOddSeatStayCheck N r=true)
    (minimal : ∀ M<N, circleOddSeatStayCheck M r=false)
    (grow : firstSweepSeat 3 r<N) : N%18=7 := by
  have mod9 := circleOddSeat_minimal_cover_residue odd stay minimal grow
  have pred : N-1<N := by omega
  obtain ⟨t,escape⟩ := (circleOddFirstExit_exists_iff_check_false odd).mpr (minimal _ pred)
  have fit := (circleOddSeatStayCheck_iff odd).mp stay
  let v := citer t r
  have ov : v%2=1 := escape.2.1
  have atN : firstSweepSeat 3 v=N := by
    have low : N-1<firstSweepSeat 3 v := escape.2.2
    have high := fit t escape.2.1
    change firstSweepSeat 3 v≤N at high
    omega
  have two : citer (t+2) r=firstSweepSeat 3 v+1 := by
    rw [CollatzLeastCounterexample.citer_add]
    exact odd_citer_two_eq_seat ov
  have desc : v%4=1 := by
    by_contra notOne
    have oddNext : citer (t+2) r%2=1 := by
      rw [two]
      unfold firstSweepSeat
      omega
    have capped : firstSweepSeat 3 (citer (t+2) r)≤N := fit (t+2) oddNext
    rw [two,← atN] at capped
    unfold firstSweepSeat at capped
    omega
  rw [← atN] at mod9 ⊢
  unfold firstSweepSeat at mod9 ⊢
  omega

/-- Round down to the largest eligible covering size, keeping the seed's
own seat as a candidate. The rule is meant for circles containing the seed. -/
def circleOddSeatRoundBudget (N r : ℕ) : ℕ :=
  max (firstSweepSeat 3 r) (if 7≤N then 18*((N-7)/18)+7 else 0)

/-- The rounded size gives exactly the same all-future coverage verdict. -/
theorem circleOddSeatStayCheck_round {N r : ℕ} (odd : r%2=1)
    (inside : firstSweepSeat 3 r≤N) :
    circleOddSeatStayCheck (circleOddSeatRoundBudget N r) r=circleOddSeatStayCheck N r := by
  have smaller : circleOddSeatRoundBudget N r≤N := by
    unfold circleOddSeatRoundBudget
    apply max_le_iff.mpr
    exact ⟨inside, by split <;> omega⟩
  have mono {A B : ℕ} (le : A≤B) (yes : circleOddSeatStayCheck A r=true) :
      circleOddSeatStayCheck B r=true :=
    (circleOddSeatStayCheck_iff odd).mpr (fun t ot ↦
      ((circleOddSeatStayCheck_iff odd).mp yes t ot).trans le)
  have preserve (yes : circleOddSeatStayCheck N r=true) :
      circleOddSeatStayCheck (circleOddSeatRoundBudget N r) r=true := by
    have ex : ∃ M, circleOddSeatStayCheck M r=true := ⟨N,yes⟩
    let M := Nat.find ex
    have pass : circleOddSeatStayCheck M r=true := Nat.find_spec ex
    have le : M≤N := Nat.find_min' ex yes
    have minimum : ∀ K<M, circleOddSeatStayCheck K r=false := by
      intro K hk
      cases h : circleOddSeatStayCheck K r with
      | false => rfl
      | true => exact (Nat.find_min ex hk h).elim
    apply mono _ pass
    by_cases h : M≤firstSweepSeat 3 r
    · exact h.trans (le_max_left _ _)
    · have res := circleOddSeat_minimal_cover_residue_mod18 odd pass minimum (by omega)
      unfold circleOddSeatRoundBudget
      have enough : 7≤N := by omega
      exact (show M≤(if 7≤N then 18*((N-7)/18)+7 else 0) by rw [ite_eq_left enough]; omega).trans
        (le_max_right _ _)
  cases a : circleOddSeatStayCheck (circleOddSeatRoundBudget N r) r <;>
    cases b : circleOddSeatStayCheck N r
  · rfl
  · exact (Bool.noConfusion (a.symm.trans (preserve b)))
  · exact (Bool.noConfusion (b.symm.trans (mono smaller a)))
  · rfl

/-- Rounding never drops more than seventeen original seats. -/
theorem circleOddSeatRoundBudget_bounds {N r : ℕ} (inside : firstSweepSeat 3 r≤N) :
    circleOddSeatRoundBudget N r≤N ∧ N≤circleOddSeatRoundBudget N r+17 := by
  unfold circleOddSeatRoundBudget
  split <;> omega

theorem circleOddSeatRoundBudget_examples :
    circleOddSeatRoundBudget 24 3=7 ∧ circleOddSeatStayCheck 7 3=true ∧
      circleOddSeatRoundBudget 6 3=4 ∧ circleOddSeatStayCheck 4 3=false ∧
      circleOddSeatRoundBudget 22 15=22 := by decide +kernel

/-- Along an exact odd-to-odd segment, coverage pulls back along the
orbit precisely when the original seats before the meeting also fit. -/
theorem circleOddSeatStayCheck_pullback {N r t : ℕ} (odd : r%2=1)
    (target : citer t r%2=1) :
    circleOddSeatStayCheck N r=true ↔
      circleOddPrefixCapacity r t≤N ∧ circleOddSeatStayCheck N (citer t r)=true := by
  rw [circleOddSeatStayCheck_iff odd,circleOddSeatStayCheck_iff target]
  exact circleOddOrbitFit_add_iff

/-- For an odd first return the entire prefix budget is just the source seat. -/
theorem circleOddSeatStayCheck_first_return {N r z e : ℕ} (odd : r%2=1)
    (ret : CircleFirstOddReturn r z e) :
    circleOddSeatStayCheck N r=true ↔
      firstSweepSeat 3 r≤N ∧ circleOddSeatStayCheck N z=true := by
  rcases ret with ⟨oz,eq,even⟩
  have cap : circleOddPrefixCapacity r (e+2)≤N ↔ firstSweepSeat 3 r≤N := by
    rw [circleOddPrefixCapacity_le_iff]
    constructor
    · intro fit
      exact fit 0 (by omega) odd
    · intro fit i hi oi
      cases i with
      | zero => exact fit
      | succ k => have ne := even k (by omega); omega
  have ot : citer (e+2) r%2=1 := eq.symm ▸ oz
  rw [circleOddSeatStayCheck_pullback odd ot,cap,eq]

/-- Existence of a finite covering circle is constant along any finite
odd-to-odd segment. This includes inverse branches, not just descent. -/
theorem circleOddSeat_has_cover_iff_at_odd {r t : ℕ} (odd : r%2=1)
    (target : citer t r%2=1) :
    (∃ N, circleOddSeatStayCheck N r=true) ↔
      ∃ N, circleOddSeatStayCheck N (citer t r)=true := by
  constructor
  · rintro ⟨N,yes⟩
    exact ⟨N,((circleOddSeatStayCheck_pullback odd target).mp yes).2⟩
  · rintro ⟨N,yes⟩
    let M := max N (circleOddPrefixCapacity r t)
    refine ⟨M,(circleOddSeatStayCheck_pullback odd target).mpr ⟨le_max_right _ _,?_⟩⟩
    apply (circleOddSeatStayCheck_iff target).mpr
    intro k ok
    exact ((circleOddSeatStayCheck_iff target).mp yes k ok).trans (le_max_left _ _)

/-- A smallest odd seed without a cover cannot be entered from a smaller
odd source: one more predecessor excludes the entire class 11 mod 12. -/
theorem circleOddSeat_least_uncovered_not_eleven {r : ℕ} (odd : r%2=1)
    (none : ¬∃ N, circleOddSeatStayCheck N r=true)
    (lower : ∀ s<r, s%2=1 → ∃ N, circleOddSeatStayCheck N s=true) : r%12≠11 := by
  intro res
  let s := (2*r-1)/3
  have hs : s<r := by dsimp [s]; omega
  have os : s%2=1 := by dsimp [s]; omega
  have eq : citer 2 s=r := by
    change collatz (collatz s)=r
    have affine : 3*s+1=2*r := by dsimp [s]; omega
    rw [collatz_odd os,affine,collatz_even (by omega)]
    omega
  have ot : citer 2 s%2=1 := eq.symm ▸ odd
  have cover := (circleOddSeat_has_cover_iff_at_odd os ot).mp (lower s hs os)
  rw [eq] at cover
  exact none cover

/-- If all odd seeds smaller than r have a cover, so do all positive
states smaller than r, since an even initial step contributes no odd seat. -/
private theorem circleOddOrbitFit_of_smaller_odd {r : ℕ}
    (lower : ∀ s<r, s%2=1 → ∃ N, circleOddSeatStayCheck N s=true)
    (y : ℕ) (pos : 0<y) (lt : y<r) :
    ∃ N, ∀ i, citer i y%2=1 → firstSweepSeat 3 (citer i y)≤N := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    by_cases oy : y%2=1
    · obtain ⟨N,yes⟩ := lower y lt oy
      exact ⟨N,(circleOddSeatStayCheck_iff oy).mp yes⟩
    · have ey : y%2=0 := by omega
      have step : citer 1 y=y/2 := collatz_even ey
      obtain ⟨N,fit⟩ := ih (y/2) (by omega) (by omega) (by omega)
      refine ⟨N,(circleOddOrbitFit_add_iff (a:=1)).mpr ⟨?_,by rwa [step]⟩⟩
      apply circleOddPrefixCapacity_le_iff.mpr
      intro i hi oi
      have zero : i=0 := by omega
      subst i
      exact (oy oi).elim

/-- The least seed that escapes every fixed circle has no smaller
standard state along its orbit, including at the even clocks. -/
theorem circleOddSeat_least_uncovered_orbit_ge {r : ℕ} (odd : r%2=1)
    (none : ¬∃ N, circleOddSeatStayCheck N r=true)
    (lower : ∀ s<r, s%2=1 → ∃ N, circleOddSeatStayCheck N s=true) :
    ∀ t, r≤citer t r := by
  intro t
  by_contra h
  have pos := CycleMinimal.citer_pos r (by omega) t
  obtain ⟨N,fit⟩ := circleOddOrbitFit_of_smaller_odd lower (citer t r) pos (by omega)
  let M := max N (circleOddPrefixCapacity r t)
  apply none
  refine ⟨M,(circleOddSeatStayCheck_iff odd).mpr
    ((circleOddOrbitFit_add_iff (a:=t)).mpr ⟨le_max_right _ _,?_⟩)⟩
  exact fun k ok ↦ (fit k ok).trans (le_max_left _ _)

/-- Existence of a covering circle depends only on the common tail:
both finite prefixes fit after enlarging the circle. -/
theorem circleOddSeat_has_cover_iff_of_meet {r s a b : ℕ}
    (oddR : r%2=1) (oddS : s%2=1) (meet : citer a r=citer b s) :
    (∃ N, circleOddSeatStayCheck N r=true) ↔
      ∃ N, circleOddSeatStayCheck N s=true := by
  have transfer (x y i k : ℕ) (ox : x%2=1) (oy : y%2=1)
      (eq : citer i x=citer k y) (cov : ∃ N, circleOddSeatStayCheck N x=true) :
      ∃ N, circleOddSeatStayCheck N y=true := by
    obtain ⟨N,yes⟩ := cov
    let M := max N (max (circleOddPrefixCapacity x i) (circleOddPrefixCapacity y k))
    have grow : circleOddSeatStayCheck M x=true :=
      (circleOddSeatStayCheck_iff ox).mpr
        (fun t ot ↦ ((circleOddSeatStayCheck_iff ox).mp yes t ot).trans (le_max_left _ _))
    have same := circleOddSeatStayCheck_meet ox oy eq (le_max_right N _)
    exact ⟨M,same.symm.trans grow⟩
  exact ⟨transfer r s a b oddR oddS meet,transfer s r b a oddS oddR meet.symm⟩

/-- No smaller odd seed can share any standard state with the least
uncovered odd seed, even at different clocks or at an even state. -/
theorem circleOddSeat_least_uncovered_no_smaller_meeting {r s a b : ℕ}
    (oddR : r%2=1) (oddS : s%2=1) (small : s<r)
    (none : ¬∃ N, circleOddSeatStayCheck N r=true)
    (lower : ∀ u<r, u%2=1 → ∃ N, circleOddSeatStayCheck N u=true) :
    citer a r≠citer b s := by
  intro meet
  exact none ((circleOddSeat_has_cover_iff_of_meet oddR oddS meet).mpr
    (lower s small oddS))

/-- A positive smaller seed is enough to exclude a common tail.
An even smaller seed can first be divided down to an odd seed. -/
theorem circleOddSeat_least_uncovered_no_smaller_positive_meeting {r s a b : ℕ}
    (odd : r % 2 = 1) (pos : 0 < s) (small : s < r)
    (none : ¬ ∃ N, circleOddSeatStayCheck N r = true)
    (lower : ∀ u < r, u % 2 = 1 → ∃ N, circleOddSeatStayCheck N u = true) :
    citer a r ≠ citer b s := by
  intro meet
  obtain ⟨N, fit⟩ := circleOddOrbitFit_of_smaller_odd lower s pos small
  have tail := ((circleOddOrbitFit_add_iff (a := b)).mp fit).2
  rw [← meet] at tail
  let M := max N (circleOddPrefixCapacity r a)
  apply none
  refine ⟨M, (circleOddSeatStayCheck_iff odd).mpr
    ((circleOddOrbitFit_add_iff (a := a)).mpr ⟨le_max_right _ _, ?_⟩)⟩
  exact fun k ok ↦ (tail k ok).trans (le_max_left _ _)

/-- Transfer the mod-48 meeting family to the least-uncovered
hypothesis. -/
theorem circleOddSeat_least_uncovered_not_mod48_three {r : ℕ} (odd : r % 2 = 1)
    (none : ¬ ∃ N, circleOddSeatStayCheck N r = true)
    (lower : ∀ s < r, s % 2 = 1 → ∃ N, circleOddSeatStayCheck N s = true) :
    r % 48 ≠ 3 := by
  intro res
  obtain ⟨s, a, b, pos, small, meet⟩ :=
    CollatzBridgeNoMeet.common_iterate_mod_fortyEight_three r res
  exact circleOddSeat_least_uncovered_no_smaller_positive_meeting odd pos small none lower meet

theorem circleOddSeat_least_uncovered_not_207_mod576 {r : ℕ} (odd : r % 2 = 1)
    (none : ¬ ∃ N, circleOddSeatStayCheck N r = true)
    (lower : ∀ s < r, s % 2 = 1 → ∃ N, circleOddSeatStayCheck N s = true) :
    r % 576 ≠ 207 := by
  intro res
  obtain ⟨s, a, b, pos, small, meet⟩ :=
    CollatzBridgeNoMeet.common_iterate_mod576_207 r res
  exact circleOddSeat_least_uncovered_no_smaller_positive_meeting odd pos small none lower meet

/-- The earlier nine-step affine meeting now uses the common certificate checker. -/
theorem common_iterate_mod64_fifteen (q : ℕ) :
    citer 9 (64 * q + 15) = citer 1 (54 * q + 13) :=
  (AffineMeeting.Certificate.sound AffineMeeting.reference_checks.2.2.1 q).2.2.2

/-- One affine identity excludes a whole class from the least-uncovered
seed, rather than only checking more individual residues. -/
theorem circleOddSeat_least_uncovered_not_fifteen_mod64 {r : ℕ} (odd : r % 2 = 1)
    (none : ¬ ∃ N, circleOddSeatStayCheck N r = true)
    (lower : ∀ s < r, s % 2 = 1 → ∃ N, circleOddSeatStayCheck N s = true) :
    r % 64 ≠ 15 := by
  intro hr
  let q := r / 64
  have h : r = 64 * q + 15 := by dsimp [q]; omega
  exact circleOddSeat_least_uncovered_no_smaller_positive_meeting
    (s := 54 * q + 13) odd (by omega) (by omega) none lower
    (by rw [h]; exact common_iterate_mod64_fifteen q)

/-- New class found by the bounded search and checked for all natural parameters. -/
theorem circleOddSeat_least_uncovered_not_367_mod512 {r : ℕ} (odd : r % 2 = 1)
    (none : ¬ ∃ N, circleOddSeatStayCheck N r = true)
    (lower : ∀ s < r, s % 2 = 1 → ∃ N, circleOddSeatStayCheck N s = true) :
    r % 512 ≠ 367 := by
  intro hr
  let q := r / 512
  have split : r = AffineMeeting.mod512.large.eval q := by
    change r = 512 * q + 367
    dsimp [q]
    omega
  obtain ⟨pos, small, _, meet⟩ :=
    AffineMeeting.Certificate.sound AffineMeeting.reference_checks.2.2.2 q
  rw [← split] at small meet
  exact circleOddSeat_least_uncovered_no_smaller_positive_meeting odd pos small none lower meet

/-- A published five-step predecessor family also excludes whole
classes for finite-circle coverage, without assuming convergence. -/
theorem circleOddSeat_least_uncovered_not_four_mod_nine {r : ℕ} (odd : r%2=1)
    (none : ¬∃ N, circleOddSeatStayCheck N r=true)
    (lower : ∀ s<r, s%2=1 → ∃ N, circleOddSeatStayCheck N s=true) :
    r%9≠4 := by
  intro hr
  obtain ⟨s, pos, small, enter⟩ := CollatzBridgeNoMeet.smaller_predecessor_mod_nine r hr
  exact circleOddSeat_least_uncovered_no_smaller_positive_meeting odd pos small none lower
    (show citer 0 r = citer 5 s from enter.symm)

/-- Combining the inverse predecessor test with two exact forward
descents restricts the least uncovered seed to six classes mod 48. -/
theorem circleOddSeat_least_uncovered_mod48 {r : ℕ} (odd : r%2=1)
    (none : ¬∃ N, circleOddSeatStayCheck N r=true)
    (lower : ∀ s<r, s%2=1 → ∃ N, circleOddSeatStayCheck N s=true) :
    r%48=7 ∨ r%48=15 ∨ r%48=27 ∨ r%48=31 ∨ r%48=39 ∨ r%48=43 := by
  have all := circleOddSeat_least_uncovered_orbit_ge odd none lower
  have big : 1<r := by
    by_contra h
    have one : r=1 := by omega
    subst r
    exact none ⟨1,by decide +kernel⟩
  have modFour : r%4=3 := by
    by_contra h
    have even : ((3*r+1)/2)%2=0 := by omega
    have two : citer 2 r=(3*r+1)/2 := by
      change collatz (collatz r)=_
      rw [collatz_odd odd,collatz_even (by omega)]
    have ge := all 3
    rw [show 3=2+1 by rfl,CollatzLeastCounterexample.citer_add,two] at ge
    change r≤collatz ((3*r+1)/2) at ge
    rw [collatz_even even] at ge
    omega
  have modSixteen : r%16≠3 := by
    intro eq
    have split : 16*(r/16)+3=r := by omega
    have lt := citer_six_sixteen_mul_add_three_lt (r/16)
    rw [split] at lt
    exact (Nat.not_lt_of_ge (all 6)) lt
  have inv := circleOddSeat_least_uncovered_not_eleven odd none lower
  omega

/-- Four refined mod-96 classes among the least-uncovered candidates
have a uniform eight-step affine descent. -/
private theorem least_uncovered_no_residue_96 (s : ℕ)
    (hs : s=43 ∨ s=55 ∨ s=75 ∨ s=87) (u : ℕ) :
    citer 8 (96*u+s)<96*u+s := by
  rcases hs with rfl | rfl | rfl | rfl
  · have check : affineDescentCheck 96 43 8 0 96 43=some 8 := by decide +kernel
    exact affineDescentCheck_sound 96 43 8 0 96 43 8 check (by intro t; rfl) u
  · have check : affineDescentCheck 96 55 8 0 96 55=some 8 := by decide +kernel
    exact affineDescentCheck_sound 96 55 8 0 96 55 8 check (by intro t; rfl) u
  · have check : affineDescentCheck 96 75 8 0 96 75=some 8 := by decide +kernel
    exact affineDescentCheck_sound 96 75 8 0 96 75 8 check (by intro t; rfl) u
  · have check : affineDescentCheck 96 87 8 0 96 87=some 8 := by decide +kernel
    exact affineDescentCheck_sound 96 87 8 0 96 87 8 check (by intro t; rfl) u

/-- Refining the six mod-48 candidates with the five-step
mod-9 predecessor leaves fifteen candidate residues modulo 144. -/
theorem circleOddSeat_least_uncovered_mod144 {r : ℕ} (odd : r%2=1)
    (none : ¬∃ N, circleOddSeatStayCheck N r=true)
    (lower : ∀ s<r, s%2=1 → ∃ N, circleOddSeatStayCheck N s=true) :
    r%144=7 ∨ r%144=15 ∨ r%144=27 ∨ r%144=39 ∨ r%144=43 ∨
    r%144=55 ∨ r%144=63 ∨ r%144=75 ∨ r%144=79 ∨ r%144=87 ∨
    r%144=91 ∨ r%144=111 ∨ r%144=123 ∨ r%144=127 ∨ r%144=135 := by
  have h48 := circleOddSeat_least_uncovered_mod48 odd none lower
  have h9 := circleOddSeat_least_uncovered_not_four_mod_nine odd none lower
  omega

/-- The least-uncovered starting value has eight possible residue
classes modulo 96, refining the six candidates modulo 48. -/
theorem circleOddSeat_least_uncovered_mod96 {r : ℕ} (odd : r%2=1)
    (none : ¬∃ N, circleOddSeatStayCheck N r=true)
    (lower : ∀ s<r, s%2=1 → ∃ N, circleOddSeatStayCheck N s=true) :
    r%96=7 ∨ r%96=15 ∨ r%96=27 ∨ r%96=31 ∨
      r%96=39 ∨ r%96=63 ∨ r%96=79 ∨ r%96=91 := by
  have mod48 := circleOddSeat_least_uncovered_mod48 odd none lower
  have all := circleOddSeat_least_uncovered_orbit_ge odd none lower
  have excluded (s : ℕ) (hs : s=43 ∨ s=55 ∨ s=75 ∨ s=87)
      (eq : r%96=s) : False := by
    have desc := least_uncovered_no_residue_96 s hs (r/96)
    have split : 96*(r/96)+r%96=r := by omega
    have seedEq : 96*(r/96)+s=r := by omega
    exact (Nat.not_lt_of_ge (all 8)) (by simpa only [seedEq] using desc)
  have reduced : r%96%48=r%48 := Nat.mod_mod_of_dvd r (by norm_num)
  have ne43 : r%96≠43 := by
    intro eq
    exact excluded 43 (by omega) eq
  have ne55 : r%96≠55 := by
    intro eq
    exact excluded 55 (by omega) eq
  have ne75 : r%96≠75 := by
    intro eq
    exact excluded 75 (by omega) eq
  have ne87 : r%96≠87 := by
    intro eq
    exact excluded 87 (by omega) eq
  omega

/-- Six refinements of the mod-96 survivors uniformly descend after
eleven steps on their entire mod-384 residue classes. -/
private theorem least_uncovered_no_residue_384 (s : ℕ)
    (hs : s=7 ∨ s=15 ∨ s=135 ∨ s=187 ∨ s=271 ∨ s=315) (u : ℕ) :
    citer 11 (384*u+s)<384*u+s := by
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · have h : affineDescentCheck 384 7 11 0 384 7=some 11 := by decide +kernel
    exact affineDescentCheck_sound 384 7 11 0 384 7 11 h (by intro t; rfl) u
  · have h : affineDescentCheck 384 15 11 0 384 15=some 11 := by decide +kernel
    exact affineDescentCheck_sound 384 15 11 0 384 15 11 h (by intro t; rfl) u
  · have h : affineDescentCheck 384 135 11 0 384 135=some 11 := by decide +kernel
    exact affineDescentCheck_sound 384 135 11 0 384 135 11 h (by intro t; rfl) u
  · have h : affineDescentCheck 384 187 11 0 384 187=some 11 := by decide +kernel
    exact affineDescentCheck_sound 384 187 11 0 384 187 11 h (by intro t; rfl) u
  · have h : affineDescentCheck 384 271 11 0 384 271=some 11 := by decide +kernel
    exact affineDescentCheck_sound 384 271 11 0 384 271 11 h (by intro t; rfl) u
  · have h : affineDescentCheck 384 315 11 0 384 315=some 11 := by decide +kernel
    exact affineDescentCheck_sound 384 315 11 0 384 315 11 h (by intro t; rfl) u

/-- Combining the mod-96 and mod-144 restrictions with oddness
leaves twenty residues modulo 288. -/
theorem circleOddSeat_least_uncovered_mod288 {r : ℕ} (odd : r%2=1)
    (none : ¬∃ N, circleOddSeatStayCheck N r=true)
    (lower : ∀ s<r, s%2=1 → ∃ N, circleOddSeatStayCheck N s=true) :
    r%288=7 ∨ r%288=15 ∨ r%288=27 ∨ r%288=39 ∨ r%288=63 ∨
    r%288=79 ∨ r%288=91 ∨ r%288=111 ∨ r%288=123 ∨ r%288=127 ∨
    r%288=135 ∨ r%288=159 ∨ r%288=187 ∨ r%288=199 ∨ r%288=207 ∨
    r%288=219 ∨ r%288=223 ∨ r%288=231 ∨ r%288=255 ∨ r%288=271 := by
  have mod96 := circleOddSeat_least_uncovered_mod96 odd none lower
  have mod144 := circleOddSeat_least_uncovered_mod144 odd none lower
  omega

/-- Refining the eight possible residues modulo 96 excludes six more
whole residue classes modulo 384. -/
theorem circleOddSeat_least_uncovered_mod384_exclusions {r : ℕ}
    (odd : r%2=1)
    (none : ¬∃ N, circleOddSeatStayCheck N r=true)
    (lower : ∀ s<r, s%2=1 → ∃ N, circleOddSeatStayCheck N s=true) :
    r%384≠7 ∧ r%384≠15 ∧ r%384≠135 ∧
      r%384≠187 ∧ r%384≠271 ∧ r%384≠315 := by
  have mod96 := circleOddSeat_least_uncovered_mod96 odd none lower
  have all := circleOddSeat_least_uncovered_orbit_ge odd none lower
  have excluded (s : ℕ) (hs : s=7 ∨ s=15 ∨ s=135 ∨ s=187 ∨ s=271 ∨ s=315)
      (eq : r%384=s) : False := by
    have desc := least_uncovered_no_residue_384 s hs (r/384)
    have seedEq : 384*(r/384)+s=r := by omega
    exact (Nat.not_lt_of_ge (all 11)) (by simpa only [seedEq] using desc)
  have reduced : r%384%96=r%96 := Nat.mod_mod_of_dvd r (by norm_num)
  constructor
  · intro h; exact excluded 7 (by omega) h
  constructor
  · intro h; exact excluded 15 (by omega) h
  constructor
  · intro h; exact excluded 135 (by omega) h
  constructor
  · intro h; exact excluded 187 (by omega) h
  constructor
  · intro h; exact excluded 271 (by omega) h
  · intro h; exact excluded 315 (by omega) h

/-- Refinements modulo 768 with a certified affine descent in at most
thirteen steps; this list is generated by exact finite branch checks. -/
def leastUncoveredBadResidues768 : List ℕ :=
  [7,15,39,79,123,135,175,187,199,219,271,295,315,351,379,391,399,
    475,519,571,591,607,655,687,699,711]

theorem leastUncoveredBadResidues768_certified :
    leastUncoveredBadResidues768.all
      (fun s => (affineDescentCheck 768 s 16 0 768 s).isSome) = true := by
  decide +kernel

/-- None of the 26 uniformly descending mod-768 residue classes can
contain the least-uncovered odd starting value. -/
theorem circleOddSeat_least_uncovered_mod768_avoids {r : ℕ}
    (odd : r%2=1)
    (none : ¬∃ N, circleOddSeatStayCheck N r=true)
    (lower : ∀ s<r, s%2=1 → ∃ N, circleOddSeatStayCheck N s=true) :
    r%768 ∉ leastUncoveredBadResidues768 := by
  intro member
  have check := List.all_eq_true.mp leastUncoveredBadResidues768_certified
    (r%768) member
  cases hval : affineDescentCheck 768 (r%768) 16 0 768 (r%768) with
  | none => simp [hval] at check
  | some t =>
      have desc := affineDescentCheck_sound 768 (r%768) 16 0 768 (r%768) t hval
        (by intro u; rfl) (r/768)
      have all := circleOddSeat_least_uncovered_orbit_ge odd none lower
      have seedEq : 768*(r/768)+r%768=r := by omega
      exact (Nat.not_lt_of_ge (all t)) (by simpa only [seedEq] using desc)
/-- A second sparse batch of uniformly descending refinements, now
modulo 3072. -/
def leastUncoveredBadResidues3072 : List ℕ :=
  [367,423,507,583,735,975,999,1311,1371,1447,1531,1599,
    1759,1839,1947,1999,2023,2335,2395,2415,2623,2631,2863,2971]

theorem leastUncoveredBadResidues3072_certified :
    leastUncoveredBadResidues3072.all
      (fun s => (affineDescentCheck 3072 s 20 0 3072 s).isSome) = true := by
  decide +kernel

/-- Twenty-four mod-3072 residue classes are incompatible with a
least-uncovered odd start: each has a certified uniform descent. -/
theorem circleOddSeat_least_uncovered_mod3072_avoids {r : ℕ}
    (odd : r%2=1)
    (none : ¬∃ N, circleOddSeatStayCheck N r=true)
    (lower : ∀ s<r, s%2=1 → ∃ N, circleOddSeatStayCheck N s=true) :
    r%3072 ∉ leastUncoveredBadResidues3072 := by
  intro member
  have check := List.all_eq_true.mp leastUncoveredBadResidues3072_certified
    (r%3072) member
  cases hval : affineDescentCheck 3072 (r%3072) 20 0 3072 (r%3072) with
  | none => simp [hval] at check
  | some t =>
      have desc := affineDescentCheck_sound 3072 (r%3072) 20 0 3072 (r%3072) t hval
        (by intro u; rfl) (r/3072)
      have all := circleOddSeat_least_uncovered_orbit_ge odd none lower
      have seedEq : 3072*(r/3072)+r%3072=r := by omega
      exact (Nat.not_lt_of_ge (all t)) (by simpa only [seedEq] using desc)

/-- Sixty mod-12288 refinements of the surviving mod-3072 classes
share the exact affine endpoint 6561*u+s' after nineteen steps. -/
def leastUncoveredBadResidues12288 : List ℕ :=
  [231,463,615,879,1087,1231,1435,1647,1855,2031,2203,2239,2587,2907,
    3295,3559,3675,4063,4327,4479,4711,4975,5031,5115,5743,5799,5883,
    5919,6127,6447,6687,7003,7071,7215,7239,7771,8007,8575,8655,9127,
    9211,9279,9423,9627,9895,9979,10015,10047,10395,10431,10543,10779,
    10783,11167,11311,11335,11487,11751,12103,12255]

theorem leastUncoveredBadResidues12288_certified :
    leastUncoveredBadResidues12288.all
      (fun s => (affineDescentCheck 12288 s 20 0 12288 s).isSome) = true := by
  decide +kernel

/-- Each listed residue is incompatible with being the least odd seed
without any finite covering circle. -/
theorem circleOddSeat_least_uncovered_mod12288_avoids {r : ℕ}
    (odd : r%2=1)
    (none : ¬∃ N, circleOddSeatStayCheck N r=true)
    (lower : ∀ s<r, s%2=1 → ∃ N, circleOddSeatStayCheck N s=true) :
    r%12288 ∉ leastUncoveredBadResidues12288 := by
  intro member
  have check := List.all_eq_true.mp leastUncoveredBadResidues12288_certified
    (r%12288) member
  cases hval : affineDescentCheck 12288 (r%12288) 20 0 12288 (r%12288) with
  | none => simp [hval] at check
  | some t =>
      have desc := affineDescentCheck_sound 12288 (r%12288) 20 0 12288 (r%12288) t hval
        (by intro u; rfl) (r/12288)
      have all := circleOddSeat_least_uncovered_orbit_ge odd none lower
      have seedEq : 12288*(r/12288)+r%12288=r := by omega
      exact (Nat.not_lt_of_ge (all t)) (by simpa only [seedEq] using desc)

/-- Uniformly descending mod-24576 refinements of the preceding
survivor classes; every listed branch exits at exactly step 21. -/
def leastUncoveredBadResidues24576 : List ℕ :=
  [207,255,303,543,679,799,1071,1135,1191,1215,1327,1563,1567,1983,2079,2095,
    2271,2331,2431,2607,3039,3067,3135,3483,3687,3835,3903,3967,4159,4251,4455,
    4507,4927,5023,5103,5191,5275,5371,5439,5607,5787,5871,5959,5979,6375,6559,
    6607,6631,6747,7023,7375,7399,7495,7791,7911,8047,8103,8383,8731,8815,8871,
    8911,8991,9327,9439,9519,9759,9919,10207,10267,10287,10623,10855,11259,11647,
    11743,12027,12159,12271,12283,12351,12391,12415,12699,13051,13119,13147,13215,
    13383,13467,13563,13807,13915,14151,14239,14407,14751,14799,14823,15007,15175,
    15271,15451,15567,15591,15687,15823,16039,16159,16239,16575,16591,16639,16687,
    16923,16927,17007,17103,17455,17575,17599,17631,17947,18111,18367,18399,18459,
    18463,18655,18715,18991,19047,19423,19519,19839,19867,19935,20071,20287,20463,
    20475,20583,20607,20635,20839,21243,21339,21487,21823,21991,21999,22107,22171,
    22255,22363,22431,22599,22759,23131,23199,23367,23407,23463,23643,24015,24175,
    24231,24295,24351,24487]

theorem leastUncoveredBadResidues24576_certified :
    leastUncoveredBadResidues24576.all
      (fun s => (affineDescentCheck 24576 s 22 0 24576 s).isSome) = true := by
  decide +kernel

/-- Listed mod-24576 residue classes cannot contain a least odd seed
without a finite covering circle. -/
theorem circleOddSeat_least_uncovered_mod24576_avoids {r : ℕ}
    (odd : r%2=1)
    (none : ¬∃ N, circleOddSeatStayCheck N r=true)
    (lower : ∀ s<r, s%2=1 → ∃ N, circleOddSeatStayCheck N s=true) :
    r%24576 ∉ leastUncoveredBadResidues24576 := by
  intro member
  have check := List.all_eq_true.mp leastUncoveredBadResidues24576_certified
    (r%24576) member
  cases hval : affineDescentCheck 24576 (r%24576) 22 0 24576 (r%24576) with
  | none => simp [hval] at check
  | some t =>
      have desc := affineDescentCheck_sound 24576 (r%24576) 22 0 24576 (r%24576) t hval
        (by intro u; rfl) (r/24576)
      have all := circleOddSeat_least_uncovered_orbit_ge odd none lower
      have seedEq : 24576*(r/24576)+r%24576=r := by omega
      exact (Nat.not_lt_of_ge (all t)) (by simpa only [seedEq] using desc)

/-- Uniformly descending refinements modulo 98304 of the earlier
survivor set; all listed affine branches first descend at step 24. -/
def leastUncoveredBadResidues98304 : List ℕ :=
  [127,411,415,831,1095,1275,1903,2119,2299,2719,2727,2767,2799,2847,2983,3163,
    3303,4287,5311,5599,5631,6175,6255,6759,6783,6907,7783,8187,8347,8431,9051,
    9087,9375,9679,9711,10075,10735,10863,11079,11119,11679,11943,11967,12063,
    12511,12543,12571,12967,13087,13567,13695,13851,14031,14271,14439,14895,
    15295,15343,15919,16027,16123,16287,16743,16863,17727,17767,18639,18751,
    18895,19035,19623,20079,20199,20527,21103,21223,21471,21727,21807,22047,
    22207,22911,22939,23359,23803,23835,23935,24303,24559,24639,24679,25503,
    25831,26527,26535,27111,27291,27759,27855,27975,28879,28999,29467,29743,
    29863,30591,30687,30715,30747,31711,31771,31899,32155,32239,32575,32895,
    33183,33607,33919,34543,34671,34887,35047,35067,35071,35487,35535,35751,
    35931,36379,36511,36775,36799,36955,37423,37999,38079,38367,38943,39271,
    39675,39931,39967,40255,40551,40831,41115,41199,41563,42139,42447,42727,
    42823,42843,43423,43503,43887,44335,44575,44911,45279,45339,45595,45735,
    45775,45855,46335,47167,48063,48111,48607,48687,48795,48891,49639,49915,
    50503,50535,50779,51519,51663,51967,52687,53275,53295,53551,53695,53791,
    53871,53991,54495,54975,55423,55519,55579,55707,55999,56127,56167,56383,
    56571,56703,57327,57415,57447,58015,58351,58459,58471,58599,58855,59035,
    59295,60607,61471,61647,61767,62235,62511,62631,63079,63483,63535,63655,
    64479,64539,64923,65007,65343,65371,65947,66367,66375,66631,66687,66811,
    67311,67815,67839,68263,68335,68383,68839,69147,69279,69543,69567,69723,
    69823,70191,70767,71167,71791,72039,72295,72319,72699,72735,73023,73599,
    73723,74331,74587,74623,74907,74911,75247,75495,75591,76191,76399,76615,
    77103,77215,77343,77479,77503,77599,77679,78079,78363,78543,79231,79387,
    79567,79807,79935,79975,80431,81375,81823,82279,82399,82407,82683,83263,
    83271,83547,84175,84571,84735,85159,85455,85615,85735,86043,86319,86463,
    86559,87007,87343,87583,88191,88287,88347,88447,88767,88935,89151,89371,
    89839,90175,90183,90783,91039,91119,91227,91239,91623,91803,92071,92647,
    92827,93295,93375,93391,93511,94239,95847,96127,96223,96283,96303,96423,
    97435,98139]

/-- Base residues modulo 2^15 whose 24-step affine branch descends;
their lifts share the same parity prefix. -/
def leastUncoveredBadResidues32768 : List ℕ :=
  [127,411,415,831,839,1095,1151,1275,1775,1903,2119,2279,2299,2303,
    2719,2727,2767,2799,2847,2983,3163,3303,3611,3743,4007,4031,4187,
    4287,4655,5231,5311,5599,5631,6175,6255,6503,6759,6783,6907,7163,
    7199,7487,7783,8063,8187,8347,8431,8795,9051,9087,9371,9375,9679,
    9711,9959,10055,10075,10655,10735,10863,11079,11119,11567,11679,
    11807,11943,11967,12063,12143,12511,12543,12571,12827,12967,13007,
    13087,13567,13695,13851,14031,14271,14399,14439,14895,15295,15343,
    15839,15919,16027,16123,16287,16743,16863,16871,17147,17727,17735,
    17767,18011,18639,18751,18895,19035,19199,19623,19919,20079,20199,
    20507,20527,20783,20927,21023,21103,21223,21471,21727,21807,22047,
    22207,22655,22751,22811,22911,22939,23231,23359,23399,23615,23803,
    23835,23935,24303,24559,24639,24647,24679,25247,25503,25583,25691,
    25703,25831,26087,26267,26527,26535,27111,27291,27759,27839,27855,
    27975,28703,28879,28999,29467,29743,29863,30311,30591,30687,30715,
    30747,30767,30887,31711,31771,31899,32155,32239,32575,32603]

theorem leastUncoveredBadResidues32768_certified :
    leastUncoveredBadResidues32768.all
      (fun s => (affineDescentCheck 32768 s 25 0 32768 s).isSome) = true := by
  decide +kernel

/-- A minimum odd seed without a covering circle cannot lie in any
of these base residue classes modulo 2^15. -/
theorem circleOddSeat_least_uncovered_mod32768_avoids {r : ℕ}
    (odd : r%2=1)
    (none : ¬∃ N, circleOddSeatStayCheck N r=true)
    (lower : ∀ s<r, s%2=1 → ∃ N, circleOddSeatStayCheck N s=true) :
    r%32768 ∉ leastUncoveredBadResidues32768 := by
  intro member
  have check := List.all_eq_true.mp leastUncoveredBadResidues32768_certified
    (r%32768) member
  cases hval : affineDescentCheck 32768 (r%32768) 25 0 32768 (r%32768) with
  | none => simp [hval] at check
  | some t =>
      have desc := affineDescentCheck_sound 32768 (r%32768) 25 0 32768 (r%32768) t hval
        (by intro u; rfl) (r/32768)
      have all := circleOddSeat_least_uncovered_orbit_ge odd none lower
      have seedEq : 32768*(r/32768)+r%32768=r := by omega
      exact (Nat.not_lt_of_ge (all t)) (by simpa only [seedEq] using desc)

/-- The previous 346 classes modulo 98304 are lifts of the certified
base classes; projection makes the stronger base-modulus exclusion apply. -/
theorem leastUncoveredBadResidues98304_projected :
    leastUncoveredBadResidues98304.all
      (fun s => s%32768 ∈ leastUncoveredBadResidues32768) = true := by
  decide +kernel

theorem circleOddSeat_least_uncovered_mod98304_avoids {r : ℕ}
    (odd : r%2=1)
    (none : ¬∃ N, circleOddSeatStayCheck N r=true)
    (lower : ∀ s<r, s%2=1 → ∃ N, circleOddSeatStayCheck N s=true) :
    r%98304 ∉ leastUncoveredBadResidues98304 := by
  intro member
  have baseMember := List.all_eq_true.mp leastUncoveredBadResidues98304_projected
    (r%98304) member
  have modEq : (r%98304)%32768=r%32768 := Nat.mod_mod_of_dvd r (by norm_num)
  exact circleOddSeat_least_uncovered_mod32768_avoids odd none lower
    (of_decide_eq_true (by simpa only [modEq] using baseMember))


/-- Mod-65536 base classes discovered from the 196608 lift search;
each has a certified uniform descent at standard step 26. -/
def leastUncoveredBadResidues65536 : List ℕ :=
  [    359,479,559,603,767,859,1179,1183,1351,1519,1535,1627,
    2367,2407,2495,2671,2687,2791,2887,2927,3103,3239,3487,3535,
    3695,3815,4319,4335,4379,4635,4775,4799,4815,4895,4991,5087,
    5343,5375,5423,5583,5663,5823,5863,6207,6247,6555,6639,6703,
    6975,7015,7103,7231,7451,7471,7551,7711,7835,7871,7931,8095,
    8263,8551,8671,8863,9119,9199,9319,9543,9599,9819,9935,10151,
    10559,10727,10907,11035,11247,11431,11727,11823,11887,12007,12319,12495,
    12615,12775,12799,13279,13339,13535,13615,13671,13855,13927,13951,14015,
    14207,14303,14363,14383,14503,14543,14747,15103,15167,15207,15423,15487,
    15515,15599,15643,15743,15771,15855,16191,16411,16431,16455,16511,16635,
    16831,17055,17127,17135,17223,17311,17391,17479,17511,17659,18159,18343,
    18523,18559,18919,19099,19111,19135,19151,19231,19367,19547,19687,19707,
    20127,20207,20511,20591,20687,20807,21039,21595,21615,21695,21735,22015,
    22119,22399,22495,22555,22575,22695,22887,23143,23167,23583,23663,23707,
    23711,23743,23963,24047,24383,24571,24703,24731,24815,25371,25415,25471,
    25599,25671,25851,26015,26063,26343,26351,26367,26439,26459,26619,27039,
    27119,27303,27343,27423,27559,27675,27739,27879,27903,27951,28095,28191,
    28319,28327,28351,28447,28507,28527,28927,29087,29231,29631,29807,29823,
    29887,30079,30207,30235,30415,30575,30655,30971,30975,31079,31199,31335,
    31359,31471,31727,31775,32223,32283,32303,32703,32763,32859,32923,33007,
    33087,33255,33531,33663,34111,34151,34255,34271,34535,34631,34651,34927,
    35023,35231,35279,35311,35419,35579,35583,36143,36159,36383,36519,36543,
    36635,36639,36719,36891,36911,37119,37167,37311,37407,37467,37487,37607,
    37735,38047,38171,38271,38427,38607,38847,39039,39135,39195,39295,39535,
    39615,39919,40039,40187,40351,40415,40495,40687,40943,41023,41063,41183,
    41243,41447,41627,41723,42075,42215,42239,42303,42343,42471,42651,42911,
    43071,43111,43215,43335,43471,43611,43775,43967,44143,44223,44239,44359,
    44699,44959,45083,45103,45223,45359,45503,45535,45599,45679,45799,45851,
    46127,46247,46407,47099,47231,47327,47387,47423,47487,47807,48095,48155,
    48295,48379,48879,48987,49135,49215,49255,49311,49563,49567,49983,50143,
    50267,50303,50407,50663,50843,50847,51055,51103,51271,51431,51451,51455,
    51611,51871,51951,52031,52071,52335,52415,52431,52507,52551,52735,52763,
    53159,53183,53319,53339,53439,53887,53919,54043,54303,54319,54375,54439,
    54751,55207,55291,55327,55407,55535,55963,56059,56191,56287,56315,56347,
    56639,56935,57179,57215,57375,57671,57755,57759,57839,57947,58175,58203,
    58495,58523,58527,58863,58983,59247,59263,59463,59559,59623,59643,59647,
    60015,60063,60143,60231,60271,60571,60831,60911,60955,61135,61351,61375,
    61531,61631,61663,61723,61979,62119,62159,62239,62279,62719,62943,63023,
    63335,63519,63551,63591,63599,64047,64167,64207,64251,64287,64447,64507,
    64831,64871,65127,65179,65183,65275,65407,65439]

theorem leastUncoveredBadResidues65536_certified :
    leastUncoveredBadResidues65536.all
      (fun s => (affineDescentCheck 65536 s 27 0 65536 s).isSome) = true := by
  decide +kernel

/-- A least odd seed without finite circle coverage avoids these
mod-65536 base residue classes. -/
theorem circleOddSeat_least_uncovered_mod65536_avoids {r : ℕ}
    (odd : r%2=1)
    (none : ¬∃ N, circleOddSeatStayCheck N r=true)
    (lower : ∀ s<r, s%2=1 → ∃ N, circleOddSeatStayCheck N s=true) :
    r%65536 ∉ leastUncoveredBadResidues65536 := by
  intro member
  have check := List.all_eq_true.mp leastUncoveredBadResidues65536_certified
    (r%65536) member
  cases hval : affineDescentCheck 65536 (r%65536) 27 0 65536 (r%65536) with
  | none => simp [hval] at check
  | some t =>
      have desc := affineDescentCheck_sound 65536 (r%65536) 27 0 65536 (r%65536) t hval
        (by intro u; rfl) (r/65536)
      have all := circleOddSeat_least_uncovered_orbit_ge odd none lower
      have seedEq : 65536*(r/65536)+r%65536=r := by omega
      exact (Nat.not_lt_of_ge (all t)) (by simpa only [seedEq] using desc)

/-- Mod-262144 base classes obtained from exact affine descent
on the filtered mod-786432 lifts; all descend at step 29. -/
def leastUncoveredBadResidues262144 : List ℕ :=
  [    511,1023,1691,1791,1883,2043,2159,2459,2651,2811,3183,3263,
    3327,3375,3583,3615,3775,4143,4543,5167,5287,5839,5999,6055,
    6079,6139,6367,6399,6527,6767,6847,7419,8519,8603,8955,9471,
    9883,10095,10399,10447,10495,10567,11007,11375,11423,11455,12059,12199,
    12479,12591,12831,12911,13031,13127,13359,13471,13479,13595,13639,13727,
    14331,15355,15775,16031,16543,16667,16795,17567,17639,18079,18287,18687,
    19271,19311,19663,19739,19783,19871,20383,20391,20551,20671,20719,20763,
    20799,21151,21275,22767,22847,23023,23547,23579,24423,24479,24991,25071,
    25447,25759,26695,26855,26943,27295,27375,27455,27463,27495,27503,27631,
    27751,28063,28143,28187,28955,29311,29799,30055,30335,30567,31551,31591,
    31615,31871,32063,32103,32671,33695,33775,33895,34287,34407,34687,34907,
    34943,35135,35175,35455,37403,37759,37979,38447,38503,38783,38975,39015,
    39743,39783,40767,41087,41319,41439,41519,41887,41967,42015,42087,42367,
    43455,44063,44123,44479,44591,44891,45615,45759,46015,46047,46695,46975,
    47355,47719,48159,48191,48431,48511,48671,48831,48847,48959,49087,49199,
    49279,49403,49599,50895,51035,51311,51867,51903,51963,52223,52315,52475,
    52527,52767,52927,52991,53279,53359,53759,53807,54015,54991,55231,55263,
    55343,55463,55503,55911,55919,56039,56063,56351,56431,56475,56511,58087,
    58107,58367,58619,58623,59135,59227,59387,59599,59719,60071,60111,60159,
    60191,60671,60719,60959,61119,61743,61983,62063,62183,62575,62655,62695,
    62791,62975,63183,63259,63343,63423,63743,64283,64671,65531,65691,65695,
    66299,66331,66587,66791,66975,67023,67231,67303,67791,68351,68635,68815,
    68847,68891,68935,69287,69403,69407,69487,69703,69887,69935,70047,70175,
    70255,70303,70375,70383,70427,70815,70939,71919,72431,72731,73119,73243,
    74011,74047,74143,74215,74223,74983,75847,76007,76239,76447,76527,77007,
    77119,77127,77295,77339,77727,77851,78619,78695,79719,80155,80191,80923,
    80999,81215,81255,81647,82335,83431,83439,83871,84031,84039,84071,84199,
    84327,84447,84607,84639,84719,84799,84839,85531,86495,86555,86655,86911,
    87143,88127,88167,88959,89407,90471,90591,90943,91103,91263,91519,91631,
    91751,92031,93743,94299,94747,94875,95199,95263,95711,95791,96319,96359,
    96923,97343,97663,97895,98175,98335,98351,98471,98555,98663,98751,98783,
    98863,98907,100519,100799,101019,101055,101407,101531,101627,102095,102431,102511,
    102623,103103,103391,104415,104447,104495,104615,104959,105007,105127,105167,105247,
    105407,105535,105583,105627,105663,105775,105855,105983,106015,106139,106175,107263,
    107519,107771,108031,108123,108239,108287,108539,109211,109223,109263,109287,109343,
    109735,109823,110623,111103,111727,111807,111839,111919,112079,112127,112159,112319,
    112359,112495,112607,112687,112807,112847,112895,113051,113407,113819,114683,114843,
    115431,115963,116175,116455,116647,117415,117455,117531,117535,118439,118555,118559,
    118639,118991,119039,119111,119271,119835,119919,119967,119999,120039,120091,120319,
    122015,122095,122267,122271,122875,122907,123035,123163,123367,123631,123675,123719,
    124319,124367,124647,125391,125863,125979,126183,126623,126631,126703,126751,126831,
    126879,127003,127231,127391,129307,129343,129775,130587,130799,131311,131391,131559,
    132583,132735,132935,133023,133535,133583,133615,133951,133991,134271,134463,135195,
    135807,136039,136295,136319,136731,137307,137499,137695,138111,138223,138343,138991,
    139355,140095,140415,140607,140647,140767,140775,140903,141183,141215,141375,141415,
    143451,143839,143963,144863,144943,145535,146879,147047,147327,147439,147519,147559,
    147679,148015,148059,148123,148287,148415,148447,148571,148607,149951,150463,150559,
    151195,151643,151719,151775,152255,152607,153055,154159,154267,154559,154591,154791,
    154927,155167,155239,155291,155327,155483,155519,155679,156251,157275,157391,157863,
    157947,158107,158875,158887,159231,159439,159679,159967,160255,160991,161071,161311,
    161471,161703,161823,161903,161999,162119,162203,162351,162471,162511,162555,162559,
    162591,162751,163483,164167,164583,164607,164699,165019,165375,165467,165799,166511,
    166631,167079,168095,168143,168263,168615,168655,168735,168775,169183,169191,169215,
    169263,169423,169503,169631,169663,169703,170395,171167,171419,171679,171771,172827,
    172871,173295,173383,173471,173991,174319,174875,175015,175131,175335,175567,175727,
    175775,175847,176335,176367,176455,176543,176615,176623,177179,178671,178927,179439,
    179483,179611,179739,180251,180295,180463,180543,180895,180975,181063,182087,182119,
    182687,182759,182767,183207,183279,183527,183615,183655,183967,184047,185191,185703,
    185883,185983,186395,187375,187495,187519,187887,188655,189511,189759,189799,190191,
    190279,190527,190555,190567,190591,190879,190959,192991,193627,193663,194075,194687,
    194919,195039,195199,195567,196591,196671,196699,196711,197503,197599,197723,197951,
    197991,198111,200127,200539,200955,201307,201663,201759,202111,202879,203003,203419,
    203743,204255,204335,204635,204735,204783,204831,204863,204903,204911,205023,205467,
    205915,206959,207015,207099,207451,207611,207807,208027,208539,208591,208831,208943,
    209063,209343,209919,210687,210975,211055,211167,211327,211567,211623,211647,211663,
    211707,211743,211935,212135,212219,212223,212827,213759,213851,214171,214271,214527,
    214683,215291,215367,215451,215663,215783,216175,216255,216575,217023,217767,217807,
    217887,218159,218279,218367,218439,218575,218855,219047,219131,219167,219247,219899,
    220923,220955,221343,221511,221595,222043,222363,222491,222535,222879,223087,223487,
    223855,224027,224539,224719,224879,224999,225191,225351,225471,225767,225951,225959,
    225999,226079,226119,226331,226559,227567,228347,228591,228635,229023,229115,229403,
    229447,229871,230047,230127,230559,230727,231911,232263,232303,232863,232911,232943,
    233071,233191,233199,233711,233755,235367,235547,236015,236827,236903,237039,237183,
    237471,237639,238207,238239,238663,239343,239935,239975,240103,240255,240511,240623,
    242559,242815,243047,243327,243739,244071,244191,244351,244543,244583,244863,245231,
    245851,246655,246687,246767,246855,246887,247167,247263,247343,247535,247899,247935,
    249391,250459,250971,251263,251327,251495,251775,252263,252351,252543,253407,253487,
    253759,253999,254079,254175,254203,254399,254619,254655,254847,256603,256703,256959,
    257115,257275,257471,257691,257883,258095,258159,258215,258495,258607,259007,259455,
    260319,260347,260479,260711,260799,261151,261231,261287,261311,261371,261599,261679,
    262079]

theorem leastUncoveredBadResidues262144_certified :
    leastUncoveredBadResidues262144.all
      (fun s => (affineDescentCheck 262144 s 31 0 262144 s).isSome) = true := by
  decide +kernel

/-- A least odd seed without finite circle coverage avoids these
mod-262144 base residue classes. -/
theorem circleOddSeat_least_uncovered_mod262144_avoids {r : ℕ}
    (odd : r%2=1)
    (none : ¬∃ N, circleOddSeatStayCheck N r=true)
    (lower : ∀ s<r, s%2=1 → ∃ N, circleOddSeatStayCheck N s=true) :
    r%262144 ∉ leastUncoveredBadResidues262144 := by
  intro member
  have check := List.all_eq_true.mp leastUncoveredBadResidues262144_certified
    (r%262144) member
  cases hval : affineDescentCheck 262144 (r%262144) 31 0 262144 (r%262144) with
  | none => simp [hval] at check
  | some t =>
      have desc := affineDescentCheck_sound 262144 (r%262144) 31 0 262144 (r%262144) t hval
        (by intro u; rfl) (r/262144)
      have all := circleOddSeat_least_uncovered_orbit_ge odd none lower
      have seedEq : 262144*(r/262144)+r%262144=r := by omega
      exact (Nat.not_lt_of_ge (all t)) (by simpa only [seedEq] using desc)

set_option maxRecDepth 100000 in
/-- Mod-1048576 base classes from filtered mod-3145728
branches; all uniformly descend at step 32. -/
def leastUncoveredBadResidues1048576 : List ℕ :=
  [
    239,487,763,1127,1255,1439,1511,2139,2175,2255,2511,2879,3199,3279,3871,4167,4351,4511,
    5211,5223,5247,5679,6235,7271,7583,7615,7707,7999,8039,8283,8319,8607,8751,9023,9063,9343,
    9447,9703,10311,10343,10471,10687,11111,11355,11471,11711,11803,12379,12847,13159,13871,14183,14463,14587,
    15231,15807,16079,16487,16799,16943,17215,17375,17499,17535,18127,18303,18503,18663,18879,19303,19995,20223,
    20571,21019,21247,21375,22223,23087,23271,23295,23423,23519,25319,25631,26319,26495,26875,27035,27391,27679,
    28367,29211,29415,29727,31131,31279,31439,31487,32047,32639,32799,32935,33511,33535,33819,34983,35327,35559,
    35867,35871,35995,36895,37359,37375,37583,38631,39079,39323,39423,39963,40091,40127,40239,40347,40447,41455,
    42495,43003,44059,44199,44391,44527,44775,45087,45551,45567,46107,46271,46383,46543,46591,46875,47271,47599,
    47899,48283,48487,48539,49147,49179,49307,49947,50639,50671,51263,51559,51695,51995,52463,52583,53019,53575,
    53735,54463,54631,54783,55323,55359,56559,56815,57339,57499,57703,57831,58139,58727,58751,58831,59455,59855,
    59887,61087,62107,63847,64155,64575,64615,64895,65599,65647,65775,66023,66919,67047,67687,68047,68251,68287,
    68415,68735,69631,69743,70655,70759,70783,71039,71679,71771,72347,72359,72807,72815,73791,73819,73839,73951,
    74395,74559,74719,74751,74879,75239,75879,75887,76455,77467,77915,78847,78959,79407,79983,79999,80095,80255,
    80551,80575,81343,82023,82479,82751,82911,83035,83071,83227,83611,84415,85103,85671,85711,86107,86695,87199,
    87323,88175,88623,88783,89055,90271,90395,90863,90879,91419,91855,92411,92571,92903,93467,93903,93935,94887,
    95047,95975,96539,96575,96667,96815,96975,97023,97563,97919,98031,98943,99047,99055,99071,99487,99967,101095,
    101191,102127,102683,103039,103119,103451,104167,104859,104927,105755,105883,106111,106523,107135,107999,108135,108271,108863,
    109183,109595,110311,111087,111195,111643,112095,112255,113119,113135,113279,114075,114279,114715,115291,115647,116191,116463,
    117231,117695,118119,119387,120167,120423,120859,121471,121791,122335,122351,122927,124263,124507,124991,125423,125531,125887,
    127023,127935,128935,129231,129383,129639,130527,131007,131135,131295,131739,132455,133031,133723,133883,134399,134811,135215,
    135375,136239,136423,136575,136607,137127,137151,137471,137883,139327,139375,139487,139931,140027,140543,140703,141423,141519,
    141567,142247,142567,143003,143271,143775,144383,144431,144799,145519,145631,145791,146087,146111,146847,146971,147303,148327,
    148711,149147,149351,149759,149919,150511,150639,150735,150943,151463,151623,151711,152231,152391,152423,153115,153711,154607,
    155495,155807,156063,156519,156955,157767,157927,158567,158703,159003,159135,159259,160423,160583,161639,162663,162687,163099,
    163823,164591,164847,164895,165023,165759,166727,167551,167663,167771,168219,168475,168831,168991,169599,169855,170855,171291,
    171647,171867,172063,172671,173039,173087,173807,174247,174399,174719,175135,175259,175963,177791,178047,178207,178655,178799,
    178815,179231,179503,181083,181403,181727,181759,181999,182107,182599,182895,183599,184351,184831,184923,185279,185671,185807,
    185959,186139,186535,186991,187007,187163,187423,187547,187583,187871,188187,188351,188463,189767,190111,190299,190459,190791,
    191067,191227,191259,191423,191727,191791,191951,192111,192559,192815,192999,193135,193183,193471,193727,193863,194047,194331,
    194799,195175,195355,195823,195839,196063,196543,196603,196763,197279,197403,197887,198095,198303,199143,199259,199419,199919,
    199935,200007,200475,200751,201007,201327,201375,201499,201775,202663,202687,202991,203007,205287,205563,206079,207055,207103,
    207311,207519,208199,208807,208967,209691,209967,210047,210335,212071,212383,213083,214247,214503,214575,215143,215295,215711,
    215871,216271,216479,216623,216935,216999,217159,218215,218559,218983,219239,219583,220719,221031,221435,221599,221631,222015,
    222055,222175,222335,223303,223463,224103,224127,224239,224507,224671,224795,224815,225371,225727,226175,226271,226863,227175,
    227431,228199,228223,228603,229627,229823,229935,230383,231167,231295,231835,231871,232699,233167,234011,234367,234463,235375,
    235391,235487,236079,236239,236391,237979,238335,238575,238623,238843,239311,239359,239471,240335,240359,240671,241499,243431,
    243567,243583,243679,244123,244479,244767,244927,245039,246271,246503,247035,247527,247643,247803,248527,248687,249135,249711,
    249759,249887,250367,250907,252071,252399,252527,252959,253083,253119,253339,253855,253979,255719,255771,255835,255995,256327,
    257051,257327,257819,257903,257951,258075,258351,258671,259263,259399,259431,259583,259867,260891,262139,262299,262939,263071,
    263631,263839,264095,264687,265455,265543,266011,266267,266543,266863,266911,267035,268527,270823,271719,272287,272447,272847,
    273055,273215,273511,273735,275135,275227,275559,277607,278047,278207,278591,278751,279195,280039,280679,280687,281247,281407,
    281599,282143,282267,282303,282847,283327,283751,284207,284775,285339,286239,286363,286399,287279,287551,287711,287871,289215,
    290351,290907,290975,291039,291359,291807,292063,292383,292399,292543,292967,292975,293543,294047,294555,294607,295071,295163,
    295359,295471,296655,297407,298235,298267,298703,298751,299167,299687,299759,299775,299847,299999,300255,300575,300735,301023,
    301615,301775,301799,301807,301823,302239,303423,303847,303871,303943,304379,304847,304895,305871,305895,305903,306495,308967,
    309103,309215,309659,309999,310015,310555,310591,311615,312039,312047,312135,312347,312571,313063,313159,313823,313983,314063,
    314395,314687,315119,315247,315871,316443,317055,318875,319515,319967,320831,321255,321263,321351,322587,323439,323487,323611,
    324063,326111,326271,327727,329023,329183,329631,329791,330223,331803,332379,332735,333871,334623,335103,335327,335807,337255,
    337823,337983,338523,338683,338719,338879,339199,339903,340015,340635,342271,342683,342779,342815,343295,344127,344287,344731,
    345343,347803,347935,348095,348383,348415,348863,348959,349231,349439,350119,350207,350875,350887,350971,351647,351775,351899,
    351935,351995,354559,356263,356423,356575,357151,357599,357631,357919,358079,358511,359079,360091,360187,360519,363367,363391,
    363935,364703,365223,365383,365791,366111,366271,366439,367487,367775,368711,369391,369479,369735,370559,371583,371695,372463,
    373631,375535,375655,376091,376703,377151,377583,377671,377727,377839,377927,378495,378695,379935,380223,380655,381095,382591,
    382847,383455,384167,384303,385535,385919,386367,386527,386799,386887,388263,388607,388955,389287,389599,389631,389723,390447,
    391495,391647,391807,392223,392359,392383,393543,393727,394175,394559,394719,395099,395259,396223,396479,396591,396799,397639,
    397915,398271,398503,399007,399355,399983,400863,401055,401343,401735,402203,402671,403695,403783,404059,404219,404415,404671,
    405151,405275,405439,405551,405695,405743,405807,406127,406695,406855,407463,407547,408315,408351,408571,408831,409247,409839,
    410879,411295,412775,412999,413631,413887,413935,414367,414491,414495,414767,414975,415655,415983,416507,416763,416871,416895,
    417531,419931,419943,419967,420095,420511,420671,420967,421799,421959,422687,423003,423015,423167,424063,424767,425087,425723,
    426055,426087,426975,427099,427111,427879,428123,428159,429039,429471,429503,430331,431195,431663,431975,432231,432379,432959,
    433119,433871,433983,434247,434303,434735,435271,435303,436475,436671,437119,437231,437339,437695,437807,437967,438015,438831,
    439039,439167,439263,440063,440571,441039,441063,441191,442063,442175,442495,442619,442815,443135,443263,443375,443463,444111,
    445159,445531,445691,446207,446299,447023,447183,447231,448207,448231,448383,448479,449255,449279,451303,451455,451611,451835,
    452351,453327,453375,454375,454491,454823,455399,455707,456399,456559,457327,457759,457895,457919,458779,459247,459263,459803,
    460519,460635,460795,461127,461567,461851,462015,462127,462319,462335,462703,463591,464039,464199,464891,464923,465519,465947,
    466279,466415,466715,467271,467439,468639,469319,469351,470207,470511,470811,470943,471067,471231,471343,471663,471711,472231,
    472391,473083,473327,473447,474107,474139,474471,474783,476543,476655,476831,477087,477247,477543,478535,479423,479471,479899,
    479903,480027,480639,481343,481519,482299,483551,483687,483995,484031,484735,484847,486047,486079,486207,486503,487067,487535,
    488091,488551,489471,489535,489695,489855,490139,490175,490303,490559,490607,490623,490879,491879,492543,492647,493103,493211,
    493659,493695,494235,494271,494703,495151,495727,495839,496319,496731,497087,497199,497663,497767,498111,498343,498495,498751,
    498799,499071,499231,499355,499391,499519,499839,499963,500159,500271,500735,500839,501919,502207,502427,502439,502875,502943,
    503035,503231,503343,504367,504647,504799,504943,504991,505055,505115,505375,505535,506107,507599,507647,507711,508031,508155,
    508187,508351,509087,509647,509695,510631,510791,511067,511227,511655,511743,512283,512319,512559,512767,513135,513183,513307,
    513743,513903,514015,514367,514791,514815,515231,516379,516839,516847,516935,517371,517759,517887,518463,518863,518911,519847,
    519919,520831,520935,521855,521935,522095,522523,522559,522991,524015,524607,525339,525927,525951,526055,526151,527103,527387,
    527679,528239,528287,529023,529127,530023,530715,530911,531483,532207,532975,533439,533823,533983,534119,536047,536479,536603,
    537055,537179,537535,538079,539239,539675,540007,540263,540607,541275,541631,542191,542623,542783,543079,543483,543679,546271,
    546751,546879,547023,547775,548455,549223,549467,549627,550143,550271,550383,550491,551119,552895,553627,553663,554215,554919,
    555071,555215,555675,555771,555807,555967,556095,556415,556575,556735,557415,558311,558495,558683,559015,559103,559771,559807,
    560127,560335,561223,561263,561359,561375,561567,561855,561951,562407,562431,563199,563879,564287,564335,564607,564763,564767,
    564891,564927,564987,565663,566271,566687,567143,567207,567367,567527,567963,567975,568231,568551,568859,569551,569759,570215,
    570479,570591,570911,571071,571239,572575,572955,573511,575335,575903,576167,576423,576495,576743,577191,578075,578287,578407,
    578431,578671,578719,578843,579099,580335,580591,580767,581915,581951,582383,582471,582727,584095,585023,585383,585455,586783,
    587291,588059,588095,588527,588783,589551,589807,589855,589991,590143,590719,591487,591687,592039,592351,593051,593215,593755,
    593951,594399,594559,594975,596135,596251,596447,596479,597147,597183,597503,597743,597851,597999,598047,599359,599519,599551,
    599655,600059,600231,601243,602279,602591,602715,603327,603599,603615,603647,604191,604783,605351,605799,605979,606043,606203,
    606363,606811,607067,607167,607387,607695,607743,608583,608879,609051,609215,609471,609791,610075,610791,611495,611655,611791,
    611807,612347,612383,613151,613311,613615,613991,614171,614727,614887,615003,615259,615579,615751,616027,616095,616911,617071,
    617243,617935,618095,618431,618687,618983,619167,620455,620751,620783,621307,621343,621503,621563,621807,622239,623263,623943,
    624103,624219,624551,625127,625471,625791,626127,626287,626895,626927,627487,627815,627839,627943,627967,628827,630523,630875,
    631455,631615,631935,632223,632367,632743,633319,633767,634087,634971,635087,635295,636031,636351,636463,637375,637759,638079,
    638399,638491,639047,639067,639535,640103,640559,640871,641115,641151,641439,641471,641959,642031,642279,642607,643943,644187,
    644543,644635,645567,645679,646127,646703,646975,647295,647419,647615,648263,648911,649627,649631,650331,650491,650687,651711,
    651823,652827,653563,653723,654079,654319,654587,654895,655343,656103,656255,657151,657819,659291,659623,659903,660511,661199,
    661359,662695,662779,662939,663387,663535,663583,663963,665455,665767,666367,666651,666779,667135,667815,668143,668391,669727,
    670023,670191,670319,670887,671579,672071,672155,672603,672923,673279,673647,674119,674287,674415,674671,675007,675175,675327,
    675743,677031,677191,677223,677327,677535,677883,677919,678383,678939,679583,679707,679839,680263,680431,680795,681115,681199,
    681287,681319,681631,682047,682223,682607,682779,682863,683471,683503,683631,684223,684271,684519,684703,685415,686319,687099,
    687343,687463,687775,688031,688191,688799,689055,689479,689647,690535,690663,691663,691823,692463,694335,694939,695423,696431,
    696679,696991,697247,697727,698459,698479,698495,698855,699391,701119,701439,701531,701567,702575,703143,703295,703551,703615,
    703871,704031,704191,704603,705639,705983,706095,706651,706671,706687,707227,707263,707583,708031,708127,708143,708287,708719,
    708859,709287,709723,710079,710907,711103,711791,712239,712511,712831,712863,712955,713151,713727,714011,715431,715867,716027,
    716059,716223,716319,716479,717247,717343,717359,717551,717935,718591,719099,720031,720123,720155,720431,721055,721647,722687,
    723355,724251,724647,724719,725439,725535,725743,726175,726299,726735,726895,727791,728315,728703,729371,729407,729499,729727,
    730863,730991,731615,731775,731887,731903,732479,733927,735515,735551,735711,735871,736575,737007,737691,737775,738783,739183,
    739807,739967,740079,740207,740847,741279,741855,741979,742015,743919,744475,744767,744807,744927,745375,745519,745951,745967,
    747111,747879,748123,748399,748479,749039,749615,750951,751071,752999,753255,753567,753711,754143,754267,754591,755071,755183,
    756071,756991,758831,759719,759855,759871,760063,760607,760767,762215,762559,762783,763263,763483,764159,764607,764703,765183,
    765863,766063,766655,767391,768047,768207,768255,769023,769087,769135,769407,769439,769567,769727,771071,772007,772207,772763,
    772799,772895,773119,773535,773663,773823,773919,774255,774351,774399,775399,777327,777631,778087,779111,779263,779679,780447,
    780967,781159,781223,781295,781471,781543,781855,782015,782111,782591,782751,782879,783471,783519,783643,785255,785279,785567,
    785947,786591,786715,787439,788351,788895,789351,789787,790183,790847,791071,791279,791399,791711,791835,792091,792447,792895,
    793327,793471,793583,794907,794943,795679,796543,797423,797727,798015,798555,799359,801051,801087,801823,802095,802111,802543,
    802687,802799,804455,804699,805343,805503,805615,805919,806191,807079,807391,807423,807551,807967,809287,809583,810151,810287,
    810303,810843,810879,811039,811487,812647,813223,813383,814235,814247,814591,815407,815615,815727,816431,816455,816607,816799,
    816923,817183,817479,817947,818791,819247,819527,819679,819803,819995,820059,820379,820463,820735,820895,821487,821871,822439,
    822511,822599,823623,823967,824091,824623,824783,824991,825391,825551,825583,826143,826303,827039,828187,828655,828743,829019,
    829679,830111,830235,830239,830719,830927,831087,831135,831727,831815,831975,832743,833583,833743,833791,834663,834799,835823,
    836255,837023,837543,837735,838119,838431,839327,839455,839887,839935,840095,840935,841831,842855,842879,843167,843291,844015,
    844767,845215,845915,845927,845951,846759,847079,847407,847647,848123,848127,848287,848743,848863,848987,849023,850047,851483,
    852059,852071,852219,852415,852959,853083,854431,854887,855291,855487,855759,856315,856935,857627,857855,858079,858239,858363,
    858831,859007,859103,859119,859695,860263,860927,861275,861435,861951,862079,862459,862927,862951,863951,864703,865311,866023,
    866047,866159,867023,867295,867579,868223,868335,868383,868519,869119,870119,870567,870651,870811,871143,871455,871579,872303,
    872615,873167,873499,873503,874215,875007,875687,875823,876031,876379,876415,876571,876575,876955,878079,878447,878759,879771,
    879783,880127,880359,880543,880667,881151,881359,881691,881967,882127,882719,883015,884763,885063,885231,885595,885915,886271,
    886687,887407,887579,887663,887975,888303,888551,889159,889319,890095,890159,890319,890527,890907,891375,892143,892263,892399,
    892575,892831,893723,894191,894279,895215,895335,895771,896463,896623,896671,897263,897351,897511,898407,899099,899431,900335,
    900591,901343,901359,901787,901791,901823,902047,902527,903655,904319,904859,904863,905439,905919,906367,906623,907355,907623,
    908391,908415,908831,908955,908991,909403,909535,909551,909979,910015,911451,911463,911487,912063,913051,913519,914523,914559,
    914655,914815,914975,915135,915583,915679,915839,916159,916591,916927,917595,917607,918495,918527,918619,919195,919663,919711,
    920687,920735,921023,921119,921279,921759,921851,922439,923775,923871,923899,924031,924351,924639,924831,925231,925799,926535,
    926811,927387,927903,927995,928155,928879,928927,929487,930111,930239,930335,930631,930975,931099,931583,932559,932591,932831,
    933115,934047,934171,934207,934655,935071,935751,936187,936347,936679,936775,937243,937279,938267,938303,938703,939647,939751,
    940351,942491,943263,943423,943983,944447,944879,944967,945895,946459,946655,946671,946815,946895,947227,947839,948719,949567,
    950299,950767,951911,952639,952959,953199,953703,953839,954087,955327,955751,956007,956443,956911,957799,957935,958367,958399,
    958943,960871,961275,962495,963519,963943,964199,964635,964967,965223,965371,965407,965887,966127,966591,966703,967583,967935,
    968063,969467,971551,972031,972159,972735,972847,973007,973159,973415,974587,974959,975071,975515,975551,975611,976127,977007,
    977103,977599,977695,978175,978587,979015,979055,979967,980199,980351,980927,981215,981247,981375,981695,982127,983111,983803,
    984063,984295,984479,984731,985199,985295,986223,986319,986655,986815,986911,987207,987391,987551,989031,989343,989407,989567,
    989887,990623,990747,991391,991647,992327,992487,992539,992923,993351,993439,993511,994175,994415,994463,994511,994587,994843,
    995871,996167,996199,996223,996511,996635,997223,999583,999707,999839,1000319,1000607,1001543,1001703,1002311,1002343,1002779,1003035,
    1003803,1003839,1004059,1004415,1005887,1006463,1007231,1007783,1008255,1008799,1009535,1009983,1010303,1010415,1010503,1011879,1011995,1012251,
    1012351,1012767,1013375,1014271,1014951,1014975,1015103,1015295,1015679,1015839,1015975,1016319,1017447,1017851,1018023,1018175,1018495,1018911,
    1019035,1019071,1019391,1019935,1021095,1021543,1021947,1022119,1022463,1023131,1023167,1023279,1023487,1024047,1024327,1024479,1025535,1026043,
    1027239,1027867,1028127,1028287,1028607,1029055,1029311,1029423,1029583,1029631,1029735,1030311,1030759,1031163,1031323,1031839,1032127,1032187,
    1032239,1032347,1033679,1035003,1035035,1035519,1036059,1036527,1036615,1036775,1037503,1037823,1038271,1038383,1038543,1038591,1038951,1039599,
    1040379,1040539,1040871,1041147,1041179,1041663,1041871,1042639,1042895,1043231,1043263,1043559,1043583,1043711,1044127,1045607,1045735,1045919,
    1046463,1046619,1046783,1047359,1047679,1047967]

set_option maxRecDepth 100000 in
theorem leastUncoveredBadResidues1048576_certified :
    leastUncoveredBadResidues1048576.all
      (fun s => (affineDescentCheck 1048576 s 33 0 1048576 s).isSome) = true := by
  decide +kernel

/-- A least odd seed without finite circle coverage avoids these
mod-1048576 base residue classes. -/
theorem circleOddSeat_least_uncovered_mod1048576_avoids {r : ℕ}
    (odd : r%2=1)
    (none : ¬∃ N, circleOddSeatStayCheck N r=true)
    (lower : ∀ s<r, s%2=1 → ∃ N, circleOddSeatStayCheck N s=true) :
    r%1048576 ∉ leastUncoveredBadResidues1048576 := by
  intro member
  have check := List.all_eq_true.mp leastUncoveredBadResidues1048576_certified
    (r%1048576) member
  cases hval : affineDescentCheck 1048576 (r%1048576) 33 0 1048576 (r%1048576) with
  | none => simp [hval] at check
  | some t =>
      have desc := affineDescentCheck_sound 1048576 (r%1048576) 33 0 1048576 (r%1048576) t hval
        (by intro u; rfl) (r/1048576)
      have all := circleOddSeat_least_uncovered_orbit_ge odd none lower
      have seedEq : 1048576*(r/1048576)+r%1048576=r := by omega
      exact (Nat.not_lt_of_ge (all t)) (by simpa only [seedEq] using desc)
end JosephusCircleRecovery

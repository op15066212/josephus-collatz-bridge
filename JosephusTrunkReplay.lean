import JosephusPeakBridge
import AffineMeeting

/-! Finite parity-word replay supplies whole affine families of
retained smaller-source certificates for the Josephus height graph. -/
namespace JosephusTrunkReplay

open CollatzIterate JosephusPeakBridge AffineMeeting

private def retainedCheck (c : Certificate) : Bool :=
  c.check && decide (c.large.slope%6=0 ∧ c.small.slope%6=0 ∧
    c.large.offset%2=1 ∧ c.small.offset%2=1 ∧
    c.large.offset%3≠0 ∧ c.small.offset%3≠0)

/-- The finite checker gives an actual witness for every parameter,
without assuming convergence of either of the two trajectories. -/
theorem retained_replay_sound {c : Certificate} (h : retainedCheck c=true) (q : Nat) :
    TrunkCovered (c.large.eval q) := by
  unfold retainedCheck at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨check,labels⟩ := h
  obtain ⟨la,sa,lo,so,lt,st⟩ := of_decide_eq_true labels
  obtain ⟨_,small,_,meet⟩ := c.sound check q
  have hmul (d : Nat) (div : d%6=0) : (d*q)%6=0 := by
    rw [Nat.mul_mod,div,Nat.zero_mul,Nat.zero_mod]
  have lv := hmul _ la
  have sv := hmul _ sa
  apply trunk_covered_of_actual_meeting _ _ _ _ small meet <;> unfold Form.eval <;> omega

private def word (s : String) : List Bool := s.toList.map (· == '1')

structure Template where
  base : Nat
  forward : List Bool
  source : List Bool

/-- Only twelve binary classes are used. The empty source word is an
ordinary descent, read by the same checker as a nonzero-clock join. -/
def templates : List Template :=
  [⟨7,word "10101001000",[]⟩,
   ⟨11,word "101001000",[]⟩, ⟨139,word "101001000",[]⟩,
   ⟨39,word "101010010100",word "1"⟩, ⟨219,word "101001010100",word "1"⟩,
   ⟨59,word "1010010100",word "1"⟩, ⟨187,word "1010010100",word "1"⟩,
   ⟨63,word "1010101010100",word "1010101001"⟩,
   ⟨75,word "1010010000",word "1"⟩,
   ⟨95,word "10101010100",word "10101001"⟩, ⟨223,word "10101010100",word "10101001"⟩,
   ⟨203,word "1010010000",[]⟩]

private def proposesPredecessor (f : Form) (odd : Bool) : Form :=
  if odd then ⟨f.slope/3,(f.offset-1)/3⟩ else ⟨2*f.slope,2*f.offset⟩

private def certificate (t : Template) (r : Nat) : Option Certificate := do
  let large : Form := ⟨6912,r⟩
  let target ← replay large t.forward
  let small := t.source.reverse.foldl proposesPredecessor target
  let c : Certificate := ⟨large,small,t.forward,t.source⟩
  if retainedCheck c then some c else none

private def remainingBool (n : Nat) : Bool :=
  haveI : Decidable (RemainingTrunkSeed n) := by unfold RemainingTrunkSeed; infer_instance
  decide (RemainingTrunkSeed n)

private theorem remainingBool_iff (n : Nat) :
    remainingBool n=true ↔ RemainingTrunkSeed n := by simp [remainingBool]

private def rowCheck (t : Template) : Bool :=
  (List.range 27).all fun j =>
    let r := 256*j+t.base
    !remainingBool r || (certificate t r).isSome

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1000000 in
private theorem template_rows_checked : templates.all rowCheck=true := by decide

private theorem remaining_mod (n : Nat) :
    RemainingTrunkSeed (n%6912) ↔ RemainingTrunkSeed n := by
  unfold RemainingTrunkSeed
  omega

/-- Every fixed seed in the selected twelve binary classes and in the
old residual set has a retained certificate. Only the finite base
forms are checked; the affine replay supplies all positive lifts. -/
theorem screened_trunk_seed {n : Nat} (remain : RemainingTrunkSeed n)
    (screen : n%256 ∈ templates.map Template.base) : TrunkCovered n := by
  obtain ⟨t,mt,eq⟩ := List.mem_map.mp screen
  let r := n%6912
  have rem : remainingBool r=true := (remainingBool_iff _).2 ((remaining_mod _).2 remain)
  have qr : r/256<27 := by dsimp [r]; omega
  have base : 256*(r/256)+t.base=r := by dsimp [r]; omega
  have row := List.all_eq_true.mp template_rows_checked t mt
  have check := List.all_eq_true.mp row (r/256) (List.mem_range.mpr qr)
  dsimp only at check
  rw [base,rem] at check
  generalize hc : certificate t r=c at check
  cases c with
  | none => simp at check
  | some c =>
    unfold certificate at hc
    cases hr : replay (⟨6912,r⟩ : Form) t.forward with
    | none => simp [hr] at hc
    | some target =>
      simp only [hr] at hc
      let proposed : Certificate :=
        ⟨⟨6912,r⟩,t.source.reverse.foldl proposesPredecessor target,t.forward,t.source⟩
      change (if retainedCheck proposed then some proposed else none)=some c at hc
      split at hc
      next guard =>
        injection hc with eq
        subst c
        have sound := retained_replay_sound guard (n/6912)
        have nn : 6912*(n/6912)+r=n := by dsimp [r]; omega
        change TrunkCovered (6912*(n/6912)+r) at sound
        exact nn ▸ sound
      next => contradiction

def ReplayResidual (n : Nat) : Prop :=
  RemainingTrunkSeed n ∧ n%256 ∉ templates.map Template.base

theorem reaches_one_iff_replay_residual :
    (∀ n : Nat, 0<n → ∃ t, citer t n=1) ↔
      ∀ n : Nat, ReplayResidual n → TrunkCovered n := by
  rw [reaches_one_iff_remaining_trunk_seeds]
  constructor
  · exact fun all n h => all n h.1
  · intro reduced n h
    by_cases known : n%256 ∈ templates.map Template.base
    · exact screened_trunk_seed h known
    · exact reduced n ⟨h,known⟩

private def counts (trim : Bool) : List Nat :=
  (List.range 27).map fun q =>
    ((List.range 256).filter fun b =>
      remainingBool (256*q+b) && (!trim || !(templates.map Template.base).contains b)).length

set_option maxRecDepth 2000 in
set_option maxHeartbeats 3000000 in
theorem replay_residual_counts : (counts false).sum=320 ∧ (counts true).sum=200 := by
  decide

/-- Two retained seeds in the same old class need not share the
certificate word: its descent for 7 is not a descent for 1735. -/
theorem old_residue_does_not_fix_descent_word :
    7%1728=1735%1728 ∧ citer 11 7=5 ∧ citer 11 1735=6592 := by decide

/-- One inverse word gives a smaller actual source for the entire
triadic family. Its label is retained exactly when m is not 2 mod 3. -/
theorem triadic_source_exact (m : Nat) :
    citer 10 (128*m+71)=162*m+91 ∧ 128*m+71<162*m+91 ∧
      (128*m+71)%2=1 ∧ ((128*m+71)%3≠0 ↔ m%3≠2) := by
  have h : replay (⟨128,71⟩ : Form) (word "1010100100")=some ⟨162,91⟩ := by decide
  have path := replay_sound h m
  change citer 10 (128*m+71)=162*m+91 at path
  exact ⟨path,by omega,by omega,by omega⟩

/-- No constraint on the starting seed's binary residue is needed. -/
theorem trunk_covered_mod486_two_classes {n : Nat} (h : n%486=91 ∨ n%486=253) :
    TrunkCovered n := by
  let m := n/162
  have eq : 162*m+91=n := by dsimp only [m]; rcases h with h|h <;> omega
  have m3 : m%3≠2 := by dsimp only [m]; rcases h with h|h <;> omega
  obtain ⟨path,smaller,odd,marked⟩ := triadic_source_exact m
  apply trunk_covered_of_actual_meeting (a:=0) (b:=10)
    (w:=128*m+71) (by omega) (by omega) odd (marked.2 m3) (by omega)
  exact eq.symm.trans path.symm

def ReplayTriadicResidual (n : Nat) : Prop :=
  ReplayResidual n ∧ n%486≠91 ∧ n%486≠253

theorem reaches_one_iff_replay_triadic_residual :
    (∀ n : Nat, 0<n → ∃ t, citer t n=1) ↔
      ∀ n : Nat, ReplayTriadicResidual n → TrunkCovered n := by
  rw [reaches_one_iff_replay_residual]
  constructor
  · exact fun h n r => h n r.1
  · intro reduce n r
    by_cases has : n%486=91 ∨ n%486=253
    · exact trunk_covered_mod486_two_classes has
    · exact reduce n ⟨r,fun h => has (Or.inl h),fun h => has (Or.inr h)⟩

private def triadicRemoved (r : Nat) : Bool :=
  decide (r%486=91 ∨ r%486=253) && remainingBool r &&
    !(templates.map Template.base).contains (r%256)

/-- Count removals along the two eligible progressions in one period
62208 = 486 * 128. The old 200 classes have nine lifts each. -/
theorem replay_triadic_removed_count :
    ((List.range 128).filter (fun i => triadicRemoved (486*i+91))).length+
      ((List.range 128).filter (fun i => triadicRemoved (486*i+253))).length=40 := by
  decide

section SixOddSources

/-- These three inverse words share the same two scales. With no
binary restriction on the target, each lifts to an entire odd family. -/
theorem six_odd_source_families (m : Nat) :
    citer 15 (1024*m+799)=1458*m+1139 ∧
    citer 15 (1024*m+935)=1458*m+1333 ∧
    citer 15 (1024*m+303)=1458*m+433 := by
  have a : replay (⟨1024,799⟩ : Form) (word "101010101001000")=some ⟨1458,1139⟩ := by decide
  have b : replay (⟨1024,935⟩ : Form) (word "101010010100100")=some ⟨1458,1333⟩ := by decide
  have c : replay (⟨1024,303⟩ : Form) (word "101010100100100")=some ⟨1458,433⟩ := by decide
  exact ⟨replay_sound a m,replay_sound b m,replay_sound c m⟩

private theorem six_odd_source_family_sound {x w : Nat}
    (xo : x%2=1) (xt : x%3≠0) (wo : w%2=1) (wt : w%3≠0)
    (small : w<x) (n : Nat) (eq : n%4374=x)
    (hit : ∀ m, citer 15 (3072*m+w)=4374*m+x) :
    TrunkCovered n := by
  let m := n/4374
  have nx : 4374*m+x=n := by dsimp [m]; omega
  refine trunk_covered_of_actual_meeting (w:=3072*m+w) (a:=0) (b:=15)
    (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  exact nx.symm.trans (hit m).symm

def SixOddScreen (n : Nat) : Prop :=
  n%4374=1139 ∨ n%4374=2597 ∨ n%4374=1333 ∨ n%4374=4249 ∨
    n%4374=1891 ∨ n%4374=3349

instance (n : Nat) : Decidable (SixOddScreen n) := by unfold SixOddScreen; infer_instance

theorem trunk_covered_six_odd_screen {n : Nat} (h : SixOddScreen n) :
    TrunkCovered n := by
  rcases h with h|h|h|h|h|h
  · apply six_odd_source_family_sound (w:=799) (by decide) (by decide)
      (by decide) (by decide) (by decide) n h
    intro m
    simpa only [show 1024*(3*m)+799=3072*m+799 by omega,
      show 1458*(3*m)+1139=4374*m+1139 by omega] using (six_odd_source_families (3*m)).1
  · apply six_odd_source_family_sound (w:=1823) (by decide) (by decide)
      (by decide) (by decide) (by decide) n h
    intro m
    simpa only [show 1024*(3*m+1)+799=3072*m+1823 by omega,
      show 1458*(3*m+1)+1139=4374*m+2597 by omega] using (six_odd_source_families (3*m+1)).1
  · apply six_odd_source_family_sound (w:=935) (by decide) (by decide)
      (by decide) (by decide) (by decide) n h
    intro m
    simpa only [show 1024*(3*m)+935=3072*m+935 by omega,
      show 1458*(3*m)+1333=4374*m+1333 by omega] using (six_odd_source_families (3*m)).2.1
  · apply six_odd_source_family_sound (w:=2983) (by decide) (by decide)
      (by decide) (by decide) (by decide) n h
    intro m
    simpa only [show 1024*(3*m+2)+935=3072*m+2983 by omega,
      show 1458*(3*m+2)+1333=4374*m+4249 by omega] using (six_odd_source_families (3*m+2)).2.1
  · apply six_odd_source_family_sound (w:=1327) (by decide) (by decide)
      (by decide) (by decide) (by decide) n h
    intro m
    simpa only [show 1024*(3*m+1)+303=3072*m+1327 by omega,
      show 1458*(3*m+1)+433=4374*m+1891 by omega] using (six_odd_source_families (3*m+1)).2.2
  · apply six_odd_source_family_sound (w:=2351) (by decide) (by decide)
      (by decide) (by decide) (by decide) n h
    intro m
    simpa only [show 1024*(3*m+2)+303=3072*m+2351 by omega,
      show 1458*(3*m+2)+433=4374*m+3349 by omega] using (six_odd_source_families (3*m+2)).2.2

def SixOddResidual (n : Nat) : Prop :=
  ReplayTriadicResidual n ∧ ¬SixOddScreen n

theorem reaches_one_iff_six_odd_residual :
    (∀ n : Nat, 0<n → ∃ t, citer t n=1) ↔
      ∀ n : Nat, SixOddResidual n → TrunkCovered n := by
  rw [reaches_one_iff_replay_triadic_residual]
  constructor
  · exact fun h n r => h n r.1
  · intro reduce n r
    by_cases h : SixOddScreen n
    · exact trunk_covered_six_odd_screen h
    · exact reduce n ⟨r,h⟩

/-- Two out of three parameters keep each source in the pruned graph.
An excluded source is not a counterexample to eventual coverage. -/
theorem six_odd_source_retention (m : Nat) :
    ((1024*m+799)%3≠0 ↔ m%3≠2) ∧
    ((1024*m+935)%3≠0 ↔ m%3≠1) ∧
    ((1024*m+303)%3≠0 ↔ m%3≠0) := by omega

private def sixOddRemoved (n : Nat) : Bool :=
  remainingBool n && !(templates.map Template.base).contains (n%256) &&
    decide (n%486≠91 ∧ n%486≠253) && decide (SixOddScreen n)

theorem six_odd_removed_count :
    ([1139,2597,1333,4249,1891,3349].map (fun r =>
      ((List.range 128).filter (fun i => sixOddRemoved (4374*i+r))).length)).sum=120 := by
  decide

end SixOddSources

section DirectCatalogues

structure DirectFamily where
  base : Nat
  steps : List Bool

/-- Inverse arithmetic proposes the source; forward replay and the
strict-order and retained-label checks are the acceptance criteria. -/
def DirectFamily.candidate (t : DirectFamily) (period offset : Nat) : Certificate :=
  let target : Form := ⟨period,offset⟩
  ⟨target,t.steps.reverse.foldl proposesPredecessor target,[],t.steps⟩

private def directCandidates (stride lifts : Nat) (rows : List DirectFamily) : List Certificate :=
  rows.flatMap fun t =>
    (List.range lifts).map fun j => t.candidate (stride*lifts) (stride*j+t.base)

def directResidues (stride lifts : Nat) (rows : List DirectFamily) : List Nat :=
  ((directCandidates stride lifts rows).filter retainedCheck).map fun c => c.large.offset

/-- The checker works with any finite catalogue, not just the concrete
seven-odd words. An incorrect proposed inverse cannot enter the screen. -/
theorem retained_direct_catalogue_sound {stride lifts n : Nat} {rows : List DirectFamily}
    (h : n%(stride*lifts) ∈ directResidues stride lifts rows) : TrunkCovered n := by
  obtain ⟨c,accepted,eq⟩ := List.mem_map.mp h
  obtain ⟨candidate,ok⟩ := List.mem_filter.mp accepted
  obtain ⟨t,_,hcol⟩ := List.mem_flatMap.mp candidate
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hcol
  have hit := retained_replay_sound ok (n/(stride*lifts))
  have nx : (stride*lifts)*(n/(stride*lifts))+(stride*j+t.base)=n := by
    change stride*j+t.base=n%(stride*lifts) at eq
    rw [eq]
    exact Nat.div_add_mod n _
  change TrunkCovered ((stride*lifts)*(n/(stride*lifts))+(stride*j+t.base)) at hit
  rwa [nx] at hit

/-- Each source word has seven odd steps and eleven halvings. The
initial stride handles integrality; three lifts test the source label. -/
def sevenOddFamilies : List DirectFamily :=
  [⟨167,word "101001010101001000"⟩, ⟨205,word "101010101010010000"⟩,
   ⟨325,word "101010100100100100"⟩, ⟨581,word "101010101001001000"⟩,
   ⟨919,word "101001010100100100"⟩, ⟨991,word "101010101001010000"⟩,
   ⟨1171,word "101010010010100100"⟩, ⟨2435,word "101010010101001000"⟩,
   ⟨2845,word "101010010101010000"⟩, ⟨3187,word "101010010100100100"⟩,
   ⟨3277,word "101001010010100100"⟩, ⟨3947,word "101010100101001000"⟩,
   ⟨4135,word "101010101001000100"⟩, ⟨4357,word "101010100101010000"⟩]

def sevenOddResidues : List Nat := directResidues 4374 3 sevenOddFamilies

private theorem seven_odd_checked_rows :
    sevenOddResidues =
      [167,8915,205,8953,4699,9073,4955,9329,919,5293,5365,9739,5545,9919,
        2435,11183,2845,11593,3187,7561,3277,7651,3947,12695,4135,8509,4357,13105] := by
  decide

/-- Exactly two of the three parameter lifts in each row pass. -/
theorem seven_odd_two_lifts_per_word :
    (sevenOddFamilies.map fun row => (directResidues 4374 3 [row]).length) =
      List.replicate 14 2 ∧ sevenOddResidues.Nodup := by decide

def SevenOddResidual (n : Nat) : Prop := SixOddResidual n ∧ n%13122 ∉ sevenOddResidues

theorem reaches_one_iff_seven_odd_residual :
    (∀ n : Nat, 0<n → ∃ t, citer t n=1) ↔
      ∀ n : Nat, SevenOddResidual n → TrunkCovered n := by
  rw [reaches_one_iff_six_odd_residual]
  constructor
  · exact fun h n r => h n r.1
  · intro cover n old
    by_cases h : n%13122 ∈ sevenOddResidues
    · exact retained_direct_catalogue_sound (stride:=4374) (lifts:=3) h
    · exact cover n ⟨old,h⟩

private def sixOddPending (n : Nat) : Bool :=
  remainingBool n && !(templates.map Template.base).contains (n%256) &&
    decide (n%486≠91 ∧ n%486≠253) && !(decide (SixOddScreen n))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
/-- Sparse search within the new residue classes, in one common period
1,679,616. Only true intersections can shrink the old frontier. -/
theorem seven_odd_removed_count :
    (sevenOddResidues.map fun r =>
      ((List.range 128).filter fun i => sixOddPending (13122*i+r)).length).sum=560 := by
  rw [seven_odd_checked_rows]
  decide

/-- A real shorter source can still be unusable in the pruned graph.
The middle lift of the first row is rejected because its source is a
multiple of three, rather than because its path fails. -/
theorem seven_odd_first_row_rejected :
    citer 18 4251=4541 ∧ 4251%3=0 ∧ 4541 ∉ sevenOddResidues := by
  rw [seven_odd_checked_rows]
  decide

end DirectCatalogues

end JosephusTrunkReplay

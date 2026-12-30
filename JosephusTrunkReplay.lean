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

section ReflectedPreimages

private theorem citer_first (t w : Nat) : citer (t+1) w=citer t (collatz w) := by
  simpa only [show 1+t=t+1 by omega, show citer 1 w=collatz w by rfl] using CollatzLeastCounterexample.citer_add 1 t w

/-- Translate a finite backward itinerary to a smaller positive target.
The factor of two preserves parity; the factor of three is consumed
only at odd predecessors. Both clocks count genuine standard steps. -/
theorem reflect_preimage (t w z q : Nat) (pos : 0<z)
    (endEq : citer t w=z+(2*3^countOdd t w)*q) :
    ∃ v : Nat, 0<v ∧ citer t v=z ∧
      w=v+(2*2^countEven t w)*q ∧
      countOdd t v=countOdd t w ∧ countEven t v=countEven t w := by
  induction t generalizing w z q with
  | zero => exact ⟨z,pos,rfl,by simpa [citer,countOdd,countEven] using endEq,rfl,rfl⟩
  | succ t ih =>
    have e := endEq
    rw [citer_first] at e
    rcases Nat.mod_two_eq_zero_or_one w with even|odd
    · rw [countOdd,ite_eq_left even,zero_add,collatz_even even] at e
      obtain ⟨u,up,hit,off,oc,ec⟩ := ih (w/2) z q pos e
      have uv : collatz (2*u)=u := by rw [collatz_even (by omega)]; omega
      have eu : (2*u)%2=0 := by omega
      refine ⟨2*u,by omega,by rwa [citer_first,uv],?_,?_,?_⟩
      · rw [countEven,ite_eq_left even,collatz_even even,pow_add]
        change w=2*u+(2*(2*2^countEven t (w/2)))*q
        rw [Nat.mul_assoc 2 (2*2^countEven t (w/2)) q]
        omega
      · simp only [countOdd,eu,even,ite_true,uv,collatz_even even,oc]
      · simp only [countEven,eu,even,ite_true,uv,collatz_even even,ec]
    · have ne : w%2≠0 := by omega
      rw [countOdd,ite_eq_right ne,pow_add,Nat.mul_assoc 2] at e
      have e' : citer t (collatz w)=z+(2*3^countOdd t (collatz w))*(3*q) := by
        calc
          _ = z+(2*(3^1*3^countOdd t (collatz w)*q)) := e
          _ = _ := by ring
      obtain ⟨u,up,hit,off,oc,ec⟩ := ih (collatz w) z (3*q) pos e'
      have gap : (2*2^countEven t (collatz w))*(3*q)=
          6*(2^countEven t (collatz w)*q) := by ring
      rw [gap,collatz_odd odd] at off
      let v := (u-1)/3
      have vo : v%2=1 := by dsimp [v]; omega
      have vu : collatz v=u := by rw [collatz_odd vo]; dsimp [v]; omega
      have vn : v%2≠0 := by omega
      refine ⟨v,by omega,by rwa [citer_first,vu],?_,?_,?_⟩
      · rw [countEven,ite_eq_right ne,zero_add,Nat.mul_assoc]
        rw [collatz_odd odd]
        dsimp [v]
        omega
      · simp only [countOdd,vn,ne,ite_false,vu,oc]
      · simp only [countEven,vn,ne,ite_false,vu,ec]

/-- Any first-generation source certificate into this congruence
class needs more than B odd steps, with no limit on halvings. -/
theorem no_bounded_odd_smaller_preimage {B t w n : Nat}
    (cong : ∃ q, n=1+(2*3^B)*q) (budget : countOdd t w≤B)
    (meet : citer t w=n) : n≤w := by
  obtain ⟨q,nq⟩ := cong
  obtain ⟨k,hk⟩ := Nat.pow_dvd_pow 3 budget
  have endEq : citer t w=1+(2*3^countOdd t w)*(k*q) := by rw [meet,nq,hk]; ring
  obtain ⟨v,pos,hv,off,oc,ec⟩ := reflect_preimage t w 1 (k*q) (by decide) endEq
  obtain ⟨c,hc⟩ := iterate_explicit v t
  rw [hv,oc,ec,Nat.mul_one] at hc
  have le : 3^countOdd t w≤(2:Nat)^countEven t w := by
    have l := Nat.mul_le_mul_left (3^countOdd t w) pos
    omega
  have scaled := Nat.mul_le_mul_right (k*q) (Nat.mul_le_mul_left 2 le)
  rw [meet] at endEq
  omega

private theorem current_residual_of_near_one {n : Nat}
    (binary : n%256=255) (triadic : n%2187=1) : SevenOddResidual n := by
  have tri27 : n%27=1 := by rw [← Nat.mod_mod_of_dvd n (by decide : 27∣2187),triadic]
  have tri3 : n%3=1 := by omega
  have prem : RemainingTrunkSeed n := by unfold RemainingTrunkSeed; omega
  have b : n%256 ∉ templates.map Template.base := by rw [binary]; decide
  have six : ¬ SixOddScreen n := by
    have h : (n%4374)%2187=1 := by
      rw [Nat.mod_mod_of_dvd n (by decide : 2187∣4374),triadic]
    unfold SixOddScreen
    omega
  have seven : n%13122 ∉ sevenOddResidues := by
    have h : (n%13122)%2187=1 := by
      rw [Nat.mod_mod_of_dvd n (by decide : 2187∣13122),triadic]
    rw [seven_odd_checked_rows]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  exact ⟨⟨⟨⟨prem,b⟩,by omega,by omega⟩,six⟩,seven⟩

/-- For every odd-step budget there are still-uncovered arithmetic
progressions it cannot settle by landing directly at the original
seed. This rules out a uniform budget for this route, not meetings
at later states or the existence of longer direct preimages. -/
theorem residual_direct_clock_barrier (B : Nat) :
    ∃ r < 256*3^(B+7), ∀ j : Nat,
      let n := r+(256*3^(B+7))*j
      1<n ∧ SevenOddResidual n ∧
        ∀ w t : Nat, w<n → countOdd t w≤B → citer t w≠n := by
  let M := 3^(B+7)
  have co : Nat.Coprime 256 M := (show Nat.Coprime 256 3 by decide).pow_right _
  have mp : 0<M := by dsimp [M]; positivity
  let r := Nat.chineseRemainder co 255 1
  have r₂ : r.val%256=255 := r.property.1
  have r₃ : r.val%M=1 := by
    have h := r.property.2
    change r.val%M=1%M at h
    have big : 1<M := by
      have le : 3≤M := by
        simpa only [pow_one] using
          Nat.pow_le_pow_right (by decide : 0<(3:Nat)) (show 1≤B+7 by omega)
      omega
    simpa only [Nat.mod_eq_of_lt big] using h
  refine ⟨r.val,Nat.chineseRemainder_lt_mul co 255 1 (by decide) mp.ne',?_⟩
  intro j
  let n := r.val+(256*M)*j
  change 1<n ∧ SevenOddResidual n ∧ _
  have n₂ : n%256=255 := by
    dsimp only [n]
    rw [Nat.mul_assoc,Nat.add_mul_mod_self_left,r₂]
  have n₃ : n%M=1 := by
    dsimp only [n]
    rw [Nat.mul_comm 256 M,Nat.mul_assoc,Nat.add_mul_mod_self_left,r₃]
  have d7 : 2187∣M := by
    simpa only [show (3:Nat)^7=2187 by decide] using
      Nat.pow_dvd_pow 3 (show 7≤B+7 by omega)
  have n7 : n%2187=1 := by rw [← Nat.mod_mod_of_dvd n d7,n₃]
  refine ⟨by omega,current_residual_of_near_one n₂ n7,?_⟩
  have q : n=1+M*(n/M) := by
    have eq := Nat.div_add_mod n M
    rw [n₃] at eq
    omega
  have oddQ : (n/M)%2=0 := by
    have oddM : M%2=1 := by dsimp [M]; rw [Nat.pow_mod]; simp
    have h := congrArg (fun x : Nat => x%2) q
    change n%2=(1+M*(n/M))%2 at h
    rw [Nat.add_mod 1 (M*(n/M)), Nat.mul_mod M (n/M),oddM,Nat.one_mul,Nat.mod_mod] at h
    omega
  obtain ⟨a,qa⟩ := Nat.dvd_of_mod_eq_zero oddQ
  have lift : n=1+(2*3^B)*((3:Nat)^7*a) := by rw [q,qa]; dsimp [M]; rw [pow_add]; ring
  intro w t small clock eq
  exact (Nat.not_le_of_gt small) (no_bounded_odd_smaller_preimage ⟨_,lift⟩ clock eq)

/-- A direct-preimage obstruction need not delay actual descent. -/
theorem direct_clock_barrier_descent_example :
    SevenOddResidual 406783 ∧ citer 24 406783=244346 ∧
      ∀ w t : Nat, w<406783 → countOdd t w≤7 → citer t w≠406783 := by
  refine ⟨current_residual_of_near_one (by decide) (by decide),by decide,?_⟩
  intro w t small clock hit
  exact (Nat.not_le_of_gt small)
    (no_bounded_odd_smaller_preimage (B:=7) ⟨93,by decide⟩ clock hit)

end ReflectedPreimages

section ForwardScreen

/-- The binary part of the original seed frontier. It does not
inspect the seed's triadic label or the forward path. -/
def BinaryFront (n : Nat) : Prop :=
  n%4=3 ∧ n%16≠3 ∧ n%64≠43 ∧ n%32≠23 ∧ n%64≠15 ∧
    n%256 ∉ templates.map Template.base

/-- The triadic exclusions. Parity is already fixed by BinaryFront;
after that, every constraint here is periodic modulo 13122. -/
def TriadicFront (n : Nat) : Prop :=
  (n%3=1 ∨ n%9=5) ∧ n%27≠13 ∧ n%27≠22 ∧
    n%486≠91 ∧ n%486≠253 ∧ ¬SixOddScreen n ∧ n%13122 ∉ sevenOddResidues

theorem seven_odd_front_factorizes (n : Nat) :
    SevenOddResidual n ↔ BinaryFront n ∧ TriadicFront n := by
  unfold SevenOddResidual SixOddResidual ReplayTriadicResidual ReplayResidual RemainingTrunkSeed
    BinaryFront TriadicFront
  constructor
  · rintro ⟨⟨⟨⟨⟨old,m16,m67,m103,m43,m23,m15⟩,binary⟩,m91,m253⟩,six⟩,seven⟩
    have four : n%4=3 := by rcases old with h|h <;> omega
    exact ⟨⟨four,m16,m43,m23,m15,binary⟩,
      ⟨by rcases old with h|h <;> omega,by omega,by omega,m91,m253,six,seven⟩⟩
  · rintro ⟨⟨four,m16,m43,m23,m15,binary⟩,tri,m13,m22,m91,m253,six,seven⟩
    exact ⟨⟨⟨⟨⟨by rcases tri with h|h <;> omega,m16,by omega,by omega,m43,m23,m15⟩,binary⟩,m91,m253⟩,six⟩,seven⟩

/-- In the binary class, reuse the existing affine stopping-time
checker rather than list one proof or path per residue. -/
def ForwardBinaryHit (n : Nat) : Prop := wordCheck 8192 (n%8192) 64=true

theorem forward_binary_hit_covers {n : Nat} (old : SevenOddResidual n)
    (h : ForwardBinaryHit n) : TrunkCovered n := by
  obtain ⟨binary,tri⟩ := (seven_odd_front_factorizes n).1 old
  have eq := Nat.div_add_mod n 8192
  obtain ⟨t,drop⟩ := wordCheck_sound 8192 (n%8192) 64 h (n/8192)
  rw [eq] at drop
  have nt : n%3≠0 := by rcases tri.1 with h|h <;> omega
  exact trunk_covered_of_actual_descent (by have := binary.1; omega) nt drop

def ForwardResidual (n : Nat) : Prop := SevenOddResidual n ∧ ¬ForwardBinaryHit n

theorem reaches_one_iff_forward_residual :
    (∀ n : Nat, 0<n → ∃ t, citer t n=1) ↔
      ∀ n : Nat, ForwardResidual n → TrunkCovered n := by
  rw [reaches_one_iff_seven_odd_residual]
  constructor
  · intro cover n h
    exact cover n h.1
  · intro cover n h
    by_cases hit : ForwardBinaryHit n
    · exact forward_binary_hit_covers h hit
    · exact cover n ⟨h,hit⟩

private def binaryBases : List Nat := [27,31,47,71,91,103,111,123,127,135,
  155,159,167,175,191,199,231,239,251,255]

theorem binary_base_list :
    ((List.range 256).filter (fun n =>
      haveI : Decidable (BinaryFront n) := by unfold BinaryFront; infer_instance
      decide (BinaryFront n)))=binaryBases := by decide

private def binaryRow (r : Nat) : Nat :=
  ((List.range 32).filter (fun j => wordCheck 8192 (256*j+r) 64)).length

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
/-- The 20 retained bases have 32 lifts each. This verifies the count
directly using the existing affine checker, without counting finite seeds as proofs. -/
theorem forward_binary_screen_count :
    binaryBases.length*32=640 ∧ (binaryBases.map binaryRow).sum=318 := by
  decide

/-- A whole binary class of the preceding obstruction now has a
uniform actual descent, regardless of the triadic label. -/
theorem forward_descent_mod8192_255 {n : Nat} (h : n%8192=255) : citer 21 n<n :=
  citer_steps21_lt_of_mod8192_r255 n h

/-- No matter how large the forbidden direct-inverse budget is,
the obstruction intersects a whole cylinder with the same 21-step
forward descent. The period depends on B, not the descent clock. -/
theorem forward_screen_hits_direct_barrier (B : Nat) :
    ∃ r < 8192*3^(B+7), ∀ j : Nat,
      let n := r+(8192*3^(B+7))*j
      SevenOddResidual n ∧ citer 21 n<n ∧
        ∀ w t : Nat, w<n → countOdd t w≤B → citer t w≠n := by
  let M := 3^(B+7)
  have co : Nat.Coprime 8192 M := (show Nat.Coprime 8192 3 by decide).pow_right _
  have Mbig : 1<M := by
    have lo : 3≤M := by
      simpa only [pow_one] using
        Nat.pow_le_pow_right (by decide : 0<(3:Nat)) (show 1≤B+7 by omega)
    omega
  let r := Nat.chineseRemainder co 255 1
  have r₂ : r.val%8192=255 := r.property.1
  have r₃ : r.val%M=1 := by
    have eq := r.property.2
    change r.val%M=1%M at eq
    simpa only [Nat.mod_eq_of_lt Mbig] using eq
  refine ⟨r.val,Nat.chineseRemainder_lt_mul co 255 1 (by decide) (by omega),?_⟩
  intro j
  let n := r.val+(8192*M)*j
  change SevenOddResidual n ∧ citer 21 n<n ∧ _
  have n₂ : n%8192=255 := by
    dsimp only [n]
    rw [Nat.mul_assoc,Nat.add_mul_mod_self_left,r₂]
  have n₃ : n%M=1 := by
    dsimp only [n]
    rw [Nat.mul_comm 8192 M,Nat.mul_assoc,Nat.add_mul_mod_self_left,r₃]
  have dvd7 : 2187∣M := by
    simpa only [show (3:Nat)^7=2187 by decide] using
      Nat.pow_dvd_pow 3 (show 7≤B+7 by omega)
  have n7 : n%2187=1 := by rw [← Nat.mod_mod_of_dvd n dvd7,n₃]
  have divide : n=1+M*(n/M) := by
    have eq := Nat.div_add_mod n M
    rw [n₃] at eq
    omega
  have even : (n/M)%2=0 := by
    have oddM : M%2=1 := by dsimp [M]; rw [Nat.pow_mod]; simp
    have eq := congrArg (fun x : Nat => x%2) divide
    change n%2=(1+M*(n/M))%2 at eq
    rw [Nat.add_mod 1 (M*(n/M)),Nat.mul_mod M (n/M),oddM,Nat.one_mul,Nat.mod_mod] at eq
    omega
  obtain ⟨a,ha⟩ := Nat.dvd_of_mod_eq_zero even
  have lifted : n=1+(2*3^B)*((3:Nat)^7*a) := by
    rw [divide,ha]
    dsimp [M]
    rw [pow_add]
    ring
  refine ⟨current_residual_of_near_one (by omega) n7,forward_descent_mod8192_255 n₂,?_⟩
  intro w t small budget eq
  exact (Nat.not_le_of_gt small) (no_bounded_odd_smaller_preimage ⟨_,lifted⟩ budget eq)

theorem binary_front_period (n : Nat) : BinaryFront (n%8192) ↔ BinaryFront n := by
  unfold BinaryFront
  rw [Nat.mod_mod_of_dvd n (by decide : 4∣8192),
    Nat.mod_mod_of_dvd n (by decide : 16∣8192),Nat.mod_mod_of_dvd n (by decide : 64∣8192),
    Nat.mod_mod_of_dvd n (by decide : 32∣8192),Nat.mod_mod_of_dvd n (by decide : 256∣8192)]

theorem triadic_front_period (n : Nat) : TriadicFront (n%13122) ↔ TriadicFront n := by
  unfold TriadicFront SixOddScreen
  rw [Nat.mod_mod_of_dvd n (by decide : 3∣13122),Nat.mod_mod_of_dvd n (by decide : 9∣13122),
    Nat.mod_mod_of_dvd n (by decide : 27∣13122),Nat.mod_mod_of_dvd n (by decide : 486∣13122),
    Nat.mod_mod_of_dvd n (by decide : 4374∣13122),Nat.mod_mod]

/-- An odd binary slot and an odd triadic slot have exactly one
common representative per shared period. Both slots already specify
parity, so use only the odd factor of the second modulus in CRT. -/
theorem odd_front_slots_unique {a b : Nat}
    (ha : a<8192) (hb : b<13122) (ao : a%2=1) (bo : b%2=1) :
    ∃! n : Nat, n<8192*6561 ∧ n%8192=a ∧ n%13122=b := by
  have co : Nat.Coprime 8192 6561 := by decide
  let r := Nat.chineseRemainder co a (b%6561)
  have limit := Nat.chineseRemainder_lt_mul co a (b%6561) (by decide) (by decide)
  have ar : r.val%8192=a%8192 := r.property.1
  have two : r.val%8192=a := ar.trans (Nat.mod_eq_of_lt ha)
  have br : r.val%6561=(b%6561)%6561 := r.property.2
  have three : r.val%6561=b%6561 := br.trans (Nat.mod_mod b 6561)
  have both : r.val%13122=b := by omega
  refine ⟨r.val,⟨limit,two,both⟩,?_⟩
  rintro n ⟨small,h₂,h₃⟩
  have a' : n ≡ a [MOD 8192] := h₂.trans (Nat.mod_eq_of_lt ha).symm
  have b' : n ≡ b%6561 [MOD 6561] := by
    change n%6561=(b%6561)%6561
    rw [← Nat.mod_mod_of_dvd n (by decide : 6561∣13122),h₃,Nat.mod_mod]
  have eq := Nat.chineseRemainder_modEq_unique co a' b'
  change n%(8192*6561)=r.val%(8192*6561) at eq
  rwa [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt limit] at eq

end ForwardScreen

section LaterMeetings

/-- Certificate for a retained smaller source entering an actual
forward state in one odd step. The congruences are independent of
the free parameter, so no additional triadic split is needed. -/
def oneOddWindow (start target : Form) : Bool :=
  decide (target.slope≤3*start.slope ∧ target.offset<3*start.offset+1 ∧
    target.slope%18=0 ∧ target.offset%6=4 ∧ target.offset%9≠1)

theorem one_odd_window_sound {start target : Form} (checked : oneOddWindow start target=true)
    (q : Nat) :
    ∃ w : Nat, 0<w ∧ w<start.eval q ∧ w%2=1 ∧ w%3≠0 ∧ collatz w=target.eval q := by
  obtain ⟨slope,offset,modulus,six,nine⟩ := of_decide_eq_true checked
  have div : (target.slope*q)%18=0 := by rw [Nat.mul_mod,modulus,Nat.zero_mul,Nat.zero_mod]
  let z := target.eval q
  have z6 : z%6=4 := by dsimp [z,Form.eval]; omega
  have z9 : z%9≠1 := by dsimp [z,Form.eval]; omega
  have size := Nat.mul_le_mul_right q slope
  rw [Nat.mul_assoc] at size
  have lt : z<3*start.eval q+1 := by
    simp only [z,Form.eval,Nat.mul_add]
    omega
  let w := (z-1)/3
  have odd : w%2=1 := by dsimp [w]; omega
  exact ⟨w,by omega,by dsimp [w]; omega,odd,by dsimp [w]; omega,
    (collatz_odd odd).trans (by dsimp [w]; omega)⟩

/-- Follow a uniform forward prefix and test the same window at every
state. If the prefix's parity depends on the parameter, stop rather
than guessing a branch. -/
def lateOneOddSearch (start : Form) : Nat → Form → Bool
  | 0, f => oneOddWindow start f
  | k+1, f => oneOddWindow start f ||
      match f.step (decide (f.offset%2=1)) with
      | none => false
      | some g => lateOneOddSearch start k g

theorem late_one_odd_search_sound {start f : Form} {fuel : Nat}
    (checked : lateOneOddSearch start fuel f=true) (q : Nat) :
    ∃ t≤fuel, ∃ w : Nat, 0<w ∧ w<start.eval q ∧ w%2=1 ∧ w%3≠0 ∧
      citer t (f.eval q)=collatz w := by
  induction fuel generalizing f with
  | zero =>
    obtain ⟨w,wp,small,odd,ret,eq⟩ := one_odd_window_sound checked q
    exact ⟨0,by omega,w,wp,small,odd,ret,eq.symm⟩
  | succ k ih =>
    simp only [lateOneOddSearch,Bool.or_eq_true] at checked
    rcases checked with here|later
    · obtain ⟨w,wp,small,odd,ret,eq⟩ := one_odd_window_sound here q
      exact ⟨0,by omega,w,wp,small,odd,ret,eq.symm⟩
    · cases e : f.step (decide (f.offset%2=1)) with
      | none => simp [e] at later
      | some g =>
        rw [e] at later
        obtain ⟨t,tk,w,wp,small,odd,ret,eq⟩ := ih later
        exact ⟨t+1,by omega,w,wp,small,odd,ret,
          by rw [citer_first,(Form.step_sound e q).2,eq]⟩

def lateWindowSlots : List Nat :=
  [411,487,1511,1627,1863,1903,2459,2535,2927,3751,3951,4583,5167,5999,6555,7579,7931]

private def lateSlotCheck (r : Nat) : Bool :=
  haveI : Decidable (BinaryFront r) := by unfold BinaryFront; infer_instance
  decide (r<8192 ∧ BinaryFront r) && !wordCheck 8192 r 64 &&
    lateOneOddSearch ⟨8192,r⟩ 64 ⟨8192,r⟩

theorem late_window_slots_checked :
    lateWindowSlots.all lateSlotCheck=true ∧ lateWindowSlots.Nodup ∧ lateWindowSlots.length=17 := by
  decide

theorem late_window_covers {n : Nat} (old : ForwardResidual n)
    (slot : n%8192 ∈ lateWindowSlots) : TrunkCovered n := by
  have checked := List.all_eq_true.mp late_window_slots_checked.1 _ slot
  simp only [lateSlotCheck,Bool.and_eq_true] at checked
  obtain ⟨t,_,w,_,small,odd,ret,meet⟩ := late_one_odd_search_sound checked.2 (n/8192)
  have val : (⟨8192,n%8192⟩ : Form).eval (n/8192)=n := Nat.div_add_mod n _
  rw [val] at small meet
  obtain ⟨binary,tri⟩ := (seven_odd_front_factorizes n).1 old.1
  have nt : n%3≠0 := by rcases tri.1 with h|h <;> omega
  exact trunk_covered_of_actual_meeting (a:=t) (b:=1) (by have := binary.1; omega) nt odd ret small meet

def ForwardWindowResidual (n : Nat) : Prop := ForwardResidual n ∧ n%8192 ∉ lateWindowSlots

theorem reaches_one_iff_forward_window_residual :
    (∀ n : Nat, 0<n → ∃ t, citer t n=1) ↔
      ∀ n : Nat, ForwardWindowResidual n → TrunkCovered n := by
  rw [reaches_one_iff_forward_residual]
  constructor
  · intro h n r
    exact h n r.1
  · intro h n r
    by_cases hit : n%8192 ∈ lateWindowSlots
    · exact late_window_covers r hit
    · exact h n ⟨r,hit⟩

/-- A subsequent meeting can succeed before the first descent even
when the older direct-inverse budget is provably insufficient. -/
theorem later_meeting_before_descent_example :
    ForwardResidual 487 ∧ citer 14 487=1390 ∧ citer 1 463=1390 ∧
      (∀ i≤14, 487≤citer i 487) ∧
      ∀ w t : Nat, w<487 → countOdd t w≤5 → citer t w≠487 := by
  have old : ForwardResidual 487 := by
    unfold ForwardResidual ForwardBinaryHit SevenOddResidual SixOddResidual
      ReplayTriadicResidual ReplayResidual RemainingTrunkSeed SixOddScreen
    decide
  refine ⟨old,by decide,by decide,?_,?_⟩
  · intro i hi
    have h : (List.range 15).all (fun j => decide (487≤citer j 487))=true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr (by omega)))
  · intro w t small clock hit
    exact (Nat.not_le_of_gt small)
      (no_bounded_odd_smaller_preimage (B:=5) ⟨1,by decide⟩ clock hit)

end LaterMeetings

section PairedWindows

/-- A static pair of parity words is checked by replay, not inferred
from the offset example alone. Candidate inversion is untrusted. -/
structure PairedWindow where
  residue : Nat
  forward : List Bool
  inverse : List Bool

private def PairedWindow.asCertificate (row : PairedWindow) : Certificate :=
  let start : Form := ⟨8192,row.residue⟩
  let target := (replay start row.forward).getD ⟨0,0⟩
  ⟨start,row.inverse.reverse.foldl proposesPredecessor target,row.forward,row.inverse⟩

private def PairedWindow.accepted (row : PairedWindow) : Bool :=
  haveI : Decidable (BinaryFront row.residue) := by unfold BinaryFront; infer_instance
  decide (row.residue<8192 ∧ BinaryFront row.residue ∧ row.residue ∉ lateWindowSlots) &&
    !wordCheck 8192 row.residue 64 && row.asCertificate.check &&
    decide (row.asCertificate.small.slope%6=0 ∧ row.asCertificate.small.offset%2=1 ∧
      row.asCertificate.small.offset%3≠0)

def pairedWindows : List PairedWindow :=
  [⟨283,word "101001010101010100",word "1010101001"⟩,
   ⟨1275,word "1010010100101010100",word "101001"⟩,
   ⟨2299,word "101001010010101010100",word "10101001"⟩,
   ⟨3399,word "1010100100101010100",word "101001"⟩,
   ⟨3611,word "1010010101010100",word "10101001"⟩,
   ⟨4379,word "101001010101010100",word "1010101001"⟩,
   ⟨4423,word "101010010010101010100",word "10101001"⟩,
   ⟨4635,word "1010010101010100",word "10101001"⟩,
   ⟨5659,word "1010010101010100",word "10101001"⟩,
   ⟨6427,word "101001010101010100",word "1010101001"⟩,
   ⟨7707,word "1010010101010100",word "10101001"⟩]

def pairedWindowSlots : List Nat := pairedWindows.map PairedWindow.residue

theorem paired_windows_checked :
    pairedWindows.all PairedWindow.accepted=true ∧ pairedWindowSlots.Nodup ∧
      pairedWindowSlots.length=11 := by decide

theorem paired_window_covers {n : Nat} (old : ForwardWindowResidual n)
    (slot : n%8192 ∈ pairedWindowSlots) : TrunkCovered n := by
  obtain ⟨row,mem,eq⟩ := List.mem_map.mp slot
  have h := List.all_eq_true.mp paired_windows_checked.1 row mem
  simp only [PairedWindow.accepted,Bool.and_eq_true] at h
  obtain ⟨⟨_,checked⟩,labels⟩ := h
  obtain ⟨div,odd,tag⟩ := of_decide_eq_true labels
  obtain ⟨_,small,_,meet⟩ := row.asCertificate.sound checked (n/8192)
  have val : row.asCertificate.large.eval (n/8192)=n := by
    change 8192*(n/8192)+row.residue=n
    rw [eq,Nat.div_add_mod]
  rw [val] at small meet
  have shift : (row.asCertificate.small.slope*(n/8192))%6=0 := by
    rw [Nat.mul_mod,div,Nat.zero_mul,Nat.zero_mod]
  obtain ⟨bi,tri⟩ := (seven_odd_front_factorizes n).1 old.1.1
  have nt : n%3≠0 := by rcases tri.1 with h|h <;> omega
  apply trunk_covered_of_actual_meeting _ nt _ _ small meet
  · have := bi.1
    omega
  · unfold Form.eval
    omega
  · unfold Form.eval
    omega

def PairedWindowResidual (n : Nat) : Prop :=
  ForwardWindowResidual n ∧ n%8192 ∉ pairedWindowSlots

theorem reaches_one_iff_paired_window_residual :
    (∀ n : Nat, 0<n → ∃ t, citer t n=1) ↔
      ∀ n : Nat, PairedWindowResidual n → TrunkCovered n := by
  rw [reaches_one_iff_forward_window_residual]
  constructor
  · exact fun h n r => h n r.1
  · intro cover n res
    by_cases hit : n%8192 ∈ pairedWindowSlots
    · exact paired_window_covers res hit
    · exact cover n ⟨res,hit⟩

/-- With two odd steps and no descent of the target below the original
threshold, a smaller source has at most three halvings. This is an
exact finite budget deduction, not a cap chosen by a search. -/
theorem two_odd_source_total_halvings_le_three {x z w v a b : Nat}
    (xlarge : 3≤x) (floor : x≤z) (small : w<x)
    (first : 3*w+1=2^a*v) (second : 3*v+1=2^b*z) : a+b≤3 := by
  by_contra! late
  let s := (2:Nat)^(a+b)
  have big : 16≤s := by
    simpa only [s,show (2:Nat)^4=16 by decide] using
      Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 4≤a+b by omega)
  have le : 2^a≤s := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (by omega)
  have scale : s*z=9*w+3+2^a := by
    calc
      _ = 2^a*(2^b*z) := by dsimp [s]; rw [pow_add,Nat.mul_assoc]
      _ = 3*(2^a*v)+2^a := by rw [← second]; ring
      _ = _ := by rw [← first]; omega
  have bound := Nat.mul_le_mul_right (z-1) big
  have cut : s*(z-1)+s=s*z := by
    have combine := congrArg (fun n => s*n) (show z-1+1=z by omega)
    simpa only [Nat.mul_add,Nat.mul_one] using combine
  omega

private def representedTwoOdd (x z a b : Nat) : Bool :=
  let v := (2^b*z-1)/3
  let w := (2^a*v-1)/3
  decide (0<w ∧ w<x ∧ w%2=1 ∧ w%3≠0 ∧ v%2=1 ∧
    3*w+1=2^a*v ∧ 3*v+1=2^b*z)

private theorem representedTwoOdd_accepts {x z a b w v : Nat}
    (wp : 0<w) (small : w<x) (odd : w%2=1) (ret : w%3≠0) (vo : v%2=1)
    (first : 3*w+1=2^a*v) (second : 3*v+1=2^b*z) :
    representedTwoOdd x z a b=true := by
  have ev : (2^b*z-1)/3=v := by omega
  have ew : (2^a*v-1)/3=w := by omega
  unfold representedTwoOdd
  simp only [ev,ew,decide_eq_true_eq]
  exact ⟨wp,small,odd,ret,vo,first,second⟩

/-- Comparison at the same forward checkpoints. No one- or two-odd
retained source works, even if an arbitrary number of halves was
initially permitted, but the exhibited three-odd source does work. -/
theorem three_odd_join_beyond_shorter_source_windows :
    citer 19 17659=56578 ∧ citer 6 16763=56578 ∧ countOdd 6 16763=3 ∧
      (∀ i≤19, 17659≤citer i 17659) ∧
      (∀ i≤19, ∀ w a : Nat, 0<w → w<17659 → w%2=1 → w%3≠0 →
        3*w+1≠2^a*citer i 17659) ∧
      ∀ i≤19, ∀ w v a b : Nat, 0<a → 0<w → w<17659 → w%2=1 →
        w%3≠0 → v%2=1 → 3*w+1=2^a*v → 3*v+1≠2^b*citer i 17659 := by
  have floor : ∀ i≤19, 17659≤citer i 17659 := by
    have checks : (List.range 20).all (fun i => decide (17659≤citer i 17659))=true := by decide
    intro i hi
    exact of_decide_eq_true (List.all_eq_true.mp checks i (List.mem_range.mpr (by omega)))
  refine ⟨by decide,by decide,by decide,floor,?_,?_⟩
  · intro i hi w a wp small odd ret eq
    have al : a≤1 := by
      by_contra! exceed
      have bound : 4≤(2:Nat)^a := by
        simpa only [show (2:Nat)^2=4 by decide] using Nat.pow_le_pow_right (by decide : 0<(2:Nat)) exceed
      have p := Nat.mul_le_mul_right (citer i 17659) bound
      have lower := floor i hi
      omega
    have tests : (List.range 20).all (fun j =>
        (List.range 2).all (fun e =>
          let z := 2^e*citer j 17659
          let u := (z-1)/3
          !(decide (0<u ∧ u<17659 ∧ u%2=1 ∧ u%3≠0 ∧ 3*u+1=z))))=true := by decide
    have inner := List.all_eq_true.mp tests i (List.mem_range.mpr (by omega))
    have bad := List.all_eq_true.mp inner a (List.mem_range.mpr (by omega))
    have ew : (2^a*citer i 17659-1)/3=w := by omega
    simp only [ew,Bool.not_eq_true',decide_eq_false_iff_not] at bad
    exact bad ⟨wp,small,odd,ret,eq⟩
  · intro i hi w v a b ap wp small odd ret vo first second
    have budget := two_odd_source_total_halvings_le_three (by decide) (floor i hi) small first second
    have tests : (List.range 20).all (fun j =>
        (List.range 4).all (fun a =>
          (List.range 4).all (fun b =>
            !(decide (a>0 ∧ a+b≤3) && representedTwoOdd 17659 (citer j 17659) a b))))=true := by decide
    have middle := List.all_eq_true.mp tests i (List.mem_range.mpr (by omega))
    have inner := List.all_eq_true.mp middle a (List.mem_range.mpr (by omega))
    have out := List.all_eq_true.mp inner b (List.mem_range.mpr (by omega))
    simp [ap,budget,representedTwoOdd_accepts wp small odd ret vo first second] at out

end PairedWindows

section OddBudgetExact

private theorem trunk_odd_count_add (a b n : Nat) :
    countOdd (a+b) n=countOdd a n+countOdd b (citer a n) := by
  induction a generalizing n with
  | zero => simp [countOdd,citer]
  | succ a ih =>
    rw [show a+1+b=(a+b)+1 by omega,countOdd,countOdd,citer_first,ih]
    omega

private theorem trunk_odd_count_snoc (t w : Nat) :
    countOdd (t+1) w=countOdd t w+citer t w%2 := by
  rw [trunk_odd_count_add]
  change countOdd t w+((if citer t w%2=0 then 0 else 1)+0)=_
  rcases Nat.mod_two_eq_zero_or_one (citer t w) with h|h <;> simp [h]

/-- Track two clocks in reverse: an even predecessor spends time but
no odd budget. The source predicate can be replaced without changing
either the inverse graph or the proof of the checker. -/
private def oddBudgetPreimage (accept : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, z => accept z
  | fuel+1, budget, z => accept z || (InverseClockChecker.predecessors z).any
      (fun y => decide (y%2≤budget) &&
        oddBudgetPreimage accept fuel (budget-y%2) y)

private theorem odd_budget_preimage_iff (accept : Nat → Bool) (fuel budget z : Nat) :
    oddBudgetPreimage accept fuel budget z=true ↔
      ∃ w t : Nat, accept w=true ∧ t≤fuel ∧ countOdd t w≤budget ∧ citer t w=z := by
  induction fuel generalizing budget z with
  | zero =>
    constructor
    · intro hit
      exact ⟨z,0,hit,by omega,by exact Nat.zero_le _,rfl⟩
    · rintro ⟨w,t,hit,le,_,eq⟩
      have zero : t=0 := by omega
      subst t
      change w=z at eq
      subst w
      exact hit
  | succ k ih =>
    simp only [oddBudgetPreimage,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro (direct|⟨y,edge,available,hit⟩)
      · exact ⟨z,0,direct,by omega,Nat.zero_le _,rfl⟩
      · obtain ⟨w,t,accepts,le,odds,eq⟩ := (ih _ _).1 hit
        refine ⟨w,t+1,accepts,by omega,?_,?_⟩
        · rw [trunk_odd_count_snoc,eq]
          omega
        · change collatz (citer t w)=z
          rw [eq]
          exact (InverseClockChecker.mem_predecessors_iff z y).1 edge
    · rintro ⟨w,t,accepts,le,odds,eq⟩
      cases t with
      | zero => change w=z at eq; exact Or.inl (eq ▸ accepts)
      | succ t =>
        rw [trunk_odd_count_snoc] at odds
        right
        refine ⟨citer t w,(InverseClockChecker.mem_predecessors_iff _ _).2 eq,by omega,?_⟩
        exact (ih _ _).2 ⟨w,t,accepts,by omega,by omega,rfl⟩

/-- For a meeting at or above x, the finite fuel is derived from the
odd-step cap. It is not a guessed cap on either orbit. -/
def boundedOddSmallerSource (x B z : Nat) : Bool :=
  oddBudgetPreimage (fun w => decide (w<x)) (3*B-1) B z

theorem bounded_odd_smaller_source_exact {x B z : Nat} (floor : x≤z) :
    boundedOddSmallerSource x B z=true ↔
      ∃ w t : Nat, w<x ∧ countOdd t w≤B ∧ citer t w=z := by
  unfold boundedOddSmallerSource
  rw [odd_budget_preimage_iff]
  constructor
  · rintro ⟨w,t,small,_,budget,eq⟩
    exact ⟨w,t,of_decide_eq_true small,budget,eq⟩
  · rintro ⟨w,t,small,budget,eq⟩
    have lim := smaller_source_clock_lt small (show x≤citer t w from eq.symm ▸ floor)
    exact ⟨w,t,decide_eq_true small,by omega,budget,eq⟩

/-- Cut away everything before the last source state below x. The
new source is odd and its first step crosses x for good on this
finite segment. This preserves the meeting and never spends more
odd steps than the original source. -/
theorem trim_at_last_crossing {x w t : Nat} (small : w<x) (floor : x≤citer t w) :
    ∃ v p : Nat, v<x ∧ v%2=1 ∧ 3*v+1≥x ∧ citer p v=citer t w ∧
      countOdd p v ≤ countOdd t w ∧ (∀ i : Nat, 0 < i → i ≤ p → x ≤ citer i v) := by
  let j := Nat.findGreatest (fun i => citer i w<x) t
  have jle : j≤t := Nat.findGreatest_le _
  have jl : citer j w<x := Nat.findGreatest_spec (P := fun i => citer i w < x) (Nat.zero_le t) small
  have jlt : j<t := by
    by_contra! eq
    have h : j=t := by omega
    rw [h] at jl
    omega
  let v := citer j w
  let p := t-j
  have split : j+p=t := by dsimp [p]; omega
  have after : ∀ i : Nat, 0 < i → i ≤ p → x ≤ citer i v := by
    intro i ip ile
    by_contra! below
    have s := CollatzLeastCounterexample.citer_add j i w
    change citer (j+i) w=citer i v at s
    have h := Nat.le_findGreatest (P := fun i => citer i w < x) (show j+i≤t by omega) (s.trans_lt below)
    change j+i≤j at h
    omega
  have cross : x≤collatz v := after 1 (by decide) (by omega)
  have odd : v%2=1 := by
    rcases Nat.mod_two_eq_zero_or_one v with e|e
    · rw [collatz_even e] at cross
      change v<x at jl
      omega
    · exact e
  have hit : citer p v=citer t w := by
    rw [show v=citer j w from rfl,← CollatzLeastCounterexample.citer_add,split]
  have clocks := trunk_odd_count_add j p w
  rw [split] at clocks
  change countOdd t w = countOdd j w + countOdd p v at clocks
  exact ⟨v,p,jl,odd,(collatz_odd odd) ▸ cross,hit,by omega,after⟩

/-- With x ≥ 2, retaining the last crossing forces every odd
pre-state to be at least (x+1)/3, not merely positive. -/
theorem last_crossing_count_window {x w t : Nat} (large : 2 ≤ x)
    (small : w < x) (floor : x ≤ citer t w) :
    ∃ v p : Nat, v < x ∧ citer p v = citer t w ∧ countOdd p v ≤ countOdd t w ∧
      ((x+1)/3)^countOdd p v * 2^countEven p v <
        (3*((x+1)/3)+1)^countOdd p v := by
  obtain ⟨v,p,lt,_,cross,hit,clocks,after⟩ := trim_at_last_crossing small floor
  have atEnd : x ≤ citer p v := hit ▸ floor
  refine ⟨v,p,lt,hit,clocks,smaller_source_count_window (by omega) lt atEnd ?_⟩
  intro i hi _
  by_cases zero : i = 0
  · subst i
    change (x+1)/3 ≤ v
    omega
  · have high := after i (by omega) (by omega)
    omega

/-- Four odd steps need at most ten standard steps after the last
crossing cut, as soon as the threshold is at least 14. -/
theorem four_odd_crossing_clock {x w t : Nat} (large : 14≤x) (small : w<x)
    (floor : x≤citer t w) (budget : countOdd t w≤4) :
    ∃ v p : Nat, v<x ∧ p≤10 ∧ countOdd p v≤4 ∧ citer p v=citer t w := by
  obtain ⟨v,p,lt,_,cross,hit,clocks,after⟩ := trim_at_last_crossing small floor
  have odds : countOdd p v≤4 := clocks.trans budget
  have atEnd : x≤citer p v := hit ▸ floor
  have power := smaller_source_count_window (F:=5) (by decide) lt atEnd
    (fun i hi _ => by
      by_cases zero : i=0
      · subst i; change 5≤v; omega
      · have high := after i (by omega) (by omega)
        omega)
  have even : countEven p v≤6 := by
    by_contra! bad
    have pow : 128≤(2:Nat)^countEven p v := by
      simpa only [show (2:Nat)^7=128 by decide] using
        Nat.pow_le_pow_right (by decide : 0<(2:Nat)) bad
    let o := countOdd p v
    change 5^o*(2:Nat)^countEven p v<16^o at power
    have lp := Nat.mul_le_mul_left ((5:Nat)^o) pow
    have impossible : 16^o≤(5:Nat)^o*128 := by
      have cases : o=0 ∨ o=1 ∨ o=2 ∨ o=3 ∨ o=4 := by dsimp [o]; omega
      rcases cases with h|h|h|h|h <;> rw [h] <;> decide
    omega
  have clocks := count_add v p
  exact ⟨v,p,lt,by omega,odds,hit⟩

theorem four_odd_crossing_check_exact {x z : Nat} (large : 14≤x) (floor : x≤z) :
    oddBudgetPreimage (fun w => decide (w<x)) 10 4 z=true ↔
      ∃ w t : Nat, w<x ∧ countOdd t w≤4 ∧ citer t w=z := by
  rw [odd_budget_preimage_iff]
  constructor
  · rintro ⟨w,t,lt,_,budget,hit⟩
    exact ⟨w,t,of_decide_eq_true lt,budget,hit⟩
  · rintro ⟨w,t,lt,budget,hit⟩
    obtain ⟨v,p,small,cap,odds,eq⟩ := four_odd_crossing_clock large lt (hit.symm ▸ floor) budget
    exact ⟨v,p,decide_eq_true small,cap,odds,eq.trans hit⟩

/-- The ten-step uniform bound cannot be replaced by nine at x=91,
even though the source may be chosen freely. -/
theorem four_odd_crossing_clock_sharp :
    citer 10 71=91 ∧ countOdd 10 71=4 ∧
      ∀ w t : Nat, w<91 → t≤9 → countOdd t w≤4 → citer t w≠91 := by
  refine ⟨by decide,by decide,?_⟩
  have reject : oddBudgetPreimage (fun w => decide (w<91)) 9 4 91=false := by decide
  intro w t small cap budget eq
  have flag := (odd_budget_preimage_iff (fun n => decide (n < 91)) 9 4 91).2
    ⟨w,t,decide_eq_true small,cap,budget,eq⟩
  rw [reject] at flag
  contradiction

private theorem forward_prefix_min_24859 : ∀ i≤18, 24859≤citer i 24859 := by
  have h : (List.range 19).all (fun i => decide (24859≤citer i 24859))=true := by decide
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr (by omega)))

/-- No smaller source, even without a retained-label requirement, can
join through checkpoint 18 using at most four odd steps. Five suffice. -/
theorem exact_five_odd_join_24859 :
    (∀ i≤18, 24859≤citer i 24859) ∧
    (∀ i≤18, ∀ w t : Nat, w<24859 → countOdd t w≤4 → citer t w≠citer i 24859) ∧
    citer 18 24859=159286 ∧ citer 10 20975=159286 ∧ countOdd 10 20975=5 := by
  refine ⟨forward_prefix_min_24859,?_,by decide,by decide,by decide⟩
  have reject : (List.range 19).all
      (fun i => !oddBudgetPreimage (fun w => decide (w < 24859)) 10 4 (citer i 24859))=true := by decide
  intro i hi w t small budget eq
  have flag := (four_odd_crossing_check_exact (by decide) (forward_prefix_min_24859 i hi)).2
    ⟨w,t,small,budget,eq⟩
  have check := List.all_eq_true.mp reject i (List.mem_range.mpr (by omega))
  rw [flag] at check
  contradiction

end OddBudgetExact

section GrowthPotential

/-- Twice the shifted height of the odd-state representation: an even
state pays its next halving in advance. -/
def growthPotential (n : Nat) : Nat :=
  if n % 2 = 0 then n + 2 else 2 * (n + 1)

private theorem growthPotential_odd {n : Nat} (odd : n % 2 = 1) :
    2 * growthPotential (collatz n) = 3 * growthPotential n := by
  rw [collatz_odd odd]
  have even : (3*n+1)%2=0 := by omega
  simp only [growthPotential, ite_eq_left even, ite_eq_right (show n%2≠0 by omega)]
  omega

private theorem growthPotential_even {n : Nat} (even : n % 2 = 0) :
    growthPotential (collatz n) ≤ growthPotential n := by
  rw [collatz_even even]
  unfold growthPotential
  rw [ite_eq_left even]
  split <;> omega

private theorem growthPotential_even_exact {n : Nat} (even : n % 2 = 0)
    (next : collatz n % 2 = 1) :
    growthPotential (collatz n) = growthPotential n := by
  rw [collatz_even even] at next ⊢
  simp only [growthPotential, ite_eq_left even, ite_eq_right (show (n/2)%2≠0 by omega)]
  omega

/-- No path grows faster than 3/2 in potential per actual odd step.
This uses no fixed length, branch-frequency approximation, or orbit
assumption. -/
theorem potential_growth_bound (t n : Nat) :
    2^countOdd t n * growthPotential (citer t n) ≤
      3^countOdd t n * growthPotential n := by
  induction t generalizing n with
  | zero => simp [countOdd,citer]
  | succ t ih =>
    let b := countOdd t (collatz n)
    let g := growthPotential (citer t (collatz n))
    have tail : 2^b*g ≤ 3^b*growthPotential (collatz n) := ih (collatz n)
    rw [citer_first,countOdd]
    by_cases e : n%2=0
    · simp only [ite_eq_left e,zero_add]
      exact tail.trans (Nat.mul_le_mul_left _ (growthPotential_even e))
    · simp only [ite_eq_right e]
      change 2^(1+b)*g ≤ 3^(1+b)*growthPotential n
      calc
        _ = 2*(2^b*g) := by simp only [pow_add,pow_one]; ring
        _ ≤ 2*(3^b*growthPotential (collatz n)) := Nat.mul_le_mul_left 2 tail
        _ = _ := by
          rw [show 2*(3^b*growthPotential (collatz n)) =
            3^b*(2*growthPotential (collatz n)) by ring, growthPotential_odd (by omega)]
          simp only [pow_add,pow_one]
          ring

/-- The entire alternating prefix, including a possible last odd
step, saturates the bound and spends exactly ceil(t/2) odd steps. -/
theorem alternating_prefix_saturates {k n t : Nat} (shape : 2^(k+1) ∣ n+1)
    (within : t ≤ 2*k+1) :
    countOdd t n = (t+1)/2 ∧
      2^((t+1)/2) * growthPotential (citer t n) =
        3^((t+1)/2) * growthPotential n := by
  induction k generalizing n t with
  | zero =>
    have odd : n%2=1 := by rcases shape with ⟨q,h⟩; change n+1=2*q at h; omega
    rcases (show t=0 ∨ t=1 by omega) with rfl|rfl
    · simp [countOdd,citer]
    · have ne : n%2≠0 := by omega
      exact ⟨by simp [countOdd,ne],growthPotential_odd odd⟩
  | succ k ih =>
    obtain ⟨q,shape⟩ := shape
    have eq : n+1=2*(2^(k+1)*q) := by
      rw [shape,show k+1+1=(k+1)+1 by rfl,pow_succ]
      ring
    have odd : n%2=1 := by omega
    have ne : n%2≠0 := by omega
    have next : collatz n=3*n+1 := collatz_odd odd
    have ev : collatz n%2=0 := by rw [next]; omega
    let u := collatz (collatz n)
    have ue : u+1=2^(k+1)*(3*q) := by
      change collatz (collatz n)+1=_
      rw [collatz_even ev,next]
      rw [show 2^(k+1)*(3*q)=3*(2^(k+1)*q) by ring]
      omega
    have uo : u%2=1 := by
      rw [pow_succ,show 2^k*2*(3*q)=2*(2^k*(3*q)) by ring] at ue
      omega
    have step2 := growthPotential_even_exact ev uo
    change growthPotential u=growthPotential (collatz n) at step2
    have step1 := growthPotential_odd odd
    rw [← step2] at step1
    rcases t with _|t
    · simp [countOdd,citer]
    rcases t with _|t
    · exact ⟨by simp [countOdd,ne],growthPotential_odd odd⟩
    have ⟨oc,sat⟩ := ih (n:=u) (t:=t) ⟨3*q,ue⟩ (by omega)
    have hiter : citer (t+1+1) n = citer t u := by rw [citer_first,citer_first]
    have hcount : countOdd (t+1+1) n = 1 + countOdd t u := by
      simp only [countOdd, ite_eq_right ne, ite_eq_left ev, zero_add, u]
    have arith : (t+1+1+1)/2=1+(t+1)/2 := by omega
    rw [arith,hiter,hcount,oc]
    refine ⟨rfl,?_⟩
    calc
      _ = 2 * (2^((t+1)/2)*growthPotential (citer t u)) := by
        simp only [pow_add,pow_one]; ring
      _ = 2 * (3^((t+1)/2)*growthPotential u) := by rw [sat]
      _ = 3^((t+1)/2)*(2*growthPotential u) := by ring
      _ = _ := by rw [step1,pow_add,pow_one]; ring

/-- At a saturated checkpoint, a smaller source must spend strictly
more odd steps than the alternating target prefix. -/
theorem odd_clock_strict_at_alternating_checkpoint {k n t w s : Nat}
    (shape : 2^(k+1) ∣ n+1) (within : t≤2*k+1) (small : w<n)
    (meet : citer s w=citer t n) : (t+1)/2 < countOdd s w := by
  by_contra! low
  let b := countOdd s w
  let a := (t+1)/2
  let z := growthPotential (citer t n)
  have great : growthPotential w < growthPotential n := by
    obtain ⟨q,h⟩ := shape
    rw [pow_succ,show 2^k*2*q=2*(2^k*q) by ring] at h
    have ne : n%2≠0 := by omega
    unfold growthPotential
    rw [ite_eq_right ne]
    split <;> omega
  have bound := potential_growth_bound s w
  rw [meet] at bound
  change 2^b*z ≤ 3^b*growthPotential w at bound
  have sat : 2^a*z = 3^a*growthPotential n := (alternating_prefix_saturates shape within).2
  let d := a-b
  have decomp : a=b+d := by dsimp [d,a,b]; omega
  have widened := Nat.mul_le_mul_left (2^d) bound
  have fact : (2:Nat)^d ≤ 3^d := Nat.pow_le_pow_left (by decide) _
  have step : 2^a*z < 3^a*growthPotential n := calc
    _ = 2^d*(2^b*z) := by rw [decomp,pow_add]; ring
    _ ≤ 2^d*(3^b*growthPotential w) := widened
    _ ≤ 3^d*(3^b*growthPotential w) := Nat.mul_le_mul_right _ fact
    _ = 3^a*growthPotential w := by rw [decomp,pow_add]; ring
    _ < _ := Nat.mul_lt_mul_of_pos_left great (by positivity)
  omega

/-- No extra search is needed past checkpoint 2B-1 anywhere within
a saturated prefix. An early search is exact for the entire prefix,
even when its binary length is arbitrarily large. -/
theorem alternating_meeting_budget_iff_early {k n B : Nat} (shape : 2^(k+1) ∣ n+1) :
    (∃ t≤2*k+1, ∃ w s : Nat, w<n ∧ countOdd s w≤B ∧ citer s w=citer t n) ↔
      ∃ t≤2*k+1, t+1<2*B ∧ ∃ w s : Nat, w<n ∧ countOdd s w≤B ∧ citer s w=citer t n := by
  constructor
  · rintro ⟨t,within,w,s,small,clock,meet⟩
    have h := odd_clock_strict_at_alternating_checkpoint shape within small meet
    exact ⟨t,within,by omega,w,s,small,clock,meet⟩
  · rintro ⟨t,within,_,w,s,small,clock,meet⟩
    exact ⟨t,within,w,s,small,clock,meet⟩

private theorem no_one_odd_direct_at_one_mod_three {n w s : Nat} (odd : n%2=1)
    (tri : n%3=1) (small : w<n) (budget : countOdd s w≤1) : citer s w≠n := by
  intro meet
  have bound := smaller_source_clock_lt small (show n≤citer s w from meet.symm ▸ Nat.le_refl n)
  have clock : s=0 ∨ s=1 ∨ s=2 := by omega
  rcases Nat.mod_two_eq_zero_or_one w with we|wo <;> rcases clock with rfl|rfl|rfl
  · exact (Nat.ne_of_lt small) meet
  · change collatz w=n at meet
    rw [collatz_even we] at meet
    omega
  · change collatz (collatz w)=n at meet
    rw [collatz_even we] at meet
    rcases Nat.mod_two_eq_zero_or_one (w/2) with e|o
    · rw [collatz_even e] at meet
      omega
    · rw [collatz_odd o] at meet
      omega
  · exact (Nat.ne_of_lt small) meet
  · change collatz w=n at meet
    rw [collatz_odd wo] at meet
    omega
  · change collatz (collatz w)=n at meet
    rw [collatz_odd wo,collatz_even (by omega)] at meet
    omega

/-- For every requested binary prefix length there is a retained odd
seed for which no smaller source can meet the prefix on one odd step.
This is a budget obstruction, not an obstruction to eventual descent. -/
theorem arbitrarily_long_one_odd_meeting_barrier (k : Nat) :
    ∃ n : Nat, 1<n ∧ n%2=1 ∧ n%3=1 ∧
      ∀ t≤2*k+1, ∀ w s : Nat, w<n → countOdd s w≤1 → citer s w≠citer t n := by
  let n := 2*4^(k+1)-1
  have hp : 4≤(4:Nat)^(k+1) :=
    Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (by omega : 1≤k+1)
  have hs : n+1=2*4^(k+1) := by dsimp [n]; omega
  have odd : n%2=1 := by omega
  have m : (4:Nat)^(k+1)%3=1 := by rw [Nat.pow_mod]; simp
  have prod : (2*4^(k+1))%3=2 := by rw [Nat.mul_mod,m]
  have tri : n%3=1 := by omega
  have shape : 2^(k+1) ∣ n+1 := by
    refine ⟨2*2^(k+1),?_⟩
    rw [hs,show (4:Nat)=2*2 by decide,mul_pow]
    ring
  refine ⟨n,by omega,odd,tri,?_⟩
  intro t within w s small budget meet
  have early := (alternating_meeting_budget_iff_early shape).1 ⟨t,within,w,s,small,budget,meet⟩
  obtain ⟨i,_,short,v,p,vs,pb,hit⟩ := early
  have iz : i=0 := by omega
  subst i
  exact no_one_odd_direct_at_one_mod_three odd tri vs pb hit

end GrowthPotential

section AdaptiveBinaryFront

/-- Descend the binary refinement tree along the actual seed's branch.
A successful certificate ends the search, so already certified nodes
do not need to be split. The standard-step cap at each node is fuel. -/
def refineBinaryHit (fuel n : Nat) : Nat → Nat → Bool
  | 0, m => wordCheck m (n % m) fuel
  | depth+1, m => wordCheck m (n % m) fuel || refineBinaryHit fuel n depth (2*m)

theorem refine_binary_hit_descent (fuel n depth m : Nat)
    (hit : refineBinaryHit fuel n depth m = true) :
    ∃ t, citer t n < n := by
  have root (p : Nat) (h : wordCheck p (n%p) fuel=true) : ∃ t, citer t n<n := by
    simpa only [Nat.div_add_mod] using wordCheck_sound p (n%p) fuel h (n/p)
  induction depth generalizing m with
  | zero => exact root m hit
  | succ depth ih =>
    simp only [refineBinaryHit, Bool.or_eq_true] at hit
    rcases hit with h|h
    · exact root m h
    · exact ih _ h

/-- Binary decisions depend only on the final binary residue; no
information about the representative or its triadic slot is used. -/
theorem refine_binary_hit_congr (fuel depth m n n' : Nat)
    (same : n%(2^depth*m)=n'%(2^depth*m)) :
    refineBinaryHit fuel n depth m = refineBinaryHit fuel n' depth m := by
  induction depth generalizing m with
  | zero =>
    simp only [pow_zero,one_mul] at same
    simp only [refineBinaryHit,same]
  | succ depth ih =>
    have hd : m ∣ 2^(depth+1)*m := ⟨2^(depth+1),by ac_rfl⟩
    have roots : n%m=n'%m := by
      rw [← Nat.mod_mod_of_dvd n hd,same,Nat.mod_mod_of_dvd n' hd]
    have shapes : 2^(depth+1)*m=2^depth*(2*m) := by rw [pow_succ,Nat.mul_assoc]
    rw [shapes] at same
    simp only [refineBinaryHit,roots,ih (2*m) same]

/-- Refining does not change the triadic part or repeat any earlier
source catalogue. It adds a new sufficient predicate on the same seed. -/
def AdaptiveBinaryResidual (n : Nat) : Prop :=
  PairedWindowResidual n ∧ refineBinaryHit 64 n 5 8192 = false

theorem adaptive_binary_hit_covers {n : Nat} (old : PairedWindowResidual n)
    (hit : refineBinaryHit 64 n 5 8192=true) : TrunkCovered n := by
  obtain ⟨bi,tri⟩ := (seven_odd_front_factorizes n).1 old.1.1.1
  have odd : n%2=1 := by have := bi.1; omega
  have tag : n%3≠0 := by rcases tri.1 with h|h <;> omega
  obtain ⟨t,down⟩ := refine_binary_hit_descent 64 n 5 8192 hit
  exact trunk_covered_of_actual_descent odd tag down

theorem reaches_one_iff_adaptive_binary_residual :
    (∀ n : Nat, 0<n → ∃ t, citer t n=1) ↔
      ∀ n : Nat, AdaptiveBinaryResidual n → TrunkCovered n := by
  rw [reaches_one_iff_paired_window_residual]
  constructor
  · exact fun h n old => h n old.1
  · intro h n old
    cases screen : refineBinaryHit 64 n 5 8192 with
    | false => exact h n ⟨old,screen⟩
    | true => exact adaptive_binary_hit_covers old screen

/-- The factorization of binary and triadic slots survives every
binary split; only the shared parity is redundant. -/
theorem odd_front_refined_slots_unique {m a b : Nat} (even : 2∣m)
    (co : Nat.Coprime m 6561) (ha : a<m) (hb : b<13122) (ao : a%2=1) (bo : b%2=1) :
    ∃! n : Nat, n<m*6561 ∧ n%m=a ∧ n%13122=b := by
  let r := Nat.chineseRemainder co a (b%6561)
  have hc : m ≠ 0 := by omega
  have limit := Nat.chineseRemainder_lt_mul co a (b%6561) hc (by decide)
  have ar : r.val%m=a%m := r.property.1
  have two : r.val%m=a := ar.trans (Nat.mod_eq_of_lt ha)
  have ro : r.val%2=1 := by
    rw [← Nat.mod_mod_of_dvd r.val even,two,ao]
  have br : r.val%6561=(b%6561)%6561 := r.property.2
  have three : r.val%6561=b%6561 := br.trans (Nat.mod_mod b 6561)
  have both : r.val%13122=b := by omega
  refine ⟨r.val,⟨limit,two,both⟩,?_⟩
  rintro n ⟨small,h₂,h₃⟩
  have a' : n ≡ a [MOD m] := h₂.trans (Nat.mod_eq_of_lt ha).symm
  have b' : n ≡ b%6561 [MOD 6561] := by
    change n%6561=(b%6561)%6561
    rw [← Nat.mod_mod_of_dvd n (by decide : 6561∣13122),h₃,Nat.mod_mod]
  have eq := Nat.chineseRemainder_modEq_unique co a' b'
  change n%(m*6561)=r.val%(m*6561) at eq
  rwa [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt limit] at eq

/-- Fix the coarse residue and vary the lift. The later descent of
98335 is certified at depth five; 31 has not descended by step 29. -/
theorem adaptive_binary_distinguishes_fixed_seeds :
    31%8192 = 98335%8192 ∧
      refineBinaryHit 64 31 5 8192=false ∧
      refineBinaryHit 64 98335 4 8192=false ∧
      refineBinaryHit 64 98335 5 8192=true ∧
      citer 29 98335 < 98335 ∧ ∀ t≤29, 31≤citer t 31 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
  intro t cap
  have flags : (List.range 30).all (fun t => decide (31≤citer t 31))=true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp flags t (List.mem_range.mpr (by omega)))

end AdaptiveBinaryFront

section AdaptiveJoin

/-- The source tag is stable for all parameters. The target tag is
checked separately on the actual seed, so its binary modulus need
not be divisible by three. -/
private def taggedJoinCheck (c : Certificate) : Bool :=
  decide (c.small.slope%6=0 ∧ c.small.offset%2=1 ∧ c.small.offset%3≠0) && c.check

private theorem taggedJoinCheck_sound {c : Certificate} (checked : taggedJoinCheck c=true)
    (q : Nat) (odd : c.large.eval q%2=1) (tag : c.large.eval q%3≠0) :
    TrunkCovered (c.large.eval q) := by
  simp only [taggedJoinCheck, Bool.and_eq_true] at checked
  obtain ⟨hs,ho,ht⟩ := of_decide_eq_true checked.1
  obtain ⟨_,smaller,_,meet⟩ := c.sound checked.2 q
  have div : (c.small.slope*q)%6=0 := by
    rw [Nat.mul_mod,hs,Nat.zero_mul,Nat.zero_mod]
  apply trunk_covered_of_actual_meeting odd tag _ _ smaller meet
  · unfold Form.eval
    omega
  · unfold Form.eval
    omega

/-- Search backwards with separate budgets. Only whole affine
predecessors are proposed; every successful result passes the
independent forward replay of both words. -/
private def inverseTaggedJoin (start : Form) (left : List Bool) :
    Nat → Nat → Form → List Bool → Bool
  | 0, _, f, right => taggedJoinCheck ⟨start,f,left,right⟩
  | fuel+1, odds, f, right =>
    taggedJoinCheck ⟨start,f,left,right⟩ ||
      match odds with
      | 0 => false
      | k+1 =>
        if start.slope * 3^(k+1) < f.slope then false
        else
          (decide (f.slope%6=0 ∧ f.offset%6=4) &&
            inverseTaggedJoin start left fuel k (proposesPredecessor f true) (true::right)) ||
            inverseTaggedJoin start left fuel (k+1) (proposesPredecessor f false) (false::right)

private theorem inverse_tagged_join_sound (start : Form) (left : List Bool)
    (fuel odds : Nat) (f : Form) (right : List Bool)
    (hit : inverseTaggedJoin start left fuel odds f right=true)
    (q : Nat) (odd : start.eval q%2=1) (tag : start.eval q%3≠0) :
    TrunkCovered (start.eval q) := by
  induction fuel generalizing odds f right with
  | zero => exact taggedJoinCheck_sound (c:=⟨start,f,left,right⟩) hit q odd tag
  | succ fuel ih =>
    simp only [inverseTaggedJoin, Bool.or_eq_true] at hit
    rcases hit with own|later
    · exact taggedJoinCheck_sound (c:=⟨start,f,left,right⟩) own q odd tag
    · cases odds with
      | zero => simp at later
      | succ k =>
        dsimp only at later
        split at later
        · simp at later
        · simp only [Bool.or_eq_true,Bool.and_eq_true] at later
          rcases later with ⟨_,a⟩|b
          · exact ih _ _ _ a
          · exact ih _ _ _ b

/-- Follow the actual affine forward branch and look for a separately
checked smaller source at each checkpoint. -/
def affineJoinSearch (start : Form) (sourceOdd sourceFuel : Nat) :
    Nat → Form → List Bool → Bool
  | 0, f, left => inverseTaggedJoin start left sourceFuel sourceOdd f []
  | fuel+1, f, left =>
    inverseTaggedJoin start left sourceFuel sourceOdd f [] ||
      let bit := decide (f.offset%2=1)
      match f.step bit with
      | none => false
      | some g => affineJoinSearch start sourceOdd sourceFuel fuel g (left++[bit])

theorem affine_join_search_sound (start : Form) (B S A : Nat) (f : Form) (left : List Bool)
    (hit : affineJoinSearch start B S A f left=true)
    (q : Nat) (odd : start.eval q%2=1) (tag : start.eval q%3≠0) :
    TrunkCovered (start.eval q) := by
  induction A generalizing f left with
  | zero => exact inverse_tagged_join_sound start left S B f [] hit q odd tag
  | succ A ih =>
    simp only [affineJoinSearch,Bool.or_eq_true] at hit
    rcases hit with now|later
    · exact inverse_tagged_join_sound start left S B f [] now q odd tag
    · split at later
      · simp at later
      · exact ih _ _ later

/-- A hit for a binary class depends only on its residue. Target
retention still comes from the older triadic front. -/
def AdaptiveJoinHit (n : Nat) : Prop :=
  let f : Form := ⟨262144,n%262144⟩
  affineJoinSearch f 7 17 64 f []=true

theorem adaptive_join_hit_covers {n : Nat} (old : AdaptiveBinaryResidual n)
    (hit : AdaptiveJoinHit n) : TrunkCovered n := by
  obtain ⟨bi,tri⟩ := (seven_odd_front_factorizes n).1 old.1.1.1.1
  have odd : n%2=1 := by have := bi.1; omega
  have tag : n%3≠0 := by rcases tri.1 with h|h <;> omega
  let f : Form := ⟨262144,n%262144⟩
  have eq : f.eval (n/262144)=n := Nat.div_add_mod n 262144
  simpa only [eq] using affine_join_search_sound f 7 17 64 f [] hit (n/262144)
    (eq.symm ▸ odd) (eq.symm ▸ tag)

def AdaptiveJoinResidual (n : Nat) : Prop := AdaptiveBinaryResidual n ∧ ¬AdaptiveJoinHit n

theorem reaches_one_iff_adaptive_join_residual :
    (∀ n : Nat, 0<n → ∃ t, citer t n=1) ↔
      ∀ n : Nat, AdaptiveJoinResidual n → TrunkCovered n := by
  rw [reaches_one_iff_adaptive_binary_residual]
  constructor
  · exact fun h n r => h n r.1
  · intro h n r
    by_cases hit : AdaptiveJoinHit n
    · exact adaptive_join_hit_covers r hit
    · exact h n ⟨r,hit⟩

/-- Same binary resolution: a genuine join succeeds even though the
earlier descent screen and descent through the meeting both fail. -/
theorem adaptive_join_not_by_descent_example :
    refineBinaryHit 64 895 5 8192=false ∧ AdaptiveJoinHit 895 ∧
      citer 15 895=7654 ∧ citer 12 671=7654 ∧
      ∀ t≤15, 895≤citer t 895 := by
  refine ⟨by decide,by unfold AdaptiveJoinHit; decide,by decide,by decide,?_⟩
  intro t ht
  have flags : (List.range 16).all (fun t => decide (895≤citer t 895))=true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp flags t (List.mem_range.mpr (by omega)))

end AdaptiveJoin

section NecessaryTriadicPhase

private theorem follows_clockWord {w : List Bool} {n : Nat} (h : Follows w n) :
    w = clockWord w.length n := by
  induction w generalizing n with
  | nil => rfl
  | cons b w ih =>
    have next := ih h.2
    cases b with
    | false =>
      have e : n%2=0 := h.1
      simp [clockWord,pattern,e] at next ⊢
      exact next
    | true =>
      have o : n%2=1 := h.1
      have ne : n%2≠0 := by omega
      simp [clockWord,pattern,ne] at next ⊢
      exact next

private theorem replay_counts_scale {f g : Form} {w : List Bool} (h : replay f w=some g) :
    2^countEven w.length f.offset * g.slope = 3^countOdd w.length f.offset * f.slope := by
  have follow := replay_follows h 0
  simp only [Form.eval,Nat.mul_zero,Nat.zero_add] at follow
  have r : replay f (clockWord w.length f.offset)=some g := (follows_clockWord follow) ▸ h
  rcases f with ⟨s,n⟩
  exact replay_clockWord_exact_output_slope r

/-- A shared affine endpoint transfers the source's ternary
divisibility and adds the difference in actual odd-step counts.
No assumptions on either search budget are needed. -/
theorem shared_replay_transfers_triadic_phase {f w z : Form} {left right : List Bool} {p : Nat}
    (hl : replay f left=some z) (hr : replay w right=some z) (phase : 3^p ∣ w.slope) :
    3^(countOdd right.length w.offset+p-countOdd left.length f.offset) ∣ f.slope := by
  let a := countOdd left.length f.offset
  let b := countOdd right.length w.offset+p
  let e := countEven left.length f.offset
  let d := countEven right.length w.offset
  by_cases le : b ≤ a
  · simp only [show countOdd right.length w.offset+p-countOdd left.length f.offset=0 by
      exact Nat.sub_eq_zero_of_le le,pow_zero,one_dvd]
  obtain ⟨u,phase⟩ := phase
  have L : 2^e*z.slope=3^a*f.slope := replay_counts_scale hl
  have R : 2^d*z.slope=3^b*u := by
    have h := replay_counts_scale hr
    rw [phase] at h
    simpa only [b,pow_add,Nat.mul_assoc] using h
  have cross : 3^a*(2^d*f.slope)=3^b*(2^e*u) := calc
    _ = 2^d*(2^e*z.slope) := by rw [L]; ring
    _ = 2^e*(2^d*z.slope) := by ring
    _ = _ := by rw [R]; ring
  have bp : b=a+(b-a) := by omega
  have cancel : 2^d*f.slope=3^(b-a)*(2^e*u) := by
    have h : 3^a*(2^d*f.slope)=3^a*(3^(b-a)*(2^e*u)) := by
      conv_rhs => rw [← Nat.mul_assoc,← pow_add,← bp]
      exact cross
    exact Nat.eq_of_mul_eq_mul_left (by positivity) h
  have co : Nat.Coprime (3^(b-a)) (2^d) :=
    Nat.coprime_pow_primes _ _ (by decide) (by decide) (by decide)
  exact co.dvd_of_dvd_mul_left ⟨2^e*u,cancel⟩

theorem shared_replay_forces_triadic_phase {f w z : Form} {left right : List Bool}
    (hl : replay f left=some z) (hr : replay w right=some z) :
    3^(countOdd right.length w.offset-countOdd left.length f.offset) ∣ f.slope := by
  simpa only [Nat.add_zero] using shared_replay_transfers_triadic_phase hl hr (p:=0)
    (by simp : 3^0 ∣ w.slope)

/-- No unrestricted natural affine parameter can avoid the zero
ternary phase unless the source slope is a multiple of three. -/
theorem uniform_retained_source_requires_triadic_stride (w : Form)
    (retained : ∀ q, w.eval q%3≠0) : 3∣w.slope := by
  have h0 := retained 0
  have h1 := retained 1
  have h2 := retained 2
  simp only [Form.eval,Nat.mul_zero,Nat.zero_add,Nat.mul_one] at h0 h1 h2
  rw [Nat.add_mod w.slope] at h1
  rw [Nat.add_mod (w.slope*2), Nat.mul_mod w.slope, show (2:Nat)%3=2 by decide] at h2
  apply Nat.dvd_of_mod_eq_zero
  have hs : w.slope%3=0 ∨ w.slope%3=1 ∨ w.slope%3=2 := by omega
  have ht : w.offset%3=1 ∨ w.offset%3=2 := by omega
  rcases hs with hs|hs|hs
  · exact hs
  all_goals (rcases ht with ht|ht <;> simp [hs,ht] at h1 h2)

/-- Requiring a uniform source tag carries an extra factor of three
when the two words have the same odd count. This does not prohibit a
conditional certificate on a specific ternary phase. -/
theorem equal_odd_counts_retained_source_requires_triadic_phase
    {f w z : Form} {left right : List Bool}
    (hl : replay f left=some z) (hr : replay w right=some z)
    (eq : countOdd right.length w.offset=countOdd left.length f.offset)
    (retained : 3∣w.slope) : 3∣f.slope := by
  have h := shared_replay_transfers_triadic_phase hl hr (p:=1) (by simpa using retained)
  rwa [eq,show countOdd left.length f.offset+1-countOdd left.length f.offset=1 by omega,pow_one] at h

/-- The excess-odd exponent can always be achieved for equal slopes
of the output forms. The separate inequality between input slopes is
still necessary to certify strict ordering for all parameters. -/
def phaseTightLift (x w a b : Nat) : Certificate :=
  let A := countOdd a x
  let B := countOdd b w
  ⟨⟨2^(countEven a x+1)*3^(B-A),x⟩,
   ⟨2^(countEven b w+1)*3^(A-B),w⟩,clockWord a x,clockWord b w⟩

theorem phase_tight_lift_replays {x w a b : Nat} (meet : citer a x=citer b w) :
    ∃ z, replay (phaseTightLift x w a b).large (phaseTightLift x w a b).left=some z ∧
      replay (phaseTightLift x w a b).small (phaseTightLift x w a b).right=some z := by
  let A := countOdd a x
  let B := countOdd b w
  let g : Form := ⟨2*3^(max A B),citer a x⟩
  refine ⟨g,?_⟩
  have l := replay_clockWord_even_scaled a x (3^(B-A))
  have r := replay_clockWord_even_scaled b w (3^(A-B))
  have e₁ : A+(B-A)=max A B := by omega
  have e₂ : B+(A-B)=max A B := by omega
  rw [Nat.mul_assoc,← pow_add,e₁] at l
  rw [Nat.mul_assoc,← pow_add,e₂,← meet] at r
  exact ⟨l,r⟩

theorem phase_tight_lift_checked {x w a b : Nat} (pos : 0<w) (less : w<x) (clocks : a≠b)
    (meet : citer a x=citer b w)
    (order : (phaseTightLift x w a b).small.slope ≤ (phaseTightLift x w a b).large.slope) :
    (phaseTightLift x w a b).check=true := by
  obtain ⟨z,l,r⟩ := phase_tight_lift_replays meet
  unfold Certificate.check
  simp only [Bool.and_eq_true,decide_eq_true_eq,l,r]
  refine ⟨⟨pos,less,order,?_⟩,trivial⟩
  simpa only [phaseTightLift,clockWord_length] using clocks

theorem phase_tight_lift_has_exact_exponent (x w a b : Nat) :
    let d := countOdd b w-countOdd a x
    3^d ∣ (phaseTightLift x w a b).large.slope ∧
      ¬3^(d+1) ∣ (phaseTightLift x w a b).large.slope := by
  dsimp only [phaseTightLift]
  let d := countOdd b w-countOdd a x
  let e := countEven a x+1
  change 3^d ∣ 2^e*3^d ∧ ¬3^(d+1) ∣ 2^e*3^d
  refine ⟨⟨2^e,by ac_rfl⟩,?_⟩
  intro h
  have h' : 3^d*3 ∣ 3^d*2^e := by simpa only [pow_succ,Nat.mul_comm (2^e)] using h
  have third : 3 ∣ (2:Nat)^e := Nat.dvd_of_mul_dvd_mul_left (by positivity) h'
  have co : Nat.Coprime 3 (2^e) := (show Nat.Coprime 3 2 by decide).pow_right e
  exact (by decide : ¬3∣1) (co.dvd_of_dvd_mul_left (show 3 ∣ 2^e*1 by simpa using third))

/-- The previous odd-clock bound and the slope law together rule out
any purely dyadic whole-class certificate at an alternating
checkpoint, even if both replay budgets are unlimited. -/
theorem alternating_checkpoint_requires_triadic_phase {c : Certificate} {k : Nat}
    (ok : c.check=true) (shape : 2^(k+1) ∣ c.large.offset+1)
    (within : c.left.length≤2*k+1) : 3 ∣ c.large.slope := by
  obtain ⟨_,smaller,_,meet⟩ := c.sound ok 0
  simp only [Form.eval,Nat.mul_zero,Nat.zero_add] at smaller meet
  have strict := odd_clock_strict_at_alternating_checkpoint shape within smaller meet.symm
  have leftOdd := (alternating_prefix_saturates shape within).1
  rw [← leftOdd] at strict
  unfold Certificate.check at ok
  simp only [Bool.and_eq_true] at ok
  have paths := ok.2
  cases hL : replay c.large c.left with
  | none => simp [hL] at paths
  | some z =>
    cases hR : replay c.small c.right with
    | none => simp [hL,hR] at paths
    | some v =>
      simp only [hL,hR,decide_eq_true_eq] at paths
      subst v
      have hd := shared_replay_forces_triadic_phase hL hR
      have one : 1 ≤ countOdd c.right.length c.small.offset-countOdd c.left.length c.large.offset := by omega
      exact dvd_trans (by simpa only [pow_one] using Nat.pow_dvd_pow 3 one) hd

/-- A fixed pair can meet at the zero checkpoint of an arbitrarily
long alternating prefix, in contrast with every purely binary
whole-class replay. One ternary digit is necessary and sufficient
for lifting this particular meeting. -/
theorem alternating_phase_sharp_family (k : Nat) :
    ∃ x w : Nat, 2^(k+1)∣x+1 ∧ 0<w ∧ w<x ∧ w%2=1 ∧ w%3≠0 ∧
      citer 2 w=x ∧ (phaseTightLift x w 0 2).check=true ∧
      3 ∣ (phaseTightLift x w 0 2).large.slope ∧
      ¬9 ∣ (phaseTightLift x w 0 2).large.slope := by
  let p := 2^(k+1)
  have h : 0<p := by dsimp [p]; positivity
  let x := 9*p-1
  let w := 6*p-1
  have wo : w%2=1 := by dsimp [w]; omega
  have first : collatz w=2*x := by rw [collatz_odd wo]; dsimp [x,w]; omega
  have second : collatz (2*x)=x := by rw [collatz_even (by omega)]; omega
  have meet : citer 2 w=x := by
    change collatz (collatz w)=x
    rw [first,second]
  have oc : countOdd 2 w=1 := by
    have ne : w%2≠0 := by omega
    simp only [countOdd,ite_eq_right ne,first,show (2*x)%2=0 by omega,ite_true]
  have ec : countEven 2 w=1 := by have h := count_add w 2; omega
  have ord : (phaseTightLift x w 0 2).small.slope ≤ (phaseTightLift x w 0 2).large.slope := by
    change 2^(countEven 2 w+1)*3^(0-countOdd 2 w) ≤ 2*3^countOdd 2 w
    rw [oc,ec]
    decide
  have exactPhase := phase_tight_lift_has_exact_exponent x w 0 2
  change 3^(countOdd 2 w-0) ∣ _ ∧ ¬3^(countOdd 2 w-0+1) ∣ _ at exactPhase
  rw [oc] at exactPhase
  have hp : p∣x+1 := ⟨9,by dsimp [x]; omega⟩
  refine ⟨x,w,hp,by dsimp [w]; omega,by dsimp [w,x]; omega,wo,by dsimp [w]; omega,meet,
    phase_tight_lift_checked (by dsimp [w]; omega) (by dsimp [w,x]; omega) (by decide)
      meet.symm ord,exactPhase⟩

/-- Two synchronized alternating prefixes preserve x=2*w+1.
At the first indicated different branches (x takes OEE, w takes EO)
the two trajectories meet. This is a fixed-source identity, not a
catalogue of pairs. -/
theorem paired_doubling_prefix_meets {j q w : Nat}
    (hw : w+1=2^j*q) (phase : (3^j*q)%4=3) :
    citer (2*j+3) (2*w+1)=citer (2*j+2) w := by
  have hx : (2*w+1)+1=2^j*(2*q) := by rw [← Nat.mul_left_comm,← hw]; omega
  let y := citer (2*j) w
  have sy : y+1=3^j*q := JnextC.citer_two_mul_odd_residue_quotient j w q ⟨q,hw⟩ hw
  have sx := JnextC.citer_two_mul_odd_residue_quotient j (2*w+1) (2*q) ⟨2*q,hx⟩ hx
  rw [← Nat.mul_left_comm,← sy] at sx
  let v := y/2
  have half : y=2*v := by dsimp [v]; omega
  have odd : v%2=1 := by dsimp [v]; omega
  have xend : citer (2*j) (2*w+1)=4*v+1 := by omega
  have halve (u : Nat) : collatz (2*u)=u := by rw [collatz_even (by omega)]; omega
  rw [CollatzLeastCounterexample.citer_add,CollatzLeastCounterexample.citer_add,xend]
  change citer 3 (4*v+1)=citer 2 y
  change collatz (collatz (collatz (4*v+1)))=collatz (collatz y)
  have ox : (4*v+1)%2=1 := by omega
  rw [collatz_odd ox,show 3*(4*v+1)+1=2*(2*(3*v+1)) by ring,
    halve,halve,half,halve,collatz_odd odd]

/-- A binary/ternary intersection chooses the useful phase. In
particular no requirement of source retention is imposed on the
other ternary phases of the same binary cylinder. -/
theorem paired_doubling_phase_covers {n : Nat}
    (bin : n%2048=1535) (tri : n%9=5) : TrunkCovered n := by
  let w := (n-1)/2
  let q := 4*(n/2048)+3
  have div := Nat.div_add_mod n 2048
  rw [bin] at div
  have nx : n=2*w+1 := by dsimp [w]; omega
  have hw : w+1=2^8*q := by
    dsimp [w,q]
    omega
  have phase : (3^8*q)%4=3 := by
    dsimp [q]
    omega
  have meet := paired_doubling_prefix_meets hw phase
  rw [← nx] at meet
  exact trunk_covered_of_actual_meeting (by omega) (by omega) (by dsimp [w]; omega)
    (by dsimp [w]; omega) (by dsimp [w]; omega) meet

def PhaseMixedResidual (n : Nat) : Prop :=
  AdaptiveJoinResidual n ∧ ¬(n%2048=1535 ∧ n%9=5)

theorem reaches_one_iff_phase_mixed_residual :
    (∀ n : Nat, 0<n → ∃ t, citer t n=1) ↔
      ∀ n : Nat, PhaseMixedResidual n → TrunkCovered n := by
  rw [reaches_one_iff_adaptive_join_residual]
  constructor
  · exact fun h n r => h n r.1
  · intro h n r
    by_cases phase : n%2048=1535 ∧ n%9=5
    · exact paired_doubling_phase_covers phase.1 phase.2
    · exact h n ⟨r,phase⟩

/-- Same bin, different three-adic label: the paired source survives
in the first case but is a deleted leaf in the second. -/
theorem paired_doubling_phase_contrast :
    794111%262144=531967%262144 ∧
      794111%9=5 ∧ 531967%9=4 ∧
      citer 19 794111=citer 18 397055 ∧ 397055%3≠0 ∧
      citer 19 531967=citer 18 265983 ∧ 265983%3=0 := by decide

end NecessaryTriadicPhase

section NormalizedPartners

/-- Future coalescence is unchanged by cutting finite prefixes on
either side. The two discarded clocks need not be equal. -/
theorem common_future_iff_after_prefixes (x w p q : Nat) :
    (∃ a b, citer a x = citer b w) ↔
      ∃ a b, citer a (citer p x) = citer b (citer q w) := by
  constructor
  · rintro ⟨a,b,meet⟩
    let more := p+q
    have aeq : p+(a+more-p)=a+more := by dsimp [more]; omega
    have beq : q+(b+more-q)=b+more := by dsimp [more]; omega
    refine ⟨a+more-p,b+more-q,?_⟩
    rw [← CollatzLeastCounterexample.citer_add,← CollatzLeastCounterexample.citer_add,aeq,beq]
    calc
      citer (a+more) x = citer more (citer a x) := CollatzLeastCounterexample.citer_add _ _ _
      _ = citer more (citer b w) := congrArg (citer more) meet
      _ = citer (b+more) w := (CollatzLeastCounterexample.citer_add _ _ _).symm
  · rintro ⟨a,b,meet⟩
    exact ⟨p+a,q+b,by simpa only [CollatzLeastCounterexample.citer_add] using meet⟩

/-- For the fixed canonical partner obtained by removing d factors of
two from x+1, the full common-future obligation is exactly the
obligation for (3^d Y-1, Y-1), where Y=3^j q. If q is odd, these
are the first even states of the folded odd prefixes. -/
theorem normalized_partner_common_future_iff {x w j d q : Nat}
    (hx : x+1=2^(j+d)*q) (hw : w+1=2^j*q) :
    (∃ a b, citer a x=citer b w) ↔
      ∃ a b, citer a (3^d*(3^j*q)-1)=citer b (3^j*q-1) := by
  have xend := JnextC.citer_two_mul_odd_residue_quotient (j+d) x q ⟨q,hx⟩ hx
  have wend := JnextC.citer_two_mul_odd_residue_quotient j w q ⟨q,hw⟩ hw
  rw [pow_add,show (3:Nat)^j*3^d*q=3^d*(3^j*q) by ring] at xend
  have xval : citer (2*(j+d)) x=3^d*(3^j*q)-1 := by omega
  have wval : citer (2*j) w=3^j*q-1 := by omega
  simpa only [xval,wval] using common_future_iff_after_prefixes x w (2*(j+d)) (2*j)

private theorem two_pow_mod_three (d : Nat) :
    2^d%3 = if d%2=0 then 1 else 2 := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [pow_succ,Nat.mul_mod,ih]
    by_cases e : d%2=0
    · simp [e,show (d+1)%2≠0 by omega]
    · simp [e,show (d+1)%2=0 by omega]

/-- The retained label is read from the removed depth, independently
of all future orbit behavior. At x mod 3 = 1, odd depths delete the
canonical partner and even depths retain it. -/
theorem canonical_partner_retained_iff {x w d : Nat}
    (eq : x+1=2^d*(w+1)) (nt : x%3≠0) :
    w%3≠0 ↔ x%3=2 ∨ d%2=0 := by
  have mod : (x+1)%3=(2^d*(w+1))%3 := congrArg (·%3) eq
  rw [Nat.mul_mod, two_pow_mod_three, Nat.add_mod w] at mod
  by_cases e : d%2=0
  · simp [e] at mod ⊢
    omega
  · have wr : w%3=0 ∨ w%3=1 ∨ w%3=2 := by omega
    rcases wr with wr|wr|wr <;> simp [e,wr] at mod ⊢ <;> omega

/-- Lift any normalized rendezvous to a smaller, retained source in
the Josephus trunk, with the same fixed x we started with. -/
theorem normalized_partner_covers {x w j d q : Nat}
    (hx : x+1=2^(j+d)*q) (hw : w+1=2^j*q) (jp : 0<j) (dp : 0<d)
    (nt : x%3≠0) (tag : x%3=2 ∨ d%2=0)
    (meet : ∃ a b, citer a (3^d*(3^j*q)-1)=citer b (3^j*q-1)) :
    TrunkCovered x := by
  have eq : x+1=2^d*(w+1) := by rw [hx,hw,pow_add]; ring
  have gain : 2≤(2:Nat)^d :=
    Nat.pow_le_pow_right (by decide : 0<(2:Nat)) dp
  have growth := Nat.mul_le_mul_right (w+1) gain
  obtain ⟨a,b,rendezvous⟩ := (normalized_partner_common_future_iff hx hw).2 meet
  have sides : w%2=1 ∧ x%2=1 := by
    cases j with
    | zero => omega
    | succ j =>
      rw [pow_succ,show 2^j*2*q=2*(2^j*q) by ring] at hw
      have xe : x+1=2*(2^d*(2^j*q)) := by rw [eq,hw]; ring
      omega
  exact trunk_covered_of_actual_meeting sides.2 nt sides.1
    ((canonical_partner_retained_iff eq nt).2 tag) (by omega) rendezvous

/-- Three shape-level quarter-partner rules obtained in the
normalized variables, so the original alternating lengths are not
part of their certificates. -/
private theorem normalized_quarter_tails {Y : Nat}
    (phase : Y%256=147 ∨ Y%512=79 ∨ Y%512=211) :
    ∃ a b, citer a (9*Y-1)=citer b (Y-1) := by
  have certify (m r Y : Nat) (hr : Y%m=r) {L R : List Bool} {F : Form}
      (hL : replay ⟨9*m,9*r-1⟩ L=some F) (hR : replay ⟨m,r-1⟩ R=some F)
      (pos : 0<r) : ∃ a b, citer a (9*Y-1)=citer b (Y-1) := by
    have e := Nat.div_add_mod Y m
    rw [hr] at e
    have evalL : (⟨9*m,9*r-1⟩ : Form).eval (Y/m)=9*Y-1 := by
      change 9*m*(Y/m)+(9*r-1)=9*Y-1
      rw [Nat.mul_assoc]
      omega
    have evalR : (⟨m,r-1⟩ : Form).eval (Y/m)=Y-1 := by change m*(Y/m)+(r-1)=Y-1; omega
    exact ⟨L.length,R.length,
      (by simpa only [evalL,evalR] using (replay_sound hL (Y/m)).trans (replay_sound hR (Y/m)).symm)⟩
  rcases phase with h|h|h
  · exact certify 256 147 Y h (L:=word "010000001") (R:=word "01001010100")
      (F:=⟨162,94⟩) (by decide) (by decide) (by decide)
  · exact certify 512 79 Y h (L:=word "01010000001") (R:=word "0101010010100")
      (F:=⟨486,76⟩) (by decide) (by decide) (by decide)
  · exact certify 512 211 Y h (L:=word "01000001001") (R:=word "0100101010100")
      (F:=⟨486,202⟩) (by decide) (by decide) (by decide)

/-- Computable maximal factor of two, with a caller-supplied bound.
On a positive input the returned odd quotient marks the maximal cut. -/
def normalizedShift (x : Nat) : Nat → Nat × Nat
  | 0 => (0,x)
  | fuel+1 => if x%2=0 then
      let s := normalizedShift (x/2) fuel
      (s.1+1,s.2)
    else (0,x)

theorem normalized_shift_factor (x fuel : Nat) :
    x=2^(normalizedShift x fuel).1*(normalizedShift x fuel).2 := by
  induction fuel generalizing x with
  | zero => simp [normalizedShift]
  | succ fuel ih =>
    rw [normalizedShift]
    split
    · simp only [pow_succ]
      have e := ih (x/2)
      rw [Nat.mul_comm _ 2,Nat.mul_assoc,← e]
      omega
    · simp

def NormalizedPartnerHit (n : Nat) : Prop :=
  let (k,q) := normalizedShift (n+1) 18
  (1<k ∧ (3^(k-1)*q)%4=3 ∧ n%9=5) ∨
    (2<k ∧ let Y := 3^(k-2)*q
      Y%256=147 ∨ Y%512=79 ∨ Y%512=211) ∧ n%3≠0

theorem normalized_partner_hit_covers {n : Nat} (hit : NormalizedPartnerHit n) :
    TrunkCovered n := by
  have shape := normalized_shift_factor (n+1) 18
  unfold NormalizedPartnerHit at hit
  generalize h : normalizedShift (n+1) 18 = pair at hit shape
  obtain ⟨k,q⟩ := pair
  dsimp only at hit shape
  rcases hit with ⟨hk,phase,tri⟩|⟨⟨hk,phase⟩,tri⟩
  · let j := k-1
    let w := 2^j*q-1
    have ke : k=j+1 := by dsimp [j]; omega
    have wshape : w+1=2^j*q := by
      dsimp [w]
      rw [ke,pow_succ,show 2^j*2*q=2*(2^j*q) by ring] at shape
      omega
    have nx : n=2*w+1 := by rw [ke,pow_succ,show 2^j*2*q=2*(2^j*q) by ring,← wshape] at shape; omega
    have meeting := paired_doubling_prefix_meets wshape phase
    rw [← nx] at meeting
    have wo : w%2=1 := by
      have jpos : 0<j := by dsimp [j]; omega
      obtain ⟨j',je⟩ : ∃ j', j=j'+1 := ⟨j-1,by omega⟩
      rw [je,pow_succ,show 2^j'*2*q=2*(2^j'*q) by ring] at wshape
      omega
    have wt : w%3≠0 := by omega
    exact trunk_covered_of_actual_meeting (by omega) (by omega) wo wt (by omega) meeting
  · let j := k-2
    let w := 2^j*q-1
    have ke : k=j+2 := by dsimp [j]; omega
    have wshape : w+1=2^j*q := by
      dsimp [w]
      rw [ke,pow_add,show 2^j*2^2*q=4*(2^j*q) by ring] at shape
      omega
    exact normalized_partner_covers (d:=2) (by rwa [← ke]) wshape (by dsimp [j]; omega)
      (by decide) tri (Or.inr rfl) (normalized_quarter_tails phase)

def NormalizedPartnerResidual (n : Nat) : Prop := PhaseMixedResidual n ∧ ¬NormalizedPartnerHit n

theorem reaches_one_iff_normalized_partner_residual :
    (∀ n : Nat, 0<n → ∃ t, citer t n=1) ↔
      ∀ n : Nat, NormalizedPartnerResidual n → TrunkCovered n := by
  rw [reaches_one_iff_phase_mixed_residual]
  constructor
  · exact fun h n r => h n r.1
  · intro h n r
    by_cases hit : NormalizedPartnerHit n
    · exact normalized_partner_hit_covers hit
    · exact h n ⟨r,hit⟩

/-- Changing the depth is not cosmetic: the half-partner is deleted,
while the quarter-partner meets before the initial seed descends. -/
theorem normalized_quarter_partner_example :
    NormalizedPartnerHit 183295 ∧
      (183295+1)/2-1=91647 ∧ 91647%3=0 ∧
      (183295+1)/4-1=45823 ∧ 45823%3=1 ∧
      citer 29 183295=743188 ∧ citer 27 45823=743188 ∧
      ∀ t≤29, 183295≤citer t 183295 := by
  refine ⟨by unfold NormalizedPartnerHit; decide,by decide,by decide,by decide,
    by decide,by decide,by decide,?_⟩
  intro t within
  have h : (List.range 30).all (fun t => decide (183295≤citer t 183295))=true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h t (List.mem_range.mpr (by omega)))

end NormalizedPartners

section RetainedSourceRepair

private theorem odd_tail_of_retained {y : Nat} (pos : 0<y) (tag : y%3≠0) :
    ∃ t v, citer t y=v ∧ v≤y ∧ v%2=1 ∧ v%3≠0 := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    rcases Nat.mod_two_eq_zero_or_one y with even|odd
    · obtain ⟨t,v,hit,hi,vo,vt⟩ :=
        ih (y/2) (by omega) (by omega) (by omega)
      refine ⟨t+1,v,?_,by omega,vo,vt⟩
      rwa [citer_first,collatz_even even]
    · exact ⟨0,y,rfl,le_rfl,odd,tag⟩

/-- A smaller odd source can be replaced by a later retained source
if its first odd step followed by halvings safely stays below the
starting seed. One halving suffices when 3w+1<2x; two suffice in
the w≡1 mod 4 case. The original meeting may be before the repair. -/
theorem trunk_covered_of_repairable_source {x w a b : Nat}
    (xo : x%2=1) (xt : x%3≠0) (wo : w%2=1) (small : w<x)
    (safe : w%3≠0 ∨ 3*w+1<2*x ∨ w%4=1) (meet : citer a x=citer b w) :
    TrunkCovered x := by
  have accept (k y : Nat) (hit : citer k w=y) (pos : 0<y) (lt : y<x) (tag : y%3≠0) :
      TrunkCovered x := by
    obtain ⟨t,v,arrive,hi,vo,vt⟩ := odd_tail_of_retained pos tag
    have finish : citer (k+t) w=v := by
      rwa [CollatzLeastCounterexample.citer_add,hit]
    obtain ⟨i,j,same⟩ := (common_future_iff_after_prefixes x w 0 (k+t)).1 ⟨a,b,meet⟩
    rw [finish] at same
    exact trunk_covered_of_actual_meeting xo xt vo vt (hi.trans_lt lt) same
  rcases safe with wt|bound|four
  · exact trunk_covered_of_actual_meeting xo xt wo wt small meet
  · have step2 : citer 2 w=(3*w+1)/2 := by
      change collatz (collatz w)=_
      rw [collatz_odd wo, collatz_even (by omega)]
    exact accept 2 _ step2 (by omega) (by omega) (by omega)
  · have step2 : citer 2 w=(3*w+1)/2 := by
      change collatz (collatz w)=_
      rw [collatz_odd wo,collatz_even (by omega)]
    have step3 : citer 3 w=(3*w+1)/4 := by
      change collatz (citer 2 w)=_
      rw [step2,collatz_even (by omega)]
      omega
    exact accept 3 _ step3 (by omega) (by omega) (by omega)

/-- No ternary label on the canonical partner is needed if its
normalized rendezvous is known. Advancing it past the deleted leaf
always stays below the fixed target: d≥1 makes w at most half as
large after shifting both seeds by one. -/
theorem normalized_partner_repair_covers {x w j d q : Nat}
    (hx : x+1=2^(j+d)*q) (hw : w+1=2^j*q) (jp : 0<j) (dp : 0<d)
    (xt : x%3≠0)
    (meet : ∃ a b, citer a (3^d*(3^j*q)-1)=citer b (3^j*q-1)) :
    TrunkCovered x := by
  have eq : x+1=2^d*(w+1) := by rw [hx,hw,pow_add]; ring
  have gain : 2≤(2:Nat)^d := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) dp
  have growth := Nat.mul_le_mul_right (w+1) gain
  have jpos : j-1+1=j := by omega
  have dpos : d-1+1=d := by omega
  have we : w+1 = 2*(2^(j-1)*q) := by
    rw [hw, show (2:Nat)^j=2^(j-1)*2 by rw [← pow_succ,jpos]]
    ring
  have xe : x+1 = 2*(2^(d-1)*(w+1)) := by
    rw [eq, show (2:Nat)^d=2^(d-1)*2 by rw [← pow_succ,dpos]]
    ring
  obtain ⟨a,b,join⟩ := (normalized_partner_common_future_iff hx hw).2 meet
  exact trunk_covered_of_repairable_source (by omega) xt (by omega) (by omega)
    (Or.inr (Or.inl (by omega))) join

/-- The half-partner needs no extra ternary phase. The only remaining
ternary assumption is the retained label of the target itself. -/
def HalfRepairHit (n : Nat) : Prop :=
  let (k,q) := normalizedShift (n+1) 18
  1<k ∧ (3^(k-1)*q)%4=3 ∧ n%3≠0

theorem half_repair_hit_covers {n : Nat} (hit : HalfRepairHit n) : TrunkCovered n := by
  have shape := normalized_shift_factor (n+1) 18
  unfold HalfRepairHit at hit
  generalize h : normalizedShift (n+1) 18 = pair at hit shape
  obtain ⟨k,q⟩ := pair
  dsimp only at hit shape
  obtain ⟨hk,phase,tag⟩ := hit
  let j := k-1
  let w := 2^j*q-1
  have ke : k=j+1 := by dsimp [j]; omega
  have wshape : w+1=2^j*q := by
    dsimp [w]
    rw [ke,pow_succ,show 2^j*2*q=2*(2^j*q) by ring] at shape
    omega
  have nx : n=2*w+1 := by
    rw [ke,pow_succ,show 2^j*2*q=2*(2^j*q) by ring,← wshape] at shape
    omega
  have wo : w%2=1 := by
    obtain ⟨j',je⟩ : ∃ j', j=j'+1 := ⟨j-1,by dsimp [j]; omega⟩
    rw [je,pow_succ,show 2^j'*2*q=2*(2^j'*q) by ring] at wshape
    omega
  have meeting := paired_doubling_prefix_meets wshape phase
  rw [← nx] at meeting
  exact trunk_covered_of_repairable_source (by omega) tag wo (by omega)
    (Or.inr (Or.inl (by omega))) meeting

def RepairedPartnerResidual (n : Nat) : Prop := NormalizedPartnerResidual n ∧ ¬HalfRepairHit n

theorem reaches_one_iff_repaired_partner_residual :
    (∀ n : Nat, 0<n → ∃ t, citer t n=1) ↔
      ∀ n : Nat, RepairedPartnerResidual n → TrunkCovered n := by
  rw [reaches_one_iff_normalized_partner_residual]
  constructor
  · exact fun h n r => h n r.1
  · intro h n r
    by_cases hit : HalfRepairHit n
    · exact half_repair_hit_covers hit
    · exact h n ⟨r,hit⟩

/-- The deleted half-partner of 531967 can be replaced by its
retained descendant. In contrast, the immediate odd descendant of
27 equals 41 itself, so arbitrary deleted sources cannot be repaired
strictly below the target by the same first block. -/
theorem retained_repair_and_boundary_examples :
    265983%3=0 ∧ citer 2 265983=398975 ∧
      398975<531967 ∧ 398975%2=1 ∧ 398975%3≠0 ∧
      citer 19 531967=citer 16 398975 ∧
      ¬NormalizedPartnerHit 531967 ∧ HalfRepairHit 531967 ∧
      27<41 ∧ 27%3=0 ∧ citer 2 27=41 := by
  unfold NormalizedPartnerHit HalfRepairHit
  decide

end RetainedSourceRepair

end JosephusTrunkReplay

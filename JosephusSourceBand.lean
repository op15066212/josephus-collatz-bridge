import JosephusPeakBridge
import CircleReduction
/-! The exact obstruction to the short repair of a raw smaller source.
No convergence assumption is used in the transport to the retained graph. -/
namespace JosephusSourceBand

open CollatzIterate JosephusPeakBridge

/-- These are the only sources for which the first odd block need
not land at a strictly smaller retained odd vertex. -/
def HighDeletedSource (x w : Nat) : Prop :=
  w%12=3 ∧ 2*x≤3*w+1

private theorem advance_first (t w : Nat) : citer (t+1) w=citer t (collatz w) := by
  rw [citer,citer_comm]

private theorem odd_tail {y : Nat} (pos : 0<y) :
    ∃ t v, citer t y=v ∧ v≤y ∧ v%2=1 ∧ (y%3≠0 → v%3≠0) := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    rcases Nat.mod_two_eq_zero_or_one y with even|odd
    · obtain ⟨t,v,hit,hi,vo,vt⟩ := ih (y/2) (by omega) (by omega)
      refine ⟨t+1,v,?_,by omega,vo,fun h => vt (by omega)⟩
      rwa [advance_first,collatz_even even]
    · exact ⟨0,y,rfl,le_rfl,odd,id⟩

private theorem odd_source_with_margin {x w : Nat} (wo : w%2=1) (small : w<x)
    (safe : w%3≠0 ∨ 3*w+1<2*x ∨ w%4=1) :
    ∃ k v, citer k w=v ∧ v<x ∧ v%2=1 ∧ v%3≠0 := by
  have accept (s y : Nat) (arrive : citer s w=y) (pos : 0<y) (lt : y<x) (tag : y%3≠0) :
      ∃ k v, citer k w=v ∧ v<x ∧ v%2=1 ∧ v%3≠0 := by
    obtain ⟨t,v,hit,hi,vo,vt⟩ := odd_tail pos
    exact ⟨s+t,v,by rwa [CollatzLeastCounterexample.citer_add,arrive],hi.trans_lt lt,vo,vt tag⟩
  have step2 : citer 2 w=(3*w+1)/2 := by
    change collatz (collatz w)=_
    rw [collatz_odd wo,collatz_even (by omega)]
  rcases safe with tag|bound|four
  · exact ⟨0,w,rfl,small,wo,tag⟩
  · exact accept 2 _ step2 (by omega) (by omega) (by omega)
  · have step3 : citer 3 w=(3*w+1)/4 := by
      change collatz (citer 2 w)=_
      rw [step2,collatz_even (by omega)]
      omega
    exact accept 3 _ step3 (by omega) (by omega) (by omega)

/-- A positive smaller source outside the high deleted band has a
smaller retained odd descendant. Even sources automatically have a
margin: their first odd state is at most half the source. -/
theorem outside_band_has_smaller_retained_tail {x w : Nat}
    (pos : 0<w) (small : w<x) (safe : ¬HighDeletedSource x w) :
    ∃ k v, citer k w=v ∧ v<x ∧ v%2=1 ∧ v%3≠0 := by
  rcases Nat.mod_two_eq_zero_or_one w with even|odd
  · obtain ⟨t,u,arrive,ule,uo,_⟩ := odd_tail (y:=w/2) (by omega)
    obtain ⟨k,v,hit,lt,vo,vt⟩ := odd_source_with_margin uo (by omega : u<x)
      (Or.inr (Or.inl (by omega)))
    have shift : citer (t+1) w=u := by rwa [advance_first,collatz_even even]
    exact ⟨t+1+k,v,by rwa [CollatzLeastCounterexample.citer_add,shift],lt,vo,vt⟩
  · apply odd_source_with_margin odd small
    unfold HighDeletedSource at safe
    by_contra! bad
    exact safe ⟨by omega,by omega⟩

/-- A common future survives advancing the source, without requiring
the chosen descendant to precede the original meeting. -/
theorem common_future_with_source_tail {x w a b k v : Nat}
    (meet : citer a x=citer b w) (tail : citer k w=v) :
    citer (a+k) x=citer b v := by
  calc
    _ = citer k (citer a x) := CollatzLeastCounterexample.citer_add _ _ _
    _ = citer k (citer b w) := congrArg (citer k) meet
    _ = citer (b+k) w := (CollatzLeastCounterexample.citer_add _ _ _).symm
    _ = citer (k+b) w := by rw [Nat.add_comm b k]
    _ = _ := by rw [CollatzLeastCounterexample.citer_add,tail]

theorem raw_source_outside_band_covers {x w a b : Nat}
    (xo : x%2=1) (xt : x%3≠0) (pos : 0<w) (small : w<x)
    (safe : ¬HighDeletedSource x w) (meet : citer a x=citer b w) : TrunkCovered x := by
  obtain ⟨k,v,tail,lt,vo,vt⟩ := outside_band_has_smaller_retained_tail pos small safe
  exact trunk_covered_of_actual_meeting xo xt vo vt lt (common_future_with_source_tail meet tail)

/-- The search can admit raw sources and exclude only an explicit
interval and residue. This is an exact reformulation of the retained
graph obligation, not a statement that a witness always exists. -/
theorem trunk_covered_iff_raw_source_outside_band {x : Nat}
    (xo : x%2=1) (xt : x%3≠0) :
    TrunkCovered x ↔ ∃ w a b, 0<w ∧ w<x ∧ ¬HighDeletedSource x w ∧ citer a x=citer b w := by
  constructor
  · rintro ⟨H,a,b,eq,smaller,conn⟩
    have peak := (trunk_component_iff_peak_component a b).1 conn
    obtain ⟨s,t,meet,_,_⟩ := (InverseClockChecker.peak_component_iff_common_iterate a.val.val b.val.val).1 peak
    change citer s a.val.val.val=citer t b.val.val.val at meet
    rw [eq] at meet
    refine ⟨b.val.val.val,s,t,b.val.val.property.1,smaller,?_,meet⟩
    have tag : b.val.val.val%3≠0 := b.property
    intro bad
    have h := bad.1
    omega
  · rintro ⟨w,a,b,pos,small,safe,meet⟩
    exact raw_source_outside_band_covers xo xt pos small safe meet

theorem every_smaller_source_of_uncovered_is_high_deleted {x w a b : Nat}
    (xo : x%2=1) (xt : x%3≠0) (uncovered : ¬TrunkCovered x)
    (pos : 0<w) (small : w<x) (meet : citer a x=citer b w) : HighDeletedSource x w := by
  by_contra no
  exact uncovered (raw_source_outside_band_covers xo xt pos small no meet)

/-- This is a global equivalence, with the existence of the raw
source made explicit. Excluding the band is not an existence proof. -/
theorem reaches_one_iff_raw_outside_band_on_trunk :
    (∀ n : Nat, 0<n → ∃ t, citer t n=1) ↔
      ∀ x : Nat, 1<x → x%2=1 → x%3≠0 →
        ∃ w a b, 0<w ∧ w<x ∧ ¬HighDeletedSource x w ∧ citer a x=citer b w := by
  rw [reaches_one_iff_trunk_coverage]
  constructor
  · intro h x big xo xt
    exact (trunk_covered_iff_raw_source_outside_band xo xt).1 (h x big xo xt)
  · intro h x big xo xt
    exact (trunk_covered_iff_raw_source_outside_band xo xt).2 (h x big xo xt)

theorem high_deleted_boundary_example :
    0<27 ∧ 27<41 ∧ HighDeletedSource 41 27 ∧ citer 2 27=41 := by
  unfold HighDeletedSource
  decide

/-- Meeting is transitive even when the two encounters along the
middle trajectory have different clocks. -/
theorem common_future_trans {x w v a b c d : Nat}
    (left : citer a x=citer b w) (right : citer c w=citer d v) :
    citer (a+c) x=citer (d+b) v := by
  calc
    _ = citer c (citer a x) := CollatzLeastCounterexample.citer_add _ _ _
    _ = citer c (citer b w) := congrArg (citer c) left
    _ = citer (b+c) w := (CollatzLeastCounterexample.citer_add _ _ _).symm
    _ = citer (c+b) w := by rw [Nat.add_comm b c]
    _ = citer b (citer c w) := CollatzLeastCounterexample.citer_add _ _ _
    _ = citer b (citer d v) := congrArg (citer b) right
    _ = _ := (CollatzLeastCounterexample.citer_add _ _ _).symm

/-- A high deleted source in this congruence class can be replaced
by a different retained odd source, not by its immediate descendant.
The replacement is smaller than w itself, independently of the
target and the height of the original meeting. -/
theorem mod_sixteen_three_replacement {w : Nat} (phase : w%16=3) :
    ∃ v, v<w ∧ v%2=1 ∧ v%3=1 ∧ citer 5 w=citer 1 v := by
  let q := w/16
  have div := Nat.div_add_mod w 16
  rw [phase] at div
  change 16*q+3=w at div
  let v := 6*q+1
  have e₁ : collatz (16*q+3)=48*q+10 := by rw [collatz_odd (by omega)]; omega
  have e₂ : collatz (48*q+10)=24*q+5 := by rw [collatz_even (by omega)]; omega
  have e₃ : collatz (24*q+5)=72*q+16 := by rw [collatz_odd (by omega)]; omega
  have e₄ : collatz (72*q+16)=36*q+8 := by rw [collatz_even (by omega)]; omega
  have e₅ : collatz (36*q+8)=18*q+4 := by rw [collatz_even (by omega)]; omega
  have e₆ : collatz v=18*q+4 := by dsimp [v]; rw [collatz_odd (by omega)]; omega
  refine ⟨v,by dsimp [v]; omega,by dsimp [v]; omega,by dsimp [v]; omega,?_⟩
  change collatz (collatz (collatz (collatz (collatz w))))=collatz v
  rw [← div,e₁,e₂,e₃,e₄,e₅,e₆]

theorem source_mod_sixteen_three_covers {x w a b : Nat}
    (xo : x%2=1) (xt : x%3≠0) (small : w<x)
    (phase : w%16=3) (meet : citer a x=citer b w) :
    TrunkCovered x := by
  obtain ⟨v,lt,vo,vt,join⟩ := mod_sixteen_three_replacement phase
  exact trunk_covered_of_actual_meeting xo xt vo (by omega) (lt.trans small)
    (common_future_trans meet join)

/-- The original high deleted band loses an entire congruence
class once a different, strictly smaller source may be substituted. -/
def PersistentDeletedBand (x w : Nat) : Prop :=
  HighDeletedSource x w ∧ w%16≠3

theorem trunk_covered_iff_raw_source_outside_persistent_band {x : Nat}
    (xo : x%2=1) (xt : x%3≠0) :
    TrunkCovered x ↔
      ∃ w a b, 0<w ∧ w<x ∧ ¬PersistentDeletedBand x w ∧ citer a x=citer b w := by
  constructor
  · intro cover
    obtain ⟨w,a,b,pos,lt,noband,meet⟩ := (trunk_covered_iff_raw_source_outside_band xo xt).1 cover
    exact ⟨w,a,b,pos,lt,fun h => noband h.1,meet⟩
  · rintro ⟨w,a,b,pos,lt,noband,meet⟩
    by_cases phase : w%16=3
    · exact source_mod_sixteen_three_covers xo xt lt phase meet
    · exact raw_source_outside_band_covers xo xt pos lt (fun h => noband ⟨h,phase⟩) meet

theorem persistent_band_residue_filter {x w : Nat} (h : PersistentDeletedBand x w) :
    w%48=15 ∨ w%48=27 ∨ w%48=39 := by
  have p := h.1.1
  have q := h.2
  omega

theorem reaches_one_iff_raw_outside_persistent_band_on_trunk :
    (∀ n : Nat, 0<n → ∃ t, citer t n=1) ↔
      ∀ x : Nat, 1<x → x%2=1 → x%3≠0 →
        ∃ w a b, 0<w ∧ w<x ∧ ¬PersistentDeletedBand x w ∧ citer a x=citer b w := by
  rw [reaches_one_iff_trunk_coverage]
  constructor
  · intro h x big xo xt
    exact (trunk_covered_iff_raw_source_outside_persistent_band xo xt).1 (h x big xo xt)
  · intro h x big xo xt
    exact (trunk_covered_iff_raw_source_outside_persistent_band xo xt).2 (h x big xo xt)

/-- For the same fixed target, the first odd descendant is too high,
yet a different retained source is already strictly smaller. -/
theorem deleted_source_replacement_boundary_example :
    HighDeletedSource 77 51 ∧ citer 2 51=77 ∧ 77≤77 ∧
      19<51 ∧ 19%3=1 ∧ citer 5 51=citer 1 19 ∧ citer 3 77=citer 5 51 := by
  unfold HighDeletedSource
  decide

/-- Strip a block of paired odd/halving steps, then one more
halving. At the stated phase this endpoint is the odd image of
a retained source. The size comparison is a separate hypothesis. -/
theorem folded_source_replacement {k q w : Nat} (kpos : 0<k)
    (shape : w+1=2^(k+1)*q) (phase : (3^k*q)%4=3)
    (margin : 3^k+2≤2^(k+2)) :
    ∃ v, v<w ∧ v%2=1 ∧ v%3=1 ∧ citer (2*(k+1)+1) w=citer 1 v := by
  let Y := 3^k*q
  let v := (Y-1)/2
  let z := citer (2*(k+1)) w
  have yp : Y%4=3 := phase
  have ve : 2*v+1=Y := by dsimp [v]; omega
  have qpos : 0<q := by
    by_contra! h
    have zero : q=0 := by omega
    simp [zero] at phase
  have ediv : k-1+1=k := by omega
  have yd : Y=3*(3^(k-1)*q) := by
    dsimp [Y]
    rw [show (3:Nat)^k=3^(k-1)*3 by rw [← pow_succ,ediv]]
    ring
  have ze : z+1=3*Y := by
    have h := JnextC.citer_two_mul_odd_residue_quotient (k+1) w q ⟨q,shape⟩ shape
    change z+1=3^(k+1)*q at h
    rw [pow_succ] at h
    calc
      z+1=3^k*3*q := h
      _ = 3*Y := by dsimp [Y]; ring
  have vo : v%2=1 := by omega
  have tag : v%3=1 := by omega
  have bound := Nat.mul_le_mul_right q margin
  rw [Nat.add_mul,show (2:Nat)^(k+2)*q=2*(2^(k+1)*q) by rw [pow_succ]; ring,← shape] at bound
  have smaller : v<w := by change Y+2*q≤2*(w+1) at bound; omega
  refine ⟨v,smaller,vo,tag,?_⟩
  change collatz z=collatz v
  rw [collatz_even (by omega),collatz_odd vo]
  omega

/-- Three dyadic shapes are instances of the same folded identity. -/
def FoldedSourceRepair (w : Nat) : Prop :=
  w%16=3 ∨ w%32=23 ∨ w%64=15

theorem folded_source_shapes_replace {w : Nat} (hit : FoldedSourceRepair w) :
    ∃ v a, v<w ∧ v%2=1 ∧ v%3=1 ∧ citer a w=citer 1 v := by
  have fold (k q : Nat) (h : 0<k) (sh : w+1=2^(k+1)*q)
      (ph : (3^k*q)%4=3) (mar : 3^k+2≤2^(k+2)) :
      ∃ v a, v<w ∧ v%2=1 ∧ v%3=1 ∧ citer a w=citer 1 v := by
    obtain ⟨v,lt,vo,vt,meet⟩ := folded_source_replacement h sh ph mar
    exact ⟨v,_,lt,vo,vt,meet⟩
  rcases hit with h|h|h
  · have dm := Nat.div_add_mod w 16
    rw [h] at dm
    exact fold 1 (4*(w/16)+1) (by decide) (by change w+1=4*(4*(w/16)+1); omega)
      (by change (3*(4*(w/16)+1))%4=3; omega) (by decide)
  · have dm := Nat.div_add_mod w 32
    rw [h] at dm
    exact fold 2 (4*(w/32)+3) (by decide) (by change w+1=8*(4*(w/32)+3); omega)
      (by change (9*(4*(w/32)+3))%4=3; omega) (by decide)
  · have dm := Nat.div_add_mod w 64
    rw [h] at dm
    exact fold 3 (4*(w/64)+1) (by decide) (by change w+1=16*(4*(w/64)+1); omega)
      (by change (27*(4*(w/64)+1))%4=3; omega) (by decide)

def FoldedExceptionalSource (x w : Nat) : Prop :=
  HighDeletedSource x w ∧ ¬FoldedSourceRepair w

theorem trunk_covered_iff_raw_source_outside_folded_band {x : Nat}
    (xo : x%2=1) (xt : x%3≠0) :
    TrunkCovered x ↔
      ∃ w a b, 0<w ∧ w<x ∧ ¬FoldedExceptionalSource x w ∧ citer a x=citer b w := by
  constructor
  · intro cover
    obtain ⟨w,a,b,pos,lt,noband,meet⟩ := (trunk_covered_iff_raw_source_outside_band xo xt).1 cover
    exact ⟨w,a,b,pos,lt,fun h => noband h.1,meet⟩
  · rintro ⟨w,a,b,pos,lt,noband,meet⟩
    by_cases phase : FoldedSourceRepair w
    · obtain ⟨v,j,vlt,vo,vt,join⟩ := folded_source_shapes_replace phase
      exact trunk_covered_of_actual_meeting xo xt vo (by omega) (vlt.trans lt)
        (common_future_trans meet join)
    · exact raw_source_outside_band_covers xo xt pos lt (fun h => noband ⟨h,phase⟩) meet

/-- Past the first three lengths the same candidate cannot be
strictly smaller than the original source. This does not rule out
longer words or a different way of reaching a smaller source. -/
theorem folded_source_long_margin_fails {w q k : Nat} (long : 4≤k)
    (shape : w+1=2^(k+1)*q) :
    w ≤ (3^k*q-1)/2 := by
  have power (i : Nat) : (2:Nat)^(i+4+2) ≤ 3^(i+4) := by
    induction i with
    | zero => decide
    | succ i ih =>
      calc
        _ = (2:Nat)^(i+4+2)*2 := by
          rw [show i+1+4+2=(i+4+2)+1 by omega]
          exact pow_succ _ _
        _ ≤ 3^(i+4)*2 := Nat.mul_le_mul_right 2 ih
        _ ≤ 3^(i+4)*3 := by omega
        _ = _ := by
          rw [show i+1+4=(i+4)+1 by omega]
          exact (pow_succ _ _).symm
  have p := power (k-4)
  rw [show k-4+4=k by omega] at p
  have b := Nat.mul_le_mul_right q p
  rw [show (2:Nat)^(k+2)*q=2*(2^(k+1)*q) by rw [pow_succ]; ring,← shape] at b
  omega

/-- A positive test at the boundary of the former high band. The
first odd descendant of 87 is too large, but the folded source 49
is retained. In the next length the candidate is no longer small. -/
theorem folded_source_examples :
    HighDeletedSource 131 87 ∧ citer 2 87=131 ∧
      citer 7 87=citer 1 49 ∧ 49<87 ∧ 49%3=1 ∧
      95≤(3^4*3-1)/2 := by
  unfold HighDeletedSource
  decide

/-- At the fourth folded length the new source need not be below w,
but it can still be below the fixed target x. -/
def FourthFoldRepair (x w : Nat) : Prop :=
  w%128=95 ∧ (81*((w+1)/32)-1)/2<x

theorem fourth_fold_meeting {x w : Nat} (repair : FourthFoldRepair x w) :
    ∃ v, v<x ∧ v%2=1 ∧ v%3=1 ∧ citer 11 w=citer 1 v := by
  rcases repair with ⟨phase,bound⟩
  let q := (w+1)/32
  let v := (81*q-1)/2
  have div := Nat.div_add_mod w 128
  rw [phase] at div
  have shape : w+1=32*q := by dsimp [q]; omega
  have ph : (81*q)%4=3 := by dsimp [q]; omega
  have end10 : citer 10 w+1=243*q :=
    JnextC.citer_two_mul_odd_residue_quotient 5 w q ⟨q,shape⟩ shape
  have hr : 2*v+1=81*q := by dsimp [v]; omega
  have vo : v%2=1 := by omega
  have vt : v%3=1 := by omega
  have even : citer 10 w%2=0 := by omega
  refine ⟨v,bound,vo,vt,?_⟩
  change collatz (citer 10 w)=collatz v
  rw [collatz_even even,collatz_odd vo]
  omega

/-- From five on, the same folded formula cannot improve the
target within the high deleted band. -/
theorem folded_candidate_ge_target_of_high_band {k q w x : Nat}
    (long : 5≤k) (shape : w+1=2^(k+1)*q) (high : 2*x≤3*w+1) :
    x≤(3^k*q-1)/2 := by
  let i := k-5
  have ek : k=i+5 := by dsimp [i]; omega
  have p : (2:Nat)^i ≤ 3^i := Nat.pow_le_pow_left (by decide) i
  have h : (3:Nat)*2^(k+1) ≤ 3^k := by
    rw [ek,show i+5+1=i+6 by rfl,pow_add,pow_add]
    change 3*(2^i*64) ≤ 3^i*243
    omega
  have bound := Nat.mul_le_mul_right q h
  rw [Nat.mul_assoc,← shape] at bound
  omega

def TargetAwareExceptionalSource (x w : Nat) : Prop :=
  FoldedExceptionalSource x w ∧ ¬FourthFoldRepair x w

theorem trunk_covered_iff_raw_source_outside_target_aware_band {x : Nat}
    (xo : x%2=1) (xt : x%3≠0) :
    TrunkCovered x ↔
      ∃ w a b, 0<w ∧ w<x ∧ ¬TargetAwareExceptionalSource x w ∧ citer a x=citer b w := by
  constructor
  · intro cover
    obtain ⟨w,a,b,pos,lt,h,meet⟩ := (trunk_covered_iff_raw_source_outside_folded_band xo xt).1 cover
    exact ⟨w,a,b,pos,lt,fun bad => h bad.1,meet⟩
  · rintro ⟨w,a,b,pos,lt,h,meet⟩
    by_cases repair : FourthFoldRepair x w
    · obtain ⟨v,small,vo,vt,join⟩ := fourth_fold_meeting repair
      exact trunk_covered_of_actual_meeting xo xt vo (by omega) small (common_future_trans meet join)
    · exact (trunk_covered_iff_raw_source_outside_folded_band xo xt).2
        ⟨w,a,b,pos,lt,fun high => h ⟨high,repair⟩,meet⟩

theorem fourth_fold_target_contrast :
    FoldedExceptionalSource 455 351 ∧ FourthFoldRepair 455 351 ∧
      ¬FourthFoldRepair 445 351 ∧
      351<445 ∧ 445<455 ∧ citer 11 351=citer 1 445 ∧
      citer 8 455=citer 49 351 ∧
      (List.range 9).all (fun t => decide (455≤citer t 455))=true := by
  unfold FoldedExceptionalSource HighDeletedSource FoldedSourceRepair FourthFoldRepair
  decide

/-- The unrestricted question is now exactly the existence of a
positive smaller common-future source outside the target-aware band. -/
theorem reaches_one_iff_raw_outside_target_aware_band_on_trunk :
    (∀ n : Nat, 0<n → ∃ t, citer t n=1) ↔
      ∀ x : Nat, 1<x → x%2=1 → x%3≠0 →
        ∃ w a b, 0<w ∧ w<x ∧ ¬TargetAwareExceptionalSource x w ∧ citer a x=citer b w := by
  rw [reaches_one_iff_trunk_coverage]
  constructor
  · intro h x big xo xt
    exact (trunk_covered_iff_raw_source_outside_target_aware_band xo xt).1 (h x big xo xt)
  · intro h x big xo xt
    exact (trunk_covered_iff_raw_source_outside_target_aware_band xo xt).2 (h x big xo xt)

/-- A vertex with no strictly smaller positive source in its common
future component. The two clocks remain independent. -/
def RawSourceMinimum (m : Nat) : Prop :=
  0<m ∧ ∀ w : Nat, 0<w → w<m → ∀ a b, citer a m≠citer b w

theorem common_future_has_raw_minimum {n : Nat} (pos : 0<n) :
    ∃ m a b, m≤n ∧ RawSourceMinimum m ∧ citer a n=citer b m := by
  classical
  let P := fun m => 0<m ∧ ∃ a b, citer a n=citer b m
  let ex : ∃ m, P m := ⟨n,pos,0,0,rfl⟩
  obtain ⟨mp,a,b,hit⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,a,b,Nat.find_min' ex ⟨pos,0,0,rfl⟩,⟨mp,?_⟩,hit⟩
  intro w wp small c d tail
  have hw : P w := ⟨wp,a+c,d+b,common_future_trans hit tail⟩
  exact (Nat.not_le_of_gt small) (Nat.find_min' ex hw)

theorem reaches_one_iff_raw_minimum_is_one :
    (∀ n : Nat, 0<n → ∃ t, citer t n=1) ↔ ∀ m, RawSourceMinimum m → m=1 := by
  constructor
  · intro reach m h
    by_contra ne
    obtain ⟨t,eq⟩ := reach m h.1
    exact h.2 1 (by decide) (by have := h.1; omega) t 0 eq
  · intro only n pos
    obtain ⟨m,a,b,_,minimum,hit⟩ := common_future_has_raw_minimum pos
    rw [only m minimum] at hit
    exact CollatzBridgeNoMeet.reaches_one_of_common_iterate _ _ _ _ hit ⟨0,rfl⟩

/-- This necessary condition is on the actual minimum of a common
future component, not on a finite screening representative. -/
theorem nontrivial_raw_minimum_shape {m : Nat} (big : 1<m) (h : RawSourceMinimum m) :
    m%4=3 ∧ ¬FoldedSourceRepair m := by
  have odd : m%2=1 := by
    rcases Nat.mod_two_eq_zero_or_one m with e|o
    · have step : citer 1 m=m/2 := collatz_even e
      exact (h.2 (m/2) (by omega) (by omega) 1 0 step).elim
    · exact o
  have noOne : m%4≠1 := by
    intro phase
    have step : citer 3 m=(3*m+1)/4 := by
      change collatz (collatz (collatz m))=_
      have e₁ : (3*m+1)%2=0 := by omega
      have e₂ : ((3*m+1)/2)%2=0 := by omega
      rw [collatz_odd odd,collatz_even e₁,collatz_even e₂]
      omega
    exact h.2 _ (by omega) (by omega) 3 0 step
  refine ⟨by omega,?_⟩
  intro phase
  obtain ⟨v,a,lt,vo,_,hit⟩ := folded_source_shapes_replace phase
  exact h.2 v (by omega) lt a 1 hit

/-- Strictly smaller sources need only be constructed on the remaining
possible component minima. This statement changes the universal
existence domain, without making a finite bound on its members. -/
theorem reaches_one_iff_smaller_source_on_minimum_shapes :
    (∀ n : Nat, 0<n → ∃ t, citer t n=1) ↔
      ∀ m, 1<m → m%4=3 → ¬FoldedSourceRepair m →
        ∃ w a b, 0<w ∧ w<m ∧ citer a m=citer b w := by
  constructor
  · intro reach m big _ _
    obtain ⟨t,hit⟩ := reach m (by omega)
    exact ⟨1,t,0,by decide,big,hit⟩
  · intro supply
    apply reaches_one_iff_raw_minimum_is_one.2
    intro m minimum
    by_contra ne
    have big : 1<m := by have := minimum.1; omega
    obtain ⟨shape,phase⟩ := nontrivial_raw_minimum_shape big minimum
    obtain ⟨w,a,b,pos,lt,hit⟩ := supply m big shape phase
    exact minimum.2 w pos lt a b hit

section DirectSourceBands

private theorem band_citer_add (a b n : Nat) : citer (a+b) n = citer b (citer a n) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.add_succ]
    change collatz (citer (a+b) n) = collatz (citer b (citer a n))
    rw [ih]

private theorem three_steps_from_one_mod_four (u : Nat) :
    citer 3 (4*u+1) = 3*u+1 := by
  have odd : (4*u+1)%2=1 := by omega
  have e₁ : (3*(4*u+1)+1)%2=0 := by omega
  have e₂ : ((3*(4*u+1)+1)/2)%2=0 := by omega
  change collatz (collatz (collatz (4*u+1))) = _
  rw [collatz_odd odd,collatz_even e₁,collatz_even e₂]
  omega

/-- Inverse expansion about 1: a whole block of j inverse triples
is realized by a forward orbit, with no arithmetic branch guesses. -/
theorem direct_expansion_block (j q : Nat) :
    citer (3*j) (1+4^j*q) = 1+3^j*q := by
  induction j generalizing q with
  | zero => simp [citer]
  | succ j ih =>
    have e : 1+4^(j+1)*q = 4*(4^j*q)+1 := by rw [pow_succ]; ring
    have f : 3*(4^j*q)+1 = 1+4^j*(3*q) := by ring
    rw [show 3*(j+1)=3+3*j by omega,band_citer_add,
      e,three_steps_from_one_mod_four,f,ih,pow_succ,Nat.mul_assoc]

/-- Combine an inverse expansion about 1 with a contraction about -1.
The congruence makes the whole source path integral. The gain
inequality is sufficient to make its source strictly smaller. -/
theorem smaller_direct_source_of_expansion_contraction {j s q : Nat}
    (sp : 0<s) (phase : 3^s ∣ 2+4^j*q)
    (gain : 2^s*4^j ≤ 3^s*3^j) :
    ∃ w, 0<w ∧ w%2=1 ∧ w < 1+3^j*q ∧
      citer (2*s+3*j) w=1+3^j*q := by
  obtain ⟨r,eq⟩ := phase
  let v := 2^s*r-1
  have rp : 0<r := by
    by_contra! h
    have zero : r=0 := by omega
    simp [zero] at eq
  have two : (2:Nat) ≤ 2^s := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<(2:Nat)) sp
  have pos : 0<v := by
    have b := Nat.mul_le_mul_right r two
    dsimp [v]
    omega
  have val : v+1=2^s*r := by dsimp [v]; omega
  have s₁ : s-1+1=s := by omega
  have even : Even (v+1) := by
    refine ⟨2^(s-1)*r,?_⟩
    rw [val,show (2:Nat)^s=2^(s-1)*2 by rw [← pow_succ,s₁]]
    ring
  have odd : v%2=1 := by obtain ⟨t,ht⟩ := even; omega
  have upper : citer (2*s) v=1+4^j*q := by
    have hit := JnextC.citer_two_mul_odd_residue_quotient s v r ⟨r,val⟩ val
    rw [← eq] at hit
    omega
  have strict : (2:Nat)^s<3^s := Nat.pow_lt_pow_left (by decide) (by omega)
  have M := Nat.mul_le_mul_right q gain
  have B : 3^s*(v+1) = 2^s*2+(2^s*4^j)*q := by
    rw [val,← Nat.mul_left_comm,← eq]
    ring
  have C : 3^s*((1+3^j*q)+1) = 3^s*2+(3^s*3^j)*q := by ring
  have lt : 3^s*(v+1)<3^s*((1+3^j*q)+1) := by rw [B,C]; omega
  have sm := Nat.lt_of_mul_lt_mul_left lt
  exact ⟨v,pos,odd,by omega,by
    rw [band_citer_add,upper,direct_expansion_block]⟩

/-- Equal expansion and contraction counts admit each divisibility
depth j, because the combined numerator and denominator are 8^j and 9^j. -/
theorem smaller_direct_source_on_diagonal {j q : Nat} (jp : 0<j)
    (phase : 3^j ∣ 2+4^j*q) :
    ∃ w, 0<w ∧ w%2=1 ∧ w<1+3^j*q ∧ citer (5*j) w=1+3^j*q := by
  have gain : (2:Nat)^j*4^j ≤ 3^j*3^j := by
    rw [← mul_pow,← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  simpa only [show 2*j+3*j=5*j by omega] using
    smaller_direct_source_of_expansion_contraction jp phase gain

/-- These are sufficient labels for concrete smaller ancestors, not
a description of the complement of all possible ancestors. -/
def DirectSourceBand (m : Nat) : Prop :=
  m%3=2 ∨ ∃ j q, 0<j ∧ m=1+3^j*q ∧ 3^j∣2+4^j*q

theorem direct_source_band_has_witness {m : Nat} (hit : DirectSourceBand m) :
    ∃ w t, 0<w ∧ w<m ∧ citer t w=m := by
  rcases hit with phase|⟨j,q,jp,shape,phase⟩
  · let q := m-1
    have shape : m=1+3^0*q := by dsimp [q]; simp only [one_mul]; omega
    have div : 3^1 ∣ 2+4^0*q := by
      simp only [pow_one,pow_zero,one_mul]
      exact ⟨(m+1)/3,by dsimp [q]; omega⟩
    obtain ⟨w,wp,_,lt,meet⟩ :=
      smaller_direct_source_of_expansion_contraction (j:=0) (s:=1) (by decide) div (by decide)
    exact ⟨w,2,wp,by simpa only [← shape] using lt,by simpa only [← shape] using meet⟩
  · obtain ⟨w,wp,_,lt,meet⟩ := smaller_direct_source_on_diagonal jp phase
    exact ⟨w,_,wp,by simpa only [← shape] using lt,by simpa only [← shape] using meet⟩

/-- The first three nontrivial diagonal depths yield distinct ternary
cylinders; the identities hold independently of the binary shape. -/
theorem direct_source_band_first_three {m : Nat}
    (p : m%9=4 ∨ m%81=10 ∨ m%729=433) : DirectSourceBand m := by
  right
  rcases p with h|h|h
  · refine ⟨1,3*(m/9)+1,by decide,?_,?_⟩
    · change m=1+3*(3*(m/9)+1); omega
    · refine ⟨4*(m/9)+2,?_⟩
      change 2+4*(3*(m/9)+1)=3*(4*(m/9)+2); omega
  · refine ⟨2,9*(m/81)+1,by decide,?_,?_⟩
    · change m=1+9*(9*(m/81)+1); omega
    · refine ⟨16*(m/81)+2,?_⟩
      change 2+16*(9*(m/81)+1)=9*(16*(m/81)+2); omega
  · refine ⟨3,27*(m/729)+16,by decide,?_,?_⟩
    · change m=1+27*(27*(m/729)+16); omega
    · refine ⟨64*(m/729)+38,?_⟩
      change 2+64*(27*(m/729)+16)=27*(64*(m/729)+38); omega

theorem diagonal_source_examples :
    citer 5 27=31 ∧ citer 10 71=91 ∧ citer 15 1327=1891 := by decide

/-- Direct sources remove all of these ternary cylinders from the
remaining minimum-shape obligation, without requiring source retention. -/
theorem reaches_one_iff_smaller_source_outside_direct_band :
    (∀ n : Nat, 0<n → ∃ t, citer t n=1) ↔
      ∀ m, 1<m → m%4=3 → ¬FoldedSourceRepair m → ¬DirectSourceBand m →
        ∃ w a b, 0<w ∧ w<m ∧ citer a m=citer b w := by
  rw [reaches_one_iff_smaller_source_on_minimum_shapes]
  constructor
  · exact fun h m big shape notFold _ => h m big shape notFold
  · intro h m big shape notFold
    by_cases band : DirectSourceBand m
    · obtain ⟨w,t,pos,small,meet⟩ := direct_source_band_has_witness band
      exact ⟨w,0,t,pos,small,meet.symm⟩
    · exact h m big shape notFold band

end DirectSourceBands

section ExactTwoBlockSource

/-- Divide out all factors of three. The remainder is positive
and has nonzero ternary residue; no orbit convergence is needed. -/
theorem exists_three_free_part {n : Nat} (pos : 0<n) :
    ∃ k q, 0<q ∧ q%3≠0 ∧ n=3^k*q := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases div : n%3=0
    · obtain ⟨k,q,qp,tag,eq⟩ := ih (n/3) (by omega) (by omega)
      refine ⟨k+1,q,qp,tag,?_⟩
      have e : n=3*(n/3) := by omega
      rw [e,eq,pow_succ]
      ring
    · exact ⟨0,n,pos,div,by simp⟩

private theorem three_power_dvd_bound {n k q j : Nat}
    (eq : n=3^k*q) (tag : q%3≠0) (div : 3^j∣n) : j≤k := by
  by_contra! high
  have hd : k+1≤j := by omega
  obtain ⟨a,ea⟩ := dvd_trans (Nat.pow_dvd_pow 3 hd) div
  rw [eq,pow_succ,Nat.mul_assoc] at ea
  have h : q=3*a := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<(3:Nat))) ea
  omega

private theorem exact_three_cut_eq {n j k a b : Nat}
    (L : n=3^j*a) (R : n=3^k*b) (Ltag : a%3≠0) (Rtag : b%3≠0) :
    j=k ∧ a=b := by
  have eq := Nat.le_antisymm (three_power_dvd_bound R Rtag ⟨a,L⟩)
    (three_power_dvd_bound L Ltag ⟨b,R⟩)
  subst k
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<(3:Nat))) (L.symm.trans R)⟩

private theorem two_block_expansion_tag {j q s r : Nat}
    (sp : 0<s) (eq : 2+4^j*q=3^s*r) : q%3=1 := by
  have d : 3∣2+4^j*q := dvd_trans
    (by simpa only [pow_one] using Nat.pow_dvd_pow 3 sp) ⟨r,eq⟩
  have residue := Nat.mod_eq_zero_of_dvd d
  have powmod : (4:Nat)^j%3=1 := by rw [Nat.pow_mod]; simp
  rw [Nat.add_mod 2,Nat.mul_mod (4^j),powmod] at residue
  omega

/-- The specified two-block family, before imposing a size bound.
This does not quantify over arbitrary predecessor words. -/
def TwoBlockSource (m w : Nat) : Prop :=
  ∃ j s q r, 0<j ∧ 0<s ∧ m=1+3^j*q ∧ 2+4^j*q=3^s*r ∧ w=2^s*r-1

/-- Evaluate every member of the family, including a source with
no gain margin. -/
theorem two_block_source_replays {m w : Nat} (source : TwoBlockSource m w) :
    ∃ t, 0<w ∧ w%2=1 ∧ citer t w=m := by
  rcases source with ⟨j,s,q,r,_,sp,target,eq,hw⟩
  have rp : 0<r := by
    by_contra! h
    have hz : r=0 := by omega
    simp [hz] at eq
  have s₁ : s-1+1=s := by omega
  have e : (2:Nat)^s*r = 2*(2^(s-1)*r) := by
    rw [show (2:Nat)^s=2^(s-1)*2 by rw [← pow_succ,s₁]]
    ring
  have mulpos : 0<(2:Nat)^(s-1)*r := Nat.mul_pos (Nat.pow_pos (by decide : 0<(2:Nat))) rp
  have val : w+1=2^s*r := by omega
  have hit := JnextC.citer_two_mul_odd_residue_quotient s w r ⟨r,val⟩ val
  have mid : citer (2*s) w=1+4^j*q := by rw [← eq] at hit; omega
  refine ⟨2*s+3*j,by omega,by omega,?_⟩
  rw [band_citer_add,mid,direct_expansion_block,target]

/-- Once the two ternary factorizations are given, use the maximum
contraction depth. Its source is no greater than every other
source with this target in the two-block family. -/
theorem two_block_minimum_exact {m j q s r : Nat}
    (jp : 0<j) (X : m=1+3^j*q) (qtag : q%3≠0)
    (Y : 2+4^j*q=3^s*r) (rtag : r%3≠0) :
    (∃ w, TwoBlockSource m w ∧ w<m) ↔
      q%3=1 ∧ 0<s ∧ 2^s*r-1<m := by
  constructor
  · rintro ⟨w,⟨i,t,u,v,_,tp,X',Y',wval⟩,smaller⟩
    have utag := two_block_expansion_tag tp Y'
    have exp : 3^i*u=3^j*q := by omega
    obtain ⟨ij,uq⟩ := exact_three_cut_eq rfl exp (by omega : u%3≠0) qtag
    subst i
    subst u
    have le : t≤s := three_power_dvd_bound Y rtag ⟨v,Y'⟩
    have split : t+(s-t)=s := by omega
    have compare : 3^t*v=3^t*(3^(s-t)*r) := by
      rw [← Nat.mul_assoc,← pow_add,split,← Y, Y']
    have ev : v=3^(s-t)*r := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<(3:Nat))) compare
    have bound : 2^s*r≤2^t*v := by
      calc
        _ = 2^t*(2^(s-t)*r) := by rw [← Nat.mul_assoc,← pow_add,split]
        _ ≤ 2^t*(3^(s-t)*r) := Nat.mul_le_mul_left _
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _))
        _ = _ := by rw [ev]
    exact ⟨utag,by omega,by omega⟩
  · rintro ⟨_,sp,bound⟩
    exact ⟨_,⟨j,s,q,r,jp,sp,X,Y,rfl⟩,bound⟩

/-- Maximum contraction depth three is enough, but the preceding
diagonal-only construction cannot apply. This target also passes
the older binary minimum-shape filter. -/
theorem two_block_unequal_depth_contrast :
    4699%4=3 ∧ ¬FoldedSourceRepair 4699 ∧ ¬DirectSourceBand 4699 ∧
      TwoBlockSource 4699 4399 ∧ 4399<4699 ∧ citer 18 4399=4699 := by
  refine ⟨by decide,by unfold FoldedSourceRepair; decide,?_,?_,by decide,by decide⟩
  · rintro (residue|⟨j,q,jp,shape,phase⟩)
    · exact (by decide : 4699%3≠2) residue
    · obtain ⟨r,eq⟩ := phase
      have tag := two_block_expansion_tag jp eq
      have key : 4698=3^j*q := by omega
      obtain ⟨ej,eq'⟩ := exact_three_cut_eq key
        (by decide : 4698=3^4*58) (by omega : q%3≠0) (by decide)
      subst j
      subst q
      exact (by decide : ¬81∣14850) ⟨r,eq⟩
  · exact ⟨4,3,58,550,by decide,by decide,by decide,by decide,by decide⟩

/-- The two-block family can now be used with its exact size test,
not only with the diagonal or coarse gain inequality. -/
theorem reaches_one_iff_smaller_source_outside_exact_two_block :
    (∀ n : Nat, 0<n → ∃ t, citer t n=1) ↔
      ∀ m, 1<m → m%4=3 → ¬FoldedSourceRepair m → ¬DirectSourceBand m →
        (¬∃ w, TwoBlockSource m w ∧ w<m) →
        ∃ w a b, 0<w ∧ w<m ∧ citer a m=citer b w := by
  rw [reaches_one_iff_smaller_source_outside_direct_band]
  constructor
  · exact fun h m bp bm bold bd _ => h m bp bm bold bd
  · intro h m bp bm bold bd
    by_cases hit : ∃ w, TwoBlockSource m w ∧ w<m
    · obtain ⟨w,shape,small⟩ := hit
      obtain ⟨t,pos,_,join⟩ := two_block_source_replays shape
      exact ⟨w,0,t,pos,small,join.symm⟩
    · exact h m bp bm bold bd hit

/-- One detour through 4m+1. Compare the source with the original
seed, since a decrease relative to the detour alone is insufficient. -/
def LiftedTwoBlock (m : Nat) : Prop :=
  ∃ w, TwoBlockSource (4*m+1) w ∧ w<m

theorem lifted_two_block_meeting {m : Nat} (odd : m%2=1) (hit : LiftedTwoBlock m) :
    ∃ w b, 0<w ∧ w<m ∧ citer 1 m=citer b w := by
  obtain ⟨w,shape,lt⟩ := hit
  obtain ⟨t,pos,_,join⟩ := two_block_source_replays shape
  refine ⟨w,t+3,pos,lt,?_⟩
  rw [band_citer_add,join,three_steps_from_one_mod_four]
  exact collatz_odd odd

/-- A multiple of three cannot have the expansion shape of either direct test. -/
private theorem no_expansion_at_multiple {m j q : Nat} (hm : m%3=0)
    (jp : 0<j) (eq : m=1+3^j*q) : False := by
  cases j with
  | zero => omega
  | succ i =>
    rw [pow_succ, Nat.mul_comm (3^i), Nat.mul_assoc] at eq
    omega

/-- An infinite family surviving every previous hypothesis. -/
theorem lifted_two_block_strict_gain (k : Nat) :
    let m := 4647+46656*k
    1<m ∧ m%4=3 ∧ ¬FoldedSourceRepair m ∧ ¬DirectSourceBand m ∧
      (¬∃ w, TwoBlockSource m w ∧ w<m) ∧ LiftedTwoBlock m := by
  dsimp only
  refine ⟨by omega,by omega,?_,?_,?_,?_⟩
  · unfold FoldedSourceRepair
    omega
  · rintro (h|⟨j,q,jp,eq,_⟩)
    · omega
    · exact no_expansion_at_multiple (by omega) jp eq
  · rintro ⟨w,⟨j,s,q,r,jp,_,eq,_,_⟩,_⟩
    exact no_expansion_at_multiple (by omega) jp eq
  · refine ⟨3263+32768*k,⟨1,5,6196+62208*k,102+1024*k,by decide,by decide,?_,?_,?_⟩,by omega⟩
    all_goals (norm_num; omega)

theorem reaches_one_iff_outside_lifted_two_block :
    (∀ n : Nat, 0<n → ∃ t, citer t n=1) ↔
      ∀ m, 1<m → m%4=3 → ¬FoldedSourceRepair m → ¬DirectSourceBand m →
        (¬∃ w, TwoBlockSource m w ∧ w<m) → ¬LiftedTwoBlock m →
        ∃ w a b, 0<w ∧ w<m ∧ citer a m=citer b w := by
  rw [reaches_one_iff_smaller_source_outside_exact_two_block]
  constructor
  · exact fun h m p phase f d t _ => h m p phase f d t
  · intro h m p phase f d t
    by_cases hit : LiftedTwoBlock m
    · obtain ⟨w,b,pos,lt,meet⟩ := lifted_two_block_meeting (by omega) hit
      exact ⟨w,1,b,pos,lt,meet⟩
    · exact h m p phase f d t hit

end ExactTwoBlockSource

/-- A closed set containing the smaller seeds controls their entire
future. Only the clock of the given seed needs a finite cutoff. -/
theorem no_meeting_before_of_closed {m T : Nat} {S : List Nat}
    (base : ∀ w, 0<w → w<m → w ∈ S)
    (step : ∀ x ∈ S, collatz x ∈ S)
    (avoid : ∀ a < T, citer a m ∉ S) :
    ∀ a < T, ∀ w, 0<w → w<m → ∀ b, citer a m ≠ citer b w := by
  intro a ha w wp lt b eq
  apply avoid a ha
  rw [eq]
  clear eq
  induction b with
  | zero => exact base w wp lt
  | succ b ih => exact step _ ih

private def below27 : List Nat :=
  List.range' 1 26 ++ [28,29,32,34,35,38,40,44,46,52,53,58,64,70,76,80,88,106,160]

set_option maxRecDepth 4096 in
/-- Neither the partner nor its clock is fixed in the lower bound. -/
theorem first_smaller_meeting_27 :
    (∀ a < 95, ∀ w, 0<w → w<27 → ∀ b, citer a 27 ≠ citer b w) ∧
    citer 95 27 = citer 1 15 ∧ citer 1 15 = 46 := by
  refine ⟨no_meeting_before_of_closed (S:=below27) ?_ ?_ ?_, by decide +kernel, by decide⟩
  · intro w pos lt
    apply List.mem_append_left
    exact List.mem_range'.mpr ⟨w-1,by omega,by omega⟩
  · have h : below27.all (fun x => decide (collatz x ∈ below27)) = true := by decide +kernel
    intro x hx
    exact of_decide_eq_true (List.all_eq_true.mp h x hx)
  · have h : (List.range 95).all (fun a => decide (citer a 27 ∉ below27)) = true := by decide +kernel
    intro a ha
    exact of_decide_eq_true (List.all_eq_true.mp h a (List.mem_range.mpr ha))

open CollatzIterate JosephusCircleRecovery.CircleReduction

def FreeStride (base s : Nat) : Prop :=
  ∀ k, ∃ w a b, 0<w ∧ w<base+s*k ∧ citer a (base+s*k) = citer b w

/-- The offset must be within a proved finite base and the progression must
contain every remaining candidate. No assumption about later descent. -/
theorem free_stride_iff_global {base s : Nat} (bp : 1<base) (cap : base≤330752)
    (align : base%4=3) (step : s ∣ 4) :
    FreeStride base s ↔ ∀ n : Nat, 0<n → ∃ t, citer t n = 1 := by
  constructor
  · intro supply
    apply reaches_one_iff_smaller_source_on_minimum_shapes.mpr
    intro m big shape _
    by_cases lt : m<base
    · obtain ⟨t,hit⟩ := reaches_one_below_330752 (n:=m) (by omega) (by omega)
      exact ⟨1,t,0,by decide,big,hit⟩
    have h : 4 ∣ m-base := by omega
    obtain ⟨k,hk⟩ := dvd_trans step h
    rw [show m=base+s*k by omega]
    exact supply k
  · intro all k
    obtain ⟨t,hit⟩ := all (base+s*k) (by omega)
    exact ⟨1,t,0,by decide,by omega,hit⟩

/-- Claiming a minimum greater than one for the free-clock problem would
already imply a counterexample to global convergence. -/
theorem no_unit_stride_iff_counterexample :
    (¬FreeStride 4647 1) ↔ ∃ n : Nat, 0<n ∧ ∀ t, citer t n ≠ 1 := by
  rw [free_stride_iff_global (by decide) (by decide) (by decide) (by decide)]
  push Not
  rfl

end JosephusSourceBand

import JosephusBridge
import InverseClockChecker
import CollatzBoundedOrbit

/-! In the height-restricted AWM, contracting even corridors leaves the
even ranks of Josephus's first sweep at 3, weighted by twice their seats. -/

namespace JosephusPeakBridge

open CollatzIterate InverseClockChecker
/-- Seat of survivor rank `2*k+2` in the first Josephus sweep at 3.
The pre-existing `ChainReading.firstSweepSeat_three_succ_eq_jnext`
identifies seat + 1 with the Josephus integer iterate on the rank. -/
def rankSeat (k : Nat) : Nat := JosephusW.jnext (2*k+2)-1

/-- The positive odd representative of a chain of repeated doublings. -/
def oddAnchor (n : Nat) : Nat :=
  if h : 0<n ∧ n%2=0 then oddAnchor (n/2) else n
termination_by n
decreasing_by omega

private theorem anchor_even {n : Nat} (pos : 0<n) (even : n%2=0) :
    oddAnchor n=oddAnchor (n/2) := by
  conv_lhs => rw [oddAnchor, dite_eq_left ⟨pos,even⟩]

theorem oddAnchor_odd {n : Nat} (odd : n%2=1) : oddAnchor n=n := by
  conv_lhs => rw [oddAnchor, dite_eq_right (by omega)]

theorem oddAnchor_double {n : Nat} (pos : 0<n) : oddAnchor (2*n)=oddAnchor n := by
  rw [anchor_even (by omega) (by omega), show 2*n/2=n by omega]

theorem oddAnchor_spec {n : Nat} (pos : 0<n) :
    0<oddAnchor n ∧ oddAnchor n≤n ∧ oddAnchor n%2=1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with h|h
    · rw [anchor_even pos h]
      obtain ⟨hp,le,ho⟩ := ih (n/2) (by omega) (by omega)
      exact ⟨hp,le.trans (Nat.div_le_self _ _),ho⟩
    · rw [oddAnchor_odd h]
      exact ⟨pos,Nat.le_refl _,h⟩

def OddPeakState (H : Nat) := {x : PeakState H // x.val%2=1}

def core {H : Nat} (x : PeakState H) : OddPeakState H :=
  let h := oddAnchor_spec x.property.1
  ⟨⟨oddAnchor x.val,h.1,h.2.1.trans x.property.2⟩,h.2.2⟩

@[simp] theorem core_val {H : Nat} (x : PeakState H) : (core x).val.val=oddAnchor x.val := rfl

@[simp] theorem core_of_odd {H : Nat} (x : OddPeakState H) : core x.val=x :=
  Subtype.ext (Subtype.ext (oddAnchor_odd x.property))

/-- Contracting a doubling chain doesn't change its component at the
current height. All steps used in the contraction are decreasing. -/
theorem to_core {H : Nat} (x : PeakState H) : Relation.EqvGen PeakEdge x (core x).val := by
  have aux (n : Nat) (pos : 0<n) (h : n≤H) :
      Relation.EqvGen PeakEdge (⟨n,pos,h⟩ : PeakState H)
        (core (⟨n,pos,h⟩ : PeakState H)).val := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rcases Nat.mod_two_eq_zero_or_one n with e|o
      · let v : PeakState H := ⟨n/2,by omega, (Nat.div_le_self _ _).trans h⟩
        have edge : PeakEdge (⟨n,pos,h⟩ : PeakState H) v := collatz_even e
        have eq : (core (⟨n,pos,h⟩ : PeakState H)).val=(core v).val :=
          Subtype.ext (anchor_even pos e)
        rw [eq]
        exact .trans _ _ _ (.rel _ _ edge) (ih (n/2) (by omega) v.property.1 v.property.2)
      · have eq : (core (⟨n,pos,h⟩ : PeakState H)).val=(⟨n,pos,h⟩ : PeakState H) :=
          Subtype.ext (oddAnchor_odd o)
        rw [eq]
        exact .refl _
  exact aux x.val x.property.1 x.property.2

private theorem seat_even_rank (k : Nat) : rankSeat k=3*k+2 := by
  unfold rankSeat JosephusW.jnext
  omega

/-- An even first-sweep rank r links the odd core of r-1 to the odd core
of its original seat. Admission at height H charges both steps of the
uncontracted path: r-1 -> twice the seat -> the seat. -/
def RankEdge {H : Nat} (x y : OddPeakState H) : Prop :=
  ∃ k : Nat, 2*rankSeat k≤H ∧
    x.val.val=oddAnchor (2*k+1) ∧ y.val.val=oddAnchor (rankSeat k)

private theorem project_step {H : Nat} {x y : PeakState H} (h : PeakEdge x y) :
    Relation.EqvGen RankEdge (core x) (core y) := by
  change collatz x.val=y.val at h
  rcases Nat.mod_two_eq_zero_or_one x.val with e|o
  · rw [collatz_even e] at h
    have eq : core x=core y := Subtype.ext (Subtype.ext ((anchor_even x.property.1 e).trans
      (congrArg oddAnchor h)))
    rw [eq]
    exact .refl _
  · let k := x.val/2
    have hx : x.val=2*k+1 := by dsimp [k]; omega
    rw [collatz_odd o,hx] at h
    have hy : y.val=2*rankSeat k := by rw [seat_even_rank]; omega
    have py := y.property.2
    exact .rel _ _ ⟨k,hy ▸ py,congrArg oddAnchor hx,by
      rw [core_val,hy,oddAnchor_double (by rw [seat_even_rank]; omega)]⟩

private theorem lift_step {H : Nat} {x y : OddPeakState H} (h : RankEdge x y) :
    Relation.EqvGen PeakEdge x.val y.val := by
  rcases h with ⟨k,cap,hx,hy⟩
  let s := rankSeat k
  have hs : s=3*k+2 := seat_even_rank k
  let a : PeakState H := ⟨2*k+1,by omega,by change 2*s≤H at cap; omega⟩
  let b : PeakState H := ⟨2*s,by omega,cap⟩
  let c : PeakState H := ⟨s,by omega,by change 2*s≤H at cap; omega⟩
  have ab : PeakEdge a b := by
    change collatz (2*k+1)=2*s
    rw [collatz_odd (by omega)]
    omega
  have bc : PeakEdge b c := by
    change collatz (2*s)=s
    rw [collatz_even (by omega)]
    omega
  have ax : (core a).val=x.val := Subtype.ext hx.symm
  have cy : (core c).val=y.val := Subtype.ext hy.symm
  have left := to_core a
  have right := to_core c
  rw [ax] at left
  rw [cy] at right
  exact .trans _ _ _ (.symm _ _ left)
    (.trans _ _ _ (.rel _ _ ab) (.trans _ _ _ (.rel _ _ bc) right))

/-- Exact at every height, in both directions. Compress all doubling
chains to odd representatives and use only the even-ranked Josephus
survivors to recover the actual Collatz components. -/
theorem peak_component_iff_josephus_rank {H : Nat} (x y : PeakState H) :
    Relation.EqvGen PeakEdge x y ↔ Relation.EqvGen RankEdge (core x) (core y) := by
  constructor
  · intro h
    induction h with
    | rel _ _ e => exact project_step e
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ha hb => exact .trans _ _ _ ha hb
  · intro h
    have restore {a b : OddPeakState H} (h : Relation.EqvGen RankEdge a b) :
        Relation.EqvGen PeakEdge a.val b.val := by
      induction h with
      | rel _ _ e => exact lift_step e
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ha hb => exact .trans _ _ _ ha hb
    exact .trans _ _ _ (to_core x) (.trans _ _ _ (restore h) (.symm _ _ (to_core y)))

/-- A smaller competitor on the Collatz side exists exactly when there
is a smaller odd state in the Josephus rank component. -/
theorem smaller_peak_source_iff_josephus_rank {H : Nat} (x : PeakState H) :
    (∃ y : PeakState H, y.val<x.val ∧ Relation.EqvGen PeakEdge x y) ↔
    ∃ y : OddPeakState H, y.val.val<x.val ∧ Relation.EqvGen RankEdge (core x) y := by
  constructor
  · rintro ⟨y,h,hy⟩
    exact ⟨core y,lt_of_le_of_lt (oddAnchor_spec y.property.1).2.1 h,
      (peak_component_iff_josephus_rank x y).1 hy⟩
  · rintro ⟨y,h,hy⟩
    exact ⟨y.val,h,(peak_component_iff_josephus_rank x y.val).2 (by simpa only [core_of_odd] using hy)⟩

/-- This is the pointwise existence statement still needed on the
Josephus side, without assuming a uniform height or a fixed clock. -/
theorem reaches_one_iff_josephus_rank_coverage :
    (∀ n : Nat, 0<n → ∃ t, citer t n=1) ↔
    (∀ n : Nat, 1<n → ∃ (H : Nat) (x : PeakState H) (y : OddPeakState H),
      x.val=n ∧ y.val.val<n ∧ Relation.EqvGen RankEdge (core x) y) := by
  rw [reaches_one_iff_peak_component_coverage]
  constructor
  · intro cover n hn
    obtain ⟨H,x,w,hx,hw,join⟩ := cover n hn
    have hw' : w.val<x.val := by rw [hx]; exact hw
    obtain ⟨y,hy,join'⟩ := (smaller_peak_source_iff_josephus_rank x).1 ⟨w,hw',join⟩
    exact ⟨H,x,y,hx,hx ▸ hy,join'⟩
  · intro cover n hn
    obtain ⟨H,x,y,hx,hy,join⟩ := cover n hn
    have hy' : y.val.val<x.val := by rw [hx]; exact hy
    obtain ⟨w,hw,join'⟩ := (smaller_peak_source_iff_josephus_rank x).2 ⟨y,hy',join⟩
    exact ⟨H,x,w,hx,hx ▸ hw,join'⟩

/-- At cap 21 the seat 11 is already present but its rank bridge is not.
At cap 22 the rank 8/seat 11 bridge admits the smaller odd source 7. -/
theorem josephus_rank_threshold_eleven {H : Nat} (h : 11≤H) :
    (∃ w : OddPeakState H, w.val.val<11 ∧
      Relation.EqvGen RankEdge (core (⟨11,by omega,h⟩ : PeakState H)) w) ↔ 22≤H := by
  exact (smaller_peak_source_iff_josephus_rank
    (⟨11,by omega,h⟩ : PeakState H)).symm.trans (peak_threshold_eleven h)

/-- The component cut for the seed 12*q+7. The optional part of the
cut enters at height 48*q+28. The residue condition is necessary
exactly when that part is admitted. -/
theorem no_smaller_peak_source_at_first_two_ranks {q H : Nat} (hx : 12*q+7≤H)
    (next : H<54*q+34) (stop : H<48*q+28 ∨ q%3≠2) :
    ¬ ∃ w : PeakState H, w.val<12*q+7 ∧
      Relation.EqvGen PeakEdge (⟨12*q+7,by omega,hx⟩ : PeakState H) w := by
  let A (n : Nat) : Prop :=
    n=12*q+7 ∨ n=24*q+14 ∨ n=36*q+22 ∨ n=18*q+11
  let B (n : Nat) : Prop :=
    n=48*q+28 ∨ n=16*q+9 ∨ n=32*q+18
  let P (n : PeakState H) : Prop := A n.val ∨ (48*q+28≤H ∧ B n.val)
  have edges (a b : PeakState H) (e : PeakEdge a b) : P a ↔ P b := by
    have ha := a.property.2
    have hb := b.property.2
    change collatz a.val=b.val at e
    dsimp only [P,A,B]
    rcases Nat.mod_two_eq_zero_or_one a.val with h|h
    · rw [collatz_even h] at e
      omega
    · rw [collatz_odd h] at e
      omega
  rintro ⟨w,small,hw⟩
  have inside := (peak_component_preserves_cut edges hw).1 (Or.inl (Or.inl rfl))
  dsimp only [P,A,B] at inside
  omega

/-- For the branch q=2 mod 3, the first competing source arrives at
height four times the original seed, even with arbitrary clocks. -/
theorem josephus_rank_threshold_mod36_31 {q H : Nat} (hq : q%3=2) (hx : 12*q+7≤H) :
    (∃ w : OddPeakState H, w.val.val<12*q+7 ∧
      Relation.EqvGen RankEdge (core (⟨12*q+7,by omega,hx⟩ : PeakState H)) w) ↔
      48*q+28≤H := by
  let x : PeakState H := ⟨12*q+7,by omega,hx⟩
  have convert := smaller_peak_source_iff_josephus_rank x
  change (∃ w : OddPeakState H, w.val.val<x.val ∧ Relation.EqvGen RankEdge (core x) w) ↔ _
  rw [← convert]
  constructor
  · intro join
    by_contra! low
    exact no_smaller_peak_source_at_first_two_ranks hx (by omega) (Or.inl low) join
  · intro cap
    let p := (32*q+17)/3
    have hp : 3*p+1=32*q+18 := by dsimp [p]; omega
    let w : PeakState H := ⟨p,by omega,by omega⟩
    let a : PeakState H := ⟨32*q+18,by omega,by omega⟩
    let b : PeakState H := ⟨16*q+9,by omega,by omega⟩
    let c : PeakState H := ⟨48*q+28,by omega,cap⟩
    let d : PeakState H := ⟨24*q+14,by omega,by omega⟩
    have wa : PeakEdge w a := (collatz_odd (by change p%2=1; omega)).trans hp
    have ab : PeakEdge a b := by change collatz (32*q+18)=16*q+9; rw [collatz_even (by omega)]; omega
    have bc : PeakEdge b c := by change collatz (16*q+9)=48*q+28; rw [collatz_odd (by omega)]; omega
    have cd : PeakEdge c d := by change collatz (48*q+28)=24*q+14; rw [collatz_even (by omega)]; omega
    have dx : PeakEdge d x := by change collatz (24*q+14)=12*q+7; rw [collatz_even (by omega)]; omega
    refine ⟨w,by change p<12*q+7; omega,.symm _ _ ?_⟩
    exact .trans _ _ _ (.rel _ _ wa)
      (.trans _ _ _ (.rel _ _ ab) (.trans _ _ _ (.rel _ _ bc)
        (.trans _ _ _ (.rel _ _ cd) (.rel _ _ dx))))

/-- When the later odd rank is followed by three halvings, it reaches
a smaller state. The same cut gives sharpness if the earlier rank
cannot already supply a smaller source. -/
theorem josephus_rank_threshold_later {q H : Nat} (three : q%3≠2) (four : q%4=1)
    (hx : 12*q+7≤H) :
    (∃ w : OddPeakState H, w.val.val<12*q+7 ∧
      Relation.EqvGen RankEdge (core (⟨12*q+7,by omega,hx⟩ : PeakState H)) w) ↔
      54*q+34≤H := by
  let x : PeakState H := ⟨12*q+7,by omega,hx⟩
  have convert := smaller_peak_source_iff_josephus_rank x
  change (∃ w : OddPeakState H, w.val.val<x.val ∧ Relation.EqvGen RankEdge (core x) w) ↔ _
  rw [← convert]
  constructor
  · intro join
    by_contra! low
    exact no_smaller_peak_source_at_first_two_ranks hx low (Or.inr three) join
  · intro cap
    let u : PeakState H := ⟨36*q+22,by omega,by omega⟩
    let v : PeakState H := ⟨18*q+11,by omega,by omega⟩
    let a : PeakState H := ⟨54*q+34,by omega,cap⟩
    let b : PeakState H := ⟨27*q+17,by omega,by omega⟩
    let c : PeakState H := ⟨(27*q+17)/2,by omega,by omega⟩
    let w : PeakState H := ⟨(27*q+17)/4,by omega,by omega⟩
    have xu : PeakEdge x u := by change collatz (12*q+7)=36*q+22; rw [collatz_odd (by omega)]; omega
    have uv : PeakEdge u v := by change collatz (36*q+22)=18*q+11; rw [collatz_even (by omega)]; omega
    have va : PeakEdge v a := by change collatz (18*q+11)=54*q+34; rw [collatz_odd (by omega)]; omega
    have ab : PeakEdge a b := by change collatz (54*q+34)=27*q+17; rw [collatz_even (by omega)]; omega
    have bc : PeakEdge b c := by change collatz (27*q+17)=(27*q+17)/2; exact collatz_even (by omega)
    have cw : PeakEdge c w := by
      change collatz ((27*q+17)/2)=(27*q+17)/4
      rw [collatz_even (by omega)]
      omega
    refine ⟨w,by change (27*q+17)/4<12*q+7; omega,?_⟩
    exact .trans _ _ _ (.rel _ _ xu) (.trans _ _ _ (.rel _ _ uv)
      (.trans _ _ _ (.rel _ _ va) (.trans _ _ _ (.rel _ _ ab)
        (.trans _ _ _ (.rel _ _ bc) (.rel _ _ cw)))))

/-- The shared height boundary is a residue discriminator, not just
an upper estimate within one successful family. -/
theorem josephus_rank_at_four_times_iff (q : Nat) :
    let H := 48*q+28
    (∃ w : OddPeakState H, w.val.val<12*q+7 ∧ Relation.EqvGen RankEdge
      (core (⟨12*q+7,by omega,by omega⟩ : PeakState H)) w) ↔ q%3=2 := by
  dsimp only
  let x : PeakState (48*q+28) := ⟨12*q+7,by omega,by omega⟩
  constructor
  · intro h
    by_contra! miss
    have smaller := (smaller_peak_source_iff_josephus_rank x).2 h
    exact no_smaller_peak_source_at_first_two_ranks (H:=48*q+28)
      (by omega) (by omega) (Or.inr miss) smaller
  · intro h
    exact (josephus_rank_threshold_mod36_31 (H:=48*q+28) h (by omega)).2 (by omega)

section CycleClosing

private theorem addClock (a b n : Nat) : citer (a+b) n=citer b (citer a n) :=
  CollatzLeastCounterexample.citer_add a b n

private theorem orbitPositive {n : Nat} (h : 0<n) (i : Nat) : 0<citer i n := by
  induction i with
  | zero => exact h
  | succ j ih =>
    change 0<collatz (citer j n)
    rcases Nat.mod_two_eq_zero_or_one (citer j n) with e|o
    · rw [collatz_even e]; omega
    · rw [collatz_odd o]; omega

private def preCloseSeed (x : Nat) (odd : x%2=1) : PeakState (3*x) :=
  ⟨x,by omega,by omega⟩

private def preCloseSeat (x : Nat) (odd : x%2=1) : PeakState (3*x) :=
  ⟨(3*x+1)/2,by omega,by omega⟩

/-- Does inserting the current even rank close an existing component?
Both endpoints are read in the *preceding* layer, before inserting it. -/
def RankCloses (x : Nat) (odd : x%2=1) : Prop :=
  Relation.EqvGen RankEdge (core (preCloseSeed x odd)) (core (preCloseSeat x odd))

private theorem seat_two_steps {x : Nat} (odd : x%2=1) : citer 2 x=(3*x+1)/2 := by
  change collatz (collatz x)=_
  rw [collatz_odd odd,collatz_even (by omega)]

private theorem preCloseSeed_stops {x : Nat} (odd : x%2=1) {a : Nat}
    (within : ∀ i≤a, 0<citer i x ∧ citer i x≤3*x) : a=0 := by
  by_contra! nonzero
  have tall := (within 1 (by omega)).2
  change collatz x≤3*x at tall
  rw [collatz_odd odd] at tall
  omega

/-- Redundancy of a single newly admitted rank is exactly a real
return at the new height. The peak is 3*x+1, because the return contains
the first odd step; repeated laps are not needed for the reverse direction. -/
theorem rank_closes_iff_bounded_return {x : Nat} (odd : x%2=1) :
    RankCloses x odd ↔ ∃ t : Nat, 0<t ∧ citer t x=x ∧ ∀ i≤t, citer i x≤3*x+1 := by
  let a := preCloseSeed x odd
  let b := preCloseSeat x odd
  change Relation.EqvGen RankEdge (core a) (core b) ↔ _
  rw [← peak_component_iff_josephus_rank a b,peak_component_iff_common_iterate a b]
  change (∃ u v : Nat, citer u x=citer v ((3*x+1)/2) ∧
    (∀ i≤u, 0<citer i x ∧ citer i x≤3*x) ∧
    (∀ i≤v, 0<citer i ((3*x+1)/2) ∧ citer i ((3*x+1)/2)≤3*x)) ↔ _
  constructor
  · rintro ⟨u,v,eq,hx,hs⟩
    have u0 := preCloseSeed_stops odd hx
    subst u
    refine ⟨2+v,by omega,?_,?_⟩
    · rw [addClock,seat_two_steps odd]
      exact eq.symm
    · intro i hi
      by_cases early : i<2
      · have casesI : i=0 ∨ i=1 := by omega
        rcases casesI with rfl|rfl
        · change x≤3*x+1; omega
        · change collatz x≤3*x+1; rw [collatz_odd odd]
      · rw [show i=2+(i-2) by omega,addClock,seat_two_steps odd]
        exact (hs (i-2) (by omega)).2.trans (by omega)
  · rintro ⟨t,tp,ret,cap⟩
    have ex : ∃ T : Nat, 0<T ∧ citer T x=x := ⟨t,tp,ret⟩
    let T := Nat.find ex
    have spec : 0<T ∧ citer T x=x := Nat.find_spec ex
    have leT : T≤t := Nat.find_min' ex ⟨tp,ret⟩
    have noEarly {i : Nat} (pos : 0 < i) (early : i < T) : citer i x ≠ x := by
      intro hit
      have h := Nat.find_min' ex ⟨pos,hit⟩
      change T ≤ i at h
      omega
    have ht : 2 ≤ T := by
      by_contra! short
      have h := spec.2
      rw [show T=1 by omega] at h
      change collatz x=x at h
      rw [collatz_odd odd] at h
      omega
    refine ⟨0,T-2,?_,?_,?_⟩
    · rw [← seat_two_steps odd,← addClock,show 2+(T-2)=T by omega]
      exact spec.2.symm
    · intro i hi
      rw [show i=0 by omega]
      change 0<x ∧ x≤3*x
      omega
    · intro i hi
      rw [← seat_two_steps odd,← addClock]
      refine ⟨orbitPositive (by omega) _,?_⟩
      have hcap := cap (2+i) (by omega)
      by_contra! tall
      have stepEq : collatz (citer (1+i) x)=3*x+1 := by
        change citer ((1+i)+1) x=3*x+1
        rw [show (1+i)+1=2+i by omega]
        omega
      have prevCap := cap (1+i) (by omega)
      rcases Nat.mod_two_eq_zero_or_one (citer (1+i) x) with e|o
      · rw [collatz_even e] at stepEq
        omega
      · rw [collatz_odd o] at stepEq
        exact noEarly (i:=1+i) (by omega) (by omega) (by omega)

/-- Locate the closing rank on the actual cycle, not in a different
component of the same height domain. -/
theorem closing_rank_on_bounded_return {n t H : Nat} (tp : 0<t) (ret : citer t n=n)
    (cap : ∀ i≤t, citer i n≤H) {i : Nat} (it : i≤t) (tall : 4<citer i n) :
    ∃ j<t, ∃ odd : citer j n%2=1,
      1<citer j n ∧ 3*citer j n+1≤H ∧ RankCloses (citer j n) odd := by
    have maxPrefix (j : Nat) : ∃ k≤j, ∀ l≤j, citer l n≤citer k n := by
      induction j with
      | zero => exact ⟨0,by omega,fun l hl => by rw [show l=0 by omega]⟩
      | succ j ih =>
        obtain ⟨k,hk,all⟩ := ih
        by_cases high : citer (j+1) n≤citer k n
        · exact ⟨k,by omega,fun l hl => by
            by_cases low : l≤j
            · exact all l low
            · rw [show l=j+1 by omega]; exact high⟩
        · exact ⟨j+1,by omega,fun l hl => by
            by_cases low : l≤j
            · exact (all l low).trans (by omega)
            · rw [show l=j+1 by omega]⟩
    obtain ⟨k,kt,kmax⟩ := maxPrefix (t-1)
    have all : ∀ j≤t, citer j n≤citer k n := by
      intro j jt
      by_cases early : j < t
      · exact kmax j (by omega)
      · rw [show j=t by omega,ret]
        exact kmax 0 (by omega)
    let j := if k=0 then t-1 else k-1
    let x := citer j n
    have jT : j < t := by dsimp [j]; split <;> omega
    have edge : collatz x=citer k n := by
      change citer (j+1) n=citer k n
      by_cases h : k=0
      · rw [show j+1=t by simp [j,h]; omega,ret,h]
        rfl
      · rw [show j+1=k by simp [j,h]; omega]
    have top : 4<citer k n := (show 4<citer i n from tall).trans_le (all i it)
    have odd : x%2=1 := by
      rcases Nat.mod_two_eq_zero_or_one x with e|o
      · have low : x≤citer k n := all j (by omega)
        rw [collatz_even e] at edge
        omega
      · exact o
    rw [collatz_odd odd] at edge
    have xp : 1<x := by omega
    have admit : 3*x+1≤H := edge ▸ cap k (by omega)
    refine ⟨j,jT,odd,xp,admit,(rank_closes_iff_bounded_return odd).2 ⟨t,tp,?_,?_⟩⟩
    · change citer t (citer j n)=citer j n
      rw [← addClock,Nat.add_comm,addClock,ret]
    · intro u ut
      change citer u (citer j n)≤3*x+1
      rw [← addClock,edge]
      by_cases before : j+u≤t
      · exact all _ before
      · rw [show j+u=t+(j+u-t) by omega,addClock,ret]
        exact all _ (by omega)

/-- All positive returns with peak above 4 are detected by a redundant
rank above rank 2. This equivalence applies at each fixed height. -/
theorem rank_closes_iff_nontrivial_return_at_height (H : Nat) :
    (∃ x : Nat, ∃ odd : x%2=1, 1<x ∧ 3*x+1≤H ∧ RankCloses x odd) ↔
      ∃ n t : Nat, 0<n ∧ 0<t ∧ citer t n=n ∧
        (∀ i≤t, citer i n≤H) ∧ ∃ i≤t, 4<citer i n := by
  constructor
  · rintro ⟨x,odd,big,admit,h⟩
    obtain ⟨t,tp,ret,cap⟩ := (rank_closes_iff_bounded_return odd).1 h
    refine ⟨x,t,by omega,tp,ret,fun i hi => (cap i hi).trans admit,1,by omega,?_⟩
    change 4<collatz x
    rw [collatz_odd odd]
    omega
  · rintro ⟨n,t,_,tp,ret,cap,i,it,tall⟩
    obtain ⟨j,_,odd,big,admit,closed⟩ := closing_rank_on_bounded_return tp ret cap it tall
    exact ⟨citer j n,odd,big,admit,closed⟩

/-- A bounded fixed seed either reaches 1 or encounters a closing
nontrivial rank on its *own* orbit. No exclusion of cycles in other
components is needed for this certificate. -/
theorem bounded_seed_reaches_one_or_visits_closing_rank {n H : Nat} (pos : 0<n)
    (bound : ∀ i, citer i n≤H) :
    (∃ t, citer t n=1) ∨
    ∃ (i : Nat) (odd : citer i n%2=1),
      1<citer i n ∧ 3*citer i n+1≤H ∧ RankCloses (citer i n) odd := by
  obtain ⟨i,t,tp,ret⟩ := CollatzBoundedOrbit.bounded_orbit_has_cycle n H bound
  let x := citer i n
  have xp : 0<x := orbitPositive pos i
  have cap (k : Nat) : citer k x≤H := by
    change citer k (citer i n)≤H
    rw [← addClock]
    exact bound _
  by_cases high : ∃ j≤t, 4<citer j x
  · obtain ⟨j,jt,tall⟩ := high
    obtain ⟨k,_,odd,big,admit,closed⟩ :=
      closing_rank_on_bounded_return tp ret (fun j _ => cap j) jt tall
    right
    have transport {a b : Nat} (eq : a=b) (oa : a%2=1) (ob : b%2=1) :
        RankCloses a oa → RankCloses b ob := by
      subst b
      exact id
    have eq : citer (i+k) n=citer k x := addClock i k n
    refine ⟨i+k,eq.symm ▸ odd,eq.symm ▸ big,eq.symm ▸ admit,?_⟩
    exact transport eq.symm odd _ closed
  · push Not at high
    have low : x≤4 := high 0 (by omega)
    have not3 : x≠3 := by
      intro eq
      have one := high 1 (by omega)
      rw [eq,show citer 1 3=10 by decide] at one
      omega
    have h : x=1 ∨ x=2 ∨ x=4 := by omega
    left
    rcases h with eq|eq|eq
    · exact ⟨i,eq⟩
    · have hit : citer 1 x=1 := by rw [eq]; decide
      exact ⟨i+1,(addClock i 1 n).trans hit⟩
    · have hit : citer 2 x=1 := by rw [eq]; decide
      exact ⟨i+2,(addClock i 2 n).trans hit⟩

/-- A finite sweep's certificate eliminates all nontrivial cycles
in its height domain. It settles convergence of a given seed if that
same seed is already proved never to exceed the sweep's height. -/
theorem reaches_one_of_bounded_of_rank_sweep_clear {n H : Nat} (pos : 0<n)
    (bound : ∀ i, citer i n≤H)
    (clear : ∀ x : Nat, ∀ odd : x%2=1, 1<x → 3*x+1≤H → ¬ RankCloses x odd) :
    ∃ a, citer a n=1 := by
  rcases bounded_seed_reaches_one_or_visits_closing_rank pos bound with hit|close
  · exact hit
  · obtain ⟨i,odd,big,admit,closed⟩ := close
    exact (clear (citer i n) odd big admit closed).elim

/-- Rank 2 is redundant, recording precisely the standard 1/4/2 loop. -/
theorem rank_closes_one : RankCloses 1 (by decide) :=
  (rank_closes_iff_bounded_return (x:=1) (by decide)).2 ⟨3,by decide,by decide,by
    intro i hi
    have casesI : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases casesI with rfl|rfl|rfl|rfl <;> decide⟩

/-- A vertex with one halving after its odd step cannot be the
largest odd departure on a closed cycle. -/
theorem rank_not_closes_of_mod_four_three {x : Nat} (h : x%4=3) :
    ¬ RankCloses x (by omega) := by
  have odd : x%2=1 := by omega
  intro closed
  obtain ⟨t,tp,ret,cap⟩ := (rank_closes_iff_bounded_return odd).1 closed
  have le : 3≤t := by
    by_contra! short
    have casesT : t=1 ∨ t=2 := by omega
    rcases casesT with rfl|rfl
    · change collatz x=x at ret
      rw [collatz_odd odd] at ret
      omega
    · rw [seat_two_steps odd] at ret
      omega
  have tall := cap 3 le
  change collatz (citer 2 x)≤3*x+1 at tall
  rw [seat_two_steps odd,collatz_odd (by omega)] at tall
  omega

end CycleClosing

section RankOutlets

/-- The last in-bounds state before the first overflow. Both the
honest forward path and its entire clock prefix are included. -/
def FirstPeakExit (x H u : Nat) : Prop :=
  ∃ t, citer t x=u ∧ (∀ i≤t, citer i x≤H) ∧ H<collatz u

/-- At a fixed height, an outlet is an odd vertex of the rank
component whose own outgoing rank edge has not yet been admitted. -/
def RankOutlet {H : Nat} (x : PeakState H) (u : OddPeakState H) : Prop :=
  Relation.EqvGen RankEdge (core x) u ∧ H<3*u.val.val+1

theorem rank_outlet_iff_first_exit {H : Nat} (x : PeakState H) (u : OddPeakState H) :
    RankOutlet x u ↔ FirstPeakExit x.val H u.val.val := by
  unfold RankOutlet FirstPeakExit
  have same : Relation.EqvGen RankEdge (core x) u ↔ Relation.EqvGen PeakEdge x u.val := by
    rw [peak_component_iff_josephus_rank,core_of_odd]
  rw [same,peak_component_iff_common_iterate]
  constructor
  · rintro ⟨⟨a,b,eq,left,right⟩,pending⟩
    have b0 : b=0 := by
      by_contra! nonzero
      have low := (right 1 (by omega)).2
      change collatz u.val.val≤H at low
      rw [collatz_odd u.property] at low
      omega
    subst b
    refine ⟨a,eq,fun i hi => (left i hi).2,?_⟩
    rwa [collatz_odd u.property]
  · rintro ⟨t,eq,bounds,tall⟩
    refine ⟨⟨t,0,eq,fun i hi => ⟨orbitPositive x.property.1 i,bounds i hi⟩,
      fun i hi => by rw [show i=0 by omega]; exact u.val.property⟩,?_⟩
    rwa [collatz_odd u.property] at tall

theorem first_peak_exit_unique {x H u v : Nat} (hu : FirstPeakExit x H u)
    (hv : FirstPeakExit x H v) : u=v := by
  obtain ⟨a,ha,la,ea⟩ := hu
  obtain ⟨b,hb,lb,eb⟩ := hv
  have ab : a≤b := by
    by_contra! lt
    have step := la (b+1) (by omega)
    change collatz (citer b x)≤H at step
    rw [hb] at step
    omega
  have ba : b≤a := by
    by_contra! lt
    have step := lb (a+1) (by omega)
    change collatz (citer a x)≤H at step
    rw [ha] at step
    omega
  rw [show a=b by omega] at ha
  exact ha.symm.trans hb

private theorem outletOdd {H u : Nat} (inside : u≤H) (high : H<collatz u) :
    u%2=1 := by
  rcases Nat.mod_two_eq_zero_or_one u with e|o
  · rw [collatz_even e] at high
    omega
  · exact o

theorem rank_outlet_unique {H : Nat} {x : PeakState H} {u v : OddPeakState H}
    (hu : RankOutlet x u) (hv : RankOutlet x v) : u=v :=
  Subtype.ext (Subtype.ext (first_peak_exit_unique
    ((rank_outlet_iff_first_exit x u).1 hu) ((rank_outlet_iff_first_exit x v).1 hv)))

/-- For a fixed seed, boundedness at a cap can be read off from its
whole rank component. Other components' outlets are irrelevant. -/
theorem peak_bounded_iff_no_rank_outlet {H : Nat} (x : PeakState H) :
    (∀ i, citer i x.val≤H) ↔ ¬ ∃ u : OddPeakState H, RankOutlet x u := by
  constructor
  · rintro bound ⟨u,h⟩
    obtain ⟨t,eq,_,tall⟩ := (rank_outlet_iff_first_exit x u).1 h
    have ht := bound (t+1)
    change collatz (citer t x.val)≤H at ht
    rw [eq] at ht
    omega
  · intro no i
    by_contra! tall
    have ex : ∃ i, H<citer i x.val := ⟨i,tall⟩
    let m := Nat.find ex
    have high : H<citer m x.val := Nat.find_spec ex
    have mp : 0<m := by
      by_contra! h
      rw [show m=0 by omega] at high
      change H<x.val at high
      exact (Nat.not_lt_of_ge x.property.2) high
    have bounded (j : Nat) (h : j<m) : citer j x.val≤H := by
      by_contra! jHigh
      have jm := Nat.find_min' ex jHigh
      change m≤j at jm
      omega
    let t := m-1
    have tm : t<m := by dsimp [t]; omega
    have mS : m=t+1 := by dsimp [t]; omega
    let u := citer t x.val
    have out : H<collatz u := by rw [mS] at high; exact high
    let node : OddPeakState H :=
      ⟨⟨u,orbitPositive x.property.1 t,bounded t tm⟩,outletOdd (bounded t tm) out⟩
    exact no ⟨node,(rank_outlet_iff_first_exit x node).2
      ⟨t,rfl,fun j h => bounded j (by omega),out⟩⟩

/-- Increasing the cap below the next peak cannot change the first
outlet, even if incoming edges change the undirected component. -/
theorem first_peak_exit_persists {x H K u : Nat} (h : FirstPeakExit x H u)
    (inc : H≤K) (below : K<collatz u) : FirstPeakExit x K u := by
  obtain ⟨t,eq,low,_⟩ := h
  exact ⟨t,eq,fun i hi => (low i hi).trans inc,below⟩

/-- If the seed is not already above half the cap, the odd exit
must have been entered by halving, or equal the seed. In either
case the next actual peak is at most 3*floor(H/2)+1. -/
theorem first_peak_exit_corridor {x H u : Nat} (hx : 2*x≤H)
    (h : FirstPeakExit x H u) :
    u%2=1 ∧ 2*u≤H ∧ H<3*u+1 ∧ 3*u+1≤3*(H/2)+1 := by
  obtain ⟨t,eq,low,high⟩ := h
  have ub : u≤H := eq ▸ low t (Nat.le_refl t)
  have odd := outletOdd ub high
  have twice : 2*u≤H := by
    cases t with
    | zero =>
      change x=u at eq
      omega
    | succ k =>
      change collatz (citer k x)=u at eq
      have before := low k (by omega)
      rcases Nat.mod_two_eq_zero_or_one (citer k x) with e|o
      · rw [collatz_even e] at eq
        omega
      · rw [collatz_odd o] at eq
        omega
  rw [collatz_odd odd] at high
  exact ⟨odd,twice,high,by omega⟩

/-- The upper edge of the corridor is attained after a genuine
forward prefix: 7 -> 22 -> 11 -> 34. The smaller next cap 33
therefore still has the same outlet. -/
theorem exit_corridor_sharp_seven :
    FirstPeakExit 7 22 11 ∧ FirstPeakExit 7 33 11 ∧ 3*(22/2)+1=34 := by
  have exit : FirstPeakExit 7 22 11 := by
    refine ⟨2,by decide,?_ ,by decide⟩
    intro i hi
    have casesI : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases casesI with rfl|rfl|rfl <;> decide
  exact ⟨exit,first_peak_exit_persists exit (by decide) (by decide),by decide⟩

/-- Jump over all intermediate caps to the next actual record. -/
def PeakJump (x H K : Nat) : Prop :=
  ∃ u, FirstPeakExit x H u ∧ K=collatz u

private theorem jump_strict_and_attained {x H K : Nat} (h : PeakJump x H K) :
    H<K ∧ ∃ i, citer i x=K := by
  obtain ⟨u,⟨i,eq,_,high⟩,hk⟩ := h
  refine ⟨hk.symm ▸ high,i+1,?_⟩
  change collatz (citer i x)=K
  rw [eq,hk]

/-- For the fixed seed, skipping levels via its unique rank outlets
terminates exactly when its orbit is bounded. If it terminates, the
answer is the least valid height not below the starting cap. -/
theorem finite_peak_jump_iff_bounded {x H : Nat} (pos : 0<x) (start : x≤H) :
    (∃ B, ∀ i, citer i x≤B) ↔
      ∃ K, Relation.ReflTransGen (PeakJump x) H K ∧ (∀ i, citer i x≤K) ∧
        ∀ B, H≤B → (∀ i, citer i x≤B) → K≤B := by
  constructor
  · rintro ⟨B,bound⟩
    have forward (d h : Nat) (seed : x≤h) (room : B-h≤d) :
        ∃ K, Relation.ReflTransGen (PeakJump x) h K ∧ (∀ i, citer i x≤K) := by
      induction d using Nat.strongRecOn generalizing h with
      | ind d ih =>
        by_cases done : ∀ i, citer i x≤h
        · exact ⟨h,.refl,done⟩
        · let v : PeakState h := ⟨x,pos,seed⟩
          have existsOut : ∃ u : OddPeakState h, RankOutlet v u :=
            Classical.byContradiction (fun no => done ((peak_bounded_iff_no_rank_outlet v).2 no))
          obtain ⟨u,hu⟩ := existsOut
          let k := collatz u.val.val
          have j : PeakJump x h k := ⟨u.val.val,(rank_outlet_iff_first_exit v u).1 hu,rfl⟩
          obtain ⟨lt,i,atK⟩ := jump_strict_and_attained j
          have kB : k≤B := atK ▸ bound i
          obtain ⟨K,path,last⟩ := ih (B-k) (by omega) k (by omega) (by omega)
          exact ⟨K,Relation.ReflTransGen.head j path,last⟩
    obtain ⟨K,path,last⟩ := forward (B-H) H start (Nat.le_refl _)
    refine ⟨K,path,last,fun C init stable => ?_⟩
    induction path with
    | refl => exact init
    | tail _ step _ =>
      obtain ⟨_,i,atK⟩ := jump_strict_and_attained step
      exact atK ▸ stable i
  · rintro ⟨K,_,bound,_⟩
    exact ⟨K,bound⟩

end RankOutlets

end JosephusPeakBridge

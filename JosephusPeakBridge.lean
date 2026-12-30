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

section LeaderTransfers

/-- Adding one undirected connection can only join the two old
components of its endpoints, even for an infinite ambient graph. -/
theorem single_edge_component_update {α : Type*} (r : α → α → Prop) (u v x y : α) :
    Relation.EqvGen (fun a b => r a b ∨ (a=u ∧ b=v)) x y ↔
      Relation.EqvGen r x y ∨
      (Relation.EqvGen r x u ∧ Relation.EqvGen r v y) ∨
      (Relation.EqvGen r x v ∧ Relation.EqvGen r u y) := by
  let e := Relation.EqvGen r
  have refl : ∀ a, e a a := fun a => .refl a
  have sym : ∀ {a b}, e a b → e b a := fun h => .symm _ _ h
  have trans : ∀ {a b c}, e a b → e b c → e a c := fun h k => .trans _ _ _ h k
  change Relation.EqvGen (fun a b => r a b ∨ (a=u ∧ b=v)) x y ↔
    e x y ∨ (e x u ∧ e v y) ∨ (e x v ∧ e u y)
  constructor
  · intro h
    induction h with
    | rel a b h =>
      rcases h with h|⟨rfl,rfl⟩
      · exact Or.inl (.rel _ _ h)
      · exact Or.inr (Or.inl ⟨refl _,refl _⟩)
    | refl a => exact Or.inl (refl a)
    | symm a b _ ih =>
      rcases ih with h|⟨h,k⟩|⟨h,k⟩
      · exact Or.inl (sym h)
      · exact Or.inr (Or.inr ⟨sym k,sym h⟩)
      · exact Or.inr (Or.inl ⟨sym k,sym h⟩)
    | trans a b c _ _ hab hbc =>
      rcases hab with p|⟨p,q⟩|⟨p,q⟩ <;> rcases hbc with s|⟨s,t⟩|⟨s,t⟩
      · exact Or.inl (trans p s)
      · exact Or.inr (Or.inl ⟨trans p s,t⟩)
      · exact Or.inr (Or.inr ⟨trans p s,t⟩)
      · exact Or.inr (Or.inl ⟨p,trans q s⟩)
      · exact Or.inr (Or.inl ⟨p,t⟩)
      · exact Or.inl (trans p t)
      · exact Or.inr (Or.inr ⟨p,trans q s⟩)
      · exact Or.inl (trans p t)
      · exact Or.inr (Or.inr ⟨p,t⟩)
  · have lift : e ≤ Relation.EqvGen (fun a b => r a b ∨ (a=u ∧ b=v)) :=
      Relation.EqvGen.mono fun _ _ h => Or.inl h
    have edge : Relation.EqvGen (fun a b => r a b ∨ (a=u ∧ b=v)) u v :=
      .rel _ _ (Or.inr ⟨rfl,rfl⟩)
    rintro (h|⟨h,k⟩|⟨h,k⟩)
    · exact lift _ _ h
    · exact .trans _ _ _ (lift _ _ h) (.trans _ _ _ edge (lift _ _ k))
    · exact .trans _ _ _ (lift _ _ h) (.trans _ _ _ (.symm _ _ edge) (lift _ _ k))

/-- A seed gains its first smaller competitor at this one step. -/
def NewlyCovered {α : Type*} (r s : α → α → Prop) (value : α → Nat) (x : α) : Prop :=
  (∀ y, Relation.EqvGen r x y → value x≤value y) ∧
    ∃ y, Relation.EqvGen s x y ∧ value y<value x

private theorem seed_eq_leader {α : Type*} {r : α → α → Prop} {value : α → Nat}
    (inj : Function.Injective value) {x a leader : α}
    (ha : Relation.EqvGen r a leader)
    (min : ∀ y, Relation.EqvGen r a y → value leader≤value y)
    (atA : Relation.EqvGen r x a)
    (uncovered : ∀ y, Relation.EqvGen r x y → value x≤value y) : x=leader := by
  apply inj
  have low := min x (.symm _ _ atA)
  have high := uncovered leader (.trans _ _ _ atA ha)
  omega

/-- If two components are distinct, exactly their larger minimum
gets its first smaller competitor. A redundant edge clears no seeds. -/
theorem one_edge_newly_covered_iff {α : Type*} (r : α → α → Prop)
    (value : α → Nat) (inj : Function.Injective value) (u v a b x : α)
    (ua : Relation.EqvGen r u a) (vb : Relation.EqvGen r v b)
    (amin : ∀ y, Relation.EqvGen r u y → value a≤value y)
    (bmin : ∀ y, Relation.EqvGen r v y → value b≤value y) :
    NewlyCovered r (fun p q => r p q ∨ (p=u ∧ q=v)) value x ↔
      ¬ Relation.EqvGen r u v ∧
        ((x=a ∧ value b<value a) ∨ (x=b ∧ value a<value b)) := by
  constructor
  · rintro ⟨old,y,edge,small⟩
    have separate : ¬ Relation.EqvGen r u v := by
      intro uv
      apply Nat.not_lt_of_ge (old y ?_) small
      rcases (single_edge_component_update r u v x y).1 edge with h|⟨h,k⟩|⟨h,k⟩
      · exact h
      · exact .trans _ _ _ h (.trans _ _ _ uv k)
      · exact .trans _ _ _ h (.trans _ _ _ (.symm _ _ uv) k)
    refine ⟨separate,?_⟩
    rcases (single_edge_component_update r u v x y).1 edge with h|⟨h,k⟩|⟨h,k⟩
    · exact (Nat.not_lt_of_ge (old y h) small).elim
    · have xa := seed_eq_leader inj ua amin h old
      exact Or.inl ⟨xa,xa ▸ Nat.lt_of_le_of_lt (bmin y k) small⟩
    · have xb := seed_eq_leader inj vb bmin h old
      exact Or.inr ⟨xb,xb ▸ Nat.lt_of_le_of_lt (amin y k) small⟩
  · rintro ⟨sep,⟨eq,small⟩|⟨eq,small⟩⟩
    · subst x
      exact ⟨fun y ay => amin y (.trans _ _ _ ua ay),b,
        (single_edge_component_update r u v a b).2 (Or.inr (Or.inl ⟨.symm _ _ ua,vb⟩)),small⟩
    · subst x
      exact ⟨fun y by' => bmin y (.trans _ _ _ vb by'),a,
        (single_edge_component_update r u v b a).2 (Or.inr (Or.inr ⟨.symm _ _ vb,ua⟩)),small⟩

private theorem component_min_exists {α : Type*} (r : α → α → Prop)
    (value : α → Nat) (u : α) :
    ∃ a, Relation.EqvGen r u a ∧ ∀ y, Relation.EqvGen r u y → value a≤value y := by
  classical
  have ex : ∃ n, ∃ a, Relation.EqvGen r u a ∧ value a=n := ⟨value u,u,.refl _,rfl⟩
  obtain ⟨a,ua,eq⟩ := Nat.find_spec ex
  refine ⟨a,ua,fun y uy => ?_⟩
  rw [eq]
  exact Nat.find_min' ex ⟨y,uy,rfl⟩

theorem one_edge_exactly_one_newly_covered {α : Type*} (r : α → α → Prop)
    (value : α → Nat) (inj : Function.Injective value) (u v : α) :
    (∃! x, NewlyCovered r (fun a b => r a b ∨ (a=u ∧ b=v)) value x) ↔
      ¬ Relation.EqvGen r u v := by
  constructor
  · rintro ⟨x,h,_⟩
    obtain ⟨a,ua,amin⟩ := component_min_exists r value u
    obtain ⟨b,vb,bmin⟩ := component_min_exists r value v
    exact ((one_edge_newly_covered_iff r value inj u v a b x ua vb amin bmin).1 h).1
  · intro sep
    obtain ⟨a,ua,amin⟩ := component_min_exists r value u
    obtain ⟨b,vb,bmin⟩ := component_min_exists r value v
    have distinct : value a≠value b := by
      intro eq
      have ab := inj eq
      exact sep (.trans _ _ _ ua (.trans _ _ _ (.refl _ : Relation.EqvGen r a a)
        (.symm _ _ (ab.symm ▸ vb))))
    have result (x : α) := one_edge_newly_covered_iff r value inj u v a b x ua vb amin bmin
    by_cases lt : value a<value b
    · refine ⟨b,(result b).2 ⟨sep,Or.inr ⟨rfl,lt⟩⟩,?_⟩
      intro y hy
      rcases ((result y).1 hy).2 with ⟨_,contra⟩|⟨eq,_⟩
      · omega
      · exact eq
    · have gt : value b<value a := by omega
      refine ⟨a,(result a).2 ⟨sep,Or.inl ⟨rfl,gt⟩⟩,?_⟩
      intro y hy
      rcases ((result y).1 hy).2 with ⟨eq,_⟩|⟨_,contra⟩
      · exact eq
      · omega

/-- The first k even ranks on a fixed ambient domain. -/
def RankPrefix {H : Nat} (k : Nat) (a b : OddPeakState H) : Prop :=
  ∃ j<k, a.val.val=2*j+1 ∧ b.val.val=oddAnchor (rankSeat j)

private def rankFrom {H k : Nat} (h : 6*k+4≤H) : OddPeakState H :=
  ⟨⟨2*k+1,by omega,by omega⟩,by change (2*k+1)%2=1; omega⟩

private def rankTo {H k : Nat} (h : 6*k+4≤H) : OddPeakState H :=
  core ⟨rankSeat k,by rw [seat_even_rank]; omega,by rw [seat_even_rank]; omega⟩

theorem rank_prefix_succ {H k : Nat} (h : 6*k+4≤H) :
    @RankPrefix H (k+1) =
      fun a b => RankPrefix k a b ∨ (a=rankFrom h ∧ b=rankTo h) := by
  funext a b
  apply propext
  constructor
  · rintro ⟨i,lt,ha,hb⟩
    by_cases eq : i=k
    · subst i
      exact Or.inr ⟨Subtype.ext (Subtype.ext ha),Subtype.ext (Subtype.ext hb)⟩
    · exact Or.inl ⟨i,by omega,ha,hb⟩
  · rintro (⟨i,lt,ha,hb⟩|⟨rfl,rfl⟩)
    · exact ⟨i,by omega,ha,hb⟩
    · exact ⟨k,by omega,rfl,rfl⟩

theorem rank_prefix_succ_matches_height {k : Nat} :
    @RankPrefix (6*k+4) (k+1) = @RankEdge (6*k+4) := by
  funext a b
  apply propext
  constructor
  · rintro ⟨j,lt,ha,hb⟩
    exact ⟨j,by rw [seat_even_rank]; omega,
      ha.trans (oddAnchor_odd (by omega)).symm,hb⟩
  · rintro ⟨j,h,ha,hb⟩
    rw [seat_even_rank] at h
    exact ⟨j,by omega,ha.trans (oddAnchor_odd (by omega)),hb⟩

/-- At an even admission height h the odd vertex set is unchanged
from h-1. This explicit equivalence leaves every vertex label fixed. -/
def beforeRankAdmission (k : Nat) : OddPeakState (6*k+4) ≃ OddPeakState (6*k+3) where
  toFun a := ⟨⟨a.val.val,a.val.property.1,by
    have hi := a.val.property.2
    have odd := a.property
    omega⟩,a.property⟩
  invFun a := ⟨⟨a.val.val,a.val.property.1,a.val.property.2.trans (by omega)⟩,a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem before_rank_edge_iff {k : Nat} (a b : OddPeakState (6*k+4)) :
    RankPrefix k a b ↔ RankEdge (beforeRankAdmission k a) (beforeRankAdmission k b) := by
  change (∃ j<k, a.val.val=2*j+1 ∧ b.val.val=oddAnchor (rankSeat j)) ↔
    ∃ j, 2*rankSeat j≤6*k+3 ∧
      a.val.val=oddAnchor (2*j+1) ∧ b.val.val=oddAnchor (rankSeat j)
  constructor
  · rintro ⟨j,lt,ha,hb⟩
    exact ⟨j,by rw [seat_even_rank]; omega,
      ha.trans (oddAnchor_odd (by omega)).symm,hb⟩
  · rintro ⟨j,h,ha,hb⟩
    rw [seat_even_rank] at h
    exact ⟨j,by omega,ha.trans (oddAnchor_odd (by omega)),hb⟩

theorem rank_prefix_matches_before_height {k : Nat} (a b : OddPeakState (6*k+4)) :
    Relation.EqvGen (RankPrefix k) a b ↔
      Relation.EqvGen RankEdge (beforeRankAdmission k a) (beforeRankAdmission k b) := by
  constructor
  · intro h
    induction h with
    | rel a b e => exact .rel _ _ ((before_rank_edge_iff a b).1 e)
    | refl a => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ p q => exact .trans _ _ _ p q
  · intro h
    let f := (beforeRankAdmission k).symm
    have lift {a b : OddPeakState (6*k+3)} (h : Relation.EqvGen RankEdge a b) :
        Relation.EqvGen (RankPrefix k) (f a) (f b) := by
      induction h with
      | rel a b e =>
        apply Relation.EqvGen.rel
        exact (before_rank_edge_iff (f a) (f b)).2 (by simpa only [f, Equiv.apply_symm_apply])
      | refl a => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ p q => exact .trans _ _ _ p q
    simpa only [f, Equiv.symm_apply_apply] using lift h

/-- An odd seed is first cleared at the height of rank 2*k+2. -/
def RankNewlyCovered (k : Nat) (x : OddPeakState (6*k+4)) : Prop :=
  (∀ y, Relation.EqvGen RankEdge (beforeRankAdmission k x) (beforeRankAdmission k y) →
    x.val.val≤y.val.val) ∧
  ∃ y, Relation.EqvGen RankEdge x y ∧ y.val.val<x.val.val

/-- At every Josephus rank event, either the edge is redundant and no
odd seed gets its first smaller competitor, or exactly one seed does.
The relations used here are the actual before/after height relations. -/
theorem rank_admission_unique_new_odd_seed (k : Nat) :
    let H := 6*k+4
    (∃! x : OddPeakState H, RankNewlyCovered k x) ↔
      ¬ Relation.EqvGen RankEdge
        (beforeRankAdmission k (rankFrom (H:=H) (k:=k) (by omega)))
        (beforeRankAdmission k (rankTo (H:=H) (k:=k) (by omega))) := by
  dsimp only
  have inj : Function.Injective (fun a : OddPeakState (6*k+4) => a.val.val) :=
    fun _ _ h => Subtype.ext (Subtype.ext h)
  simp only [RankNewlyCovered,← rank_prefix_matches_before_height,← rank_prefix_succ_matches_height]
  have update := rank_prefix_succ (H:=6*k+4) (k:=k) (Nat.le_refl _)
  rw [update]
  exact one_edge_exactly_one_newly_covered _ _ inj _ _

private theorem before_rank_connected_iff_closes (k : Nat) :
    Relation.EqvGen RankEdge
        (beforeRankAdmission k (rankFrom (H:=6*k+4) (k:=k) (by omega)))
        (beforeRankAdmission k (rankTo (H:=6*k+4) (k:=k) (by omega))) ↔
      RankCloses (2*k+1) (by omega) := by
  have congr {H : Nat} (h : H=3*(2*k+1)) (a b : OddPeakState H)
      (la : a.val.val=2*k+1) (lb : b.val.val=oddAnchor ((3*(2*k+1)+1)/2)) :
      Relation.EqvGen RankEdge a b ↔ RankCloses (2*k+1) (by omega) := by
    subst H
    let o : (2*k+1)%2=1 := by omega
    have ea : a=core (preCloseSeed (2*k+1) o) := by
      apply Subtype.ext
      apply Subtype.ext
      change a.val.val=oddAnchor (2*k+1)
      rw [oddAnchor_odd o]
      exact la
    have eb : b=core (preCloseSeat (2*k+1) o) := Subtype.ext (Subtype.ext lb)
    rw [ea,eb]
    exact Iff.rfl
  apply congr (by omega)
  · rfl
  · change oddAnchor (rankSeat k)=_
    rw [seat_even_rank,show (3*(2*k+1)+1)/2=3*k+2 by omega]

/-- The very same insertion is classified by its two possible jobs:
one new smaller-source certificate, or a genuine cycle closure. -/
theorem rank_unique_clearance_iff_not_closing (k : Nat) :
    (∃! x, RankNewlyCovered k x) ↔ ¬ RankCloses (2*k+1) (by omega) :=
  (rank_admission_unique_new_odd_seed k).trans (not_congr (before_rank_connected_iff_closes k))

theorem rank_closing_clears_none (k : Nat) (closed : RankCloses (2*k+1) (by omega)) :
    ¬ ∃ x, RankNewlyCovered k x := by
  intro hit
  obtain ⟨x,hx⟩ := hit
  have before := (before_rank_connected_iff_closes k).2 closed
  have plus := rank_prefix_succ (H:=6*k+4) (k:=k) (Nat.le_refl _)
  have inj : Function.Injective (fun a : OddPeakState (6*k+4) => a.val.val) :=
    fun _ _ h => Subtype.ext (Subtype.ext h)
  let r := @RankPrefix (6*k+4) k
  let u := rankFrom (H:=6*k+4) (k:=k) (by omega)
  let v := rankTo (H:=6*k+4) (k:=k) (by omega)
  obtain ⟨a,ua,amin⟩ := component_min_exists r (fun a => a.val.val) u
  obtain ⟨b,vb,bmin⟩ := component_min_exists r (fun a => a.val.val) v
  have new' : NewlyCovered r (fun a b => r a b ∨ (a=u ∧ b=v)) (fun a => a.val.val) x := by
    simp only [RankNewlyCovered,← rank_prefix_matches_before_height,← rank_prefix_succ_matches_height,
      plus] at hx
    exact hx
  have nc := ((one_edge_newly_covered_iff r _ inj u v a b x ua vb amin bmin).1 new').1
  exact nc ((rank_prefix_matches_before_height u v).2 before)

private def raiseOddCap {H K : Nat} (HK : H≤K) (x : OddPeakState H) : OddPeakState K :=
  ⟨⟨x.val.val,x.val.property.1,x.val.property.2.trans HK⟩,x.property⟩

private theorem raiseRankComponent {H K : Nat} (HK : H≤K) {x y : OddPeakState H}
    (h : Relation.EqvGen RankEdge x y) :
    Relation.EqvGen RankEdge (raiseOddCap HK x) (raiseOddCap HK y) := by
  induction h with
  | rel a b e =>
    obtain ⟨i,cap,ha,hb⟩ := e
    exact .rel _ _ ⟨i,cap.trans HK,ha,hb⟩
  | refl a => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ p q => exact .trans _ _ _ p q

/-- First clearances at distinct rank admissions name distinct odd
seeds. This compares actual heights, not just two runs of a scanner. -/
theorem rank_clearance_no_repeated_seed {k l : Nat} (lt : k<l)
    {x : OddPeakState (6*k+4)} {y : OddPeakState (6*l+4)}
    (hx : RankNewlyCovered k x) (hy : RankNewlyCovered l y) : x.val.val≠y.val.val := by
  intro eq
  have cap : 6*k+4≤6*l+3 := by omega
  obtain ⟨w,hxw,small⟩ := hx.2
  let z := (beforeRankAdmission l).symm (raiseOddCap cap w)
  have ey : raiseOddCap cap x=beforeRankAdmission l y := Subtype.ext (Subtype.ext eq)
  have wz : raiseOddCap cap w=beforeRankAdmission l z :=
    ((beforeRankAdmission l).apply_symm_apply _).symm
  have edge := raiseRankComponent cap hxw
  rw [ey,wz] at edge
  have contra := hy.1 z edge
  change y.val.val≤w.val.val at contra
  omega

/-- Odd seed x has some strictly smaller odd competitor at height H. -/
def OddClearedAt (x H : Nat) : Prop :=
  ∃ a b : OddPeakState H, a.val.val=x ∧ b.val.val<x ∧ Relation.EqvGen RankEdge a b

private theorem rank_edge_strict_domain {H : Nat} {a b : OddPeakState H}
    (h : RankEdge a b) : a.val.val<H ∧ b.val.val<H := by
  obtain ⟨k,cap,ha,hb⟩ := h
  rw [seat_even_rank] at cap hb
  rw [ha,oddAnchor_odd (by omega),hb]
  have bmax := (oddAnchor_spec (n:=3*k+2) (by omega)).2.1
  omega

private def lowerStrictCap {H : Nat} (a : OddPeakState H)
    (h : a.val.val<H) : OddPeakState (H-1) :=
  ⟨⟨a.val.val,a.val.property.1,by omega⟩,a.property⟩

private theorem component_strict_domain_iff {H : Nat} {a b : OddPeakState H}
    (h : Relation.EqvGen RankEdge a b) : a.val.val<H ↔ b.val.val<H := by
  induction h with
  | rel a b e =>
    obtain ⟨ha,hb⟩ := rank_edge_strict_domain e
    exact ⟨fun _ => hb, fun _ => ha⟩
  | refl a => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ p q => exact p.trans q

private theorem lower_rank_component_when_no_admission {H : Nat}
    (no : ∀ i, 2*rankSeat i≠H) {a b : OddPeakState H}
    (h : Relation.EqvGen RankEdge a b) (ha : a.val.val<H) (hb : b.val.val<H) :
    Relation.EqvGen RankEdge (lowerStrictCap a ha) (lowerStrictCap b hb) := by
  induction h with
  | rel a b e =>
    obtain ⟨i,cap,ha',hb'⟩ := e
    have strict := no i
    exact .rel _ _ ⟨i,by omega,ha',hb'⟩
  | refl a => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ (ih hb ha)
  | trans a b c p _ ihP ihQ =>
    have hm := (component_strict_domain_iff p).1 ha
    exact .trans _ _ _ (ihP ha hm) (ihQ hm hb)

/-- A fixed odd seed has a smaller competitor at some finite height
if and only if it is the seed newly cleared by a rank admission.
This does not assert that every odd seed ever appears. -/
theorem odd_cleared_somewhere_iff_rank_clearance (x : Nat) :
    (∃ H, OddClearedAt x H) ↔ ∃ (k : Nat) (a : OddPeakState (6*k+4)),
      a.val.val=x ∧ RankNewlyCovered k a := by
  constructor
  · classical
    intro hit
    let H := Nat.find hit
    obtain ⟨a,b,ax,small,join⟩ : OddClearedAt x H := Nat.find_spec hit
    have positive : 0<H := by
      have h₁ := a.val.property.1
      have h₂ := a.val.property.2
      omega
    have noEarlier : ¬ OddClearedAt x (H-1) := by
      intro early
      have h := Nat.find_min' hit early
      change H≤H-1 at h
      omega
    have event : ∃ k, H=6*k+4 := by
      by_contra! missing
      have no (i : Nat) : 2*rankSeat i≠H := by
        rw [seat_even_rank]
        intro e
        exact missing i (by omega)
      have bv : b.val.val≤H := b.val.property.2
      have hb : b.val.val<H := by
        have av : a.val.val≤H := a.val.property.2
        omega
      have ha := (component_strict_domain_iff join).2 hb
      exact noEarlier ⟨lowerStrictCap a ha,lowerStrictCap b hb,ax,small,
        lower_rank_component_when_no_admission no join ha hb⟩
    obtain ⟨k,eq⟩ := event
    have pack {C : Nat} (a b : OddPeakState C) (ax : a.val.val=x) (small : b.val.val<x)
        (join : Relation.EqvGen RankEdge a b) (eq : C=6*k+4)
        (no : ¬ OddClearedAt x (C-1)) :
        ∃ a : OddPeakState (6*k+4), a.val.val=x ∧ RankNewlyCovered k a := by
      subst C
      refine ⟨a,ax,?_,b,join,by omega⟩
      intro y old
      by_contra! lt
      apply no
      have e : 6*k+4-1=6*k+3 := by omega
      rw [e]
      exact ⟨beforeRankAdmission k a,beforeRankAdmission k y,ax,by
        change y.val.val<x; omega,old⟩
    exact ⟨k,pack a b ax small join eq noEarlier⟩
  · rintro ⟨k,a,ax,new'⟩
    obtain ⟨b,edge,small⟩ := new'.2
    exact ⟨6*k+4,a,b,ax,by omega,edge⟩

/-- The remaining pointwise obligation is exactly surjectivity of the
one-new-seed events onto the positive odd seeds above 1. Even seeds
already have a smaller odd representative in their starting layer. -/
theorem reaches_one_iff_all_odd_rank_clearances :
    (∀ n : Nat, 0<n → ∃ t, citer t n=1) ↔
      ∀ x : Nat, 1<x → x%2=1 → ∃ (k : Nat) (a : OddPeakState (6*k+4)),
        a.val.val=x ∧ RankNewlyCovered k a := by
  rw [reaches_one_iff_josephus_rank_coverage]
  constructor
  · intro cover n big odd
    obtain ⟨H,x,w,eq,small,h⟩ := cover n big
    apply (odd_cleared_somewhere_iff_rank_clearance n).1
    have cx : (core x).val.val=n := by rw [core_val,eq,oddAnchor_odd odd]
    exact ⟨H,core x,w,cx,small,h⟩
  · intro clear n big
    rcases Nat.mod_two_eq_zero_or_one n with e|o
    · let x : PeakState n := ⟨n,by omega,Nat.le_refl _⟩
      have ple := (oddAnchor_spec (n:=n/2) (by omega)).2.1
      have small : (core x).val.val<n := by
        change oddAnchor n<n
        rw [anchor_even (by omega) e]
        omega
      exact ⟨n,x,core x,rfl,small,.refl _⟩
    · obtain ⟨H,a,b,ax,small,h⟩ :=
        (odd_cleared_somewhere_iff_rank_clearance n).2 (clear n big o)
      refine ⟨H,a.val,b,ax,small,?_⟩
      simpa only [core_of_odd] using h

end LeaderTransfers

section ExplicitClearances

private theorem odd_cleared_at_iff_peak {x H : Nat} (odd : x%2=1) (cap : x≤H) :
    OddClearedAt x H ↔ ∃ y : PeakState H, y.val<x ∧
      Relation.EqvGen PeakEdge (⟨x,by omega,cap⟩ : PeakState H) y := by
  let start : PeakState H := ⟨x,by omega,cap⟩
  let a : OddPeakState H := ⟨start,odd⟩
  have h := smaller_peak_source_iff_josephus_rank start
  change _ ↔ ∃ y : PeakState H, y.val<start.val ∧ Relation.EqvGen PeakEdge start y
  rw [h]
  constructor
  · rintro ⟨u,w,eq,small,path⟩
    have ua : u=a := Subtype.ext (Subtype.ext eq)
    exact ⟨w,small,by rw [show start=a.val from rfl,core_of_odd,← ua]; exact path⟩
  · rintro ⟨w,small,path⟩
    refine ⟨a,w,rfl,small,?_⟩
    rw [show a=core start from (core_of_odd a).symm]
    exact path

/-- Before twice an odd seed no edge can reach it. If x is not 2
modulo 3, its component stays on its own doubling chain all the way
up to, but not including, its first odd departure height. -/
theorem no_odd_clearance_before_first_admissions {x H : Nat} (odd : x%2=1) (cap : x≤H)
    (low : H<2*x ∨ (H<3*x+1 ∧ x%3≠2)) : ¬ OddClearedAt x H := by
  have top : H<3*x+1 := by rcases low with l|⟨l,_⟩ <;> omega
  let fixed : PeakState H := ⟨x,by omega,cap⟩
  let P (a : PeakState H) : Prop := a.val=x ∨ (2*x≤H ∧ a.val=2*x)
  have keep (a b : PeakState H) (e : PeakEdge a b) : P a ↔ P b := by
    have aa := a.property.2
    have bb := b.property.2
    change collatz a.val=b.val at e
    dsimp only [P]
    rcases Nat.mod_two_eq_zero_or_one a.val with h|h
    · rw [collatz_even h] at e
      omega
    · rw [collatz_odd h] at e
      omega
  intro h
  obtain ⟨y,small,edge⟩ := (odd_cleared_at_iff_peak odd cap).1 h
  have py := (peak_component_preserves_cut keep edge).1 (Or.inl rfl)
  dsimp only [P] at py
  omega

/-- Odd seeds equal to 2 modulo 3 are first cleared at twice their
value, by a two-step route from their strictly smaller odd predecessor. -/
theorem odd_clearance_height_mod_three_two {x H : Nat} (odd : x%2=1) (m : x%3=2)
    (cap : x≤H) : OddClearedAt x H ↔ 2*x≤H := by
  constructor
  · intro h
    by_contra! low
    exact no_odd_clearance_before_first_admissions odd cap (Or.inl low) h
  · intro high
    let p := (2*x-1)/3
    have eq : 3*p+1=2*x := by dsimp only [p]; omega
    let a : PeakState H := ⟨p,by omega,by omega⟩
    let b : PeakState H := ⟨2*x,by omega,high⟩
    let c : PeakState H := ⟨x,by omega,cap⟩
    have ab : PeakEdge a b := (collatz_odd (by change p%2=1; omega)).trans eq
    have bc : PeakEdge b c := by change collatz (2*x)=x; rw [collatz_even (by omega)]; omega
    exact (odd_cleared_at_iff_peak odd cap).2 ⟨a,by change p<x; omega,
      .symm _ _ (.trans _ _ _ (.rel _ _ ab) (.rel _ _ bc))⟩

/-- The departure of x itself clears x precisely at height 3*x+1
in the branch that drops after two halvings and has no earlier
smaller odd predecessor. -/
theorem odd_clearance_height_mod_four_one {x H : Nat} (big : 1<x) (four : x%4=1)
    (m : x%3≠2) (cap : x≤H) : OddClearedAt x H ↔ 3*x+1≤H := by
  have odd : x%2=1 := by omega
  constructor
  · intro h
    by_contra! low
    exact no_odd_clearance_before_first_admissions odd cap (Or.inr ⟨low,m⟩) h
  · intro high
    let a : PeakState H := ⟨x,by omega,cap⟩
    let b : PeakState H := ⟨3*x+1,by omega,high⟩
    let c : PeakState H := ⟨(3*x+1)/2,by omega,by omega⟩
    let d : PeakState H := ⟨(3*x+1)/4,by omega,by omega⟩
    have ab : PeakEdge a b := collatz_odd odd
    have bc : PeakEdge b c := by
      change collatz (3*x+1)=(3*x+1)/2
      exact collatz_even (by omega)
    have cd : PeakEdge c d := by
      change collatz ((3*x+1)/2)=(3*x+1)/4
      rw [collatz_even (by omega)]
      omega
    exact (odd_cleared_at_iff_peak odd cap).2 ⟨d,by change (3*x+1)/4<x; omega,
      .trans _ _ _ (.rel _ _ ab) (.trans _ _ _ (.rel _ _ bc) (.rel _ _ cd))⟩

/-- A smaller, earlier source in the original departure's component
need not have a certificate yet. This family clears that source,
not the departure that inserts the edge. -/
theorem odd_clearance_height_mod48_three (k H : Nat) (cap : 48*k+3≤H) :
    OddClearedAt (48*k+3) H ↔ 216*k+16≤H := by
  have odd : (48*k+3)%2=1 := by omega
  constructor
  · intro h
    by_contra! low
    let P (a : PeakState H) : Prop :=
      a.val=48*k+3 ∨ a.val=96*k+6 ∨ a.val=192*k+12 ∨
        a.val=72*k+5 ∨ a.val=144*k+10
    have keep (a b : PeakState H) (e : PeakEdge a b) : P a ↔ P b := by
      have aa := a.property.2
      have bb := b.property.2
      change collatz a.val=b.val at e
      dsimp only [P]
      rcases Nat.mod_two_eq_zero_or_one a.val with h|h
      · rw [collatz_even h] at e
        omega
      · rw [collatz_odd h] at e
        omega
    obtain ⟨y,small,path⟩ := (odd_cleared_at_iff_peak odd cap).1 h
    have inside := (peak_component_preserves_cut keep path).1 (Or.inl rfl)
    dsimp only [P] at inside
    omega
  · intro high
    let a : PeakState H := ⟨48*k+3,by omega,cap⟩
    let b : PeakState H := ⟨144*k+10,by omega,by omega⟩
    let c : PeakState H := ⟨72*k+5,by omega,by omega⟩
    let d : PeakState H := ⟨216*k+16,by omega,high⟩
    let e : PeakState H := ⟨108*k+8,by omega,by omega⟩
    let f : PeakState H := ⟨54*k+4,by omega,by omega⟩
    let g : PeakState H := ⟨27*k+2,by omega,by omega⟩
    have ab : PeakEdge a b := by change collatz (48*k+3)=144*k+10; rw [collatz_odd odd]; omega
    have bc : PeakEdge b c := by change collatz (144*k+10)=72*k+5; rw [collatz_even (by omega)]; omega
    have cd : PeakEdge c d := by change collatz (72*k+5)=216*k+16; rw [collatz_odd (by omega)]; omega
    have de : PeakEdge d e := by change collatz (216*k+16)=108*k+8; rw [collatz_even (by omega)]; omega
    have ef : PeakEdge e f := by change collatz (108*k+8)=54*k+4; rw [collatz_even (by omega)]; omega
    have fg : PeakEdge f g := by change collatz (54*k+4)=27*k+2; rw [collatz_even (by omega)]; omega
    exact (odd_cleared_at_iff_peak odd cap).2 ⟨g,by change 27*k+2<48*k+3; omega,
      .trans _ _ _ (.rel _ _ ab) (.trans _ _ _ (.rel _ _ bc)
        (.trans _ _ _ (.rel _ _ cd) (.trans _ _ _ (.rel _ _ de)
          (.trans _ _ _ (.rel _ _ ef) (.rel _ _ fg)))))⟩

private theorem clearance_at_rank_of_sharp {k n : Nat}
    (yes : OddClearedAt n (6*k+4)) (no : ¬ OddClearedAt n (6*k+3)) :
    ∃ a, a.val.val=n ∧ RankNewlyCovered k a := by
  obtain ⟨a,b,eq,lt,edge⟩ := yes
  refine ⟨a,eq,?_,b,edge,by omega⟩
  intro y h
  by_contra! small
  exact no ⟨beforeRankAdmission k a,beforeRankAdmission k y,eq,
    by change y.val.val<n; omega,h⟩

/-- These three disjoint formulas determine the emitted seed for 31
of the 36 classes of rank indices. The trivial closing rank k=0
is excluded from the second branch. Every displayed emission is its
first certificate over all real paths, not just one search method. -/
theorem rank_explicit_clearance_branches (k : Nat) :
    (k%2=1 → ∃ a, a.val.val=3*k+2 ∧ RankNewlyCovered k a) ∧
    (0<k → k%2=0 → k%3≠2 → ∃ a, a.val.val=2*k+1 ∧ RankNewlyCovered k a) ∧
    (k%36=2 → ∃ a, a.val.val=48*(k/36)+3 ∧ RankNewlyCovered k a) := by
  refine ⟨?_,?_,?_⟩
  · intro odd
    apply clearance_at_rank_of_sharp
    · apply (odd_clearance_height_mod_three_two (by omega) (by omega) (by omega)).2
      omega
    · intro early
      have eq := (odd_clearance_height_mod_three_two (x:=3*k+2)
        (by omega) (by omega) (by omega)).1 early
      omega
  · intro pos even m
    apply clearance_at_rank_of_sharp
    · apply (odd_clearance_height_mod_four_one (by omega) (by omega) (by omega) (by omega)).2
      omega
    · intro early
      have eq := (odd_clearance_height_mod_four_one (x:=2*k+1)
        (by omega) (by omega) (by omega) (by omega)).1 early
      omega
  · intro h
    let q := k/36
    apply clearance_at_rank_of_sharp
    · exact (odd_clearance_height_mod48_three q (6*k+4) (by dsimp [q]; omega)).2
        (by dsimp [q]; omega)
    · intro early
      have eq := (odd_clearance_height_mod48_three q (6*k+3) (by dsimp [q]; omega)).1 early
      dsimp [q] at eq
      omega

end ExplicitClearances

section TwoLeaderTransfer

/-- Prior to the departure of 18*q+5, its entire component lies on
the two even corridors based at 18*q+5 and 12*q+3. The latter base
is divisible by 3 and has no incoming odd step. -/
theorem before_departure_two_odd_anchors (q H : Nat) (cap : 18*q+5≤H)
    (short : H≤54*q+15) (y : PeakState H)
    (join : Relation.EqvGen PeakEdge (⟨12*q+3,by omega,by omega⟩ : PeakState H) y) :
    y.val=12*q+3 ∨ y.val=24*q+6 ∨ y.val=48*q+12 ∨
      y.val=18*q+5 ∨ y.val=36*q+10 := by
  let P (a : PeakState H) : Prop :=
    a.val=12*q+3 ∨ a.val=24*q+6 ∨ a.val=48*q+12 ∨
      a.val=18*q+5 ∨ a.val=36*q+10
  have keep (a b : PeakState H) (e : PeakEdge a b) : P a ↔ P b := by
    have aa := a.property.2
    have bb := b.property.2
    change collatz a.val=b.val at e
    dsimp only [P]
    rcases Nat.mod_two_eq_zero_or_one a.val with h|h
    · rw [collatz_even h] at e
      omega
    · rw [collatz_odd h] at e
      omega
  exact (peak_component_preserves_cut keep join).1 (Or.inl rfl)

private theorem no_clearance_before_partner_departure (m : Nat) :
    ¬ OddClearedAt (24*m+3) (108*m+15) := by
  intro h
  obtain ⟨y,lt,join⟩ := (odd_cleared_at_iff_peak (x:=24*m+3) (H:=108*m+15)
    (by omega) (by omega)).1 h
  have cut := before_departure_two_odd_anchors (2*m) (108*m+15) (by omega) (by omega)
    y (by
      have e : 12*(2*m)+3=24*m+3 := by omega
      simp only [e]
      exact join)
  omega

private theorem partner_reaches_quarter_peak {q H : Nat} (cap : 36*q+16≤H) :
    Relation.EqvGen PeakEdge (⟨8*q+3,by omega,by omega⟩ : PeakState H)
      (⟨9*q+4,by omega,by omega⟩ : PeakState H) := by
  let a : PeakState H := ⟨8*q+3,by omega,by omega⟩
  let b : PeakState H := ⟨24*q+10,by omega,by omega⟩
  let c : PeakState H := ⟨12*q+5,by omega,by omega⟩
  let d : PeakState H := ⟨36*q+16,by omega,cap⟩
  let e : PeakState H := ⟨18*q+8,by omega,by omega⟩
  let f : PeakState H := ⟨9*q+4,by omega,by omega⟩
  have ab : PeakEdge a b := by change collatz (8*q+3)=24*q+10; rw [collatz_odd (by omega)]; omega
  have bc : PeakEdge b c := by change collatz (24*q+10)=12*q+5; rw [collatz_even (by omega)]; omega
  have cd : PeakEdge c d := by change collatz (12*q+5)=36*q+16; rw [collatz_odd (by omega)]; omega
  have de : PeakEdge d e := by change collatz (36*q+16)=18*q+8; rw [collatz_even (by omega)]; omega
  have ef : PeakEdge e f := by change collatz (18*q+8)=9*q+4; rw [collatz_even (by omega)]; omega
  exact .trans _ _ _ (.rel _ _ ab) (.trans _ _ _ (.rel _ _ bc) (.trans _ _ _ (.rel _ _ cd)
    (.trans _ _ _ (.rel _ _ de) (.rel _ _ ef))))

/-- For q=3 mod 4 the right-hand component has known minimum.
The left one need not be analyzed: it already contains 8*q+3. -/
theorem quarter_peak_right_clearance {q : Nat} (four : q%4=3) :
    (∃ a, a.val.val=9*q+4 ∧ RankNewlyCovered (6*q+2) a) ∧
      ¬ OddClearedAt (9*q+4) (36*q+15) := by
  have height : 6*(6*q+2)+4=36*q+16 := by omega
  have prev : 6*(6*q+2)+3=36*q+15 := by omega
  have odd : (9*q+4)%2=1 := by omega
  have before : ¬ OddClearedAt (9*q+4) (36*q+15) := by
    intro h
    let j := (9*q+4)/12
    have eq : 12*j+7=9*q+4 := by dsimp [j]; omega
    obtain ⟨y,lt,join⟩ := (odd_cleared_at_iff_peak (x:=9*q+4) (H:=36*q+15)
      odd (by omega)).1 h
    have none := no_smaller_peak_source_at_first_two_ranks (q:=j) (H:=36*q+15)
      (by omega) (by omega) (Or.inl (by omega))
    apply none
    exact ⟨y,by omega,by simpa only [eq] using join⟩
  have now : OddClearedAt (9*q+4) (36*q+16) :=
    (odd_cleared_at_iff_peak odd (by omega)).2
      ⟨⟨8*q+3,by omega,by omega⟩,by change 8*q+3<9*q+4; omega,
        .symm _ _ (partner_reaches_quarter_peak (q:=q) (by omega))⟩
  exact ⟨clearance_at_rank_of_sharp (height.symm ▸ now) (prev.symm ▸ before),before⟩

/-- The residue m=1 mod 4 switches which side of the merge loses
its minimum. In all other cases the left partner itself is newly
cleared, including the previously uncovered branch m=3 mod 4. -/
theorem partner_rank_exact_clearance (m : Nat) :
    let n := if m%4=1 then 27*m+4 else 24*m+3
    (∃ a, a.val.val=n ∧ RankNewlyCovered (18*m+2) a) ∧
      ¬ OddClearedAt n (108*m+15) := by
  have height : 6*(18*m+2)+4=108*m+16 := by omega
  have prev : 6*(18*m+2)+3=108*m+15 := by omega
  have connected : Relation.EqvGen PeakEdge
      (⟨24*m+3,by omega,by omega⟩ : PeakState (108*m+16))
      (⟨27*m+4,by omega,by omega⟩ : PeakState (108*m+16)) := by
    have h := partner_reaches_quarter_peak (q:=3*m) (H:=108*m+16) (by omega)
    simpa only [show 8*(3*m)+3=24*m+3 by omega,show 9*(3*m)+4=27*m+4 by omega] using h
  by_cases changeLeader : m%4=1
  · dsimp only
    rw [ite_eq_left changeLeader]
    have exact' := quarter_peak_right_clearance (q:=3*m) (by omega)
    have eqK : 6*(3*m)+2=18*m+2 := by omega
    have eqN : 9*(3*m)+4=27*m+4 := by omega
    have eqH : 36*(3*m)+15=108*m+15 := by omega
    refine ⟨?_,by simpa only [eqN,eqH] using exact'.2⟩
    have hit : ∃ a, a.val.val=27*m+4 ∧ RankNewlyCovered (6*(3*m)+2) a := by
      simpa only [eqN] using exact'.1
    exact Eq.mp (congrArg (fun j : Nat => ∃ a, a.val.val=27*m+4 ∧ RankNewlyCovered j a) eqK) hit
  · dsimp only
    rw [ite_eq_right changeLeader]
    have before := no_clearance_before_partner_departure m
    have now : OddClearedAt (24*m+3) (108*m+16) := by
      apply (odd_cleared_at_iff_peak (by omega) (by omega)).2
      let t : PeakState (108*m+16) := ⟨27*m+4,by omega,by omega⟩
      by_cases even : m%2=0
      · let u : PeakState (108*m+16) := ⟨(27*m+4)/2,by omega,by omega⟩
        have tu : PeakEdge t u := (collatz_even (by change (27*m+4)%2=0; omega))
        exact ⟨u,by change (27*m+4)/2<24*m+3; omega,.trans _ _ _ connected (.rel _ _ tu)⟩
      · have four : m%4=3 := by omega
        let a : PeakState (108*m+16) := ⟨81*m+13,by omega,by omega⟩
        let b : PeakState (108*m+16) := ⟨(81*m+13)/2,by omega,by omega⟩
        let u : PeakState (108*m+16) := ⟨(81*m+13)/4,by omega,by omega⟩
        have ta : PeakEdge t a := by change collatz (27*m+4)=81*m+13; rw [collatz_odd (by omega)]; omega
        have ab : PeakEdge a b := by change collatz (81*m+13)=(81*m+13)/2; exact collatz_even (by omega)
        have bu : PeakEdge b u := by
          change collatz ((81*m+13)/2)=(81*m+13)/4
          rw [collatz_even (by omega)]
          omega
        exact ⟨u,by change (81*m+13)/4<24*m+3; omega,
          .trans _ _ _ connected (.trans _ _ _ (.rel _ _ ta) (.trans _ _ _ (.rel _ _ ab) (.rel _ _ bu)))⟩
    exact ⟨clearance_at_rank_of_sharp (height.symm ▸ now) (prev.symm ▸ before),before⟩

/-- The previously separate cases of the fourth-rank branch can be
read as one exact rule on k=2 modulo 18. -/
theorem rank_clearance_mod18_two {k : Nat} (res : k%18=2) :
    let m := k/18
    let n := if m%4=1 then 27*m+4 else 24*m+3
    ∃ a, a.val.val=n ∧ RankNewlyCovered k a := by
  have eq : 18*(k/18)+2=k := by omega
  dsimp only
  let n := if (k/18)%4=1 then 27*(k/18)+4 else 24*(k/18)+3
  change ∃ a, a.val.val=n ∧ RankNewlyCovered k a
  exact Eq.mp (congrArg (fun j : Nat => ∃ a, a.val.val=n ∧ RankNewlyCovered j a) eq)
    (partner_rank_exact_clearance (k/18)).1

/-- The right side alone determines this branch, even if the left
component has more competing predecessors. -/
theorem rank_clearance_mod24_twenty {k : Nat} (res : k%24=20) :
    ∃ a, a.val.val=9*(k/6)+4 ∧ RankNewlyCovered k a := by
  have eq : 6*(k/6)+2=k := by omega
  have h := (quarter_peak_right_clearance (q:=k/6) (by omega)).1
  let n := 9*(k/6)+4
  change ∃ a, a.val.val=n ∧ RankNewlyCovered k a
  exact Eq.mp (congrArg (fun j : Nat => ∃ a, a.val.val=n ∧ RankNewlyCovered j a) eq) h

/-- The four formula domains together cover 66 classes per 72 rank
indices. Counting uses the positive representatives 1 through 72. -/
theorem explicit_clearance_class_count :
    ((List.range 72).map (·+1) |>.filter (fun k =>
      decide (k%2=1 ∨ (k%2=0 ∧ k%3≠2) ∨ k%18=2 ∨ k%24=20))).length = 66 := by
  decide

end TwoLeaderTransfer

section Trunk

/-- In a deterministic partial graph, a forward-closed subset keeps
the exact weak connectivity relation on its vertices. A weak path may
use deleted vertices, but its common forward continuation never does. -/
theorem forward_closed_component_iff {α : Type*} {r : α → α → Prop}
    (det : Relator.RightUnique r) {P : α → Prop}
    (closed : ∀ {a b}, P a → r a b → P b) (x y : Subtype P) :
    Relation.EqvGen (fun (a b : Subtype P) => r a.val b.val) x y ↔
      Relation.EqvGen r x.val y.val := by
  have localDet : Relator.RightUnique (fun (a b : Subtype P) => r a.val b.val) :=
    fun _ _ _ h k => Subtype.ext (det h k)
  rw [zigzag_iff_common_future localDet,zigzag_iff_common_future det]
  have forget {x y : Subtype P}
      (h : Relation.ReflTransGen (fun (a b : Subtype P) => r a.val b.val) x y) :
      Relation.ReflTransGen r x.val y.val := by
    induction h with
    | refl => exact .refl
    | tail _ edge ih => exact ih.tail edge
  have lift {u : α} (x : Subtype P) (h : Relation.ReflTransGen r x.val u) :
      ∃ z : Subtype P, z.val=u ∧
        Relation.ReflTransGen (fun (a b : Subtype P) => r a.val b.val) x z := by
    induction h with
    | refl => exact ⟨x,rfl,.refl⟩
    | @tail b c _ edge ih =>
      obtain ⟨w,eq,walk⟩ := ih
      have bw := w.property
      rw [eq] at bw
      exact ⟨⟨c,closed bw edge⟩,rfl,walk.tail (by change r w.val c; rwa [eq])⟩
  constructor
  · rintro ⟨z,h,k⟩
    exact ⟨z.val,forget h,forget k⟩
  · rintro ⟨u,h,k⟩
    obtain ⟨a,ae,p⟩ := lift x h
    obtain ⟨b,be,q⟩ := lift y k
    have eq : a=b := Subtype.ext (ae.trans be.symm)
    exact ⟨a,p,eq.symm ▸ q⟩

theorem odd_anchor_not_mod_three {n : Nat} (pos : 0<n) (nt : n%3≠0) :
    oddAnchor n%3≠0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with e|o
    · rw [anchor_even pos e]
      exact ih (n/2) (by omega) (by omega) (by omega)
    · simpa only [oddAnchor_odd o] using nt

private theorem rank_edge_right_unique {H : Nat} :
    Relator.RightUnique (@RankEdge H) := by
  rintro a b c ⟨j,_,h,jb⟩ ⟨k,_,l,kc⟩
  rw [oddAnchor_odd (by omega)] at h l
  have jk : j=k := by omega
  rw [jk] at jb
  exact Subtype.ext (Subtype.ext (jb.trans kc.symm))

private theorem rank_edge_target_not_mod_three {H : Nat} {a b : OddPeakState H}
    (h : RankEdge a b) : b.val.val%3≠0 := by
  obtain ⟨j,_,_,eq⟩ := h
  rw [eq,seat_even_rank]
  exact odd_anchor_not_mod_three (by omega) (by omega)

/-- Retain the odd vertices not divisible by 3. Each deleted vertex
has no incoming rank edge and at most one outgoing edge. -/
def RankTrunk (H : Nat) := {x : OddPeakState H // x.val.val%3≠0}

def TrunkEdge {H : Nat} (a b : RankTrunk H) : Prop := RankEdge a.val b.val

theorem trunk_component_iff_rank_component {H : Nat} (a b : RankTrunk H) :
    Relation.EqvGen TrunkEdge a b ↔ Relation.EqvGen RankEdge a.val b.val :=
  forward_closed_component_iff rank_edge_right_unique
    (fun _ e => rank_edge_target_not_mod_three e) a b

theorem trunk_component_iff_peak_component {H : Nat} (a b : RankTrunk H) :
    Relation.EqvGen TrunkEdge a b ↔ Relation.EqvGen PeakEdge a.val.val b.val.val := by
  rw [trunk_component_iff_rank_component,peak_component_iff_josephus_rank,
    core_of_odd a.val,core_of_odd b.val]

/-- A deleted leaf belongs to a retained component exactly through
its one admitted outgoing edge. Thus such leaves may be tracked as
labels on retained components, never as bridges between them. -/
theorem deleted_rank_vertex_attachment_iff {H : Nat} (a : OddPeakState H)
    (div : a.val.val%3=0) (b : RankTrunk H) :
    Relation.EqvGen RankEdge a b.val ↔
      ∃ c : RankTrunk H, RankEdge a c.val ∧ Relation.EqvGen TrunkEdge c b := by
  constructor
  · intro h
    obtain ⟨z,az,bz⟩ := (zigzag_iff_common_future rank_edge_right_unique a b.val).1 h
    have zt : z.val.val%3≠0 := by
      induction bz with
      | refl => exact b.property
      | tail _ e _ => exact rank_edge_target_not_mod_three e
    rcases Relation.ReflTransGen.cases_head az with eq|⟨c,ac,cz⟩
    · exact (zt (eq ▸ div)).elim
    · let cp : RankTrunk H := ⟨c,rank_edge_target_not_mod_three ac⟩
      exact ⟨cp,ac,(trunk_component_iff_rank_component cp b).2
        ((zigzag_iff_common_future rank_edge_right_unique c b.val).2 ⟨z,cz,bz⟩)⟩
  · rintro ⟨c,ac,cb⟩
    exact .trans _ _ _ (.rel _ _ ac) ((trunk_component_iff_rank_component c b).1 cb)

/-- A smaller-source certificate using only retained starting vertices. -/
def TrunkCovered (n : Nat) : Prop :=
  ∃ (H : Nat) (a b : RankTrunk H), a.val.val.val=n ∧ b.val.val.val<n ∧
    Relation.EqvGen TrunkEdge a b

private theorem finite_prefix_has_height {n : Nat} (pos : 0<n) (t : Nat) :
    ∃ H, ∀ i≤t, 0<citer i n ∧ citer i n≤H := by
  induction t with
  | zero =>
    refine ⟨n,fun i hi => ?_⟩
    rw [show i=0 by omega]
    exact ⟨pos,Nat.le_refl n⟩
  | succ t ih =>
    obtain ⟨H,old⟩ := ih
    refine ⟨max H (citer (t+1) n),fun i hi => ⟨orbitPositive pos i,?_⟩⟩
    by_cases ht : i≤t
    · exact (old i ht).2.trans (Nat.le_max_left _ _)
    · exact (show i=t+1 by omega) ▸ Nat.le_max_right H (citer (t+1) n)

theorem reaches_one_iff_trunk_coverage :
    (∀ n : Nat, 0<n → ∃ t, citer t n=1) ↔
      ∀ n : Nat, 1<n → n%2=1 → n%3≠0 → TrunkCovered n := by
  constructor
  · intro reach n big odd nt
    have np : 0<n := by omega
    obtain ⟨t,ht⟩ := reach n np
    obtain ⟨H,within⟩ := finite_prefix_has_height np t
    have nH : n≤H := (within 0 (Nat.zero_le _)).2
    have oneH : 1≤H := ht ▸ (within t (Nat.le_refl _)).2
    let a : RankTrunk H := ⟨⟨⟨n,np,nH⟩,odd⟩,nt⟩
    let b : RankTrunk H :=
      ⟨⟨⟨1,by decide,oneH⟩,by change 1%2=1; decide⟩,by change 1%3≠0; decide⟩
    have path : Relation.ReflTransGen PeakEdge a.val.val b.val.val :=
      (peak_path_iff a.val.val b.val.val).2 ⟨t,ht,within⟩
    refine ⟨H,a,b,rfl,big,(trunk_component_iff_peak_component a b).2 ?_⟩
    exact Relation.reflTransGen_le_eqvGen _ _ _ path
  · intro cover n pos
    obtain ⟨i,nt⟩ := CollatzBridgeNoMeet.exists_citer_not_mod_three n pos
    apply CollatzLeastCounterexample.reaches_of_reaches_iter n i
    have all (x : Nat) : 0<x → x%3≠0 → ∃ t, citer t x=1 := by
      induction x using Nat.strongRecOn with
      | ind x ih =>
        intro xp xt
        by_cases one : x=1
        · exact ⟨0,one⟩
        rcases Nat.mod_two_eq_zero_or_one x with e|o
        · apply CollatzLeastCounterexample.reaches_of_reaches_iter x 1
          change ∃ t, citer t (collatz x)=1
          rw [collatz_even e]
          exact ih (x/2) (by omega) (by omega) (by omega)
        · obtain ⟨H,a,b,eq,small,join⟩ := cover x (by omega) o xt
          have old := (trunk_component_iff_peak_component a b).1 join
          obtain ⟨j,k,eq',_,_⟩ := (peak_component_iff_common_iterate a.val.val b.val.val).1 old
          change citer j a.val.val.val=citer k b.val.val.val at eq'
          rw [eq] at eq'
          exact CollatzBridgeNoMeet.reaches_one_of_common_iterate _ _ _ _ eq'
            (ih b.val.val.val small b.val.val.property.1 b.property)
    exact all _ (orbitPositive pos i) nt

/-- To preserve the original minimum, a deleted leaf contributes its
own label at its neighbour. Discarding these labels would in general
lose smaller-source certificates even though connectivity is exact. -/
theorem rank_smaller_iff_trunk_or_attached_leaf {H : Nat} (a : RankTrunk H) :
    (∃ w : OddPeakState H, w.val.val<a.val.val.val ∧ Relation.EqvGen RankEdge a.val w) ↔
      (∃ b : RankTrunk H, b.val.val.val<a.val.val.val ∧ Relation.EqvGen TrunkEdge a b) ∨
      (∃ w : OddPeakState H, w.val.val<a.val.val.val ∧ w.val.val%3=0 ∧
        ∃ b : RankTrunk H, RankEdge w b.val ∧ Relation.EqvGen TrunkEdge b a) := by
  constructor
  · rintro ⟨w,small,edge⟩
    by_cases zero : w.val.val%3=0
    · exact Or.inr ⟨w,small,zero,(deleted_rank_vertex_attachment_iff w zero a).1 (.symm _ _ edge)⟩
    · let b : RankTrunk H := ⟨w,zero⟩
      exact Or.inl ⟨b,small,(trunk_component_iff_rank_component a b).2 edge⟩
  · rintro (⟨b,small,h⟩|⟨w,small,zero,h⟩)
    · exact ⟨b.val,small,(trunk_component_iff_rank_component a b).1 h⟩
    · exact ⟨w,small,.symm _ _ ((deleted_rank_vertex_attachment_iff w zero a).2 h)⟩

/-- The direct drop still works when both sources must be retained. -/
theorem trunk_covered_mod_four_one {x : Nat} (big : 1<x) (h : x%4=1) (xt : x%3≠0) :
    TrunkCovered x := by
  let H := 3*x+1
  let a : RankTrunk H := ⟨⟨⟨x,by omega,by dsimp [H]; omega⟩,by change x%2=1; omega⟩,xt⟩
  let u : PeakState H := ⟨(3*x+1)/4,by omega,by dsimp [H]; omega⟩
  have ut : u.val%3≠0 := by change ((3*x+1)/4)%3≠0; omega
  let b : RankTrunk H := ⟨core u,odd_anchor_not_mod_three u.property.1 ut⟩
  let c : PeakState H := ⟨3*x+1,by omega,Nat.le_refl _⟩
  let d : PeakState H := ⟨(3*x+1)/2,by omega,by dsimp [H]; omega⟩
  have ac : PeakEdge a.val.val c := by change collatz x=3*x+1; exact collatz_odd (by omega)
  have cd : PeakEdge c d := by change collatz (3*x+1)=(3*x+1)/2; exact collatz_even (by omega)
  have du : PeakEdge d u := by
    change collatz ((3*x+1)/2)=(3*x+1)/4
    rw [collatz_even (by omega)]
    omega
  have down := (oddAnchor_spec u.property.1).2.1
  change oddAnchor ((3*x+1)/4)≤(3*x+1)/4 at down
  refine ⟨H,a,b,rfl,by change oddAnchor ((3*x+1)/4)<x; omega,?_⟩
  exact (trunk_component_iff_peak_component a b).2
    (.trans _ _ _ (.rel _ _ ac) (.trans _ _ _ (.rel _ _ cd)
      (.trans _ _ _ (.rel _ _ du) (to_core u))))

/-- A two-step odd predecessor stays in the trunk unless x mod 18
is 5. The missing case is a genuine lost label, not a lost edge
between two retained vertices. -/
theorem trunk_covered_mod_three_two {x : Nat} (odd : x%2=1) (m : x%3=2) (nt : x%18≠5) :
    TrunkCovered x := by
  let w := (2*x-1)/3
  have eq : 3*w+1=2*x := by dsimp only [w]; omega
  have wt : w%3≠0 := by omega
  let H := 2*x
  let a : RankTrunk H := ⟨⟨⟨x,by omega,by dsimp [H]; omega⟩,odd⟩,by change x%3≠0; omega⟩
  let b : RankTrunk H := ⟨⟨⟨w,by omega,by dsimp [H]; omega⟩,by change w%2=1; omega⟩,wt⟩
  let c : PeakState H := ⟨2*x,by omega,Nat.le_refl _⟩
  have bc : PeakEdge b.val.val c := (collatz_odd (by change w%2=1; omega)).trans eq
  have ca : PeakEdge c a.val.val := by change collatz (2*x)=x; rw [collatz_even (by omega)]; omega
  exact ⟨H,a,b,rfl,by change w<x; omega,
    (trunk_component_iff_peak_component a b).2 (.symm _ _ (.trans _ _ _ (.rel _ _ bc) (.rel _ _ ca)))⟩

/-- A direct fixed-seed reduction, not a statement about the
proportion of rank indices. Only four of the 36 residues remain
before applying any stronger independent coverage certificates. -/
theorem reaches_one_iff_trunk_residual_coverage :
    (∀ n : Nat, 0<n → ∃ t, citer t n=1) ↔
      ∀ n : Nat, n%12=7 ∨ n%36=23 → TrunkCovered n := by
  rw [reaches_one_iff_trunk_coverage]
  constructor
  · intro all n res
    exact all n (by omega) (by omega) (by omega)
  · intro residual n big odd nt
    by_cases h : n%4=1
    · exact trunk_covered_mod_four_one big h nt
    by_cases m : n%3=2 ∧ n%18≠5
    · exact trunk_covered_mod_three_two odd m.1 m.2
    exact residual n (by omega)

/-- At cap 10, leaf 3 is a smaller source for 5. Pruning its edge
does not lose retained connectivity, but dropping the leaf label
would incorrectly lose this smaller-source certificate. -/
theorem trunk_label_needed_at_ten :
    OddClearedAt 5 10 ∧
    ¬ ∃ b : RankTrunk 10, b.val.val.val<5 ∧ Relation.EqvGen TrunkEdge
      (⟨⟨⟨5,by decide,by decide⟩,by decide⟩,by decide⟩ : RankTrunk 10) b := by
  refine ⟨(odd_clearance_height_mod_three_two (by decide) (by decide) (by decide)).2 (by decide),?_⟩
  have all (a b : RankTrunk 10) (e : TrunkEdge a b) : a.val.val.val=1 ∧ b.val.val.val=1 := by
    obtain ⟨k,cap,ha,hb⟩ := e
    rw [seat_even_rank] at cap hb
    have casesK : k=0 ∨ k=1 := by omega
    rcases casesK with rfl|rfl
    · have one : oddAnchor 1=1 := oddAnchor_odd (by decide)
      have two : oddAnchor 2=1 := by
        change oddAnchor (2*1)=1
        rw [oddAnchor_double (by decide),one]
      exact ⟨ha.trans one,hb.trans two⟩
    · have v : a.val.val.val=3 := ha.trans (oddAnchor_odd (by decide))
      have div : a.val.val.val%3=0 := by rw [v]
      exact (a.property div).elim
  have keep {a b : RankTrunk 10} (h : Relation.EqvGen TrunkEdge a b) :
      (a.val.val.val=5 ↔ b.val.val.val=5) := by
    induction h with
    | rel a b e =>
      obtain ⟨x,y⟩ := all a b e
      rw [x,y]
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ p q => exact p.trans q
  rintro ⟨b,lt,h⟩
  have eq := (keep h).1 rfl
  omega

/-- Any actual descent of a retained seed produces a retained
certificate. Reusable for independent descent lemmas: no bound on
the prefix and no convergence claim for the witness is needed. -/
theorem trunk_covered_of_actual_descent {n t : Nat} (odd : n%2=1) (nt : n%3≠0)
    (drop : citer t n<n) : TrunkCovered n := by
  have pos : 0<n := by omega
  obtain ⟨H,within⟩ := finite_prefix_has_height pos t
  let a : RankTrunk H := ⟨⟨⟨n,pos,(within 0 (Nat.zero_le _)).2⟩,odd⟩,nt⟩
  let y : PeakState H := ⟨citer t n,(within t (Nat.le_refl _)).1,(within t (Nat.le_refl _)).2⟩
  have yt : y.val%3≠0 := CollatzBridgeNoMeet.citer_preserves_not_mod_three t n nt
  let b : RankTrunk H := ⟨core y,odd_anchor_not_mod_three y.property.1 yt⟩
  have path : Relation.ReflTransGen PeakEdge a.val.val y := (peak_path_iff a.val.val y).2 ⟨t,rfl,within⟩
  have le := (oddAnchor_spec y.property.1).2.1
  refine ⟨H,a,b,rfl,le.trans_lt drop,(trunk_component_iff_peak_component a b).2 ?_⟩
  exact .trans _ _ _ (Relation.reflTransGen_le_eqvGen _ _ _ path) (to_core y)

/-- After reusing the established six-step descent, the residual
retained-seed target consists of twelve classes modulo 144. -/
theorem reaches_one_iff_trunk_residual_after_six_step :
    (∀ n : Nat, 0<n → ∃ t, citer t n=1) ↔
      ∀ n : Nat, (n%12=7 ∨ n%36=23) → n%16≠3 → TrunkCovered n := by
  rw [reaches_one_iff_trunk_residual_coverage]
  constructor
  · intro h n res _
    exact h n res
  · intro h n res
    by_cases e : n%16=3
    · have eq : n=16*(n/16)+3 := by omega
      have drop : citer 6 n<n := by
        conv => lhs; rw [eq]
        exact (citer_six_sixteen_mul_add_three_lt (n/16)).trans_le (by omega)
      exact trunk_covered_of_actual_descent (by omega) (by omega) drop
    · exact h n res e

theorem trunk_residual_class_count :
    ((List.range 144).filter (fun n =>
      decide ((n%12=7 ∨ n%36=23) ∧ n%16≠3))).length=12 := by decide

end Trunk

section FixedSeedTrim

private theorem retained_cleared_before_double_double_blocked (q : Nat)
    (miss : q%3≠2 ∨ q%9=2) :
    ¬ ∃ a b : RankTrunk (48*q+28), a.val.val.val=12*q+7 ∧
      b.val.val.val<12*q+7 ∧ Relation.EqvGen TrunkEdge a b := by
  rintro ⟨a,b,eq,small,join⟩
  let H := 48*q+28
  let S := {v : PeakState H // v.val%3≠0}
  let r : S → S → Prop := fun x y => PeakEdge x.val y.val
  let P (v : S) : Prop :=
    v.val.val=12*q+7 ∨ v.val.val=24*q+14 ∨
    v.val.val=36*q+22 ∨ v.val.val=18*q+11 ∨
    v.val.val=48*q+28 ∨ v.val.val=16*q+9 ∨ v.val.val=32*q+18
  have keep (x y : S) (e : r x y) : P x ↔ P y := by
    have xH := x.val.property.2
    have yH := y.val.property.2
    change x.val.val≤48*q+28 at xH
    change y.val.val≤48*q+28 at yH
    have xt := x.property
    change collatz x.val.val=y.val.val at e
    dsimp only [P]
    rcases Nat.mod_two_eq_zero_or_one x.val.val with even|odd
    · rw [collatz_even even] at e
      omega
    · rw [collatz_odd odd] at e
      rcases miss with m|m <;> omega
  have pass {x y : S} (h : Relation.EqvGen r x y) : P x ↔ P y := by
    induction h with
    | rel x y h => exact keep x y h
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ u v => exact u.trans v
  let x : S := ⟨a.val.val,a.property⟩
  let y : S := ⟨b.val.val,b.property⟩
  have h : Relation.EqvGen r x y := by
    apply (forward_closed_component_iff
      (r:=@PeakEdge H) (P:=fun v => v.val%3≠0)
      (fun _ _ _ u v => Subtype.ext (u.symm.trans v)) (fun {u v} hu uv => ?_) x y).2
    · exact (trunk_component_iff_peak_component a b).1 join
    · change collatz u.val=v.val at uv
      rw [← uv]
      exact CollatzBridgeNoMeet.citer_preserves_not_mod_three 1 u.val hu
  have low := (pass h).1 (Or.inl eq)
  change b.val.val.val=12*q+7 ∨ b.val.val.val=24*q+14 ∨
    b.val.val.val=36*q+22 ∨ b.val.val.val=18*q+11 ∨
    b.val.val.val=48*q+28 ∨ b.val.val.val=16*q+9 ∨ b.val.val.val=32*q+18 at low
  omega

/-- At height four times the fixed seed, the full and pruned graphs
differ precisely on q=2 mod 9 in the previously successful branch.
At q=5 or 8 mod 9 the real smaller source is itself retained. -/
theorem trunk_clearance_at_four_times_iff (q : Nat) :
    (∃ a b : RankTrunk (48*q+28), a.val.val.val=12*q+7 ∧
      b.val.val.val<12*q+7 ∧ Relation.EqvGen TrunkEdge a b) ↔
      q%3=2 ∧ q%9≠2 := by
  constructor
  · intro hit
    by_contra! miss
    apply retained_cleared_before_double_double_blocked q _ hit
    by_cases eq : q%3=2
    · exact Or.inr (miss eq)
    · exact Or.inl eq
  · rintro ⟨hq,m⟩
    let H := 48*q+28
    let p := (32*q+17)/3
    have hp : 3*p+1=32*q+18 := by dsimp [p]; omega
    have pt : p%3≠0 := by omega
    let u : RankTrunk H := ⟨⟨⟨p,by omega,by dsimp [H]; omega⟩,
      by change p%2=1; omega⟩,pt⟩
    let w : RankTrunk H := ⟨⟨⟨12*q+7,by omega,by dsimp [H]; omega⟩,
      by change (12*q+7)%2=1; omega⟩,by change (12*q+7)%3≠0; omega⟩
    let a : PeakState H := ⟨32*q+18,by omega,by dsimp [H]; omega⟩
    let b : PeakState H := ⟨16*q+9,by omega,by dsimp [H]; omega⟩
    let c : PeakState H := ⟨48*q+28,by omega,Nat.le_refl _⟩
    let d : PeakState H := ⟨24*q+14,by omega,by dsimp [H]; omega⟩
    have ua : PeakEdge u.val.val a := (collatz_odd (by change p%2=1; omega)).trans hp
    have ab : PeakEdge a b := by change collatz (32*q+18)=16*q+9; rw [collatz_even (by omega)]; omega
    have bc : PeakEdge b c := by change collatz (16*q+9)=48*q+28; rw [collatz_odd (by omega)]; omega
    have cd : PeakEdge c d := by change collatz (48*q+28)=24*q+14; rw [collatz_even (by omega)]; omega
    have dw : PeakEdge d w.val.val := by change collatz (24*q+14)=12*q+7; rw [collatz_even (by omega)]; omega
    refine ⟨w,u,rfl,by change p<12*q+7; omega,(trunk_component_iff_peak_component w u).2 ?_⟩
    exact .symm _ _ (.trans _ _ _ (.rel _ _ ua)
      (.trans _ _ _ (.rel _ _ ab) (.trans _ _ _ (.rel _ _ bc)
        (.trans _ _ _ (.rel _ _ cd) (.rel _ _ dw)))))

theorem trunk_covered_mod108_sixty_seven_or_one_hundred_three {n : Nat}
    (h : n%108=67 ∨ n%108=103) : TrunkCovered n := by
  let q := n/12
  have nx : 12*q+7=n := by dsimp [q]; rcases h with h|h <;> omega
  have cond : q%3=2 ∧ q%9≠2 := by dsimp [q]; rcases h with h|h <;> omega
  obtain ⟨a,b,eq,small,join⟩ := (trunk_clearance_at_four_times_iff q).2 cond
  exact ⟨48*q+28,a,b,eq.trans nx,nx ▸ small,join⟩

theorem reaches_one_iff_trunk_residual_after_retained_preimage :
    (∀ n : Nat, 0<n → ∃ t, citer t n=1) ↔
      ∀ n : Nat, (n%12=7 ∨ n%36=23) → n%16≠3 →
        n%108≠67 → n%108≠103 → TrunkCovered n := by
  rw [reaches_one_iff_trunk_residual_after_six_step]
  constructor
  · intro all n a b _ _
    exact all n a b
  · intro reduced n a b
    by_cases covered : n%108=67 ∨ n%108=103
    · exact trunk_covered_mod108_sixty_seven_or_one_hundred_three covered
    · exact reduced n a b (fun h => covered (Or.inl h)) (fun h => covered (Or.inr h))

theorem retained_preimage_residual_count :
    ((List.range 432).filter (fun n =>
      decide ((n%12=7 ∨ n%36=23) ∧ n%16≠3 ∧ n%108≠67 ∧ n%108≠103))).length=30 := by
  decide

/-- Transport an actual meeting into the pruned graph using a height
large enough for both finite paths, without assuming either converges. -/
theorem trunk_covered_of_actual_meeting {x w a b : Nat}
    (xo : x%2=1) (xt : x%3≠0) (wo : w%2=1) (wt : w%3≠0)
    (small : w<x) (meet : citer a x=citer b w) : TrunkCovered x := by
  obtain ⟨A,ax⟩ := finite_prefix_has_height (n:=x) (by omega) a
  obtain ⟨B,bw⟩ := finite_prefix_has_height (n:=w) (by omega) b
  let H := max A B
  have xH : x≤H := (ax 0 (Nat.zero_le _)).2.trans (Nat.le_max_left _ _)
  have wH : w≤H := (bw 0 (Nat.zero_le _)).2.trans (Nat.le_max_right _ _)
  let u : RankTrunk H := ⟨⟨⟨x,by omega,xH⟩,xo⟩,xt⟩
  let v : RankTrunk H := ⟨⟨⟨w,by omega,wH⟩,wo⟩,wt⟩
  refine ⟨H,u,v,rfl,small,(trunk_component_iff_peak_component u v).2
    ((peak_component_iff_common_iterate u.val.val v.val.val).2 ⟨a,b,meet,?_,?_⟩)⟩
  · intro i h
    exact ⟨(ax i h).1,(ax i h).2.trans (Nat.le_max_left _ _)⟩
  · intro i h
    exact ⟨(bw i h).1,(bw i h).2.trans (Nat.le_max_right _ _)⟩

private theorem retained_trace_43 (m : Nat) : citer 8 (64*m+43)=54*m+37 := by
  have t1 : citer 1 (64*m+43)=192*m+130 := by
    change collatz (64*m+43)=_
    rw [collatz_odd (by omega)]
    omega
  have t2 : citer 2 (64*m+43)=96*m+65 := by
    change collatz (citer 1 (64*m+43))=_
    rw [t1,collatz_even (by omega)]
    omega
  have t3 : citer 3 (64*m+43)=288*m+196 := by
    change collatz (citer 2 (64*m+43))=_
    rw [t2,collatz_odd (by omega)]
    omega
  have t4 : citer 4 (64*m+43)=144*m+98 := by
    change collatz (citer 3 (64*m+43))=_
    rw [t3,collatz_even (by omega)]
    omega
  have t5 : citer 5 (64*m+43)=72*m+49 := by
    change collatz (citer 4 (64*m+43))=_
    rw [t4,collatz_even (by omega)]
    omega
  have t6 : citer 6 (64*m+43)=216*m+148 := by
    change collatz (citer 5 (64*m+43))=_
    rw [t5,collatz_odd (by omega)]
    omega
  have t7 : citer 7 (64*m+43)=108*m+74 := by
    change collatz (citer 6 (64*m+43))=_
    rw [t6,collatz_even (by omega)]
    omega
  have t8 : citer 8 (64*m+43)=54*m+37 := by
    change collatz (citer 7 (64*m+43))=_
    rw [t7,collatz_even (by omega)]
    omega
  exact t8

private theorem retained_trace_23 (m : Nat) : citer 7 (32*m+23)=54*m+40 := by
  have t1 : citer 1 (32*m+23)=96*m+70 := by
    change collatz (32*m+23)=_
    rw [collatz_odd (by omega)]
    omega
  have t2 : citer 2 (32*m+23)=48*m+35 := by
    change collatz (citer 1 (32*m+23))=_
    rw [t1,collatz_even (by omega)]
    omega
  have t3 : citer 3 (32*m+23)=144*m+106 := by
    change collatz (citer 2 (32*m+23))=_
    rw [t2,collatz_odd (by omega)]
    omega
  have t4 : citer 4 (32*m+23)=72*m+53 := by
    change collatz (citer 3 (32*m+23))=_
    rw [t3,collatz_even (by omega)]
    omega
  have t5 : citer 5 (32*m+23)=216*m+160 := by
    change collatz (citer 4 (32*m+23))=_
    rw [t4,collatz_odd (by omega)]
    omega
  have t6 : citer 6 (32*m+23)=108*m+80 := by
    change collatz (citer 5 (32*m+23))=_
    rw [t5,collatz_even (by omega)]
    omega
  have t7 : citer 7 (32*m+23)=54*m+40 := by
    change collatz (citer 6 (32*m+23))=_
    rw [t6,collatz_even (by omega)]
    omega
  exact t7

private theorem retained_trace_15 (m : Nat) : citer 9 (64*m+15)=162*m+40 := by
  have t1 : citer 1 (64*m+15)=192*m+46 := by
    change collatz (64*m+15)=_
    rw [collatz_odd (by omega)]
    omega
  have t2 : citer 2 (64*m+15)=96*m+23 := by
    change collatz (citer 1 (64*m+15))=_
    rw [t1,collatz_even (by omega)]
    omega
  have t3 : citer 3 (64*m+15)=288*m+70 := by
    change collatz (citer 2 (64*m+15))=_
    rw [t2,collatz_odd (by omega)]
    omega
  have t4 : citer 4 (64*m+15)=144*m+35 := by
    change collatz (citer 3 (64*m+15))=_
    rw [t3,collatz_even (by omega)]
    omega
  have t5 : citer 5 (64*m+15)=432*m+106 := by
    change collatz (citer 4 (64*m+15))=_
    rw [t4,collatz_odd (by omega)]
    omega
  have t6 : citer 6 (64*m+15)=216*m+53 := by
    change collatz (citer 5 (64*m+15))=_
    rw [t5,collatz_even (by omega)]
    omega
  have t7 : citer 7 (64*m+15)=648*m+160 := by
    change collatz (citer 6 (64*m+15))=_
    rw [t6,collatz_odd (by omega)]
    omega
  have t8 : citer 8 (64*m+15)=324*m+80 := by
    change collatz (citer 7 (64*m+15))=_
    rw [t7,collatz_even (by omega)]
    omega
  have t9 : citer 9 (64*m+15)=162*m+40 := by
    change collatz (citer 8 (64*m+15))=_
    rw [t8,collatz_even (by omega)]
    omega
  exact t9

/-- Three fixed-seed certificates independent of the rank clock:
one genuine descent and two meetings with retained smaller sources. -/
theorem trunk_covered_three_binary_classes {x : Nat} (xt : x%3≠0)
    (h : x%64=43 ∨ x%32=23 ∨ x%64=15) : TrunkCovered x := by
  rcases h with h|h|h
  · have eq : x=64*(x/64)+43 := by omega
    have drop : citer 8 x<x := by
      conv_lhs => rw [eq,retained_trace_43]
      omega
    exact trunk_covered_of_actual_descent (by omega) xt drop
  · let m := x/32
    have eq : x=32*m+23 := by dsimp [m]; omega
    have meet : citer 7 x=citer 1 (18*m+13) := by
      rw [eq,retained_trace_23]
      change 54*m+40=collatz (18*m+13)
      rw [collatz_odd (by omega)]
      omega
    exact trunk_covered_of_actual_meeting (by omega) xt (by omega) (by omega) (by omega) meet
  · let m := x/64
    have eq : x=64*m+15 := by dsimp [m]; omega
    have meet : citer 9 x=citer 1 (54*m+13) := by
      rw [eq,retained_trace_15]
      change 162*m+40=collatz (54*m+13)
      rw [collatz_odd (by omega)]
      omega
    exact trunk_covered_of_actual_meeting (by omega) xt (by omega) (by omega) (by omega) meet

/-- All exclusions are on the given seed, not on ranks and not on
a replacement seed with the same residue. -/
def RemainingTrunkSeed (n : Nat) : Prop :=
  (n%12=7 ∨ n%36=23) ∧ n%16≠3 ∧ n%108≠67 ∧ n%108≠103 ∧
  n%64≠43 ∧ n%32≠23 ∧ n%64≠15

theorem reaches_one_iff_remaining_trunk_seeds :
    (∀ n : Nat, 0<n → ∃ t, citer t n=1) ↔
      ∀ n : Nat, RemainingTrunkSeed n → TrunkCovered n := by
  rw [reaches_one_iff_trunk_residual_after_retained_preimage]
  constructor
  · rintro all n ⟨a,b,c,d,_,_,_⟩
    exact all n a b c d
  · intro residual n a b c d
    by_cases h : n%64=43 ∨ n%32=23 ∨ n%64=15
    · exact trunk_covered_three_binary_classes (by omega) h
    · exact residual n ⟨a,b,c,d,by omega,by omega,by omega⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem remaining_trunk_seed_class_count :
    ((List.range 1728).filter (fun n =>
      decide ((n%12=7 ∨ n%36=23) ∧ n%16≠3 ∧ n%108≠67 ∧ n%108≠103 ∧
        n%64≠43 ∧ n%32≠23 ∧ n%64≠15))).length=80 := by
  decide

end FixedSeedTrim

end JosephusPeakBridge

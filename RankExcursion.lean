import BatchRank
namespace FirstExit
open CollatzBridgeNoMeet CollatzIterate CollatzBridgeSuff JosephusPeakBridge InverseClockChecker Finset

def DropAt (n H : Nat) :=
  ∃ t, citer t n<n ∧ ∀ j≤t, citer j n≤H

theorem visits_low {B T C : Nat} (old : collect B T B=some C) (w : Nat)
    (p : 0<w) (lo : w≤B) (b : Nat) :
    ∃ u≥b, citer u w≤B := by
  induction b with
  | zero => exact ⟨0,le_rfl,lo⟩
  | succ b ih =>
    obtain ⟨u,ge,h⟩ := ih
    obtain ⟨t,_,ret⟩ := (fits_iff B T).mp ⟨C,old⟩ _ (CycleMinimal.citer_pos w p u) h
    exact ⟨t+1+u,by omega,by rw [cadd];exact ret⟩

theorem drop_to_rank {n H : Nat} (odd : n%2=1) (drop : DropAt n H) :
    OddClearedAt n H := by
  obtain ⟨t,lt,within⟩ := drop
  have p : 0<n := by omega
  let x : PeakState H := ⟨n,p,within 0 (by omega)⟩
  let y : PeakState H := ⟨citer t n,CycleMinimal.citer_pos n p t,within t le_rfl⟩
  have path : Relation.EqvGen PeakEdge x y := by
    apply (peak_component_iff_common_iterate x y).mpr
    refine ⟨t,0,rfl,fun i hi => ⟨CycleMinimal.citer_pos n p i,within i hi⟩,?_⟩
    intro i hi
    rw [show i=0 by omega,citer]
    exact y.property
  obtain ⟨w,low,e⟩ := (smaller_peak_source_iff_josephus_rank x).mp ⟨y,lt,path⟩
  exact ⟨core x,w,oddAnchor_odd odd,low,e⟩

/-- A successful old scan suffices. No cycle test or convergence assumption. -/
theorem rank_iff_drop {B T C H : Nat} (old : collect B T B=some C)
    (cap : 2*C+2≤H) (odd : (B+1)%2=1) :
    OddClearedAt (B+1) H ↔ DropAt (B+1) H := by
  refine ⟨?_,drop_to_rank odd⟩
  rintro ⟨x,y,hx,lt,e⟩
  have path := (peak_component_iff_josephus_rank x.val y.val).mpr (by simpa using e)
  obtain ⟨a,b,hit,front,_⟩ := (peak_component_iff_common_iterate _ _).mp path
  rw [hx] at hit front
  obtain ⟨u,ge,low⟩ := visits_low old _ y.val.property.1 (by omega) b
  refine ⟨u-b+a,?_,?_⟩
  · rw [cadd,hit,← cadd,Nat.sub_add_cancel ge]
    exact Nat.lt_succ_of_le low
  · intro j _
    by_cases small : j≤a
    · exact (front j small).2
    rw [← Nat.sub_add_cancel (by omega : a≤j),cadd,hit,← cadd]
    exact (full_bound old _ y.val.property.1 (by omega) _).trans cap

theorem height_needed :
    collect 4 5 4=some 7 ∧ OddClearedAt 5 10 ∧ ¬DropAt 5 10 := by
  refine ⟨by decide +kernel,?_,?_⟩
  · let x : PeakState 10 := ⟨5,by decide,by decide⟩
    let y : PeakState 10 := ⟨3,by decide,by decide⟩
    have path : Relation.EqvGen PeakEdge x y := by
      apply (peak_component_iff_common_iterate x y).mpr
      refine ⟨0,2,by decide,?_,?_⟩
      · intro i hi;rw [show i=0 by omega];decide
      · intro i hi;interval_cases i <;> decide
    obtain ⟨w,low,e⟩ := (smaller_peak_source_iff_josephus_rank x).mp ⟨y,by decide,path⟩
    exact ⟨core x,w,oddAnchor_odd (by decide : 5%2=1),low,e⟩
  · rintro ⟨t,lt,cap⟩
    cases t with
    | zero => exact (Nat.lt_irrefl 5) lt
    | succ t => exact (by decide : ¬citer 1 5≤10) (cap 1 (by omega))

def Falls (n H z : Nat) := ∃ t, citer t z<n ∧ ∀ j≤t, citer j z≤H
def Above (n H z t : Nat) := ∀ j≤t, n≤citer j z ∧ citer j z≤H

theorem transport {n H z t : Nat} (p : Above n H z t) :
    Falls n H z ↔ Falls n H (citer t z) := by
  constructor
  · rintro ⟨u,lo,cap⟩
    have ge : t≤u := by
      by_contra! lt
      exact (not_lt_of_ge (p u (by omega)).1) lo
    refine ⟨u-t,?_,?_⟩
    · rwa [← cadd,Nat.sub_add_cancel ge]
    intro j le
    rw [← cadd]
    exact cap _ (by omega)
  rintro ⟨u,lo,cap⟩
  refine ⟨u+t,by rwa [cadd],?_⟩
  intro j le
  by_cases h : j≤t
  · exact (p j h).2
  rw [← Nat.sub_add_cancel (by omega : t≤j),cadd]
  exact cap _ (by omega)

/-- Both walks must stay in the closed interval until they meet. -/
def Touch (n H w : Nat) := ∃ a b, Above n H n a ∧ Above n H (collatz w) b ∧
  citer a n=citer b (collatz w)

theorem touch_same {n H w : Nat} (e : Touch n H w) :
    DropAt n H ↔ Falls n H (collatz w) := by
  obtain ⟨a,b,pa,pb,eq⟩ := e
  change Falls n H n ↔ _
  rw [transport pa,eq,← transport pb]

theorem last_departure {n H w b : Nat} (pos : 0<w) (lo : w<n)
    (cap : ∀ j≤b, citer j w≤H) (last : n≤citer b w) :
    ∃ v t, 0<v ∧ v<n ∧ Above n H (collatz v) t ∧ citer b w=citer t (collatz v) := by
  let i := Nat.findGreatest (fun j => citer j w<n) b
  have low : citer i w<n := Nat.findGreatest_spec (P:=fun j => citer j w<n) (Nat.zero_le b) lo
  have lt : i<b := lt_of_le_of_ne (Nat.findGreatest_le _) (by intro eq;rw [eq] at low;omega)
  refine ⟨citer i w,b-(i+1),CycleMinimal.citer_pos w pos i,low,?_,?_⟩
  · intro j le
    rw [← citer,← cadd]
    refine ⟨?_,cap _ (by omega)⟩
    by_contra! small
    have : j+(i+1) ≤ i := Nat.le_findGreatest (P:=fun j => citer j w<n) (by omega) small
    omega
  rw [← citer,← cadd,Nat.sub_add_cancel (show i+1≤b by omega)]

theorem touching_or_drop {n H : Nat} (clear : OddClearedAt n H) :
    DropAt n H ∨ ∃ v, 0<v ∧ v<n ∧ Touch n H v := by
  by_cases d : DropAt n H
  · exact Or.inl d
  obtain ⟨x,y,hx,lt,e⟩ := clear
  have path := (peak_component_iff_josephus_rank x.val y.val).mpr (by simpa using e)
  obtain ⟨a,b,hit,front,back⟩ := (peak_component_iff_common_iterate _ _).mp path
  rw [hx] at hit front
  have high : Above n H n a := by
    intro j le
    refine ⟨?_,(front j le).2⟩
    by_contra! small
    exact d ⟨j,small,fun k lk => (front k (by omega)).2⟩
  obtain ⟨v,t,p,l,h,eq⟩ := last_departure y.val.property.1 (show y.val.val<n by omega)
    (b:=b) (H:=H) (fun j le => (back j le).2) (hit ▸ (high a le_rfl).1)
  exact Or.inr ⟨v,p,l,a,t,high,h,hit.trans eq⟩

theorem exact_touch {n H : Nat} (odd : n%2=1) :
    DropAt n H ↔ OddClearedAt n H ∧
      ∀ w, 0<w → w<n → Touch n H w → Falls n H (collatz w) := by
  constructor
  · exact fun d => ⟨drop_to_rank odd d,fun _ _ _ e => (touch_same e).mp d⟩
  rintro ⟨clear,ok⟩
  rcases touching_or_drop clear with d|⟨v,p,l,e⟩
  · exact d
  exact (touch_same e).mpr (ok v p l e)

/-- The only departures that can obstruct a bounded descent. -/
def Relevant (n H w : Nat) : Prop :=
  w<n ∧ w%4=3 ∧ 2*n≤3*w+1 ∧ 3*w+1≤H ∧ Touch n H w

theorem obstruction {n H : Nat} (clear : OddClearedAt n H) (fail : ¬DropAt n H) :
    ∃ w, Relevant n H w ∧ ¬Falls n H (collatz w) := by
  obtain ⟨w,p,l,e⟩ := (touching_or_drop clear).resolve_left fail
  have no := mt (touch_same e).mpr fail
  have hi : n≤collatz w ∧ collatz w≤H := by
    obtain ⟨a,b,_,h,_⟩ := e
    exact h 0 (by omega)
  have o : w%2=1 := by
    by_contra! h
    rw [collatz_even (by omega)] at hi
    omega
  rw [collatz_odd o] at hi
  have first : citer 1 (collatz w)=(3*w+1)/2 := by
    rw [collatz_odd o,citer,citer,collatz_even (by omega)]
  have bd : ∀ j≤1, citer j (collatz w)≤H := by
    intro j le
    interval_cases j
    · rw [citer,collatz_odd o];omega
    · rw [first];omega
  have ge : 2*n≤3*w+1 := by
    by_contra! small
    exact no ⟨1,by rw [first];omega,bd⟩
  refine ⟨w,⟨l,?_,ge,hi.2,e⟩,no⟩
  by_contra! r
  have second : citer 2 (collatz w)=(3*w+1)/2/2 := by
    rw [citer,first,collatz_even (by omega)]
  apply no
  refine ⟨2,by rw [second];omega,?_⟩
  intro j le
  by_cases lt : j≤1
  · exact bd j lt
  rw [show j=2 by omega,second];omega

theorem exact_relevant {n H : Nat} (odd : n%2=1) :
    DropAt n H ↔ OddClearedAt n H ∧ ∀ w, Relevant n H w → Falls n H (3*w+1) := by
  constructor
  · intro d
    refine ⟨drop_to_rank odd d,?_⟩
    rintro w ⟨_,mod,_,_,e⟩
    rw [← collatz_odd (show w%2=1 by omega)]
    exact (touch_same e).mp d
  rintro ⟨clear,ok⟩
  by_contra fail
  obtain ⟨w,r,no⟩ := obstruction clear fail
  have mod := r.2.1
  rw [collatz_odd (show w%2=1 by omega)] at no
  exact no (ok w r)

theorem lift_touch {n H w K : Nat} (e : Touch n H w) (le : H≤K) :
    Touch n K w := by
  obtain ⟨a,b,pa,pb,eq⟩ := e
  exact ⟨a,b,fun j l => ⟨(pa j l).1,(pa j l).2.trans le⟩,
    fun j l => ⟨(pb j l).1,(pb j l).2.trans le⟩,eq⟩

/-- If the height of first clearance does not suffice for descent, a single
smaller label pays for the entire missing part at every larger ceiling. -/
theorem inherit_drop {n H : Nat} (clear : OddClearedAt n H) (fail : ¬DropAt n H) :
    ∃ w, Relevant n H w ∧ ∀ K, DropAt w K → H<K ∧ DropAt n K := by
  obtain ⟨w,r,no⟩ := obstruction clear fail
  refine ⟨w,r,?_⟩
  intro K d
  have fall : Falls n K (collatz w) := by
    obtain ⟨t,low,cap⟩ := d
    cases t with
    | zero => exact ((Nat.lt_irrefl _) low).elim
    | succ t =>
      refine ⟨t,?_,?_⟩
      · rw [← citer_comm,← citer]
        exact low.trans r.1
      intro j le
      rw [← citer_comm,← citer]
      exact cap _ (by omega)
  have gt : H<K := by
    by_contra! small
    obtain ⟨t,l,bd⟩ := fall
    exact no ⟨t,l,fun j le => (bd j le).trans small⟩
  exact ⟨gt,(touch_same (lift_touch r.2.2.2.2 gt.le)).mpr fall⟩
end FirstExit

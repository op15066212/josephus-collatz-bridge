import BandTransfer

/-! Integer lower bounds for distinct odd inverse images and the
exceptional set in a fixed relative interval. Convergence is not used
to build the inverse tree. The final connectivity criterion is an
equivalence, not a proof that the required intervals exist. -/
namespace BandMass
open Finset MeetingBarrier JosephusPeakBridge ThinBand

/-- Potential on the six classes prime to three, indexed modulo nine. -/
def weight (n : Nat) := [0,225,305,0,172,147,0,100,215][n%9]?.getD 0
def part (e : Nat) := [0,99,85,57,39,26,18,12,8,5,3][e]?.getD 0
def source (n e : Nat) := (2^e*n-1)/3
def options (n : Nat) := (Icc 1 10).filter (fun e => (2^e*n)%9=4 ∨ (2^e*n)%9=7)

set_option maxRecDepth 8192 in
theorem table : ∀ i : Fin 27, i.val%3≠0 →
    100*weight i.val+55≤∑ e ∈ options i.val, part e*weight (source i.val e) := by
  decide +kernel

theorem total {n : Nat} (nz : n%3≠0) :
    100*weight n+55≤∑ e ∈ options n, part e*weight (source n e) := by
  have h := table ⟨n%27,by omega⟩ (by change n%27%3≠0;omega)
  change 100*weight (n%27)+55≤∑ e ∈ options (n%27), part e*weight (source (n%27) e) at h
  have same : options (n%27)=options n := by
    unfold options
    congr 1
    funext e
    have eq : 2^e*(n%27)%9=2^e*n%9 := by
      rw [Nat.mul_mod,show n%27%9=n%9 by omega,← Nat.mul_mod]
    rw [eq]
  have wn : weight (n%27)=weight n := by unfold weight;rw [show n%27%9=n%9 by omega]
  rw [same,wn] at h
  apply le_trans h
  apply le_of_eq
  apply sum_congr rfl
  intro e mem
  have m := (mem_filter.mp mem).2
  have eq : 2^e*(n%27)%27=2^e*n%27 := Nat.mul_mod_mod _ _ _
  unfold source weight
  rw [show (2^e*(n%27)-1)/3%9=(2^e*n-1)/3%9 by omega]

/-- Each term loses at most 305 times 99 before division by 100. -/
theorem split_size {n t : Nat} (nz : n%3≠0) (big : 5600≤t) :
    weight n*t ≤ ∑ e ∈ options n, weight (source n e)*(part e*t/100) := by
  have bound : ∑ e ∈ options n, weight (source n e)*99 ≤ 10*(305*99) := by
    have hi : ∀ i : Fin 9, weight i≤305 := by decide
    have size : (options n).card≤10 := (card_filter_le _ _).trans (by decide)
    calc
      _ ≤ ∑ _e ∈ options n, 305*99 := by
        apply sum_le_sum
        intro i _
        have h := hi ⟨source n i%9,by omega⟩
        simp [weight] at h ⊢
        omega
      _ ≤ _ := by rw [sum_const,smul_eq_mul];gcongr
  have h := Nat.mul_le_mul_right t (total nz)
  rw [sum_mul] at h
  have le : ∑ e ∈ options n, part e*weight (source n e)*t ≤
      (∑ e ∈ options n, weight (source n e)*(part e*t/100))*100 +
      ∑ e ∈ options n, weight (source n e)*99 := by
    rw [sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro e _
    nlinarith [Nat.mul_le_mul_left (weight (source n e)) (show part e*t≤part e*t/100*100+99 by omega)]
  rw [Nat.add_mul,Nat.mul_assoc] at h
  omega
/-- Only the root is required to have no positive return. -/
def Free (n : Nat) := ∀ t, 0<t → walk t n≠n
def Below (n x : Nat) := ∃ t, walk t x=n
theorem append (a b n : Nat) : walk (a+b) n=walk a (walk b n) := by
  induction b generalizing n with
  | zero => rfl
  | succ b ih => exact ih _

theorem disjoint {n u v x : Nat} (free : Free n) (p : nextRank u=n) (q : nextRank v=n)
    (l : Below u x) (r : Below v x) : u=v := by
  obtain ⟨i,rfl⟩ := l
  obtain ⟨j,rfl⟩ := r
  have uniq (a b : Nat) (lo : a<b) (h : nextRank (walk a x)=n)
      (g : nextRank (walk b x)=n) : False := by
    apply free (b-a) (by omega)
    rw [← h,show nextRank (walk a x)=walk (1+a) x from (append 1 a x).symm,← append,
      show b-a+(1+a)=1+b by omega,append]
    exact (g.trans h.symm).trans (append 1 a x).symm
  rcases lt_trichotomy i j with e|e|e
  · exact (uniq i j e p q).elim
  · rw [e]
  exact (uniq j i e q p).elim

theorem inherit_free {n u : Nat} (free : Free n) (p : nextRank u=n) : Free u := by
  intro t pos e
  apply free t pos
  rw [← p,show nextRank u=walk 1 u by rfl,← append,Nat.add_comm,append,e]

theorem props {n e : Nat} (o : n%2=1) (mem : e∈options n) :
    source n e%2=1 ∧ source n e%3≠0 ∧ nextRank (source n e)=n ∧
    3*source n e+1=2^e*n := by
  obtain ⟨l,a⟩ := mem_filter.mp mem
  have lo := (mem_Icc.mp l).1
  have even : 2 ∣ 2^e*n := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have eq : 3*source n e+1=2^e*n := by unfold source;omega
  have odd : source n e%2=1 := by omega
  refine ⟨odd,by omega,?_,eq⟩
  have h : 2*rankSeat (source n e/2)=2^e*n := by unfold rankSeat JosephusW.jnext;omega
  rw [nextRank,← oddAnchor_double (by omega),h,anchor_mul _ _ (by omega),oddAnchor_odd o]

theorem shrink {n e t : Nat} (o : n%2=1) (p : 0<t) (mem : e∈options n) :
    part e*t/100<t ∧ (source n e)^5*(part e*t/100)^9≤n^5*t^9 := by
  have l := mem_Icc.mp (mem_filter.mp mem).1
  have c : part e<100 ∧ (2^e)^5*(part e)^9≤3^5*100^9 := by
    obtain ⟨lo,hi⟩ := l
    interval_cases e <;> decide +kernel
  have h := (props o mem).2.2.2
  constructor
  · have := Nat.mul_lt_mul_of_pos_right c.1 p
    omega
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<3^5*100^9)
  calc
    _ = (3*source n e)^5*(100*(part e*t/100))^9 := by ring
    _ ≤ (2^e*n)^5*(part e*t)^9 := by
      have bound : 100*(part e*t/100)≤part e*t := by omega
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left bound _)
    _ = ((2^e)^5*(part e)^9)*(n^5*t^9) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ c.2

open Classical in
noncomputable def population (n X : Nat) :=
  (range (X+1)).filter (fun y => y%2=1 ∧ y%3≠0 ∧ Below n y)

/-- Distinct odd sources below X, without counting the same source at
different depths. The constraint n^5 t^9 ≤ X^5 gives the exponent 5/9. -/
theorem lower {n X t : Nat} (o : n%2=1) (nz : n%3≠0)
    (free : Free n) (p : 0<t) (room : n^5*t^9≤X^5) :
    weight n*t ≤ 1708000*(population n X).card := by
  classical
  induction t using Nat.strongRecOn generalizing n with
  | ind t ih =>
    by_cases low : t<5600
    · have w : weight n≤305 := by
        have all : ∀ i : Fin 9, weight i≤305 := by decide
        simpa [weight] using all ⟨n%9,by omega⟩
      have le : n≤X := by
        by_contra! bad
        exact (not_le_of_gt (Nat.pow_lt_pow_left bad (by decide : 5≠0)))
          ((Nat.le_mul_of_pos_right _ (show 0<t^9 by positivity)).trans room)
      have mem : n∈population n X :=
        mem_filter.mpr ⟨mem_range.mpr (by omega),o,nz,0,rfl⟩
      have card := card_pos.mpr (show (population n X).Nonempty from ⟨n,mem⟩)
      nlinarith
    let sets (e : Nat) := population (source n e) X
    have pair : Set.PairwiseDisjoint (↑(options n) : Set Nat) sets := by
      intro i hi j hj ne
      apply Finset.disjoint_left.mpr
      intro x l r
      obtain ⟨_,_,u,eq⟩ := props o hi
      obtain ⟨_,_,v,eq'⟩ := props o hj
      have same := disjoint free u v (x:=x)
        (mem_filter.mp l).2.2.2 (mem_filter.mp r).2.2.2
      apply ne
      apply Nat.pow_right_injective (by decide : 1<2)
      apply Nat.eq_of_mul_eq_mul_right (show 0<n by omega)
      rw [← eq,← eq',same]
    have sub : (options n).biUnion sets ⊆ population n X := by
      intro x m
      obtain ⟨e,h,l⟩ := mem_biUnion.mp m
      obtain ⟨b,odd,c,t,eq⟩ := mem_filter.mp l
      exact mem_filter.mpr ⟨b,odd,c,1+t,by rw [append,eq];exact (props o h).2.2.1⟩
    apply (split_size nz (by omega : 5600≤t)).trans
    apply le_trans _ (Nat.mul_le_mul_left 1708000 (card_le_card sub))
    rw [card_biUnion pair,mul_sum]
    apply sum_le_sum
    intro i h
    obtain ⟨u,v,back,_⟩ := props o h
    obtain ⟨lt,sz⟩ := shrink o p h
    by_cases zero : part i*t/100=0
    · simp [zero]
    exact ih _ lt u v (inherit_free free back) (by omega) (sz.trans room)
open CollatzBridgeNoMeet CollatzIterate InverseClockChecker

theorem one_free {u v : Nat} (ne : u≠v) (same : nextRank u=nextRank v) :
    Free u ∨ Free v := by
  by_contra! bad
  unfold Free at bad
  push Not at bad
  obtain ⟨⟨a,p,e⟩,b,q,f⟩ := bad
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      rw [walk] at e f
      rw [same] at e
      let z := nextRank v
      have g : walk (1+a) z=z := by rw [append];change nextRank (walk a (nextRank v))=nextRank v;rw [e,same]
      have h : walk (1+b) z=z := by rw [append];change nextRank (walk b (nextRank v))=nextRank v;rw [f]
      have eq : walk (b+(1+a)) z=walk (a+(1+b)) z := by rw [show b+(1+a)=a+(1+b) by omega]
      rw [append,append a,g,h] at eq
      exact ne (e.symm.trans (eq.symm.trans f))

def Ends (x : Nat) := ∃ t, citer t x=1

theorem same_fate {x y i j : Nat} (hit : citer i x=citer j y) :
    Ends x ↔ Ends y :=
  ⟨reaches_one_of_common_iterate y x j i hit.symm,reaches_one_of_common_iterate x y i j hit⟩

/-- Two distinct children of one vertex cannot both be periodic. -/
theorem free_origin (x : Nat) (p : 0<x) :
    ∃ n, n%2=1 ∧ n%3≠0 ∧ Free n ∧ (Ends n ↔ Ends x) := by
  obtain ⟨i,nz⟩ := exists_citer_not_mod_three x p
  let z := citer i x
  have pos := CycleMinimal.citer_pos x p i
  have h := children nz
  have both (c : Fin 4) : nextRank (child z c)=oddAnchor z ∧
      (Ends (child z c) ↔ Ends x) := by
    refine ⟨child_parent pos (h.2 c),?_⟩
    obtain ⟨_,o,e,_,_,eq⟩ := h.2 c
    apply same_fate (i:=e+1) (j:=i)
    rw [citer,citer_comm,collatz_odd o,eq,halve]
  have ne : child z 0≠child z 1 := h.1.ne (by decide)
  rcases one_free ne ((both 0).1.trans (both 1).1.symm) with g|g
  · exact ⟨_,(h.2 0).2.1,(h.2 0).1,g,(both 0).2⟩
  exact ⟨_,(h.2 1).2.1,(h.2 1).1,g,(both 1).2⟩
theorem reservoir (x D : Nat) (p : 0<x) :
    ∃ K>0, ∀ m X : Nat, K*(m+1)^9≤X^5 → ∃ S : Finset Nat, m<S.card ∧
      (∀ y∈S, y%2=1 ∧ y%3≠0 ∧ D<y ∧ y≤X ∧ (Ends y ↔ Ends x)) := by
  classical
  obtain ⟨n,o,nz,free,eq⟩ := free_origin x p
  have np : 0<n := by omega
  have wp : 0<weight n := by
    have h : ∀ i : Fin 9, i.val%3≠0 → 0<weight i := by decide
    have v := h ⟨n%9,by omega⟩ (by change n%9%3≠0;omega)
    simpa [weight] using v
  let A := 1708000*(D+2)
  have ap : 0<A := by unfold A;omega
  refine ⟨n^5*A^9,by positivity,?_⟩
  intro m X cap
  let T := population n X
  have l : 1708000*(D+2)*(m+1)≤1708000*T.card := by
    apply le_trans (Nat.le_mul_of_pos_left (A*(m+1)) wp)
    exact lower o nz free (by positivity) (by rw [mul_pow,← Nat.mul_assoc];exact cap)
  have size : (D+2)*(m+1)≤T.card := Nat.le_of_mul_le_mul_left (by rwa [← Nat.mul_assoc]) (by decide : 0<1708000)
  refine ⟨T \ range (D+1),?_,?_⟩
  · have sub : T⊆T \ range (D+1) ∪ range (D+1) := by
      intro i hi
      by_cases b : i<D+1
      · exact mem_union_right _ (mem_range.mpr b)
      exact mem_union_left _ (mem_sdiff.mpr ⟨hi,fun e => b (mem_range.mp e)⟩)
    have z := (card_le_card sub).trans (card_union_le _ _)
    rw [card_range] at z
    nlinarith
  intro y mem
  obtain ⟨hy,lo⟩ := mem_sdiff.mp mem
  obtain ⟨b,oy,ny,t,hit⟩ := mem_filter.mp hy
  have le := mem_range.mp b
  have := mt mem_range.mpr lo
  obtain ⟨j,ej,_⟩ := walk_clock t y oy
  exact ⟨oy,ny,by omega,by omega,(same_fate (j:=0) (ej.trans hit)).trans eq⟩

def OnePiece (P B : Nat) {H : Nat} (v : OddPeakState H) (E : Finset Nat) :=
  ∀ y, Near P B y → oddAnchor y ∉ E →
    ∃ u : PeakState H, u.val=y ∧ Relation.EqvGen RankEdge (core u) v

/-- C can depend on the given start and the chosen relative width.
The exceptional labels and height are allowed to vary. -/
theorem transfer (x P : Nat) (px : 0<x) (pp : 0<P) :
    ∃ C>0, ∀ B H (v : OddPeakState H) (E : Finset Nat), C*(E.card+1)^9≤B^5 →
      OnePiece P B v E → (Ends x ↔ Ends v.val.val) := by
  obtain ⟨a,b,grow,small⟩ := ratio P
  obtain ⟨K,kp,all⟩ := reservoir x ((P+1)*3^b) px
  let L := 3^b
  have lp : 0<L := by unfold L;positivity
  have twice : 2*(3^b)^L≤(2^a)^L := by
    have boost (i : Nat) : (L+i)*L^i ≤ L*(2^a)^i := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ,pow_succ,← Nat.mul_assoc L ((2^a)^i)]
        apply le_trans _ (Nat.mul_le_mul_right (2^a) ih)
        have h : L+1≤2^a := grow
        calc
          _ = ((L+i+1)*L)*L^i := by ring
          _ ≤ ((L+i)*2^a)*L^i := by
            apply Nat.mul_le_mul_right
            nlinarith [Nat.mul_le_mul_left (L+i) h]
          _ = _ := by ring
    apply Nat.le_of_mul_le_mul_left _ lp
    change L*(2*L^L)≤_
    exact le_trans (by apply le_of_eq;ring) (boost L)
  let F := 2^(5*(b*L))*5462^0
  have fp : 0<F := by unfold F;positivity
  refine ⟨(2*F)^5*K*L^9,by positivity,?_⟩
  intro B H v E cap conn
  have fb : F≤B := by
    by_contra! h
    have bad := Nat.pow_lt_pow_left (show B<2*F by omega) (by decide : 5≠0)
    apply (not_le_of_gt bad)
    apply le_trans _ cap
    exact (Nat.le_mul_of_pos_right _ kp).trans
      ((Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  let X := B/F
  have up : B≤2*F*X := by
    have h := Nat.mod_add_div B F
    have md := Nat.mod_lt B fp
    have g := Nat.le_mul_of_pos_right F (Nat.div_pos fb fp)
    change B≤2*F*(B/F)
    rw [Nat.mul_assoc]
    omega
  have room : K*(E.card*L+1)^9≤X^5 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<(2*F)^5)
    calc
      _ ≤ (2*F)^5*(K*((E.card+1)*L)^9) := by
        have le : E.card*L+1≤(E.card+1)*L := by rw [Nat.add_mul];omega
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _))
      _ = (2*F)^5*K*L^9*(E.card+1)^9 := by ring
      _ ≤ B^5 := cap
      _ ≤ _ := by rw [← mul_pow];exact Nat.pow_le_pow_left up _
  obtain ⟨S,size,ok⟩ := all (E.card*L) X room
  have bound : Seeds ((P+1)*3^b) F B S := by
    intro y m
    obtain ⟨o,nz,lo,hi,_⟩ := ok _ m
    refine ⟨nz,o,lo,?_⟩
    exact (Nat.mul_le_mul_left F ((Nat.sub_le _ _).trans hi)).trans (Nat.mul_div_le B F)
  by_contra bad
  have away : ∀ n∈S, ∀ i j, citer i n≠citer j v.val.val := by
    intro n m i j hit
    exact bad ((ok _ m).2.2.2.2.symm.trans (same_fate hit))
  have count := outside_component (d:=0) pp grow twice small bound away conn
  simp only [pow_zero,Nat.mul_one] at count
  omega

def Almost (P B : Nat) := ∃ H, ∃ v : OddPeakState H, ∃ E : Finset Nat,
    E.card^2≤B ∧ OnePiece P B v E

theorem gain {C B e : Nat} (big : (512*C)^2≤B) (few : e^2≤B) :
    C*(e+1)^9≤B^5 := by
  rcases Nat.eq_zero_or_pos e with z|pos
  · rw [z];simp
    exact le_trans (show C≤B by nlinarith) (Nat.le_self_pow (by decide) _)
  by_contra! h
  apply not_le_of_gt (Nat.pow_lt_pow_left h (by decide : 2≠0))
  calc
    _ ≤ (C*(2*e)^9)^2 := by gcongr;omega
    _ = (512*C)^2*(e^2)^9 := by ring
    _ ≤ B*B^9 := Nat.mul_le_mul big (Nat.pow_le_pow_left few _)
    _ = _ := by ring

theorem square_iff (P : Nat) (pp : 0<P) :
    (∀ n, 0<n → ∃ t,citer t n=1) ↔ ∀ L, ∃ B≥L, Almost P B := by
  constructor
  · intro all L
    obtain ⟨B,l,H,v,E,cap,conn⟩ := (dominant_iff P pp).mp all L
    refine ⟨B,l,H,v,E,?_,conn⟩
    rcases Nat.eq_zero_or_pos E.card with z|p
    · simp [z]
    exact (Nat.pow_le_pow_right p (by decide : 2≤4)).trans cap
  intro cond n pos
  obtain ⟨C,cp,h⟩ := transfer n P pos pp
  obtain ⟨D,dp,g⟩ := transfer 1 P (by decide) pp
  obtain ⟨B,high,H,v,E,size,conn⟩ := cond ((512*(C+D))^2)
  have enough := gain high size
  rw [Nat.add_mul] at enough
  exact (h B H v E (by omega) conn).mpr ((g B H v E (by omega) conn).mp ⟨0,rfl⟩)

theorem retained {P B : Nat} (pp : 0<P) (large : (3*P)^2≤B)
    (E : Finset Nat) (small : E.card^2≤B) :
    ∃ y, Near P B y ∧ y%2=1 ∧ oddAnchor y∉E := by
  let f := fun i : Nat => 2*(B/2+i)+1
  have bound : P*(2*E.card+1)≤B := by
    rcases le_total E.card (3*P) with e|e
    · apply le_trans _ large
      nlinarith [Nat.mul_le_mul_left P e]
    apply le_trans _ small
    nlinarith [Nat.mul_le_mul_left E.card e]
  have fits (i : Nat) (l : i≤E.card) : Near P B (f i) := by
    unfold Near f
    constructor
    · omega
    have := Nat.mul_le_mul_left P (show 2*(B/2+i)+1≤B+(2*E.card+1) by omega)
    rw [Nat.mul_add P B] at this
    rw [Nat.add_mul];omega
  by_contra! none
  have sub : (range (E.card+1)).image f⊆E := by
    intro y mem
    obtain ⟨i,l,rfl⟩ := mem_image.mp mem
    have o : f i%2=1 := by unfold f;omega
    have val := none _ (fits i (Nat.le_of_lt_succ (mem_range.mp l))) o
    rwa [oddAnchor_odd o] at val
  have inj : Function.Injective f := by intro i j eq;unfold f at eq;omega
  have cap := card_le_card sub
  rw [card_image_of_injective _ inj,card_range] at cap
  omega

theorem moving_width (B : Nat) (big : 4≤B) : Almost B B := by
  let v : OddPeakState 1 := ⟨⟨1,by decide,le_rfl⟩,by decide⟩
  refine ⟨1,v,{oddAnchor B,oddAnchor (B+1)},?_,?_⟩
  · have h : (insert (oddAnchor B) ({oddAnchor (B+1)} : Finset Nat)).card≤2 :=
      (card_insert_le _ _).trans (by simp)
    exact (Nat.pow_le_pow_left h 2).trans big
  intro y hy miss
  have l := hy.1
  have u := Nat.le_of_mul_le_mul_left (hy.2.trans_eq (Nat.mul_comm _ _)) (by omega : 0<B)
  apply False.elim
  apply miss
  rcases (show y=B ∨ y=B+1 by omega) with rfl|rfl <;> simp

theorem power_iff (P : Nat) (pp : 0<P) :
    (∀ n, 0<n → ∃ t,citer t n=1) ↔
    ∀ C>0, ∃ B H, ∃ v : OddPeakState H, ∃ E : Finset Nat,
      C*(E.card+1)^9≤B^5 ∧ OnePiece P B v E := by
  constructor
  · intro all C _
    obtain ⟨B,h,H,v,E,s,c⟩ := (square_iff P pp).mp all ((512*C)^2)
    exact ⟨B,H,v,E,gain h s,c⟩
  intro cond n pos
  obtain ⟨C,cp,h⟩ := transfer n P pos pp
  obtain ⟨D,dp,g⟩ := transfer 1 P (by decide) pp
  obtain ⟨B,H,v,E,cap,conn⟩ := cond (C+D) (by omega)
  rw [Nat.add_mul] at cap
  exact (h B H v E (by omega) conn).mpr ((g B H v E (by omega) conn).mp ⟨0,rfl⟩)

end BandMass

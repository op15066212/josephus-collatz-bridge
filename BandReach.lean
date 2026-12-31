import BatchRank
import BandMass

/-! A fixed relative band supplies many distinct odd representatives
whose original starting values reach a prescribed target without
exceeding their initial height. The constants depend only on the
relative width. This does not establish the one-component hypothesis. -/
namespace CloseBand
open BandMass ThinBand MeetingBarrier CollatzIterate CollatzBridgeNoMeet JosephusPeakBridge Finset

def Arrives (H n z : Nat) := ∃ t, citer t n=z ∧ ∀ i≤t, citer i n≤H

theorem join {H n y z : Nat} (a : Arrives H n y) (b : Arrives H y z) : Arrives H n z := by
  obtain ⟨i,e,l⟩ := a
  obtain ⟨j,g,u⟩ := b
  refine ⟨j+i,by rw [CollatzBridgeSuff.cadd,e,g],?_⟩
  intro t le
  by_cases h : t≤ i
  · exact l _ h
  rw [← Nat.sub_add_cancel (by omega : i≤t),CollatzBridgeSuff.cadd,e]
  exact u _ (by omega)

theorem up {H G n z : Nat} (a : Arrives H n z) (b : H≤G) : Arrives G n z := by
  obtain ⟨t,e,l⟩ := a
  exact ⟨t,e,fun i h => (l i h).trans b⟩

theorem halving {H e n : Nat} (cap : 2^e*n≤H) : Arrives H (2^e*n) n := by
  induction e with
  | zero => simp only [pow_zero,one_mul] at cap ⊢;exact ⟨0,rfl,fun i l => by rw [show i=0 by omega];exact cap⟩
  | succ e ih =>
    rw [pow_succ',Nat.mul_assoc] at cap ⊢
    refine join (y:=2^e*n) ⟨1,(collatz_even (show (2*(2^e*n))%2=0 by omega)).trans (by omega),?_⟩ (ih (by omega))
    intro i l
    interval_cases i
    · exact cap
    change collatz (2*(2^e*n))≤H
    rw [collatz_even (by omega)];omega

theorem branch {H w n e : Nat} (o : w%2=1) (hit : 3*w+1=2^e*n) (cap : 3*w+1≤H) :
    Arrives H w n := by
  refine join (y:=2^e*n) ⟨1,(collatz_odd o).trans hit,?_⟩ (halving (by omega))
  intro i l
  interval_cases i
  · change w≤H;omega
  change collatz w≤H
  rwa [collatz_odd o]

def Good (n X : Nat) := fun y => y%2=1 ∧ y%3≠0 ∧ Below n y ∧ Arrives (4*X) y n
open Classical in
noncomputable def pop (n X : Nat) := (range (X+1)).filter (Good n X)

/-- Refine BandMass.lower by keeping only the inverse paths that fit.
Every retained odd input is at most X, so its odd departure fits in 4X. -/
theorem bounded_lower {n X t : Nat} (o : n%2=1) (nz : n%3≠0)
    (free : Free n) (p : 0<t) (room : n^5*t^9≤X^5) :
    BandMass.weight n*t ≤ 1708000*(pop n X).card := by
  classical
  induction t using Nat.strongRecOn generalizing n with
  | ind t ih =>
    by_cases low : t<5600
    · have w : BandMass.weight n≤305 := by
        have all : ∀ i : Fin 9, BandMass.weight i≤305 := by decide
        simpa [BandMass.weight] using all ⟨n%9,by omega⟩
      have le : n≤X := by
        by_contra! bad
        exact (not_le_of_gt (Nat.pow_lt_pow_left bad (by decide : 5≠0)))
          ((Nat.le_mul_of_pos_right _ (show 0<t^9 by positivity)).trans room)
      have mem : n∈pop n X :=
        mem_filter.mpr ⟨mem_range.mpr (by omega),o,nz,⟨0,rfl⟩,0,rfl,fun i l => by rw [show i=0 by omega]; change n≤4*X;omega⟩
      have card := card_pos.mpr (show (pop n X).Nonempty from ⟨n,mem⟩)
      nlinarith
    let sets (e : Nat) := pop (source n e) X
    have pair : Set.PairwiseDisjoint (↑(options n) : Set Nat) sets := by
      intro i hi j hj ne
      apply Finset.disjoint_left.mpr
      intro x l r
      obtain ⟨_,_,u,eq⟩ := props o hi
      obtain ⟨_,_,v,eq'⟩ := props o hj
      have same := disjoint free u v (x:=x)
        (mem_filter.mp l).2.2.2.1 (mem_filter.mp r).2.2.2.1
      apply ne
      apply Nat.pow_right_injective (by decide : 1<2)
      apply Nat.eq_of_mul_eq_mul_right (show 0<n by omega)
      rw [← eq,← eq',same]
    have sub : (options n).biUnion sets ⊆ pop n X := by
      intro x m
      obtain ⟨e,h,l⟩ := mem_biUnion.mp m
      obtain ⟨b,odd,c,⟨j,eq⟩,a⟩ := mem_filter.mp l
      have small := (shrink o p h).2.trans room
      have pe : 0<part e := by
        obtain ⟨lo,hi⟩ := mem_Icc.mp (mem_filter.mp h).1
        interval_cases e <;> decide
      have z : 0<part e*t/100 := by
        have := Nat.le_mul_of_pos_left t pe
        omega
      have le : source n e≤X := by
        by_contra! bad
        exact (not_le_of_gt (Nat.pow_lt_pow_left bad (by decide : 5≠0)))
          ((Nat.le_mul_of_pos_right _ (show 0<(part e*t/100)^9 by positivity)).trans small)
      obtain ⟨v,_,u,d⟩ := props o h
      refine mem_filter.mpr ⟨b,odd,c,⟨1+j,by rw [append,eq];exact u⟩,join a ?_⟩
      exact branch v d (by omega)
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
theorem child_cap {n : Nat} (nz : n%3≠0) (c : Fin 4) :
    child n c≤8192*n := by
  obtain ⟨_,_,e,l,_,eq⟩ := (children nz).2 c
  have u := Nat.pow_le_pow_right (by decide : 0<2)
    (l.trans ((by decide : ∀ i, ThinBand.weight i≤13) c))
  have := Nat.mul_le_mul_right n u
  omega

theorem free_root (x : Nat) (nz : x%3≠0) :
    ∃ n, n%2=1 ∧ n%3≠0 ∧ Free n ∧ n≤8192*x ∧ Arrives (4*n) n x := by
  let z := x
  have pos : 0<x := by omega
  have h := children nz
  have both (c : Fin 4) : nextRank (child z c)=oddAnchor z ∧
      Arrives (4*child z c) (child z c) x := by
    refine ⟨child_parent pos (h.2 c),?_⟩
    obtain ⟨_,o,e,_,_,eq⟩ := h.2 c
    change Arrives (4*child x c) (child x c) x
    exact branch o eq (by omega)
  have ne : child z 0≠child z 1 := h.1.ne (by decide)
  rcases one_free ne ((both 0).1.trans (both 1).1.symm) with g|g
  · exact ⟨_,(h.2 0).2.1,(h.2 0).1,g,child_cap nz _,(both 0).2⟩
  exact ⟨_,(h.2 1).2.1,(h.2 1).1,g,child_cap nz _,(both 1).2⟩
theorem direct (D : Nat) :
    ∃ K>0, ∀ x, x%3≠0 → ∀ m X : Nat, K*x^5*(m+1)^9≤X^5 → ∃ S : Finset Nat, m<S.card ∧
      (∀ y∈S, y%2=1 ∧ y%3≠0 ∧ D<y ∧ y≤X ∧ Arrives (4*X) y x) := by
  classical
  let A := 1708000*(D+2)
  have ap : 0<A := by unfold A;omega
  refine ⟨8192^5*A^9,by positivity,?_⟩
  intro x p m X cap
  obtain ⟨n,o,nz,free,ncap,eq⟩ := free_root x p
  have np : 0<n := by omega
  have wp : 0<BandMass.weight n := by
    have h : ∀ i : Fin 9, i.val%3≠0 → 0<BandMass.weight i := by decide
    have v := h ⟨n%9,by omega⟩ (by change n%9%3≠0;omega)
    simpa [BandMass.weight] using v
  have limit : n^5*A^9*(m+1)^9≤X^5 := by
    apply le_trans _ cap
    rw [show 8192^5*A^9*x^5=(8192*x)^5*A^9 by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ncap _))
  let T := pop n X
  have l : 1708000*(D+2)*(m+1)≤1708000*T.card := by
    apply le_trans (Nat.le_mul_of_pos_left (A*(m+1)) wp)
    exact bounded_lower o nz free (by positivity) (by rw [mul_pow,← Nat.mul_assoc];exact limit)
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
  obtain ⟨b,oy,ny,_,hit⟩ := mem_filter.mp hy
  have le := mem_range.mp b
  have := mt mem_range.mpr lo
  have npX : n≤X := by
    have low : n^5≤X^5 := le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0<A^9))
      (le_trans (Nat.le_mul_of_pos_right _ (by positivity)) limit)
    by_contra! bad
    exact (not_le_of_gt (Nat.pow_lt_pow_left bad (by decide : 5≠0))) low
  exact ⟨oy,ny,by omega,by omega,join hit (up eq (by omega))⟩

theorem reach_core (x H : Nat) (p : 0<x) (le : x≤H) : Arrives H x (oddAnchor x) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rcases Nat.mod_two_eq_zero_or_one x with e|o
    · have eq : oddAnchor x=oddAnchor (x/2) := by
        conv_lhs => rw [oddAnchor,dite_eq_left ⟨p,e⟩]
      rw [eq]
      have init : Arrives H x (x/2) := by
        refine ⟨1,collatz_even e,?_⟩
        intro i l
        interval_cases i
        · exact le
        change collatz x≤H
        rw [collatz_even e];omega
      exact join init (ih _ (by omega) (by omega) (by omega))
    rw [oddAnchor_odd o]
    exact ⟨0,rfl,fun i l => by rw [show i=0 by omega];exact le⟩

theorem rank_bound (k x H : Nat) (o : x%2=1) (size : 4^k*x≤H) :
    Arrives H x (walk k x) := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero,one_mul] at size
    exact ⟨0,rfl,fun i l => by rw [show i=0 by omega];exact size⟩
  | succ k ih =>
    have h : 3*x+1=2*rankSeat (x/2) := by unfold rankSeat JosephusW.jnext;omega
    have small : 4*x≤H := by
      rw [pow_succ,Nat.mul_assoc] at size
      exact (Nat.le_mul_of_pos_left _ (by positivity)).trans size
    have yp : 0<rankSeat (x/2) := by omega
    have start := branch (H:=H) (e:=1) o h (by omega)
    have cap : rankSeat (x/2)≤H := by omega
    apply join (join start (reach_core _ _ yp cap))
    apply ih _ (oddAnchor_spec yp).2.2
    rw [pow_succ,Nat.mul_assoc] at size
    exact le_trans (Nat.mul_le_mul_left _ ((oddAnchor_spec yp).2.1.trans (by omega))) size
/-- First allow a constant height factor independent of the target. -/
theorem transfer_direct (P : Nat) (pp : 0<P) :
    ∃ M, 4≤M ∧ ∃ C>0, ∀ x, x%3≠0 → ∀ B m : Nat, C*x^5*(m+1)^9≤B^5 →
      ∃ U : Finset Nat, m<U.card ∧ ∀ z∈U, ∃ y, Near P B y ∧ oddAnchor y=z ∧
        Arrives (M*B) z x := by
  obtain ⟨a,b,grow,small⟩ := ratio P
  obtain ⟨K,kp,all⟩ := direct ((P+1)*3^b)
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
  refine ⟨4^(b*L+1),Nat.pow_le_pow_right (by decide : 0<4) (by omega : 1≤b*L+1), (2*F)^5*K*L^9,by positivity,?_⟩
  intro x px B m cap
  have xp : 0<x := by omega
  have lp9 : 0<L^9 := by positivity
  have xp5 : 0<x^5 := by positivity
  have fb : F≤B := by
    by_contra! h
    have bad := Nat.pow_lt_pow_left (show B<2*F by omega) (by decide : 5≠0)
    apply (not_le_of_gt bad)
    apply le_trans _ cap
    exact (Nat.le_mul_of_pos_right _ kp).trans
      ((Nat.le_mul_of_pos_right _ lp9).trans ((Nat.le_mul_of_pos_right _ xp5).trans (Nat.le_mul_of_pos_right _ (show 0<(m+1)^9 by positivity))))
  let X := B/F
  have up : B≤2*F*X := by
    have h := Nat.mod_add_div B F
    have md := Nat.mod_lt B fp
    have g := Nat.le_mul_of_pos_right F (Nat.div_pos fb fp)
    change B≤2*F*(B/F)
    rw [Nat.mul_assoc]
    omega
  have room : K*x^5*(m*L+1)^9≤X^5 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<(2*F)^5)
    calc
      _ ≤ (2*F)^5*(K*x^5*((m+1)*L)^9) := by
        have le : m*L+1≤(m+1)*L := by rw [Nat.add_mul];omega
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _))
      _ = (2*F)^5*K*L^9*x^5*(m+1)^9 := by ring
      _ ≤ B^5 := cap
      _ ≤ _ := by rw [← mul_pow];exact Nat.pow_le_pow_left up _
  obtain ⟨S,size,ok⟩  := all x px (m*L) X room
  have bound : Seeds ((P+1)*3^b) F B S := by
    intro y m
    obtain ⟨o,nz,lo,hi,_⟩ := ok _ m
    refine ⟨nz,o,lo,?_⟩
    exact (Nat.mul_le_mul_left F ((Nat.sub_le _ _).trans hi)).trans (Nat.mul_div_le B F)
  classical
  have count := full_count (d:=0) pp grow twice small bound
  simp only [pow_zero,Nat.mul_one] at count
  refine ⟨Images P B b L 0 S, Nat.lt_of_mul_lt_mul_right (size.trans_le count),?_⟩
  intro z mem
  obtain ⟨y,h,rfl⟩ := mem_image.mp mem
  obtain ⟨_,near,k,le,_,hit⟩ := mem_filter.mp h
  change walk (b*k) (oddAnchor y)∈S at hit
  have pos : 0<y := lt_of_lt_of_le (lt_of_lt_of_le fp fb) near.1
  have yy : y≤2*B := by
    have c := near.2
    rw [Nat.add_mul,one_mul] at c
    by_contra! h
    have := Nat.mul_lt_mul_of_pos_left h pp
    nlinarith
  have rel : 4^(b*k)*oddAnchor y≤4^(b*L+1)*B := by
    apply (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<4) (Nat.mul_le_mul_left b le))
      ((oddAnchor_spec pos).2.1.trans yy)).trans
    rw [pow_succ,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨y,near,rfl,join (rank_bound _ _ _ (oddAnchor_spec pos).2.2 rel) ?_⟩
  have xl : X≤B := Nat.div_le_self _ _
  have pow : 4≤4^(b*L+1) := Nat.pow_le_pow_right (by decide : 0<4) (by omega : 1≤b*L+1)
  exact CloseBand.up ((ok _ hit).2.2.2.2) (Nat.mul_le_mul pow xl)

/-- Reserve enough initial halvings for the path to fit at its own height.
The dyadic factor is chosen once, before the target and the band. -/
theorem own_peak (P : Nat) (pp : 0<P) :
    ∃ C>0, ∀ x, x%3≠0 → ∀ B m : Nat, C*x^5*(m+1)^9≤B^5 →
      ∃ U : Finset Nat, m<U.card ∧ ∀ z∈U, ∃ y, Near P B y ∧ oddAnchor y=z ∧
        Arrives y y x := by
  obtain ⟨M,mp,C,cp,supply⟩ := transfer_direct (2*P) (by omega)
  let j := Nat.log 2 M+1
  let D := 2^j
  have dp : 0<D := by unfold D;positivity
  have md : M≤D := (Nat.lt_pow_succ_log_self (by decide : 1<2) M).le
  let T := (2*P+1)*D
  have tp : 0<T := by unfold T;positivity
  refine ⟨T^5+C*D^5,by positivity,?_⟩
  intro x px B m cap
  have xp : 0<x := by omega
  simp only [Nat.add_mul] at cap
  have tb : T≤B := by
    by_contra! h
    apply not_le_of_gt (Nat.pow_lt_pow_left h (by decide : 5≠0))
    exact (Nat.le_mul_of_pos_right (T^5) (show 0<x^5 by positivity)).trans ((Nat.le_mul_of_pos_right _ (show 0<(m+1)^9 by positivity)).trans (by omega))
  let A := B/D+1
  have bounds : B≤D*A ∧ D*A≤B+D := by
    have := Nat.mod_add_div B D
    have := Nat.mod_lt B dp
    unfold A;rw [Nat.mul_add,Nat.mul_one];omega
  have room : C*x^5*(m+1)^9≤A^5 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<D^5)
    rw [← mul_pow]
    apply le_trans _ (Nat.pow_le_pow_left bounds.1 5)
    rw [show D^5*(C*x^5*(m+1)^9)=C*D^5*x^5*(m+1)^9 by ring]
    omega
  obtain ⟨U,size,ok⟩ := supply x px A m room
  refine ⟨U,size,?_⟩
  intro z mem
  obtain ⟨y,h,e,path⟩ := ok _ mem
  have pos : 0<y := lt_of_lt_of_le (Nat.succ_pos _) h.1
  refine ⟨D*y,⟨bounds.1.trans (Nat.mul_le_mul_left D h.1),?_⟩,
    (anchor_mul j y pos).trans e,?_⟩
  · have h1 := Nat.mul_le_mul_left D h.2
    have h2 := Nat.mul_le_mul_left (2*P+1) bounds.2
    unfold T at tb
    nlinarith
  have le : y≤D*y := Nat.le_mul_of_pos_left _ dp
  rw [← e] at path
  exact join (halving (e:=j) (n:=y) le_rfl) (join (reach_core y _ pos le)
    (CloseBand.up path (Nat.mul_le_mul md h.1)))

open InverseClockChecker
theorem anchored {P B N H C : Nat} {v : OddPeakState H} {E : Finset Nat}
    (conn : OnePiece P B v E) (cover : ∀ x, x%3≠0 → ∀ B m : Nat, C*x^5*(m+1)^9≤B^5 →
      ∃ U : Finset Nat, m<U.card ∧ ∀ z∈U, ∃ y, Near P B y ∧ oddAnchor y=z ∧ Arrives y y x)
    (size : C*N^5*(E.card+1)^9≤B^5)
    (x : Nat) (nz : x%3≠0) (le : x≤N) :
    ∃ a : PeakState H, a.val=x ∧ Relation.EqvGen RankEdge (core a) v := by
  obtain ⟨U,hi,all⟩ := cover x nz B E.card (le_trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _))) size)
  have out : ¬U⊆E := fun h => (not_le_of_gt hi) (card_le_card h)
  obtain ⟨z,u,e⟩ := Set.not_subset.mp out
  obtain ⟨y,near,eq,⟨t,hit,bd⟩⟩ := all z u
  obtain ⟨w,hw,path⟩ := conn y near (by rwa [eq])
  have yp : 0<y := hw ▸ w.property.1
  have cap : y≤H := hw ▸ w.property.2
  have bound := (bd t le_rfl).trans cap
  rw [hit] at bound
  let a : PeakState H := ⟨x,by omega,bound⟩
  refine ⟨a,rfl,.trans _ _ _ ((peak_component_iff_josephus_rank a w).mp ?_) path⟩
  apply (peak_component_iff_common_iterate a w).mpr
  refine ⟨0,t,?_,?_,?_⟩
  · rw [hw];exact hit.symm
  · intro i hi;rw [show i=0 by omega,citer];exact a.property
  intro i hi
  rw [hw]
  exact ⟨CycleMinimal.citer_pos y yp i,(bd i hi).trans cap⟩

theorem finite_prefix (P : Nat) (pp : 0<P) :
    ∃ C>0, ∀ B N H, ∀ v : OddPeakState H, ∀ E : Finset Nat,
      C*(3*N+1)^5*(E.card+1)^9≤B^5 → OnePiece P B v E →
      ∀ n, 0<n → n≤N → ∃ t,citer t n=1 := by
  obtain ⟨C,cp,cover⟩ := own_peak P pp
  refine ⟨C,cp,?_⟩
  intro B N H v E size conn n np le
  obtain ⟨a,ha,pa⟩ := anchored conn cover size 1 (by decide) (by omega)
  let x := 3*oddAnchor n+1
  have low := (oddAnchor_spec np).2.1
  obtain ⟨w,hw,pw⟩ := anchored conn cover size x (by unfold x;omega) (by unfold x;omega)
  have edge := (peak_component_iff_josephus_rank w a).mpr (.trans _ _ _ pw (.symm _ _ pa))
  obtain ⟨i,j,hit,_⟩ := (peak_component_iff_common_iterate _ _).mp edge
  rw [hw,ha] at hit
  obtain ⟨k,eq,_⟩ := reach_core n n np le_rfl
  have reach : citer (k+1) n=x := by rw [citer,eq,collatz_odd (oddAnchor_spec np).2.2]
  exact reaches_one_of_common_iterate n x (k+1) 0 reach
    (reaches_one_of_common_iterate _ _ i j hit ⟨0,rfl⟩)

/-- The whole prefix fits at the original graph height. The target
3n+1 avoids divisibility by three even when n itself is excluded. -/
theorem bounded_prefix (P : Nat) (pp : 0<P) :
    ∃ C>0, ∀ B N H, ∀ v : OddPeakState H, ∀ E : Finset Nat, 3≤N →
      C*(3*N+1)^5*(E.card+1)^9≤B^5 → OnePiece P B v E →
      FirstExit.FitsBatch N H := by
  obtain ⟨C,cp,cover⟩ := own_peak P pp
  refine ⟨C,cp,?_⟩
  intro B N H v E big size conn
  apply (FirstExit.coverage_iff big).mpr
  intro n odd gt le
  obtain ⟨a,ha,pa⟩ := anchored conn cover size 1 (by decide) (by omega)
  obtain ⟨w,hw,pw⟩ := anchored conn cover size (3*n+1) (by omega) (by omega)
  have hi := w.property.2
  rw [hw] at hi
  let x : PeakState H := ⟨n,by omega,by omega⟩
  have edge : PeakEdge x w := by change collatz n=w.val;rw [collatz_odd odd,hw]
  have link := (peak_component_iff_josephus_rank x w).mp (.rel _ _ edge)
  have small := (oddAnchor_spec a.property.1).2.1
  rw [ha] at small
  refine ⟨core x,core a,oddAnchor_odd odd,?_,.trans _ _ _ link (.trans _ _ _ pw (.symm _ _ pa))⟩
  rw [core_val,ha]
  omega

theorem excluded {x B P : Nat} {U : Finset Nat} (h : x%3=0)
    (path : ∀ z∈U, ∃ y, Near P B y ∧ oddAnchor y=z ∧ Arrives y y x) :
    U.card≤1 := by
  apply le_trans (card_le_card (show U⊆{oddAnchor x} from ?_)) (by simp)
  intro z mem
  obtain ⟨y,near,e,t,eq,_⟩ := path z mem
  rw [mem_singleton,← e,(citer_preimage_mod_three t x y h).mp eq]
  rcases Nat.eq_zero_or_pos x with rfl|p
  · rw [Nat.mul_zero]
  exact anchor_mul t x p

/-- The excluded targets have only their doubling chains as direct
preimages. The distinction concerns direct arrival, not eventual meeting. -/
theorem exact_scope (x P : Nat) (pp : 0<P) :
    x%3≠0 ↔ ∃ C>0, ∀ B m : Nat, C*(m+1)^9≤B^5 →
      ∃ U : Finset Nat, m<U.card ∧ ∀ z∈U, ∃ y, Near P B y ∧ oddAnchor y=z ∧ Arrives y y x := by
  constructor
  · intro nz
    obtain ⟨C,cp,h⟩ := own_peak P pp
    exact ⟨C*x^5,by have : 0<x := (by omega); positivity,h x nz⟩
  rintro ⟨C,p,all⟩ h
  obtain ⟨U,l,path⟩ := all (C*(1+1)^9) 1 (Nat.le_self_pow (by decide) _)
  exact (not_le_of_gt l) (excluded h path)

end CloseBand

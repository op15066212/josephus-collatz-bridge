import BandEscape
namespace TwoLengths
open JosephusPeakBridge MeetingBarrier InverseClockChecker BandMass

/-- An odd transition with one or two halvings. Its endpoint fixes the choice modulo three. -/
def Short (x y : Nat) := x%2=1 ∧ y%2=1 ∧ (3*x+1=2*y ∨ 3*x+1=4*y)

theorem backward {x y z : Nat} (h : Short x z) (g : Short y z) : x=y := by
  unfold Short at *
  omega

theorem forward {x y : Nat} (h : Short x y) : nextRank x=y := by
  obtain ⟨o,p,e⟩ := h
  have a : 2*rankSeat (x/2)=3*x+1 := by unfold rankSeat JosephusW.jnext;omega
  rw [nextRank,← oddAnchor_double (by omega),a]
  rcases e with e|e
  · rw [e,oddAnchor_double (by omega),oddAnchor_odd p]
  rw [e,show 4*y=2*(2*y) by omega,oddAnchor_double (by omega),oddAnchor_double (by omega),oddAnchor_odd p]

/-- All subsequent odd vertices up to the escape lie above the starting interval. -/
def Rises (U H x : Nat) : Prop := ∃ d, H<walk d x ∧
  ∀ i < d, Short (walk i x) (walk (i+1) x) ∧ U<walk (i+1) x

theorem bound_path {H : Nat} {x y : OddPeakState H}
    (p : Relation.ReflTransGen RankEdge x y) :
    ∃ i, walk i x.val.val=y.val.val ∧ ∀ j≤ i, walk j x.val.val≤H := by
  induction p with
  | refl =>
    refine ⟨0,rfl,?_⟩
    intro j l
    rw [show j=0 by omega]
    exact x.val.property.2
  | @tail b c _ edge ih =>
    obtain ⟨i,eq,bd⟩ := ih
    have step : walk (i+1) x.val.val=c.val.val := by
      rw [Nat.add_comm,BandMass.append,eq];exact rank_edge_step edge
    refine ⟨i+1,step,?_⟩
    intro j le
    by_cases h : j≤ i
    · exact bd j h
    rw [show j=i+1 by omega,step]
    exact c.val.property.2

theorem unique_starts {x y U H : Nat} (lx : x≤U) (ly : y≤U)
    (rx : Rises U H x) (ry : Rises U H y)
    (i j : Nat) (bx : ∀ a≤ i, walk a x≤H) (by' : ∀ a≤j, walk a y≤H)
    (eq : walk i x=walk j y) : x=y := by
  obtain ⟨d,hi,a⟩ := rx
  obtain ⟨e,hj,b⟩ := ry
  have il : i < d := by by_contra! h;exact (not_le_of_gt hi) (bx d h)
  have jl : j<e := by by_contra! h;exact (not_le_of_gt hj) (by' e h)
  clear bx by'
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact eq
    | succ j => exact ((not_le_of_gt (b j (by omega)).2) (eq ▸ lx : walk (j+1) y≤U)).elim
  | succ i ih =>
    cases j with
    | zero => exact ((not_le_of_gt (a i (by omega)).2) (eq.symm ▸ ly : walk (i+1) x≤U)).elim
    | succ j =>
      have p := (a i (by omega)).1
      rw [eq] at p
      have q := backward p (b j (by omega)).1
      apply ih j <;> first | exact q | omega

theorem distinct {U H : Nat} {x y : OddPeakState H}
    (lx : x.val.val≤U) (ly : y.val.val≤U)
    (rx : Rises U H x.val.val) (ry : Rises U H y.val.val)
    (link : Relation.EqvGen RankEdge x y) : x.val.val=y.val.val := by
  have det : Relator.RightUnique (RankEdge (H:=H)) := by
    intro a b c h g
    exact Subtype.ext (Subtype.ext ((rank_edge_step h).symm.trans (rank_edge_step g)))
  obtain ⟨z,p,q⟩ := (zigzag_iff_common_future det x y).mp link
  obtain ⟨i,left,bx⟩ := bound_path p
  obtain ⟨j,right,by'⟩ := bound_path q
  exact unique_starts lx ly rx ry i j bx by' (left.trans right.symm)
open Finset
def Seg (U d x : Nat) := ∀ i<d, Short (walk i x) (walk (i+1) x) ∧ U<walk (i+1) x

theorem concat {U d e x : Nat} (a : Seg U d x) (b : Seg U e (walk d x)) :
    Seg U (e+d) x := by
  intro i le
  by_cases h : i<d
  · exact a i h
  have hb := b (i-d) (by omega)
  rwa [← BandMass.append,← BandMass.append,show i-d+1+d=i+1 by omega,Nat.sub_add_cancel (by omega : d≤ i)] at hb

def stepN (n : Nat) := if n%4=3 then (3*n+1)/2 else (3*n+1)/4
def run : Nat → Nat → Nat
  | 0,x => x
  | i+1,x => stepN (run i x)

/-- The eight words with seven single halvings and one double halving. -/
def digit (c : Fin 8) : Nat := ![159,239,447,639,681,767,795,871] c
def factor (x : Nat) := if x%4=3 then 2 else 4
def gain : Nat → Nat → Nat
  | 0,_ => 1024
  | i+1,x => 3*gain i x / factor (run i x)

set_option maxRecDepth 8192 in
theorem finite : ∀ c : Fin 8,
    let n:=digit c
    n<1024 ∧ n%2=1 ∧ 12*n≤run 8 n ∧ gain 8 n=13122 ∧
    ∀ i : Fin 8,
      let x:=run i n
      let y:=run (i.val+1) n
      x%2=1 ∧ y%2=1 ∧ gain i n%2=0 ∧ gain (i.val+1) n%2=0 ∧
      3*x+1=factor x*y ∧ 3*gain i n=factor x*gain (i.val+1) n ∧
      3*n≤4*y ∧ 3072≤4*gain (i.val+1) n := by decide +kernel

theorem eight {U x : Nat} (c : Fin 8) (h : x%1024=digit c) (low : 4*U<3*x) :
    Seg U 8 x ∧ 12*x≤walk 8 x ∧
    ∀ k, Seg U 8 (x+1024*k) ∧ walk 8 (x+1024*k)=walk 8 x+13122*k := by
  let n := digit c
  obtain ⟨_,_,top,co,all⟩ := finite c
  let f := fun (i k : Nat) => run i n + gain i n*k
  have eq : x=n+1024*(x/1024) := by unfold n;omega
  have st (i k : Nat) (l : i < 8) : Short (f i k) (f (i+1) k) ∧
      3*(n+1024*k)≤4*f (i+1) k := by
    obtain ⟨a,b,p,q,e,g,r,s⟩ := all ⟨i,l⟩
    change run i n%2=1 at a
    change run (i+1) n%2=1 at b
    change gain i n%2=0 at p
    change gain (i+1) n%2=0 at q
    have even (u : Nat) (par : u%2=0) : u*k%2=0 := by rw [Nat.mul_mod,par];simp
    have ev := even _ p
    have ev' := even _ q
    change 3*run i n+1=factor (run i n)*run (i+1) n at e
    change 3*gain i n=factor (run i n)*gain (i+1) n at g
    change 3*n≤4*run (i+1) n at r
    change 3072≤4*gain (i+1) n at s
    have mul := congrArg (fun z => z*k) g
    have u := Nat.mul_le_mul_right k s
    dsimp [f,Short,factor] at *
    split at e <;> split_ifs at mul
    all_goals simp only [Nat.mul_assoc] at mul u
    all_goals omega

  have walkf (k i : Nat) (l : i≤8) : walk i (n+1024*k)=f i k := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Nat.add_comm i 1]
      rw [BandMass.append,ih (by omega),Nat.add_comm 1 i]
      exact forward (st i k l).1
  have good (k : Nat) (big : x≤n+1024*k) : Seg U 8 (n+1024*k) := by
    intro i l
    rw [walkf _ _ (by omega),walkf _ _ l]
    exact ⟨(st i k l).1,by have := (st i k l).2;change U<f (i+1) k;omega⟩
  have endp (k : Nat) : walk 8 (n+1024*k)=run 8 n+13122*k := by
    rw [walkf _ _ le_rfl];unfold f n;rw [co]
  change 12*n≤run 8 n at top
  generalize x/1024 = t at eq
  subst x
  refine ⟨good t le_rfl,by rw [endp];omega,?_⟩
  intro k
  rw [show n+1024*t+1024*k=n+1024*(t+k) by omega,endp,endp]
  exact ⟨good _ (by omega),by omega⟩

theorem choose_digit {x a : Nat} (odd : x%2=1) (oa : Odd a) (c : Fin 8) :
    ∃ t : Fin 512, (x+2*a*t.val)%1024=digit c := by
  let f : Fin 512 → Fin 512 := fun t => ⟨(x/2+a*t.val)%512,Nat.mod_lt _ (by decide)⟩
  have inj : Function.Injective f := by
    intro t u e
    have eq : x/2+a*t.val ≡ x/2+a*u.val [MOD 512] := congrArg Fin.val e
    have cp : Nat.Coprime 512 a := ((Nat.coprime_two_right.mpr oa).pow_right 9).symm
    have r := Nat.ModEq.cancel_left_of_coprime cp (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) eq)
    unfold Nat.ModEq at r
    rw [Nat.mod_eq_of_lt t.isLt,Nat.mod_eq_of_lt u.isLt] at r
    exact Fin.ext r
  obtain ⟨lt,par,_⟩ := finite c
  obtain ⟨t,eq⟩ := Finite.surjective_of_injective inj (⟨digit c/2,by omega⟩ : Fin 512)
  have e : (x/2+a*t.val)%512=digit c/2 := congrArg Fin.val eq
  refine ⟨t,?_⟩
  rw [Nat.mul_assoc]
  omega

theorem digits_ne : ∀ i j : Fin 8, digit i=digit j → i=j := by decide +kernel

theorem branch {x a U : Nat} (odd : x%2=1) (oa : Odd a) (low : 4*U<3*x)
    : ∃ f : Fin 8 → Fin 512, Function.Injective f ∧
      ∀ c k, let z:=x+2*a*((f c).val+512*k)
             Seg U 8 z ∧ 12*z≤walk 8 z ∧
             walk 8 z=walk 8 (x+2*a*(f c).val)+2*(6561*a)*k := by
  choose f hf using choose_digit odd oa
  refine ⟨f,fun i j e => digits_ne i j (by rw [← hf i,← hf j,e]),?_⟩
  intro c k
  let y:=x+2*a*(f c).val
  have l : 4*U<3*y := by unfold y;omega
  have s := eight c (hf c) l
  dsimp only
  rw [show x+2*a*((f c).val+512*k)=y+1024*(a*k) by unfold y;ring]
  obtain ⟨b,e⟩ := s.2.2 (a*k)
  refine ⟨b,?_,?_⟩
  · rw [e];have h : 12*y≤walk 8 y := s.2.1
    change _≤walk 8 y+13122*(a*k)
    omega
  rw [e];ring

/-- Each of the eight continuations is available at every stage since the slope stays odd after removing a factor of two. -/
theorem many {x a U : Nat} (odd : x%2=1) (oa : Odd a) (low : 4*U<3*x)
    (j : Nat) : ∃ S : Finset Nat, S.card=8^j ∧ ∀ t∈S, t<512^j ∧
      ∀ k : Nat, let y:=x+2*a*(t+512^j*k)
                 Seg U (8*j) y ∧ 12^j*y≤walk (8*j) y := by
  induction j generalizing x a with
  | zero =>
    refine ⟨{0},by simp,?_⟩
    intro t h
    simp only [mem_singleton] at h
    subst t
    simp [Seg,walk]
  | succ j ih =>
    obtain ⟨f,inj,all⟩ := branch odd oa low
    let y := fun c => x+2*a*(f c).val
    have recs (c : Fin 8) : ∃ S : Finset Nat, S.card=8^j ∧ ∀ t∈S, t<512^j ∧ ∀ k : Nat, let z:=walk 8 (y c)+2*(6561*a)*(t+512^j*k); Seg U (8*j) z ∧ 12^j*z≤walk (8*j) z := by
      have b : Seg U 8 (y c) ∧ 12*y c≤walk 8 (y c) := by
        simpa [y] using all c 0
      have o := (b.1 7 (by decide)).1.2.1
      have l : 4*U<3*walk 8 (y c) := by
        have : x≤y c := by unfold y;omega
        omega
      exact ih o (show Odd (6561*a) from Odd.mul (by decide) oa) l
    choose S hs mem using recs
    let g := fun (c : Fin 8) (t : Nat) => (f c).val+512*t
    have unique {c d : Fin 8} {t u : Nat} (e : g c t=g d u) : c=d ∧ t=u := by
      unfold g at e
      exact ⟨inj (Fin.ext (by omega)),by omega⟩
    refine ⟨univ.biUnion (fun c => (S c).image (g c)),?_,?_⟩
    · rw [card_biUnion]
      · have card (c : Fin 8) : ((S c).image (g c)).card=8^j :=
          (card_image_of_injective _ (fun _ _ e => (unique e).2)).trans (hs c)
        simp [card,pow_succ,Nat.mul_comm]
      intro c _ d _ ne
      apply disjoint_left.mpr
      intro w h k
      obtain ⟨t,_,rfl⟩ := mem_image.mp h
      obtain ⟨u,_,eq⟩ := mem_image.mp k
      exact ne (unique eq.symm).1
    intro r h
    obtain ⟨c,_,hc⟩ := mem_biUnion.mp h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hc
    obtain ⟨lt,good⟩ := mem c t ht
    refine ⟨by unfold g;rw [pow_succ];omega,?_⟩
    intro k
    let m := t+512^j*k
    let z := x+2*a*((f c).val+512*m)
    obtain ⟨first,up,eq⟩ := all c m
    have e : walk 8 z=walk 8 (y c)+2*(6561*a)*m := eq
    have last := good k
    dsimp only at last ⊢
    rw [show x+2*a*(g c t+512^(j+1)*k)=z by unfold z m g;ring,Nat.mul_succ]
    change Seg U (8*j) (walk 8 (y c)+2*(6561*a)*m) ∧
      12^j*(walk 8 (y c)+2*(6561*a)*m)≤walk (8*j) (walk 8 (y c)+2*(6561*a)*m) at last
    rw [← e] at last
    refine ⟨concat first last.1,?_⟩
    rw [BandMass.append,pow_succ,Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ up).trans last.2

theorem enter {B n : Nat} (l : B≤n) (o : n%8=7) :
    Seg (B+B/4) 2 n ∧ 4*(B+B/4)<3*walk 2 n ∧ 2*B≤walk 2 n ∧
    walk 2 n%2=1 ∧ ∀ k, walk 2 (n+8*k)=walk 2 n+18*k := by
  have p (x : Nat) (e : x%8=7) : Short x ((3*x+1)/2) ∧
      Short ((3*x+1)/2) ((9*x+5)/4) := by unfold Short;omega
  have eq (x : Nat) (e : x%8=7) : walk 2 x=(9*x+5)/4 := by
    rw [show 2=1+1 by decide,BandMass.append]
    change nextRank (nextRank x)=_
    rw [forward (p x e).1,forward (p x e).2]
  rw [eq n o]
  refine ⟨?_,by omega,by omega,by omega,fun k => by rw [eq _ (by omega)];omega⟩
  intro i h
  interval_cases i
  · change Short n (nextRank n) ∧ _<nextRank n
    rw [forward (p n o).1]
    exact ⟨(p n o).1,by omega⟩
  change Short (nextRank n) (walk 2 n) ∧ _<walk 2 n
  rw [eq n o,forward (p n o).1]
  exact ⟨(p n o).2,by omega⟩

theorem family {B n : Nat} (l : B≤n) (o : n%8=7) (j : Nat) :
    ∃ S : Finset Nat, S.card=8^j ∧ ∀ t∈S, t<512^j ∧
      ∀ k H : Nat, H<12^j*(2*B) → Rises (B+B/4) H (n+8*(t+512^j*k)) := by
  obtain ⟨_,low,_,odd,shift⟩ := enter l o
  obtain ⟨S,card,all⟩ := many odd (show Odd 9 by decide) low j
  refine ⟨S,card,fun t ht => ⟨(all t ht).1,?_⟩⟩
  intro k H high
  let m := t+512^j*k
  obtain ⟨b,_,up,_⟩ := enter (show B≤n+8*m by omega) (by omega)
  have a := (all t ht).2 k
  change Seg (B+B/4) (8*j) (walk 2 n+18*m) ∧
    12^j*(walk 2 n+18*m)≤walk (8*j) (walk 2 n+18*m) at a
  rw [← shift] at a
  refine ⟨8*j+2,?_,concat b a.1⟩
  rw [BandMass.append]
  exact high.trans_le ((Nat.mul_le_mul_left _ up).trans a.2)

open ThinBand
/-- Count only complete periods inside the band. At most one selected start can survive exclusion. -/
theorem counted {P B H j K : Nat} {v : OddPeakState H} {E : Finset Nat}
    (conn : OnePiece P B v E) (pp : 0<P) (small : H<12^j*(2*B))
    (room : 32*P*512^j*K≤B) : 8^j*K≤E.card+1 := by
  let n := 8*(B/8)+7
  have l : B≤n := by unfold n;omega
  have o : n%8=7 := by unfold n;omega
  obtain ⟨S,card,all⟩ := family l o j
  let g := fun (r : Nat × Nat) => n+8*(r.1+512^j*r.2)
  let T := S ×ˢ range K
  have inj : Set.InjOn g ↑T := by
    intro r hr s hs e
    have a := (all _ (mem_product.mp hr).1).1
    have b := (all _ (mem_product.mp hs).1).1
    unfold g at e
    have u : r.1+512^j*r.2=s.1+512^j*s.2 := by omega
    have w : r.2=s.2 := by
      rcases lt_trichotomy r.2 s.2 with h|h|h
      · have := Nat.mul_le_mul_left (512^j) h
        rw [Nat.mul_succ] at this;omega
      · exact h
      have := Nat.mul_le_mul_left (512^j) h
      rw [Nat.mul_succ] at this;omega
    rw [w] at u
    exact Prod.ext (by omega) w
  let A := T.image g
  have spec (x : Nat) (h : x∈A) : Near P B x ∧ x≤B+B/4 ∧ x%2=1 ∧ Rises (B+B/4) H x := by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    obtain ⟨t,k⟩ := mem_product.mp hr
    have lt := (all _ t).1
    have q := Nat.mul_le_mul_left (512^j) (show r.2+1≤K from mem_range.mp k)
    rw [Nat.mul_succ] at q
    have upper : g r≤B+8*(512^j*K) := by unfold g n;omega
    have b : 4*P*(8*(512^j*K))≤B := by convert room using 1;ring
    have d := Nat.le_mul_of_pos_left (8*(512^j*K)) pp
    have e := Nat.mul_le_mul_left P upper
    rw [Nat.mul_add P B] at e
    rw [Nat.mul_assoc 4] at b
    exact ⟨⟨by unfold g;omega,by rw [Nat.add_mul,one_mul];omega⟩,by omega,
      by unfold g;omega,(all _ t).2 _ _ small⟩
  have same (x y : Nat) (hx : x∈A) (hy : y∈A) (ex : x∉E) (ey : y∉E) : x=y := by
    obtain ⟨nx,lx,ox,rx⟩ := spec x hx
    obtain ⟨ny,ly,oy,ry⟩ := spec y hy
    obtain ⟨u,rfl,a⟩ := conn x nx (by rwa [oddAnchor_odd ox])
    obtain ⟨w,rfl,b⟩ := conn y ny (by rwa [oddAnchor_odd oy])
    let z : OddPeakState H := ⟨u,ox⟩
    let t : OddPeakState H := ⟨w,oy⟩
    have link : Relation.EqvGen RankEdge z t := by
      rw [← core_of_odd z,← core_of_odd t]
      exact .trans _ _ _ a (.symm _ _ b)
    exact distinct lx ly rx ry link
  have size : A.card=8^j*K := by
    unfold A
    rw [card_image_of_injOn inj];unfold T;rw [card_product,card,card_range]
  rw [← size]
  by_cases h : A⊆E
  · exact (card_le_card h).trans (by omega)
  obtain ⟨x,hx,ex⟩ := Set.not_subset.mp h
  apply le_trans _ (card_insert_le x E)
  apply card_le_card
  intro y hy
  by_cases ey : y∈E
  · exact mem_insert_of_mem ey
  exact mem_insert.mpr (.inl (same y x hy hx ey ex))

theorem growth {P B H j : Nat} {v : OddPeakState H} {E : Finset Nat}
    (conn : OnePiece P B v E) (pp : 0<P) (few : E.card^2≤B)
    (large : (128*P*64^j)^2≤B) : 12^j*(2*B)≤H := by
  by_contra! small
  let K := (E.card+1)/8^j+1
  have a := Nat.mod_add_div (E.card+1) (8^j)
  have b := Nat.mod_lt (E.card+1) (show 0<8^j by positivity)
  have bound : E.card+1<8^j*K ∧ 8^j*K≤E.card+1+8^j := by
    unfold K
    rw [Nat.mul_succ];omega
  apply (not_le_of_gt bound.1)
  apply counted conn pp small
  let L := 32*P*64^j
  have lp : 0<L := by unfold L;positivity
  have c : 8^j≤L := (Nat.pow_le_pow_left (by decide : 8≤64) j).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  have sq : (4*L)^2≤B := by unfold L;convert large using 1;ring
  have v : 32*P*512^j*K=L*(8^j*K) := by
    rw [show (512:Nat)^j=64^j*8^j by rw [← mul_pow];rfl]
    unfold L;ring
  rw [v]
  apply le_trans (Nat.mul_le_mul_left _ bound.2)
  rcases le_total E.card (4*L) with h|h
  · nlinarith [Nat.mul_le_mul_left L c,Nat.mul_le_mul_left L h]
  nlinarith [Nat.mul_le_mul_left L c,Nat.mul_le_mul_left L h,Nat.mul_le_mul_left E.card h]

/-- A necessary height, without the auxiliary scale parameter. -/
theorem power {P B H : Nat} {v : OddPeakState H} {E : Finset Nat}
    (conn : OnePiece P B v E) (pp : 0<P) (few : E.card^2≤B)
    (large : (128*P)^2≤B) : B^35 < (8192*P)^16*H^27 := by
  have ex : ∃ i : Nat, B<(128*P*64^i)^2 := by
    have gt := Nat.lt_two_pow_self (n:=B)
    have le := Nat.pow_le_pow_left (by decide : 2≤64) B
    exact ⟨B,gt.trans_le (le.trans ((Nat.le_mul_of_pos_left _ (show 0<128*P by positivity)).trans
      (Nat.le_self_pow (by decide) _)))⟩
  let i := Nat.find ex
  have hit : B<(128*P*64^i)^2 := Nat.find_spec ex
  have ip : 0 < i := by
    by_contra! h
    rw [show i=0 by omega,pow_zero,mul_one] at hit
    omega
  let j := i-1
  have lo : (128*P*64^j)^2≤B := not_lt.mp (Nat.find_min ex (show j < i by unfold j;omega))
  have hb := growth conn pp few lo
  have small : 12^j*B≤H := (Nat.mul_le_mul_left _ (show B≤2*B by omega)).trans hb
  have q : (64^j)^16≤(12^j)^27 := by
    rw [← pow_mul,← pow_mul,Nat.mul_comm j 16,Nat.mul_comm j 27,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have upper : B<(8192*P*64^j)^2 := by
    rw [show i=j+1 by unfold j;omega,pow_succ (64:Nat) j] at hit
    convert hit using 1;ring
  have bp : 0<B := lt_of_lt_of_le (by positivity) large
  calc
    _ = B^8*B^27 := by rw [← pow_add]
    _ < ((8192*P*64^j)^2)^8*B^27 := Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_left upper (by decide)) (by positivity)
    _ = (8192*P)^16*((64^j)^16*B^27) := by rw [← pow_mul,mul_pow (8192*P),Nat.mul_assoc]
    _ ≤ (8192*P)^16*((12^j)^27*B^27) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ q)
    _ ≤ _ := by rw [← mul_pow];exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small _)
end TwoLengths

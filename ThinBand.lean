import RankDistance
import ClockCoverage
/-! Short multiplicative intervals intersect every fixed common-future
component in many different odd representatives. A cofinal family of
almost connected bands would suffice for global convergence.
The existence of those bands is not assumed in the counting argument. -/
namespace ThinBand
open CollatzIterate CollatzBridgeNoMeet

theorem halve (e z : Nat) : citer e (2^e*z)=z := by
  induction e with
  | zero => simp [citer]
  | succ e ih =>
    rw [pow_succ',Nat.mul_assoc,citer,citer_comm,collatz_even (by omega),
      show 2*(2^e*z)/2=2^e*z by omega,ih]

open JosephusPeakBridge MeetingBarrier
/-- Upper bounds for the four inverse exponents, sorted by size. -/
def weight (c : Fin 4) : Nat := ![5,7,11,13] c
def expo (r : Nat) (c : Fin 4) : Nat :=
  if r=1 then ![2,4,8,10] c else
  if r=2 then ![3,7,9,13] c else
  if r=4 then ![2,6,8,12] c else
  if r=5 then ![3,5,9,11] c else
  if r=7 then ![4,6,10,12] c else ![5,7,11,13] c

def child (n : Nat) (c : Fin 4) := (2^expo (n%9) c*n-1)/3

theorem choices : ∀ r : Fin 9, r.val%3≠0 → ∀ c : Fin 4,
    2≤expo r c ∧ expo r c≤weight c ∧
      (2^expo r c*r.val)%9 ∈ ([4,7] : List Nat) := by decide +kernel
theorem sep : ∀ r : Fin 9, Function.Injective (expo r.val) := by
  have h : ∀ r : Fin 9, ∀ c d : Fin 4, expo r c=expo r d → c=d := by decide +kernel
  exact fun r c d => h r c d

def Child (n w : Nat) (c : Fin 4) := w%3≠0 ∧ w%2=1 ∧ ∃ e≤weight c, 4≤2^e ∧ 3*w+1=2^e*n

theorem children {n : Nat} (h : n%3≠0) :
    Function.Injective (child n) ∧ ∀ c, Child n (child n c) c := by
  have p : 0<n := by omega
  have all (c : Fin 4) : Child n (child n c) c ∧
      3*child n c+1=2^expo (n%9) c*n := by
    obtain ⟨l,u,e⟩ := choices ⟨n%9,by omega⟩ (by simp;omega) c
    change expo (n%9) c≤weight c at u
    change (2^expo (n%9) c*(n%9))%9 ∈ ([4,7] : List Nat) at e
    rw [Nat.mul_mod_mod] at e
    simp at e
    have low : 4≤2^expo (n%9) c := Nat.pow_le_pow_right (by decide : 0<2) l
    have even : 2∣2^expo (n%9) c*n := dvd_mul_of_dvd_left (dvd_pow_self _ (by change 2≤expo (n%9) c at l;omega)) _
    unfold child
    exact ⟨⟨by omega,by omega,_,u,low,by omega⟩,by omega⟩
  refine ⟨?_,fun c => (all c).1⟩
  intro i j eq
  have e := (all i).2
  rw [eq,(all j).2] at e
  have same := Nat.eq_of_mul_eq_mul_right p e
  apply (sep ⟨n%9,by omega⟩)
  exact (Nat.pow_right_injective (by decide : 2≤2)) same.symm

theorem anchor_mul (e n : Nat) (p : 0<n) : oddAnchor (2^e*n)=oddAnchor n := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ',Nat.mul_assoc,oddAnchor_double (by positivity),ih]

theorem child_parent {n w : Nat} (p : 0<n) {c : Fin 4} (h : Child n w c) :
    nextRank w=oddAnchor n := by
  obtain ⟨_,o,e,_,_,eq⟩ := h
  have l : 2*rankSeat (w/2)=2^e*n := by unfold rankSeat JosephusW.jnext;omega
  rw [nextRank,← oddAnchor_double (by omega),l,anchor_mul _ _ p]

def Leaf (n b w cost : Nat) := w%3≠0 ∧ (∃ t,citer t w=n) ∧
    ∃ e≤cost, 3^b*w≤2^e*n ∧ 2^e*(n-1)+3^b≤3^b*w

/-- Distinct paths at a common depth have distinct odd representatives.
Complementing every digit pairs paths of total weight exactly 18b. -/
theorem leaves (b : Nat) {n : Nat} (h : n%3≠0) :
    ∃ (f cost : Fin (4^b) → Nat) (flip : Fin (4^b) ≃ Fin (4^b)),
      Function.Injective (fun i => oddAnchor (f i)) ∧
      ∀ i, cost i+cost (flip i)=18*b ∧ Leaf n b (f i) (cost i) := by
  induction b with
  | zero =>
    exact ⟨fun _ => n,fun _ => 0,Equiv.refl _,fun i j _ => by apply Fin.ext;omega,
      fun _ => ⟨rfl,h,⟨0,rfl⟩,0,by omega,by simp,by simp;omega⟩⟩
  | succ b ih =>
    obtain ⟨f,cost,flip,inj,ok⟩ := ih
    let g (i : Fin (4^b)) := child (f i)
    have gi (i : Fin (4^b)) : Function.Injective (g i) := (children (ok i).2.1).1
    have gc (i : Fin (4^b)) (a : Fin 4) : Child (f i) (g i a) a := (children (ok i).2.1).2 a
    let F : Fin (4^b) × Fin 4 → Nat := fun z => g z.1 z.2
    have fp (i : Fin (4^b)) : 0<f i := by have := (ok i).2.1;omega
    have uni : Function.Injective (fun z => oddAnchor (F z)) := by
      rintro ⟨i,a⟩ ⟨j,c⟩ eq
      change oddAnchor (g i a)=oddAnchor (g j c) at eq
      rw [oddAnchor_odd (gc i a).2.1,oddAnchor_odd (gc j c).2.1] at eq
      have same := congrArg nextRank eq
      rw [child_parent (fp i) (gc i a),child_parent (fp j) (gc j c)] at same
      obtain rfl := inj same
      obtain rfl := gi i eq
      rfl
    let iso : Fin (4^(b+1)) ≃ Fin (4^b) × Fin 4 :=
      Fintype.equivOfCardEq (by simp [pow_succ])
    let rev : Fin 4 ≃ Fin 4 := ⟨fun i => ⟨3-i.val,by omega⟩,fun i => ⟨3-i.val,by omega⟩,
      fun i => by apply Fin.ext;simp;omega,fun i => by apply Fin.ext;simp;omega⟩
    let fee (z : Fin (4^b) × Fin 4) := cost z.1 + weight z.2
    refine ⟨F ∘ iso,fee ∘ iso,iso.trans ((Equiv.prodCongr flip rev).trans iso.symm),uni.comp iso.injective,?_⟩
    intro u
    let i := (iso u).1
    let c := (iso u).2
    have fee_c : weight c+weight (rev c)=18 := by
      have e : ∀ a : Fin 4, weight a+weight ⟨3-a.val,by omega⟩=18 := by decide +kernel
      exact e c
    constructor
    · simp only [Function.comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply]
      change cost i+weight c+(cost (flip i)+weight (rev c))=_
      have := (ok i).1
      omega
    change Leaf n (b+1) (g i c) (cost i+weight c)
    obtain ⟨_,⟨t,hit⟩,e,l,hi,lo⟩ := (ok i).2
    obtain ⟨v,o,j,lj,p,eq⟩ := gc i c
    have go : citer (j+1) (g i c)=f i := by
      rw [citer,citer_comm,collatz_odd o,eq,halve]
    refine ⟨v,⟨t+(j+1),by rw [CollatzBridgeSuff.cadd,go,hit]⟩,j+e,by omega,?_,?_⟩

    · rw [pow_succ,pow_add,Nat.mul_assoc,Nat.mul_assoc]
      calc
        _ ≤ 3^b*(3*(g i c)+1) := by gcongr;omega
        _ = 2^j*(3^b*f i) := by rw [eq];ring
        _ ≤ _ := Nat.mul_le_mul_left _ hi
    rw [pow_succ,pow_add,Nat.mul_assoc,Nat.mul_assoc]
    have z := Nat.mul_le_mul_left (2^j) lo
    rw [Nat.mul_add,Nat.mul_left_comm (2^j) (3^b),← eq,Nat.mul_add,Nat.mul_one] at z
    have := Nat.mul_le_mul_right (3^b) p
    omega

open Finset
/-- At least half the paths cost at most the mean weight. -/
theorem half (b : Nat) {n : Nat} (h : n%3≠0) :
    ∃ f : Fin (4^b) → Nat, Function.Injective (fun i => oddAnchor (f i)) ∧
      ∀ i, Leaf n (b+1) (f i) (9*(b+1)) := by
  obtain ⟨f,cost,flip,inj,ok⟩ := leaves (b+1) h
  let good := univ.filter (fun i => cost i≤9*(b+1))
  have cover : univ ⊆ good ∪ good.image flip.symm := by
    intro i _
    by_cases l : cost i≤9*(b+1)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,l⟩)
    apply mem_union_right
    exact mem_image.mpr ⟨flip i,mem_filter.mpr ⟨mem_univ _,by have := (ok i).1;omega⟩,flip.symm_apply_apply _⟩
  have bound := (card_le_card cover).trans (card_union_le _ _)
  rw [card_image_of_injective _ flip.symm.injective,card_univ,Fintype.card_fin] at bound
  have size : 4^b*4≤good.card+good.card := (pow_succ 4 b) ▸ bound
  let emb : Fin (4^b) ↪ ↥good := (Fin.castLEEmb (by omega : 4^b≤good.card)).trans (good.equivFin.symm.toEmbedding)
  refine ⟨fun i => f (emb i),?_,?_⟩
  · intro i j eq
    apply emb.injective
    exact Subtype.ext (inj eq)
  intro i
  obtain ⟨nz,hit,e,le,rel⟩ := (ok (emb i)).2
  exact ⟨nz,hit,e,le.trans (mem_filter.mp (emb i).property).2,rel⟩
theorem scale {M B : Nat} (p : 0<M) (le : M≤B) :
    ∃ t, 2^t*M≤B ∧ B<2^(t+1)*M := by
  have ex : ∃ t : Nat, B<2^t*M :=
    ⟨B+1,lt_of_lt_of_le (by have := Nat.lt_two_pow_self (n:=B+1);omega)
      (Nat.le_mul_of_pos_right _ p)⟩
  have up := Nat.find_spec ex
  have pos : 0<Nat.find ex := by
    by_contra! h
    rw [show Nat.find ex=0 by omega,pow_zero,one_mul] at up
    omega
  refine ⟨Nat.find ex-1,?_,by rwa [Nat.sub_add_cancel pos]⟩
  exact le_of_not_gt (Nat.find_min ex (by omega))

theorem cross {a b T n B : Nat} (grow : 3^b<2^a)
    (low : 2^T*n≤B) (high : B<2^(T+1)*n) :
    ∃ k≤3^b, B*3^(b*k)≤2^(T+a*k)*n ∧
      2^(T+a*k)*n*3^b≤B*3^(b*k)*2^a := by
  let L := 3^b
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
  have twice : 2*L^L≤(2^a)^L := by
    apply Nat.le_of_mul_le_mul_left _ (by unfold L;positivity : 0<L)
    exact le_trans (by apply le_of_eq;ring) (boost L)
  let P (i : Nat) := B*3^(b*i)≤2^(T+a*i)*n
  have final : P L := by
    unfold P
    rw [pow_mul,pow_add,pow_mul]
    rw [pow_succ] at high
    exact le_trans (Nat.mul_le_mul_right _ high.le)
      (by change 2^T*2*n*L^L≤_;nlinarith [Nat.mul_le_mul_left (2^T*n) twice])
  have ex : ∃ k, P k := ⟨L,final⟩
  let k := Nat.find ex
  refine ⟨k,Nat.find_min' ex final,Nat.find_spec ex,?_⟩
  by_cases z : k=0
  · rw [z];simp
    exact Nat.mul_le_mul low grow.le
  have prev : ¬P (k-1) := Nat.find_min ex (show k-1<k by omega)
  unfold P at prev
  have e : k=k-1+1 := by omega
  conv_lhs => rw [e,Nat.mul_add,Nat.mul_one,← Nat.add_assoc,pow_add]
  conv_rhs => rw [e,Nat.mul_add,Nat.mul_one,pow_add]
  nlinarith [Nat.mul_le_mul_right (2^a*3^b) (le_of_not_ge prev)]
theorem reverse {P a b : Nat} (h : 2^a<3^b)
    (close : P*3^b<(P+1)*2^a) : ∃ i j : Nat, 3^j<2^i ∧ P*2^i<(P+1)*3^j := by
  have boost (t : Nat) : (2^a+t)*(2^a)^t≤2^a*(3^b)^t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ,pow_succ,← Nat.mul_assoc (2^a) ((3^b)^t)]
      apply le_trans _ (Nat.mul_le_mul_right (3^b) ih)
      calc
        _ = ((2^a+t+1)*2^a)*(2^a)^t := by ring
        _ ≤ ((2^a+t)*3^b)*(2^a)^t := by
          apply Nat.mul_le_mul_right
          nlinarith [Nat.mul_le_mul_left (2^a+t) h]
        _ = _ := by ring
  have ex : ∃ t, 2*(2^a)^t≤(3^b)^t := by
    refine ⟨2^a,?_⟩
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^a)
    exact le_trans (by apply le_of_eq;ring) (boost _)
  let t := Nat.find ex
  have hi : 2*(2^a)^t≤(3^b)^t := Nat.find_spec ex
  have pos : t≠0 := by intro e;rw [e] at hi;norm_num at hi
  let s := t-1
  have low : (3^b)^s<2*(2^a)^s := lt_of_not_ge (Nat.find_min ex (show s<t by unfold s;omega))
  rw [show t=s+1 by unfold s;omega,pow_succ,pow_succ] at hi
  refine ⟨1+a*s,b*s,?_,?_⟩
  · rw [pow_add,pow_mul,pow_mul,pow_one];exact low
  rw [pow_add,pow_mul,pow_mul,pow_one]
  apply Nat.lt_of_mul_lt_mul_right (a:=2^a)
  nlinarith [Nat.mul_le_mul_left P hi,Nat.mul_lt_mul_of_pos_left close (by positivity : 0<(3^b)^s)]

/-- One-sided approximation by powers, using integer pigeonholes. -/
theorem ratio (P : Nat) : ∃ a b : Nat, 3^b<2^a ∧ P*2^a<(P+1)*3^b := by
  have powers (j : Nat) := scale (show 0<1 by decide) (show 1≤3^j by exact Nat.one_le_pow _ _ (by decide))
  choose e low high using powers
  let code (j : Nat) := P*3^j/2^(e j)
  have cap (j : Nat) : code j<2*P+1 := by
    unfold code
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have g := high j
    rw [Nat.mul_one,pow_succ] at g
    nlinarith [Nat.mul_le_mul_left P g.le,show 0<2^e j by positivity]
  let f : Fin (2*P+2) → Fin (2*P+1) := fun j => ⟨code j,cap j⟩
  have non : ¬Function.Injective f := by
    intro inj
    have := Fintype.card_le_of_injective f inj
    simp at this
  unfold Function.Injective at non
  push Not at non
  obtain ⟨i,j,eq,ne⟩ := non
  obtain ⟨x,y,lt,same⟩ : ∃ x y : Nat, x<y ∧ code x=code y := by
    have val : code i=code j := congrArg Fin.val eq
    rcases lt_or_gt_of_ne ne with t|t
    · exact ⟨_,_,t,val⟩
    exact ⟨_,_,t,val.symm⟩
  have ord : e x≤e y := by
    by_contra! bad
    have q := Nat.pow_le_pow_right (by decide : 0<2) (show e y+1≤e x by omega)
    have z := Nat.pow_le_pow_right (by decide : 0<3) lt.le
    have r := high y
    have l := low x
    omega
  have side (i j : Nat) (equal : code i=code j) :
      P*3^i*2^e j < (P+1)*3^j*2^e i := by
    have h : P*3^i < (code i+1)*2^e i := (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
    have l : code j*2^e j≤P*3^j := Nat.div_mul_le_self _ _
    have b := low j
    rw [Nat.mul_one] at b
    rw [equal] at h
    have r : (code j+1)*2^e j≤(P+1)*3^j := by nlinarith
    nlinarith [Nat.mul_le_mul_right (2^e i) r,Nat.mul_lt_mul_of_pos_right h (by positivity : 0<2^e j)]
  let a := e y-e x
  let b := y-x
  have ee : 2^e y=2^a*2^e x := by rw [← pow_add];unfold a;rw [Nat.sub_add_cancel ord]
  have bb : 3^y=3^b*3^x := by rw [← pow_add];unfold b;rw [Nat.sub_add_cancel lt.le]
  rcases lt_trichotomy (3^b) (2^a) with l|l|l
  · refine ⟨a,b,l,?_⟩
    have u := side x y same
    rw [ee,bb] at u
    apply Nat.lt_of_mul_lt_mul_right (a:=3^x*2^e x)
    nlinarith
  · have := (two_pow_ne_three_pow l.symm).2
    unfold b at this;omega
  apply reverse l
  have u := side y x same.symm
  rw [ee,bb] at u
  apply Nat.lt_of_mul_lt_mul_right (a:=3^x*2^e x)
  nlinarith
theorem branch_band {n B a b P Q r : Nat} (h : n%3≠0) (big : 1<n) (grow : 3^b<2^a)
    (space : P*2^a*n≤Q*3^b*(n-1)) (room : 2^(9*(r+1+b*3^b))*(n-1)≤B*3^(r+1)) :
    ∃ f : Fin (4^r) → Nat, Function.Injective (fun i => oddAnchor (f i)) ∧
      ∀ i, B≤f i ∧ P*f i≤Q*B ∧ ∃ t, citer t (f i)=n := by
  obtain ⟨T,l,u⟩ := scale (show 0<n-1 by omega) ((Nat.le_mul_of_pos_left _ (by positivity)).trans room)
  have tmin : 9*(r+1+b*3^b)≤T := by
    by_contra! bad
    have e := Nat.pow_le_pow_right (by decide : 0<2) bad
    exact (not_le_of_gt u) ((Nat.mul_le_mul_right _ e).trans room)
  obtain ⟨k,kl,below,above⟩ := cross grow l u
  rw [Nat.mul_assoc B,← pow_add] at below
  rw [Nat.mul_assoc B,← pow_add] at above
  rw [show r+1+b*k=r+b*k+1 by omega] at below above
  let d := r+b*k
  obtain ⟨f,inj,ok⟩ := half d h
  have pick (i : Fin (4^d)) : ∃ y, oddAnchor y=oddAnchor (f i) ∧ B≤y ∧ P*y≤Q*B ∧ ∃ t,citer t y=n := by
    obtain ⟨pos,⟨t,eq⟩,e,eb,top,bot⟩ := ok i
    have le : e≤T+a*k := by have := Nat.mul_le_mul_left b kl;unfold d at eb;omega
    let j := T+a*k-e
    have pow : 2^(T+a*k)=2^j*2^e := by rw [← pow_add];unfold j;rw [Nat.sub_add_cancel le]
    refine ⟨2^j*f i,anchor_mul _ _ (by omega),?_,?_,t+j,by rw [CollatzBridgeSuff.cadd,halve,eq]⟩
    · apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<3^(d+1))
      apply le_trans below
      rw [pow]
      calc
        _ = 2^j*(2^e*(n-1)) := by ring
        _ ≤ 2^j*(3^(d+1)*f i) := Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans bot)
        _ = _ := by ring
    have hi : 3^(d+1)*(2^j*f i)≤2^(T+a*k)*n := by
      rw [pow];nlinarith [Nat.mul_le_mul_left (2^j) top]
    apply Nat.le_of_mul_le_mul_right _ (by have : 0<n-1 := (by omega); positivity : 0<3^(d+1)*3^b*(n-1))
    calc
      _ = P*(3^b*(n-1))*(3^(d+1)*(2^j*f i)) := by ring
      _ ≤ P*(3^b*(n-1))*(2^(T+a*k)*n) := Nat.mul_le_mul_left _ hi
      _ = P*n*(2^(T+a*k)*(n-1)*3^b) := by ring
      _ ≤ P*n*(B*3^(d+1)*2^a) := Nat.mul_le_mul_left _ above
      _ = B*3^(d+1)*(P*2^a*n) := by ring
      _ ≤ B*3^(d+1)*(Q*3^b*(n-1)) := Nat.mul_le_mul_left _ space
      _ = _ := by ring
  choose g hg using pick
  let emb := Fin.castLEEmb (Nat.pow_le_pow_right (by decide : 0<4) (show r≤d by unfold d;omega))
  refine ⟨g ∘ emb,?_,fun i => (hg _).2⟩
  intro i j eq
  apply emb.injective
  apply inj
  change oddAnchor (g (emb i))=oddAnchor (g (emb j)) at eq
  rwa [(hg _).1,(hg _).1] at eq
/-- C depends on the prescribed label and relative width only. -/
theorem many_meet (P x : Nat) (p : 0<x) :
    ∃ C>0, ∀ r B : Nat, C*512^r≤B*3^r →
      ∃ f : Fin (4^r) → Nat, Function.Injective (fun i => oddAnchor (f i)) ∧
        ∀ j, B≤f j ∧ P*f j≤(P+1)*B ∧ ∃ t s,citer t (f j)=citer s x := by
  obtain ⟨a,b,grow,small⟩ := ratio P
  obtain ⟨i,ok⟩ := exists_citer_not_mod_three x p
  let d := (P+1)*3^b+2
  let n := 2^d*citer i x
  have np : d<n := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.le_mul_of_pos_right _ (CycleMinimal.citer_pos x p i))
  have hn : n%3≠0 := by
    unfold n
    rw [Nat.mul_mod]
    have := two_pow_mod_three d
    rcases this with e|e <;> rw [e] <;> omega
  have big : (P+1)*3^b+2<n := np
  have space : P*2^a*n≤(P+1)*3^b*(n-1) := by
    rw [Nat.mul_sub,Nat.mul_one]
    have e := Nat.mul_le_mul_right n small
    rw [Nat.succ_mul] at e
    omega
  refine ⟨2^(9*(1+b*3^b))*(n-1),Nat.mul_pos (by positivity) (by omega),?_⟩
  intro r B room
  have h : 2^(9*(r+1+b*3^b))*(n-1)≤B*3^(r+1) := by
    rw [Nat.add_assoc r 1, Nat.mul_add,pow_add,pow_mul]
    rw [Nat.mul_comm (2^(9*(1+b*3^b))*(n-1)),← Nat.mul_assoc] at room
    apply room.trans
    rw [pow_succ,← Nat.mul_assoc];omega
  obtain ⟨f,inj,all⟩ := branch_band hn (by omega) grow space h
  refine ⟨f,inj,?_⟩
  intro j
  obtain ⟨l,u,t,eq⟩ := all j
  exact ⟨l,u,d+t,i,by rw [CollatzBridgeSuff.cadd,eq];exact halve d _⟩

def Few (P r B : Nat) := ∃ E : Finset Nat, E.card<4^r ∧
  ∀ y, B≤y → P*y≤(P+1)*B → oddAnchor y ∉ E → ∃ t,citer t y=1

theorem criterion (P : Nat) :
    (∀ n, 0<n → ∃ t,citer t n=1) ↔ ∀ C>0, ∃ r B, C*512^r≤B*3^r ∧ Few P r B := by
  constructor
  · intro h C cp
    exact ⟨0,C,by simp,∅,by simp,fun y l _ _ => h y (by omega)⟩
  intro supply x p
  obtain ⟨C,cp,all⟩ := many_meet P x p
  obtain ⟨r,B,room,E,size,conv⟩ := supply C cp
  obtain ⟨f,inj,meet⟩ := all r B room
  have ex : ∃ i, oddAnchor (f i) ∉ E := by
    by_contra! h
    have sub : Finset.univ.image (fun i => oddAnchor (f i)) ⊆ E := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      exact h i
    have card := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at card
    omega
  obtain ⟨i,miss⟩ := ex
  obtain ⟨lo,hi,t,s,eq⟩ := meet i
  exact reaches_one_of_common_iterate x (f i) s t eq.symm (conv _ lo hi miss)
open InverseClockChecker Finset

def Near (P B y : Nat) := B≤y ∧ P*y≤(P+1)*B

def Cluster (P r B : Nat) :=
  ∃ (H : Nat) (v : OddPeakState H) (E : Finset Nat), E.card≤4^r ∧
    ∀ y, Near P B y → oddAnchor y ∉ E →
      ∃ u : PeakState H, u.val=y ∧ Relation.EqvGen RankEdge (core u) v

theorem depth_margin {C r B : Nat} (large : 512*(512*C)≤r) (high : 171^r≤B) :
    C*512^(r+1)≤B*3^(r+1) := by
  have h (i : Nat) : (512+i)*512^i ≤ 512*513^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,pow_succ]
      nlinarith [Nat.mul_le_mul_right (512^i) (Nat.zero_le i)]
  have e : 512*C*512^r ≤ 513^r := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<512)
    rw [← Nat.mul_assoc]
    exact le_trans (Nat.mul_le_mul_right _ (by omega)) (h r)
  rw [pow_succ,pow_succ]
  have g : 513^r≤B*3^r := by
    rw [show 513=171*3 by decide,mul_pow]
    exact Nat.mul_le_mul_right _ high
  exact le_trans (by apply le_of_eq;ring) (le_trans (e.trans g) (by rw [← Nat.mul_assoc];omega))

theorem representative (P x : Nat) (p : 0<x) :
    ∃ R, ∀ r≥R, ∀ B≥171^r, ∀ E : Finset Nat, E.card≤4^r →
      ∃ y, Near P B y ∧ oddAnchor y ∉ E ∧ ∃ t s,citer t y=citer s x := by
  obtain ⟨C,cp,ok⟩ := many_meet P x p
  refine ⟨512*(512*C),?_⟩
  intro r l B h E cap
  obtain ⟨f,inj,meet⟩ := ok (r+1) B (depth_margin l h)
  have ex : ∃ i, oddAnchor (f i) ∉ E := by
    by_contra! all
    have sub : univ.image (fun i => oddAnchor (f i)) ⊆ E := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact all i
    have card := card_le_card sub
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at card
    have hp := pow_succ 4 r
    have : 0<4^r := by positivity
    omega
  obtain ⟨i,e⟩ := ex
  exact ⟨f i,⟨(meet i).1,(meet i).2.1⟩,e,(meet i).2.2⟩

theorem cluster_iff (P : Nat) (pp : 0<P) :
    (∀ n, 0<n → ∃ t,citer t n=1) ↔
      ∀ R, ∃ r≥R, ∃ B≥171^r, Cluster P r B := by
  constructor
  · intro all R
    let B := 171^R
    let N := (P+1)*B
    have bp : 0<B := by unfold B;positivity
    have bounded (x : Nat) : ∃ m, 0<x → ∃ t,citer t x=1 ∧ ∀ j≤t,citer j x≤m := by
      by_cases pos : 0<x
      · obtain ⟨t,e⟩ := all x pos
        exact ⟨(range (t+1)).sup (fun j => citer j x),fun _ => ⟨t,e,fun j l =>
          le_sup (f:=fun j => citer j x) (mem_range.mpr (by omega))⟩⟩
      exact ⟨0,fun h => (pos h).elim⟩
    choose f hf using bounded
    let H := (range (N+1)).sup f + 1
    let one : PeakState H := ⟨1,by decide,by unfold H;omega⟩
    refine ⟨R,le_rfl,B,le_rfl,H,core one,∅,by simp,?_⟩
    rintro y ⟨l,h⟩ _
    have yp : 0<y := by omega
    have yn : y≤N := le_trans (Nat.le_mul_of_pos_left _ pp) h
    have fy : f y≤H := (le_sup (f:=f) (mem_range.mpr (by omega : y<N+1))).trans (Nat.le_succ _)
    obtain ⟨t,e,bd⟩ := hf y yp
    let u : PeakState H := ⟨y,yp,(bd 0 (by omega)).trans fy⟩
    refine ⟨u,rfl,(peak_component_iff_josephus_rank u one).mp ?_⟩
    apply (peak_component_iff_common_iterate u one).mpr
    refine ⟨t,0,e,fun j le => ⟨CycleMinimal.citer_pos y yp j,(bd j le).trans fy⟩,?_⟩
    intro j l
    rw [show j=0 by omega,citer]
    exact one.property
  intro h x p
  obtain ⟨R,rx⟩ := representative P x p
  obtain ⟨S,unit⟩ := representative P 1 (by decide)
  obtain ⟨r,le,B,high,H,v,E,cap,conn⟩ := h (R+S)
  obtain ⟨y,byx,ny,t,s,ey⟩ := rx r (by omega) B high E cap
  obtain ⟨z,bz,nz,u,w,ez⟩ := unit r (by omega) B high E cap
  obtain ⟨a,ax,ha⟩ := conn y byx ny
  obtain ⟨b,bx,hb⟩ := conn z bz nz
  have path := (peak_component_iff_josephus_rank a b).mpr
    (.trans _ _ _ ha (.symm _ _ hb))
  obtain ⟨i,j,meet,_⟩ := (peak_component_iff_common_iterate _ _).mp path
  rw [ax,bx] at meet
  exact reaches_one_of_common_iterate x y s t ey.symm
    (reaches_one_of_common_iterate y z i j meet
    (reaches_one_of_common_iterate z 1 u w ez ⟨0,rfl⟩))

theorem choose_depth (R B : Nat) (high : 256^(R+16)≤B) :
    ∃ r≥R, 171^r≤B ∧ B≤(4^r)^4 := by
  have ex : ∃ r : Nat, B≤256^r :=
    ⟨B,le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left (by decide) _)⟩
  let r := Nat.find ex
  have up : B≤256^r := Nat.find_spec ex
  have low : R+16≤r := by
    by_contra! bad
    exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1<256) bad)) (high.trans up)
  have cmp (j : Nat) : 171^(j+16)≤256^(j+15) := by
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) j) (by decide +kernel)
  refine ⟨r,by omega,?_,?_⟩
  · have prev : ¬B≤256^(r-1) := Nat.find_min ex (show r-1<r by omega)
    have h := cmp (r-16)
    rw [show r-16+16=r by omega,show r-16+15=r-1 by omega] at h
    omega
  rw [← pow_mul,Nat.mul_comm r 4,pow_mul]
  exact up

def Dominant (P B : Nat) :=
  ∃ (H : Nat) (v : OddPeakState H) (E : Finset Nat), E.card^4≤B ∧
    ∀ y, Near P B y → oddAnchor y ∉ E →
      ∃ u : PeakState H, u.val=y ∧ Relation.EqvGen RankEdge (core u) v

/-- Neither the component nor the exceptional labels have to be chosen
uniformly. Only the relative width is fixed before choosing the bands. -/
theorem dominant_iff (P : Nat) (pp : 0<P) :
    (∀ n, 0<n → ∃ t,citer t n=1) ↔ ∀ L, ∃ B≥L, Dominant P B := by
  constructor
  · intro all L
    let B := L+1
    let N := (P+1)*B
    have bp : 0<B := by unfold B;omega
    have bounded (x : Nat) : ∃ m, 0<x → ∃ t,citer t x=1 ∧ ∀ j≤t,citer j x≤m := by
      by_cases pos : 0<x
      · obtain ⟨t,e⟩ := all x pos
        exact ⟨(range (t+1)).sup (fun j => citer j x),fun _ => ⟨t,e,fun j l =>
          le_sup (f:=fun j => citer j x) (mem_range.mpr (by omega))⟩⟩
      exact ⟨0,fun h => (pos h).elim⟩
    choose f hf using bounded
    let H := (range (N+1)).sup f + 1
    let one : PeakState H := ⟨1,by decide,by unfold H;omega⟩
    refine ⟨B,Nat.le_succ _,H,core one,∅,by simp,?_⟩
    rintro y ⟨l,h⟩ _
    have yp : 0<y := by omega
    have yn : y≤N := le_trans (Nat.le_mul_of_pos_left _ pp) h
    have fy : f y≤H := (le_sup (f:=f) (mem_range.mpr (by omega : y<N+1))).trans (Nat.le_succ _)
    obtain ⟨t,e,bd⟩ := hf y yp
    let u : PeakState H := ⟨y,yp,(bd 0 (by omega)).trans fy⟩
    refine ⟨u,rfl,(peak_component_iff_josephus_rank u one).mp ?_⟩
    apply (peak_component_iff_common_iterate u one).mpr
    refine ⟨t,0,e,fun j le => ⟨CycleMinimal.citer_pos y yp j,(bd j le).trans fy⟩,?_⟩
    intro j l
    rw [show j=0 by omega,citer]
    exact one.property
  intro h
  apply (cluster_iff P pp).mpr
  intro R
  obtain ⟨B,high,H,v,E,cap,conn⟩ := h (256^(R+16))
  obtain ⟨r,l,lo,up⟩ := choose_depth R B high
  refine ⟨r,l,B,lo,H,v,E,?_,conn⟩
  by_contra! bad
  exact (not_le_of_gt (Nat.pow_lt_pow_left bad (by decide : 4≠0))) (cap.trans up)

end ThinBand

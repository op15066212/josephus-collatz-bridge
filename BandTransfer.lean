import ThinBand

/-! Count distinct odd representatives in a short band. The clock used to
recover a target from a representative is the number of odd departures.
The terminal doublings used to adjust the height do not contribute. -/
namespace ThinBand
open JosephusPeakBridge MeetingBarrier CollatzIterate Finset

/-- Always using the first inverse branch costs at most five halvings. -/
theorem chain {n : Nat} (h : n%3≠0) (d : Nat) :
    ∃ w e, e≤5*d ∧ w%3≠0 ∧ walk d (oddAnchor w)=oddAnchor n ∧
      3^d*w≤2^e*n ∧ 2^e*(n-1)+3^d≤3^d*w := by
  induction d with
  | zero => exact ⟨n,0,by simp,h,rfl,by simp,by simp;omega⟩
  | succ d ih =>
    obtain ⟨w,e,l,u,back,hi,lo⟩ := ih
    let y := child w 0
    have hy : Child w y 0 := (children u).2 _
    obtain ⟨v,o,i,li,p,eq⟩ := hy
    have parent := child_parent (by omega : 0<w) ((children u).2 (0 : Fin 4))
    change nextRank y = oddAnchor w at parent
    change i≤5 at li
    refine ⟨y,i+e,by omega,v,?_,?_,?_⟩
    · rw [oddAnchor_odd o,walk,parent,back]
    · rw [pow_succ,pow_add,Nat.mul_assoc,Nat.mul_assoc]
      calc
        _ ≤ 3^d*(3*y+1) := by gcongr;omega
        _ = 2^i*(3^d*w) := by rw [eq];ring
        _ ≤ _ := Nat.mul_le_mul_left _ hi
    rw [pow_succ,pow_add,Nat.mul_assoc,Nat.mul_assoc]
    have z := Nat.mul_le_mul_left (2^i) lo
    rw [Nat.mul_add,Nat.mul_left_comm (2^i) (3^d),← eq,Nat.mul_add,Nat.mul_one] at z
    have := Nat.mul_le_mul_right (3^d) p
    omega

/-- Choose a positive calibration index, even at exact alignment. -/
theorem cross_limit {a b T n B L : Nat} (grow : 3^b<2^a)
    (twice : 2*(3^b)^L≤(2^a)^L)
    (low : 2^T*n≤B) (high : B<2^(T+1)*n) :
    ∃ k≤L, 0<k ∧ B*3^(b*k)≤2^(T+a*k)*n ∧
      2^(T+a*k)*n*3^b≤B*3^(b*k)*2^a := by
  let P (i : Nat) := B*3^(b*i)≤2^(T+a*i)*n
  have final : P L := by
    unfold P
    rw [pow_mul,pow_add,pow_mul]
    rw [pow_succ] at high
    exact le_trans (Nat.mul_le_mul_right _ high.le)
      (by change 2^T*2*n*(3^b)^L≤_;nlinarith [Nat.mul_le_mul_left (2^T*n) twice])
  have ex : ∃ k, P k := ⟨L,final⟩
  let k := Nat.find ex
  by_cases z : k=0
  · have both : P k := Nat.find_spec ex
    rw [z] at both
    simp [P] at both
    have lp : 1≤L := by
      by_contra! h
      rw [show L=0 by omega] at twice
      norm_num at twice
    refine ⟨1,lp,by decide,?_,?_⟩
    · rw [Nat.mul_one,Nat.mul_one,pow_add]
      exact le_trans (Nat.mul_le_mul both grow.le) (by apply le_of_eq;ring)
    rw [Nat.mul_one,Nat.mul_one,pow_add]
    exact le_trans (by apply le_of_eq;ring) (Nat.mul_le_mul_right (3^b*2^a) low |>.trans (by apply le_of_eq;ring))
  refine ⟨k,Nat.find_min' ex final,by omega,Nat.find_spec ex,?_⟩
  have prev : ¬P (k-1) := Nat.find_min ex (show k-1<k by omega)
  unfold P at prev
  have e : k=k-1+1 := by omega
  conv_lhs => rw [e,Nat.mul_add,Nat.mul_one,← Nat.add_assoc,pow_add]
  conv_rhs => rw [e,Nat.mul_add,Nat.mul_one,pow_add]
  nlinarith [Nat.mul_le_mul_right (2^a*3^b) (le_of_not_ge prev)]

theorem locate {n B P a b L : Nat} (h : n%3≠0) (odd : n%2=1)
    (grow : 3^b<2^a) (twice : 2*(3^b)^L≤(2^a)^L)
    (big : (P+1)*3^b<n) (room : 2^(5*(b*L))*(n-1)≤B)
    (small : P*2^a<(P+1)*3^b) :
    ∃ y k, Near P B y ∧ 0<k ∧ k≤L ∧ walk (b*k) (oddAnchor y)=n := by
  have np : 1<n := lt_of_le_of_lt (Nat.one_le_iff_ne_zero.mpr (by positivity)) big
  have space : P*2^a*n≤(P+1)*3^b*(n-1) := by
    rw [Nat.mul_sub,Nat.mul_one]
    have e := Nat.mul_le_mul_right n small
    rw [Nat.succ_mul] at e
    omega
  obtain ⟨T,l,u⟩ := scale (show 0<n-1 by omega) ((Nat.le_mul_of_pos_left _ (by positivity)).trans room)
  have tmin : 5*(b*L)≤T := by
    by_contra! bad
    have e := Nat.pow_le_pow_right (by decide : 0<2) bad
    exact (not_le_of_gt u) ((Nat.mul_le_mul_right _ e).trans room)
  obtain ⟨k,kl,kp,below,above⟩ := cross_limit grow twice l u
  let d := b*k
  obtain ⟨w,e,eb,nz,back,top,bot⟩ := chain h d
  have le : e≤T+a*k := by have := Nat.mul_le_mul_left b kl;unfold d at eb;omega
  let j := T+a*k-e
  have pow : 2^(T+a*k)=2^j*2^e := by rw [← pow_add];unfold j;rw [Nat.sub_add_cancel le]
  refine ⟨2^j*w,k,⟨?_,?_⟩,kp,kl,?_⟩
  case refine_3 => rw [anchor_mul _ _ (by omega),back,oddAnchor_odd odd]
  · apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<3^d)
    apply le_trans below
    rw [pow]
    calc
      _ = 2^j*(2^e*(n-1)) := by ring
      _ ≤ 2^j*(3^d*w) := Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans bot)
      _ = _ := by ring
  have hi : 3^d*(2^j*w)≤2^(T+a*k)*n := by
    rw [pow];nlinarith [Nat.mul_le_mul_left (2^j) top]
  apply Nat.le_of_mul_le_mul_right _ (by have : 0<n-1 := (by omega); positivity : 0<3^d*3^b*(n-1))
  calc
    _ = P*(3^b*(n-1))*(3^d*(2^j*w)) := by ring
    _ ≤ P*(3^b*(n-1))*(2^(T+a*k)*n) := Nat.mul_le_mul_left _ hi
    _ = P*n*(2^(T+a*k)*(n-1)*3^b) := by ring
    _ ≤ P*n*(B*3^d*2^a) := Nat.mul_le_mul_left _ above
    _ = B*3^d*(P*2^a*n) := by ring
    _ ≤ B*3^d*((P+1)*3^b*(n-1)) := Nat.mul_le_mul_left _ space
    _ = _ := by ring

def Eligible (P B b L n : Nat) :=
  n%3≠0 ∧ n%2=1 ∧ (P+1)*3^b<n ∧ 2^(5*(b*L))*(n-1)≤B

/-- Recover each target from a representative together with one of L indices. -/
theorem count_transfer {P B a b L : Nat} {S E : Finset Nat}
    (grow : 3^b<2^a) (twice : 2*(3^b)^L≤(2^a)^L)
    (small : P*2^a<(P+1)*3^b)
    (ok : ∀ n∈S, Eligible P B b L n)
    (cover : ∀ y, Near P B y → ∀ k, 0<k → k≤L → walk (b*k) (oddAnchor y)∈S → oddAnchor y∈E) :
    S.card≤E.card*L := by
  have sub : S ⊆ (E ×ˢ Ioc 0 L).image (fun z => walk (b*z.2) z.1) := by
    intro n mem
    obtain ⟨h,odd,big,room⟩ := ok n mem
    obtain ⟨y,k,near,kp,le,back⟩ := locate h odd grow twice big room small
    have inc := cover y near k kp le (back.symm ▸ mem)
    exact mem_image.mpr ⟨(oddAnchor y,k),mem_product.mpr
      ⟨inc,mem_Ioc.mpr ⟨kp,le⟩⟩,back⟩
  exact (card_le_card sub).trans (card_image_le.trans (by rw [card_product,Nat.card_Ioc,Nat.sub_zero]))

theorem bad_count {P B a b L : Nat} {S E : Finset Nat}
    (grow : 3^b<2^a) (twice : 2*(3^b)^L≤(2^a)^L)
    (small : P*2^a<(P+1)*3^b)
    (ok : ∀ n∈S, Eligible P B b L n ∧ ¬∃ t,citer t n=1)
    (cover : ∀ y, Near P B y → oddAnchor y∉E → ∃ t,citer t y=1) :
    S.card≤E.card*L := by
  apply count_transfer grow twice small (fun n m => (ok n m).1)
  intro y near k _ _ mem
  by_contra miss
  have p : 0<y := by
    have := (ok _ mem).1.2.2.2
    have h := (ok _ mem).1.2.2.1
    have := (Nat.le_mul_of_pos_left _ (show 0<2^(5*(b*L)) by positivity)).trans this
    have hp : 0<(P+1)*3^b := by positivity
    exact lt_of_lt_of_le (by omega) near.1
  obtain ⟨t,eq,_⟩ := walk_clock (b*k) _ (oddAnchor_spec p).2.2
  have c := cover y near miss
  obtain ⟨i,h⟩ : ∃ i,citer i y=oddAnchor y := by
    clear * - p
    induction y using Nat.strongRecOn with
    | ind y ih =>
      rcases Nat.mod_two_eq_zero_or_one y with e|o
      · obtain ⟨i,h⟩ := ih (y/2) (by omega) (by omega)
        refine ⟨i+1,?_⟩
        rw [citer,citer_comm,collatz_even e,h]
        conv_rhs => rw [oddAnchor,dite_eq_left ⟨p,e⟩]
      exact ⟨0,(oddAnchor_odd o).symm⟩
  apply (ok _ mem).2
  exact CollatzBridgeNoMeet.reaches_one_of_common_iterate _ y 0 (t+i)
    (by rw [CollatzBridgeSuff.cadd,h,eq];rfl) c

def Seeds (D F B : Nat) (S : Finset Nat) :=
  ∀ n∈S, n%3≠0 ∧ n%2=1 ∧ D<n ∧ F*(n-1)≤B

/-- Children of different odd parents cannot coincide. The factor 5462
is a sufficient uniform bound for the growth of n-1, not an optimum. -/
theorem amplify {D F B : Nat} {S : Finset Nat} (d : Nat)
    (boundD : 1≤D) (good : Seeds D (F*5462^d) B S) :
    ∃ T, Seeds D F B T ∧ T.card=S.card*4^d ∧ ∀ m∈T, walk d m∈S := by
  induction d generalizing S with
  | zero => exact ⟨S,by simpa using good,by simp,fun m h => h⟩
  | succ d ih =>
    let pairs := S ×ˢ (univ : Finset (Fin 4))
    let g (p : Nat × Fin 4) := child p.1 p.2
    have inj : Set.InjOn g ↑pairs := by
      rintro ⟨n,c⟩ hn ⟨m,e⟩ hm eq
      obtain ⟨nz,no,_⟩ := good n (mem_product.mp hn).1
      obtain ⟨mz,mo,_⟩ := good m (mem_product.mp hm).1
      change child n c=child m e at eq
      have same := congrArg nextRank eq
      rw [child_parent (by omega : 0<n) ((children nz).2 c),
        child_parent (by omega : 0<m) ((children mz).2 e),oddAnchor_odd no,oddAnchor_odd mo] at same
      subst m
      rw [(children nz).1 eq]
    have family : Seeds D (F*5462^d) B (pairs.image g) := by
      intro y mem
      obtain ⟨⟨n,c⟩,hm,rfl⟩ := mem_image.mp mem
      obtain ⟨nz,no,big,cap⟩ := good n (mem_product.mp hm).1
      change child n c%3≠0 ∧ child n c%2=1 ∧ _
      obtain ⟨z,o,i,l,p,e⟩ := (children nz).2 c
      have hi := Nat.pow_le_pow_right (by decide : 0<2) (l.trans
        ((by decide : ∀ k, weight k≤13) c))
      have lo := Nat.mul_le_mul_right n p
      have top := Nat.mul_le_mul_right n hi
      have bound : child n c-1≤5462*(n-1) := by
        omega
      refine ⟨z,o,?_,?_⟩
      · change D<child n c;omega
      · rw [pow_succ,← Nat.mul_assoc,Nat.mul_assoc (F*5462^d)] at cap
        exact (Nat.mul_le_mul_left _ bound).trans cap
    obtain ⟨T,h,cnt,ret⟩ := ih family
    refine ⟨T,h,?_,?_⟩
    · rw [cnt,card_image_of_injOn inj,card_product,card_univ,Fintype.card_fin,pow_succ]
      ring
    intro m hm
    obtain ⟨⟨n,c⟩,pair,eq⟩ := mem_image.mp (ret m hm)
    have mem := (mem_product.mp pair).1
    obtain ⟨nz,no,_⟩ := good n mem
    have step (k z : Nat) : walk (k+1) z=nextRank (walk k z) := by
      induction k generalizing z with
      | zero => rfl
      | succ k ih => exact ih (nextRank z)
    rw [step,← eq]
    change nextRank (child n c)∈S
    rwa [child_parent (by omega : 0<n) ((children nz).2 c),oddAnchor_odd no]

open Classical in
noncomputable def Images (P B b L d : Nat) (S : Finset Nat) :=
  ((Icc B ((P+1)*B)).filter (fun y => Near P B y ∧
    ∃ k≤L, 0<k ∧ walk d (walk (b*k) (oddAnchor y))∈S)).image oddAnchor

theorem full_count {P B a b L d : Nat} {S : Finset Nat}
    (pp : 0<P) (grow : 3^b<2^a) (twice : 2*(3^b)^L≤(2^a)^L)
    (small : P*2^a<(P+1)*3^b)
    (ok : Seeds ((P+1)*3^b) (2^(5*(b*L))*5462^d) B S) :
    S.card*4^d≤(Images P B b L d S).card*L := by
  classical
  obtain ⟨T,good,eq,ret⟩ := amplify d (show 0<(P+1)*3^b by positivity) ok
  rw [← eq]
  apply count_transfer (S:=T) grow twice small good
  intro y near k kp le mem
  have bound := (Nat.le_mul_of_pos_left _ pp).trans near.2
  exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_Icc.mpr ⟨near.1,bound⟩,near,k,le,kp,ret _ mem⟩,rfl⟩

theorem no_loss {P B a b L d : Nat} {S : Finset Nat}
    (pp : 0<P) (grow : 3^b<2^a) (twice : 2*(3^b)^L≤(2^a)^L)
    (small : P*2^a<(P+1)*3^b) (enough : L≤4^d)
    (ok : Seeds ((P+1)*3^b) (2^(5*(b*L))*5462^d) B S) :
    S.card≤(Images P B b L d S).card := by
  have h := full_count pp grow twice small ok
  exact Nat.le_of_mul_le_mul_right (h.trans (Nat.mul_le_mul_left _ enough)) (by positivity)

theorem triple :
    Near 2 327680000 (205*2^21) ∧
    oddAnchor (205*2^21)=205 ∧
    walk 1 205=77 ∧ walk 2 205=29 ∧ walk 3 205=11 ∧
    Eligible 2 327680000 1 3 11 ∧ Eligible 2 327680000 1 3 29 ∧
    Eligible 2 327680000 1 3 77 := by
  refine ⟨?_,?_,?_⟩
  · unfold Near;decide
  · rw [Nat.mul_comm,anchor_mul _ _ (by decide),oddAnchor_odd (by decide : 205%2=1)]
  unfold Eligible
  decide +kernel

open InverseClockChecker

/-- All representatives leading to the separated targets must be exceptional.
Separation refers to the entire forward trajectories, not just height H. -/
theorem outside_component {P B a b L d H : Nat} {S E : Finset Nat}
    {v : OddPeakState H}
    (pp : 0<P) (grow : 3^b<2^a) (twice : 2*(3^b)^L≤(2^a)^L)
    (small : P*2^a<(P+1)*3^b)
    (ok : Seeds ((P+1)*3^b) (2^(5*(b*L))*5462^d) B S)
    (away : ∀ n∈S, ∀ i j, citer i n≠citer j v.val.val)
    (conn : ∀ y, Near P B y → oddAnchor y ∉ E →
      ∃ u : PeakState H, u.val=y ∧ Relation.EqvGen RankEdge (core u) v) :
    S.card*4^d≤E.card*L := by
  classical
  apply (full_count pp grow twice small ok).trans
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro z mem
  obtain ⟨y,h,rfl⟩ := mem_image.mp mem
  obtain ⟨_,near,k,_,_,hit⟩ := mem_filter.mp h
  by_contra miss
  obtain ⟨u,rfl,path⟩ := conn y near miss
  obtain ⟨m,route⟩ := rank_path_iff.mp path
  obtain ⟨i,j,_,meet⟩ := route_cut route
  have add (p q w : Nat) : walk (p+q) w=walk p (walk q w) := by
    induction q generalizing w with
    | zero => rfl
    | succ q ih => exact ih (nextRank w)
  have comm (p q w : Nat) : walk p (walk q w)=walk q (walk p w) := by
    rw [← add,Nat.add_comm,add]
  obtain ⟨s,hs,_⟩ := walk_clock i _ (ok _ hit).2.1
  obtain ⟨t,ht,_⟩ := walk_clock (d+(b*k+j)) _ v.property
  apply away _ hit s t
  rw [hs,ht,add d,add (b*k),← meet,core_val,comm i d,comm i (b*k)]
end ThinBand

import AffineMeeting
import RankDistance

/-! Uniform finite tests and ultimate periodicity for bounded clock pairs.
The clocks and positive smaller source may change at every input. -/
namespace SingleProbe
open CollatzIterate AffineMeeting

/-- Pull one witness back along its realized word. Only actual odd
steps consume factors of three. The inequality controls the intercept. -/
theorem inverse_bound {b m k v z r : Nat} (p : 0<z) (u : Nat) (cost : countOdd b m≤r)
    (hit : citer b m=(2*3^r*u*v)*k+z) :
    ∃ t w, 0<w ∧ (3^r*v)*w≤z*t ∧ m=2*u*t*k+w ∧
      ∀ j, citer b (2*u*t*j+w)=2*3^r*u*v*j+z := by
  induction b generalizing m u r with
  | zero =>
    simp only [citer] at hit ⊢
    exact ⟨3^r*v,z,p,by rw [Nat.mul_comm],by rw [hit];ring,fun _ => by ring⟩
  | succ b ih =>
    have head (x : Nat) : citer (b+1) x=citer b (collatz x) := by
      rw [Nat.add_comm,CollatzLeastCounterexample.citer_add];rfl
    rcases Nat.mod_two_eq_zero_or_one m with even|odd
    · rw [countOdd,ite_eq_left even,zero_add] at cost
      rw [head] at hit
      obtain ⟨t,w,wp,slope,e,all⟩ := ih u cost hit
      rw [collatz_even even] at e
      refine ⟨2*t,2*w,by omega,?_,?_,?_⟩
      · nlinarith [Nat.mul_le_mul_left 2 slope]
      · have eq : 2*u*(2*t)*k=2*(2*u*t*k) := by ring
        omega
      intro j
      have evenj : 2*u*(2*t)*j=2*(u*(2*t)*j) := by ring
      rw [head,collatz_even (by omega : (2*u*(2*t)*j+2*w)%2=0),← all j]
      congr 1
      have eq : 2*u*(2*t)*j=2*(2*u*t*j) := by ring
      omega
    rw [countOdd,ite_eq_right (by omega : ¬m%2=0)] at cost
    cases r with
    | zero => omega
    | succ r =>
      have mul : 2*3^(r+1)*u*v=2*3^r*(3*u)*v := by rw [pow_succ];ring
      rw [head,mul] at hit
      obtain ⟨t,w,wp,slope,e,all⟩ := ih (3*u) (by omega : countOdd b (collatz m)≤r) hit
      rw [collatz_odd odd] at e
      have eq (j : Nat) : 2*(3*u)*t*j=3*(2*u*t*j) := by ring
      rw [eq] at e
      have ee : 2*u*t*k=2*(u*t*k) := by ring
      have wo : w%6=4 := by omega
      refine ⟨t,(w-1)/3,by omega,?_,by omega,?_⟩
      · rw [pow_succ];nlinarith [Nat.mul_le_mul_left (3^r*v) (show 3*((w-1)/3)≤w by omega)]
      intro j
      have even : 2*u*t*j=2*(u*t*j) := by ring
      rw [head,collatz_odd (by omega : (2*u*t*j+(w-1)/3)%2=1),mul,← all j,eq]
      congr 1
      omega

theorem upper (a n : Nat) : 2^a*citer a n≤6^countOdd a n*(n+2^a) := by
  induction a generalizing n with
  | zero => simp [citer,countOdd]
  | succ a ih =>
    have h := Nat.mul_le_mul_left 2 (ih (collatz n))
    rw [Nat.add_comm a 1,CollatzLeastCounterexample.citer_add]
    change 2^(1+a)*citer a (collatz n) ≤ 6^countOdd (1+a) n*(n+2^(1+a))
    rw [Nat.add_comm 1 a,pow_succ,countOdd]
    rcases Nat.mod_two_eq_zero_or_one n with e|o
    · rw [ite_eq_left e,zero_add]
      rw [Nat.mul_comm (2^a) 2,Nat.mul_assoc 2]
      exact h.trans (by
        rw [← Nat.mul_assoc,Nat.mul_comm 2,Nat.mul_assoc]
        apply Nat.mul_le_mul_left
        rw [collatz_even e];omega)
    rw [ite_eq_right (by omega : ¬n%2=0),pow_add,pow_one]
    rw [Nat.mul_comm (2^a) 2,Nat.mul_assoc 2]
    exact h.trans (by
      rw [← Nat.mul_assoc,Nat.mul_comm 2,Nat.mul_assoc,Nat.mul_comm 6 (6^_),Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      rw [collatz_odd o]
      have : 0<2^a := by positivity
      omega)
theorem odd_half (a x : Nat) : 2*countOdd a x ≤ a+x%2 := by
  induction a generalizing x with
  | zero => simp [countOdd]
  | succ a ih =>
    have h := ih (collatz x)
    rw [countOdd]
    rcases Nat.mod_two_eq_zero_or_one x with e|o
    · rw [ite_eq_left e];omega
    rw [ite_eq_right (by omega : ¬x%2=0)]
    have := collatz_odd o
    omega

def Hit (a b x : Nat) := ∃ m, 0<m ∧ m<x ∧ citer a x=citer b m

def width (a b : Nat) := 2^(a+1)*3^((b+1)/2)

/-- One successful test suffices at every larger index, and also
at earlier indices whose margin absorbs the possible intercept. -/
theorem transfer {a b n u k j : Nat} (p : 0<n) (le : n≤2*u*k) (after : 2^a<2*u*j ∨ k≤j)
    (ok : Hit a b (width a b*u*k+n)) : Hit a b (width a b*u*j+n) := by
  have curve (i : Nat) :
      citer a (width a b*u*i+n)=2*3^((b+1)/2)*u*(6^countOdd a n)*i+citer a n := by
    have e := replay_sound (replay_clockWord_scaled a n (3^((b+1)/2)*u)) i
    simp only [clockWord_length,Form.eval] at e
    unfold width
    rw [show 2^(a+1)*3^((b+1)/2)*u=2^(a+1)*(3^((b+1)/2)*u) by ring,e]
    ring
  obtain ⟨m,_,lt,hit⟩ := ok
  rw [curve] at hit
  obtain ⟨t,w,wp,slope,eq,all⟩ := inverse_bound (CycleMinimal.citer_pos n p a) u (by have := odd_half b m;omega : countOdd b m≤(b+1)/2) hit.symm
  have factor : width a b*u=2*u*(2^a*3^((b+1)/2)) := by unfold width;rw [pow_succ];ring
  have order : 2*u*t≤width a b*u := by
    by_contra! h
    rw [factor] at h lt
    have gt := Nat.lt_of_mul_lt_mul_left h
    have diff := Nat.mul_le_mul_right k (Nat.mul_le_mul_left (2*u) gt)
    rw [Nat.mul_succ,Nat.add_mul] at diff
    omega
  refine ⟨2*u*t*j+w,by omega,?_,(curve j).trans (all j).symm⟩
  rcases after.symm with later|after
  · have diff := Nat.mul_le_mul_right (j-k) order
    rw [Nat.mul_sub,Nat.mul_sub] at diff
    have := Nat.mul_le_mul_left (width a b*u) later
    omega
  rw [factor] at lt order ⊢
  rcases order.eq_or_lt with e|h
  · rw [e] at eq ⊢
    omega
  have gt := Nat.lt_of_mul_lt_mul_left h
  have diff := Nat.mul_le_mul_right j (Nat.mul_le_mul_left (2*u) gt)
  rw [Nat.mul_succ,Nat.add_mul] at diff
  have bound : w≤n+2^a := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^((b+1)/2)*6^countOdd a n)
    calc
      _ ≤ _ := slope
      _ ≤ citer a n*(2^a*3^((b+1)/2)) := Nat.mul_le_mul_left _ gt.le
      _ = 3^((b+1)/2)*(2^a*citer a n) := by ring
      _ ≤ 3^((b+1)/2)*(6^countOdd a n*(n+2^a)) := Nat.mul_le_mul_left _ (upper a n)
      _ = _ := by ring
  omega

def Allowed (R : Nat → Nat → Prop) (n : Nat) := ∃ a b, R a b ∧ Hit a b n

theorem stable {A B n j k : Nat} {R : Nat → Nat → Prop}
    (budget : ∀ i t, R i t → i≤A ∧ t≤B)
    (p : 0<n) (l : n≤width A B)
    (first : width A B≤2*k) (next : width A B≤2*j)
    (ok : Allowed R (width A B*k+n)) : Allowed R (width A B*j+n) := by
  obtain ⟨i,t,rng,good⟩ := ok
  obtain ⟨ia,tb⟩ := budget _ _ rng
  obtain ⟨d,ed⟩ := (show width i t ∣ width A B from
    Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (by omega)) (Nat.pow_dvd_pow _ (by omega : (t+1)/2≤(B+1)/2)))
  have wp : 0<width A B := by unfold width;positivity
  have dp : 0<d := by by_contra! v;rw [ed,show d=0 by omega,Nat.mul_zero] at wp;omega
  have cmp : 2^i<width A B := lt_of_lt_of_le
    (Nat.pow_lt_pow_right (by decide : 1<2) (by omega : i<A+1))
    (Nat.le_mul_of_pos_right _ (by positivity))
  have dk (i : Nat) : 2*i≤2*d*i := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ dp)
  rw [ed] at good ⊢
  exact ⟨i,t,rng,transfer p (l.trans (first.trans (dk _)))
    (Or.inl (cmp.trans_le (next.trans (dk _)))) good⟩

/-- A common period for every selection of allowed clock pairs. -/
theorem periodic {A B x : Nat} {R : Nat → Nat → Prop}
    (budget : ∀ i t, R i t → i≤A ∧ t≤B) (large : width A B / 2 * width A B<x) :
    Allowed R x ↔ Allowed R (x+width A B) := by
  let W := width A B
  have wp : 0<W := by unfold W width;positivity
  let k := (x-1)/W
  let n := (x-1)%W+1
  have kp : W≤2*k := by
    have h : W/2≤k := (Nat.le_div_iff_mul_le wp).mpr (by unfold W;omega)
    have e : 2∣W := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : A+1≠0)) _
    omega
  have np : 0<n := by unfold n;omega
  have nl : n≤W := Nat.mod_lt _ wp
  have eq : x=W*k+n := by
    unfold k n
    have := Nat.div_add_mod (x-1) W
    omega
  have eq' : x+width A B=W*(k+1)+n := by change x+W=_;rw [Nat.mul_succ];omega
  rw [eq',eq]
  exact ⟨stable budget np nl kp (by omega : W≤2*(k+1)),
    stable budget np nl (by omega : W≤2*(k+1)) kp⟩

def period (a b s : Nat) := width a b / Nat.gcd (width a b) s
def scale (a b s : Nat) := s / Nat.gcd (width a b) s
def stop (a b n s r : Nat) := (s*r+n-1)/(2*scale a b s)+1

/-- Divide by the common factor of the period and the given stride.
For each residue class the final checked witness covers the tail. -/
theorem boxes {a b n s : Nat} {R : Nat → Nat → Prop}
    (budget : ∀ i j, R i j → i≤a ∧ j≤b) (p : 0<n) (q : 0<s) :
    (∀ k, Allowed R (s*k+n)) ↔
    ∀ r<period a b s, ∀ j≤stop a b n s r, Allowed R (s*(period a b s*j+r)+n) := by
  refine ⟨fun h _ _ _ _ => h _,?_⟩
  intro h k
  have wp : 0<width a b := by unfold width;positivity
  have pp : 0<period a b s := Nat.div_pos (Nat.le_of_dvd wp (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ wp)
  have sp : 0<scale a b s := Nat.div_pos (Nat.le_of_dvd q (Nat.gcd_dvd_right _ _))
    (Nat.gcd_pos_of_pos_left _ wp)
  have eq : s*period a b s=width a b*scale a b s := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left s wp)
    unfold period scale
    rw [Nat.mul_assoc,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),
      Nat.mul_assoc,Nat.div_mul_cancel (Nat.gcd_dvd_right _ _),Nat.mul_comm]
  let r := k%period a b s
  let z := stop a b n s r
  have cut : s*r+n≤2*scale a b s*z := by
    have e := Nat.mod_add_div (s*r+n-1) (2*scale a b s)
    have l := Nat.mod_lt (s*r+n-1) (by omega : 0<2*scale a b s)
    unfold z stop
    rw [Nat.mul_succ]
    omega
  have all (j : Nat) : Allowed R (s*(period a b s*j+r)+n) := by
    by_cases low : j≤z
    · exact h r (Nat.mod_lt _ pp) j low
    have atz := h r (Nat.mod_lt _ pp) z le_rfl
    rw [Nat.mul_add,← Nat.mul_assoc,eq,Nat.add_assoc] at atz ⊢
    obtain ⟨i,t,rng,good⟩ := atz
    obtain ⟨ia,tb⟩ := budget _ _ rng
    obtain ⟨d,ed⟩ := (show width i t ∣ width a b from
      Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (by omega)) (Nat.pow_dvd_pow _ (by omega)))
    have dp : 0<d := by by_contra! v;rw [ed,show d=0 by omega,Nat.mul_zero] at wp;omega
    rw [ed,Nat.mul_assoc (width i t) d] at good ⊢
    refine ⟨i,t,rng,transfer (by omega) ?_ (Or.inr (by omega)) good⟩
    exact cut.trans (Nat.mul_le_mul_right z (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ dp)))
  have fin := all (k/period a b s)
  unfold r at fin
  rwa [Nat.div_add_mod] at fin

open InverseClockChecker

theorem bounded_iff {a b n s : Nat} (p : 0<n) (q : 0<s) :
    (∀ k, boundedSmallerMeeting (s*k+n) a b=true) ↔
    ∀ r<period a b s, ∀ j≤stop a b n s r,
      boundedSmallerMeeting (s*(period a b s*j+r)+n) a b=true := by
  have eq (x : Nat) (xp : 0<x) :
      boundedSmallerMeeting x a b=true ↔ Allowed (fun i t => i≤a ∧ t≤b) x := by
    rw [boundedSmallerMeeting_iff]
    constructor
    · rintro ⟨i,l,t,h,m,sm,e⟩
      refine ⟨i,t,⟨l,h⟩,m,?_,sm,e⟩
      by_contra! bad
      have zero (j : Nat) : citer j 0=0 := by
        induction j with
        | zero => rfl
        | succ j ih => rw [citer,ih];rfl
      rw [show m=0 by omega,zero] at e
      have := CycleMinimal.citer_pos x xp i
      omega
    rintro ⟨i,t,⟨l,h⟩,m,_,sm,e⟩
    exact ⟨i,l,t,h,m,sm,e⟩
  have box := boxes (a:=a) (b:=b) (R:=fun i t => i≤a ∧ t≤b) (fun _ _ h => h) p q
  constructor
  · intro ok r l j h
    exact (eq _ (by omega)).mpr (box.mp (fun k => (eq _ (by omega)).mp (ok k)) r l j h)
  intro ok k
  exact (eq _ (by omega)).mpr (box.mpr (fun r l j h => (eq _ (by omega)).mp (ok r l j h)) k)

theorem tail {A B s x : Nat} {R : Nat → Nat → Prop}
    (budget : ∀ i j, R i j → i≤A ∧ j≤B) (p : 0<x) {k j : Nat}
    (large : x≤2*s*k) (after : k≤j)
    (ok : Allowed R (width A B*s*k+x)) : Allowed R (width A B*s*j+x) := by
  obtain ⟨i,t,rng,good⟩ := ok
  obtain ⟨ia,tb⟩ := budget _ _ rng
  obtain ⟨d,ed⟩ := (show width i t ∣ width A B from
    Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (by omega)) (Nat.pow_dvd_pow _ (by omega)))
  have wp : 0<width A B := by unfold width;positivity
  have dp : 0<d := by by_contra! v;rw [ed,show d=0 by omega,Nat.mul_zero] at wp;omega
  rw [ed,Nat.mul_assoc (width i t) d] at good ⊢
  exact ⟨i,t,rng,transfer p (large.trans
    (Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ dp)))) (Or.inr after) good⟩

open Finset

theorem missed_progression {A B n s : Nat} {R : Nat → Nat → Prop}
    (budget : ∀ i j, R i j → i≤A ∧ j≤B) (p : 0<n) (q : 0<s) :
    (∀ L, ∃ k≥L, ¬Allowed R (s*k+n)) ↔
    ∃ k, ∀ j, ¬Allowed R (s*(k+width A B*j)+n) := by
  have wp : 0<width A B := by unfold width;positivity
  constructor
  · intro miss
    by_contra! good
    have get (r : Nat) : ∃ l, ∀ j≥l, Allowed R (s*(width A B*j+r)+n) := by
      let x := s*r+n
      obtain ⟨u,h⟩ := good (width A B*x+r)
      have eq : s*(width A B*x+r+width A B*u)+n=width A B*s*(x+u)+x := by unfold x;ring
      rw [eq] at h
      refine ⟨x+u,?_⟩
      intro j le
      rw [show s*(width A B*j+r)+n=width A B*s*j+x by unfold x;ring]
      exact tail budget (by unfold x;omega) (le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by positivity))) le h
    choose f hf using get
    let d := width A B
    obtain ⟨k,le,no⟩ := miss (d*(range d).sup f)
    have lt := Nat.mod_lt k wp
    have l : f (k%d)≤k/d :=
      le_trans (le_sup (f:=f) (mem_range.mpr lt)) ((Nat.le_div_iff_mul_le wp).mpr (by rwa [Nat.mul_comm]))
    have hit := hf _ _ l
    unfold d at hit
    rw [Nat.div_add_mod] at hit
    exact no hit
  rintro ⟨k,bad⟩ L
  exact ⟨_,le_trans (Nat.le_mul_of_pos_left L wp) (Nat.le_add_left _ _),bad L⟩

def exactPre (x : Nat) : Nat → Nat → Bool
  | 0, y => decide (0<y ∧ y<x)
  | b+1, y => (predecessors y).any (exactPre x b)

theorem exactPre_iff (x b y : Nat) :
    exactPre x b y=true ↔ ∃ m, 0<m ∧ m<x ∧ y=citer b m := by
  induction b generalizing y with
  | zero => simp [exactPre,citer]
  | succ b ih =>
    simp only [exactPre,List.any_eq_true,mem_predecessors_iff,ih]
    constructor
    · rintro ⟨z,e,m,h,l,rfl⟩
      exact ⟨m,h,l,e.symm⟩
    rintro ⟨m,h,l,rfl⟩
    exact ⟨citer b m,rfl,m,h,l,rfl⟩

def test (a b n s : Nat) : Bool :=
  (List.range (period a b s)).all fun r =>
    (List.range (stop a b n s r+1)).all fun j =>
      let x := s*(period a b s*j+r)+n
      exactPre x b (citer a x)

theorem test_exact {a b n s : Nat} (p : 0<n) (q : 0<s) :
    test a b n s=true ↔ ∀ k, ∃ m, 0<m ∧ m<s*k+n ∧ citer a (s*k+n)=citer b m := by
  change test a b n s=true ↔ ∀ k, Hit a b (s*k+n)
  have cmp := boxes (a:=a) (b:=b) (R:=fun i j => i=a ∧ j=b)
    (fun _ _ h => ⟨h.1.le,h.2.le⟩) p q
  simp [Allowed, and_assoc] at cmp
  rw [cmp]
  simp only [test,List.all_eq_true,List.mem_range,Nat.lt_succ_iff,Hit,exactPre_iff]

theorem samples : test 1 0 6 2=true ∧ test 1 0 7 2=false ∧
    test 0 1 4 6=true ∧ test 0 1 5 6=false ∧ test 2 0 3 2=false ∧ test 2 0 4 4=true := by
  decide +kernel
end SingleProbe

namespace MeetingBarrier
open JosephusPeakBridge CollatzIterate CollatzBridgeNoMeet

theorem project_clock (b w : Nat) (p : 0<w) :
    walk (countOdd b w) (oddAnchor w)=oddAnchor (citer b w) := by
  induction b generalizing w with
  | zero => rfl
  | succ b ih =>
    rw [citer,citer_comm,countOdd]
    have last := ih (collatz w) (CycleMinimal.citer_pos w p 1)
    rcases Nat.mod_two_eq_zero_or_one w with e|o
    · have eq : oddAnchor w=oddAnchor (collatz w) := by
        rw [collatz_even e]
        conv_lhs => rw [oddAnchor,dite_eq_left ⟨p,e⟩]
      rw [ite_eq_left e,zero_add,eq]
      exact last
    have eq : collatz w=2*rankSeat (w/2) := by
      rw [collatz_odd o];unfold rankSeat JosephusW.jnext;omega
    have pos : 0<rankSeat (w/2) := by unfold rankSeat JosephusW.jnext;omega
    rw [ite_eq_right (by omega : ¬w%2=0),Nat.add_comm,walk,oddAnchor_odd o,nextRank,
      ← oddAnchor_double pos,← eq]
    exact last

theorem clock_cost {x w a b v : Nat} (p : 0<w) (lt : w<x)
    (dy : 2^(countOdd a x+1)∣x+1) (tri : 3^v∣x) (hit : citer a x=citer b w) :
    countOdd a x+v<countOdd b w := by
  have ox : x%2=1 := by
    have d := dvd_trans (show 2∣2^(countOdd a x+1) from dvd_pow_self _ (by omega)) dy
    omega
  have h := project_clock a x (by omega)
  rw [oddAnchor_odd ox,hit,← project_clock b w p] at h
  exact partner_cost dy tri (oddAnchor_spec p).2.2 ((oddAnchor_spec p).2.1.trans_lt lt) h

theorem box_miss {A B x : Nat} (dy : 2^((A+1)/2+1)∣x+1) (tri : 3^((B+1)/2)∣x)
    {a b w : Nat} (ha : a≤A) (hb : b≤B) (p : 0<w) (lt : w<x) :
    citer a x≠citer b w := by
  intro hit
  have ca := SingleProbe.odd_half a x
  have cb := SingleProbe.odd_half b w
  have d : 2^(countOdd a x+1)∣x+1 :=
    dvd_trans (Nat.pow_dvd_pow 2 (by omega : countOdd a x+1≤(A+1)/2+1)) dy
  have := clock_cost p lt d tri hit
  omega

theorem div_three_target {x w b : Nat} (tri : 3∣x) (hit : citer b w=x) : x≤w := by
  induction b generalizing x with
  | zero => rw [citer] at hit;omega
  | succ b ih =>
    rw [citer] at hit
    rcases Nat.mod_two_eq_zero_or_one (citer b w) with e|o
    · rw [collatz_even e] at hit
      have := ih (x:=citer b w) (by omega) rfl
      omega
    rw [collatz_odd o] at hit
    omega

theorem cheaper {A B x v : Nat} (dy : 2^((A+1)/2+1)∣x+1) (tri : 3^v∣x)
    (vp : 0<v) (cost : B≤2*v+2)
    {a b w : Nat} (ha : a≤A) (hb : b≤B) (p : 0<w) (lt : w<x) :
    citer a x≠citer b w := by
  intro hit
  have ca := SingleProbe.odd_half a x
  have cb := SingleProbe.odd_half b w
  have d : 2^(countOdd a x+1)∣x+1 :=
    dvd_trans (Nat.pow_dvd_pow 2 (by omega : countOdd a x+1≤(A+1)/2+1)) dy
  have := clock_cost p lt d tri hit
  have ox : x%2=1 := by
    have two := dvd_trans (show 2∣2^(countOdd a x+1) from dvd_pow_self _ (by omega)) d
    omega
  cases a with
  | zero =>
    have three : 3∣x := dvd_trans (Nat.pow_dvd_pow 3 (show 1≤v by omega)) tri
    exact (not_le_of_gt lt) (div_three_target three hit.symm)
  | succ a =>
    rw [countOdd,ite_eq_right (by omega : ¬x%2=0)] at this
    omega
end MeetingBarrier

namespace ShortPeriod
open CollatzIterate AffineMeeting
def Early (b x : Nat) := ∃ w, 0<w ∧ w<x ∧ citer b w=x
def Repeats (b d : Nat) := ∃ N, ∀ x≥N, Early b x ↔ Early b (x+d)

theorem branch (w : Nat) : 2*collatz w=w ∨ (w%2=1 ∧ collatz w=3*w+1) := by
  rcases Nat.mod_two_eq_zero_or_one w with e|o
  · left;rw [collatz_even e];omega
  exact Or.inr ⟨o,collatz_odd o⟩

theorem three (x : Nat) : Early 3 x ↔ x%18=16 := by
  constructor
  · rintro ⟨w,p,lt,rfl⟩
    simp only [citer] at lt ⊢
    rcases branch (w) with l0|⟨o0,r0⟩
    all_goals rcases branch (collatz (w)) with l1|⟨o1,r1⟩
    all_goals rcases branch (collatz (collatz (w))) with l2|⟨o2,r2⟩
    all_goals omega
  intro h
  have e := replay_sound (by decide : replay ⟨4,3⟩ (clockWord 3 3)=some ⟨18,16⟩) (x/18)
  simp only [clockWord_length,Form.eval] at e
  refine ⟨_,?_,?_,e.trans (by omega)⟩ <;> omega

theorem five (x : Nat) : Early 5 x ↔ x%18=2 ∨ x%18=4 ∨ x%18=8 ∨ x%18=11 ∨ x%18=13 ∨ x%18=16 ∨ x%18=17 := by
  constructor
  · rintro ⟨w,p,lt,rfl⟩
    simp only [citer] at lt ⊢
    rcases branch (w) with l0|⟨o0,r0⟩
    all_goals rcases branch (collatz (w)) with l1|⟨o1,r1⟩
    all_goals rcases branch (collatz (collatz (w))) with l2|⟨o2,r2⟩
    all_goals rcases branch (collatz (collatz (collatz (w)))) with l3|⟨o3,r3⟩
    all_goals rcases branch (collatz (collatz (collatz (collatz (w))))) with l4|⟨o4,r4⟩
    all_goals omega
  rintro (h0|h1|h2|h3|h4|h5|h6)
  · have e := replay_sound (by decide : replay ⟨16,1⟩ (clockWord 5 1)=some ⟨18,2⟩) (x/18)
    simp only [clockWord_length,Form.eval] at e
    refine ⟨_,?_,?_,e.trans (by omega)⟩ <;> omega
  · have e := replay_sound (by decide : replay ⟨16,2⟩ (clockWord 5 2)=some ⟨18,4⟩) (x/18)
    simp only [clockWord_length,Form.eval] at e
    refine ⟨_,?_,?_,e.trans (by omega)⟩ <;> omega
  · have e := replay_sound (by decide : replay ⟨16,6⟩ (clockWord 5 6)=some ⟨18,8⟩) (x/18)
    simp only [clockWord_length,Form.eval] at e
    refine ⟨_,?_,?_,e.trans (by omega)⟩ <;> omega
  · have e := replay_sound (by decide : replay ⟨16,9⟩ (clockWord 5 9)=some ⟨18,11⟩) (x/18)
    simp only [clockWord_length,Form.eval] at e
    refine ⟨_,?_,?_,e.trans (by omega)⟩ <;> omega
  · have e := replay_sound (by decide : replay ⟨16,11⟩ (clockWord 5 11)=some ⟨18,13⟩) (x/18)
    simp only [clockWord_length,Form.eval] at e
    refine ⟨_,?_,?_,e.trans (by omega)⟩ <;> omega
  · have e := replay_sound (by decide : replay ⟨16,12⟩ (clockWord 5 12)=some ⟨18,16⟩) (x/18)
    simp only [clockWord_length,Form.eval] at e
    refine ⟨_,?_,?_,e.trans (by omega)⟩ <;> omega
  · have e := replay_sound (by decide : replay ⟨16,14⟩ (clockWord 5 14)=some ⟨18,17⟩) (x/18)
    simp only [clockWord_length,Form.eval] at e
    refine ⟨_,?_,?_,e.trans (by omega)⟩ <;> omega

theorem minimal_three (d : Nat) : Repeats 3 d ↔ 18∣d := by
  constructor
  · rintro ⟨N,h⟩
    have e := (h (18*N+16) (by omega)).mp ((three _).mpr (by omega))
    rw [three] at e
    omega
  intro dv
  refine ⟨0,fun x _ => ?_⟩
  rw [three,three, Nat.add_mod, Nat.mod_eq_zero_of_dvd dv]
  simp

def mask (n : Nat) : Prop := n%18=2 ∨ n%18=4 ∨ n%18=8 ∨ n%18=11 ∨ n%18=13 ∨ n%18=16 ∨ n%18=17
instance (n : Nat) : Decidable (mask n) := by unfold mask; infer_instance

theorem minimal_five (d : Nat) : Repeats 5 d ↔ 18∣d := by
  constructor
  · rintro ⟨N,h⟩
    have test (i : Nat) (ok : mask i) : mask (i+d%18) := by
      have e := (h (18*N+i) (by omega)).mp (by
        rw [five]
        unfold mask at ok
        rwa [show (18*N+i)%18=i%18 by omega])
      rw [five] at e
      unfold mask
      rwa [show (i+d%18)%18=(18*N+i+d)%18 by omega]
    have valid : ∀ j : Fin 18, (∀ i : Fin 18, mask i.val → mask (i.val+j.val)) → j.val=0 := by decide +kernel
    exact Nat.dvd_of_mod_eq_zero (valid ⟨d%18,Nat.mod_lt _ (by decide)⟩ (fun i => test i.val))
  intro dv
  refine ⟨0,fun x _ => ?_⟩
  rw [five,five]
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd dv];simp
end ShortPeriod

import BandMass

namespace BandEscape
open CollatzIterate JosephusPeakBridge InverseClockChecker ThinBand MeetingBarrier BandMass

/-- Fix the *exact* binary valuation. A divisibility test alone does
not prevent two starts from being on the same alternating prefix. -/
def Class (d n : Nat) := ∃ q, q%2=1 ∧ n+1=2^(d+1)*q

theorem height {d n K : Nat} (h : Class d n) (high : K*2^d≤3^d) (kp : 1<K) :
    K*n<citer (2*d) n := by
  obtain ⟨q,o,e⟩ := h
  have u : n+1=2^d*(2*q) := by rw [e,pow_succ,Nat.mul_assoc]
  have ep := JnextC.citer_two_mul_odd_residue_quotient d n _ ⟨_,u⟩ u
  have l := Nat.mul_le_mul_right (2*q) high
  rw [Nat.mul_assoc,← u,← ep,Nat.mul_add,Nat.mul_one] at l
  omega

theorem valuation {d i n : Nat} (h : Class d n) (le : i≤d) :
    ∃ r, r%2=1 ∧ walk i n+1=2^(d+1-i)*r := by
  obtain ⟨q,o,e⟩ := h
  have split : n+1=2^i*(2^(d+1-i)*q) := by
    rw [← Nat.mul_assoc,← pow_add,Nat.add_sub_of_le (by omega : i≤d+1),e]
  have dv : 2^(i+1)∣n+1 := dvd_trans (Nat.pow_dvd_pow 2 (by omega : i+1≤d+1)) ⟨q,e⟩
  refine ⟨3^i*q,by rw [Nat.mul_mod,three_pow_odd,o],?_⟩
  rw [alternating_walk dv,JnextC.citer_two_mul_odd_residue_quotient i n _ ⟨_,split⟩ split,Nat.mul_left_comm]

theorem unique_power {p q i j : Nat} (o : p%2=1) (u : q%2=1)
    (eq : 2^i*p=2^j*q) : i=j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => rw [pow_succ',Nat.mul_assoc,pow_zero,one_mul] at eq;omega
  | succ i ih =>
    cases j with
    | zero => rw [pow_succ',Nat.mul_assoc,pow_zero,one_mul] at eq;omega
    | succ j =>
      rw [pow_succ',pow_succ',Nat.mul_assoc,Nat.mul_assoc] at eq
      exact congrArg Nat.succ (ih (Nat.eq_of_mul_eq_mul_left (by decide : 0<2) eq))

theorem separate {d i j n m : Nat} (hn : Class d n) (hm : Class d m)
    (il : i≤d) (jl : j≤d) (eq : walk i n=walk j m) : n=m := by
  obtain ⟨p,a,b⟩ := valuation hn il
  obtain ⟨q,c,f⟩ := valuation hm jl
  rw [eq] at b
  have := unique_power a c (b.symm.trans f)
  have same : i=j := by omega
  subst j
  obtain ⟨x,ex⟩ := dvd_trans (Nat.pow_dvd_pow 2 (show i≤d+1 by omega)) (show 2^(d+1)∣n+1 from ⟨_,hn.choose_spec.2⟩)
  obtain ⟨y,ey⟩ := dvd_trans (Nat.pow_dvd_pow 2 (show i≤d+1 by omega)) (show 2^(d+1)∣m+1 from ⟨_,hm.choose_spec.2⟩)
  have up (v : Nat) (h : Class d v) : 2^(i+1)∣v+1 :=
    dvd_trans (Nat.pow_dvd_pow 2 (by omega : i+1≤d+1)) ⟨_,h.choose_spec.2⟩
  rw [alternating_walk (up _ hn),alternating_walk (up _ hm)] at eq
  have h := JnextC.citer_two_mul_odd_residue_quotient i n x ⟨_,ex⟩ ex
  rw [eq,JnextC.citer_two_mul_odd_residue_quotient i m y ⟨_,ey⟩ ey] at h
  rw [Nat.eq_of_mul_eq_mul_left (by positivity) h] at ey
  omega

/-- A connected part below K B can contain at most one member of the class. -/
theorem one_per {P B H K d : Nat} {v : OddPeakState H} {E : Finset Nat}
    (conn : OnePiece P B v E) (high : K*2^d≤3^d) (kp : 1<K) (cap : H≤K*B)
    {x y : Nat} (nx : Near P B x) (ny : Near P B y)
    (cx : Class d x) (cy : Class d y)
    (ex : oddAnchor x∉E) (ey : oddAnchor y∉E) : x=y := by
  obtain ⟨u,rfl,l⟩ := conn x nx ex
  obtain ⟨w,rfl,r⟩ := conn y ny ey
  have e := (peak_component_iff_josephus_rank u w).mpr (.trans _ _ _ l (.symm _ _ r))
  obtain ⟨a,b,hit,first,last⟩ := (peak_component_iff_common_iterate u w).mp e
  have before {x t : Nat} (h : Class d x) (n : Near P B x) (bd : ∀ i≤t, 0<citer i x ∧ citer i x≤H) :
      countOdd t x≤d := by
    have up := height h high kp
    have bound := cap.trans (Nat.mul_le_mul_left K n.1)
    have low : t<2*d := by
      by_contra! z
      exact (not_le_of_gt up) ((bd _ z).2.trans bound)
    have := SingleProbe.odd_half t x
    omega
  have odd {n : Nat} (h : Class d n) : n%2=1 := by
    obtain ⟨q,_,eq⟩ := h
    rw [pow_succ',Nat.mul_assoc] at eq
    omega
  have a1 := project_clock a _ u.property.1
  have b1 := project_clock b _ w.property.1
  rw [oddAnchor_odd (odd cx),hit] at a1
  rw [oddAnchor_odd (odd cy)] at b1
  exact separate cx cy (before cx nx first) (before cy ny last) (a1.trans b1.symm)

open Finset
theorem exception_floor {P B H K d : Nat} {v : OddPeakState H} {E : Finset Nat}
    (conn : OnePiece P B v E) (high : K*2^d≤3^d) (kp : 1<K) (cap : H≤K*B) :
    B<P*(2^(d+2)*(E.card+3)) := by
  by_contra! large
  let M := 2^(d+1)
  let f := fun i => 2*M*(B/(2*M)+1+i)+M-1
  have mp : 0<M := by unfold M;positivity
  have inject : Function.Injective f := by
    intro i j eq
    have z : 2*M*(B/(2*M)+1+i)=2*M*(B/(2*M)+1+j) := by unfold f at eq;omega
    have := Nat.eq_of_mul_eq_mul_left (by positivity) z
    omega
  have cls (i : Nat) : Class d (f i) := by
    refine ⟨2*(B/(2*M)+1+i)+1,by omega,?_⟩
    change f i+1=M*_
    rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm M 2]
    unfold f
    omega
  have near (i : Nat) (l : i<E.card+2) : Near P B (f i) := by
    have mod := Nat.mod_add_div B (2*M)
    have rem := Nat.mod_lt B (show 0<2*M by omega)
    have e : f i=2*M*(B/(2*M))+2*M*(1+i)+M-1 := by
      unfold f
      rw [Nat.add_assoc (B/(2*M)),Nat.mul_add]
    have pad := Nat.le_mul_of_pos_right (2*M) (show 0<1+i by omega)
    have u := Nat.mul_le_mul_left (2*M) (show 1+i+1≤E.card+3 by omega)
    rw [Nat.mul_succ] at u
    have size : f i≤B+2*M*(E.card+3) := by omega
    have up := Nat.mul_le_mul_left P size
    rw [Nat.mul_add] at up
    rw [show 2^(d+2)=2*M by unfold M;rw [pow_succ' _ (d+1)]] at large
    unfold Near
    rw [Nat.add_mul,one_mul]
    omega
  have same (i j : Nat) (li : i<E.card+2) (lj : j<E.card+2)
      (xi : f i∉E) (xj : f j∉E) : f i=f j := by
    have odd (r : Nat) : oddAnchor (f r)=f r := by
      obtain ⟨q,_,h⟩ := cls r
      rw [pow_succ',Nat.mul_assoc] at h
      exact oddAnchor_odd (by omega)
    exact one_per conn high kp cap (near _ li) (near _ lj) (cls _) (cls _)
      (by rwa [odd]) (by rwa [odd])
  have enough : ∃ i<E.card+2, f i∉E := by
    by_contra! bad
    have s : (range (E.card+2)).image f⊆E := by
      intro y mem
      obtain ⟨i,l,rfl⟩ := mem_image.mp mem
      exact bad _ (mem_range.mp l)
    have c := card_le_card s
    rw [card_image_of_injective _ inject,card_range] at c
    omega
  obtain ⟨j,lj,xj⟩ := enough
  have s : (range (E.card+2)).image f⊆insert (f j) E := by
    intro y mem
    obtain ⟨i,l,rfl⟩ := mem_image.mp mem
    by_cases h : f i∈E
    · exact mem_insert_of_mem h
    exact mem_insert.mpr (.inl (same i j (mem_range.mp l) lj h xj))
  have c := (card_le_card s).trans (card_insert_le _ _)
  rw [card_image_of_injective _ inject,card_range] at c
  omega

theorem scale_obstruction {P B H j : Nat} {v : OddPeakState H} {E : Finset Nat}
    (pos : 0<j) (conn : OnePiece P B v E) (few : E.card^2≤B)
    (high : (16*P*4^j)^2≤B) (pp : 0<P) : 2^j*B<H := by
  by_contra! cap
  have ratio : 2^j*2^(2*j)≤3^(2*j) := by
    rw [pow_mul,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have bad := exception_floor conn ratio (Nat.one_lt_pow pos.ne' (by decide)) cap
  let x := P*4^j
  have xp : 0<x := by unfold x;positivity
  change (16*P*4^j)^2≤B at high
  rw [Nat.mul_assoc] at high
  change (16*x)^2≤B at high
  rw [pow_add,pow_mul,show (2:Nat)^2=4 by decide] at bad
  have b : B < x*4*(E.card+3) := by unfold x;nlinarith
  rcases le_total E.card (16*x) with l|l
  · nlinarith [Nat.mul_le_mul_left x l]
  nlinarith [Nat.mul_le_mul_left E.card l]

/-- With at most sqrt B exceptional representatives, the height must
eventually exceed a constant times B^(5/4), for fixed positive P. -/
theorem height_power {P B H : Nat} {v : OddPeakState H} {E : Finset Nat}
    (conn : OnePiece P B v E) (few : E.card^2≤B) (high : (64*P)^2≤B)
    (pp : 0<P) : B^5 < (64*P)^2*H^4 := by
  have ex : ∃ i : Nat, B<(16*P*4^i)^2 := by
    have gt := Nat.lt_two_pow_self (n:=B)
    have le := Nat.pow_le_pow_left (by decide : 2≤4) B
    exact ⟨B,gt.trans_le (le.trans ((Nat.le_mul_of_pos_left _ (show 0<16*P by positivity)).trans
      (Nat.le_self_pow (by decide) _)))⟩
  let i := Nat.find ex
  have hit : B<(16*P*4^i)^2 := Nat.find_spec ex
  have gt : 1< i := by
    by_contra! low
    have le := Nat.pow_le_pow_right (by decide : 0<4) low
    norm_num at le
    exact (not_le_of_gt hit) ((Nat.pow_le_pow_left (by nlinarith) 2).trans high)
  let j := i-1
  have lo : (16*P*4^j)^2≤B := not_lt.mp (Nat.find_min ex (show j< i by unfold j;omega))
  have hb := scale_obstruction (by unfold j;omega : 0<j) conn few lo pp
  have eq : (16*P*4^i)^2=(64*P)^2*(2^j)^4 := by
    rw [show i=j+1 by unfold j;omega,pow_succ (4:Nat) j,show (4:Nat)^j=(2^j)^2 by rw [← pow_mul,Nat.mul_comm,pow_mul];rfl]
    ring
  rw [eq] at hit
  calc
    _ = B*B^4 := by ring
    _ ≤ ((64*P)^2*(2^j)^4)*B^4 := Nat.mul_le_mul_right _ hit.le
    _ = (64*P)^2*(2^j*B)^4 := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hb (by decide)) (by positivity)

theorem no_linear {P B H K : Nat} {v : OddPeakState H} {E : Finset Nat}
    (pp : 0<P) (kp : 0<K) (conn : OnePiece P B v E) (few : E.card^2≤B)
    (large : (64*P)^2*K^4≤B) : K*B<H := by
  have first := (Nat.le_mul_of_pos_right _ (by positivity : 0<K^4)).trans large
  have bound := height_power conn few first pp
  by_contra! low
  apply (not_le_of_gt bound)
  calc
    _ ≤ (64*P)^2*(K*B)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low _)
    _ = ((64*P)^2*K^4)*B^4 := by ring
    _ ≤ B*B^4 := Nat.mul_le_mul_right _ large
    _ = _ := by ring

end BandEscape

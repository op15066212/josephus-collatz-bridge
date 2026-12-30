import MeetingBarrier
import JosephusPeakBridge
import CollatzBridgeNoMeet
import MultiExit
namespace MeetingBarrier
open JosephusPeakBridge CollatzIterate
/-- One odd departure, read from the original seat of an even survivor rank. -/
def nextRank (n : Nat) := oddAnchor (rankSeat (n/2))

def walk : Nat → Nat → Nat
  | 0, n => n
  | k+1, n => walk k (nextRank n)

theorem rank_edge_step {H : Nat} {u v : OddPeakState H} (e : RankEdge u v) :
    nextRank u.val.val = v.val.val := by
  obtain ⟨k,_,l,r⟩ := e
  rw [nextRank,l,oddAnchor_odd (by omega : (2*k+1)%2=1),
      show (2*k+1)/2=k by omega,r]

/-- Undirected length counts admitted rank edges, including repetitions. -/
inductive Route {H : Nat} : Nat → OddPeakState H → OddPeakState H → Prop
  | nil (x) : Route 0 x x
  | cons {k u v w} (edge : RankEdge u v ∨ RankEdge v u) (tail : Route k v w) :
      Route (k+1) u w

theorem route_cut {H k : Nat} {u v : OddPeakState H} (path : Route k u v) :
    ∃ i j, i+j≤k ∧ walk i u.val.val = walk j v.val.val := by
  induction path with
  | nil => exact ⟨0,0,by omega,rfl⟩
  | @cons k u v w edge tail ih =>
    obtain ⟨i,j,len,hit⟩ := ih
    rcases edge with e|e
    · exact ⟨i+1,j,by omega,by rw [walk,rank_edge_step e,hit]⟩
    · cases i with
      | succ i =>
        rw [walk,rank_edge_step e] at hit
        exact ⟨i,j,by omega,hit⟩
      | zero =>
        have comm (j x : Nat) : walk (j+1) x = nextRank (walk j x) := by
          induction j generalizing x with
          | zero => rfl
          | succ j ih => exact ih (nextRank x)
        change v.val.val = _ at hit
        exact ⟨0,j+1,by omega,by rw [walk,comm,← hit,rank_edge_step e]⟩

private theorem clock_join (a b w : Nat) :
    citer (a+b) w = citer b (citer a w) ∧
    countOdd (a+b) w = countOdd a w + countOdd b (citer a w) := by
  induction a generalizing w with
  | zero => simp [citer,countOdd]
  | succ a ih =>
    have advance (k : Nat) : citer (k+1) w = citer k (collatz w) := by rw [citer,citer_comm]
    rw [Nat.succ_add,advance,advance,countOdd,countOdd,(ih (collatz w)).1,
        (ih (collatz w)).2,Nat.add_assoc]
    exact ⟨rfl,rfl⟩

private theorem to_anchor_clock (n : Nat) (pos : 0<n) :
    ∃ t, citer t n=oddAnchor n ∧ countOdd t n=0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with e|o
    · obtain ⟨t,h,c⟩ := ih (n/2) (by omega) (by omega)
      have step : oddAnchor n=oddAnchor (n/2) := by
        conv_lhs => rw [oddAnchor,dite_eq_left ⟨pos,e⟩]
      exact ⟨t+1,by rw [citer,citer_comm,collatz_even e,h,step],
        by simp [countOdd,e,collatz_even e,c]⟩
    · exact ⟨0,by rw [oddAnchor_odd o];rfl,rfl⟩

private theorem seat (n : Nat) (o : n%2=1) :
    2*rankSeat (n/2)=3*n+1 := by unfold rankSeat JosephusW.jnext; omega

theorem walk_clock (j n : Nat) (o : n%2=1) :
    ∃ t, citer t n=walk j n ∧ countOdd t n=j := by
  induction j generalizing n with
  | zero => exact ⟨0,rfl,rfl⟩
  | succ j ih =>
    have e := seat n o
    have pos : 0<rankSeat (n/2) := by omega
    obtain ⟨s,hs,cs⟩ := to_anchor_clock _ pos
    obtain ⟨t,ht,ct⟩ := ih _ (oddAnchor_spec pos).2.2
    have h : citer 2 n=rankSeat (n/2) := by
      change collatz (collatz n)=_
      rw [collatz_odd o,collatz_even (by omega)];omega
    have c : countOdd 2 n=1 := by
      simp only [countOdd,collatz_odd o]
      split_ifs <;> omega
    refine ⟨2+(s+t),?_,?_⟩
    · rw [(clock_join 2 _ _).1,h,(clock_join s _ _).1,hs,ht,walk,nextRank]
    · rw [(clock_join 2 _ _).2,h,c,(clock_join s _ _).2,hs,cs,ct];omega

theorem alternating_walk {n j : Nat} (dv : 2^(j+1) ∣ n+1) :
    walk j n=citer (2*j) n := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    obtain ⟨q,hq⟩ := dv
    rw [pow_succ, pow_succ] at hq
    have e : n+1 = 4*(2^j*q) := by rw [hq];ring
    have o : n%2=1 := by omega
    have se := seat n o
    have dj : 2^(j+1) ∣ rankSeat (n/2)+1 := by
      refine ⟨3*q,?_⟩
      rw [pow_succ,show 2^j*2*(3*q)=6*(2^j*q) by ring]
      omega
    have r : rankSeat (n/2)%2=1 := by omega
    have hit : citer 2 n=rankSeat (n/2) := by
      change collatz (collatz n)=_
      rw [collatz_odd o,collatz_even (by omega)]; omega
    rw [walk,nextRank,oddAnchor_odd r,ih dj,show 2*(j+1)=2+2*j by omega,
        (clock_join 2 _ _).1,hit]

theorem Route.append {H i j : Nat} {u v w : OddPeakState H}
    (p : Route i u v) (q : Route j v w) : Route (i+j) u w := by
  induction p with
  | nil => simpa using q
  | cons e _ ih => rw [Nat.succ_add]; exact .cons e (ih q)

theorem Route.flip {H i : Nat} {u v : OddPeakState H}
    (p : Route i u v) : Route i v u := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact ih.append (.cons e.symm (.nil _))

theorem rank_path_iff {H : Nat} {u v : OddPeakState H} :
    Relation.EqvGen RankEdge u v ↔ ∃ k, Route k u v := by
  constructor
  · intro h
    induction h with
    | rel _ _ e => exact ⟨1,.cons (.inl e) (.nil _)⟩
    | refl => exact ⟨0,.nil _⟩
    | symm _ _ _ ih => obtain ⟨k,p⟩ := ih; exact ⟨k,p.flip⟩
    | trans _ _ _ _ _ ih ij =>
      obtain ⟨i,p⟩ := ih
      obtain ⟨j,q⟩ := ij
      exact ⟨i+j,p.append q⟩
  · rintro ⟨k,p⟩
    induction p with
    | nil => exact .refl _
    | cons e _ ih =>
      refine .trans _ _ _ ?_ ih
      exact e.elim (fun h => .rel _ _ h) (fun h => .symm _ _ (.rel _ _ h))

theorem collatz_iff_pointwise_radius :
    (∀ n : Nat, 0<n → ∃ t, citer t n=1) ↔
    ∀ n : Nat, 1<n → ∃ (H k : Nat) (x : InverseClockChecker.PeakState H) (y : OddPeakState H),
      x.val=n ∧ y.val.val<n ∧ Route k (core x) y := by
  rw [reaches_one_iff_josephus_rank_coverage]
  constructor
  · intro h n hn
    obtain ⟨H,x,y,hx,hy,join⟩ := h n hn
    obtain ⟨k,p⟩ := rank_path_iff.mp join
    exact ⟨H,k,x,y,hx,hy,p⟩
  · intro h n hn
    obtain ⟨H,k,x,y,hx,hy,p⟩ := h n hn
    exact ⟨H,x,y,hx,hy,rank_path_iff.mpr ⟨k,p⟩⟩

theorem walk_exists (k x : Nat) (o : x%2=1) :
    ∃ H, ∀ h≥H, ∃ u v : OddPeakState h,
      u.val.val=x ∧ v.val.val=walk k x ∧ Route k u v := by
  induction k generalizing x with
  | zero =>
    refine ⟨x,fun h le => ?_⟩
    let u : OddPeakState h := ⟨⟨x,by omega,le⟩,o⟩
    exact ⟨u,u,rfl,rfl,.nil u⟩
  | succ k ih =>
    have e := seat x o
    have pos : 0<rankSeat (x/2) := by omega
    obtain ⟨H,path⟩ := ih (nextRank x) (oddAnchor_spec pos).2.2
    refine ⟨max H (2*rankSeat (x/2)),fun h le => ?_⟩
    obtain ⟨v,w,hv,hw,p⟩ := path h (by omega)
    let u : OddPeakState h := ⟨⟨x,by omega,by omega⟩,o⟩
    have edge : RankEdge u v := by
      refine ⟨x/2,by omega,?_,hv⟩
      change x=_
      rw [show 2*(x/2)+1=x by omega,oddAnchor_odd o]
    exact ⟨u,w,rfl,hw,.cons (.inl edge) p⟩

private theorem inverse_mod {m n : Nat} (co : m.Coprime n) :
    ∃ t, m*t ≡ 1 [MOD n] := by
  obtain ⟨r,h,g⟩ := Nat.chineseRemainder co 0 1
  obtain ⟨t,rfl⟩ := Nat.modEq_zero_iff_dvd.mp h
  exact ⟨t,g⟩

private theorem walk_succ (j x : Nat) : walk (j+1) x = nextRank (walk j x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => exact ih (nextRank x)

open Accelerated

/-- Undoing one halving preserves all powers of three. -/
theorem shield_double {x b d y : Nat} (h : Shield x b d y) :
    Shield x b d (2*y) := by
  obtain ⟨M,Z,eq,dv,lower,le⟩ := h
  have dz := (Nat.pow_le_pow_left (by decide : 2≤3) d).trans lower
  have e : 2^d*(2*y+1)+2^d=2*(M+Z) := by rw [← eq];ring
  refine ⟨2*M,2*Z-2^d,by omega,dvd_mul_of_dvd_right dv _,by omega,?_⟩
  have cmp := Nat.mul_le_mul_left x (Nat.sub_le (2*Z) (2^d))
  rw [Nat.mul_left_comm x 2] at cmp
  omega

theorem shield_anchor {x b d y : Nat} (pos : 0<y)
    (h : Shield x b d (oddAnchor y)) : Shield x b d y := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    rcases Nat.mod_two_eq_zero_or_one y with e|o
    · conv at h => arg 4; rw [oddAnchor,dite_eq_left ⟨pos,e⟩]
      have hd := shield_double (ih (y/2) (by omega) (by omega) h)
      rwa [show 2*(y/2)=y by omega] at hd
    · rwa [oddAnchor_odd o] at h

private theorem jump {n : Nat} (o : n%2=1) :
    nextRank n=oddAnchor (Tc n) ∧ 0<Tc n ∧ ¬3 ∣ Tc n := by
  unfold nextRank rankSeat JosephusW.jnext Tc
  rw [ite_eq_right (by omega : n%2≠0)]
  exact ⟨congrArg oddAnchor (by omega),by omega,by omega⟩

private theorem walk_odd (j w : Nat) (o : w%2=1) : walk j w % 2=1 := by
  induction j with
  | zero => exact o
  | succ j step =>
    rw [walk_succ,(jump step).1]
    exact (oddAnchor_spec (jump step).2.1).2.2

theorem shield_rank {x b d w : Nat} (o : w%2=1)
    (h : Shield x b d (walk b w)) : x ≤ w := by
  induction b generalizing w d with
  | zero => exact shield_lower h
  | succ b ih =>
    rw [walk_succ] at h
    have ow := walk_odd b w o
    rw [(jump ow).1] at h
    exact ih o (shield_back (shield_anchor (jump ow).2.1 h))

/-- A partner meeting an alternating prefix must spend more odd departures
than the prefix length plus the certified ternary valuation. -/
theorem partner_cost {x w i j v : Nat}
    (dy : 2^(i+1) ∣ x+1) (tri : 3^v ∣ x)
    (odd : w%2=1) (small : w<x) (hit : walk i x=walk j w) :
    i+v < j := by
  by_contra! low
  obtain ⟨q,hq⟩ := dvd_trans (Nat.pow_dvd_pow 2 (by omega : i ≤ i+1)) dy
  have pair := JnextC.citer_two_mul_odd_residue_quotient i x q ⟨q,hq⟩ hq
  apply Nat.not_le_of_lt small
  apply shield_rank (b:=j) (d:=i) odd
  refine ⟨3^i*x,3^i,?_,?_,le_rfl,by rw [Nat.mul_comm]⟩
  · rw [← hit,alternating_walk dy,pair,Nat.mul_left_comm,← hq,Nat.mul_add,Nat.mul_one]
  · apply dvd_trans (Nat.pow_dvd_pow 3 low)
    rw [pow_add]
    exact Nat.mul_dvd_mul_left _ tri

/-- A lower bound at every height, even with arbitrarily long runs of halvings. -/
theorem rank_distance_lower {x d v : Nat} (dy : 2^d ∣ x+1)
    (tri : 3^v ∣ x) (vp : 0<v) {H k : Nat} {u w : OddPeakState H}
    (start : u.val.val=x) (small : w.val.val<x) (path : Route k u w) :
    min d (v+3) ≤ k := by
  obtain ⟨i,j,len,hit⟩ := route_cut path
  rw [start] at hit
  by_contra! low
  have cost := partner_cost (dvd_trans (Nat.pow_dvd_pow 2 (by omega : i+1≤d)) dy)
    tri w.property small hit
  have iz : i=0 := by omega
  rw [iz,walk] at hit
  cases j with
  | zero => omega
  | succ j =>
    have e := jump (walk_odd j _ w.property)
    rw [walk_succ,e.1] at hit
    have three : 3 ∣ x := dvd_trans (Nat.pow_dvd_pow 3 (show 1≤v by omega)) tri
    rw [hit] at three
    exact odd_anchor_not_mod_three e.2.1 (by omega) (by omega)

/-- Enough clearance for the final shift, including the smallest positive q. -/
private theorem terminal_gap (k : Nat) :
    3^(k+2) + 2^(k+2) ≤ (2:Nat)^(k+2) * 2^(k+2) := by
  rw [← mul_pow]
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k+1+2=k+2+1 by omega,pow_succ,pow_succ (2:Nat),pow_succ (2*2:Nat)]
    omega

theorem block_drop {K x q : Nat} (hx : x+1=2^(K+2)*q)
    (dy : 2^(K+2) ∣ 3^(K+2)*q-1) : walk (K+2) x < x := by
  let D := 2^(K+2)
  let E := 3^(K+2)
  have qp : 0<q := by by_contra! h;rw [show q=0 by omega,Nat.mul_zero] at hx;omega
  have ey : 2≤E*q := by
    have e : 3^1 ≤ E := Nat.pow_le_pow_right (by decide : 0<(3:Nat)) (by omega : 1≤K+2)
    have := Nat.le_mul_of_pos_right E qp
    omega
  change D ∣ E*q-1 at dy
  have pair := JnextC.citer_two_mul_odd_residue_quotient (K+2) x q ⟨_,hx⟩ hx
  let y := citer (2*(K+2)) x
  change y+1=E*q at pair
  have yp : 0<y := by omega
  have walkEq : walk (K+2) x = oddAnchor y := by
    have div : 2^(K+1+1) ∣ x+1 := ⟨q,hx⟩
    rw [walk_succ,alternating_walk div]
    let z := citer (2*(K+1)) x
    have zz := JnextC.citer_two_mul_odd_residue_quotient (K+1) x (2*q)
      (dvd_trans (Nat.pow_dvd_pow 2 (by omega : K+1≤K+2)) div)
      (by rw [hx,pow_succ _ (K+1),Nat.mul_assoc])
    have o : z%2=1 := by change z+1=_ at zz;rw [Nat.mul_left_comm] at zz;omega
    have e := seat z o
    have yz : y=rankSeat (z/2) := by
      dsimp only [y]
      rw [show 2*(K+2)=2*(K+1)+2 by omega,(clock_join _ 2 _).1]
      change collatz (collatz z)=_
      rw [collatz_odd o,collatz_even (by omega)];omega
    rw [yz];rfl
  rw [walkEq]
  obtain ⟨t,ht⟩ := dy
  have yt : y=D*t := by omega
  have tp : 0<t := Nat.pos_of_ne_zero (by intro z; rw [z,Nat.mul_zero] at yt;omega)
  have reduce (i : Nat) : oddAnchor (2^i*t)=oddAnchor t := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',Nat.mul_assoc,oddAnchor_double (Nat.mul_pos (Nat.pow_pos (by decide)) tp),ih]
  rw [yt,show D=2^(K+2) from rfl,reduce]
  apply lt_of_le_of_lt (oddAnchor_spec tp).2.1
  apply Nat.lt_of_mul_lt_mul_left (a:=D)
  have hi := Nat.mul_le_mul_right q (terminal_gap K)
  change (E+D)*q ≤ D*D*q at hi
  rw [Nat.add_mul,Nat.mul_assoc D D q] at hi
  have xx : D*q=x+1 := hx.symm
  have dq : D ≤ D*q := Nat.le_mul_of_pos_right D qp
  rw [xx,Nat.mul_add D x 1,Nat.mul_one] at hi
  omega

/-- A pointwise, congruence-only certificate of exact distance.
The admissible height need not be minimal. -/
theorem exact_distance_of_residues {d x q : Nat} (hd : 4≤d)
    (hx : x+1=2^d*q) (tri : 3^(d-3) ∣ x) (shift : 2^d ∣ 3^d*q-1) :
    (∀ H, ∀ u v : OddPeakState H, u.val.val=x → v.val.val<x →
        ∀ k, Route k u v → d≤k) ∧
    (∃ H, ∀ h≥H, ∃ u v : OddPeakState h,
        u.val.val=x ∧ v.val.val<x ∧ Route d u v) := by
  have two : 2^d ∣ x+1 := ⟨q,hx⟩
  constructor
  · intro H u v start less k path
    have := rank_distance_lower two tri (by omega) start less path
    omega
  · have eo : 2^1 ∣ x+1 := dvd_trans (Nat.pow_dvd_pow 2 (by omega : 1≤d)) two
    rw [pow_one] at eo
    have drop : walk d x < x := by
      obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (show 2≤d by omega)
      rw [show d=k+2 by omega] at hx shift ⊢
      exact block_drop hx shift
    obtain ⟨H,hH⟩ := walk_exists d x (by omega)
    refine ⟨H,fun h le => ?_⟩
    obtain ⟨u,v,hu,hv,p⟩ := hH h le
    exact ⟨u,v,hu,hv ▸ drop,p⟩

/-- Choose the last odd jump to be followed by at least K+2 halvings.
This makes the lower bound non-vacuous without assuming convergence. -/
theorem build_seed (K N : Nat) :
    ∃ x, N<x ∧ 1<x ∧ 2^(K+2) ∣ x+1 ∧ 3^(3*(K+1)+1) ∣ x ∧
      walk (K+2) x < x := by
  let D := 2^(K+2)
  let E := 3^(K+2)
  let F := 3^(3*(K+1)+1)
  have dp : 0<D := Nat.pow_pos (by decide)
  have fp : 0<F := Nat.pow_pos (by decide)
  have ep : 0<E := Nat.pow_pos (by decide)
  have co : Nat.Coprime D F := Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3)
  obtain ⟨u,hu⟩ := inverse_mod co
  obtain ⟨v,hv⟩ := inverse_mod
    (show E.Coprime D from Nat.Coprime.pow _ _ (by decide : Nat.Coprime 3 2))
  obtain ⟨r,hr,hs⟩ := Nat.chineseRemainder co v u
  let q := r+D*F*(N+4)
  have qb : N+4≤q := by
    have := Nat.le_mul_of_pos_left (N+4) (Nat.mul_pos dp fp)
    dsimp [q];omega
  have eqd : q ≡ v [MOD D] := by
    have h : D ∣ D*F*(N+4) := ⟨_,Nat.mul_assoc _ _ _⟩
    exact (Nat.ModEq.add_left r (Nat.modEq_zero_iff_dvd.mpr h)).trans hr
  have eqf : q ≡ u [MOD F] := by
    have h : F ∣ D*F*(N+4) := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    exact (Nat.ModEq.add_left r (Nat.modEq_zero_iff_dvd.mpr h)).trans hs
  have dx := Nat.le_mul_of_pos_left q dp
  have ey := Nat.le_mul_of_pos_left q ep
  let x := D*q-1
  have hx : x+1 = 2^(K+2)*q := by change D*q-1+1=D*q;omega
  have fx : F ∣ x :=
    (Nat.modEq_iff_dvd' (by omega : 1≤D*q)).mp ((eqf.mul_left D).trans hu).symm
  have dy : D ∣ E*q-1 :=
    (Nat.modEq_iff_dvd' (by omega : 1≤E*q)).mp ((eqd.mul_left E).trans hv).symm
  refine ⟨x,by dsimp [x];omega,by dsimp [x];omega,⟨q,hx⟩,fx,?_⟩
  exact block_drop hx dy

/-- All paths to smaller vertices have length at least K+2 at every
height, and at a finite height a forward path attains this bound. -/
theorem exact_rank_distance (K N : Nat) :
    ∃ x : Nat, N<x ∧ 1<x ∧ x%2=1 ∧
      (∀ H, ∀ u v : OddPeakState H, u.val.val=x → v.val.val<x →
        ∀ k, Route k u v → K+2≤k) ∧
      (∃ H, ∀ h≥H, ∃ u v : OddPeakState h,
        u.val.val=x ∧ v.val.val<x ∧ Route (K+2) u v) := by
  obtain ⟨x,high,big,two,three,drop⟩ := build_seed K N
  have eo : 2^1 ∣ x+1 := dvd_trans (Nat.pow_dvd_pow 2 (by omega : 1≤K+2)) two
  rw [pow_one] at eo
  have odd : x%2=1 := by omega
  refine ⟨x,high,big,odd,?_,?_⟩
  · intro H u v start less k path
    by_contra! short
    obtain ⟨i,j,lim,hit⟩ := route_cut path
    have dy := dvd_trans (Nat.pow_dvd_pow 2 (by omega : i+1≤K+2)) two
    rw [start,alternating_walk dy] at hit
    by_cases early : i ≤ K
    · obtain ⟨t,eq,c⟩ := walk_clock j _ v.property
      rw [← eq] at hit
      have no := InverseClockChecker.boundedSmallerMeeting_false_iff x (2*K+1) (3*(K+1)-1)
      have reject := no.mpr (fun _ ha _ hb _ small =>
        no_early_meeting two three ha (by omega) small)
      exact InverseClockChecker.odd_budget_excluded_of_rejected reject
        (by omega : 2*i≤2*K+1) less (by omega : countOdd t v.val.val≤K+1) hit
    · rw [show j=0 by omega,walk] at hit
      have low : x≤citer (2*i) x := by
        obtain ⟨q,h⟩ := dvd_trans (Nat.pow_dvd_pow 2 (by omega : i ≤ i+1)) dy
        have pair := JnextC.citer_two_mul_odd_residue_quotient i x q ⟨q,h⟩ h
        have le := Nat.mul_le_mul_right q (Nat.pow_le_pow_left (by decide : 2≤3) i)
        omega
      omega
  · obtain ⟨H,hH⟩ := walk_exists (K+2) x odd
    refine ⟨H,fun h le => ?_⟩
    obtain ⟨u,v,hu,hv,p⟩ := hH h le
    exact ⟨u,v,hu,hv ▸ drop,p⟩

/-- With the terminal shift but without the ternary hypothesis,
a single reverse edge already reaches a smaller vertex. -/
theorem missing_three_example :
    527+1=2^4*33 ∧ 2^4 ∣ 3^4*33-1 ∧ ¬3 ∣ 527 ∧
    ∃ u v : OddPeakState 1054, u.val.val=527 ∧ v.val.val=351 ∧ Route 1 u v := by
  refine ⟨by decide,by decide,by decide,?_⟩
  let u : OddPeakState 1054 := ⟨⟨527,by decide,by decide⟩,by decide⟩
  let v : OddPeakState 1054 := ⟨⟨351,by decide,by decide⟩,by decide⟩
  have e : RankEdge v u := by
    refine ⟨175,by decide,?_,?_⟩
    · exact (oddAnchor_odd (n:=351) (by decide)).symm
    · rw [show rankSeat 175=527 by decide,oddAnchor_odd (by decide : 527%2=1)]
  exact ⟨u,v,rfl,rfl,.cons (.inr e) (.nil _)⟩

/-- Without the terminal shift the lower bound at d=4 survives,
but its attainment fails even at arbitrary height. -/
theorem missing_shift_example :
    63+1=2^4*4 ∧ 3 ∣ 63 ∧ ¬2^4 ∣ 3^4*4-1 ∧
    ∀ H, ∀ u v : OddPeakState H, u.val.val=63 → v.val.val<63 →
      ∀ k, Route k u v → 5≤k := by
  refine ⟨by decide,by decide,by decide,?_⟩
  intro H u v start less k path
  exact rank_distance_lower (d:=5) (v:=2) (x:=63) (by decide) (by decide)
    (by decide) start less path

/-- At the last protected inverse odd step the remainder is a positive
multiple of three. This doubles the lower bound on the predecessor. -/
private theorem double_floor {x b d w : Nat} (o : w%2=1) (db : d≤b)
    (h : Shield x (b+1) d (walk (b+1) w)) : 2*x+1 ≤ w := by
  induction b generalizing d with
  | zero =>
    have o1 := o
    rw [show d=0 by omega,walk_succ,walk,(jump o1).1] at h
    obtain ⟨M,Z,eq,dv,floor,le⟩ := shield_anchor (jump o1).2.1 h
    simp only [pow_zero,one_mul] at eq dv floor
    have rel : 3*(w + 1)=2*(Tc (w)+1) := by
      rw [Tc,ite_eq_right (by omega : w%2≠0)]
      omega
    have z : 3≤Z := by omega
    have big := (Nat.mul_le_mul_left x z).trans le
    rw [Nat.mul_comm x 3] at big
    omega
  | succ b ih =>
    have ow := walk_odd (b+1) w o
    rw [walk_succ,(jump ow).1] at h
    exact ih (by omega : d-1≤b) (shield_back (shield_anchor (jump ow).2.1 h))

theorem partner_cost_extra {x w i j v : Nat}
    (dy : 2^(i+1) ∣ x+1) (tri : 3^v ∣ x) (vp : 0<v)
    (odd : w%2=1) (small : w<x) (hit : walk i x=walk j w) :
    i+v+1 < j := by
  have cost := partner_cost dy tri odd small hit
  by_contra! low
  obtain ⟨q,hq⟩ := dvd_trans (Nat.pow_dvd_pow 2 (by omega : i ≤ i+1)) dy
  have pair := JnextC.citer_two_mul_odd_residue_quotient i x q ⟨q,hq⟩ hq
  have sh : Shield x (i+v-1+1) i (walk j w) := by
    refine ⟨3^i*x,3^i,?_,?_,le_rfl,by rw [Nat.mul_comm]⟩
    · rw [← hit,alternating_walk dy,pair,Nat.mul_left_comm,
      ← hq,Nat.mul_add,Nat.mul_one]
    · rw [show i+v-1+1=i+v by omega,pow_add]
      exact Nat.mul_dvd_mul_left _ tri
  have upper (a : Nat) (o : a%2=1) : 2*nextRank a ≤ 3*a+1 := by
    rw [(jump o).1]
    have le := (oddAnchor_spec (jump o).2.1).2.1
    rw [Tc,ite_eq_right (by omega : a%2≠0)] at le ⊢
    omega
  have up := upper w odd
  rw [show j=i+v-1+2 by omega] at sh
  rw [walk] at sh
  have big := double_floor (walk_odd 1 w odd) (by omega : i ≤ i+v-1) sh
  change 2*x+1 ≤ nextRank w at big
  omega

/-- A distinct preimage must use at least two extra halvings. -/
private theorem side {x a v : Nat} (ox : x%2=1) (oa : a%2=1)
    (dy : 4 ∣ x+1) (tri : 3^v ∣ x) (neq : a≠x)
    (hit : nextRank x=nextRank a) : Shield (2*x) v 0 a := by
  have tx : 2*Tc x=3*x+1 := by rw [Tc,ite_eq_right (by omega : x%2≠0)];omega
  have ta : 2*Tc a=3*a+1 := by rw [Tc,ite_eq_right (by omega : a%2≠0)];omega
  rw [(jump ox).1,oddAnchor_odd (by omega : Tc x%2=1),(jump oa).1] at hit
  have expand (n : Nat) (pos : 0<n) (e : Tc x=oddAnchor n)
      (ne : n≠Tc x) (ne2 : n≠2*Tc x) : Shield (2*x) (v+1) 1 n := by
    have reconstruct (m : Nat) (p : 0<m) : ∃ k, m=2^k*oddAnchor m := by
      induction m using Nat.strongRecOn with
      | ind m ih =>
        rcases Nat.mod_two_eq_zero_or_one m with h|h
        · obtain ⟨k,hk⟩ := ih (m/2) (by omega) (by omega)
          refine ⟨k+1,?_⟩
          rw [oddAnchor,dite_eq_left ⟨p,h⟩,pow_succ',Nat.mul_assoc,← hk]
          omega
        · exact ⟨0,by rw [oddAnchor_odd h];simp⟩
    obtain ⟨k,hk⟩ := reconstruct n pos
    rw [← e] at hk
    have base : Shield (2*x) (v+1) 1 (4*Tc x) := by
      refine ⟨12*x,6,by norm_num;omega,?_,by decide,by omega⟩
      obtain ⟨r,hr⟩ := tri
      exact ⟨4*r,by rw [hr,pow_succ];ring⟩
    have lift (k : Nat) : Shield (2*x) (v+1) 1 (2^k*(4*Tc x)) := by
      induction k with
      | zero => simpa using base
      | succ k ih => rw [pow_succ',Nat.mul_assoc];exact shield_double ih
    match k with
    | 0 => simp at hk;contradiction
    | 1 => simp at hk;contradiction
    | k+2 => rw [hk,pow_add,Nat.mul_assoc];exact lift k
  exact shield_back (expand _ (jump oa).2.1 hit (by omega) (by omega))

private theorem one_jump_cost {x w v j : Nat} (dy : 4 ∣ x+1)
    (tri : 3^v ∣ x) (vp : 0<v) (o : w%2=1) (small : w<x)
    (hit : walk 1 x = walk j w) : v+5≤j := by
  have cost := partner_cost_extra dy tri vp o small hit
  by_contra! low
  have eq : j=(j-1)+1 := by omega
  rw [eq,walk_succ (j-1)] at hit
  have nt : ¬3 ∣ walk (j-1) w := by
    rw [show j-1=j-2+1 by omega,walk_succ,(jump (walk_odd (j-2) w o)).1]
    have h := jump (walk_odd (j-2) w o)
    have := odd_anchor_not_mod_three h.2.1 (by omega)
    omega
  have tx : 3 ∣ x := dvd_trans (Nat.pow_dvd_pow 3 (show 1≤v by omega)) tri
  have h := side (by omega : x%2=1) (walk_odd (j-1) w o) dy tri (by omega) hit
  have up (n : Nat) : 2*walk (n+1) w ≤ 3*walk n w+1 := by
    have p := walk_odd n w o
    rw [walk_succ,(jump p).1]
    have le := (oddAnchor_spec (jump p).2.1).2.1
    rw [Tc,ite_eq_right (by omega : walk n w%2≠0)] at le ⊢
    omega
  have u := up 0
  change 2*walk 1 w ≤ 3*w+1 at u
  have u1 : 2*walk 2 w ≤ 3*walk 1 w+1 := up 1
  have u2 : 2*walk 3 w ≤ 3*walk 2 w+1 := up 2
  have shift (a b : Nat) : walk (a+b) w = walk a (walk b w) := by
    induction a with
    | zero => simp [walk]
    | succ a ih => rw [Nat.succ_add,walk_succ,ih,walk_succ]
  rw [show j-1=(v-1+1)+(j-v-1) by omega,shift,show v=v-1+1 by omega] at h
  have big := double_floor (walk_odd _ w o) (by omega : 0≤v-1) h
  rcases (show j-v-1=2 ∨ j-v-1=3 by omega) with a|a <;> rw [show v-1+1=v by omega,a] at big <;> omega

/-- If the ternary valuation is large enough, every endpoint below x within
the budget must be the forward endpoint, independently of the height. -/
theorem forced_endpoint {x d v : Nat} (dy : 2^d ∣ x+1)
    (tri : 3^v ∣ x) (vp : 0<v) (bound : d≤v+5)
    {H k : Nat} {u w : OddPeakState H} (start : u.val.val=x)
    (small : w.val.val<x) (path : Route k u w) (lim : k≤d) :
    k=d ∧ walk d x=w.val.val := by
  obtain ⟨i,j,len,hit⟩ := route_cut path
  rw [start] at hit
  by_cases hi : d ≤ i
  · rw [show i=d by omega,show j=0 by omega,walk] at hit
    exact ⟨by omega,hit⟩
  have cost := partner_cost_extra (dvd_trans (Nat.pow_dvd_pow 2 (by omega : i+1≤d)) dy)
    tri vp w.property small hit
  by_cases one : i=1
  · subst i
    have := one_jump_cost (dvd_trans (Nat.pow_dvd_pow 2 (by omega : 2≤d)) dy) tri vp w.property small hit
    omega
  rw [show i=0 by omega,walk] at hit
  cases j with
  | zero => omega
  | succ j =>
    have e := jump (walk_odd j _ w.property)
    rw [walk_succ,e.1] at hit
    have three : 3 ∣ x := dvd_trans (Nat.pow_dvd_pow 3 (show 1≤v by omega)) tri
    rw [hit] at three
    exact False.elim (odd_anchor_not_mod_three e.2.1 (by omega) (by omega))

theorem within_budget_iff {x d v : Nat} (dy : 2^d ∣ x+1)
    (tri : 3^v ∣ x) (vp : 0<v) (bound : d≤v+5) (dp : 0<d) :
    (∃ H k, ∃ u w : OddPeakState H, u.val.val=x ∧ w.val.val<x ∧
      Route k u w ∧ k≤d) ↔ walk d x < x := by
  constructor
  · rintro ⟨_,_,u,w,start,small,path,lim⟩
    rwa [(forced_endpoint dy tri vp bound start small path lim).2]
  · intro drop
    have eo : 2^1 ∣ x+1 := dvd_trans (Nat.pow_dvd_pow 2 dp) dy
    rw [pow_one] at eo
    obtain ⟨H,hH⟩ := walk_exists d x (by omega)
    obtain ⟨u,w,hu,hw,p⟩ := hH H le_rfl
    exact ⟨H,d,u,w,hu,hw ▸ drop,p,le_rfl⟩


theorem extended_lower {x d v : Nat} (dy : 2^d ∣ x+1)
    (tri : 3^v ∣ x) (vp : 0<v) {H k : Nat} {u w : OddPeakState H}
    (start : u.val.val=x) (small : w.val.val<x) (path : Route k u w) :
    min d (v+6) ≤ k := by
  by_contra! short
  have h := forced_endpoint (dvd_trans (Nat.pow_dvd_pow 2 (by omega : k≤d)) dy)
    tri vp (by omega) start small path le_rfl
  have big := partner_cost_extra (i:=k) (j:=0)
    (dvd_trans (Nat.pow_dvd_pow 2 (by omega : k+1≤d)) dy) tri vp w.property small h.2
  omega

theorem five_step_comparison :
    (∃ H k, ∃ u w : OddPeakState H, u.val.val=351 ∧ w.val.val<351 ∧
      Route k u w ∧ k≤5) ∧ ¬(2^5 ∣ 3^5*11-1) ∧
    ¬(∃ H k, ∃ u w : OddPeakState H, u.val.val=1215 ∧ w.val.val<1215 ∧
      Route k u w ∧ k≤5) := by
  rw [within_budget_iff (x:=351) (d:=5) (v:=3) (by decide) (by decide)
        (by decide) (by decide) (by decide),
      within_budget_iff (x:=1215) (d:=5) (v:=3) (by decide) (by decide)
        (by decide) (by decide) (by decide)]
  decide +kernel

/-- Six edges never suffice here. Seven suffice at all large heights. -/
theorem seven_step_comparison :
    (∀ H, ∀ u w : OddPeakState H, u.val.val=4479 → w.val.val<4479 →
      ∀ k, Route k u w → 7≤k) ∧
    (∃ H, ∀ h≥H, ∃ u w : OddPeakState h,
      u.val.val=4479 ∧ w.val.val<4479 ∧ Route 7 u w) := by
  constructor
  · intro H u w start small k path
    exact extended_lower (x:=4479) (d:=7) (v:=1) (by decide) (by decide)
      (by decide) start small path
  · have drop := block_drop (K:=5) (x:=4479) (q:=35) (by decide) (by decide)
    obtain ⟨H,hH⟩ := walk_exists 7 4479 (by decide)
    refine ⟨H,fun h le => ?_⟩
    obtain ⟨u,w,hu,hw,p⟩ := hH h le
    exact ⟨u,w,hu,hw ▸ drop,p⟩

private theorem unit_step (k : Nat) :
    ∃ e a : Nat, 2^e = 1 + 3^(k+1)*a ∧ a%3=1 := by
  induction k with
  | zero => exact ⟨2,1,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨e,a,h,ha⟩ := ih
    refine ⟨e*3,a+3*(3^k*a^2+3^(2*k)*a^3),?_,by omega⟩
    rw [pow_mul,h,pow_succ,pow_succ,show 2*k=k+k by omega,pow_add]
    ring

private theorem lift_digit (k z t : Nat) (hz : z%3≠0) :
    ∃ e r, z*2^e + 3^(k+1)*t = z + 3^(k+1+1)*r := by
  obtain ⟨e,a,h,ha⟩ := unit_step k
  let m := 3^(k+1)
  have dm : m%3=0 := by dsimp [m];rw [pow_succ];omega
  have h1 : z*a%3=z%3 := by rw [Nat.mul_mod,ha,mul_one,Nat.mod_mod]
  have h2 : (z*a*(2+m*a))%3=(z%3*2)%3 := by
    rw [Nat.mul_mod,h1,show (2+m*a)%3=2 by rw [Nat.add_mod,Nat.mul_mod,dm,zero_mul];decide]
  have cases : t%3=0 ∨ (t+z*a)%3=0 ∨ (t+z*a*(2+m*a))%3=0 := by
    rw [Nat.add_mod t (z*a),Nat.add_mod t (z*a*(2+m*a)),h1,h2]
    rcases (show z%3=1 ∨ z%3=2 by omega) with a|a <;>
      rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with b|b|b <;>
      rw [a,b] <;> decide
  rw [pow_succ 3 (k+1)]
  rcases cases with c|c|c
  · refine ⟨0,t/3,?_⟩
    rw [pow_zero,mul_one,Nat.mul_assoc,show 3*(t/3)=t by omega]
  · refine ⟨e,(t+z*a)/3,?_⟩
    rw [h,Nat.mul_assoc (3^(k+1)) 3,show 3*((t+z*a)/3)=t+z*a by omega]
    ring
  · refine ⟨e+e,(t+z*a*(2+m*a))/3,?_⟩
    rw [pow_add,h,Nat.mul_assoc (3^(k+1)) 3,
        show 3*((t+z*a*(2+m*a))/3)=t+z*a*(2+m*a) by omega]
    dsimp [m]
    ring

private theorem two_unit (k : Nat) : 2^k%3≠0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ,Nat.mul_mod]
    rcases (show 2^k%3=1 ∨ 2^k%3=2 by omega) with a|a <;> rw [a] <;> decide

private theorem adjust (z c k : Nat) (hz : z%3≠0) (hc : c%3≠0) :
    ∃ e, 3^(k+1) ∣ z*2^e+c := by
  induction k with
  | zero =>
    by_cases h : (z+c)%3=0
    · exact ⟨0,by simp;omega⟩
    · refine ⟨1,?_⟩
      rw [pow_one,pow_one,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod]
      rw [Nat.add_mod] at h
      rcases (show z%3=1 ∨ z%3=2 by omega) with a|a <;>
        rcases (show c%3=1 ∨ c%3=2 by omega) with b|b <;> rw [a,b] at h ⊢ <;> omega
  | succ k ih =>
    obtain ⟨e,t,ht⟩ := ih
    have he := two_unit e
    have hu : z*2^e%3≠0 := by
      rw [Nat.mul_mod]
      rcases (show z%3=1 ∨ z%3=2 by omega) with a|a <;>
        rcases (show 2^e%3=1 ∨ 2^e%3=2 by omega) with b|b <;> rw [a,b] <;> decide
    obtain ⟨f,r,hr⟩ := lift_digit k _ t hu
    refine ⟨e+f,r,?_⟩
    rw [pow_add,← Nat.mul_assoc]
    omega

/-- Tune the extra halvings to prescribe the terminal odd value and the
ternary divisibility of the start simultaneously. -/
theorem prescribe (d v y : Nat) (hd : 0<d) (hy : y%3≠0) :
    ∃ q e, 3^d*q=2^d*(2^e*y)+1 ∧ 3^v ∣ 2^d*q-1 := by
  let D := 2^d
  let E := 3^d
  let F := 3^v
  have ep : 0<E := Nat.pow_pos (by decide)
  have fp : 0<F := Nat.pow_pos (by decide)
  have dp : 0<D := Nat.pow_pos (by decide)
  have low : E ≤ E*F := Nat.le_mul_of_pos_right E fp
  have em : 3 ∣ E := dvd_trans (Nat.pow_dvd_pow 3 (show 1≤d by omega)) (dvd_refl _)
  have fm := dvd_mul_of_dvd_left em F
  have du : D%3≠0 := two_unit d
  have zu : (D*D*y)%3≠0 := by
    rw [Nat.mul_mod,Nat.mul_mod D D]
    rcases (show D%3=1 ∨ D%3=2 by omega) with a|a <;>
      rcases (show y%3=1 ∨ y%3=2 by omega) with b|b <;> rw [a,b] <;> decide
  obtain ⟨e,h⟩ := adjust (D*D*y) (D+E*F-E) (d+v-1) zu (by omega)
  rw [show d+v-1+1=d+v by omega,pow_add] at h
  let t := D*(2^e*y)+1
  have eq : D*t=D*D*y*2^e+D := by dsimp [t]; ring
  have top : E ≤ D*t := by
    have b : E ≤ D*D := by
      dsimp [E,D];rw [← mul_pow];exact Nat.pow_le_pow_left (by decide) _
    have z := Nat.le_mul_of_pos_right (D*D) (show 0<y by omega)
    have := Nat.le_mul_of_pos_right (D*D*y) (show 0<2^e by exact Nat.pow_pos (by decide))
    omega
  have div : E*F ∣ D*t-E := by
    have eq' : D*t-E+E*F=D*D*y*2^e+(D+E*F-E) := by omega
    exact (Nat.dvd_add_iff_left (dvd_refl (E*F))).mpr (eq' ▸ h)
  have dt : E ∣ D*t := by
    have h' := dvd_trans (dvd_mul_right E F) div
    have := Nat.dvd_add h' (dvd_refl E)
    rwa [Nat.sub_add_cancel top] at this
  have co : Nat.Coprime E D := Nat.Coprime.pow _ _ (by decide : Nat.Coprime 3 2)
  obtain ⟨q,hq⟩ := co.dvd_of_dvd_mul_left dt
  refine ⟨q,e,hq.symm,?_⟩
  rw [hq,show D*(E*q)-E=E*(D*q-1) by rw [Nat.mul_sub,Nat.mul_one,Nat.mul_left_comm]] at div
  exact Nat.dvd_of_mul_dvd_mul_left ep div

open CollatzBridgeNoMeet

private theorem endpoint {K x q t : Nat} (hx : x+1=2^(K+2)*q)
    (ht : 3^(K+2)*q=t+1) (pos : 0<t) : walk (K+2) x=oddAnchor t := by
  let E := 3^(K+2)
  have ey : 2≤E*q := by change 2≤3^(K+2)*q;omega
  have pair := JnextC.citer_two_mul_odd_residue_quotient (K+2) x q ⟨_,hx⟩ hx
  let y := citer (2*(K+2)) x
  change y+1=E*q at pair
  have yp : 0<y := by omega
  have walkEq : walk (K+2) x = oddAnchor y := by
    have div : 2^(K+1+1) ∣ x+1 := ⟨q,hx⟩
    rw [walk_succ,alternating_walk div]
    let z := citer (2*(K+1)) x
    have zz := JnextC.citer_two_mul_odd_residue_quotient (K+1) x (2*q)
      (dvd_trans (Nat.pow_dvd_pow 2 (by omega : K+1≤K+2)) div)
      (by rw [hx,pow_succ _ (K+1),Nat.mul_assoc])
    have o : z%2=1 := by change z+1=_ at zz;rw [Nat.mul_left_comm] at zz;omega

    have seat : 2*rankSeat (z/2)=3*z+1 := by unfold rankSeat JosephusW.jnext;omega
    have yz : y=rankSeat (z/2) := by
      dsimp only [y]
      rw [show 2*(K+2)=2*(K+1)+2 by omega,(clock_join _ 2 _).1]
      change collatz (collatz z)=_
      rw [collatz_odd o,collatz_even (by omega)];omega
    rw [yz];rfl
  have yt : y=t := by change 3^(K+2)*q=t+1 at ht;dsimp [E] at pair;omega
  rwa [yt] at walkEq

/-- The endpoint is supplied before choosing the seed. -/
theorem prescribed_distance (K y : Nat) (oy : y%2=1) (hy : y%3≠0) :
    ∃ x, (∃ q, x+1=2^(K+2)*q ∧ 3^(K+2) ∣ x ∧ 2^(K+2) ∣ 3^(K+2)*q-1) ∧
      y<x ∧ x%2=1 ∧ walk (K+2) x=y ∧
      ((∃ t, citer t x=1) ↔ (∃ t, citer t y=1)) ∧
      (∀ H, ∀ u w : OddPeakState H, u.val.val=x → w.val.val<x →
          ∀ k, Route k u w → K+2≤k) ∧
      (∃ H, ∀ h≥H, ∃ u w : OddPeakState h,
        u.val.val=x ∧ w.val.val=y ∧ Route (K+2) u w) := by
  obtain ⟨q,e,eq,div⟩ := prescribe (K+2) (K+2) y (by omega) hy
  have qp : 0<q := by by_contra! z;rw [show q=0 by omega,Nat.mul_zero] at eq;omega
  let x := 2^(K+2)*q-1
  have hx : x+1=2^(K+2)*q := Nat.sub_add_cancel (Nat.mul_pos (Nat.pow_pos (by decide)) qp)
  have dy : 2^(K+2) ∣ x+1 := ⟨q,hx⟩
  have eo : 2^1 ∣ x+1 := dvd_trans (Nat.pow_dvd_pow 2 (by omega : 1≤K+2)) dy
  rw [pow_one] at eo
  have ox : x%2=1 := by omega
  have yp : 0<y := by omega
  have red (k : Nat) : oddAnchor (2^k*y)=y := by
    induction k with
    | zero => simpa using oddAnchor_odd oy
    | succ k ih =>
      rw [pow_succ',Nat.mul_assoc,oddAnchor_double (by positivity),ih]
  have endpt := endpoint hx eq (by positivity)
  rw [← Nat.mul_assoc,← pow_add,red] at endpt
  have small := block_drop hx (show 2^(K+2) ∣ 3^(K+2)*q-1 from ⟨_,by rw [eq,Nat.add_sub_cancel]⟩)
  rw [endpt] at small
  refine ⟨x,⟨q,hx,div,⟨_,by rw [eq,Nat.add_sub_cancel]⟩⟩,small,ox,endpt,?_,?_,?_⟩
  · obtain ⟨s,hs,_⟩ := walk_clock (K+2) x ox
    rw [endpt] at hs
    exact ⟨reaches_one_of_common_iterate y x 0 s hs.symm,
      reaches_one_of_common_iterate x y s 0 hs⟩
  · intro H u w start less k path
    have := rank_distance_lower dy div (by omega) start less path
    omega
  · obtain ⟨H,hH⟩ := walk_exists (K+2) x ox
    refine ⟨H,fun h le => ?_⟩
    obtain ⟨u,w,hu,hw,p⟩ := hH h le
    exact ⟨u,w,hu,hw.trans endpt,p⟩

def ExactDistance (d x : Nat) : Prop :=
  (∀ H, ∀ u w : OddPeakState H, u.val.val=x → w.val.val<x →
    ∀ k, Route k u w → d≤k) ∧
  (∃ H, ∀ h≥H, ∃ u w : OddPeakState h,
    u.val.val=x ∧ w.val.val<x ∧ Route d u w)

/-- For each fixed distance at least two, convergence on the indicated
congruence class alone is equivalent to convergence everywhere. -/
theorem all_iff_fixed_residues (K : Nat) :
    (∀ n : Nat, 0<n → ∃ t, citer t n=1) ↔
    ∀ x q : Nat, x+1=2^(K+2)*q → 3^(K+2) ∣ x → 2^(K+2) ∣ 3^(K+2)*q-1 → ∃ t, citer t x=1 := by
  constructor
  · intro h x q hx _ _
    have : 2 ∣ x+1 := dvd_trans (Nat.pow_dvd_pow 2 (by omega : 1≤K+2)) (show 2^(K+2) ∣ x+1 from ⟨q,hx⟩)
    exact h x (by omega)
  · intro h n pos
    obtain ⟨s,hs,_⟩ := to_anchor_clock n pos
    let a := oddAnchor n
    have oa : a%2=1 := (oddAnchor_spec pos).2.2
    obtain ⟨t,ht,_⟩ := walk_clock 1 a oa
    let y := walk 1 a
    have yp : 0<rankSeat (a/2) := by unfold rankSeat JosephusW.jnext;omega
    have oy : y%2=1 := (oddAnchor_spec yp).2.2
    have ny : y%3≠0 := odd_anchor_not_mod_three yp (by unfold rankSeat JosephusW.jnext;omega)
    obtain ⟨x,⟨q,hx,div,shift⟩,_,_,_,transfer,_,_⟩ := prescribed_distance K y oy ny
    have conv := transfer.mp (h x q hx div shift)
    exact reaches_one_of_common_iterate n a s 0 hs
      (reaches_one_of_common_iterate a y t 0 ht conv)


theorem exact_of_fixed_residues (K x q : Nat) (hx : x+1=2^(K+2)*q)
    (div : 3^(K+2) ∣ x) (shift : 2^(K+2) ∣ 3^(K+2)*q-1) :
    x%2=1 ∧ ExactDistance (K+2) x := by
  have dy : 2^(K+2) ∣ x+1 := ⟨_,hx⟩
  have eo : 2 ∣ x+1 := dvd_trans (Nat.pow_dvd_pow 2 (by omega : 1≤K+2)) dy
  refine ⟨by omega,?_,?_⟩
  · intro H u w start less k path
    have := rank_distance_lower dy div (by omega) start less path
    omega
  · obtain ⟨H,hH⟩ := walk_exists (K+2) x (by omega)
    refine ⟨H,fun h le => ?_⟩
    obtain ⟨u,w,hu,hw,p⟩ := hH h le
    exact ⟨u,w,hu,hw ▸ block_drop hx shift,p⟩

theorem all_iff_fixed_distance (K : Nat) :
    (∀ n : Nat, 0<n → ∃ t, citer t n=1) ↔
    ∀ x : Nat, x%2=1 → ExactDistance (K+2) x → ∃ t, citer t x=1 := by
  constructor
  · intro h x o _
    exact h x (by omega)
  · intro h
    apply (all_iff_fixed_residues K).mpr
    intro x q hx div shift
    obtain ⟨o,ex⟩ := exact_of_fixed_residues K x q hx div shift
    exact h x o ex

theorem all_iff_144_99 :
    (∀ n : Nat, 0<n → ∃ t, citer t n=1) ↔
    ∀ k : Nat, ∃ t, citer t (144*k+99)=1 := by
  constructor
  · exact fun h k => h _ (by omega)
  · intro h
    apply (all_iff_fixed_residues 0).mpr
    intro x q hx div shift
    norm_num at hx div shift
    rw [show x=144*(x/144)+99 by omega]
    exact h _

end MeetingBarrier

namespace ReturnIndex
open CollatzIterate CollatzBridgeNoMeet MeetingBarrier

def Y (k : Nat) := 81*k+56

/-- b initial halvings, one odd step and s-b final halvings. -/
def Link (l z : Nat) := ∃ s b : Nat, b<s ∧ s≤34 ∧ 3*Y l+2^b=2^s*z

def Return (k t : Nat) := citer t (Y k)=1 ∨
  ∃ l<k, Link l (citer t (Y k))

private theorem residues : ∀ r : Fin 81, r.val%3≠0 →
    ∃ e : Fin 54, (2^e.val*r.val)%81=56 := by
  decide +kernel

theorem lift_bound (z : Nat) (hz : z%3≠0) :
    ∃ e l : Nat, e<54 ∧ 2^e*z=Y l := by
  obtain ⟨e,h⟩ := residues ⟨z%81,by omega⟩ (by simp;omega)
  change (2^e.val*(z%81))%81=56 at h
  rw [Nat.mul_mod_mod] at h
  exact ⟨e.val,2^e.val*z/81,e.isLt,by unfold Y;omega⟩

theorem doubling_sharp : ∀ e : Fin 53, (2^e.val*31)%81≠56 := by decide +kernel

private theorem six (k : Nat) : citer 6 (144*k+99)=Y k := by
  have h := JnextC.citer_two_mul_odd_residue_quotient 2 (144*k+99) (36*k+25)
    (by norm_num;omega) (by norm_num;omega)
  norm_num at h
  change collatz (collatz (citer 4 (144*k+99)))=_
  rw [collatz_even (by omega : citer 4 (144*k+99)%2=0),collatz_even (by omega)]
  unfold Y
  omega

private theorem halve (e z : Nat) : citer e (2^e*z)=z := by
  induction e with
  | zero => simp [citer]
  | succ e ih =>
    rw [pow_succ',Nat.mul_assoc,citer,citer_comm,collatz_even (by omega),
      show 2*(2^e*z)/2=2^e*z by omega,ih]

theorem valid {l z : Nat} (hz : z%3≠0) (h : Link l z) :
    ∃ t≤35, citer t (Y l)=z := by
  obtain ⟨s,b,lt,lim,link⟩ := h
  let a := s-b
  have ap : 0<a := by dsimp [a];omega
  have pow : 2^s*z=2^b*(2^a*z) := by rw [← Nat.mul_assoc,← pow_add,show b+a=s by dsimp [a];omega]
  have even : 2 ∣ 2^a*z :=
    dvd_trans (Nat.pow_dvd_pow 2 (show 1≤a from ap)) (dvd_mul_right _ _)
  have cp : Nat.Coprime 3 (2^b) := Nat.Coprime.pow_right b (by decide : Nat.Coprime 3 2)
  have div : 3 ∣ 2^a*z-1 := by
    apply cp.dvd_of_dvd_mul_left
    rw [Nat.mul_sub,← pow,Nat.mul_one,← link,Nat.add_sub_cancel]
    exact dvd_mul_right _ _
  obtain ⟨w,hw⟩ := div
  have pos := Nat.mul_pos (show 0<2^a by positivity) (show 0<z by omega)
  have rel : 3*w+1=2^a*z := by omega
  have src : Y l=2^b*w := by
    rw [pow,← rel,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (2^b) 3] at link
    omega
  refine ⟨s+1,by omega,?_⟩
  have step : collatz w=2^a*z := by rw [collatz_odd (by omega),rel]
  rw [show s+1=(a+1)+b by dsimp [a];omega,CollatzBridgeSuff.cadd,src,halve,citer,citer_comm,step,halve]


theorem criterion :
    (∀ n : Nat, 0<n → ∃ t, citer t n=1) ↔ ∀ k, ∃ t, Return k t := by
  constructor
  · intro h k
    obtain ⟨t,ht⟩ := h (Y k) (by unfold Y;omega)
    exact ⟨t,.inl ht⟩
  · intro h
    apply all_iff_144_99.mpr
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      apply reaches_one_of_common_iterate _ (Y k) 6 0 (six k)
      obtain ⟨t,done|⟨l,lt,link⟩⟩ := h k
      · exact ⟨t,done⟩
      · obtain ⟨e,_,eq⟩ := valid (citer_preserves_not_mod_three t (Y k) (by unfold Y;omega)) link
        apply reaches_one_of_common_iterate _ (Y l) t e eq.symm
        exact reaches_one_of_common_iterate _ _ 0 6 (six l).symm (ih l lt)

/-- No fixed waiting time covers even a tail of this progression. -/
theorem explicit_wait (B N : Nat) : let k := (2^(54*(B+1))*(81*(N+1)+57)-1)/81; N<k ∧ ∀ t≤B, ¬Return k t := by
  let M := 54*(B+1)
  let x := 2^M*(81*(N+1)+57)-1
  have pp : 0<2^M := by positivity
  have eq : x+1=2^M*(81*(N+1)+57) := Nat.sub_add_cancel (Nat.mul_pos pp (by omega))
  have hm : 2^M ≡ 1 [MOD 81] := by
    rw [show M=54*(B+1) by rfl,pow_mul]
    simpa using (show 2^54 ≡ 1 [MOD 81] by decide).pow (B+1)
  have mx : x%81=56 := by
    have m := hm.mul_right (81*(N+1)+57)
    rw [← eq,one_mul] at m
    unfold Nat.ModEq at m
    omega
  have low := Nat.le_mul_of_pos_left (81*(N+1)+57) pp
  change N<x/81 ∧ ∀ t≤B, ¬Return (x/81) t; refine ⟨by omega,?_⟩
  have y : Y (x/81)=x := by unfold Y;omega
  have pair (j : Nat) (lj : j≤B) :
      x≤citer (2*j) x ∧ citer (2*j) x%2=1 := by
    have div : 2^(j+1) ∣ x+1 := by
      rw [eq]
      exact dvd_trans (Nat.pow_dvd_pow 2 (by dsimp [M];omega : j+1≤M)) (dvd_mul_right _ _)
    obtain ⟨q,hq⟩ := div
    rw [pow_succ,Nat.mul_assoc] at hq
    have p := JnextC.citer_two_mul_odd_residue_quotient j x (2*q) ⟨_,hq⟩ hq
    have cmp := Nat.mul_le_mul_right (2*q) (Nat.pow_le_pow_left (by decide : 2≤3) j)
    rw [← hq,← p] at cmp
    rw [Nat.mul_left_comm] at p
    omega
  intro t lt
  obtain ⟨le,o⟩ := pair (t/2) (by omega)
  have up : citer t x=x ∨ 3*x+1≤2*citer t x := by
    rcases Nat.mod_two_eq_zero_or_one t with ev|od
    · rw [show t=2*(t/2) by omega]
      by_cases z : t/2=0
      · rw [z];exact .inl rfl
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero z
      obtain ⟨lower,odd⟩ := pair j (by omega)
      rw [hj,show 2*(j+1)=2*j+1+1 by omega,citer,citer,collatz_odd odd,collatz_even (by omega)]
      omega
    · rw [show t=2*(t/2)+1 by omega,citer,collatz_odd o]
      omega
  unfold Return
  rw [y]
  rintro (h | ⟨l,less,s,b,lt,_,hit⟩)
  · omega
  · unfold Y at hit
    by_cases small : s=1
    · rw [small,show b=0 by omega,pow_one,pow_zero] at hit
      omega
    have mul := Nat.mul_le_mul_right (citer t x-1)
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤s))
    rw [Nat.mul_sub (2^s),Nat.mul_one] at mul
    have hb := Nat.pow_le_pow_right (by decide : 0<2) lt.le
    norm_num at mul
    omega

/-- Each entry encodes 35*s+b. Multiples of three are unused.
The kernel checks each congruence independently of the search. -/
private def entry (r : Nat) := ([
    35,560,525,35,490,501,35,1022,455,35,466,143,35,280,987,35,420,251,35,770,431,35,352,823,35,386,245,
    35,952,425,35,606,385,35,530,323,35,1018,735,35,496,141,35,570,317,35,788,249,35,1216,351,35,210,913,
    35,1076,917,35,390,933,35,630,571,35,350,321,35,456,495,35,1088,211,35,610,983,35,700,391,35,680,461,
    35,106,563,35,424,535,35,282,493,35,742,753,35,214,711,35,354,1181,35,316,465,35,70,175,35,878,283,
    35,212,1041,35,882,423,35,392,355,35,898,773,35,672,595,35,536,683,35,178,315,35,286,805,35,858,421,
    35,460,641,35,358,1053,35,176,107,35,284,575,35,948,1111,35,968,665,35,356,215,35,246,645,35,426,395,
    35,598,71,35,528,777,35,746,389,35,500,105,35,318,247,35,458,427,35,808,707,35,718,213,35,840,179,
    35,676,287,35,142,319,35,1146,971,35,250,281,35,430,633,35,812,35,35,140,353,35,462,843,35,248,875,
    35,322,177,35,1006,285,35,668,847,35,388,497,35,910,357,35,320,703,35,532,863,35,738,567,35,602,637] : List Nat)[r]?.getD 35

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem table : ∀ r : Fin 243, r.val%3≠0 →
    let s := entry r.val / 35
    let b := entry r.val % 35
    b<s ∧ s≤34 ∧ (2^s*r.val)%243=(168+2^b)%243 := by
  decide +kernel

theorem one_odd_sharp : ∀ s b : Fin 34, b.val<s.val →
    (2^s.val*49)%243≠(168+2^b.val)%243 := by decide +kernel

theorem one_odd (z : Nat) (hz : z%3≠0) :
    ∃ l, Link l z ∧ 3*Y l<2^34*z ∧ ∃ t≤35, citer t (Y l)=z := by
  let r := z%243
  let s := entry r/35
  let b := entry r%35
  obtain ⟨lt,lim,eq⟩ := table ⟨r,by dsimp [r];omega⟩ (by dsimp [r];simp;omega)
  change b<s at lt
  change s≤34 at lim
  change (2^s*(z%243))%243=(168+2^b)%243 at eq
  rw [Nat.mul_mod_mod] at eq
  have low : 2^b ≤ 2^s*z :=
    (Nat.pow_le_pow_right (by decide : 0<2) lt.le).trans (Nat.le_mul_of_pos_right _ (by omega))
  let u := 2^s*z-2^b
  have h : u%243=168 := by dsimp [u];omega
  let l := u/243
  have link : 3*Y l+2^b=2^s*z := by unfold Y;dsimp [l,u] at *;omega
  have hlink : Link l z := ⟨s,b,lt,lim,link⟩
  have bp : 0<2^b := by positivity
  have hle := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 0<2) lim)
  exact ⟨l,hlink,by omega,valid hz hlink⟩

def Smaller (k : Nat) := ∃ t l : Nat, l<k ∧ Link l (citer t (Y k))

theorem smaller_iff_tail (k : Nat) (hk : 269<k) :
    Smaller k ↔ ∃ t, Return k t := by
  constructor
  · rintro ⟨t,l,lt,h⟩
    exact ⟨t,.inr ⟨l,lt,h⟩⟩
  · rintro ⟨t,h|⟨l,lt,h⟩⟩
    · exact ⟨t,269,hk,h ▸ (show Link 269 1 from ⟨16,0,by decide,by decide,by decide⟩)⟩
    · exact ⟨t,l,lt,h⟩

private theorem small_power : ∀ a b : Fin 17, b.val<a.val →
    (2^a.val-2^b.val)%243=168 → 65535≤2^a.val-2^b.val := by decide +kernel

private theorem exclude_power (n l : Nat) (lt : l<269) : ¬Link l (2^n) := by
  rintro ⟨s,b,bs,_,eq⟩
  rw [← pow_add] at eq
  unfold Y at eq
  have half := Nat.pow_le_pow_right (by decide : 0<2) (show b+1≤s+n by omega)
  rw [pow_succ] at half
  have cap : s+n<17 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<2) h
    norm_num at this
    omega
  have := small_power ⟨s+n,cap⟩ ⟨b,by omega⟩ (by simp;omega) (by simp;omega)
  simp only at this
  omega

theorem last_exception : ¬Smaller 269 := by
  rintro ⟨t,l,lt,h⟩
  have orbit : citer t (Y 269)=21845 ∨ ∃ n : Nat, citer t (Y 269)=2^n := by
    clear h
    induction t with
    | zero => exact .inl rfl
    | succ t ih =>
      rw [citer]
      right
      rcases ih with e|⟨n,e⟩
      · rw [e];exact ⟨16,by decide⟩
      · rw [e]
        cases n with
        | zero => exact ⟨2,by decide⟩
        | succ n =>
          rw [pow_succ',collatz_even (by omega)]
          exact ⟨n,by omega⟩
  rcases orbit with e|⟨n,e⟩
  · rw [e] at h
    obtain ⟨s,b,bs,_,eq⟩ := h
    unfold Y at eq
    have half := Nat.pow_le_pow_right (by decide : 0<2) (show b+1≤s by omega)
    rw [pow_succ] at half
    by_cases one : s=1
    · rw [one,show b=0 by omega] at eq
      norm_num at eq
      omega
    have := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤s by omega)
    norm_num at this
    omega
  · rw [e] at h
    exact exclude_power n l lt h
private def hits : Nat → Nat → Bool
  | 0, n => n == 1
  | t+1, n => n == 1 || hits t (collatz n)

private theorem sound (n t : Nat) (h : hits t n) : ∃ u, citer u n=1 := by
  induction t generalizing n with
  | zero =>
    simp [hits] at h
    exact ⟨0,h⟩
  | succ t ih =>
    simp only [hits,Bool.or_eq_true,beq_iff_eq] at h
    rcases h with e|e
    · exact ⟨0,e⟩
    obtain ⟨u,hu⟩ := ih _ e
    exact ⟨u+1,by rw [citer,citer_comm,hu]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem checked : ∀ k : Fin 270, hits 211 (Y k.val) = true := by decide +kernel

theorem tail_criterion :
    (∀ n : Nat, 0<n → ∃ t, citer t n=1) ↔ ∀ k, 269<k → Smaller k := by
  rw [criterion]
  constructor
  · exact fun h k hk => (smaller_iff_tail k hk).mpr (h k)
  · intro h k
    by_cases hk : 269<k
    · exact (smaller_iff_tail k hk).mp (h k hk)
    obtain ⟨u,hu⟩ := sound (Y k) _ (checked ⟨k,by omega⟩)
    exact ⟨u,.inl hu⟩

end ReturnIndex

namespace ReturnIndex
open CollatzBridgeNoMeet CollatzIterate Accelerated Finset

def Miss (k B : Nat) := ∀ t≤B, ¬Return k t

/-- Compare each accelerated prefix to the growth estimate at floor 16.
The floor will follow from a finite check, even when the first 35
standard clocks are excluded from the search for a smaller source. -/
private theorem accel_bound (n m : Nat) (floor : ∀ j<m, 16≤TcIter j n) :
    16^oddCount m n * 2^m * TcIter m n ≤ 49^oddCount m n * n := by
  induction m with
  | zero => simp [oddCount,TcIter]
  | succ m ih =>
    have h := ih (fun j hj => floor j (by omega))
    have lo := floor m (by omega)
    rw [oddCount_succ,TcIter_succ]
    split
    next e =>
      rw [Nat.add_zero,pow_succ 2,show 16^oddCount m n*(2^m*2)*Tc (TcIter m n)=
        16^oddCount m n*2^m*(2*Tc (TcIter m n)) by ring]
      exact (Nat.mul_le_mul_left _ (show 2*Tc (TcIter m n)≤TcIter m n by unfold Tc;rw [ite_eq_left e];omega)).trans h
    next e =>
      have step : 16*(2*Tc (TcIter m n))≤49*TcIter m n := by
        unfold Tc;rw [ite_eq_right e];omega
      rw [pow_succ 16,pow_succ 2,pow_succ 49]
      calc
        _ = 16^oddCount m n*2^m*(16*(2*Tc (TcIter m n))) := by ring
        _ ≤ 16^oddCount m n*2^m*(49*TcIter m n) := Nat.mul_le_mul_left _ step
        _ = 49*(16^oddCount m n*2^m*TcIter m n) := by ring
        _ ≤ 49*(49^oddCount m n*n) := Nat.mul_le_mul_left _ h
        _ = _ := by ring

private theorem growth (r : Nat) (hr : 210≤r) :
    2^34*49^(3*r) ≤ 3*16^(3*r)*2^(5*r) := by
  induction r,hr using Nat.le_induction with
  | base => decide +kernel
  | succ r _ ih =>
    rw [Nat.mul_succ,Nat.mul_succ 5,pow_add,pow_add,pow_add]
    calc
      _ = 2^34*49^(3*r)*49^3 := by ring
      _ ≤ 3*16^(3*r)*2^(5*r)*49^3 := Nat.mul_le_mul_right _ ih
      _ ≤ 3*16^(3*r)*2^(5*r)*(16^3*2^5) := Nat.mul_le_mul_left _ (by decide)
      _ = _ := by ring

private theorem weighted (r o : Nat) (hr : 210≤r) (ho : o≤3*r) :
    2^34*49^o ≤ 3*16^o*2^(5*r) := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le ho
  have h := growth r hr
  rw [hj,pow_add,pow_add] at h
  apply Nat.le_of_mul_le_mul_right _ (show 0<16^j by positivity)
  calc
    _ ≤ 2^34*49^o*49^j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = 2^34*(49^o*49^j) := by ring
    _ ≤ _ := h
    _ = _ := by ring

private theorem short : ∀ z : Fin 16, 0<z.val →
    ∃ t : Fin 20, citer t.val z.val=1 := by decide +kernel

def DelayMiss (k B : Nat) := ∀ t, 35≤t → t≤B → ¬Return k t

private theorem early_small {k B t : Nat} (bad : DelayMiss k (B+19))
    (b : 35≤B) (le : t≤B) : 16≤citer t (Y k) := by
  by_contra! low
  have p := CycleMinimal.citer_pos (Y k) (by unfold Y;omega) t
  obtain ⟨u,hu⟩ := short ⟨_,low⟩ p
  let v := u.val+t
  have hit : citer v (Y k)=1 := by unfold v;rw [CollatzBridgeSuff.cadd];exact hu
  by_cases late : 35≤v
  · exact bad v late (by dsimp [v];omega) (.inl hit)
  have rep (j : Nat) : citer (3*j+v) (Y k)=1 := by
    induction j with
    | zero => simpa
    | succ j ih =>
      rw [show 3*(j+1)+v=3+(3*j+v) by omega,CollatzBridgeSuff.cadd,ih]
      decide
  let j := (37-v)/3
  exact bad (3*j+v) (by dsimp [j];omega) (by dsimp [j];omega) (.inl (rep j))

theorem high_odd_late {r k : Nat} (hr : 210≤r)
    (bad : DelayMiss k (8*r+19)) : 3*r < oddCount (5*r) (Y k) := by
  by_contra! h
  have mono (j : Nat) (le : j≤5*r) : oddCount j (Y k) ≤ oddCount (5*r) (Y k) := by
    generalize 5*r=m at le ⊢
    induction m,le using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih => rw [oddCount_succ];omega
  have f (j : Nat) (le : j≤5*r) (jl : 35≤j) : 3*Y k < 2^34*TcIter j (Y k) := by
    rw [TcIter_eq_citer]
    have := mono j le
    let t := j+oddCount j (Y k)
    obtain ⟨l,link,lim,_⟩ := one_odd _ (citer_preserves_not_mod_three t (Y k) (by unfold Y;omega))
    have kl : k≤l := Nat.le_of_not_lt (fun lt => bad t (by unfold t;omega)
      (by unfold t;omega) (.inr ⟨l,lt,link⟩))
    exact lt_of_le_of_lt (show 3*Y k≤3*Y l by unfold Y;omega) lim
  have bound := accel_bound (Y k) (5*r) (fun j hj => by
    rw [TcIter_eq_citer]
    exact early_small bad (by omega) (by have := mono j hj.le;omega))
  let o := oddCount (5*r) (Y k)
  let z := TcIter (5*r) (Y k)
  have absurd : 3*16^o*2^(5*r)*Y k < 3*16^o*2^(5*r)*Y k := by
    calc
      _ = 16^o*2^(5*r)*(3*Y k) := by ring
      _ < 16^o*2^(5*r)*(2^34*z) := Nat.mul_lt_mul_of_pos_left (f _ le_rfl (by omega)) (by positivity)
      _ = 2^34*(16^o*2^(5*r)*z) := by ring
      _ ≤ 2^34*(49^o*Y k) := Nat.mul_le_mul_left _ bound
      _ = 2^34*49^o*Y k := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (weighted r o hr h)
  exact Nat.lt_irrefl _ absurd

open Classical in
theorem missed_late_count (r a d : Nat) (hr : 210≤r) (hd : d%2=1) :
    ((range (2^(5*r))).filter fun i => DelayMiss (a+d*i) (8*r+19)).card ≤
      ∑ j ∈ range (2*r), (5*r).choose j := by
  rw [← OrbitMass.MultiExit.short_count (5*r) (Y a) (81*d) (2*r) (by omega),
      sum_boole,Nat.cast_id]
  apply card_le_card
  intro i hi
  obtain ⟨hi,miss⟩ := mem_filter.mp hi
  have h := high_odd_late hr miss
  rw [show Y (a+d*i)=Y a+81*d*i by unfold Y;ring] at h
  exact mem_filter.mpr ⟨hi,by omega⟩

open Classical in
theorem exponential_late (r a d : Nat) (hr : 210≤r) (hd : d%2=1) :
    ((range (2^(5*r))).filter fun i => DelayMiss (a+d*i) (8*r+19)).card * 256^r ≤
      2^(5*r)*243^r := by
  have h := Nat.mul_le_mul_right (2^(3*r)) (missed_late_count r a d hr hd)
  rw [Finset.sum_mul] at h
  have tail : (∑ j ∈ range (2*r), (5*r).choose j * 2^(3*r)) ≤ 3^(5*r) := by
    rw [show (3:Nat)=1+2 by decide,add_pow]
    apply le_trans (b:=∑ j ∈ range (2*r), 1^j * 2^(5*r-j) * (5*r).choose j)
    · apply sum_le_sum
      intro j hj
      rw [one_pow,one_mul,Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2)
        (by have := mem_range.mp hj;omega))
    · exact sum_le_sum_of_subset (range_mono (by omega))
  have good := Nat.mul_le_mul_right (2^(5*r)) (h.trans tail)
  rw [Nat.mul_assoc,← pow_add,show 3*r+5*r=8*r by omega,pow_mul 2 8,pow_mul 3 5,Nat.mul_comm ((3^5)^r)] at good
  exact good


open Classical in
theorem late_tail (r a d : Nat) (hr : 210≤r) (ha : 269<a) (hd : d%2=1) :
    ((range (2^(5*r))).filter fun i =>
      ¬∃ t≥35, t≤8*r+19 ∧ ∃ l<a+d*i, Link l (citer t (Y (a+d*i)))).card * 256^r ≤
      2^(5*r)*243^r := by
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (exponential_late r a d hr hd)
  intro i hi
  obtain ⟨hi,none⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi,?_⟩
  rintro t lo ht (hit|h)
  · exact none ⟨t,lo,ht,269,by omega,hit ▸ (show Link 269 1 from ⟨16,0,by decide,by decide,by decide⟩)⟩
  · exact none ⟨t,lo,ht,h⟩


theorem high_odd {r k : Nat} (hr : 210≤r)
    (bad : Miss k (8*r+19)) : 3*r < oddCount (5*r) (Y k) :=
  high_odd_late hr (fun t _ ht => bad t ht)

open Classical in
theorem missed_count (r a d : Nat) (hr : 210≤r) (hd : d%2=1) :
    ((range (2^(5*r))).filter fun i => Miss (a+d*i) (8*r+19)).card ≤
      ∑ j ∈ range (2*r), (5*r).choose j := by
  refine le_trans (card_le_card ?_) (missed_late_count r a d hr hd)
  intro i hi
  obtain ⟨hi,h⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,fun t _ ht => h t ht⟩

open Classical in
theorem exponential (r a d : Nat) (hr : 210≤r) (hd : d%2=1) :
    ((range (2^(5*r))).filter fun i => Miss (a+d*i) (8*r+19)).card * 256^r ≤
      2^(5*r)*243^r := by
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (exponential_late r a d hr hd)
  intro i hi
  obtain ⟨hi,h⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,fun t _ ht => h t ht⟩

open Classical in
theorem tail_exceptions (r a d : Nat) (hr : 210≤r) (ha : 269<a) (hd : d%2=1) :
    ((range (2^(5*r))).filter fun i =>
      ¬∃ t≤8*r+19, ∃ l<a+d*i, Link l (citer t (Y (a+d*i)))).card * 256^r ≤
      2^(5*r)*243^r := by
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (exponential r a d hr hd)
  intro i hi
  obtain ⟨hi,none⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi,?_⟩
  rintro t ht (hit|h)
  · exact none ⟨t,ht,269,by omega,hit ▸ (show Link 269 1 from ⟨16,0,by decide,by decide,by decide⟩)⟩
  · exact none ⟨t,ht,h⟩

open Classical in
theorem stride (r a d c : Nat) (hr : 210≤r) (ha : 269<a)
    (hd : d%2=1) (hc : 0<c) :
    ((range (2^(5*r))).filter fun i =>
      ¬∃ t≤8*r+19, ∃ l<a+d*(c*i), Link l (citer t (Y (a+d*(c*i))))).card * 256^r ≤
      c*(2^(5*r)*243^r) := by
  let P (k : Nat) := ¬∃ t≤8*r+19, ∃ l<k, Link l (citer t (Y k))
  let L := 2^(5*r)
  let S (n : Nat) := (range n).filter (fun i => P (a+d*i))
  have block (j : Nat) : (S (j*L)).card * 256^r ≤ j*(L*243^r) := by
    induction j with
    | zero => simp [S]
    | succ j ih =>
      have h := tail_exceptions r (a+d*(j*L)) d hr (by omega) hd
      unfold S at *
      have sb (n : Nat) : ((range n).filter fun i => P (a+d*i)).card = ∑ i ∈ range n, if P (a+d*i) then 1 else 0 := by rw [sum_boole,Nat.cast_id]
      rw [Nat.succ_mul j L,sb]
      rw [sum_range_add,Nat.add_mul,Nat.succ_mul j]
      simp only [sum_boole,Nat.cast_id,Nat.mul_add,Nat.add_assoc] at h ⊢
      exact Nat.add_le_add ih h
  have inj : ((range L).filter (fun i => P (a+d*(c*i)))).card ≤ (S (c*L)).card := by
    apply card_le_card_of_injOn (fun i => c*i)
    · intro i hi
      obtain ⟨hi,ok⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) hc),ok⟩
    · intro i _ j _ e
      exact Nat.eq_of_mul_eq_mul_left hc e
  exact (Nat.mul_le_mul_right _ inj).trans (block c)


theorem long_wait (B N : Nat) : ∃ k, N<k ∧ ∀ t≤B, ¬Return k t :=
  ⟨_,explicit_wait B N⟩

theorem even_obstruction (B N : Nat) :
    ∃ a d : Nat, N<a ∧ 0<d ∧ d%2=0 ∧ ∀ i, Miss (a+d*i) B := by
  let d := 2^(54*(B+1))
  let a := (d*(81*(N+1)+57)-1)/81
  have dp : 0<d := by dsimp [d];positivity
  have dd : 2∣d := Nat.pow_dvd_pow 2 (show 1≤54*(B+1) by omega)
  refine ⟨a,d,(explicit_wait B N).1,dp,by omega,?_⟩
  intro i
  have e : d*(81*(N+1+i)+57) = d*(81*(N+1)+57)+81*(d*i) := by ring
  have low := Nat.le_mul_of_pos_left (81*(N+1)+57) dp
  have eq : a+d*i=(d*(81*(N+1+i)+57)-1)/81 := by unfold a;omega
  rw [eq,show N+1+i=N+i+1 by omega]
  exact (explicit_wait B (N+i)).2

end ReturnIndex

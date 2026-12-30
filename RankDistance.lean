import MeetingBarrier
import JosephusPeakBridge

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
  have gap : E+1≤D*D := by
    dsimp only [D,E]
    rw [← mul_pow]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  have hi := Nat.mul_le_mul_right q gap
  rw [Nat.add_mul,one_mul,Nat.mul_assoc] at hi
  have xx : D*q=x+1 := hx.symm
  have dq : D ≤ q := by
    have := Nat.le_mul_of_pos_right D (show 0<F*(N+4) by positivity)
    rw [← Nat.mul_assoc] at this
    dsimp [q];omega
  rw [xx,Nat.mul_add D x 1,Nat.mul_one] at hi
  omega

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

end MeetingBarrier

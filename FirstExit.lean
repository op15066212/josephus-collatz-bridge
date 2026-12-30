import JosephusCircleRecovery
import CollatzBridgeNoMeet

namespace FirstExit
open CollatzIterate CollatzBridgeNoMeet JosephusCircleRecovery ChainReading Finset

def need (n : Nat) := if n%2=1 then firstSweepSeat 3 n else 0

/-- Starting just after the departure, record only odd seats before reentry. -/
def scan (B : Nat) : Nat → Nat → Option Nat
  | 0, z => if z≤B then some 0 else none
  | u+1, z => if z≤B then some 0 else
    (scan B u (collatz z)).map (max (need z))

theorem scan_bound {B T z C : Nat} (ok : scan B T z=some C)
    (t : Nat) (high : ∀ j≤t, B<citer j z) : need (citer t z)≤C := by
  induction T generalizing z t C with
  | zero =>
    have : B<z := high 0 (by omega)
    simp [scan,not_le.mpr this] at ok
  | succ u ih =>
    have : B<z := high 0 (by omega)
    simp only [scan,ite_eq_right (not_le.mpr this),Option.map_eq_some_iff] at ok
    obtain ⟨c,e,rfl⟩ := ok
    cases t with
    | zero => exact le_max_left _ _
    | succ t =>
      rw [citer,citer_comm]
      apply le_max_of_le_right
      apply ih e
      intro j le
      rw [← citer_comm,← citer]
      exact high _ (by omega)

theorem scan_success {B z t : Nat} (lo : citer t z≤B) (T : Nat) (le : t≤T) :
    ∃ C, scan B T z=some C := by
  induction T generalizing t z with
  | zero =>
    have : z≤B := by rw [show t=0 by omega,citer] at lo;exact lo
    exact ⟨0,by simp [scan,this]⟩
  | succ u ih =>
    by_cases h : z≤B
    · exact ⟨0,by simp [scan,h]⟩
    cases t with
    | zero => exact (h lo).elim
    | succ t =>
      rw [citer,citer_comm] at lo
      obtain ⟨C,e⟩ := ih lo (by omega)
      exact ⟨_,by rw [scan,ite_eq_right h,e];rfl⟩

/-- Include each low start and the part of its trajectory above B.
A timeout carries no conclusion about eventual return. -/
def collect (B T : Nat) : Nat → Option Nat
  | 0 => some 0
  | n+1 => do
    let h ← collect B T n
    let c ← scan B T (collatz (n+1))
    return max (need (n+1)) (max h c)

theorem member {B T n C : Nat} (ok : collect B T n=some C) :
    ∀ x, 0<x → x≤n → need x≤C ∧
      ∃ c≤C, scan B T (collatz x)=some c := by
  induction n generalizing C with
  | zero => intros;omega
  | succ n ih =>
    cases e : collect B T n with
    | none => simp [collect,e] at ok
    | some h =>
      cases f : scan B T (collatz (n+1)) with
      | none => simp [collect,e,f] at ok
      | some c =>
        simp [collect,e,f] at ok
        have mem := ih e
        intro x pos le
        by_cases hx : x=n+1
        · subst x;exact ⟨by omega,c,by omega,f⟩
        obtain ⟨hxC,k,kl,ke⟩ := mem x pos (by omega)
        exact ⟨by omega,k,by omega,ke⟩


theorem all_times {B T C : Nat} (ok : collect B T B=some C) (n : Nat)
    (pos : 0<n) (ini : n≤B) (t : Nat) : need (citer t n)≤C := by
  have all := member ok
  induction t using Nat.strongRecOn generalizing n with
  | ind t ih =>
    cases t with
    | zero => exact (all n pos ini).1
    | succ t =>
      by_cases back : ∃ j≤t, citer (j+1) n ≤ B
      · obtain ⟨j,hj,lo⟩ := back
        have h := ih (t-j) (by omega) _ (CycleMinimal.citer_pos n pos _) lo
        rw [← CollatzBridgeSuff.cadd,show t-j+(j+1)=t+1 by omega] at h
        exact h
      push Not at back
      obtain ⟨_,c,le,e⟩ := all n pos ini
      rw [citer,citer_comm]
      apply le_trans _ le
      apply scan_bound e
      intro j hj
      rw [← citer_comm,← citer]
      exact back j hj

def certify (B T : Nat) : Bool :=
  match collect B T B with
  | none => false
  | some C => !circleOddCycleCheck C

theorem sound {B T : Nat} (ok : certify B T=true) (n : Nat)
    (pos : 0<n) (ini : n≤B) : ∃ t, citer t n=1 := by
  cases e : collect B T B with
  | none => simp [certify,e] at ok
  | some C =>
    simp [certify,e] at ok
    obtain ⟨a,odd⟩ := circleCycle_hits_odd n pos
    have stays : circleOddSeatStayCheck C (citer a n)=true := by
      apply (circleOddSeatStayCheck_iff odd).mpr
      intro t ot
      have h := all_times e n pos ini (t+a)
      rw [CollatzBridgeSuff.cadd,need,ite_eq_left ot] at h
      exact h
    obtain ⟨t,ht⟩ := (circleOddCycleCheck_clear_iff_staying_hits_one C).mp ok _ odd stays
    exact ⟨t+a,by rw [CollatzBridgeSuff.cadd,ht]⟩

private theorem scan_le {B T z C D : Nat} (ok : scan B T z=some C)
    (h : ∀ j, need (citer j z) ≤ D) : C≤D := by
  induction T generalizing z C with
  | zero => simp only [scan] at ok;split at ok <;> simp_all;omega
  | succ t ih =>
    by_cases low : z≤B
    · simp [scan,low] at ok;omega
    simp only [scan,ite_eq_right low,Option.map_eq_some_iff] at ok
    obtain ⟨c,e,rfl⟩ := ok
    exact max_le (h 0) (ih e (fun j => by rw [← citer_comm,← citer];exact h _))

/-- A successful scan computes the least seat capacity for the entire
future of all starts in [1,B], not just for the finite sample. -/
theorem least {B T C : Nat} (ok : collect B T B=some C) (D : Nat) :
    C≤D ↔ ∀ n, 0<n → n≤B → ∀ t, need (citer t n)≤D := by
  constructor
  · exact fun le n p q t => (all_times ok n p q t).trans le
  · intro h
    suffices aux : ∀ n≤B, ∀ c, collect B T n=some c → c≤D from aux B le_rfl C ok
    intro n
    induction n with
    | zero => intro _ c e;simp [collect] at e;omega
    | succ n ih =>
      intro le c f
      cases prev : collect B T n with
      | none => simp [collect,prev] at f
      | some x =>
        cases sc : scan B T (collatz (n+1)) with
        | none => simp [collect,prev,sc] at f
        | some y =>
          simp [collect,prev,sc] at f
          have fit := h (n+1) (by omega) le
          have tail (j : Nat) : need (citer j (collatz (n+1))) ≤ D := by
            rw [← citer_comm,← citer];exact fit _
          rw [← f]
          exact max_le (fit 0) (max_le (ih (by omega) _ prev) (scan_le sc tail))

theorem scan_time {B T z C : Nat} (ok : scan B T z=some C) :
    ∃ t≤T, citer t z≤B := by
  induction T generalizing z C with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    by_contra! high
    change B<z at high
    simp [scan,not_le.mpr high] at ok
  | succ T ih =>
    by_cases le : z≤B
    · exact ⟨0,by omega,le⟩
    simp only [scan,ite_eq_right le,Option.map_eq_some_iff] at ok
    obtain ⟨c,e,_⟩ := ok
    obtain ⟨t,lt,low⟩ := ih e
    exact ⟨t+1,by omega,by rwa [citer,citer_comm]⟩

/-- T counts steps after the initial departure. -/
theorem fits_iff (B T : Nat) :
    (∃ C, collect B T B=some C) ↔
      ∀ n, 0<n → n≤B → ∃ t≤T, citer (t+1) n≤B := by
  constructor
  · rintro ⟨C,ok⟩ n p le
    obtain ⟨_,c,_,sc⟩ := member ok n p le
    obtain ⟨t,h,lo⟩ := scan_time sc
    exact ⟨t,h,by rwa [citer,citer_comm]⟩
  · intro h
    suffices aux : ∀ n≤B, ∃ C, collect B T n=some C from aux B le_rfl
    intro n
    induction n with
    | zero => exact fun _ => ⟨0,rfl⟩
    | succ n ih =>
      intro le
      obtain ⟨c,prev⟩ := ih (by omega)
      obtain ⟨t,lt,lo⟩ := h (n+1) (by omega) le
      rw [citer,citer_comm] at lo
      obtain ⟨v,sc⟩ := scan_success lo T lt
      exact ⟨max (need (n+1)) (max c v),by simp [collect,prev,sc]⟩
theorem complete (global : ∀ n, 0<n → ∃ t, citer t n=1) (B : Nat) (b : 0<B) :
    ∃ T, certify B T=true := by
  have all (j : Nat) : ∃ t, citer t (collatz (j+1))=1 :=
    global _ (CycleMinimal.citer_pos (j+1) (by omega) 1)
  choose f hf using all
  let T := (range B).sup f
  have go (n : Nat) (pos : 0<n) (le : n≤B) : ∃ t≤T, citer (t+1) n≤B := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    exact ⟨f j,le_sup (f:=f) (mem_range.mpr le),by rw [citer,citer_comm,hf];omega⟩
  obtain ⟨C,e⟩ := (fits_iff B T).mpr go
  exact ⟨T,by simp [certify,e,(collatz_iff_circleOddCoverage_and_cycleClear.mp global).2]⟩

theorem iff_certify :
    (∀ n, 0<n → ∃ t, citer t n=1) ↔ ∀ B, 0<B → ∃ T, certify B T=true := by
  constructor
  · exact complete
  · intro h n p
    obtain ⟨T,ok⟩ := h n p
    exact sound ok n p le_rfl


theorem boundaries :
    collect 2 1 2=some 1 ∧ collect 27 94 27=none ∧
    collect 27 95 27=some 4615 := by
  decide +kernel

end FirstExit

namespace FirstExit
open CollatzIterate CollatzBridgeSuff JosephusCircleRecovery ChainReading Finset

theorem full_bound {B T C : Nat} (ok : collect B T B=some C) (n : Nat)
    (pos : 0<n) (le : n≤B) (t : Nat) : citer t n ≤ 2*C+2 := by
  induction t with
  | zero =>
    have start : need n ≤ C := all_times ok n pos le 0
    rw [citer]
    rcases Nat.mod_two_eq_zero_or_one n with e|o
    · by_cases h : n≤2
      · omega
      have low : need (n-1)≤C := all_times ok (n-1) (by omega) (by omega) 0
      rw [need,ite_eq_left (by omega : (n-1)%2=1)] at low
      unfold firstSweepSeat at low;omega
    · rw [need,ite_eq_left o] at start
      unfold firstSweepSeat at start;omega
  | succ t ih =>
    rw [citer]
    rcases Nat.mod_two_eq_zero_or_one (citer t n) with e|o
    · rw [collatz_even e];omega
    · have h := all_times ok n pos le t
      rw [need,ite_eq_left o] at h
      rw [collatz_odd o]
      unfold firstSweepSeat at h;omega

/-- Exact standard peak corresponding to the least odd seat capacity. -/
theorem full_peak {B T C : Nat} (b : 0<B) (ok : collect B T B=some C) :
    ∃ n, 0<n ∧ n≤B ∧ ∃ t, citer t n=2*C+2 := by
  have cp : 1≤C := all_times ok 1 (by decide) b 0
  have h := mt (least ok (C-1)).mpr (by omega)
  push Not at h
  obtain ⟨n,pos,le,t,hit⟩ := h
  have cap := all_times ok n pos le t
  refine ⟨n,pos,le,t+1,?_⟩
  unfold need at hit cap
  split at hit
  next o =>
    rw [ite_eq_left o] at cap
    rw [citer,collatz_odd o]
    unfold firstSweepSeat at cap hit;omega
  next _ => omega

theorem capped_time {B T C : Nat} (ok : collect B T B=some C) :
    collect B (2*C+2-B) B=some C := by
  classical
  have finish (n : Nat) (pos : 0<n) (le : n≤B) :
      ∃ t≤2*C+2-B, citer (t+1) n≤B := by
    obtain ⟨u,_,low⟩ := (fits_iff B T).mp ⟨_,ok⟩ n pos le
    have ex : ∃ t, citer (t+1) n≤B := ⟨u,low⟩
    let t := Nat.find ex
    have done : citer (t+1) n≤B := Nat.find_spec ex
    have early (j : Nat) (lt : j<t) : B<citer (j+1) n := Nat.lt_of_not_ge (Nat.find_min ex lt)
    have distinct (i j : Nat) (lt : i<j) (lj : j<t)
        (eq : citer (i+1) n=citer (j+1) n) : False := by
      have e := early (t-j+i) (by omega)
      rw [show t-j+i+1=t-j+(i+1) by omega,cadd,eq,← cadd,
        show t-j+(j+1)=t+1 by omega] at e
      omega
    have size : (range t).card ≤ (Ioc B (2*C+2)).card := by
      apply card_le_card_of_injOn (fun i => citer (i+1) n)
      · intro i hi
        exact mem_Ioc.mpr ⟨early i (mem_range.mp hi),full_bound ok n pos le _⟩
      · intro i hi j hj e
        rcases lt_trichotomy i j with l|l|l
        · exact (distinct i j l (mem_range.mp hj) e).elim
        · exact l
        · exact (distinct j i l (mem_range.mp hi) e.symm).elim
    rw [card_range,Nat.card_Ioc] at size
    exact ⟨t,size,done⟩
  obtain ⟨D,hD⟩ := (fits_iff _ _).mpr finish
  have eq := Nat.le_antisymm ((least hD C).mpr (all_times ok)) ((least ok D).mpr (all_times hD))
  rwa [eq] at hD

/-- A candidate capacity fixes its own sufficient first-return budget. -/
def verifyCap (B C : Nat) :=
  (collect B (2*C+2-B) B == some C) && !JosephusCircleRecovery.circleOddCycleCheck C

theorem unique {B C D : Nat} (h : verifyCap B C=true) (g : verifyCap B D=true) : C=D := by
  simp only [verifyCap,Bool.and_eq_true,beq_iff_eq] at h g
  exact Nat.le_antisymm ((least h.1 D).mpr (all_times g.1)) ((least g.1 C).mpr (all_times h.1))

theorem by_capacity (B : Nat) :
    (∃ T, certify B T=true) ↔ ∃! C, verifyCap B C=true := by
  constructor
  · rintro ⟨T,h⟩
    cases e : collect B T B with
    | none => simp [certify,e] at h
    | some C =>
      have cap : verifyCap B C=true := by
        simpa [verifyCap,capped_time e] using (show (!JosephusCircleRecovery.circleOddCycleCheck C)=true by simpa [certify,e] using h)
      exact ⟨C,cap,fun _ h' => unique h' cap⟩
  · rintro ⟨C,h,_⟩
    simp only [verifyCap,Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨2*C+2-B,by rw [certify,h.1]; exact h.2⟩

theorem all_by_capacity :
    (∀ n, 0<n → ∃ t, CollatzIterate.citer t n=1) ↔
    ∀ B, 0<B → ∃! C, verifyCap B C=true := by
  simp only [iff_certify,by_capacity]

theorem extend {B T C : Nat} (old : collect B T B=some C)
    (clear : circleOddCycleCheck C=false)
    (hit : ∃ u, citer (u+1) (B+1)≤B ∧ ∀ j≤u, need (citer j (B+1))≤C) :
    ∃ S, collect (B+1) S (B+1)=some C ∧ certify (B+1) S=true := by
  obtain ⟨u,low,cap⟩ := hit
  let S := max T u
  have go (n : Nat) (pos : 0<n) (le : n≤B+1) : ∃ t≤S, citer (t+1) n≤B+1 := by
    by_cases p : n≤B
    · obtain ⟨t,lt,lo⟩ := (fits_iff B T).mp ⟨C,old⟩ n pos p
      exact ⟨t,lt.trans (le_max_left _ _),by omega⟩
    · rw [show n=B+1 by omega]
      exact ⟨u,le_max_right _ _,by omega⟩
  obtain ⟨D,e⟩ := (fits_iff _ _).mpr go
  have cd : C≤D := (least old D).mpr fun n p le => all_times e n p (by omega)
  have dc : D≤C := by
    apply (least e C).mpr
    intro n pos le j
    by_cases p : n≤B
    · exact all_times old n pos p j
    rw [show n=B+1 by omega]
    by_cases lt : j≤u
    · exact cap j lt
    rw [show j=j-(u+1)+(u+1) by omega,cadd]
    exact all_times old _ (CycleMinimal.citer_pos _ (by omega) _) low _
  have eq := Nat.le_antisymm dc cd
  rw [eq] at e
  exact ⟨S,e,by simp [certify,e,clear]⟩

theorem extend_easy {B T C : Nat} (b : 0<B) (old : collect B T B=some C)
    (clear : circleOddCycleCheck C=false) (p : (B+1)%4≠3) :
    ∃ S, collect (B+1) S (B+1)=some C ∧ certify (B+1) S=true := by
  apply extend old clear
  rcases Nat.mod_two_eq_zero_or_one (B+1) with even|odd
  · refine ⟨0,?_,?_⟩
    · rw [citer,citer,collatz_even even];omega
    · intro j le
      rw [show j=0 by omega,citer,need,ite_eq_right (by omega : (B+1)%2≠1)];omega
  have h1 : citer 1 (B+1)=3*(B+1)+1 := collatz_odd odd
  have h2 : citer 2 (B+1)=(3*(B+1)+1)/2 := by
    rw [citer,h1,collatz_even (by omega)]
  have prev : (B-1)%2=1 := by omega
  have prior : citer 2 (B-1)=(3*(B-1)+1)/2 := by
    rw [citer,citer,citer,collatz_odd prev,collatz_even (by omega)]
  have bound := all_times old (B-1) (by omega) (by omega) 2
  rw [prior,need,ite_eq_left (by omega : (3*(B-1)+1)/2%2=1)] at bound
  refine ⟨2,?_,?_⟩
  · rw [citer,h2,collatz_even (by omega)];omega
  · intro j le
    interval_cases j
    · rw [citer,need,ite_eq_left odd]
      unfold firstSweepSeat at bound ⊢
      omega
    · rw [h1,need,ite_eq_right (by omega : (3*(B+1)+1)%2≠1)];omega
    · rw [h2,need,ite_eq_right (by omega : (3*(B+1)+1)/2%2≠1)];omega

def Retains (B C : Nat) :=
  ∃ S, collect (B+1) S (B+1)=some C ∧ certify (B+1) S=true

/-- Losing the old capacity forces a record before the first return. -/
theorem record {B T C : Nat} (b : 0<B) (old : collect B T B=some C)
    (clear : circleOddCycleCheck C=false) (fail : ¬Retains B C) :
    (B+1)%4=3 ∧ ∃ t≤2*C+2-B, 2*C+2<citer (t+1) (B+1) ∧
      ∀ j≤t, B<citer j (B+1) ∧ citer j (B+1)≤2*C+2 := by
  classical
  have mod : (B+1)%4=3 := by
    by_contra h
    exact fail (extend_easy b old clear h)
  have odd : (B+1)%2=1 := by omega
  have ev : ∃ j, C<need (citer j (B+1)) := by
    by_contra! bound
    have stays : circleOddSeatStayCheck C (B+1)=true := by
      apply (circleOddSeatStayCheck_iff odd).mpr
      intro j o
      have h := bound j
      rwa [need,ite_eq_left o] at h
    obtain ⟨j,hj⟩ := (circleOddCycleCheck_clear_iff_staying_hits_one C).mp clear _ odd stays
    cases j with
    | zero => rw [citer] at hj;omega
    | succ j => exact fail (extend old clear ⟨j,hj.le.trans b,fun i _ => bound i⟩)
  let t := Nat.find ev
  have hit : C<need (citer t (B+1)) := Nat.find_spec ev
  have early (i : Nat) (lt : i<t) : need (citer i (B+1))≤C :=
    Nat.le_of_not_gt (Nat.find_min ev lt)
  have peak : 2*C+2<citer (t+1) (B+1) := by
    rw [citer]
    unfold need at hit
    split at hit
    next o => rw [collatz_odd o];unfold firstSweepSeat at hit;omega
    next _ => omega
  have safe (j : Nat) (le : j≤t) :
      B<citer j (B+1) ∧ citer j (B+1)≤2*C+2 := by
    induction j with
    | zero =>
      have h := full_bound old (B-1) (by omega) (by omega) 1
      rw [citer,citer,collatz_odd (by omega)] at h
      rw [citer];omega
    | succ j ih =>
      constructor
      · by_contra! low
        exact fail (extend old clear ⟨j,low,fun i l => early i (by omega)⟩)
      · have cap := early j le
        have prev := (ih (by omega)).2
        rw [citer]
        unfold need at cap
        split at cap
        next o => rw [collatz_odd o];unfold firstSweepSeat at cap;omega
        next o => rw [collatz_even (by omega)];omega
  have distinct (i j : Nat) (lt : i<j) (le : j<t)
      (eq : citer i (B+1)=citer j (B+1)) : False := by
    have h := early (t-j+i) (by omega)
    rw [cadd,eq,← cadd,show t-j+j=t by omega] at h
    omega
  have size : (range t).card ≤ (Ioc B (2*C+2)).card := by
    apply card_le_card_of_injOn (fun i => citer i (B+1))
    · intro i h
      exact mem_Ioc.mpr (safe i (mem_range.mp h).le)
    · intro i hi j hj e
      rcases lt_trichotomy i j with l|l|l
      · exact (distinct i j l (mem_range.mp hj) e).elim
      · exact l
      · exact (distinct j i l (mem_range.mp hi) e.symm).elim
  rw [card_range,Nat.card_Ioc] at size
  exact ⟨mod,t,size,peak,safe⟩

theorem prior_power {B T C k : Nat} (old : collect B T B=some C)
    (le : 2^(k+1)≤B+1) : 3^(k+1)≤C+2 := by
  let n := 2^(k+1)-1
  have low : 2≤2^(k+1) := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤k+1 by omega)
  have eq : n+1=2^k*2 := by unfold n;rw [← pow_succ];omega
  have h := JnextC.citer_two_mul_odd_residue_quotient k n 2 ⟨2,eq⟩ eq
  have cap := all_times old n (by unfold n;omega) (by unfold n;omega) (2*k)
  rw [need,ite_eq_left (by omega : citer (2*k) n%2=1)] at cap
  unfold firstSweepSeat at cap
  rw [pow_succ]
  omega

theorem record_iff {B T C : Nat} (b : 0<B) (old : collect B T B=some C)
    (clear : circleOddCycleCheck C=false) :
    ¬Retains B C ↔ ∃ t≤2*C+2-B, 2*C+2<citer (t+1) (B+1) := by
  constructor
  · intro fail
    obtain ⟨_,t,lt,hi,_⟩ := record b old clear fail
    exact ⟨t,lt,hi⟩
  · rintro ⟨t,_,hi⟩ ⟨S,new,_⟩
    exact (Nat.not_le_of_gt hi) (full_bound new (B+1) (by omega) le_rfl (t+1))

def Frontier (B C : Nat) : Prop :=
  0<B ∧ verifyCap B C=true ∧ (B+1)%4=3 ∧
  ∃ t≤2*C+2-B, 2*C+2<citer (t+1) (B+1) ∧
    ∀ j≤t, B<citer j (B+1) ∧ citer j (B+1)≤2*C+2

/-- Only record extensions remain. Their certificate existence is still open. -/
theorem record_induction :
    (∀ n, 0<n → ∃ t, citer t n=1) ↔
    ∀ B C, Frontier B C → ∃ D>C, verifyCap (B+1) D=true := by
  constructor
  · intro h B C edge
    obtain ⟨p,_,_,t,_,high,_⟩ := edge
    obtain ⟨D,ok,_⟩ := all_by_capacity.mp h (B+1) (by omega)
    refine ⟨D,?_,ok⟩
    simp only [verifyCap,Bool.and_eq_true,beq_iff_eq] at ok
    have := full_bound ok.1 (B+1) (by omega) le_rfl (t+1)
    omega
  · intro advance
    apply iff_certify.mpr
    intro B pos
    induction B,pos using Nat.le_induction with
    | base => exact ⟨2,by decide +kernel⟩
    | succ B pos ih =>
      obtain ⟨C,hC,_⟩ := (by_capacity B).mp ih
      have hc := hC
      simp only [verifyCap,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at hc
      by_cases same : Retains B C
      · obtain ⟨T,_,ok⟩ := same
        exact ⟨T,ok⟩
      obtain ⟨mod,clock⟩ := record pos hc.1 hc.2 same
      obtain ⟨D,_,hd⟩ := advance B C ⟨pos,hC,mod,clock⟩
      exact (by_capacity (B+1)).mpr ⟨D,hd,fun _ h' => unique h' hd⟩

end FirstExit

namespace FirstExit
open CollatzIterate JosephusCircleRecovery

def slots (C : Nat) := (C+11)/18

private def candidate (k : Nat) : Bool :=
  !circleOddCyclePeakResidueReject k && circleOddCyclePeakCheck (12*k+5)

private def visit (start : Nat) : Nat → Bool
  | 0 => false
  | n+1 => if candidate (start+n) then true else visit start n

private theorem visit_iff (a n : Nat) :
    visit a n=true ↔ ∃ k, a≤k ∧ k<a+n ∧ candidate k=true := by
  induction n with
  | zero => simp [visit];intro k le lt;omega
  | succ n ih =>
    rw [visit]
    split
    next yes =>
      exact ⟨fun _ => ⟨a+n,by omega,by omega,yes⟩,fun _ => rfl⟩
    next no =>
      rw [ih]
      constructor
      · rintro ⟨k,h,l,e⟩
        exact ⟨k,h,by omega,e⟩
      · rintro ⟨k,h,l,e⟩
        have ne : k≠a+n := by intro eq;subst k;contradiction
        exact ⟨k,h,by omega,e⟩

/-- Check only new candidate indices, in descending order without a range list. -/
def addedCycles (C D : Nat) : Bool :=
  visit (slots C) (slots D - slots C)

theorem cycle_suffix {C D : Nat} (old : circleOddCycleCheck C=false) :
    addedCycles C D = circleOddCycleCheck D := by
  have reject (k : Nat) (lt : k<slots C) :
      ¬(!circleOddCyclePeakResidueReject k && circleOddCyclePeakCheck (12*k+5))=true := by
    intro h
    have ex : circleOddCycleCheck C=true :=
      List.any_eq_true.mpr ⟨k,List.mem_range.mpr lt,h⟩
    simp [old] at ex
  apply Bool.eq_iff_iff.mpr
  unfold addedCycles circleOddCycleCheck
  rw [visit_iff,List.any_eq_true]
  constructor
  · rintro ⟨k,lo,hk,h⟩
    exact ⟨k,List.mem_range.mpr (by unfold slots at lo hk;omega),h⟩
  · rintro ⟨k,hk,h⟩
    have ge := Nat.le_of_not_gt (fun lt => reject k lt h)
    have lt : k<slots D := List.mem_range.mp hk
    exact ⟨k,ge,by omega,h⟩

private theorem reuse {B T C : Nat} (old : collect B T B=some C)
    (S : Nat) (le : T≤S) :
    ∃ c≤C, collect (B+1) S B=some c := by
  suffices h : ∀ n≤B, ∃ c≤C, collect (B+1) S n=some c from h _ le_rfl
  intro n
  induction n with
  | zero => exact fun _ => ⟨0,by omega,rfl⟩
  | succ n ih =>
    intro hn
    obtain ⟨c,hc,prev⟩ := ih (by omega)
    obtain ⟨start,u,_,sc⟩ := member old _ (by omega : 0<n+1) hn
    obtain ⟨t,lt,lo⟩ := scan_time sc
    obtain ⟨v,hv⟩ := scan_success (lo.trans (Nat.le_succ _)) S (lt.trans le)
    have small : v≤C := by
      apply scan_le hv
      intro j
      rw [← citer_comm,← citer]
      exact all_times old _ (by omega) hn _
    exact ⟨max (need (n+1)) (max c v),by omega,by simp [collect,prev,hv]⟩

/-- Shrinking the old excursions cannot lose an old peak: every old
trajectory still belongs to the larger batch. -/
theorem new_capacity {B T C s x : Nat} (old : collect B T B=some C)
    (one : scan (B+1) s (collatz (B+1))=some x) :
    ∃ S, collect (B+1) S (B+1)=some (max (need (B+1)) (max C x)) := by
  let S := max T s
  obtain ⟨c,hc,prev⟩ := reuse old S (le_max_left _ _)
  obtain ⟨t,lt,lo⟩ := scan_time one
  obtain ⟨v,hv⟩ := scan_success lo S (lt.trans (le_max_right _ _))
  have stable (a b u w x : Nat) (e : scan (B+1) a u=some x)
      (f : scan (B+1) b u=some w) : x=w := by
    induction a generalizing b u w x with
    | zero =>
      cases b <;> by_cases p : u≤B+1 <;> simp [scan,p] at e f <;> omega
    | succ a ih =>
      cases b with
      | zero => by_cases p : u≤B+1 <;> simp [scan,p] at e f;omega
      | succ b =>
        by_cases p : u≤B+1
        · simp [scan,p] at e f;omega
        simp only [scan,ite_eq_right p,Option.map_eq_some_iff] at e f
        obtain ⟨i,ei,rfl⟩ := e
        obtain ⟨j,ej,rfl⟩ := f
        rw [ih b _ j i ei ej]
  have eq := stable _ _ _ _ _ one hv
  subst v
  have full : collect (B+1) S (B+1)=some (max (need (B+1)) (max c x)) := by
    simp [collect,prev,hv]
  have le := (least old _).mpr (fun n p hn => all_times full n p (by omega))
  exact ⟨S,by rw [full];congr 1;omega⟩

inductive Outcome where
  | timeout
  | cycle (capacity : Nat)
  | accepted (capacity : Nat)
  deriving Repr, DecidableEq

/-- Assumes the caller has validated the old capacity. A timeout only
reports a missing return by the requested time. -/
def update (B C T : Nat) : Outcome :=
  match scan (B+1) T (collatz (B+1)) with
  | none => .timeout
  | some x =>
    let D := max (need (B+1)) (max C x)
    if addedCycles C D then .cycle D else .accepted D

theorem timeout_iff (B C T : Nat) :
    update B C T= .timeout ↔ ∀ t≤T, B+1<citer (t+1) (B+1) := by
  constructor
  · intro h t le
    by_contra! low
    rw [citer,citer_comm] at low
    obtain ⟨x,hx⟩ := scan_success low T le
    rw [update,hx] at h
    dsimp only at h
    split at h <;> contradiction
  · intro h
    cases e : scan (B+1) T (collatz (B+1)) with
    | none => rw [update,e]
    | some x =>
      obtain ⟨t,lt,lo⟩ := scan_time e
      have up := h t lt
      rw [citer,citer_comm] at up
      omega

theorem cycle_witness {B C T D : Nat} (ok : verifyCap B C=true)
    (e : update B C T= .cycle D) :
    ∃ r p, r%2=1 ∧ 1<r ∧ 0<p ∧ citer p r=r ∧
      (∀ t≤p, citer t r%2=1 → ChainReading.firstSweepSeat 3 (citer t r)≤D) ∧
      (∃ t≤p, citer t r%2=1 ∧ C<ChainReading.firstSweepSeat 3 (citer t r)) := by
  simp only [verifyCap,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at ok
  have found : circleOddCycleCheck D=true := by
    unfold update at e
    split at e
    · contradiction
    · dsimp only at e
      split at e
      · next h => cases e; rwa [← cycle_suffix ok.2]
      · contradiction
  obtain ⟨r,p,o,b,h,ret,cap⟩ := (circleOddCycleCheck_iff D).mp found
  refine ⟨r,p,o,b,h,ret,cap,?_⟩
  by_contra! miss
  have bad := (circleOddCycleCheck_iff C).mpr ⟨r,p,o,b,h,ret,miss⟩
  simp [ok.2] at bad

theorem update_sound {B C S D : Nat} (ok : verifyCap B C=true)
    (next : update B C S= .accepted D) : verifyCap (B+1) D=true := by
  simp only [verifyCap,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at ok
  cases e : scan (B+1) S (collatz (B+1)) with
  | none => simp [update,e] at next
  | some x =>
    obtain ⟨T,hT⟩ := new_capacity ok.1 e
    rw [update,e] at next
    dsimp only at next
    split at next
    · contradiction
    · next h =>
      cases next
      rw [cycle_suffix ok.2] at h
      simp only [verifyCap,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true']
      exact ⟨capped_time hT,by simpa using h⟩

theorem update_exact {B C D : Nat} (ok : verifyCap B C=true) :
    update B C (2*D+2-(B+1))= .accepted D ↔ verifyCap (B+1) D=true := by
  constructor
  · exact update_sound ok
  · intro goal
    have curr := ok
    simp only [verifyCap,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at curr goal
    obtain ⟨_,x,_,e⟩ := member goal.1 (B+1) (by omega) le_rfl
    obtain ⟨T,hT⟩ := new_capacity curr.1 e
    have eq := Nat.le_antisymm ((least hT D).mpr (all_times goal.1))
      ((least goal.1 _).mpr (all_times hT))
    rw [update,e]
    let v := max (need (B+1)) (max C x)
    change (if addedCycles C v then Outcome.cycle v else Outcome.accepted v) = .accepted D
    rw [show v=D from eq,cycle_suffix curr.2,goal.2]
    rfl

theorem updates_iff :
    (∀ n, 0<n → ∃ t, citer t n=1) ↔
    ∀ B C, Frontier B C → ∃ T D, update B C T= .accepted D := by
  rw [record_induction]
  constructor
  · intro h B C edge
    obtain ⟨D,_,e⟩ := h B C edge
    exact ⟨_,D,(update_exact edge.2.1).mpr e⟩
  · intro h B C edge
    obtain ⟨T,D,e⟩ := h B C edge
    have next := update_sound edge.2.1 e
    refine ⟨D,?_,next⟩
    obtain ⟨_,_,_,t,_,high,_⟩ := edge
    simp only [verifyCap,Bool.and_eq_true,beq_iff_eq] at next
    have := full_bound next.1 (B+1) (by omega) le_rfl (t+1)
    omega
end FirstExit

import FirstExit
import JosephusPeakBridge

namespace FirstExit
open CollatzIterate CollatzBridgeNoMeet CollatzBridgeSuff JosephusPeakBridge InverseClockChecker

def FitsSeed (n H : Nat) : Prop :=
  (∃ t, citer t n=1) ∧ ∀ t, citer t n≤H

def FitsBatch (B H : Nat) := ∀ n, 0<n → n≤B → FitsSeed n H

/-- Every nonunit odd label in the initial interval meets a smaller label
within the same height-restricted Josephus rank graph. -/
def Cleared (B H : Nat) := ∀ n, n%2=1 → 1<n → n≤B → OddClearedAt n H

theorem seed_to_clear {n H : Nat} (fit : FitsSeed n H) (odd : n%2=1) (big : 1<n) :
    OddClearedAt n H := by
  obtain ⟨⟨t,hit⟩,bound⟩ := fit
  have cap : n≤H := bound 0
  let x : PeakState H := ⟨n,by omega,cap⟩
  let y : PeakState H := ⟨1,by omega,by omega⟩
  have path : Relation.EqvGen PeakEdge x y := by
    apply (peak_component_iff_common_iterate x y).mpr
    refine ⟨t,0,hit,fun i _ => ⟨CycleMinimal.citer_pos n (by omega) i,bound i⟩,?_⟩
    intro j hj
    rw [show j=0 by omega,citer]
    exact y.property
  obtain ⟨w,lt,join⟩ := (smaller_peak_source_iff_josephus_rank x).mp ⟨y,big,path⟩
  exact ⟨core x,w,oddAnchor_odd odd,lt,join⟩

theorem clear_to_seed {n H : Nat} (clear : OddClearedAt n H)
    (prior : ∀ w, 0<w → w<n → FitsSeed w H) : FitsSeed n H := by
  obtain ⟨x,y,hx,lt,join⟩ := clear
  have path := (peak_component_iff_josephus_rank x.val y.val).mpr (by simpa using join)
  obtain ⟨a,b,hit,front,_⟩ := (peak_component_iff_common_iterate _ _).mp path
  rw [hx] at hit front
  obtain ⟨go,cap⟩ := prior _ y.val.property.1 lt
  refine ⟨reaches_one_of_common_iterate _ _ _ _ hit go,?_⟩
  intro t
  by_cases small : t≤a
  · exact (front t small).2
  rw [← Nat.sub_add_cancel (by omega : a≤t),cadd,hit,← cadd]
  exact cap _

theorem batch_iff {B H : Nat} (b : 0<B) :
    FitsBatch B H ↔ 4≤H ∧ B≤H ∧ Cleared B H := by
  constructor
  · intro h
    exact ⟨(h 1 (by decide) b).2 1,(h B b le_rfl).2 0,
      fun n o big le => seed_to_clear (h n (by omega) le) o big⟩
  · rintro ⟨h4,le,clear⟩ n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro pos cap
      by_cases unit : n=1
      · subst n
        refine ⟨⟨0,rfl⟩,?_⟩
        have cycle (t : Nat) : citer t 1=1 ∨ citer t 1=4 ∨ citer t 1=2 := by
          induction t with
          | zero => exact .inl rfl
          | succ t step => rw [citer];rcases step with e|e|e <;> rw [e] <;> decide
        exact fun t => by have := cycle t;omega
      rcases Nat.mod_two_eq_zero_or_one n with e|o
      · obtain ⟨⟨t,ht⟩,h⟩ := ih (n/2) (by omega) (by omega) (by omega)
        refine ⟨⟨t+1,by rw [citer,citer_comm,collatz_even e,ht]⟩,?_⟩
        rintro (_|j)
        · rw [citer];omega
        · rw [citer,citer_comm,collatz_even e];exact h _
      · exact clear_to_seed (clear n o (by omega) cap) (fun w p l => ih w l p (by omega))


/-- For B at least three, the last odd label forces both height bounds. -/
theorem coverage_iff {B H : Nat} (b : 3≤B) : FitsBatch B H ↔ Cleared B H := by
  rw [batch_iff (by omega : 0<B)]
  refine ⟨fun h => h.2.2,fun h => ?_⟩
  let x := if B%2=1 then B else B-1
  have ox : x%2=1 := by unfold x; split <;> omega
  have hi : B≤x+1 ∧ x≤B ∧ 3≤x := by unfold x;split <;> omega
  have c := h x ox (by omega) hi.2.1
  have cap : x≤H := by
    obtain ⟨u,_,hu,_⟩ := c
    exact hu ▸ u.val.property.2
  have lb : 2*x≤H := by
    by_contra! lt
    exact no_odd_clearance_before_first_admissions ox cap (.inl lt) c
  exact ⟨by omega,by omega,h⟩

/-- Conditional on convergence of this finite batch, C is the largest
required odd seat. The last necessary rank edge costs twice (C+1). -/
theorem exact_height {B T C : Nat} (b : 3≤B)
    (old : collect B T B=some C) (go : ∀ n, 0<n → n≤B → ∃ t, citer t n=1) (H : Nat) :
    Cleared B H ↔ 2*C+2≤H := by
  rw [← coverage_iff b]
  constructor
  · intro h
    obtain ⟨n,pos,le,t,e⟩ := full_peak (by omega) old
    exact e ▸ (h n pos le).2 t
  · exact fun h n p l => ⟨go n p l,fun t => (full_bound old n p l t).trans h⟩

theorem seat_shape {B T C : Nat} (b : 0<B) (ok : collect B T B=some C) :
    ∃ k, C=3*k+1 := by
  have cp : 1≤C := all_times ok 1 (by decide) b 0
  have h := mt (least ok (C-1)).mpr (by omega)
  push Not at h
  obtain ⟨n,pos,le,t,hit⟩ := h
  have cap := all_times ok n pos le t
  unfold need at hit cap
  split at hit
  next o =>
    rw [ite_eq_left o] at cap
    unfold ChainReading.firstSweepSeat at cap hit
    exact ⟨citer t n/2,by omega⟩
  next _ => omega

theorem last_rank {B T C : Nat} (b : 3≤B) (old : collect B T B=some C)
    (go : ∀ n, 0<n → n≤B → ∃ t, citer t n=1) :
    ∃ k, C=3*k+1 ∧ ∃ a : OddPeakState (6*k+4), a.val.val≤B ∧ RankNewlyCovered k a := by
  classical
  obtain ⟨k,hk⟩ := seat_shape (by omega) old
  have now := (exact_height b old go (6*k+4)).mpr (by omega)
  have prev := mt (exact_height b old go (6*k+3)).mp (by omega)
  unfold Cleared at prev
  push Not at prev
  obtain ⟨n,odd,big,le,no⟩ := prev
  obtain ⟨a,y,ha,lt,join⟩ := now n odd big le
  refine ⟨k,hk,a,by omega,?_,y,join,by omega⟩
  intro w e
  by_contra! less
  exact no ⟨beforeRankAdmission k a,beforeRankAdmission k w,ha,
    by change w.val.val<n;omega,e⟩

theorem unique_last {B T C k : Nat} (b : 3≤B) (old : collect B T B=some C)
    (go : ∀ n, 0<n → n≤B → ∃ t, citer t n=1) (eq : C=3*k+1) :
    ∃! a : OddPeakState (6*k+4), a.val.val≤B ∧ RankNewlyCovered k a := by
  obtain ⟨l,hl,x,lo,hx⟩ := last_rank b old go
  have e : l=k := by omega
  subst l
  have openEdge : ¬RankCloses (2*k+1) (by omega) :=
    fun h => rank_closing_clears_none k h ⟨x,hx⟩
  have un := (rank_unique_clearance_iff_not_closing k).mpr openEdge
  exact ⟨x,⟨lo,hx⟩,fun y hy => un.unique hy.2 hx⟩

theorem increase_iff {B T S C D k : Nat} (b : 3≤B)
    (old : collect B T B=some C) (next : collect (B+1) S (B+1)=some D)
    (go : ∀ n, 0<n → n≤B+1 → ∃ t, citer t n=1) (eq : D=3*k+1) :
    C<D ↔ ∃ a : OddPeakState (6*k+4), a.val.val=B+1 ∧ RankNewlyCovered k a := by
  have prior (n : Nat) (p : 0<n) (le : n≤B) := go n p (by omega)
  have ordered : C≤D := (least old D).mpr (fun n p le => all_times next n p (by omega))
  constructor
  · intro lt
    have prev := (exact_height b old prior (6*k+3)).mpr (by omega)
    have fail := mt (exact_height (by omega) next go (6*k+3)).mp (by omega)
    have now := (exact_height (by omega) next go (6*k+4)).mpr (by omega)
    unfold Cleared at fail
    push Not at fail
    obtain ⟨n,o,big,le,no⟩ := fail
    have isNew : n=B+1 := by
      by_contra h
      exact no (prev n o big (by omega))
    obtain ⟨a,y,ha,ly,e⟩ := now n o big le
    refine ⟨a,ha.trans isNew,?_,y,e,by omega⟩
    intro v j
    by_contra! smaller
    exact no ⟨beforeRankAdmission k a,beforeRankAdmission k v,ha,
      by change v.val.val<n;omega,j⟩
  · rintro ⟨a,ha,fresh⟩
    by_contra! h
    obtain ⟨w,⟨lo,hw⟩,_⟩ := unique_last b old prior (show C=3*k+1 by omega)
    have openEdge : ¬RankCloses (2*k+1) (by omega) :=
      fun cl => rank_closing_clears_none k cl ⟨w,hw⟩
    have same := ((rank_unique_clearance_iff_not_closing k).mpr openEdge).unique fresh hw
    rw [same] at ha
    omega

theorem exact_update_event {B C T D k : Nat} (b : 3≤B) (curr : verifyCap B C=true)
    (ok : update B C T= .accepted D) (eq : D=3*k+1) :
    C<D ↔ ∃ a : OddPeakState (6*k+4), a.val.val=B+1 ∧ RankNewlyCovered k a := by
  have next := update_sound curr ok
  simp only [verifyCap,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at curr next
  have cert : certify (B+1) (2*D+2-(B+1))=true := by rw [certify,next.1];simp [next.2]
  exact increase_iff b curr.1 next.1 (sound cert) eq

open JosephusCircleRecovery Finset

/-- A local test for a proposed strict increase. The lower height fails
for the new seed, while all earlier seeds already fit there. -/
theorem rank_test {B C D : Nat} (b : 3≤B) (ok : verifyCap B C=true)
    (gt : C<D) (odd : (B+1)%2=1) :
    update B C (2*D+2-(B+1))= .accepted D ↔
      OddClearedAt (B+1) (2*(D+1)) ∧ ¬OddClearedAt (B+1) (2*D+1) ∧
      circleOddCycleCheck D=false := by
  rw [update_exact ok]
  simp only [verifyCap,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at ok ⊢
  have base : certify B (2*C+2-B)=true := by rw [certify,ok.1];simp [ok.2]
  have prior := (exact_height b ok.1 (sound base) (2*D+1)).mpr (by omega)
  have higher := (exact_height b ok.1 (sound base) (2*(D+1))).mpr (by omega)
  constructor
  · rintro ⟨next,clear⟩
    have cert : certify (B+1) (2*D+2-(B+1))=true := by rw [certify,next];simp [clear]
    have h := exact_height (show 3≤B+1 by omega) next (sound cert)
    refine ⟨(h _).mpr (by omega) _ odd (by omega) le_rfl,?_,clear⟩
    intro early
    have all : Cleared (B+1) (2*D+1) := by
      intro n o big le
      by_cases eq : n=B+1
      · rwa [eq]
      exact prior n o big (by omega)
    have := (h _).mp all
    omega
  · rintro ⟨now,prev,clear⟩
    have all : Cleared (B+1) (2*(D+1)) := by
      intro n o big le
      by_cases eq : n=B+1
      · rwa [eq]
      exact higher n o big (by omega)
    have fit := (coverage_iff (by omega : 3≤B+1)).mpr all
    have go (n : Nat) (p : 0<n) (le : n≤B+1) := (fit n p le).1
    have times (n : Nat) : ∃ t, 0<n → n≤B+1 → citer t (collatz n)≤B+1 := by
      by_cases pos : 0<n ∧ n≤B+1
      · obtain ⟨t,hit⟩ := go n pos.1 pos.2
        cases t with
        | zero =>
          change n=1 at hit
          exact ⟨0,by intro _ _;rw [hit,citer];change 4≤B+1;omega⟩
        | succ t =>
          rw [citer,citer_comm] at hit
          exact ⟨t,by omega⟩
      · exact ⟨0,fun p l => (pos ⟨p,l⟩).elim⟩
    choose f hf using times
    let T := (range (B+2)).sup f
    obtain ⟨E,hE⟩ := (fits_iff (B+1) T).mpr (by
      intro n p le
      exact ⟨f n,le_sup (f:=f) (mem_range.mpr (by omega)),by rw [citer,citer_comm];exact hf n p le⟩)
    have ex := exact_height (by omega : 3≤B+1) hE go
    have upper := (ex _).mp all
    have lower : D≤E := by
      by_contra! low
      exact prev ((ex _).mpr (by omega) _ odd (by omega) le_rfl)
    have eq : E=D := by omega
    subst E
    exact ⟨capped_time hE,clear⟩

/-- Only the first clearance of the new label, plus the cycle test at
the matching capacity, is required for a record extension. -/
theorem all_iff_rank_extension :
    (∀ n, 0<n → ∃ t, citer t n=1) ↔
    ∀ B C, 3≤B → Frontier B C → ∃ D>C,
      OddClearedAt (B+1) (2*(D+1)) ∧ ¬OddClearedAt (B+1) (2*D+1) ∧
      circleOddCycleCheck D=false := by
  rw [record_induction]
  constructor
  · intro h B C b f
    obtain ⟨D,gt,v⟩ := h B C f
    have odd : (B+1)%2=1 := by have := f.2.2.1;omega
    exact ⟨D,gt,(rank_test b f.2.1 gt odd).mp ((update_exact f.2.1).mpr v)⟩
  · intro h B C f
    have mod := f.2.2.1
    by_cases b : 3≤B
    · obtain ⟨D,gt,e⟩ := h B C b f
      exact ⟨D,gt,(update_exact f.2.1).mp ((rank_test b f.2.1 gt (by omega)).mpr e)⟩
    have two : B=2 := by omega
    subst B
    have c : C=1 := unique f.2.1 (by decide +kernel)
    exact ⟨7,by omega,by decide +kernel⟩
end FirstExit

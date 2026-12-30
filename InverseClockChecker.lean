import CollatzBridgeNoMeet
import CycleActualCounts

/-! A complete exact checker for specified clocks, and a conditional reduction of the global conjecture to exhaustiveness. -/

open CollatzIterate

namespace InverseClockChecker

/-- Generate just the candidates obtained by inverting the even and odd
arithmetic rules, then independently check the actual step. -/
def predecessors (x : Nat) : List Nat :=
  [2*x, (x-1)/3].filter (fun y => decide (collatz y = x))

theorem mem_predecessors_iff (x y : Nat) : y ∈ predecessors x ↔ collatz y = x := by
  simp only [predecessors, List.mem_filter, decide_eq_true_eq]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    simp only [List.mem_cons]
    rcases Nat.mod_two_eq_zero_or_one y with e | o
    · left
      rw [collatz_even e] at h
      omega
    · right
      rw [collatz_odd o] at h
      omega

/-- The bounded search is on predecessor branches, not on all smaller seeds. -/
def smallerPreimage (root : Nat) : Nat → Nat → Bool
  | 0, x => decide (x < root)
  | fuel+1, x =>
    decide (x < root) || (predecessors x).any (smallerPreimage root fuel)

theorem smallerPreimage_iff (root fuel x : Nat) :
    smallerPreimage root fuel x = true ↔
      ∃ m < root, ∃ b ≤ fuel, citer b m = x := by
  induction fuel generalizing x with
  | zero =>
    constructor
    · intro h
      exact ⟨x, of_decide_eq_true h, 0, Nat.le_refl 0, rfl⟩
    · rintro ⟨m, hm, b, hb, he⟩
      have z : b = 0 := by omega
      subst b
      change m = x at he
      subst m
      exact decide_eq_true hm
  | succ fuel ih =>
    simp only [smallerPreimage, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
    constructor
    · rintro (small | ⟨y, hy, accepted⟩)
      · exact ⟨x, small, 0, Nat.zero_le _, rfl⟩
      · obtain ⟨m, hm, b, hb, he⟩ := (ih y).mp accepted
        refine ⟨m, hm, b+1, Nat.succ_le_succ hb, ?_⟩
        change collatz (citer b m) = x
        rw [he]
        exact (mem_predecessors_iff x y).mp hy
    · rintro ⟨m, hm, b, hb, he⟩
      cases b with
      | zero =>
        change m = x at he
        subst m
        exact Or.inl hm
      | succ b =>
        right
        exact ⟨citer b m, (mem_predecessors_iff x _).mpr he,
          (ih _).mpr ⟨m, hm, b, Nat.le_of_succ_le_succ hb, rfl⟩⟩

def boundedSmallerMeeting (n A B : Nat) : Bool :=
  (List.range (A+1)).any (fun a => smallerPreimage n B (citer a n))

theorem boundedSmallerMeeting_iff (n A B : Nat) :
    boundedSmallerMeeting n A B = true ↔
      ∃ a ≤ A, ∃ b ≤ B, ∃ m < n, citer a n = citer b m := by
  simp only [boundedSmallerMeeting, List.any_eq_true, List.mem_range, smallerPreimage_iff]
  constructor
  · rintro ⟨a, ha, m, hm, b, hb, h⟩
    exact ⟨a, by omega, b, hb, m, hm, h.symm⟩
  · rintro ⟨a, ha, b, hb, m, hm, h⟩
    exact ⟨a, by omega, m, hm, b, hb, h.symm⟩

theorem boundedSmallerMeeting_false_iff (n A B : Nat) :
    boundedSmallerMeeting n A B = false ↔
      ∀ a ≤ A, ∀ b ≤ B, ∀ m < n, citer a n ≠ citer b m := by
  constructor
  · intro rejected a ha b hb m hm eq
    have accepted := (boundedSmallerMeeting_iff n A B).mpr ⟨a, ha, b, hb, m, hm, eq⟩
    rw [rejected] at accepted
    contradiction
  · intro noMeet
    cases h : boundedSmallerMeeting n A B with
    | false => rfl
    | true =>
      obtain ⟨a, ha, b, hb, m, hm, eq⟩ := (boundedSmallerMeeting_iff n A B).mp h
      exact (noMeet a ha b hb m hm eq).elim

/-- A rejected finite clock box excludes the permitted source odd-step
budget even for sources with no a priori standard clock bound. The
zero-clock source already tests descent of the target prefix. -/
theorem odd_budget_excluded_of_rejected {x A B : Nat}
    (reject : boundedSmallerMeeting x A (3*B-1) = false)
    {a b w : Nat} (ha : a≤A) (small : w<x) (odds : countOdd b w≤B) :
    citer a x ≠ citer b w := by
  have none := (boundedSmallerMeeting_false_iff x A (3*B-1)).mp reject
  have floor : x≤citer a x := by
    apply Nat.le_of_not_gt
    intro lt
    exact none a ha 0 (Nat.zero_le _) (citer a x) lt rfl
  intro eq
  rw [eq] at floor
  have clock := smaller_source_clock_lt small floor
  exact none a ha b (by omega) w small eq

/-- A controlled example separating two source odd steps from three.
The negative certificate covers every smaller seed, not a sample of
sources, and every standard source clock under that odd-step budget. -/
theorem three_odd_meeting_34111 :
    (∀ a≤19, ∀ b w : Nat, w<34111 → countOdd b w≤2 →
      citer a 34111 ≠ citer b w) ∧
    (∀ a≤19, 34111≤citer a 34111) ∧
    0<32379 ∧ 32379<34111 ∧ citer 19 34111=109282 ∧
      citer 6 32379=109282 ∧ countOdd 6 32379=3 := by
  have reject : boundedSmallerMeeting 34111 19 (3*2-1) = false := by decide
  refine ⟨?_,?_,by decide,by decide,by decide,by decide,by decide⟩
  · intro a ha b w small odds
    exact odd_budget_excluded_of_rejected reject ha small odds
  · intro a ha
    apply Nat.le_of_not_gt
    intro lt
    exact odd_budget_excluded_of_rejected reject ha lt (b:=0) (by change 0≤2; decide) rfl

private theorem sameBranch_injective {u v : Nat} (parity : u%2=v%2)
    (meet : collatz u=collatz v) : u=v := by
  by_cases even : u%2=0
  · rw [collatz_even even,collatz_even (by omega : v%2=0)] at meet
    omega
  · rw [collatz_odd (by omega : u%2=1),collatz_odd (by omega : v%2=1)] at meet
    omega

private theorem oppositeBranch_modSix {u v : Nat} (parity : u%2≠v%2)
    (meet : collatz u=collatz v) : collatz u%6=4 := by
  by_cases even : u%2=0
  · rw [meet,collatz_odd (by omega : v%2=1)]
    omega
  · rw [collatz_odd (by omega : u%2=1)]
    omega

/-- Delete the common suffix of a meeting until one clock is zero or
the two previous states enter through distinct branches. The number of
deleted standard steps is the same on the two sides. -/
theorem meeting_cut (x w a b : Nat) (meet : citer a x=citer b w) :
    ∃ i j d : Nat, a=i+d ∧ b=j+d ∧ citer i x=citer j w ∧
      (i=0 ∨ j=0 ∨
        (0 < i ∧ 0<j ∧ citer (i-1) x%2≠citer (j-1) w%2 ∧ citer i x%6=4)) := by
  induction a generalizing b with
  | zero => exact ⟨0,b,0,rfl,rfl,meet,Or.inl rfl⟩
  | succ a ih =>
    cases b with
    | zero => exact ⟨a+1,0,0,rfl,rfl,meet,Or.inr (Or.inl rfl)⟩
    | succ b =>
      have h : collatz (citer a x)=collatz (citer b w) := meet
      by_cases same : citer a x%2=citer b w%2
      · obtain ⟨i,j,d,hi,hj,cut,shape⟩ :=
          ih b (sameBranch_injective same h)
        exact ⟨i,j,d+1,by omega,by omega,cut,shape⟩
      · refine ⟨a+1,b+1,0,rfl,rfl,meet,Or.inr (Or.inr ⟨by omega,by omega,?_,?_⟩)⟩
        · simpa only [Nat.add_sub_cancel] using same
        · exact oppositeBranch_modSix same h

/-- The inverse branch other than the one actually taken by the target.
It must be tested only where both branches can reach the endpoint. -/
def oppositePredecessor (y : Nat) : Nat :=
  if y%2=0 then (collatz y-1)/3 else 2*collatz y

private theorem oppositePredecessor_valid {u : Nat} (h : collatz u%6=4) :
    collatz (oppositePredecessor u)=collatz u := by
  unfold oppositePredecessor
  by_cases he : u%2=0
  · rw [ite_eq_left he]
    let z := collatz u
    have ez : 3*((z-1)/3)+1=z := by
      change z%6=4 at h
      omega
    have odd : ((z-1)/3)%2=1 := by
      change z%6=4 at h
      omega
    change collatz ((z-1)/3)=z
    rw [collatz_odd odd,ez]
  · rw [ite_eq_right he,collatz_even (by omega)]
    omega

private theorem oppositePredecessor_eq {u v : Nat} (parity : u%2≠v%2)
    (meet : collatz u=collatz v) : oppositePredecessor u=v := by
  unfold oppositePredecessor
  by_cases he : u%2=0
  · rw [ite_eq_left he,meet,collatz_odd (by omega : v%2=1)]
    omega
  · rw [ite_eq_right he,meet,collatz_even (by omega : v%2=0)]
    omega

/-- Same bounded query, with reverse search only at the original seed
and at actual two-branch joins. A positive-budget guard avoids treating
the other predecessor as a zero-clock source of the endpoint. -/
def spliceSmallerMeeting (x A B : Nat) : Bool :=
  smallerPreimage x B x ||
    (List.range A).any (fun i =>
      let y := citer i x
      let z := collatz y
      decide (z<x) ||
        (decide (0<B ∧ z%6=4) && smallerPreimage x (B-1) (oppositePredecessor y)))

/-- Skipping the common suffix preserves the whole bounded query for
every pair of independent target and source clock budgets. -/
theorem spliceSmallerMeeting_eq (x A B : Nat) :
    spliceSmallerMeeting x A B=boundedSmallerMeeting x A B := by
  have iff : spliceSmallerMeeting x A B=true ↔ boundedSmallerMeeting x A B=true := by
    simp only [spliceSmallerMeeting, Bool.or_eq_true, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq, smallerPreimage_iff, boundedSmallerMeeting_iff]
    constructor
    · rintro (⟨w,hw,b,hb,eq⟩ | ⟨i,hi,drop|⟨⟨bp,zmod⟩,w,hw,b,hb,eq⟩⟩)
      · exact ⟨0,by omega,b,hb,w,hw,eq.symm⟩
      · exact ⟨i+1,by omega,0,by omega,_,drop,rfl⟩
      · refine ⟨i+1,by omega,b+1,by omega,w,hw,?_⟩
        change collatz (citer i x)=collatz (citer b w)
        rw [eq,oppositePredecessor_valid zmod]
    · rintro ⟨a,ha,b,hb,w,hw,eq⟩
      obtain ⟨i,j,d,hi,hj,same,form⟩ := meeting_cut x w a b eq
      rcases form with h|h|⟨ip,jp,parity,zmod⟩
      · exact Or.inl ⟨w,hw,j,by omega,by simpa only [h,citer] using same.symm⟩
      · have bp : citer i x < x := by
          rw [same,h,citer]
          exact hw
        have ineq : 0 < i := by
          apply Nat.pos_of_ne_zero
          intro zero
          rw [zero,citer] at bp
          omega
        exact Or.inr ⟨i-1,by omega,Or.inl (by
          change citer (i-1+1) x<x
          rwa [show i-1+1=i by omega])⟩
      · have ia : i=i-1+1 := by omega
        have jb : j=j-1+1 := by omega
        have eq' : collatz (citer (i-1) x)=collatz (citer (j-1) w) := by
          change citer (i-1+1) x=citer (j-1+1) w
          rwa [← ia,← jb]
        refine Or.inr ⟨i-1,by omega,Or.inr ⟨⟨by omega,?_⟩,w,hw,j-1,by omega,?_⟩⟩
        · change citer (i-1+1) x%6=4
          rwa [← ia]
        · exact (oppositePredecessor_eq parity eq').symm
  cases h : spliceSmallerMeeting x A B <;> cases q : boundedSmallerMeeting x A B
  · rfl
  · have no := iff.mpr q
    rw [h] at no
    contradiction
  · have no := iff.mp h
    rw [q] at no
    contradiction
  · rfl

/-- Exercise both outcomes and the exceptional clock-zero cases. -/
theorem splice_meeting_fixtures :
    spliceSmallerMeeting 34111 19 5=false ∧
    spliceSmallerMeeting 34111 19 6=true ∧
    spliceSmallerMeeting 31999 38 4=true ∧
    spliceSmallerMeeting 7847 0 2=true ∧
    spliceSmallerMeeting 5 3 0=true ∧
    spliceSmallerMeeting 5 2 0=false := by decide

/-- Above the original seed, an odd incoming target branch cannot be
joined from its other predecessor by a smaller source with at most
two odd steps, regardless of the source's standard-clock length. -/
theorem odd_target_other_branch_needs_three {x w y p : Nat}
    (small : w < x) (floor : x ≤ y) (odd : y % 2 = 1)
    (reaches : citer p w = oppositePredecessor y) :
    3 ≤ countOdd p w := by
  apply Nat.le_of_not_gt
  intro few
  have bound := citer_two_odd_upper (by omega : countOdd p w ≤ 2)
  rw [reaches,oppositePredecessor,ite_eq_right (by omega : y % 2 ≠ 0),
    collatz_odd odd] at bound
  omega

/-- The orientation cannot be discarded at unrestricted budgets:
the first accepted target time in this box uses the odd incoming
target branch and the other source has seven odd steps. -/
theorem odd_target_branch_fixture :
    boundedSmallerMeeting 1275 5 16=false ∧
    citer 5 1275=1435 ∧ citer 6 1275=4306 ∧
    0<1007 ∧ 1007<1275 ∧ citer 15 1007=8612 ∧
    citer 16 1007=4306 ∧ countOdd 15 1007=7 := by decide

private theorem iterate_zero (k : Nat) : citer k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [citer, ih, collatz]

/-- Exhaustiveness of the adaptive checker would imply the exact original
conjecture. This does not supply an accepting budget at every seed. -/
theorem global_reaches_one_iff_checker_exhaustive :
    (∀ n : Nat, 0 < n → ∃ t, citer t n = 1) ↔
      (∀ n : Nat, 1 < n → ∃ T, boundedSmallerMeeting n T T = true) := by
  constructor
  · intro global n hn
    obtain ⟨t, ht⟩ := global n (by omega)
    refine ⟨t, (boundedSmallerMeeting_iff n t t).mpr ?_⟩
    exact ⟨t, Nat.le_refl _, 0, Nat.zero_le _, 1, hn, ht⟩
  · intro all n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases one : n = 1
      · subst n
        exact ⟨0, rfl⟩
      · obtain ⟨T, proof⟩ := all n (by omega)
        obtain ⟨a, _, b, _, m, hm, meet⟩ := (boundedSmallerMeeting_iff n T T).mp proof
        have mpos : 0 < m := by
          by_contra! z
          have zero : m = 0 := by omega
          subst m
          rw [iterate_zero] at meet
          exact (Nat.ne_of_gt (CycleMinimal.citer_pos n hn a)) meet
        exact CollatzBridgeNoMeet.reaches_one_of_common_iterate n m a b meet (ih m hm mpos)


set_option maxRecDepth 4096 in
theorem witness_replay :
    boundedSmallerMeeting 9 2 2 = false ∧
    boundedSmallerMeeting 9 3 0 = true ∧
    boundedSmallerMeeting 32799 11 11 = false ∧ citer 98 32799 = 1 := by decide


section PeakComponents

/-- In a deterministic partial transition system, every undirected
zigzag can be straightened into a pair of forward paths to one vertex.
The paths use only edges of the given relation, so edge restrictions
such as a peak ceiling are not lost in straightening. -/
theorem zigzag_iff_common_future {α : Type*} {r : α → α → Prop}
    (det : Relator.RightUnique r) (x y : α) :
    Relation.EqvGen r x y ↔
      ∃ u, Relation.ReflTransGen r x u ∧ Relation.ReflTransGen r y u := by
  have equiv : Equivalence (Relation.Join (Relation.ReflTransGen r)) :=
    Relation.equivalence_join_reflTransGen (fun a b c ab ac =>
      ⟨b, Relation.ReflGen.refl, by rw [det ab ac]⟩)
  constructor
  · intro h
    induction h with
    | rel a b h => exact ⟨b, Relation.ReflTransGen.single h, Relation.ReflTransGen.refl⟩
    | refl a => exact equiv.refl a
    | symm _ _ _ ih => exact equiv.symm ih
    | trans _ _ _ _ _ hab hbc => exact equiv.trans hab hbc
  · rintro ⟨u,hx,hy⟩
    exact Relation.EqvGen.trans _ _ _ (Relation.reflTransGen_le_eqvGen r _ _ hx)
      (Relation.EqvGen.symm _ _ (Relation.reflTransGen_le_eqvGen r _ _ hy))

/-- Only positive states up to the supplied ceiling belong to the graph. -/
def PeakState (H : Nat) := {n : Nat // 0<n ∧ n≤H}

def PeakEdge {H : Nat} (x y : PeakState H) : Prop := collatz x.val=y.val

/-- Reading a restricted forward path gives a true standard clock whose
whole prefix stays in the height domain. -/
theorem peak_path_iff {H : Nat} (x y : PeakState H) :
    Relation.ReflTransGen PeakEdge x y ↔
      ∃ a, citer a x.val=y.val ∧ ∀ i≤a, 0<citer i x.val ∧ citer i x.val≤H := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0,rfl,fun i hi => by rw [show i=0 by omega]; exact x.property⟩
    | @tail b c _ e ih =>
      obtain ⟨a,eq,within⟩ := ih
      have last : citer (a+1) x.val=c.val := by
        change collatz (citer a x.val)=c.val
        rw [eq]
        exact e
      exact ⟨a+1,last,fun i hi => by
        by_cases h : i≤a
        · exact within i h
        · rw [show i=a+1 by omega,last]
          exact c.property⟩
  · rintro ⟨a,eq,within⟩
    induction a generalizing y with
    | zero =>
      have h : x=y := Subtype.ext eq
      subst y
      exact Relation.ReflTransGen.refl
    | succ a ih =>
      let v : PeakState H := ⟨citer a x.val,within a (by omega)⟩
      exact (ih v rfl (fun i hi => within i (by omega))).tail eq

/-- Connectivity in the height-restricted undirected Collatz graph is
exactly genuine forward coalescence with the same peak ceiling. No
bound on either clock is assumed. -/
theorem peak_component_iff_common_iterate {H : Nat} (x y : PeakState H) :
    Relation.EqvGen PeakEdge x y ↔
      ∃ a b, citer a x.val=citer b y.val ∧
        (∀ i≤a, 0<citer i x.val ∧ citer i x.val≤H) ∧
        (∀ i≤b, 0<citer i y.val ∧ citer i y.val≤H) := by
  have det : Relator.RightUnique (@PeakEdge H) :=
    fun _ _ _ h₁ h₂ => Subtype.ext (h₁.symm.trans h₂)
  rw [zigzag_iff_common_future det]
  constructor
  · rintro ⟨u,hx,hy⟩
    obtain ⟨a,ha,hA⟩ := (peak_path_iff x u).1 hx
    obtain ⟨b,hb,hB⟩ := (peak_path_iff y u).1 hy
    exact ⟨a,b,ha.trans hb.symm,hA,hB⟩
  · rintro ⟨a,b,eq,ha,hb⟩
    let u : PeakState H := ⟨citer a x.val,ha a (Nat.le_refl a)⟩
    exact ⟨u,(peak_path_iff x u).2 ⟨a,rfl,ha⟩,(peak_path_iff y u).2 ⟨b,eq.symm,hb⟩⟩

/-- The larger endpoint determines when each edge enters the filtration.
A self-loop cannot affect a component and never occurs at a positive
state in the standard Collatz step. -/
theorem peak_edge_at_larger_endpoint {v w : Nat} (pos : 0<w) (lt : w<v) :
    (collatz v=w ∨ collatz w=v) ↔ v=2*w ∨ v=3*w+1 ∧ w%2=1 := by
  constructor
  · rintro (h|h)
    · rcases Nat.mod_two_eq_zero_or_one v with e|o
      · rw [collatz_even e] at h
        exact Or.inl (by omega)
      · rw [collatz_odd o] at h
        omega
    · rcases Nat.mod_two_eq_zero_or_one w with e|o
      · rw [collatz_even e] at h
        omega
      · rw [collatz_odd o] at h
        exact Or.inr ⟨h.symm,o⟩
  · rintro (rfl|⟨rfl,odd⟩)
    · left
      rw [collatz_even (by omega)]
      omega
    · exact Or.inr (collatz_odd odd)

/-- A cut certificate excludes arbitrary zigzags, and therefore all
bounded-peak forward meetings, without imposing any clock limit. -/
theorem peak_component_preserves_cut {H : Nat} {P : PeakState H → Prop}
    (invariant : ∀ a b, PeakEdge a b → (P a ↔ P b))
    {x y : PeakState H} (h : Relation.EqvGen PeakEdge x y) : P x ↔ P y := by
  induction h with
  | rel a b h => exact invariant a b h
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ha hb => exact ha.trans hb

/-- A checkable boundary: the seed 11 can meet a smaller seed under a
common ceiling precisely when 22 is included. Below it, 11 is isolated;
at it, the actual path is 7 -> 22 -> 11. -/
theorem peak_threshold_eleven {H : Nat} (h : 11≤H) :
    (∃ w : PeakState H, w.val<11 ∧
      Relation.EqvGen PeakEdge (⟨11,by omega,h⟩ : PeakState H) w) ↔ 22≤H := by
  constructor
  · rintro ⟨w,small,join⟩
    by_contra! low
    have cut (a b : PeakState H) (e : PeakEdge a b) : (a.val=11 ↔ b.val=11) := by
      have ha := a.property.2
      have hb := b.property.2
      constructor
      · intro av
        change collatz a.val=b.val at e
        rw [av,show collatz 11=34 by decide] at e
        omega
      · intro bv
        change collatz a.val=b.val at e
        rw [bv] at e
        have he := (mem_predecessors_iff 11 a.val).2 e
        have members : predecessors 11=[22] := by decide
        rw [members,List.mem_singleton] at he
        omega
    have all := peak_component_preserves_cut cut join
    have eq : w.val=11 := all.mp rfl
    omega
  · intro tall
    let a : PeakState H := ⟨7,by omega,by omega⟩
    let b : PeakState H := ⟨22,by omega,tall⟩
    let x : PeakState H := ⟨11,by omega,h⟩
    have ab : PeakEdge a b := by change collatz 7=22; decide
    have bx : PeakEdge b x := by change collatz 22=11; decide
    exact ⟨a,by change 7<11; decide,Relation.EqvGen.symm _ _
      (Relation.EqvGen.trans _ _ _ (.rel _ _ ab) (.rel _ _ bx))⟩

/-- The remaining covering statement for this filtration is pointwise:
some finite height puts the given seed in a component with a smaller
positive state. It is not a consequence of the finite-height checker. -/
theorem reaches_one_iff_peak_component_coverage :
    (∀ n : Nat, 0<n → ∃ a, citer a n=1) ↔
    (∀ n : Nat, 1<n → ∃ (H : Nat) (x w : PeakState H), x.val=n ∧ w.val<n ∧
      Relation.EqvGen PeakEdge x w) := by
  constructor
  · intro reach n hn
    obtain ⟨a,ha⟩ := reach n (by omega)
    have bounds (j : Nat) : ∃ H, ∀ i≤j, 0<citer i n ∧ citer i n≤H := by
      induction j with
      | zero =>
        exact ⟨n,fun i hi => by
          rw [show i=0 by omega]
          change 0<n ∧ n≤n
          omega⟩
      | succ j ih =>
        obtain ⟨H,hH⟩ := ih
        refine ⟨max H (citer (j+1) n),fun i hi => ?_⟩
        by_cases small : i≤j
        · exact ⟨(hH i small).1,(hH i small).2.trans (Nat.le_max_left _ _)⟩
        · rw [show i=j+1 by omega]
          refine ⟨?_,Nat.le_max_right _ _⟩
          change 0<collatz (citer j n)
          have prev := (hH j (Nat.le_refl j)).1
          rcases Nat.mod_two_eq_zero_or_one (citer j n) with e|o
          · rw [collatz_even e]; omega
          · rw [collatz_odd o]; omega
    obtain ⟨H,within⟩ := bounds a
    have hnH := (within 0 (Nat.zero_le a)).2
    have h1H := (within a (Nat.le_refl a)).2
    rw [ha] at h1H
    let x : PeakState H := ⟨n,by omega,hnH⟩
    let w : PeakState H := ⟨1,by decide,h1H⟩
    refine ⟨H,x,w,rfl,hn,(peak_component_iff_common_iterate x w).2 ?_⟩
    exact ⟨a,0,ha,within,fun i hi => by rw [show i=0 by omega]; exact w.property⟩
  · intro cover n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro pos
      by_cases h : n=1
      · exact ⟨0,h⟩
      · obtain ⟨H,x,w,hx,small,join⟩ := cover n (by omega)
        obtain ⟨a,b,eq,_,_⟩ := (peak_component_iff_common_iterate x w).1 join
        rw [hx] at eq
        exact CollatzBridgeNoMeet.reaches_one_of_common_iterate n w.val a b eq
          (ih w.val small w.property.1)

end PeakComponents

end InverseClockChecker
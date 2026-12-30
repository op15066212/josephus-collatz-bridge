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


end InverseClockChecker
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
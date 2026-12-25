import CircleAffineClosure
import CircleScreenedMillion

namespace JosephusCircleRecovery.CircleReduction
open CollatzIterate

def millionOutside1 : List Nat := middleCertificates.flatMap (outsideBaseParents · 1048576)
def millionOutside2 : List Nat := reverseStep middleCertificates millionOutside1
def millionOutside3 : List Nat := reverseStep middleCertificates millionOutside2
def millionOutside4 : List Nat := reverseStep middleCertificates millionOutside3
def millionOutside : List Nat := millionOutside1 ++ millionOutside2 ++ millionOutside3 ++ millionOutside4

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem million_exhaustion :
    millionOutside1.length = 2082 ∧ millionOutside2.length = 111 ∧
    millionOutside3.length = 10 ∧ millionOutside4 = [4428187] ∧
    reverseStep middleCertificates millionOutside4 = [] := by decide

private theorem middle_small_positive : ∀ c ∈ middleCertificates, 0 < c.small.slope := by
  intro c hc
  simp only [middleCertificates, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> decide

theorem millionCatalogue_outside_complete {n fuel : Nat} (out : 1048576 ≤ n)
    (pass : affineChainCheck middleCertificates 1048576 fuel n = true) :
    n ∈ millionOutside := by
  apply affineChainCheck_outside_complete (k := fuel) (cs := middleCertificates) (floor := 1048576)
  · exact middle_small_positive
  · intro c hc x hx
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨c, hc, hx⟩)))
  · intro m hm c hc x h
    simp only [millionOutside, List.mem_append] at hm ⊢
    rcases hm with ((a | b) | d) | e
    · exact Or.inl (Or.inl (Or.inr (mem_reverseStep hc a h)))
    · exact Or.inl (Or.inr (mem_reverseStep hc b h))
    · exact Or.inr (mem_reverseStep hc d h)
    · have r := mem_reverseStep hc e h
      rw [million_exhaustion.2.2.2.2] at r
      exact False.elim (List.not_mem_nil r)
  · exact pass
  · exact out

theorem millionCatalogue_outside_exact {n : Nat} (out : 1048576 ≤ n) :
    (∃ k, affineChainCheck middleCertificates 1048576 k n = true) ↔ n ∈ millionOutside := by
  constructor
  · rintro ⟨k,h⟩
    exact millionCatalogue_outside_complete out h
  · intro h
    have first : ∀ x ∈ millionOutside1, AffineChain middleCertificates 1048576 1 x := by
      intro x hx
      obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp hx
      exact affineChain_of_mem_outsideBaseParents hc hx
    have second : ∀ x ∈ millionOutside2, AffineChain middleCertificates 1048576 2 x :=
      fun _ hx => affineChain_of_mem_reverseStep middle_small_positive first hx
    have third : ∀ x ∈ millionOutside3, AffineChain middleCertificates 1048576 3 x :=
      fun _ hx => affineChain_of_mem_reverseStep middle_small_positive second hx
    have fourth : ∀ x ∈ millionOutside4, AffineChain middleCertificates 1048576 4 x :=
      fun _ hx => affineChain_of_mem_reverseStep middle_small_positive third hx
    simp only [millionOutside, List.mem_append] at h
    rcases h with ((a | b) | c) | d
    · exact ⟨1, (affineChainCheck_iff ..).mpr (first n a)⟩
    · exact ⟨2, (affineChainCheck_iff ..).mpr (second n b)⟩
    · exact ⟨3, (affineChainCheck_iff ..).mpr (third n c)⟩
    · exact ⟨4, (affineChainCheck_iff ..).mpr (fourth n d)⟩

theorem millionCatalogue_max_reaches_one :
    ∃ t, citer t 4428187 = 1 := by
  have checked : affineChainCheck middleCertificates 1048576 4 4428187 = true := by decide
  exact affineChain_reaches_one (fun _ => reaches_one_below_1048576) checked

theorem millionCatalogue_outside_reaches_one {n : Nat} (mem : n ∈ millionOutside) :
    ∃ t, citer t n = 1 := by
  by_cases low : n < 1048576
  · have pos : 0 < n := by
      have all : millionOutside.all (fun x => decide (0 < x)) = true := by
        set_option maxRecDepth 24000 in decide
      exact of_decide_eq_true (List.all_eq_true.mp all n mem)
    exact reaches_one_below_1048576 pos low
  · obtain ⟨k, pass⟩ := (millionCatalogue_outside_exact (by omega)).mpr mem
    exact affineChain_reaches_one (fun _ => reaches_one_below_1048576) pass

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem millionCatalogue_bounds :
    millionOutside.all (fun n => decide (1048576 ≤ n ∧ n ≤ 4428187)) = true := by decide

theorem millionCatalogue_range_barrier {n : Nat} (high : 4428187 < n) (fuel : Nat) :
    affineChainCheck middleCertificates 1048576 fuel n = false := by
  cases h : affineChainCheck middleCertificates 1048576 fuel n with
  | false => rfl
  | true =>
    have mem := millionCatalogue_outside_complete (n := n) (fuel := fuel) (by omega) h
    have bound := of_decide_eq_true ((List.all_eq_true.mp millionCatalogue_bounds) n mem)
    omega

end JosephusCircleRecovery.CircleReduction

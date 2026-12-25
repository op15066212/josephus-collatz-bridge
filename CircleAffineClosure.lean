import CircleAffineChain

namespace JosephusCircleRecovery.CircleReduction

/-- Invert a certified affine child without searching over starts.
The inverse is used only when the small side has positive slope. -/
def affineParent (c : AffineMeeting.Certificate) (m : Nat) : Option Nat :=
  let q := (m - c.small.offset) / c.small.slope
  if c.check = true ∧ 0 < c.large.slope ∧ 0 < c.small.slope ∧ c.small.eval q = m then
    some (c.large.eval q)
  else none

private theorem form_parameter {a : AffineMeeting.Form} (pos : 0 < a.slope) (q : Nat) :
    (a.eval q - a.offset) / a.slope = q := by
  unfold AffineMeeting.Form.eval
  rw [Nat.add_sub_cancel, Nat.mul_comm]
  exact Nat.mul_div_left q pos

theorem affineParent_iff_affineChild {c : AffineMeeting.Certificate} {n m : Nat}
    (pos : 0 < c.small.slope) :
    affineParent c m = some n ↔ affineChild c n = some m := by
  constructor
  · intro h
    simp only [affineParent] at h
    split at h
    · rename_i good
      calc
        affineChild c n = affineChild c (c.large.eval ((m - c.small.offset) / c.small.slope)) :=
          congrArg (affineChild c) (Option.some.inj h).symm
        _ = some (c.small.eval ((m - c.small.offset) / c.small.slope)) :=
          affineChild_at_parameter good.1 good.2.1 _
        _ = some m := congrArg some good.2.2.2
    · contradiction
  · intro h
    simp only [affineChild] at h
    split at h
    · rename_i good
      have hq := form_parameter pos ((n - c.large.offset) / c.large.slope)
      have eq := Option.some.inj h
      simp only [affineParent, ← eq, hq, good.1, good.2.1, pos, and_self, ite_true]
      exact congrArg some good.2.2
    · contradiction

/-- A set containing the base, and closed under all certified parents,
contains all starts accepted by the chain checker. -/
theorem affineChainCheck_closed {cs : List AffineMeeting.Certificate}
    {floor k n : Nat} {S : Set Nat}
    (positive : ∀ c ∈ cs, 0 < c.small.slope)
    (base : ∀ m, 0 < m → m < floor → m ∈ S)
    (closed : ∀ c ∈ cs, ∀ {m x}, m ∈ S → affineParent c m = some x → x ∈ S)
    (pass : affineChainCheck cs floor k n = true) : n ∈ S := by
  have chain := (affineChainCheck_iff cs floor k n).mp pass
  clear pass
  induction chain with
  | base hp hb => exact base _ hp hb
  | link mem edge more ih =>
    exact closed _ mem ih ((affineParent_iff_affineChild (positive _ mem)).mpr edge)

/-- All parents from this family that leave the positive base interval,
enumerated by a coarse but complete bound on the affine parameter. -/
def outsideBaseParents (c : AffineMeeting.Certificate) (floor : Nat) : List Nat :=
  ((List.range ((floor - 1) / c.small.slope + 1)).filterMap fun q =>
    let m := c.small.eval q
    let n := c.large.eval q
    if c.check = true ∧ 0 < c.large.slope ∧ 0 < c.small.slope ∧
        0 < m ∧ m < floor ∧ floor ≤ n then some n else none)

theorem mem_outsideBaseParents_of_parent {c : AffineMeeting.Certificate} {floor m n : Nat}
    (p : affineParent c m = some n) (pos : 0 < m) (small : m < floor) (out : floor ≤ n) :
    n ∈ outsideBaseParents c floor := by
  simp only [affineParent] at p
  split at p
  · rename_i h
    let q := (m - c.small.offset) / c.small.slope
    have eq : c.large.eval q = n := Option.some.inj p
    have hq : q ≤ (floor - 1) / c.small.slope :=
      Nat.div_le_div_right (by omega)
    unfold outsideBaseParents
    apply List.mem_filterMap.mpr
    refine ⟨q, List.mem_range.mpr (by omega), ?_⟩
    have child : c.small.eval q = m := h.2.2.2
    simp [h.1, h.2.1, h.2.2.1, child, eq, pos, small, out]
  · contradiction

/-- Given a finite outside list, checking the boundary and every inverse
edge suffices to prove no missing reachable outside seed. -/
theorem affineChainCheck_outside_complete {cs : List AffineMeeting.Certificate}
    {floor k n : Nat} {xs : List Nat}
    (positive : ∀ c ∈ cs, 0 < c.small.slope)
    (boundary : ∀ c ∈ cs, ∀ x ∈ outsideBaseParents c floor, x ∈ xs)
    (inside : ∀ m ∈ xs, ∀ c ∈ cs, ∀ x, affineParent c m = some x → x ∈ xs)
    (pass : affineChainCheck cs floor k n = true) (out : floor ≤ n) :
    n ∈ xs := by
  have cert :=
    affineChainCheck_closed (S := {x | (0 < x ∧ x < floor) ∨ x ∈ xs})
      positive (fun x xp xb => Or.inl ⟨xp, xb⟩)
      (by
        intro c cm m x hm edge
        rcases hm with ⟨mp, mb⟩ | mem
        · by_cases xb : x < floor
          · have xp : 0 < x := by
              have h := affineChild_sound ((affineParent_iff_affineChild (positive c cm)).mp edge)
              have hm := h.2.1
              omega
            exact Or.inl ⟨xp, xb⟩
          · exact Or.inr (boundary c cm x (mem_outsideBaseParents_of_parent edge mp mb (by omega)))
        · exact Or.inr (inside m mem c cm x edge))
      pass
  change (0 < n ∧ n < floor) ∨ n ∈ xs at cert
  exact cert.resolve_left (fun h => Nat.not_lt_of_ge out h.2)

def reverseStep (cs : List AffineMeeting.Certificate) (ys : List Nat) : List Nat :=
  ys.flatMap (fun y => cs.filterMap (fun c => affineParent c y))

theorem mem_reverseStep {cs : List AffineMeeting.Certificate} {ys : List Nat}
    {c : AffineMeeting.Certificate} {x y : Nat} (cy : c ∈ cs) (my : y ∈ ys)
    (p : affineParent c y = some x) : x ∈ reverseStep cs ys := by
  exact List.mem_flatMap.mpr ⟨y, my, List.mem_filterMap.mpr ⟨c, cy, p⟩⟩

def middleOutside1 : List Nat := middleCertificates.flatMap (outsideBaseParents · 583424)
def middleOutside2 : List Nat := reverseStep middleCertificates middleOutside1
def middleOutside3 : List Nat := reverseStep middleCertificates middleOutside2
def middleOutside : List Nat := middleOutside1 ++ middleOutside2 ++ middleOutside3

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem middle_exhaustion :
    middleOutside1.length = 1158 ∧ middleOutside2.length = 59 ∧
    middleOutside3.length = 5 ∧ reverseStep middleCertificates middleOutside3 = [] := by decide

theorem middleCatalogue_outside_complete {n fuel : Nat} (out : 583424 ≤ n)
    (pass : affineChainCheck middleCertificates 583424 fuel n = true) : n ∈ middleOutside := by
  apply affineChainCheck_outside_complete (k := fuel) (cs := middleCertificates) (floor := 583424)
  · intro c hc
    simp only [middleCertificates, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide
  · intro c hc x hx
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, hx⟩))
  · intro m hm c hc x h
    simp only [middleOutside, List.mem_append] at hm ⊢
    rcases hm with (ha | hb) | hd
    · exact Or.inl (Or.inr (mem_reverseStep hc ha h))
    · exact Or.inr (mem_reverseStep hc hb h)
    · have hx := mem_reverseStep hc hd h
      rw [middle_exhaustion.2.2.2] at hx
      exact False.elim (List.not_mem_nil hx)
  · exact pass
  · exact out

theorem affineChain_of_mem_outsideBaseParents {cs : List AffineMeeting.Certificate}
    {c : AffineMeeting.Certificate} {floor n : Nat} (hc : c ∈ cs)
    (hn : n ∈ outsideBaseParents c floor) : AffineChain cs floor 1 n := by
  obtain ⟨q, _, h⟩ := List.mem_filterMap.mp hn
  dsimp only at h
  split at h
  · rename_i good
    have he := affineChild_at_parameter good.1 good.2.1 q
    rw [Option.some.inj h] at he
    exact .link hc he (.base good.2.2.2.1 good.2.2.2.2.1)
  · contradiction

theorem affineChain_of_mem_reverseStep {cs : List AffineMeeting.Certificate}
    {floor fuel n : Nat} {ys : List Nat} (positive : ∀ c ∈ cs, 0 < c.small.slope)
    (previous : ∀ y ∈ ys, AffineChain cs floor fuel y) (hn : n ∈ reverseStep cs ys) :
    AffineChain cs floor (fuel+1) n := by
  obtain ⟨y, hy, h⟩ := List.mem_flatMap.mp hn
  obtain ⟨c, hc, parent⟩ := List.mem_filterMap.mp h
  exact .link hc ((affineParent_iff_affineChild (positive c hc)).mp parent) (previous y hy)

theorem middleCatalogue_outside_exact {n : Nat} (out : 583424 ≤ n) :
    (∃ k, affineChainCheck middleCertificates 583424 k n = true) ↔ n ∈ middleOutside := by
  constructor
  · rintro ⟨k,h⟩
    exact middleCatalogue_outside_complete out h
  · intro h
    have pos : ∀ c ∈ middleCertificates, 0 < c.small.slope := by
      intro c hc
      simp only [middleCertificates, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> decide
    have first : ∀ x ∈ middleOutside1, AffineChain middleCertificates 583424 1 x := by
      intro x hx
      obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp hx
      exact affineChain_of_mem_outsideBaseParents hc hx
    have second : ∀ x ∈ middleOutside2, AffineChain middleCertificates 583424 2 x :=
      fun _ hx => affineChain_of_mem_reverseStep pos first hx
    have third : ∀ x ∈ middleOutside3, AffineChain middleCertificates 583424 3 x :=
      fun _ hx => affineChain_of_mem_reverseStep pos second hx
    simp only [middleOutside, List.mem_append] at h
    rcases h with (ha | hb) | hc
    · exact ⟨1, (affineChainCheck_iff ..).mpr (first n ha)⟩
    · exact ⟨2, (affineChainCheck_iff ..).mpr (second n hb)⟩
    · exact ⟨3, (affineChainCheck_iff ..).mpr (third n hc)⟩

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem middleOutside_verified_bound :
    (middleOutside.all (fun n => decide (n ≤ 2068891))) = true ∧
    2068891 ∈ middleOutside := by decide

/-- No additional reduction depth can extend the verified base beyond this
maximum when using only these three families. -/
theorem middleCatalogue_range_barrier {n : Nat} (high : 2068891 < n) (fuel : Nat) :
    affineChainCheck middleCertificates 583424 fuel n = false := by
  cases h : affineChainCheck middleCertificates 583424 fuel n with
  | false => rfl
  | true =>
    have mem := middleCatalogue_outside_complete (n := n) (fuel := fuel) (by omega) h
    have bound := of_decide_eq_true ((List.all_eq_true.mp middleOutside_verified_bound.1) n mem)
    omega

end JosephusCircleRecovery.CircleReduction
import CircleScreenedFrontier

namespace JosephusCircleRecovery.CircleReduction
open CollatzIterate

/-- Recover the parameter from a candidate residue class, and replay the
certificate before accepting even one reduction edge. -/
def affineChild (c : AffineMeeting.Certificate) (n : Nat) : Option Nat :=
  let q := (n - c.large.offset) / c.large.slope
  if c.check = true ∧ 0 < c.large.slope ∧ c.large.eval q = n then
    some (c.small.eval q)
  else none

theorem affineChild_sound {c : AffineMeeting.Certificate} {n m : Nat}
    (h : affineChild c n = some m) : Reduces n m := by
  simp only [affineChild] at h
  split at h
  · rename_i good
    have r := reduces_of_affine good.1 ((n - c.large.offset) / c.large.slope)
    rw [good.2.2, Option.some.inj h] at r
    exact r
  · contradiction

theorem affineChild_at_parameter {c : AffineMeeting.Certificate}
    (checked : c.check = true) (positive : 0 < c.large.slope) (q : Nat) :
    affineChild c (c.large.eval q) = some (c.small.eval q) := by
  have h : (c.large.eval q - c.large.offset) / c.large.slope = q := by
    unfold AffineMeeting.Form.eval
    rw [Nat.add_sub_cancel, Nat.mul_comm]
    exact Nat.mul_div_left q positive
  unfold affineChild
  rw [h]
  simp [checked, positive]

/-- A recheckable tree search in the certified decreasing-seed graph.
The fuel bounds the number of reductions, not the standard orbit clock. -/
def affineChainCheck (certs : List AffineMeeting.Certificate) (floor : Nat) :
    Nat → Nat → Bool
  | 0, n => decide (0 < n ∧ n < floor)
  | k+1, n => decide (0 < n ∧ n < floor) || certs.any fun c =>
      match affineChild c n with
      | none => false
      | some m => affineChainCheck certs floor k m

/-- Declarative version of the witness graph, with a known finite base. -/
inductive AffineChain (certs : List AffineMeeting.Certificate) (floor : Nat) :
    Nat → Nat → Prop
  | base {k n} : 0 < n → n < floor → AffineChain certs floor k n
  | link {k n m c} : c ∈ certs → affineChild c n = some m →
      AffineChain certs floor k m → AffineChain certs floor (k+1) n

theorem affineChainCheck_iff (certs : List AffineMeeting.Certificate) (floor k n : Nat) :
    affineChainCheck certs floor k n = true ↔ AffineChain certs floor k n := by
  induction k generalizing n with
  | zero =>
    simp only [affineChainCheck, decide_eq_true_eq]
    exact ⟨fun ⟨pos, small⟩ => .base pos small, fun h => by cases h with | base pos small => exact ⟨pos,small⟩⟩
  | succ k ih =>
    constructor
    · intro h
      simp only [affineChainCheck, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
      rcases h with ⟨pos,small⟩ | ⟨c, mem, pass⟩
      · exact .base pos small
      · cases edge : affineChild c n with
        | none => simp [edge] at pass
        | some m => exact .link mem edge ((ih m).mp (by simpa [edge] using pass))
    · intro chain
      simp only [affineChainCheck, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
      cases chain with
      | base pos small => exact Or.inl ⟨pos, small⟩
      | link mem edge more => exact Or.inr ⟨_, mem, by simpa [edge] using (ih _).mpr more⟩

theorem affineChain_mono {cs : List AffineMeeting.Certificate} {floor k n : Nat}
    (chain : AffineChain cs floor k n) {l : Nat} (le : k ≤ l) : AffineChain cs floor l n := by
  induction chain generalizing l with
  | base pos small => exact .base pos small
  | @link k n m c mem edge more ih =>
    cases l with
    | zero => omega
    | succ l => exact .link mem edge (ih (by omega))

/-- Strict decrease bounds the depth of any valid chain by its seed.
No choice of search clock is needed to decide reachability in a fixed
finite catalogue. This does not assert reachability for every seed. -/
theorem affineChain_seed_fuel {cs : List AffineMeeting.Certificate} {floor k n : Nat}
    (chain : AffineChain cs floor k n) : AffineChain cs floor n n := by
  induction chain with
  | base pos small => exact .base pos small
  | @link k n m c mem edge more ih =>
    have lt := (affineChild_sound edge).2.1
    cases n with
    | zero => omega
    | succ l => exact .link mem edge (affineChain_mono ih (by omega))

theorem affineChainCheck_seed_fuel_iff (cs : List AffineMeeting.Certificate) (floor n : Nat) :
    affineChainCheck cs floor n n = true ↔
      ∃ k, affineChainCheck cs floor k n = true := by
  constructor
  · exact fun h => ⟨n, h⟩
  · rintro ⟨k,h⟩
    exact (affineChainCheck_iff cs floor n n).mpr
      (affineChain_seed_fuel ((affineChainCheck_iff cs floor k n).mp h))

theorem affineChain_reaches_one {certs : List AffineMeeting.Certificate} {floor k n : Nat}
    (base : ∀ x, 0 < x → x < floor → ∃ t, citer t x = 1)
    (pass : affineChainCheck certs floor k n = true) : ∃ t, citer t n = 1 := by
  have chain := (affineChainCheck_iff certs floor k n).mp pass
  clear pass
  induction chain with
  | base pos small => exact base _ pos small
  | link mem edge more ih =>
    obtain ⟨_, _, a, b, meet⟩ := affineChild_sound edge
    exact CollatzBridgeNoMeet.reaches_one_of_common_iterate _ _ a b meet ih

def middleCertificates : List AffineMeeting.Certificate := [middle287, middle411, middle487]

/-- These five odd seeds each need three certified meetings from these
three particular families to return to the contiguous verified range. -/
theorem middle_depth_three_exact :
    ([1282459, 1442279, 1544603, 1806747, 2068891] : List Nat).all (fun n =>
       affineChainCheck middleCertificates 583424 3 n &&
       !affineChainCheck middleCertificates 583424 2 n) = true := by decide

theorem middle_depth_three_reaches_one {n : Nat}
    (mem : n ∈ ([1282459, 1442279, 1544603, 1806747, 2068891] : List Nat)) :
    ∃ t, citer t n = 1 := by
  have h := (List.all_eq_true.mp middle_depth_three_exact) n mem
  simp only [Bool.and_eq_true] at h
  exact affineChain_reaches_one (fun _ => reaches_one_below_583424) h.1

/-- Four more two-meeting starts, not in either of the two progressions
listed in the initial sparse calculation. -/
theorem middle_depth_two_extra_reaches_one {n : Nat}
    (mem : n ∈ ([642847, 773919, 904991, 1036063] : List Nat)) :
    ∃ t, citer t n = 1 := by
  have h : ([642847, 773919, 904991, 1036063] : List Nat).all (fun x =>
      affineChainCheck middleCertificates 583424 2 x &&
      !affineChainCheck middleCertificates 583424 1 x) = true := by decide
  have h' := (List.all_eq_true.mp h) n mem
  simp only [Bool.and_eq_true] at h'
  exact affineChain_reaches_one (fun _ => reaches_one_below_583424) h'.1

end JosephusCircleRecovery.CircleReduction

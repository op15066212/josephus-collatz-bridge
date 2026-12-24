import ForwardSeatFirstContraction

/-! Exact finite counting of residue classes that have no contractive
prefix. The update branches by the next seat-clock parity, not by
the numerical height of an iterate. -/
namespace ChainReading
open Accelerated Finset

/-- The entire prefix word is noncontractive, including the empty prefix. -/
def seatPrefixSafe (k x : ℕ) : Prop :=
  ∀ j ≤ k, 2^j ≤ 3^oddCount j x

instance (k x : ℕ) : Decidable (seatPrefixSafe k x) :=
  inferInstanceAs (Decidable (∀ j ≤ k, 2^j ≤ 3^oddCount j x))

private def seatPrefixMark (k q x : ℕ) : ℕ :=
  if seatPrefixSafe k x ∧ oddCount k x = q then 1 else 0

/-- Number of binary residue classes with no contracting prefix and
exactly q odd steps. -/
def seatPrefixCount (k q : ℕ) : ℕ := ∑ x ∈ range (2^k), seatPrefixMark k q x

private theorem seatPrefixCount_eq_card (k q : ℕ) :
    seatPrefixCount k q =
      ((range (2^k)).filter (fun x ↦ seatPrefixSafe k x ∧ oddCount k x = q)).card := by
  rw [Finset.card_filter]
  rfl

private theorem seatPrefixSafe_succ (k x : ℕ) :
    seatPrefixSafe (k+1) x ↔ seatPrefixSafe k x ∧ 2^(k+1) ≤ 3^oddCount (k+1) x := by
  constructor
  · intro h
    exact ⟨fun j hj ↦ h j (by omega),h (k+1) le_rfl⟩
  · rintro ⟨h,gain⟩ j hj
    rcases hj.lt_or_eq with lt | rfl
    · exact h j (by omega)
    · exact gain

private theorem seatPrefixMark_extend (k q x y : ℕ)
    (h : seatPrefixSafe k y ↔ seatPrefixSafe k x)
    (count : oddCount k y = oddCount k x) :
    seatPrefixMark (k+1) q y =
      if 2^(k+1) ≤ 3^q then
        (if TcIter k y%2=0 then seatPrefixMark k q x
         else if q=0 then 0 else seatPrefixMark k (q-1) x)
      else 0 := by
  unfold seatPrefixMark
  simp only [seatPrefixSafe_succ,h]
  have gain : (seatPrefixSafe k x ∧ 2^(k+1) ≤ 3^oddCount (k+1) y) ∧ oddCount (k+1) y = q ↔
      2^(k+1) ≤ 3^q ∧ (seatPrefixSafe k x ∧ oddCount (k+1) y = q) := by
    constructor
    · rintro ⟨⟨safe,g⟩,e⟩
      exact ⟨e ▸ g,safe,e⟩
    · rintro ⟨g,safe,e⟩
      exact ⟨⟨safe,e.symm ▸ g⟩,e⟩
  simp only [gain]
  by_cases power : 2^(k+1) ≤ 3^q
  · simp only [power,true_and,ite_true]
    rw [oddCount_succ,count]
    by_cases even : TcIter k y%2=0
    · simp [even]
    · cases q with
      | zero => simp [even]
      | succ q => simp [even]
  · simp [power]

private theorem seat_lift_toggles_even (k x : ℕ) :
    TcIter k (x+2^k)%2=0 ↔ TcIter k x%2≠0 := by
  have finish := (forward_shift_word_affine x k 1).2.2
  simp only [mul_one] at finish
  have odd : 3^oddCount k x%2=1 := by rw [Nat.pow_mod]; simp
  rw [finish,Nat.add_mod (TcIter k x),odd]
  have z := Nat.mod_lt (TcIter k x) (by decide : 0 < 2)
  omega

/-- The two higher-bit extensions have the same previous word but
opposite next parities. Their new clock labels therefore differ by one. -/
private theorem seatPrefixMark_pair (k q x : ℕ) :
    seatPrefixMark (k+1) q x + seatPrefixMark (k+1) q (2^k+x) =
      if 2^(k+1) ≤ 3^q then
        seatPrefixMark k q x + (if q=0 then 0 else seatPrefixMark k (q-1) x)
      else 0 := by
  let y := x+2^k
  have count : oddCount k y = oddCount k x := by
    simpa only [y,mul_one] using (forward_shift_word_affine x k 1).2.1
  have same (j : ℕ) (hj : j ≤ k) : oddCount j y = oddCount j x := by
    simpa only [y,mul_one] using forward_shift_prefix_oddCount x k 1 j hj
  have h : seatPrefixSafe k y ↔ seatPrefixSafe k x :=
    ⟨fun f j hj ↦ by simpa only [same j hj] using f j hj,
     fun f j hj ↦ by simpa only [same j hj] using f j hj⟩
  rw [Nat.add_comm (2^k) x,seatPrefixMark_extend k q x x Iff.rfl rfl,
    seatPrefixMark_extend k q x y h count]
  by_cases power : 2^(k+1) ≤ 3^q
  · simp only [power,ite_true]
    have opposite : TcIter k y%2=0 ↔ TcIter k x%2≠0 := seat_lift_toggles_even k x
    by_cases even : TcIter k x%2=0 <;> simp [even,opposite,Nat.add_comm]
  · simp [power]

/-- A two-source recurrence for the exact number of surviving prefix
classes. The final inequality is the filter at the new seat-clock step. -/
theorem seatPrefixCount_succ (k q : ℕ) :
    seatPrefixCount (k+1) q =
      if 2^(k+1) ≤ 3^q then
        seatPrefixCount k q + (if q=0 then 0 else seatPrefixCount k (q-1))
      else 0 := by
  unfold seatPrefixCount
  conv_lhs => rw [pow_succ,mul_two,sum_range_add,← sum_add_distrib]
  simp_rw [seatPrefixMark_pair]
  by_cases power : 2^(k+1) ≤ 3^q
  · simp only [power,ite_true,sum_add_distrib]
    by_cases zero : q=0 <;> simp [zero]
  · simp [power]

theorem seatPrefixCount_zero (q : ℕ) : seatPrefixCount 0 q = if q=0 then 1 else 0 := by
  simp [seatPrefixCount,seatPrefixMark,seatPrefixSafe,oddCount,eq_comm]

/-- Once the lift index passes the uniform cutoff, the recurrence
counts actual no-descent classes with odd count q, not just words. -/
theorem seatPrefixCount_eq_lift_card (k q t : ℕ) (big : k ≤ 3*t) :
    seatPrefixCount k q =
      ((range (2^k)).filter (fun x ↦
        (∀ j ≤ k, x+2^k*t ≤ TcIter j (x+2^k*t)) ∧ oddCount k (x+2^k*t) = q)).card := by
  unfold seatPrefixCount seatPrefixMark
  rw [Finset.card_filter]
  refine sum_congr rfl ?_
  intro x _
  simp only [seat_window_stable_lifts x k t big,(forward_shift_word_affine x k t).2.1]
  rfl

private theorem seatPrefixOdd_le (k x : ℕ) : oddCount k x ≤ k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih => rw [oddCount_succ]; split <;> omega

theorem seatPrefixCount_eq_zero_of_lt {k q : ℕ} (high : k < q) : seatPrefixCount k q = 0 := by
  unfold seatPrefixCount
  apply sum_eq_zero
  intro x _
  unfold seatPrefixMark
  exact ite_eq_right (fun ⟨_,e⟩ ↦ (Nat.not_lt_of_ge (e ▸ seatPrefixOdd_le k x)) high)

/-- Compute one array of counts per depth. Every cell uses only two
entries from the previous row, not any enumeration of start values. -/
def seatPrefixCountRow : (k : ℕ) → Array ℕ
  | 0 => #[1]
  | k+1 =>
    let prev := seatPrefixCountRow k
    Array.ofFn fun q : Fin (k+2) ↦
      if 2^(k+1) ≤ 3^q.val then
        prev[q.val]?.getD 0 + (if q.val=0 then 0 else prev[q.val-1]?.getD 0)
      else 0

theorem seatPrefixCountRow_spec (k q : ℕ) :
    (seatPrefixCountRow k)[q]?.getD 0 = seatPrefixCount k q := by
  induction k generalizing q with
  | zero =>
    rw [seatPrefixCount_zero]
    cases q <;> simp [seatPrefixCountRow]
  | succ k ih =>
    rw [seatPrefixCountRow,Array.getElem?_ofFn]
    by_cases h : q < k+2
    · simp only [h,dite_true,Option.getD_some,ih,seatPrefixCount_succ]
    · simp [h,seatPrefixCount_eq_zero_of_lt (by omega : k+1 < q)]

/-- Sum the exact counts over the row to obtain the cardinality of
the finite noncontraction mask. -/
theorem seatPrefixCount_total (k : ℕ) :
    ∑ q ∈ range (k+1), seatPrefixCount k q =
      ((range (2^k)).filter (seatPrefixSafe k)).card := by
  unfold seatPrefixCount
  rw [sum_comm,card_filter]
  refine sum_congr rfl ?_
  intro x _
  by_cases safe : seatPrefixSafe k x
  · have ix : oddCount k x ∈ range (k+1) := mem_range.mpr (by have := seatPrefixOdd_le k x; omega)
    simp only [seatPrefixMark,safe,true_and,ite_true,sum_ite_eq,ite_eq_left ix]
  · simp [seatPrefixMark,safe]

/-- On a sufficiently high aligned block, this is the exact number
of starts whose first k steps never drop below the starting height. -/
theorem seatPrefixCount_total_lift (k t : ℕ) (big : k ≤ 3*t) :
    (∑ q ∈ range (k+1), seatPrefixCount k q) =
      ((range (2^k)).filter (fun x ↦ ∀ j ≤ k, x+2^k*t ≤ TcIter j (x+2^k*t))).card := by
  rw [seatPrefixCount_total]
  congr 1
  ext x
  simp only [mem_filter,seatPrefixSafe,seat_window_stable_lifts x k t big]

/-- Check the old eight-round mask and two larger cases through the
array recurrence, without enumerating the binary input classes. -/
theorem seatPrefixCount_totals_examples :
    (∑ q ∈ range 9, seatPrefixCount 8 q) = 19 ∧
    (∑ q ∈ range 17, seatPrefixCount 16 q) = 2114 ∧
    (∑ q ∈ range 25, seatPrefixCount 24 q) = 286581 := by
  simp_rw [← seatPrefixCountRow_spec]
  decide +kernel

/-- The residue of a depth-k progression index. -/
def seatProgressionResidue (k a d : ℕ) (i : Fin (2^k)) : Fin (2^k) :=
  ⟨(a+d*i.val) % 2^k, Nat.mod_lt _ (by positivity)⟩

/-- An odd stride permutes the depth-k binary residue classes. -/
theorem seatProgressionResidue_bijective (k a d : ℕ) (odd : d%2=1) :
    Function.Bijective (seatProgressionResidue k a d) := by
  have cop : (2^k).Coprime d := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr odd)).pow_left k
  have inj : Function.Injective (seatProgressionResidue k a d) := by
    intro i l h
    have hmod : a+d*i.val ≡ a+d*l.val [MOD 2^k] := congrArg Fin.val h
    have hd := Nat.ModEq.cancel_left_of_coprime cop (hmod.add_left_cancel' a)
    apply Fin.ext
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt l.isLt] using hd
  exact ⟨inj,Finite.surjective_of_injective inj⟩

private theorem seat_progression_card (k a d : ℕ) (odd : d%2=1)
    (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (test : ∀ i < 2^k, P i ↔ Q ((a+d*i)%2^k)) :
    ((range (2^k)).filter P).card = ((range (2^k)).filter Q).card := by
  obtain ⟨inj,surj⟩ := seatProgressionResidue_bijective k a d odd
  refine card_bij (fun i _ ↦ (a+d*i)%2^k) ?_ ?_ ?_
  · intro i hi
    have h := mem_range.mp (mem_filter.mp hi).1
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),
      (test i h).mp (mem_filter.mp hi).2⟩
  · intro i hi l hl eq
    let u : Fin (2^k) := ⟨i,mem_range.mp (mem_filter.mp hi).1⟩
    let v : Fin (2^k) := ⟨l,mem_range.mp (mem_filter.mp hl).1⟩
    have uv : seatProgressionResidue k a d u = seatProgressionResidue k a d v := Fin.ext eq
    exact congrArg Fin.val (inj uv)
  · intro z hz
    obtain ⟨i,eq⟩ := surj ⟨z,mem_range.mp (mem_filter.mp hz).1⟩
    have modEq : (a+d*i.val)%2^k = z := congrArg Fin.val eq
    exact ⟨i.val,mem_filter.mpr ⟨mem_range.mpr i.isLt,
      (test i.val i.isLt).mpr (by simpa only [modEq] using (mem_filter.mp hz).2)⟩,modEq⟩

private theorem seat_prefix_residue_test (k x : ℕ) (big : k*2^k ≤ 3*x) :
    (∀ j ≤ k, x ≤ TcIter j x) ↔ seatPrefixSafe k (x%2^k) := by
  rw [seat_window_no_drop_iff_no_contraction big]
  have eq := Nat.mod_add_div x (2^k)
  have same (j : ℕ) (hj : j ≤ k) : oddCount j x = oddCount j (x%2^k) := by
    simpa only [eq] using forward_shift_prefix_oddCount (x%2^k) k (x/2^k) j hj
  exact ⟨fun h j hj ↦ by simpa only [same j hj] using h j hj,
    fun h j hj ↦ by simpa only [same j hj] using h j hj⟩

/-- A starting index survives all prefixes through the given depth. -/
def seatProgressionNoDrop (k a d i : ℕ) : Prop :=
  ∀ j ≤ k, a+d*i ≤ TcIter j (a+d*i)

instance (k a d i : ℕ) : Decidable (seatProgressionNoDrop k a d i) :=
  inferInstanceAs (Decidable (∀ j ≤ k, a+d*i ≤ TcIter j (a+d*i)))

/-- The full odd-step histogram, not just the row sum, transfers to
any complete odd-stride progression above the cutoff. -/
theorem seatPrefixCount_eq_progression_card (k q a d : ℕ) (odd : d%2=1)
    (big : k*2^k ≤ 3*a) :
    seatPrefixCount k q =
      ((range (2^k)).filter (fun i ↦
        seatProgressionNoDrop k a d i ∧ oddCount k (a+d*i) = q)).card := by
  rw [seatPrefixCount_eq_card]
  symm
  apply seat_progression_card k a d odd
  intro i _
  let x := a+d*i
  have eq := Nat.mod_add_div x (2^k)
  have same : oddCount k x = oddCount k (x%2^k) := by
    simpa only [eq] using (forward_shift_word_affine (x%2^k) k (x/2^k)).2.1
  change ((∀ j ≤ k, x ≤ TcIter j x) ∧ oddCount k x = q) ↔
    seatPrefixSafe k (x%2^k) ∧ oddCount k (x%2^k) = q
  rw [seat_prefix_residue_test k x (big.trans (by dsimp [x]; omega)),same]

/-- The exact recurrence row counts survival in any complete odd-stride
progression block above the height cutoff, regardless of alignment. -/
theorem seatPrefixCount_total_progression (k a d : ℕ) (odd : d%2=1) (big : k*2^k ≤ 3*a) :
    (∑ q ∈ range (k+1), seatPrefixCount k q) =
      ((range (2^k)).filter (seatProgressionNoDrop k a d)).card := by
  rw [seatPrefixCount_total]
  symm
  apply seat_progression_card k a d odd
  intro i _
  exact seat_prefix_residue_test k (a+d*i) (big.trans (by omega))

/-- Even stride can repeat one class and miss another. Small starts
can also fail the coefficient test for actual descent. -/
theorem seatPrefixCount_progression_boundary :
    ((range (2^1)).filter (seatProgressionNoDrop 1 2 2)).card = 0 ∧
    (∑ q ∈ range 2, seatPrefixCount 1 q) = 1 ∧
    ((range (2^2)).filter (seatProgressionNoDrop 2 1 1)).card = 2 ∧
    (∑ q ∈ range 3, seatPrefixCount 2 q) = 1 := by
  simp_rw [← seatPrefixCountRow_spec]
  decide +kernel

/-- First strict descent on step k+1 of the accelerated map. -/
def seatProgressionFirstDrop (k a d i : ℕ) : Prop :=
  seatProgressionNoDrop k a d i ∧ TcIter (k+1) (a+d*i) < a+d*i

instance (k a d i : ℕ) : Decidable (seatProgressionFirstDrop k a d i) :=
  inferInstanceAs (Decidable (seatProgressionNoDrop k a d i ∧ TcIter (k+1) (a+d*i) < a+d*i))

private theorem seat_first_drop_band {k x : ℕ} (big : (k+1)*2^(k+1) ≤ 3*x) :
    (seatPrefixSafe k x ∧ TcIter k x%2=0 ∧ 3^oddCount k x < 2^(k+1)) ↔
      ((∀ j ≤ k, x ≤ TcIter j x) ∧ TcIter (k+1) x < x) := by
  constructor
  · rintro ⟨safe,even,gap⟩
    have drop := seat_first_contraction_is_first_drop big
      (by simpa only [oddCount_succ,ite_eq_left even,Nat.add_zero] using gap)
      (fun j hj ↦ safe j (by omega))
    exact ⟨fun j hj ↦ drop.2 j (by omega),drop.1⟩
  · rintro ⟨early,drop⟩
    have cutoff : k*2^k ≤ 3*x :=
      (Nat.mul_le_mul (Nat.le_succ k) (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))).trans big
    have safe : seatPrefixSafe k x := (seat_window_no_drop_iff_no_contraction cutoff).mp early
    have gap : 3^oddCount (k+1) x < 2^(k+1) := by
      by_contra! good
      have all : seatPrefixSafe (k+1) x := (seatPrefixSafe_succ k x).mpr ⟨safe,good⟩
      exact (Nat.not_lt_of_ge ((seat_window_no_drop_iff_no_contraction big).mpr all (k+1) le_rfl)) drop
    have even : TcIter k x%2=0 := by
      by_contra odd
      rw [oddCount_succ,ite_eq_right odd,pow_succ (3:ℕ),pow_succ (2:ℕ)] at gap
      have low := Nat.mul_le_mul_right 2 (safe k le_rfl)
      omega
    exact ⟨safe,even,by simpa only [oddCount_succ,ite_eq_left even,Nat.add_zero] using gap⟩

private def seatDropMark (k q x : ℕ) : ℕ :=
  if (seatPrefixSafe k x ∧ oddCount k x = q) ∧
    TcIter k x%2=0 ∧ 3^q < 2^(k+1) then 1 else 0

private theorem seat_drop_mark_pair (k q x : ℕ) :
    seatDropMark k q x + seatDropMark k q (2^k+x) =
      if 3^q < 2^(k+1) then seatPrefixMark k q x else 0 := by
  let y := x+2^k
  have same (j : ℕ) (hj : j ≤ k) : oddCount j y = oddCount j x := by
    simpa only [y,mul_one] using forward_shift_prefix_oddCount x k 1 j hj
  have h : seatPrefixSafe k y ↔ seatPrefixSafe k x :=
    ⟨fun f j hj ↦ by simpa only [same j hj] using f j hj,
     fun f j hj ↦ by simpa only [same j hj] using f j hj⟩
  have opposite : TcIter k y%2=0 ↔ TcIter k x%2≠0 := seat_lift_toggles_even k x
  rw [Nat.add_comm (2^k) x]
  change seatDropMark k q x + seatDropMark k q y = _
  by_cases gap : 3^q < 2^(k+1) <;> by_cases even : TcIter k x%2=0 <;>
    simp [seatDropMark,seatPrefixMark,h,same k le_rfl,opposite,gap,even]

/-- Above the same height cutoff, the exact first-drop histogram selects
a single even extension of each eligible surviving prefix. -/
theorem seatPrefixCount_first_drop_progression (k q a d : ℕ) (odd : d%2=1)
    (big : (k+1)*2^(k+1) ≤ 3*a) :
    ((range (2^(k+1))).filter (fun i ↦
      seatProgressionFirstDrop k a d i ∧ oddCount k (a+d*i)=q)).card =
      if 3^q < 2^(k+1) then seatPrefixCount k q else 0 := by
  have card := seat_progression_card (k+1) a d odd
    (fun i ↦ seatProgressionFirstDrop k a d i ∧ oddCount k (a+d*i)=q)
    (fun r ↦ (seatPrefixSafe k r ∧ oddCount k r=q) ∧ TcIter k r%2=0 ∧ 3^q < 2^(k+1))
    (by
      intro i _
      let x := a+d*i
      let r := x%2^(k+1)
      let t := x/2^(k+1)
      have eq : r+2^(k+1)*t=x := Nat.mod_add_div _ _
      have same (l : ℕ) (hl : l ≤ k+1) : oddCount l x = oddCount l r := by
        simpa only [eq] using forward_shift_prefix_oddCount r (k+1) t l hl
      have parity : SameForwardParity r x (k+1) := by
        simpa only [eq] using (forward_shift_word_affine r (k+1) t).1
      have safe : seatPrefixSafe k x ↔ seatPrefixSafe k r :=
        ⟨fun f l hl ↦ by simpa only [same l (by omega)] using f l hl,
         fun f l hl ↦ by simpa only [same l (by omega)] using f l hl⟩
      have large : (k+1)*2^(k+1) ≤ 3*x := big.trans (by dsimp [x]; omega)
      change (((∀ j ≤ k, x ≤ TcIter j x) ∧ TcIter (k+1) x < x) ∧ oddCount k x=q) ↔
        (seatPrefixSafe k r ∧ oddCount k r=q) ∧ TcIter k r%2=0 ∧ 3^q < 2^(k+1)
      rw [← seat_first_drop_band large,safe,← parity k (Nat.lt_succ_self k),same k (Nat.le_succ k)]
      constructor
      · rintro ⟨⟨h,e,g⟩,n⟩
        exact ⟨⟨h,n⟩,e,n ▸ g⟩
      · rintro ⟨⟨h,n⟩,e,g⟩
        exact ⟨⟨h,e,n.symm ▸ g⟩,n⟩)
  rw [card,Finset.card_filter]
  change (∑ x ∈ range (2^(k+1)), seatDropMark k q x) = _
  conv_lhs => rw [pow_succ,mul_two,sum_range_add,← sum_add_distrib]
  simp only [seat_drop_mark_pair]
  by_cases gap : 3^q < 2^(k+1) <;> simp [gap,seatPrefixCount]

private theorem seatPrefixCount_pos_iff (k q : ℕ) :
    0 < seatPrefixCount k q ↔ q≤k ∧ 2^k ≤ 3^q := by
  rw [seatPrefixCount_eq_card,Finset.card_pos]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨safe,count⟩ := (mem_filter.mp hx).2
    exact ⟨count ▸ seatPrefixOdd_le k x,count ▸ safe k le_rfl⟩
  · rintro ⟨qk,high⟩
    let w (i : ℕ) : ℕ := if i<q then 1 else 0
    obtain ⟨x,⟨hx,word⟩,_⟩ := forward_parity_word_canonical k w
      (fun i _ ↦ by dsimp [w]; split <;> decide)
    have count (j : ℕ) (jk : j ≤ k) : oddCount j x = min j q := by
      induction j with
      | zero => simp [oddCount]
      | succ j ih =>
        rw [oddCount_succ,ih (by omega),word j (by omega)]
        by_cases jq : j<q
        · simp [w,jq,min_eq_left (by omega : j≤q)]
        · simp [w,jq,min_eq_right (by omega : q≤j),min_eq_right (by omega : q≤j+1)]
    refine ⟨x,mem_filter.mpr ⟨mem_range.mpr hx,?_,by rw [count k le_rfl,min_eq_right qk]⟩⟩
    · intro j jk
      rw [count j jk]
      by_cases jq : j≤q
      · rw [min_eq_left jq]
        exact Nat.pow_le_pow_left (by decide : 2≤3) _
      · rw [min_eq_right (by omega : q≤j)]
        exact (Nat.pow_le_pow_right (by decide : 0 < 2) jk).trans high

/-- An eligible full progression contains a first drop at step k+1
with q preceding odd steps exactly in the multiplicative band. -/
theorem seatPrefixCount_first_drop_exists_iff (k q a d : ℕ) (odd : d%2=1)
    (big : (k+1)*2^(k+1) ≤ 3*a) :
    (∃ i < 2^(k+1), seatProgressionFirstDrop k a d i ∧ oddCount k (a+d*i)=q) ↔
      2^k ≤ 3^q ∧ 3^q < 2^(k+1) := by
  have has : (∃ i < 2^(k+1), seatProgressionFirstDrop k a d i ∧ oddCount k (a+d*i)=q) ↔
      0 < ((range (2^(k+1))).filter (fun i ↦
        seatProgressionFirstDrop k a d i ∧ oddCount k (a+d*i)=q)).card := by
    rw [Finset.card_pos,Finset.Nonempty]
    simp only [mem_filter,mem_range]
  rw [has,seatPrefixCount_first_drop_progression k q a d odd big]
  by_cases gap : 3^q < 2^(k+1)
  · have qk : q≤k := by
      by_contra! high
      have le := (Nat.pow_le_pow_right (by decide : 0<2) (show k+1 ≤ q by omega)).trans
        (Nat.pow_le_pow_left (by decide : 2≤3) q)
      exact (Nat.not_lt_of_ge le) gap
    simp [gap,seatPrefixCount_pos_iff,qk]
  · simp [gap]

/-- The band contains at most one power of three: a factor of three
cannot fit between these consecutive powers of two. -/
theorem seat_first_drop_band_unique {k p q : ℕ}
    (hp : 2^k ≤ 3^p ∧ 3^p < 2^(k+1)) (hq : 2^k ≤ 3^q ∧ 3^q < 2^(k+1)) : p=q := by
  have noLt {u v : ℕ} (low : 2^k ≤ 3^u) (high : 3^v < 2^(k+1)) : ¬ u<v := by
    intro lt
    have step := Nat.pow_le_pow_right (by decide : 0<3) (show u+1≤v by omega)
    rw [pow_succ (3:ℕ)] at step
    rw [pow_succ (2:ℕ)] at high
    omega
  exact Nat.le_antisymm (Nat.le_of_not_gt (noLt hq.1 hp.2))
    (Nat.le_of_not_gt (noLt hp.1 hq.2))

end ChainReading

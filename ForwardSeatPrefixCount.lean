import ForwardSeatOffsetBound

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

private theorem seat_prefix_mark_split (k q n : ℕ) (f : ℕ → ℕ)
    (lift : ∀ i, f (2^n+i) = 2^k+f i) :
    (∑ i ∈ range (2^(n+1)), seatPrefixMark (k+1) q (f i)) =
      if 2^(k+1) ≤ 3^q then
        (∑ i ∈ range (2^n), seatPrefixMark k q (f i)) +
          (if q=0 then 0 else ∑ i ∈ range (2^n), seatPrefixMark k (q-1) (f i))
      else 0 := by
  conv_lhs => rw [pow_succ,mul_two,sum_range_add,← sum_add_distrib]
  simp_rw [lift,seatPrefixMark_pair]
  by_cases power : 2^(k+1) ≤ 3^q
  · simp only [power,ite_true,sum_add_distrib]
    by_cases zero : q=0 <;> simp [zero]
  · simp [power]

/-- A two-source recurrence for the exact number of surviving prefix
classes. The final inequality is the filter at the new seat-clock step. -/
theorem seatPrefixCount_succ (k q : ℕ) :
    seatPrefixCount (k+1) q =
      if 2^(k+1) ≤ 3^q then
        seatPrefixCount k q + (if q=0 then 0 else seatPrefixCount k (q-1))
      else 0 := by
  unfold seatPrefixCount
  exact seat_prefix_mark_split k q k id (fun _ ↦ rfl)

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


theorem seatPrefixCount_eq_zero_of_lt {k q : ℕ} (high : k < q) : seatPrefixCount k q = 0 := by
  unfold seatPrefixCount
  apply sum_eq_zero
  intro x _
  unfold seatPrefixMark
  exact ite_eq_right (fun ⟨_,e⟩ ↦ (Nat.not_lt_of_ge (e ▸ seat_oddCount_le k x)) high)

private def seatCountStep (k : ℕ) (prev : Array ℕ) : Array ℕ :=
  Array.ofFn fun q : Fin (k+2) ↦
    if 2^(k+1) ≤ 3^q.val then
      prev[q.val]?.getD 0 + (if q.val=0 then 0 else prev[q.val-1]?.getD 0)
    else 0

/-- Compute one array of counts per depth. Every cell uses only two
entries from the previous row, not any enumeration of start values. -/
def seatPrefixCountRow : (k : ℕ) → Array ℕ
  | 0 => #[1]
  | k+1 => seatCountStep k (seatPrefixCountRow k)

theorem seatPrefixCountRow_spec (k q : ℕ) :
    (seatPrefixCountRow k)[q]?.getD 0 = seatPrefixCount k q := by
  induction k generalizing q with
  | zero =>
    rw [seatPrefixCount_zero]
    cases q <;> simp [seatPrefixCountRow]
  | succ k ih =>
    rw [seatPrefixCountRow,seatCountStep,Array.getElem?_ofFn]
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
  · have ix : oddCount k x ∈ range (k+1) := mem_range.mpr (by have := seat_oddCount_le k x; omega)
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

private theorem seat_prefix_safe_mod (k x : ℕ) :
    seatPrefixSafe k x ↔ seatPrefixSafe k (x%2^k) := by
  have eq := Nat.mod_add_div x (2^k)
  have same (j : ℕ) (hj : j ≤ k) : oddCount j x = oddCount j (x%2^k) := by
    simpa only [eq] using forward_shift_prefix_oddCount (x%2^k) k (x/2^k) j hj
  exact ⟨fun h j hj ↦ by simpa only [same j hj] using h j hj,
    fun h j hj ↦ by simpa only [same j hj] using h j hj⟩

private theorem seat_prefix_residue_test (k x : ℕ) (big : k*2^k ≤ 3*x) :
    (∀ j ≤ k, x ≤ TcIter j x) ↔ seatPrefixSafe k (x%2^k) :=
  (seat_window_no_drop_iff_no_contraction big).trans (seat_prefix_safe_mod k x)

/-- A starting index survives all prefixes through the given depth. -/
def seatProgressionNoDrop (k a d i : ℕ) : Prop :=
  ∀ j ≤ k, a+d*i ≤ TcIter j (a+d*i)

instance (k a d i : ℕ) : Decidable (seatProgressionNoDrop k a d i) :=
  inferInstanceAs (Decidable (∀ j ≤ k, a+d*i ≤ TcIter j (a+d*i)))

/-- The coefficient histogram transfers to every full odd-stride
progression, regardless of height. -/
theorem seatPrefixCount_eq_coefficient_progression_card (k q a d : ℕ) (odd : d%2=1) :
    seatPrefixCount k q =
      ((range (2^k)).filter (fun i ↦
        seatPrefixSafe k (a+d*i) ∧ oddCount k (a+d*i) = q)).card := by
  rw [seatPrefixCount_eq_card]
  symm
  apply seat_progression_card k a d odd
  intro i _
  let x := a+d*i
  have eq := Nat.mod_add_div x (2^k)
  have same : oddCount k x = oddCount k (x%2^k) := by
    simpa only [eq] using (forward_shift_word_affine (x%2^k) k (x/2^k)).2.1
  change (seatPrefixSafe k x ∧ oddCount k x = q) ↔
    seatPrefixSafe k (x%2^k) ∧ oddCount k (x%2^k) = q
  rw [seat_prefix_safe_mod k x,same]

/-- The full odd-step histogram, not just the row sum, transfers to
any complete odd-stride progression above the cutoff. -/
theorem seatPrefixCount_eq_progression_card (k q a d : ℕ) (odd : d%2=1)
    (big : k*2^k ≤ 3*a) :
    seatPrefixCount k q =
      ((range (2^k)).filter (fun i ↦
        seatProgressionNoDrop k a d i ∧ oddCount k (a+d*i) = q)).card := by
  rw [seatPrefixCount_eq_coefficient_progression_card k q a d odd]
  apply congrArg Finset.card
  apply Finset.ext
  intro i
  rw [mem_filter,mem_filter]
  have eq := seat_window_no_drop_iff_no_contraction (big.trans (by omega : 3*a≤3*(a+d*i)))
  simp only [seatProgressionNoDrop,seatPrefixSafe,eq]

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
    exact ⟨count ▸ seat_oddCount_le k x,count ▸ safe k le_rfl⟩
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

/-- Terminals that survive the orbit test but fail the prefix-gain test. -/
def seatTerminalExcess (k x : ℕ) : Prop :=
  (x=0 ∧ 0<k) ∨ (x=1 ∧ 2≤k)

instance (k x : ℕ) : Decidable (seatTerminalExcess k x) :=
  inferInstanceAs (Decidable ((x=0 ∧ 0<k) ∨ (x=1 ∧ 2≤k)))

private theorem seat_prefix_safe_zero (k : ℕ) : seatPrefixSafe k 0 ↔ k=0 := by
  constructor
  · intro safe
    by_contra! nz
    have check := safe 1 (by omega)
    norm_num [oddCount,TcIter] at check
  · rintro rfl j hj
    have eq : j=0 := by omega
    simp [eq,oddCount]

private theorem seat_prefix_safe_one (k : ℕ) : seatPrefixSafe k 1 ↔ k≤1 := by
  constructor
  · intro safe
    by_contra! high
    have check := safe 2 (by omega)
    norm_num [oddCount,TcIter,Tc] at check
  · intro low j jK
    have hj := jK.trans low
    interval_cases j <;> norm_num [oddCount,TcIter]

private theorem seat_one_survives (j : ℕ) : 1≤TcIter j 1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [TcIter_succ,Tc]
    split <;> omega

private theorem seat_survives_iff_safe_or_terminal (k x : ℕ) (hK : k≤256) :
    (∀ j ≤ k, x ≤ TcIter j x) ↔ seatPrefixSafe k x ∨ seatTerminalExcess k x := by
  rcases x with _ | x
  · have h : ∀ j ≤ k, 0 ≤ TcIter j 0 := fun _ _ ↦ Nat.zero_le _
    constructor
    · intro _
      by_cases z : k=0
      · exact Or.inl ((seat_prefix_safe_zero k).mpr z)
      · exact Or.inr (Or.inl ⟨rfl,by omega⟩)
    · intro _
      exact h
  · rcases x with _ | x
    · have h : ∀ j ≤ k, 1 ≤ TcIter j 1 := fun j _ ↦ seat_one_survives j
      change (∀ j ≤ k, 1 ≤ TcIter j 1) ↔ seatPrefixSafe k 1 ∨ seatTerminalExcess k 1
      constructor
      · intro _
        by_cases small : k≤1
        · exact Or.inl ((seat_prefix_safe_one k).mpr small)
        · exact Or.inr (Or.inr ⟨rfl,by omega⟩)
      · intro _
        exact h
    · have hx : 2≤x+1+1 := by omega
      change (∀ j ≤ k, x+1+1 ≤ TcIter j (x+1+1)) ↔ _
      rw [seat_window_no_drop_iff_no_contraction_256 hx hK]
      change seatPrefixSafe k (x+1+1) ↔ seatPrefixSafe k (x+1+1) ∨ seatTerminalExcess k (x+1+1)
      simp [seatTerminalExcess]

private theorem seat_safe_not_terminal (k x : ℕ) (safe : seatPrefixSafe k x) :
    ¬ seatTerminalExcess k x := by
  rintro (⟨rfl,pos⟩|⟨rfl,two⟩)
  · exact (Nat.ne_of_gt pos) ((seat_prefix_safe_zero k).mp safe)
  · exact (Nat.not_le_of_gt two) ((seat_prefix_safe_one k).mp safe)

private theorem seat_progression_survival_partition (k a d : ℕ) (hK : k≤256)
    (P : ℕ → Prop) [DecidablePred P] :
    ((range (2^k)).filter (fun i ↦ seatProgressionNoDrop k a d i ∧ P i)).card =
      ((range (2^k)).filter (fun i ↦ seatPrefixSafe k (a+d*i) ∧ P i)).card +
      ((range (2^k)).filter (fun i ↦ seatTerminalExcess k (a+d*i) ∧ P i)).card := by
  let R := range (2^k)
  let A := R.filter (fun i ↦ seatPrefixSafe k (a+d*i) ∧ P i)
  let B := R.filter (fun i ↦ seatTerminalExcess k (a+d*i) ∧ P i)
  have disj : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro i hi hb
    exact seat_safe_not_terminal k (a+d*i) (mem_filter.mp hi).2.1 (mem_filter.mp hb).2.1
  change _ = A.card+B.card
  rw [← card_union_of_disjoint disj]
  apply congrArg Finset.card
  apply Finset.ext
  intro i
  simp only [A,B,R,mem_union,mem_filter]
  have eq : seatProgressionNoDrop k a d i ↔
      seatPrefixSafe k (a+d*i) ∨ seatTerminalExcess k (a+d*i) :=
    seat_survives_iff_safe_or_terminal k (a+d*i) hK
  rw [eq]
  tauto

/-- In a complete odd-stride block, correct the no-drop histogram only
for the terminal starts: 0 from depth 1, and 1 from depth 2. -/
theorem seatPrefixCount_progression_with_terminals (k q a d : ℕ) (odd : d%2=1) (hK : k≤256) :
    ((range (2^k)).filter (fun i ↦
      seatProgressionNoDrop k a d i ∧ oddCount k (a+d*i)=q)).card =
      seatPrefixCount k q +
      ((range (2^k)).filter (fun i ↦
        seatTerminalExcess k (a+d*i) ∧ oddCount k (a+d*i)=q)).card := by
  rw [seat_progression_survival_partition k a d hK,
      ← seatPrefixCount_eq_coefficient_progression_card k q a d odd]

/-- Up to depth 256 the exact count holds for all odd-stride blocks
that exclude 0 and 1, with no further size condition. -/
theorem seatPrefixCount_progression_256 (k q a d : ℕ) (odd : d%2=1) (hK : k≤256) (ha : 2≤a) :
    ((range (2^k)).filter (fun i ↦
      seatProgressionNoDrop k a d i ∧ oddCount k (a+d*i)=q)).card = seatPrefixCount k q := by
  rw [seatPrefixCount_progression_with_terminals k q a d odd hK]
  have empty : (range (2^k)).filter (fun i ↦
      seatTerminalExcess k (a+d*i) ∧ oddCount k (a+d*i)=q) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have h := (mem_filter.mp hi).2.1
    unfold seatTerminalExcess at h
    omega
  rw [empty,card_empty,Nat.add_zero]

theorem seatPrefixCount_total_progression_with_terminals (k a d : ℕ) (odd : d%2=1) (hK : k≤256) :
    ((range (2^k)).filter (seatProgressionNoDrop k a d)).card =
      (∑ q ∈ range (k+1), seatPrefixCount k q) +
      ((range (2^k)).filter (fun i ↦ seatTerminalExcess k (a+d*i))).card := by
  have transfer := seat_progression_card k a d odd
    (fun i ↦ seatPrefixSafe k (a+d*i)) (seatPrefixSafe k)
    (fun i _ ↦ seat_prefix_safe_mod k (a+d*i))
  rw [seatPrefixCount_total,← transfer]
  simpa only [and_true] using seat_progression_survival_partition k a d hK (fun _ ↦ True)

/-- On the low aligned block both terminal corrections really occur. -/
theorem seat_window_eight_zero_block_count :
    ((range (2^8)).filter (seatProgressionNoDrop 8 0 1)).card = 21 := by
  rw [seatPrefixCount_total_progression_with_terminals 8 0 1 (by decide) (by decide)]
  have row : (∑ q ∈ range (8+1), seatPrefixCount 8 q) = 19 := seatPrefixCount_totals_examples.1
  rw [row]
  decide +kernel

/-- The terminal correction needs no enumeration. The only way a
block starting at zero contains 1 is to have stride 1. -/
theorem seatTerminalExcess_card (k a d : ℕ) (hd : 0<d) :
    ((range (2^k)).filter (fun i ↦ seatTerminalExcess k (a+d*i))).card =
      (if a=0 ∧ 0<k then 1 else 0) +
      (if (a=1 ∨ a=0 ∧ d=1) ∧ 2≤k then 1 else 0) := by
  let R := range (2^k)
  let A := R.filter (fun i ↦ a+d*i=0 ∧ 0<k)
  let B := R.filter (fun i ↦ a+d*i=1 ∧ 2≤k)
  have split : R.filter (fun i ↦ seatTerminalExcess k (a+d*i)) = A ∪ B := by
    apply Finset.ext
    intro i
    simp only [A,B,mem_union]
    rw [mem_filter,mem_filter,mem_filter]
    unfold seatTerminalExcess
    tauto
  have disj : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro i hi hb
    have first := (mem_filter.mp hi).2.1
    have second := (mem_filter.mp hb).2.1
    omega
  change (R.filter _).card = _
  rw [split,card_union_of_disjoint disj]
  have small : 0 < 2^k := by positivity
  have big (hk : 2≤k) : 1 < 2^k := by
    have h := Nat.pow_le_pow_right (by decide : 0<2) hk
    norm_num at h
    omega
  have ha : A.card = if a=0 ∧ 0<k then 1 else 0 := by
    have eq : A = if a=0 ∧ 0<k then {0} else ∅ := by
      apply Finset.ext
      intro i
      unfold A
      rw [mem_filter]
      by_cases h : a=0 ∧ 0<k
      · rw [ite_eq_left h,mem_singleton]
        constructor
        · intro hi
          have mul : d*i=0 := by have := hi.2.1; omega
          exact (Nat.mul_eq_zero.mp mul).resolve_left (Nat.ne_of_gt hd)
        · rintro rfl
          exact ⟨mem_range.mpr small,by simpa using h.1,h.2⟩
      · rw [ite_eq_right h]
        simp only [notMem_empty,iff_false]
        intro hi
        exact h ⟨by have := hi.2.1; omega,hi.2.2⟩
    rw [eq]
    split <;> simp
  have hb : B.card = if (a=1 ∨ a=0 ∧ d=1) ∧ 2≤k then 1 else 0 := by
    have limit {i : ℕ} (h : a+d*i=1) : i≤1 := by
      have le := Nat.mul_le_mul_right i hd
      omega
    have eq : B = if (a=1 ∨ a=0 ∧ d=1) ∧ 2≤k then
        (if a=1 then {0} else {1}) else ∅ := by
      apply Finset.ext
      intro i
      unfold B
      rw [mem_filter]
      by_cases yes : (a=1 ∨ a=0 ∧ d=1) ∧ 2≤k
      · rw [ite_eq_left yes]
        rcases yes.1 with one | ⟨zero,one⟩
        · rw [ite_eq_left one,mem_singleton]
          constructor
          · intro hi
            have mul : d*i=0 := by have := hi.2.1; omega
            exact (Nat.mul_eq_zero.mp mul).resolve_left (Nat.ne_of_gt hd)
          · rintro rfl
            exact ⟨mem_range.mpr small,by simpa using one,yes.2⟩
        · have notOne : a≠1 := by omega
          rw [ite_eq_right notOne,mem_singleton]
          constructor
          · intro hi
            simpa only [zero,one,Nat.zero_add,Nat.one_mul] using hi.2.1
          · rintro rfl
            exact ⟨mem_range.mpr (big yes.2),by simp [zero,one],yes.2⟩
      · rw [ite_eq_right yes]
        simp only [notMem_empty,iff_false]
        intro hi
        have il := limit hi.2.1
        exact yes ⟨by interval_cases i <;> simp_all; omega,hi.2.2⟩
    rw [eq]
    split
    · split <;> simp
    · simp
  rw [ha,hb]

/-- Count surviving extensions of the depth-s prefix at a, grouped by
the total odd count after n additional rounds. -/
def seatSeededCount (s a n q : ℕ) : ℕ :=
  ∑ i ∈ range (2^n), seatPrefixMark (s+n) q (a+2^s*i)

theorem seatSeededCount_zero (s a q : ℕ) :
    seatSeededCount s a 0 q = if seatPrefixSafe s a ∧ oddCount s a=q then 1 else 0 := by
  change (∑ i ∈ range 1, seatPrefixMark s q (a+2^s*i)) = _
  rw [sum_range_one,Nat.mul_zero,Nat.add_zero]
  rfl

/-- The same update as the unconditioned count, initialized at
the fixed initial word instead of the empty word. -/
theorem seatSeededCount_succ (s a n q : ℕ) :
    seatSeededCount s a (n+1) q =
      if 2^(s+n+1) ≤ 3^q then
        seatSeededCount s a n q + (if q=0 then 0 else seatSeededCount s a n (q-1))
      else 0 := by
  unfold seatSeededCount
  rw [Nat.add_assoc s n 1 |>.symm]
  apply seat_prefix_mark_split
  intro i
  rw [pow_add]
  ring

/-- The conditional count transfers to any full block whose stride
is 2^s times an odd number. It uses only the prefix of the seed and
does not require the block or its first element to be aligned. -/
theorem seatSeededCount_eq_coefficient_card (s a n q d : ℕ) (odd : d%2=1) :
    seatSeededCount s a n q =
      ((range (2^n)).filter (fun i ↦
        seatPrefixSafe (s+n) (a+(2^s*d)*i) ∧ oddCount (s+n) (a+(2^s*d)*i)=q)).card := by
  unfold seatSeededCount seatPrefixMark
  have base : ((range (2^n)).filter (fun i ↦
      seatPrefixSafe (s+n) (a+2^s*i) ∧ oddCount (s+n) (a+2^s*i)=q)).card =
      ∑ i ∈ range (2^n),
        if seatPrefixSafe (s+n) (a+2^s*i) ∧ oddCount (s+n) (a+2^s*i)=q then 1 else 0 := by
    rw [Finset.card_filter]
  rw [← base]
  symm
  apply seat_progression_card n 0 d odd
  intro i _
  let x := a+(2^s*d)*i
  let y := a+2^s*((d*i)%2^n)
  let t := (d*i)/2^n
  have split : y+2^(s+n)*t=x := calc
    _ = a+2^s*((d*i)%2^n+2^n*t) := by dsimp [y]; rw [pow_add]; ring
    _ = _ := by dsimp [t,x]; rw [Nat.mod_add_div]; ring
  have same (l : ℕ) (hl : l≤s+n) : oddCount l x = oddCount l y := by
    simpa only [split] using forward_shift_prefix_oddCount y (s+n) t l hl
  have safe : seatPrefixSafe (s+n) x ↔ seatPrefixSafe (s+n) y :=
    ⟨fun f l hl ↦ by simpa only [same l hl] using f l hl,
     fun f l hl ↦ by simpa only [same l hl] using f l hl⟩
  simp only [Nat.zero_add]
  change (seatPrefixSafe (s+n) x ∧ oddCount (s+n) x=q) ↔
    seatPrefixSafe (s+n) y ∧ oddCount (s+n) y=q
  rw [safe,same (s+n) le_rfl]

/-- With s+n at most 256 and a at least 2, the conditional histogram
counts actual no-drop starts, not merely safe coefficient words. -/
theorem seatSeededCount_eq_nodrop_card (s a n q d : ℕ) (odd : d%2=1)
    (ha : 2≤a) (depth : s+n≤256) :
    ((range (2^n)).filter (fun i ↦
      seatProgressionNoDrop (s+n) a (2^s*d) i ∧ oddCount (s+n) (a+(2^s*d)*i)=q)).card =
      seatSeededCount s a n q := by
  rw [seatSeededCount_eq_coefficient_card s a n q d odd]
  apply congrArg Finset.card
  apply Finset.ext
  intro i
  rw [mem_filter,mem_filter]
  have h : 2≤a+(2^s*d)*i := by omega
  simp only [seatProgressionNoDrop,seatPrefixSafe,seat_window_no_drop_iff_no_contraction_256 h depth]

/-- The existing executable row update also handles a fixed prefix.
The starting row has at most one nonzero cell. -/
def seatSeededCountRow (s a : ℕ) : ℕ → Array ℕ
  | 0 => Array.ofFn fun q : Fin (s+1) ↦ seatPrefixMark s q.val a
  | n+1 => seatCountStep (s+n) (seatSeededCountRow s a n)

private theorem seatSeededCount_zero_of_lt {s a n q : ℕ} (high : s+n<q) :
    seatSeededCount s a n q = 0 := by
  unfold seatSeededCount
  apply sum_eq_zero
  intro i _
  unfold seatPrefixMark
  exact ite_eq_right (fun ⟨_,eq⟩ ↦ (Nat.not_lt_of_ge (eq ▸ seat_oddCount_le (s+n) _)) high)

theorem seatSeededCountRow_spec (s a n q : ℕ) :
    (seatSeededCountRow s a n)[q]?.getD 0 = seatSeededCount s a n q := by
  induction n generalizing q with
  | zero =>
    rw [seatSeededCountRow,Array.getElem?_ofFn]
    by_cases h : q<s+1
    · simp only [h,dite_true,Option.getD_some,seatPrefixMark,seatSeededCount_zero]
    · simp [h,seatSeededCount_zero_of_lt (by omega : s+0<q)]
  | succ n ih =>
    rw [seatSeededCountRow,seatCountStep,Array.getElem?_ofFn]
    by_cases h : q<s+n+2
    · simp only [h,dite_true,Option.getD_some,ih,seatSeededCount_succ]
    · simp [h,seatSeededCount_zero_of_lt (by omega : s+(n+1)<q)]

/-- Two different admissible prefixes at depth 3 have different
eight-round histograms. The lists give bins q=6,7,8. -/
theorem seatSeededCount_examples :
    (seatSeededCount 3 3 5 6 = 3 ∧ seatSeededCount 3 3 5 7 = 1 ∧ seatSeededCount 3 3 5 8 = 0) ∧
    (seatSeededCount 3 7 5 6 = 9 ∧ seatSeededCount 3 7 5 7 = 5 ∧ seatSeededCount 3 7 5 8 = 1) := by
  simp_rw [← seatSeededCountRow_spec]
  decide +kernel

end ChainReading

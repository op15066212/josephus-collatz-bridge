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

/-- The two higher-bit extensions have the same previous word but
opposite next parities. Their new clock labels therefore differ by one. -/
private theorem seatPrefixMark_pair (k q x : ℕ) :
    seatPrefixMark (k+1) q x + seatPrefixMark (k+1) q (2^k+x) =
      if 2^(k+1) ≤ 3^q then
        seatPrefixMark k q x + (if q=0 then 0 else seatPrefixMark k (q-1) x)
      else 0 := by
  let y := x+2^k
  obtain ⟨_,count,finish⟩ := forward_shift_word_affine x k 1
  simp only [mul_one] at count finish
  have same (j : ℕ) (hj : j ≤ k) : oddCount j y = oddCount j x := by
    have eq : 2^j*(2^(k-j)) = 2^k := by
      rw [← pow_add,Nat.add_sub_cancel' hj]
    simpa only [y,eq] using (forward_shift_word_affine x j (2^(k-j))).2.1
  have h : seatPrefixSafe k y ↔ seatPrefixSafe k x :=
    ⟨fun f j hj ↦ by simpa only [same j hj] using f j hj,
     fun f j hj ↦ by simpa only [same j hj] using f j hj⟩
  rw [Nat.add_comm (2^k) x,seatPrefixMark_extend k q x x Iff.rfl rfl,
    seatPrefixMark_extend k q x y h count]
  by_cases power : 2^(k+1) ≤ 3^q
  · simp only [power,ite_true]
    have odd : 3^oddCount k x%2=1 := by rw [Nat.pow_mod]; simp
    have opposite : TcIter k y%2=0 ↔ TcIter k x%2≠0 := by
      change TcIter k (x+2^k)%2=0 ↔ _
      rw [finish,Nat.add_mod (TcIter k x),odd]
      have z := Nat.mod_lt (TcIter k x) (by decide : 0 < 2)
      omega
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

end ChainReading

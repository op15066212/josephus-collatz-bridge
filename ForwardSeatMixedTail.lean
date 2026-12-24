import ForwardSeatOddTail

/-! Nonperiodic paths through the noncontraction masks that no natural
number realizes. Real starts obey an extra quantitative constraint:
late odd runs cannot have arbitrarily large excess length. -/
namespace ChainReading
open Accelerated

/-- The one-step height bound also holds at zero. -/
theorem seat_height_plus_one_le (k x : ℕ) : TcIter k x+1 ≤ 2^k*(x+1) := by
  induction k with
  | zero => simp [TcIter]
  | succ k ih =>
    rw [TcIter_succ,pow_succ]
    have one (y : ℕ) : Tc y+1 ≤ 2*(y+1) := by unfold Tc; split <;> omega
    calc
      _ ≤ 2*(TcIter k x+1) := one _
      _ ≤ 2*(2^k*(x+1)) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

/-- A natural orbit cannot realize m consecutive odd steps after depth k
unless the endpoint has sufficient height. -/
theorem seat_odd_run_length_le {k m x c : ℕ} (small : x+1 ≤ 2^c)
    (all : ∀ j < m, TcIter (k+j) x%2=1) : m ≤ k+c := by
  have h : 2^m ∣ TcIter k x+1 :=
    (seat_all_odd_iff_dvd m (TcIter k x)).mp
      (fun j hj ↦ by simpa only [TcIter_add_bridge] using all j hj)
  have bound := (Nat.le_of_dvd (by omega : 0 < TcIter k x+1) h).trans
    ((seat_height_plus_one_le k x).trans (Nat.mul_le_mul_left (2^k) small))
  rw [← pow_add] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

private theorem seat_parity_of_mod {k r x : ℕ} (initial : x%2^k=r) :
    SameForwardParity r x k := by
  have eq : r+2^k*(x/2^k)=x := by rw [← initial,Nat.mod_add_div]
  simpa only [eq] using (forward_shift_word_affine r k (x/2^k)).1

private def seatEvenExtension (k r : ℕ) : ℕ :=
  if TcIter k r%2=0 then r else r+2^k

private theorem seat_even_extension (k r : ℕ) :
    TcIter k (seatEvenExtension k r)%2=0 := by
  unfold seatEvenExtension
  split
  next ev => exact ev
  next od =>
    have finish := (forward_shift_word_affine r k 1).2.2
    simp only [mul_one] at finish
    rw [finish,Nat.add_mod]
    have h : 3^oddCount k r%2=1 := by rw [Nat.pow_mod]; simp
    rw [h]
    omega

private theorem seat_even_extension_mod (k r : ℕ) :
    seatEvenExtension k r%2^k = r%2^k := by
  unfold seatEvenExtension
  split
  · rfl
  · simpa only [mul_one] using Nat.add_mul_mod_self_left r (2^k) 1

private theorem seat_even_extension_lt {k r : ℕ} (h : r<2^k) : seatEvenExtension k r < 2^(k+1) := by
  unfold seatEvenExtension
  rw [pow_succ,mul_two]
  split <;> omega

private noncomputable def seatMixedExtension (k r a : ℕ) : ℕ :=
  seatEvenExtension (k+a) (seatOddTailResidue k r a)

private theorem seat_mixed_extension {k r a : ℕ} (hr : r<2^k) :
    seatMixedExtension k r a < 2^(k+a+1) ∧
    seatMixedExtension k r a % 2^k = r ∧
    (∀ j<a, TcIter (k+j) (seatMixedExtension k r a)%2=1) ∧
    TcIter (k+a) (seatMixedExtension k r a)%2=0 := by
  let y := seatOddTailResidue k r a
  obtain ⟨hy,span,tail⟩ := seatOddTailResidue_spec hr a
  have pr : seatMixedExtension k r a%2^(k+a)=y :=
    (seat_even_extension_mod (k+a) y).trans (Nat.mod_eq_of_lt hy)
  have par := seat_parity_of_mod pr
  refine ⟨seat_even_extension_lt hy,?_,?_,seat_even_extension _ _⟩
  · rw [← Nat.mod_mod_of_dvd (seatMixedExtension k r a) (Nat.pow_dvd_pow 2 (by omega : k≤k+a)),pr]
    exact span
  · intro j hj
    have o := (seat_all_odd_iff_dvd a (TcIter k y)).mpr tail j hj
    rw [← TcIter_add_bridge] at o
    exact (par (k+j) (by omega)).symm.trans o

private theorem seat_odd_suffix_count {k a x : ℕ}
    (h : ∀ j<a, TcIter (k+j) x%2=1) :
    oddCount (k+a) x = oddCount k x+a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have step := h a (by omega)
    rw [Nat.add_succ,oddCount_succ,ite_eq_right (by omega),
      ih (fun j hj ↦ h j (by omega))]
    omega

private theorem seat_pow_gap {a : ℕ} (ha : 2 ≤ a) : 2^(a+1) ≤ 3^a := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ha
  induction d with
  | zero => decide
  | succ d ih =>
    change 2^((2+d+1)+1) ≤ 3^((2+d)+1)
    rw [pow_succ (2:ℕ),pow_succ (3:ℕ)]
    exact (Nat.mul_le_mul_right 2 (ih (by omega))).trans (Nat.mul_le_mul_left _ (by decide : 2≤3))

private theorem seat_mixed_extension_safe {k r a : ℕ} (hr : r<2^k)
    (safe : seatPrefixSafe k r) (ha : 2≤a) : seatPrefixSafe (k+a+1) (seatMixedExtension k r a) := by
  let z := seatMixedExtension k r a
  let y := seatOddTailResidue k r a
  obtain ⟨_,initial,odd,ending⟩ := seat_mixed_extension (a:=a) hr
  have hy := (seatOddTailResidue_spec hr a).1
  have modEq : z%2^(k+a)=y :=
    (seat_even_extension_mod (k+a) y).trans (Nat.mod_eq_of_lt hy)
  have same (j : ℕ) (hj : j≤k+a) : oddCount j z = oddCount j y := by
    have eq : y+2^(k+a)*(z/2^(k+a))=z := by rw [← modEq,Nat.mod_add_div]
    simpa only [eq] using forward_shift_prefix_oddCount y (k+a) (z/2^(k+a)) j hj
  intro j hj
  change 2^j ≤ 3^oddCount j z
  rcases hj.lt_or_eq with lt | rfl
  · rw [same j (by omega)]
    exact seatOddTailResidue_safe safe a j (by omega)
  · have eq : r+2^k*(z/2^k)=z := by rw [← initial,Nat.mod_add_div]
    have cnt : oddCount k z=oddCount k r := by
      simpa only [eq] using forward_shift_prefix_oddCount r k (z/2^k) k le_rfl
    have count : oddCount (k+a+1) z = oddCount k r+a := calc
      _ = oddCount (k+a) z := by
        rw [oddCount_succ]
        have e : TcIter (k+a) z%2=0 := ending
        simp [e]
      _ = oddCount k z+a := seat_odd_suffix_count odd
      _ = _ := by rw [cnt]
    rw [count,Nat.add_assoc k a 1,pow_add (2:ℕ),pow_add (3:ℕ)]
    exact Nat.mul_le_mul (safe k le_rfl) (seat_pow_gap ha)

/-- The stage appends depth+n+2 odd bits and one even bit. -/
def seatMixedDepth (k : ℕ) : ℕ → ℕ
  | 0 => k
  | n+1 => seatMixedDepth k n + (seatMixedDepth k n+n+2) + 1

/-- The unique representative chosen by this extension at each stage. -/
noncomputable def seatMixedResidue (k r : ℕ) : ℕ → ℕ
  | 0 => r
  | n+1 => seatMixedExtension (seatMixedDepth k n) (seatMixedResidue k r n) (seatMixedDepth k n+n+2)

theorem seatMixedResidue_stage {k r : ℕ} (hr : r<2^k) (safe : seatPrefixSafe k r) (n : ℕ) :
    seatMixedResidue k r n < 2^(seatMixedDepth k n) ∧
    seatPrefixSafe (seatMixedDepth k n) (seatMixedResidue k r n) := by
  induction n with
  | zero => exact ⟨hr,safe⟩
  | succ n ih =>
    exact ⟨(seat_mixed_extension ih.1).1,seat_mixed_extension_safe ih.1 ih.2 (by omega)⟩

private theorem seatMixedDepth_ge (k n : ℕ) : n ≤ seatMixedDepth k n := by
  induction n with
  | zero => simp
  | succ n ih => rw [seatMixedDepth]; omega

theorem seatMixedResidue_step {k r : ℕ} (hr : r<2^k) (safe : seatPrefixSafe k r) (n : ℕ) :
    let p := seatMixedDepth k n
    let m := p+n+2
    let z := seatMixedResidue k r (n+1)
    z%2^p = seatMixedResidue k r n ∧
    (∀ j<m, TcIter (p+j) z%2=1) ∧ TcIter (p+m) z%2=0 :=
  (seat_mixed_extension (seatMixedResidue_stage hr safe n).1).2

theorem seatMixedResidue_compatible {k r : ℕ} (hr : r<2^k) (safe : seatPrefixSafe k r)
    {m n : ℕ} (hmn : m≤n) :
    seatMixedResidue k r n % 2^(seatMixedDepth k m) = seatMixedResidue k r m := by
  induction n, hmn using Nat.le_induction with
  | base => exact Nat.mod_eq_of_lt (seatMixedResidue_stage hr safe m).1
  | succ n hn ih =>
    have mono : Monotone (seatMixedDepth k) := monotone_nat_of_le_succ (fun j ↦ by rw [seatMixedDepth]; omega)
    have div := Nat.pow_dvd_pow 2 (mono hn)
    rw [← Nat.mod_mod_of_dvd (seatMixedResidue k r (n+1)) div,(seatMixedResidue_step hr safe n).1,ih]

/-- Every natural candidate fails to realize this compatible branch, even
though each stage satisfies all coefficient constraints. -/
theorem seatMixedResidue_excludes {k r : ℕ} (hr : r<2^k) (safe : seatPrefixSafe k r) (x : ℕ) :
    let n := x+1
    x%2^(seatMixedDepth k (n+1)) ≠ seatMixedResidue k r (n+1) := by
  intro n eq
  have par := seat_parity_of_mod eq
  obtain ⟨_,odd,_⟩ := seatMixedResidue_step hr safe n
  have le := seat_odd_run_length_le (k:=seatMixedDepth k n) (m:=seatMixedDepth k n+n+2)
    (c:=n) (Nat.le_of_lt (Nat.lt_two_pow_self (n:=n))) (fun j hj ↦ by
      have lt : seatMixedDepth k n+j < seatMixedDepth k (n+1) := calc
        _ < seatMixedDepth k n+(seatMixedDepth k n+n+2) := Nat.add_lt_add_left hj _
        _ < _ := Nat.lt_succ_self _
      exact (par _ lt).symm.trans (odd j hj))
  omega

/-- The forced bits have arbitrarily late even bits and cannot be eventually
periodic, for any infinite parity word that agrees with the stages. -/
theorem seatMixedResidue_no_eventual_period {k r : ℕ} (hr : r<2^k)
    (safe : seatPrefixSafe k r) {w : ℕ → ℕ}
    (agrees : ∀ n j, j < seatMixedDepth k n → w j = TcIter j (seatMixedResidue k r n)%2)
    (s d : ℕ) (hd : 0<d) : ¬ ∀ j ≥ s, w (j+d)=w j := by
  intro periodic
  let n := s+d
  let p := seatMixedDepth k n
  let m := p+n+2
  have hn : n ≤ p := seatMixedDepth_ge k n
  let j := p+(m-d)
  have js : s≤j := by dsimp [j,n] at *; omega
  have jLt : j < seatMixedDepth k (n+1) := by rw [seatMixedDepth]; omega
  have jd : j+d=p+m := by dsimp [j,m,n]; omega
  have jdLt : j+d < seatMixedDepth k (n+1) := by rw [jd,seatMixedDepth]; omega
  obtain ⟨_,odd,even⟩ := seatMixedResidue_step hr safe n
  have o : w j=1 := (agrees (n+1) j jLt).trans (odd (m-d) (by omega))
  have e : w (j+d)=0 := (agrees (n+1) _ jdLt).trans (by rw [jd]; exact even)
  have := periodic j js
  omega

/-- Coherence produces an actual infinite word; no compactness assumption
about the natural starting points is used. -/
theorem seatMixedResidue_word {k r : ℕ} (hr : r<2^k) (safe : seatPrefixSafe k r) :
    ∃ w : ℕ → ℕ, ∀ n j, j < seatMixedDepth k n →
      w j = TcIter j (seatMixedResidue k r n)%2 := by
  refine ⟨fun j ↦ TcIter j (seatMixedResidue k r (j+1))%2,?_⟩
  intro n j hj
  rcases le_total n (j+1) with h | h
  · exact (seat_parity_of_mod (seatMixedResidue_compatible hr safe h)) j hj |>.symm
  · exact (seat_parity_of_mod (seatMixedResidue_compatible hr safe h)) j
      (lt_of_lt_of_le (Nat.lt_succ_self j) (seatMixedDepth_ge k (j+1)))

/-- Sufficiently high lifts of each finite stage have actual, not just
coefficient, non-descent for the entire stage. -/
theorem seatMixedResidue_large_lifts {k r : ℕ} (hr : r<2^k) (safe : seatPrefixSafe k r)
    (n t : ℕ) (big : seatMixedDepth k n ≤ 3*t) :
    let d := seatMixedDepth k n
    let x := seatMixedResidue k r n+2^d*t
    ∀ j ≤ d, x ≤ TcIter j x :=
  (seat_window_stable_lifts _ _ _ big).mpr (seatMixedResidue_stage hr safe n).2

end ChainReading

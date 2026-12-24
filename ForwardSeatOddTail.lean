import ForwardSeatPrefixCount

/-! An eventually all-odd compatible branch above each safe prefix.
Each finite stage is realized by a full residue class, but no natural
number realizes the entire branch. -/
namespace ChainReading
open Accelerated

/-- The finite all-odd itinerary is the class `-1` modulo `2^m`. -/
theorem seat_all_odd_iff_dvd (m x : ℕ) :
    (∀ j < m, TcIter j x % 2 = 1) ↔ 2^m ∣ x+1 := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have bit : x%2 = 1 ↔ 2 ∣ x+1 := by
      rw [Nat.dvd_iff_mod_eq_zero]; omega
    have shift (j : ℕ) : TcIter (j+1) x = TcIter j (Tc x) := by
      calc
        _ = TcIter (1+j) x := congrArg (fun i ↦ TcIter i x) (Nat.add_comm j 1)
        _ = _ := TcIter_add_bridge 1 j x
    have step (hx : x%2=1) : (Tc x+1)*2 = 3*(x+1) := by
      unfold Tc
      rw [ite_eq_right (by omega : x%2≠0)]
      omega
    have reduce (hx : x%2=1) : (2^(m+1) ∣ x+1) ↔ (2^m ∣ Tc x+1) := calc
      _ ↔ 2^(m+1) ∣ 3*(x+1) :=
        ⟨fun h ↦ dvd_mul_of_dvd_right h 3,
         ((show Nat.Coprime 2 3 by decide).pow_left (m+1)).dvd_of_dvd_mul_left⟩
      _ ↔ _ := by
        rw [← step hx,pow_succ]
        exact Nat.mul_dvd_mul_iff_right (by decide)
    constructor
    · intro all
      have hx : x%2=1 := all 0 (Nat.zero_lt_succ _)
      refine (reduce hx).mpr ((ih (Tc x)).mp (fun j hj ↦ ?_))
      rw [← shift]
      exact all (j+1) (Nat.succ_lt_succ hj)
    · intro div
      have hx : x%2=1 := bit.mpr ((Nat.pow_dvd_pow 2 (by omega : 1 ≤ m+1)).trans div)
      intro j hj
      cases j with
      | zero => exact hx
      | succ j =>
        rw [shift]
        exact ((ih (Tc x)).mpr ((reduce hx).mp div)) j (by omega)

private theorem seat_tail_div_shift (k m r t : ℕ) :
    (2^m ∣ TcIter k (r+2^(k+m)*t)+1) ↔ (2^m ∣ TcIter k r+1) := by
  have finish := (forward_shift_word_affine r k (2^m*t)).2.2
  rw [← mul_assoc,← pow_add] at finish
  have e : TcIter k (r+2^(k+m)*t)+1 =
      (TcIter k r+1)+2^m*(3^oddCount k r*t) := by rw [finish]; ring
  rw [e,Nat.dvd_iff_mod_eq_zero,Nat.add_mul_mod_self_left,← Nat.dvd_iff_mod_eq_zero]

private theorem seat_tail_div_mod (k m x : ℕ) :
    (2^m ∣ TcIter k x+1) ↔ (2^m ∣ TcIter k (x%2^(k+m))+1) := by
  simpa only [Nat.mod_add_div] using seat_tail_div_shift k m (x%2^(k+m)) (x/2^(k+m))

private theorem seat_ternary_odd (q : ℕ) : 3^q%2=1 := by rw [Nat.pow_mod]; simp

private noncomputable def seatTailIndex (k r m : ℕ) : Fin (2^m) :=
  let a := TcIter k r+1
  let d := 3^oddCount k r
  (Equiv.ofBijective _ (seatProgressionResidue_bijective m a d (seat_ternary_odd _))).symm
    ⟨0,by positivity⟩

/-- Start in residue class r and demand an odd suffix of length m after
the given k rounds. This is its representative at depth k+m. -/
noncomputable def seatOddTailResidue (k r m : ℕ) : ℕ :=
  r+2^k*(seatTailIndex k r m).val

private theorem seat_tail_index_spec (k r m : ℕ) :
    seatProgressionResidue m (TcIter k r+1) (3^oddCount k r) (seatTailIndex k r m) =
      ⟨0,by positivity⟩ :=
  Equiv.apply_symm_apply (Equiv.ofBijective _ (seatProgressionResidue_bijective m _ _
    (seat_ternary_odd _))) _

private theorem seat_tail_class (k r m : ℕ) :
    2^m ∣ TcIter k (seatOddTailResidue k r m)+1 := by
  rw [seatOddTailResidue,(forward_shift_word_affine r k (seatTailIndex k r m).val).2.2]
  apply Nat.dvd_iff_mod_eq_zero.mpr
  have e := congrArg Fin.val (seat_tail_index_spec k r m)
  change (TcIter k r+1+3^oddCount k r*(seatTailIndex k r m).val)%2^m = 0 at e
  simpa only [Nat.add_assoc,Nat.add_comm _ 1,Nat.add_left_comm] using e

/-- There is exactly one residue above r realizing the prescribed odd
suffix of length m. The test is on the endpoint after the shared prefix. -/
theorem seatOddTailResidue_spec {k r : ℕ} (hr : r < 2^k) (m : ℕ) :
    seatOddTailResidue k r m < 2^(k+m) ∧
    seatOddTailResidue k r m % 2^k = r ∧
    2^m ∣ TcIter k (seatOddTailResidue k r m)+1 := by
  refine ⟨?_,?_,seat_tail_class k r m⟩
  · rw [seatOddTailResidue,pow_add]
    calc
      _ < 2^k*((seatTailIndex k r m).val+1) := by rw [mul_add,mul_one]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ (seatTailIndex k r m).isLt
  · simp [seatOddTailResidue,Nat.mod_eq_of_lt hr]

theorem seatOddTailResidue_unique {k r m y : ℕ}
    (bound : y < 2^(k+m)) (initial : y%2^k = r) (oddTail : 2^m ∣ TcIter k y+1) :
    y = seatOddTailResidue k r m := by
  let i : Fin (2^m) := ⟨y/2^k,(Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^k)).mpr
    (by simpa only [← pow_add, Nat.add_comm m k] using bound)⟩
  have yEq : r+2^k*i.val = y := by dsimp [i]; rw [← initial,Nat.mod_add_div]
  have finish := (forward_shift_word_affine r k i.val).2.2
  rw [yEq] at finish
  have congruence : seatProgressionResidue m (TcIter k r+1) (3^oddCount k r) i =
      ⟨0,by positivity⟩ := by
    apply Fin.ext
    change (TcIter k r+1+3^oddCount k r*i.val)%2^m = 0
    rw [show TcIter k r+1+3^oddCount k r*i.val = TcIter k y+1 by rw [finish]; ring]
    exact Nat.dvd_iff_mod_eq_zero.mp oddTail
  have same := (seatProgressionResidue_bijective m (TcIter k r+1) (3^oddCount k r)
    (seat_ternary_odd _)).1 (congruence.trans (seat_tail_index_spec k r m).symm)
  rw [← yEq,same,seatOddTailResidue]

/-- Reducing the longer word yields the shorter word, not just some
other residue in the starting class. -/
theorem seatOddTailResidue_compatible {k r : ℕ} (hr : r < 2^k)
    {m n : ℕ} (hmn : m ≤ n) :
    seatOddTailResidue k r n % 2^(k+m) = seatOddTailResidue k r m := by
  let y := seatOddTailResidue k r n
  apply seatOddTailResidue_unique (Nat.mod_lt y (by positivity))
  · rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : k ≤ k+m))]
    exact (seatOddTailResidue_spec hr n).2.1
  · exact (seat_tail_div_mod k m y).mp
      ((Nat.pow_dvd_pow 2 hmn).trans (seat_tail_class k r n))

/-- The continuation stays in the no-contraction mask at every depth. -/
theorem seatOddTailResidue_safe {k r : ℕ} (safe : seatPrefixSafe k r) (m : ℕ) :
    seatPrefixSafe (k+m) (seatOddTailResidue k r m) := by
  let y := seatOddTailResidue k r m
  have same (j : ℕ) (hj : j ≤ k) : oddCount j y = oddCount j r :=
    forward_shift_prefix_oddCount r k (seatTailIndex k r m).val j hj
  have all (j : ℕ) (hj : j < m) : TcIter (k+j) y%2=1 := by
    rw [TcIter_add_bridge]
    exact (seat_all_odd_iff_dvd m (TcIter k y)).mpr (seat_tail_class k r m) j hj
  have preserve (a : ℕ) (ha : a ≤ m) : 2^(k+a) ≤ 3^oddCount (k+a) y := by
    induction a with
    | zero => simpa only [Nat.add_zero,same k le_rfl] using safe k le_rfl
    | succ a ih =>
      rw [Nat.add_succ,oddCount_succ,ite_eq_right (by have := all a (by omega); omega),
        pow_succ (2:ℕ),pow_succ (3:ℕ)]
      have less := ih (by omega)
      calc
        _ ≤ 3^oddCount (k+a) y * 2 := Nat.mul_le_mul_right _ less
        _ ≤ _ := Nat.mul_le_mul_left _ (by decide)
  intro j jmax
  change 2^j ≤ 3^oddCount j y
  by_cases small : j ≤ k
  · simpa only [same j small] using safe j small
  · simpa only [Nat.add_sub_of_le (by omega : k ≤ j)] using preserve (j-k) (by omega)

/-- A proposed natural realization already fails by an explicit finite
depth depending on its endpoint after k rounds. -/
theorem seatOddTailResidue_excludes (k r x : ℕ) :
    let m := TcIter k x+1
    x % 2^(k+m) ≠ seatOddTailResidue k r m := by
  dsimp only
  intro eq
  have h := (seat_tail_div_mod k (TcIter k x+1) x).mpr
    (by rw [eq]; exact seat_tail_class k r _)
  exact (Nat.not_dvd_of_pos_of_lt (by omega) Nat.lt_two_pow_self) h

/-- Each finite stage lifts to arbitrarily high starts satisfying actual
non-descent, not just the coefficient test. -/
theorem seatOddTailResidue_large_lifts {k r : ℕ} (safe : seatPrefixSafe k r)
    (m t : ℕ) (large : k+m ≤ 3*t) :
    let x := seatOddTailResidue k r m+2^(k+m)*t
    ∀ j ≤ k+m, x ≤ TcIter j x := by
  exact (seat_window_stable_lifts (seatOddTailResidue k r m) (k+m) t large).mpr
    (seatOddTailResidue_safe safe m)

end ChainReading

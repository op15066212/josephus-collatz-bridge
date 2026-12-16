import PrimitiveWindows
import CollatzBridgeNoMeet

open JnextC CollatzIterate JosephusW
namespace OrbitMass.PrimitiveWindows

/-- Saturated odd-count prefixes on this block need no assumption on the preceding block. -/
def tightPrefixes (m x : ℕ) : Prop :=
  ∀ j ≤ m, countOdd j x = (j+1)/2

/-- The odd-index prefixes certify all the odd starts of two-step moves. -/
theorem tight_odd {m x : ℕ} (h : tightPrefixes m x) (i : ℕ) (hi : 2*i+1 ≤ m) :
    citer (2*i) x % 2 = 1 := by
  have t := odd_append (2*i) 1 x
  rw [h _ hi, h _ (by omega)] at t
  simp only [countOdd] at t
  split at t <;> omega

/-- Each certified pair can be replaced by one Josephus step. With odd m,
    the last odd input certifies one extra Collatz step beyond the block. -/
theorem tight_bridge {m x : ℕ} (h : tightPrefixes m x) (k : ℕ) (hk : 2*k ≤ m+1) :
    jiter k x = citer (2*k) x := by
  induction k with
  | zero => rfl
  | succ i ih =>
    change jnext (jiter i x) = citer (2*(i+1)) x
    rw [ih (by omega), JnextC.jnext_odd _ (tight_odd h i (by omega))]
    change citer 2 (citer (2*i) x) = citer (2*(i+1)) x
    rw [Accelerated.citer_add]
    congr 1
    omega

/-- A uniform extra Josephus step is impossible: already m=2 fails at k=2. -/
theorem two_prefix_boundary :
    tightPrefixes 2 (citer 2 4) ∧ jiter 2 (citer 2 4) ≠ citer 4 (citer 2 4) := by
  unfold tightPrefixes; decide

/-- Pair-by-pair synchronization is equivalent to the exact 2-adic divisibility condition. -/
theorem sync_iff_pow_dvd {x k : ℕ} (hx : 0 < x) :
    (∀ i ≤ k, jiter i x = citer (2*i) x) ↔ 2^k ∣ x+1 := by
  constructor
  · intro h
    exact (CollatzBridgeNoMeet.bridge_iff k x hx).mp (h k le_rfl)
  · intro hd i hi
    exact JnextC.jiter_eq_citer_two_mul_of_dvd i x
      (dvd_trans (Nat.pow_dvd_pow 2 hi) hd)

/-- The first mismatching pair is exactly v₂(x+1)+1; its signed gap is local. -/
theorem first_mismatch_iff {x k : ℕ} (hx : 0 < x) :
    ((∀ i ≤ k, jiter i x = citer (2*i) x) ∧
      jiter (k+1) x ≠ citer (2*(k+1)) x) ↔
    2^k ∣ x+1 ∧ ¬ 2^(k+1) ∣ x+1 := by
  constructor
  · rintro ⟨sync, mismatch⟩
    refine ⟨(sync_iff_pow_dvd hx).mp sync, ?_⟩
    intro nextDiv
    exact mismatch (JnextC.jiter_eq_citer_two_mul_of_dvd _ _ nextDiv)
  · rintro ⟨divides, notNext⟩
    refine ⟨(sync_iff_pow_dvd hx).mpr divides, ?_⟩
    intro equality
    exact notNext ((CollatzBridgeNoMeet.bridge_iff (k+1) x hx).mp equality)

/-- Once the exact 2-adic synchronization length is passed, paired endpoints never meet again. -/
theorem no_rejoin_after_first {x k j : ℕ} (hx : 0 < x)
    (notNext : ¬ 2^(k+1) ∣ x+1) (hj : k+1 ≤ j) :
    jiter j x ≠ citer (2*j) x := by
  intro equality
  have divides : 2^j ∣ x+1 := (CollatzBridgeNoMeet.bridge_iff j x hx).mp equality
  exact notNext (dvd_trans (Nat.pow_dvd_pow 2 hj) divides)

/-- Exact signed difference for a single pair, separated by the even input residue. -/
theorem pair_gap (y : ℕ) :
    (y % 2 = 1 ∧ jnext y = citer 2 y) ∨
    (y % 4 = 0 ∧ jnext y = citer 2 y + 5 * (y / 4)) ∨
    (y % 4 = 2 ∧ jnext y + 1 = citer 2 y) := by
  by_cases ho : y % 2 = 1
  · exact Or.inl ⟨ho, by simpa [citer] using JnextC.jnext_odd y ho⟩
  · have he : y % 2 = 0 := by omega
    have residues : y % 4 = 0 ∨ y % 4 = 2 := by omega
    have hj : jnext y = 3 * (y/2) := by
      rw [JnextC.jnext_even y he, CollatzIterate.collatz_even he]
    have hc0 : y % 4 = 0 → citer 2 y = y/4 := by
      intro h0
      have hh : (y/2)%2=0 := by omega
      rw [show citer 2 y = CollatzIterate.collatz (CollatzIterate.collatz y) from rfl,
        CollatzIterate.collatz_even he, CollatzIterate.collatz_even hh]
      omega
    have hc2 : y % 4 = 2 → citer 2 y = 3*(y/2)+1 := by
      intro h2
      have hh : (y/2)%2=1 := by omega
      rw [show citer 2 y = CollatzIterate.collatz (CollatzIterate.collatz y) from rfl,
        CollatzIterate.collatz_even he, CollatzIterate.collatz_odd hh]
    rcases residues with h0 | h2
    · exact Or.inr (Or.inl ⟨h0, by rw [hc0 h0, hj]; omega⟩)
    · exact Or.inr (Or.inr ⟨h2, by rw [hc2 h2, hj]⟩)

/-- At the first mismatch, the pair gap is determined by its Collatz start. -/
theorem first_mismatch_gap {x k : ℕ} (hx : 0 < x)
    (divides : 2^k ∣ x+1) (notNext : ¬ 2^(k+1) ∣ x+1) :
    let y := citer (2*k) x
    (y % 4 = 0 ∧ jiter (k+1) x = citer (2*(k+1)) x + 5 * (y/4)) ∨
    (y % 4 = 2 ∧ jiter (k+1) x + 1 = citer (2*(k+1)) x) := by
  have first := (first_mismatch_iff hx).mpr ⟨divides, notNext⟩
  have mismatch := first.2
  dsimp only
  rw [jiter, first.1 k le_rfl, show 2*(k+1) = 2+2*k by omega,
    ← Accelerated.citer_add] at mismatch ⊢
  exact (pair_gap (citer (2*k) x)).resolve_left (fun h => mismatch h.2)

/-- Signed-gap witnesses. The zero start is excluded by the hypotheses above. -/
theorem mismatch_direction_examples :
    (citer 0 2 % 4 = 2 ∧ jiter 1 2 + 1 = citer 2 2) ∧
    (citer 2 5 = 8 ∧ jiter 2 5 = citer 4 5 + 10) := by decide

end OrbitMass.PrimitiveWindows

import CollatzShortcut
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace ShortcutClockBarrier

open CollatzShortcut

/-- The translation after rewriting the affine recurrence in the coordinate x + 1. -/
def shiftBias : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n =>
    if (step^[k]) n % 2 = 1 then 3 * shiftBias k n else shiftBias k n + 2 ^ k

private theorem odd_shift (x : Nat) (odd : x % 2 = 1) :
    2 * (step x + 1) = 3 * (x + 1) := by
  have h := two_mul_step_odd x odd
  omega

private theorem even_shift (x : Nat) (even : x % 2 = 0) :
    2 * (step x + 1) = x + 1 + 1 := by
  have h := two_mul_step_even x even
  omega

theorem shiftBias_lt (k n : Nat) : shiftBias k n < 3 ^ k := by
  induction k with
  | zero => simp [shiftBias]
  | succ k ih =>
    have hpow : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) _
    rw [shiftBias, pow_succ]
    split <;> omega

theorem shifted_iterate (k n : Nat) :
    2 ^ k * ((step^[k]) n + 1) = 3 ^ stepOddCount k n * (n + 1) + shiftBias k n := by
  induction k with
  | zero => simp [stepOddCount, shiftBias]
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ, Nat.mul_assoc, shiftBias, stepOddCount]
    by_cases h : (step^[k]) n % 2 = 1
    · simp only [h, ite_true, pow_succ]
      rw [odd_shift _ h, show 2 ^ k * (3 * ((step^[k]) n + 1)) =
        3 * (2 ^ k * ((step^[k]) n + 1)) by ring, ih]
      ring
    · simp only [h, ite_false, Nat.add_zero]
      rw [even_shift _ (by omega), Nat.mul_add, ih]
      ring

/-- A right-open window can be followed until its power-of-two factor is consumed. -/
theorem prefix_lt (k n q : Nat) (h : n < 2 ^ k * q) :
    (step^[k]) n < 3 ^ stepOddCount k n * q := by
  induction k generalizing q with
  | zero => simpa [stepOddCount] using h
  | succ k ih =>
    have p := ih (2 * q) (by simpa [pow_succ, Nat.mul_assoc] using h)
    rw [show 3 ^ stepOddCount k n * (2 * q) = 2 * (3 ^ stepOddCount k n * q) by ring] at p
    rw [Function.iterate_succ_apply', stepOddCount]
    by_cases hodd : (step^[k]) n % 2 = 1
    · have hs := two_mul_step_odd _ hodd
      simp only [hodd, ite_true, pow_succ]
      rw [show 3 ^ stepOddCount k n * 3 * q = 3 * (3 ^ stepOddCount k n * q) by ring]
      omega
    · have hs := two_mul_step_even ((step^[k]) n) (by omega)
      simp only [hodd, ite_false, Nat.add_zero]
      omega

/-- The upper edge of a dyadic window follows the all-odd branch. -/
theorem all_odd_shift (k n q : Nat) (h : n + 1 = 2 ^ k * q) :
    (step^[k]) n + 1 = 3 ^ k * q := by
  induction k generalizing q with
  | zero => simpa using h
  | succ k ih =>
    have p := ih (2 * q) (by simpa [pow_succ, Nat.mul_assoc] using h)
    rw [show 3 ^ k * (2 * q) = 2 * (3 ^ k * q) by ring] at p
    have ho : (step^[k]) n % 2 = 1 := by omega
    have hs := odd_shift _ ho
    rw [Function.iterate_succ_apply', pow_succ]
    rw [p] at hs
    rw [show 3 ^ k * 3 * q = 3 * (3 ^ k * q) by ring]
    omega

theorem oddCount_add (i j n : Nat) :
    stepOddCount (i + j) n = stepOddCount i n + stepOddCount j ((step^[i]) n) := by
  induction j with
  | zero => simp [stepOddCount]
  | succ j ih =>
    rw [Nat.add_succ, stepOddCount, stepOddCount, ih]
    rw [show i + j = j + i by omega, Function.iterate_add_apply]
    omega

/-- No smaller seed can meet a prescribed pure-odd prefix with this pair of clocks
when the source is sufficiently large and carries the complementary factor of 3. -/
theorem no_meet_of_divisibility {a b n m : Nat} (small : m < n)
    (dyadic : 2 ^ a ∣ n + 1) (triadic : 3 ^ b ∣ n) (large : 3 ^ b ≤ n) :
    (step^[a]) n ≠ (step^[b]) m := by
  obtain ⟨q, hq⟩ := dyadic
  intro meet
  have out : (step^[b]) m + 1 = 3 ^ a * q := by
    rw [← meet]
    exact all_odd_shift a n q hq
  by_cases hba : b < a
  · let k := a - b
    have hab : a = b + k := by dsimp [k]; omega
    have kp : 0 < k := by dsimp [k]; omega
    have qp : 0 < q := by
      by_contra! hn
      have hz : q = 0 := by omega
      rw [hz, Nat.mul_zero] at hq
      omega
    have hstart : m < 2 ^ b * (2 ^ k * q) := by
      rw [hab, pow_add, Nat.mul_assoc] at hq
      omega
    have hwin := prefix_lt b m (2 ^ k * q) hstart
    have hg : 3 ^ stepOddCount b m ≤ 3 ^ b :=
      Nat.pow_le_pow_right (by decide) (stepOddCount_le b m)
    have hh : 2 ^ k < 3 ^ k := Nat.pow_lt_pow_left (by decide) (by omega)
    have hle := Nat.mul_le_mul_right (2 ^ k * q) hg
    have hlt := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hh qp)
      (show 0 < 3 ^ b by positivity)
    have hx : 3 ^ b * (3 ^ k * q) = 3 ^ a * q := by rw [hab, pow_add, Nat.mul_assoc]
    omega
  · let k := b - a
    have hb : b = a + k := by dsimp [k]; omega
    let o := stepOddCount b m
    let G := 3 ^ o
    let Q := 2 ^ k * 3 ^ a
    have hG : 0 < G := by dsimp [G]; positivity
    obtain ⟨u, hu⟩ : G ∣ n :=
      dvd_trans (Nat.pow_dvd_pow 3 (stepOddCount_le b m)) triadic
    let s := 3 ^ a * u
    let D := 2 ^ k * s
    have dprod : G * D = Q * n := by rw [hu]; dsimp [D, s, Q]; ring
    have full : G * (m + 1) + shiftBias b m = Q * (n + 1) := by
      calc
        _ = 2 ^ b * ((step^[b]) m + 1) := (shifted_iterate b m).symm
        _ = _ := by rw [out, hq, hb, pow_add]; dsimp [Q]; ring
    have bd := shiftBias_lt b m
    have smaller : m < D := by
      by_cases hlt : G < Q
      · have hprod := Nat.mul_le_mul_right n (show G + 1 ≤ Q by omega)
        have hm := Nat.mul_le_mul_left G (show m + 1 ≤ n by omega)
        rw [Nat.mul_add Q n 1, Nat.mul_one] at full
        simp only [Nat.add_mul, Nat.one_mul] at hprod
        omega
      · by_cases heq : G = Q
        · rw [← heq] at dprod
          have hh := Nat.eq_of_mul_eq_mul_left hG dprod
          omega
        · by_contra hn
          have ht := Nat.mul_le_mul_left G (show D + 1 ≤ m + 1 by omega)
          simp only [Nat.mul_add, Nat.mul_one, dprod] at ht full
          omega
    let v := (step^[k]) m
    have tailOut : (step^[a]) v + 1 = 3 ^ a * q := by
      rwa [hb, Function.iterate_add_apply] at out
    have cnt : stepOddCount k m + stepOddCount a v = o := by
      have hh := oddCount_add k a m
      rw [show k + a = b by omega] at hh
      exact hh.symm
    have reached : v < 3 ^ stepOddCount k m * s := prefix_lt k m s smaller
    have bound := Nat.mul_le_mul_left (3 ^ stepOddCount a v)
      (show v + 1 ≤ 3 ^ stepOddCount k m * s by omega)
    have gain : 3 ^ stepOddCount a v * (3 ^ stepOddCount k m * s) = 3 ^ a * n := by
      rw [← Nat.mul_assoc, mul_comm (3 ^ stepOddCount a v), ← pow_add, cnt]
      change G * s = _
      rw [hu]
      dsimp [s]
      ring
    rw [gain] at bound
    have tailAff := shifted_iterate a v
    have limit : 2 ^ a * (3 ^ a * q) = 3 ^ a * n + 3 ^ a := by
      rw [show 3 ^ a * n + 3 ^ a = 3 ^ a * (n + 1) by ring, hq]
      ring
    rw [tailOut, limit] at tailAff
    have tailBias := shiftBias_lt a v
    omega

/-- Fixed uniform budgets for the two (possibly unequal) shortcut clocks
cannot cover all seeds, even with arbitrary smaller starting points. -/
theorem no_uniform_shortcut_clocks (A B : Nat) :
    ∃ n > 1, n % 2 = 1 ∧
      ∀ a ≤ A, ∀ b ≤ B, ∀ m < n, (step^[a]) n ≠ (step^[b]) m := by
  have coprime : (2 ^ (A + 1)).Coprime (3 ^ B) :=
    ((show Nat.Coprime 2 3 by decide).pow_left (A + 1)).pow_right B
  let r := Nat.chineseRemainder coprime (2 ^ (A + 1) - 1) 0
  let W := 2 ^ (A + 1) * 3 ^ B * 2
  let n := r.val + W
  have pos2 : 0 < (2 : Nat) ^ (A + 1) := by positivity
  have pos3 : 0 < (3 : Nat) ^ B := by positivity
  have Wtwo : 2 ≤ W := by
    have hp := Nat.mul_pos pos2 pos3
    dsimp [W]
    omega
  have Wthree : 3 ^ B ≤ W := by
    have h := Nat.mul_le_mul (show (1 : Nat) ≤ 2 ^ (A + 1) by omega)
      (show 3 ^ B ≤ 3 ^ B * 2 by omega)
    simpa [W, Nat.mul_assoc] using h
  have dw2 : 2 ^ (A + 1) ∣ W := ⟨3 ^ B * 2, by dsimp [W]; ring⟩
  have dw3 : 3 ^ B ∣ W := ⟨2 ^ (A + 1) * 2, by dsimp [W]; ring⟩
  have mod2 := (r.property.1.add (Nat.modEq_zero_iff_dvd.mpr dw2)).add_right 1
  have mod3 := r.property.2.add (Nat.modEq_zero_iff_dvd.mpr dw3)
  have hD : 2 ^ (A + 1) ∣ n + 1 := by
    have right : 2 ^ (A + 1) - 1 + 0 + 1 = 2 ^ (A + 1) := by omega
    have zero : 2 ^ (A + 1) - 1 + 0 + 1 ≡ 0 [MOD 2 ^ (A + 1)] := by
      rw [right]
      simp [Nat.ModEq]
    exact Nat.modEq_zero_iff_dvd.mp (mod2.trans zero)
  have hT : 3 ^ B ∣ n := Nat.modEq_zero_iff_dvd.mp (by simpa [n] using mod3)
  have evenSucc : (2 : Nat) ∣ n + 1 := dvd_trans
    (Nat.pow_dvd_pow 2 (show 1 ≤ A + 1 by omega)) hD
  have odd : n % 2 = 1 := by
    have h := Nat.dvd_iff_mod_eq_zero.mp evenSucc
    omega
  refine ⟨n, by dsimp [n]; omega, odd, ?_⟩
  intro a ha b hb m hm
  exact no_meet_of_divisibility hm
    (dvd_trans (Nat.pow_dvd_pow 2 (show a ≤ A + 1 by omega)) hD)
    (dvd_trans (Nat.pow_dvd_pow 3 hb) hT)
    (le_trans (Nat.pow_le_pow_right (by decide) hb) (by dsimp [n]; omega))

open CollatzIterate

/-- A standard prefix stops either at a shortcut boundary or one step into an
odd-then-even block. In the second case its current value is even. -/
private theorem standard_prefix (t n : Nat) :
    (∃ k ≤ t, citer t n = (step^[k]) n) ∨
      ∃ k < t, (step^[k]) n % 2 = 1 ∧ citer t n = collatz ((step^[k]) n) := by
  induction t with
  | zero => exact Or.inl ⟨0, le_rfl, rfl⟩
  | succ t ih =>
    rcases ih with ⟨k, ht, hk⟩ | ⟨k, ht, odd, hk⟩
    · by_cases odd : (step^[k]) n % 2 = 1
      · exact Or.inr ⟨k, by omega, odd, by rw [citer, hk]⟩
      · refine Or.inl ⟨k + 1, by omega, ?_⟩
        rw [citer, hk, Function.iterate_succ_apply', step, ite_eq_right odd]
        rfl
    · refine Or.inl ⟨k + 1, by omega, ?_⟩
      rw [citer, hk, Function.iterate_succ_apply', step, ite_eq_left odd]
      rfl

private theorem odd_endpoint_boundary {t n : Nat} (h : citer t n % 2 ≠ 0) :
    ∃ i ≤ t, citer t n = (step^[i]) n := by
  rcases standard_prefix t n with atBoundary | ⟨k, _, odd, ht⟩
  · exact atBoundary
  · rw [ht, collatz_odd odd] at h
    omega

private theorem advance_even_endpoint {t n : Nat} (h : citer t n % 2 = 0) :
    ∃ i ≤ t + 1, citer (t + 1) n = (step^[i]) n := by
  rcases standard_prefix t n with ⟨k, ht, hk⟩ | ⟨k, ht, odd, hk⟩
  · have notOdd : (step^[k]) n % 2 ≠ 1 := by rw [hk] at h; omega
    refine ⟨k + 1, by omega, ?_⟩
    rw [citer, hk, Function.iterate_succ_apply', step, ite_eq_right notOdd]
    rfl
  · refine ⟨k + 1, by omega, ?_⟩
    rw [citer, hk, Function.iterate_succ_apply', step, ite_eq_left odd]
    rfl

/-- Converting a meeting to shortcut clocks costs at most one extra step on each
side: if the common value is even, advance both clocks once. -/
theorem standard_meeting_to_shortcut {a b n m : Nat} (h : citer a n = citer b m) :
    ∃ i ≤ a + 1, ∃ j ≤ b + 1, (step^[i]) n = (step^[j]) m := by
  by_cases even : citer a n % 2 = 0
  · obtain ⟨i, hi, left⟩ := advance_even_endpoint even
    obtain ⟨j, hj, right⟩ := advance_even_endpoint (h ▸ even)
    exact ⟨i, hi, j, hj, by rw [← left, ← right, citer, citer, h]⟩
  · obtain ⟨i, hi, left⟩ := odd_endpoint_boundary even
    obtain ⟨j, hj, right⟩ := odd_endpoint_boundary (h ▸ even)
    exact ⟨i, by omega, j, by omega, left.symm.trans (h.trans right)⟩

/-- Neither direct descent nor exact coalescence with any smaller seed has
uniformly bounded clocks. This is a restriction on the proof method, not an
example of an orbit that never reaches 1. -/
theorem no_uniform_standard_clocks (A B : Nat) :
    ∃ n > 1, n % 2 = 1 ∧
      ∀ a ≤ A, ∀ b ≤ B, ∀ m < n, citer a n ≠ citer b m := by
  obtain ⟨n, hn, odd, noMeeting⟩ := no_uniform_shortcut_clocks (A + 1) (B + 1)
  refine ⟨n, hn, odd, ?_⟩
  intro a ha b hb m hm h
  obtain ⟨i, hi, j, hj, meet⟩ := standard_meeting_to_shortcut h
  exact noMeeting i (by omega) j (by omega) m hm meet

end ShortcutClockBarrier

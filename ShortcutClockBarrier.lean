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
when the source carries the factor of 3 dictated by the competing odd-count. -/
theorem no_meet_of_odd_count_divisibility {a b n m : Nat} (small : m < n)
    (dyadic : 2 ^ a ∣ n + 1) (triadic : 3 ^ stepOddCount b m ∣ n) :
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
    obtain ⟨u, hu⟩ : G ∣ n := triadic
    let s := 3 ^ a * u
    let D := 2 ^ k * s
    have dprod : G * D = Q * n := by rw [hu]; dsimp [D, s, Q]; ring
    have full : G * (m + 1) + shiftBias b m = Q * (n + 1) := by
      calc
        _ = 2 ^ b * ((step^[b]) m + 1) := (shifted_iterate b m).symm
        _ = _ := by rw [out, hq, hb, pow_add]; dsimp [Q]; ring
    have smaller : m < D := by
      by_cases hle : G ≤ Q
      · have hprod := Nat.mul_le_mul_right n hle
        rw [← dprod] at hprod
        exact small.trans_le (Nat.le_of_mul_le_mul_left hprod hG)
      · by_contra! hn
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

/-- The coarser shortcut-clock bound remains available to callers. -/
theorem no_meet_of_divisibility {a b n m : Nat} (small : m < n)
    (dyadic : 2 ^ a ∣ n + 1) (triadic : 3 ^ b ∣ n) (_large : 3 ^ b ≤ n) :
    (step^[a]) n ≠ (step^[b]) m :=
  no_meet_of_odd_count_divisibility small dyadic
    (dvd_trans (Nat.pow_dvd_pow 3 (stepOddCount_le b m)) triadic)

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

/-- A standard prefix stops at a shortcut boundary, or one standard
step into an odd-then-even block. The clock includes every odd surcharge. -/
private theorem standard_prefix (t n : Nat) :
    (∃ k, t = k + stepOddCount k n ∧ citer t n = (step^[k]) n) ∨
      ∃ k, t = k + stepOddCount k n + 1 ∧
        (step^[k]) n % 2 = 1 ∧ citer t n = collatz ((step^[k]) n) := by
  induction t with
  | zero => exact Or.inl ⟨0, rfl, rfl⟩
  | succ t ih =>
    rcases ih with ⟨k, ht, hk⟩ | ⟨k, ht, odd, hk⟩
    · by_cases odd : (step^[k]) n % 2 = 1
      · exact Or.inr ⟨k, by omega, odd, by rw [citer, hk]⟩
      · refine Or.inl ⟨k + 1, ?_, ?_⟩
        · rw [stepOddCount, ite_eq_right odd]
          omega
        · rw [citer, hk, Function.iterate_succ_apply', step, ite_eq_right odd]
          rfl
    · refine Or.inl ⟨k + 1, ?_, ?_⟩
      · rw [stepOddCount, ite_eq_left odd]
        omega
      · rw [citer, hk, Function.iterate_succ_apply', step, ite_eq_left odd]
        rfl

private theorem odd_endpoint_boundary {t n : Nat} (h : citer t n % 2 ≠ 0) :
    ∃ i, t = i + stepOddCount i n ∧ citer t n = (step^[i]) n := by
  rcases standard_prefix t n with atBoundary | ⟨k, _, odd, ht⟩
  · exact atBoundary
  · rw [ht, collatz_odd odd] at h
    omega

private theorem advance_even_endpoint {t n : Nat} (h : citer t n % 2 = 0) :
    ∃ i, t + 1 = i + stepOddCount i n ∧ citer (t + 1) n = (step^[i]) n := by
  rcases standard_prefix t n with ⟨k, ht, hk⟩ | ⟨k, ht, odd, hk⟩
  · have notOdd : (step^[k]) n % 2 ≠ 1 := by rw [hk] at h; omega
    refine ⟨k + 1, ?_, ?_⟩
    · rw [stepOddCount, ite_eq_right notOdd]
      omega
    · rw [citer, hk, Function.iterate_succ_apply', step, ite_eq_right notOdd]
      rfl
  · refine ⟨k + 1, ?_, ?_⟩
    · rw [stepOddCount, ite_eq_left odd]
      omega
    · rw [citer, hk, Function.iterate_succ_apply', step, ite_eq_left odd]
      rfl

/-- Conversion to shortcut clocks with their exact odd surcharges. -/
theorem standard_meeting_with_costs {a b n m : Nat} (h : citer a n = citer b m) :
    ∃ i j, i + stepOddCount i n ≤ a + 1 ∧ j + stepOddCount j m ≤ b + 1 ∧
      (step^[i]) n = (step^[j]) m := by
  by_cases even : citer a n % 2 = 0
  · obtain ⟨i, hi, left⟩ := advance_even_endpoint even
    obtain ⟨j, hj, right⟩ := advance_even_endpoint (h ▸ even)
    exact ⟨i, j, by omega, by omega, by rw [← left, ← right, citer, citer, h]⟩
  · obtain ⟨i, hi, left⟩ := odd_endpoint_boundary even
    obtain ⟨j, hj, right⟩ := odd_endpoint_boundary (h ▸ even)
    exact ⟨i, j, by omega, by omega, left.symm.trans (h.trans right)⟩

/-- Converting a meeting to shortcut clocks costs at most one extra step on each
side: if the common value is even, advance both clocks once. -/
theorem standard_meeting_to_shortcut {a b n m : Nat} (h : citer a n = citer b m) :
    ∃ i ≤ a + 1, ∃ j ≤ b + 1, (step^[i]) n = (step^[j]) m := by
  obtain ⟨i, j, hi, hj, meets⟩ := standard_meeting_with_costs h
  exact ⟨i, by omega, j, by omega, meets⟩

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

private theorem oddCount_mono (n : Nat) {i j : Nat} (h : i ≤ j) :
    stepOddCount i n ≤ stepOddCount j n := by
  rw [show j = i + (j - i) by omega, oddCount_add]
  omega

private theorem oddCount_all_odd (k n : Nat) (hd : 2 ^ k ∣ n + 1) :
    stepOddCount k n = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have der : 2 ^ k ∣ n + 1 := dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hd
    obtain ⟨q, hq⟩ := hd
    have fixed := all_odd_shift k n (2 * q)
      (by simpa [pow_succ, Nat.mul_assoc] using hq)
    have parity : (step^[k]) n % 2 = 1 := by
      rw [show 3 ^ k * (2 * q) = 2 * (3 ^ k * q) by ring] at fixed
      omega
    rw [stepOddCount, ite_eq_left parity, ih der]

/-- Each odd shortcut costs two standard steps. Counting actual odd steps
on the competing path is enough; its total shortcut length is not needed. -/
theorem standard_no_meet_of_half_clocks {A B n m : Nat} (small : m < n)
    (dyadic : 2 ^ ((A + 1) / 2 + 1) ∣ n + 1) (triadic : 3 ^ ((B + 1) / 2) ∣ n)
    {a b : Nat} (ha : a ≤ A) (hb : b ≤ B) : citer a n ≠ citer b m := by
  intro meet
  obtain ⟨i, j, hi, hj, equal⟩ := standard_meeting_with_costs meet
  let L := (A + 1) / 2 + 1
  have ilt : i < L := by
    by_contra! h
    have hl := oddCount_mono n h
    rw [oddCount_all_odd L n dyadic] at hl
    dsimp [L] at *
    omega
  have jbound : stepOddCount j m ≤ (B + 1) / 2 := by
    have := stepOddCount_le j m
    omega
  exact no_meet_of_odd_count_divisibility small
    (dvd_trans (Nat.pow_dvd_pow 2 ilt.le) dyadic)
    (dvd_trans (Nat.pow_dvd_pow 3 jbound) triadic) equal

/-- The full arithmetic progression of obstructions, in the tighter clock
units. Its least representative is smaller than the modulus itself. -/
theorem standard_clock_barrier_progression (A B : Nat) :
    let M := 2 ^ ((A + 1) / 2 + 1) * 3 ^ ((B + 1) / 2)
    ∃ r < M, ∀ q, (r + M * q) % 2 = 1 ∧
      ∀ a ≤ A, ∀ b ≤ B, ∀ m < r + M * q, citer a (r + M * q) ≠ citer b m := by
  let U := (A + 1) / 2 + 1
  let V := (B + 1) / 2
  let D := 2 ^ U
  let E := 3 ^ V
  have dp : 0 < D := by dsimp [D]; positivity
  have ep : 0 < E := by dsimp [E]; positivity
  have co : D.Coprime E := ((show Nat.Coprime 2 3 by decide).pow_left U).pow_right V
  let r := Nat.chineseRemainder co (D - 1) 0
  change ∃ r < D * E, _
  refine ⟨r.val, Nat.chineseRemainder_lt_mul co _ _ dp.ne' ep.ne', ?_⟩
  intro q
  let n := r.val + D * E * q
  have dwD : D ∣ D * E * q := ⟨E * q, by ring⟩
  have dwE : E ∣ D * E * q := ⟨D * q, by ring⟩
  have modD := (r.property.1.add (Nat.modEq_zero_iff_dvd.mpr dwD)).add_right 1
  have modE := r.property.2.add (Nat.modEq_zero_iff_dvd.mpr dwE)
  have hD : D ∣ n + 1 := by
    have e : D - 1 + 0 + 1 = D := by omega
    exact Nat.modEq_zero_iff_dvd.mp (modD.trans (by rw [e]; simp [Nat.ModEq]))
  have hE : E ∣ n := Nat.modEq_zero_iff_dvd.mp (by simpa [n] using modE)
  have heven : 2 ∣ n + 1 :=
    dvd_trans (Nat.pow_dvd_pow 2 (show 1 ≤ U by dsimp [U]; omega)) hD
  have hodd : n % 2 = 1 := by
    have := Nat.dvd_iff_mod_eq_zero.mp heven
    omega
  exact ⟨hodd, fun _ ha _ hb _ hm => standard_no_meet_of_half_clocks hm hD hE ha hb⟩

/-- A short witness: below twice the explicit modulus there is already
an odd exceptional seed greater than one. -/
theorem standard_clock_barrier_bounded_witness (A B : Nat) :
    ∃ n > 1, n < 2 * (2 ^ ((A + 1) / 2 + 1) * 3 ^ ((B + 1) / 2)) ∧ n % 2 = 1 ∧
      ∀ a ≤ A, ∀ b ≤ B, ∀ m < n, citer a n ≠ citer b m := by
  let M := 2 ^ ((A + 1) / 2 + 1) * 3 ^ ((B + 1) / 2)
  obtain ⟨r, hr, rule⟩ := standard_clock_barrier_progression A B
  have hM : 2 ≤ M := by
    dsimp [M]
    have left : 2 ≤ (2 : Nat) ^ ((A + 1) / 2 + 1) := by
      rw [pow_succ]
      have h : 0 < (2 : Nat) ^ ((A + 1) / 2) := by positivity
      omega
    have right : 0 < (3 : Nat) ^ ((B + 1) / 2) := by positivity
    exact left.trans (Nat.le_mul_of_pos_right _ right)
  have qr := rule 1
  rw [Nat.mul_one] at qr
  exact ⟨r + M, by omega, by omega, qr⟩

/-- No smaller seed can meet a prescribed pure-odd prefix with this pair of clocks
when the source carries the factor of 3 dictated by the competing odd-count. -/
theorem no_meet_of_shift_divisibility {a b n m : Nat} (small : m < n)
    (dyadic : 2 ^ a ∣ n + 1) (triadic : 3 ^ stepOddCount b m ∣ 3 ^ a * n) :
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
    obtain ⟨s, hs⟩ : G ∣ 3 ^ a * n := triadic
    let D := 2 ^ k * s
    have dprod : G * D = Q * n := by
      calc
        G * D = 2 ^ k * (G * s) := by dsimp [D]; ring
        _ = Q * n := by rw [← hs]; dsimp [Q]; ring
    have full : G * (m + 1) + shiftBias b m = Q * (n + 1) := by
      calc
        _ = 2 ^ b * ((step^[b]) m + 1) := (shifted_iterate b m).symm
        _ = _ := by rw [out, hq, hb, pow_add]; dsimp [Q]; ring
    have smaller : m < D := by
      by_cases hle : G ≤ Q
      · have hprod := Nat.mul_le_mul_right n hle
        rw [← dprod] at hprod
        exact small.trans_le (Nat.le_of_mul_le_mul_left hprod hG)
      · by_contra! hn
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
      exact hs.symm
    rw [gain] at bound
    have tailAff := shifted_iterate a v
    have limit : 2 ^ a * (3 ^ a * q) = 3 ^ a * n + 3 ^ a := by
      rw [show 3 ^ a * n + 3 ^ a = 3 ^ a * (n + 1) by ring, hq]
      ring
    rw [tailOut, limit] at tailAff
    have tailBias := shiftBias_lt a v
    omega

theorem odd_count_gap_of_smaller_meeting {a b n m v : Nat} (small : m < n)
    (dyadic : 2 ^ a ∣ n + 1) (triadic : 3 ^ v ∣ n)
    (meet : (step^[a]) n = (step^[b]) m) : a + v < stepOddCount b m := by
  by_contra! bound
  apply (no_meet_of_shift_divisibility small dyadic ?_) meet
  apply dvd_trans (Nat.pow_dvd_pow 3 bound)
  rw [pow_add]
  exact Nat.mul_dvd_mul_left _ triadic
def OddRun (k n : Nat) : Prop := ∀ i < k, (step^[i]) n % 2 = 1


def EvenRun (k n : Nat) : Prop := ∀ i < k, (step^[i]) n % 2 = 0

private theorem odd_run_scale (k n : Nat) (h : OddRun k n) :
    2 ^ k * ((step^[k]) n + 1) = 3 ^ k * (n + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp := h k (by omega)
    have prev := ih (fun i hi => h i (by omega))
    have std := two_mul_step_odd _ hp
    have shifted : 2 * (step ((step^[k]) n) + 1) = 3 * ((step^[k]) n + 1) := by omega
    rw [Function.iterate_succ_apply', pow_succ, Nat.mul_assoc, shifted]
    calc
      _ = 3 * (2 ^ k * ((step^[k]) n + 1)) := by ring
      _ = _ := by rw [prev, pow_succ]; ring

private theorem even_run_scale (k n : Nat) (h : EvenRun k n) :
    2 ^ k * (step^[k]) n = n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := ih (fun i hi => h i (by omega))
    rw [Function.iterate_succ_apply', pow_succ, Nat.mul_assoc, two_mul_step_even _ (h k (by omega))]
    exact prev

private theorem two_power_mod_three (k : Nat) :
    (2 : Nat) ^ k % 3 = if k % 2 = 0 then 1 else 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod (2 ^ k) 2 3, ih]
    by_cases hk : k % 2 = 0
    · have hn : (k + 1) % 2 ≠ 0 := by omega
      simp [hk, hn]
    · have he : (k + 1) % 2 = 0 := by omega
      simp [hk, he]

private theorem scaled_odd_tail_order {a e u v z : Nat}
    (left : 2 ^ a * z = 3 ^ a * u) (right : 2 ^ e * z = 3 ^ e * v)
    (unit : u % 3 ≠ 0) : e ≤ a := by
  by_contra! h
  let k := e - a
  have form : e = a + k := by dsimp [k]; omega
  have kp : 0 < k := by dsimp [k]; omega
  have coeff : (3 : Nat) ^ a * (2 ^ k * u) = 3 ^ a * (3 ^ k * v) := by
    rw [form, pow_add, pow_add] at right
    calc
      _ = 2 ^ k * (3 ^ a * u) := by ring
      _ = (2 ^ a * 2 ^ k) * z := by rw [← left]; ring
      _ = 3 ^ a * (3 ^ k * v) := by rw [right]; ring
  have h3 : 0 < (3 : Nat) ^ a := by positivity
  have reduced := Nat.eq_of_mul_eq_mul_left h3 coeff
  have div : 3 ∣ 2 ^ k * u := by
    rw [reduced]
    exact dvd_mul_of_dvd_left (by simpa using Nat.pow_dvd_pow 3 (show 1 ≤ k by omega)) _
  have remainder := Nat.dvd_iff_mod_eq_zero.mp div
  rw [Nat.mul_mod, two_power_mod_three] at remainder
  split at remainder <;> omega

/-- If a pure-odd prefix starts at a multiple of 3, it cannot meet the
end of a run of odd shortcut steps immediately after an odd-length block
of even steps entered from a previous odd step. The trailing odd run
after an even block in this situation is strictly shorter than the source. -/
theorem trailing_even_block_of_pure_odd_meeting {a s e n x : Nat}
    (hd : 2 ^ a ∣ n + 1) (h3 : n % 3 = 0) (hx : x % 3 = 2)
    (evenBlock : EvenRun s x) (oddTail : OddRun e ((step^[s]) x))
    (meet : (step^[a]) n = (step^[e]) ((step^[s]) x)) :
    s % 2 = 0 ∧ e < a := by
  let v := (step^[s]) x
  let z := (step^[a]) n + 1
  have left : 2 ^ a * z = 3 ^ a * (n + 1) := by
    obtain ⟨q, qeq⟩ := hd
    have target := all_odd_shift a n q qeq
    dsimp [z]
    rw [target, qeq]
    ring
  have right : 2 ^ e * z = 3 ^ e * (v + 1) := by
    dsimp [z, v]
    rw [meet]
    exact odd_run_scale e _ oddTail
  have vv := even_run_scale s x evenBlock
  change 2 ^ s * v = x at vv
  have productMod := congrArg (· % 3) vv
  rw [Nat.mul_mod, two_power_mod_three, hx] at productMod
  have unit : (n + 1) % 3 ≠ 0 := by omega
  have le := scaled_odd_tail_order left right unit
  have even : s % 2 = 0 := by
    by_contra! h
    rw [ite_eq_right h] at productMod
    have hv : v % 3 = 1 := by omega
    have vu : (v + 1) % 3 ≠ 0 := by omega
    have ae := le_antisymm (scaled_odd_tail_order right left vu) le
    rw [← ae, left] at right
    have eq := Nat.eq_of_mul_eq_mul_left (show 0 < (3 : Nat) ^ a by positivity) right
    omega
  rw [ite_eq_left even] at productMod
  have hv : v % 3 = 2 := by omega
  refine ⟨even, lt_of_le_of_ne le ?_⟩
  intro eqa
  subst e
  rw [left] at right
  have eq := Nat.eq_of_mul_eq_mul_left (show 0 < (3 : Nat) ^ a by positivity) right
  omega

private theorem last_index {P : Nat → Prop} [DecidablePred P] {b : Nat}
    (h : ∃ i < b, P i) :
    ∃ k < b, P k ∧ ∀ j, k < j → j < b → ¬ P j := by
  induction b with
  | zero => obtain ⟨i, impossible, _⟩ := h; omega
  | succ b ih =>
    by_cases hb : P b
    · exact ⟨b, by omega, hb, fun j hj hj' => by omega⟩
    · obtain ⟨i, ib, hi⟩ := h
      have small : i < b := by
        by_contra! ht
        have eq : i = b := by omega
        exact hb (eq ▸ hi)
      obtain ⟨k, kb, hk, last⟩ := ih ⟨i, small, hi⟩
      refine ⟨k, by omega, hk, ?_⟩
      intro j kj jb
      by_cases jlt : j < b
      · exact last j kj jlt
      · have eq : j = b := by omega
        exact eq.symm ▸ hb

private theorem shift_iter (n l k : Nat) :
    (step^[k]) ((step^[l]) n) = (step^[l + k]) n := by
  rw [Nat.add_comm l k, Function.iterate_add_apply]

private theorem all_even_odd_count_zero {l m : Nat} (h : EvenRun l m) : stepOddCount l m = 0 := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have he : (step^[l]) m % 2 ≠ 1 := by have := h l (by omega); omega
    rw [stepOddCount, ite_eq_right he]
    simpa only [Nat.add_zero] using ih (fun i hi => h i (by omega))

private theorem scaled_of_dyadic {a n : Nat} (h : 2 ^ a ∣ n + 1) :
    2 ^ a * ((step^[a]) n + 1) = 3 ^ a * (n + 1) := by
  obtain ⟨q, hq⟩ := h
  rw [all_odd_shift a n q hq, hq]
  ring

/-- If a pure-odd shortcut prefix from a multiple of 3 meets a smaller start,
the competing path has a last nonempty even block. That block follows a real
odd step, has even length, and precedes fewer odd steps than the source clock. -/
theorem smaller_meeting_has_even_terminal_block {a b n m : Nat}
    (small : m < n) (dyadic : 2 ^ a ∣ n + 1) (triadic : n % 3 = 0)
    (meet : (step^[a]) n = (step^[b]) m) :
    ∃ l s e, 0 < l ∧ 0 < s ∧ s % 2 = 0 ∧ e < a ∧ b = l + s + e ∧
      (step^[l - 1]) m % 2 = 1 ∧ EvenRun s ((step^[l]) m) ∧
        OddRun e ((step^[l + s]) m) := by
  have gap := odd_count_gap_of_smaller_meeting (v := 0) small dyadic (by simp) meet
  have unit : (n + 1) % 3 ≠ 0 := by omega
  have left := scaled_of_dyadic dyadic
  have someEven : ∃ i < b, (step^[i]) m % 2 = 0 := by
    by_contra! hall
    have odd : OddRun b m := fun i hi => by have := hall i hi; omega
    have right := odd_run_scale b m odd
    rw [← meet] at right
    have le := scaled_odd_tail_order left right unit
    have := stepOddCount_le b m
    omega
  obtain ⟨k, kb, ke, lastEven⟩ := last_index someEven
  let e := b - (k + 1)
  let z := (step^[k + 1]) m
  have beq : b = (k + 1) + e := by dsimp [e]; omega
  have oddTail : OddRun e z := by
    intro i ie
    rw [shift_iter]
    have ni := lastEven (k + 1 + i) (by omega) (by omega)
    omega
  have meet' : (step^[a]) n = (step^[e]) z := by
    rw [shift_iter, ← beq, meet]
  have right := odd_run_scale e z oddTail
  rw [← meet'] at right
  have ela := scaled_odd_tail_order left right unit
  have prevOdd : ∃ j < k + 1, (step^[j]) m % 2 = 1 := by
    by_contra! no
    have all : EvenRun (k + 1) m := fun i hi => by have := no i hi; omega
    have ac := all_even_odd_count_zero all
    have total := oddCount_add (k + 1) e m
    have te := stepOddCount_le e z
    rw [← beq, ac, Nat.zero_add] at total
    change stepOddCount b m = stepOddCount e z at total
    omega
  obtain ⟨j, jk, jo, lastOdd⟩ := last_index prevOdd
  have jne : j ≠ k := by
    intro eq
    subst j
    have oddState := jo
    have evenState := ke
    omega
  have jlt : j < k := by omega
  let l := j + 1
  let s := k + 1 - l
  let x := (step^[l]) m
  have leq : l + s = k + 1 := by dsimp [s, l]; omega
  have xpos : x % 3 = 2 := by
    change (step^[j + 1]) m % 3 = 2
    rw [Function.iterate_succ_apply']
    have oddStep := two_mul_step_odd _ jo
    omega
  have evenBlock : EvenRun s x := by
    intro i hi
    dsimp [x]
    rw [shift_iter]
    have ni := lastOdd (l + i) (by dsimp [l]; omega) (by omega)
    omega
  have zcut : (step^[s]) x = z := by rw [shift_iter, leq]
  have ef := trailing_even_block_of_pure_odd_meeting dyadic triadic xpos evenBlock
    (zcut.symm ▸ oddTail) (zcut.symm ▸ meet')
  exact ⟨l, s, e, by dsimp [l]; omega, by dsimp [s, l]; omega, ef.1, ef.2,
    by omega, by dsimp [l]; simpa, evenBlock, by simpa only [leq] using oddTail⟩

#print axioms smaller_meeting_has_even_terminal_block

/-- Every state strictly before the end of the dyadic window is odd. -/
theorem oddRun_of_dyadic {a n : Nat} (dyadic : 2 ^ a ∣ n + 1) : OddRun a n := by
  intro i hi
  have hd : 2 ^ (i + 1) ∣ n + 1 :=
    dvd_trans (Nat.pow_dvd_pow 2 (by omega)) dyadic
  obtain ⟨q, hq⟩ := hd
  have hh : n + 1 = 2 ^ i * (2 * q) := by rw [hq, pow_succ]; ring
  have hy := all_odd_shift i n (2 * q) hh
  rw [show 3 ^ i * (2 * q) = 2 * (3 ^ i * q) by ring] at hy
  omega

/-- An odd-only suffix can be cancelled on its actual parity domain. -/
theorem oddRun_cancel {e u v : Nat} (hu : OddRun e u) (hv : OddRun e v)
    (meet : (step^[e]) u = (step^[e]) v) : u = v := by
  have h₁ := odd_run_scale e u hu
  have h₂ := odd_run_scale e v hv
  rw [meet, h₂] at h₁
  have eq := Nat.eq_of_mul_eq_mul_left (show 0 < (3 : Nat) ^ e by positivity) h₁
  omega

/-- As long as a shortcut prefix is odd, its next state strictly increases. -/
private theorem oddRun_mono {a n j k : Nat} (h : OddRun a n) (jk : j ≤ k) (ka : k ≤ a) :
    (step^[j]) n ≤ (step^[k]) n := by
  induction k with
  | zero =>
    have eq : j = 0 := by omega
    subst j
    exact le_rfl
  | succ k ih =>
    by_cases eq : j = k + 1
    · subst j; rfl
    have lo := ih (by omega) (by omega)
    have inc := two_mul_step_odd _ (h k (by omega))
    rw [Function.iterate_succ_apply']
    omega

/-- A smaller start meeting an all-odd prefix from a multiple of three must
enter it at a positive left clock from an even block on the right.
The common odd suffix can be cancelled exactly, and the first state of the
even block is at least four times the entry value. In particular the right
orbit must reach at least `6 * n + 2` before the claimed meeting. -/
theorem smaller_meeting_even_entry {a b n m : Nat}
    (small : m < n) (dyadic : 2 ^ a ∣ n + 1) (triadic : n % 3 = 0)
    (meet : (step^[a]) n = (step^[b]) m) :
    ∃ d l s, 0 < d ∧ d ≤ a ∧ 0 < l ∧ l < b ∧ 0 < s ∧ s % 2 = 0 ∧
      b = l + s + (a - d) ∧ (step^[d]) n = (step^[l+s]) m ∧
      (step^[l-1]) m % 2 = 1 ∧ (step^[l]) m = 2 ^ s * (step^[d]) n ∧
      6 * n + 2 ≤ (step^[l]) m := by
  obtain ⟨l, s, e, lp, sp, se, ea, be, prevOdd, hs, he⟩ :=
    smaller_meeting_has_even_terminal_block small dyadic triadic meet
  let d := a - e
  have da : d + e = a := by dsimp [d]; omega
  have dp : 0 < d := by dsimp [d]; omega
  have ho := oddRun_of_dyadic dyadic
  have ht : OddRun e ((step^[d]) n) := by
    intro i hi
    rw [shift_iter]
    exact ho (d + i) (by omega)
  have last : (step^[e]) ((step^[d]) n) = (step^[e]) ((step^[l+s]) m) := by
    rw [shift_iter, shift_iter, da, ← be, meet]
  have join := oddRun_cancel ht he last
  have block := even_run_scale s _ hs
  rw [shift_iter, ← join] at block
  have four : 4 ≤ (2 : Nat) ^ s := by
    have ss : 2 ≤ s := by omega
    exact Nat.pow_le_pow_right (show 0 < (2 : Nat) by decide) ss
  have peak := Nat.mul_le_mul_right ((step^[d]) n) four
  have rise := oddRun_mono ho (show 1 ≤ d by omega) (show d ≤ a by omega)
  have first : 2 * step n = 3 * n + 1 := by
    apply two_mul_step_odd
    simpa using ho 0 (by omega)
  have one : (step^[1]) n = step n := by simp
  rw [one] at rise
  refine ⟨d, l, s, dp, by omega, lp, by omega, sp, se, ?_, join, prevOdd, block.symm, ?_⟩
  · have : a - d = e := by omega
    omega
  · omega

#print axioms smaller_meeting_even_entry

/-- The exact standard clock of a shortcut state, including its odd surcharges. -/
theorem citer_at_shortcut (k n : Nat) :
    citer (k + stepOddCount k n) n = (step^[k]) n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', step, stepOddCount]
    split
    · rename_i odd
      have clock : k + 1 + (stepOddCount k n + 1) = (k + stepOddCount k n) + 2 := by omega
      rw [clock, citer, citer, ih]
      rfl
    · rename_i even
      have clock : k + 1 + (stepOddCount k n + 0) = (k + stepOddCount k n) + 1 := by omega
      rw [clock, citer, ih]
      rfl

/-- The odd transition entering the competing even block passes through an
intermediate standard state twice as large as the first shortcut even state. -/
theorem smaller_meeting_standard_spike {a b n m : Nat}
    (small : m < n) (dyadic : 2 ^ a ∣ n + 1) (triadic : n % 3 = 0)
    (meet : (step^[a]) n = (step^[b]) m) :
    ∃ t, t + 1 < b + stepOddCount b m ∧ citer t m % 2 = 1 ∧
      4 * n + 1 ≤ citer t m ∧ 12 * n + 4 ≤ citer (t + 1) m := by
  obtain ⟨_, l, _, _, _, lp, lb, _, _, _, _, ho, _, hsize⟩ :=
    smaller_meeting_even_entry small dyadic triadic meet
  let j := l - 1
  have leq : l = j + 1 := by dsimp [j]; omega
  have hj : j + 1 ≤ b := by omega
  have hod : (step^[j]) m % 2 = 1 := ho
  rw [leq, Function.iterate_succ_apply'] at hsize
  have hs := two_mul_step_odd _ hod
  have counts := oddCount_mono m hj
  rw [stepOddCount, ite_eq_left hod] at counts
  refine ⟨j + stepOddCount j m, by omega, ?_, ?_, ?_⟩
  · rw [citer_at_shortcut]
    exact hod
  · rw [citer_at_shortcut]
    omega
  · rw [citer, citer_at_shortcut, collatz_odd hod]
    omega

#print axioms smaller_meeting_standard_spike

/-- A target in residue 1 modulo three hit from below has an earlier odd
ancestor with a definite height: the last odd step is not immediately before
the target, so its intermediate standard successor is at least four times the target. -/
private theorem earlier_odd_of_smaller_mod_three_hit {j m u : Nat}
    (small : m < u) (unit : u % 3 = 1) (hit : (step^[j]) m = u) :
    ∃ i < j, (step^[i]) m % 2 = 1 ∧ 4 * u ≤ 3 * (step^[i]) m + 1 := by
  have existsOdd : ∃ i < j, (step^[i]) m % 2 = 1 := by
    by_contra! no
    have ev : EvenRun j m := fun i hi => by have := no i hi; omega
    have same := even_run_scale j m ev
    rw [hit] at same
    have hp : 1 ≤ (2 : Nat) ^ j := Nat.pow_pos (by decide)
    have lower := Nat.mul_le_mul_right u hp
    omega
  obtain ⟨i, ij, io, last⟩ := last_index existsOdd
  have right : i + 1 < j := by
    by_contra! notRight
    have eq : j = i + 1 := by omega
    rw [eq, Function.iterate_succ_apply'] at hit
    have h := two_mul_step_odd _ io
    rw [hit] at h
    omega
  let r := j - (i + 1)
  have jr : (i + 1) + r = j := by dsimp [r]; omega
  have ev : EvenRun r ((step^[i + 1]) m) := by
    intro k kr
    rw [shift_iter]
    have ne := last (i + 1 + k) (by omega) (by omega)
    omega
  have scaled := even_run_scale r _ ev
  rw [shift_iter, jr, hit, Function.iterate_succ_apply'] at scaled
  have power : 2 ≤ (2 : Nat) ^ r := by
    have hr : 1 ≤ r := by dsimp [r]; omega
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < (2 : Nat) by decide) hr
  have lower := Nat.mul_le_mul_right u power
  have eq := two_mul_step_odd _ io
  refine ⟨i, ij, io, ?_⟩
  omega

/-- Any smaller-start meeting of the indicated kind passes through an odd
state of height at least `(16*n)/3 + 1` before the meeting. -/
theorem smaller_meeting_odd_height {a b n m : Nat}
    (small : m < n) (dyadic : 2 ^ a ∣ n + 1) (triadic : n % 3 = 0)
    (meet : (step^[a]) n = (step^[b]) m) :
    ∃ t < b + stepOddCount b m, citer t m % 2 = 1 ∧
      16 * n + 3 ≤ 3 * citer t m := by
  obtain ⟨d, l, s, dp, da, lp, lb, sp, se, _, _, jo, block, _⟩ :=
    smaller_meeting_even_entry small dyadic triadic meet
  let j := l - 1
  have leq : l = j + 1 := by dsimp [j]; omega
  have hj : j < b := by omega
  have jodd : (step^[j]) m % 2 = 1 := jo
  have hStep := two_mul_step_odd _ jodd
  have hs : 2 ≤ s := by omega
  rw [leq, Function.iterate_succ_apply'] at block
  let x := (step^[d]) n
  have scale : 2 * (step ((step^[j]) m)) = 2 * (2 ^ s * x) := by rw [block]
  have source := oddRun_of_dyadic dyadic
  have nOdd : n % 2 = 1 := by simpa using source 0 (by omega)
  have first := two_mul_step_odd _ nOdd
  have rise : step n ≤ x := by
    simpa using oddRun_mono source (show 1 ≤ d by omega) da
  have oddWitness : ∃ i < b, (step^[i]) m % 2 = 1 ∧
      16 * n + 3 ≤ 3 * (step^[i]) m := by
    by_cases multi : 3 ≤ s
    · have ps : 8 ≤ (2 : Nat) ^ s :=
        Nat.pow_le_pow_right (show 0 < (2 : Nat) by decide) multi
      have lower := Nat.mul_le_mul_right x ps
      exact ⟨j, hj, jodd, by omega⟩
    have sEq : s = 2 := by omega
    rw [sEq] at scale
    norm_num at scale
    by_cases deep : 2 ≤ d
    · have secondOdd : step n % 2 = 1 := by simpa using source 1 (by omega)
      have second := two_mul_step_odd _ secondOdd
      have up : step (step n) ≤ x := by
        have h := oddRun_mono source deep da
        change step (step n) ≤ x at h
        exact h
      exact ⟨j, hj, jodd, by omega⟩
    have dEq : d = 1 := by omega
    have xeq : x = step n := by simp [x, dEq]
    have value : (step^[j]) m = 4 * n + 1 := by omega
    obtain ⟨i, ij, parity, high⟩ :=
      earlier_odd_of_smaller_mod_three_hit (by omega) (by omega) value
    exact ⟨i, by omega, parity, by omega⟩
  obtain ⟨i, ib, io, high⟩ := oddWitness
  have clocks := oddCount_mono m (show i ≤ b by omega)
  refine ⟨i + stepOddCount i m, by omega, ?_⟩
  rw [citer_at_shortcut]
  exact ⟨io, high⟩

#print axioms smaller_meeting_odd_height

private theorem allOddBoundary_of_dyadic (i n : Nat) (h : 2 ^ i ∣ n + 1) :
    citer (2 * i) n = (step^[i]) n := by
  have hc := citer_at_shortcut i n
  rw [oddCount_all_odd i n h, show i + i = 2 * i by omega] at hc
  exact hc

/-- An interior standard clock of an odd shortcut contributes a value congruent
to one mod three. Every other residue certifies an exact shortcut boundary. -/
theorem shortcutBoundary_of_mod_three_ne_one {t n : Nat} (h : citer t n % 3 ≠ 1) :
    ∃ j, t = j + stepOddCount j n ∧ citer t n = (step^[j]) n := by
  rcases standard_prefix t n with boundary | ⟨_, _, odd, eq⟩
  · exact boundary
  · rw [eq, collatz_odd odd] at h
    omega

private theorem oddBoundary_mod_three_ne_one (i n : Nat)
    (dyadic : 2 ^ i ∣ n + 1) (triadic : n % 3 = 0) : (step^[i]) n % 3 ≠ 1 := by
  cases i with
  | zero => simpa using (show n % 3 ≠ 1 by omega)
  | succ i =>
    have odd := oddRun_of_dyadic dyadic i (by omega)
    have hs := two_mul_step_odd _ odd
    rw [Function.iterate_succ_apply']
    omega

/-- The sharp odd-height bound applies to meetings measured at their given
standard clocks, including an interior clock of an odd shortcut. The odd
witness is already on the smaller orbit's original prefix. -/
theorem smaller_standard_meeting_odd_height {a t b n m : Nat}
    (small : m < n) (dyadic : 2 ^ a ∣ n + 1) (triadic : n % 3 = 0)
    (within : t ≤ 2 * a) (meet : citer t n = citer b m) :
    ∃ u ≤ b, citer u m % 2 = 1 ∧ 16 * n + 3 ≤ 3 * citer u m := by
  let i := (t + 1) / 2
  let r := b + t % 2
  have ile : i ≤ a := by dsimp [i]; omega
  have di : 2 ^ i ∣ n + 1 := dvd_trans (Nat.pow_dvd_pow 2 ile) dyadic
  have left : citer (2 * i) n = (step^[i]) n := allOddBoundary_of_dyadic i n di
  have join : citer (2 * i) n = citer r m := by
    by_cases ht : t % 2 = 0
    · have ei : 2 * i = t := by dsimp [i]; omega
      rw [ei, show r = b by dsimp [r]; omega, meet]
    · have ei : 2 * i = t + 1 := by dsimp [i]; omega
      rw [ei, show r = b + 1 by dsimp [r]; omega, citer, citer, meet]
  have right : citer r m % 3 ≠ 1 := by
    rw [← join, left]
    exact oddBoundary_mod_three_ne_one i n di triadic
  obtain ⟨j, je, val⟩ := shortcutBoundary_of_mod_three_ne_one right
  have atShort : (step^[i]) n = (step^[j]) m := left.symm.trans (join.trans val)
  obtain ⟨u, ub, odd, high⟩ := smaller_meeting_odd_height small di triadic atShort
  have rb : r ≤ b + 1 := by dsimp [r]; omega
  exact ⟨u, by omega, odd, high⟩

#print axioms smaller_standard_meeting_odd_height

end ShortcutClockBarrier

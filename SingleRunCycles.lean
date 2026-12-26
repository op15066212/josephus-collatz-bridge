import CircleCycleNormalization

/-! Exact divisibility and common-divisor obstructions for one positive folded label and its zero tail; not a global cycle exclusion. -/

open ChainReading

namespace SingleRunCycles

/-- One positive folded label, followed by zero labels. Rotations and
positive powers are handled using the existing normal-form transport. -/
def singleRun (k z : Nat) : List Nat := k :: List.replicate z 0

private theorem zeros_data (z : Nat) :
    oddWordGain (List.replicate z 0) = 1 ∧
    oddLabelWordClock (List.replicate z 0) = z ∧
    oddWordOffset (List.replicate z 0) + 2 = (2:Nat)^(z+1) := by
  induction z with
  | zero => decide
  | succ z ih =>
    obtain ⟨g, d, c⟩ := ih
    rw [List.replicate_succ]
    refine ⟨?_, ?_, ?_⟩
    · unfold oddWordGain at *
      simpa only [List.sum_cons, Nat.zero_add] using g
    · change 0+1+oddLabelWordClock (List.replicate z 0) = z+1
      omega
    · rw [oddWordOffset, g, pow_succ (2:Nat) (z+1)]
      norm_num
      omega

theorem singleRun_data (k z : Nat) :
    oddWordGain (singleRun k z) = (3:Nat)^k ∧
    oddWordDen (singleRun k z) = (2:Nat)^(k+1+z) ∧
    oddWordOffset (singleRun k z) = (2:Nat)^(k+1)*((2:Nat)^(z+1)-1) := by
  obtain ⟨g, d, c⟩ := zeros_data z
  refine ⟨?_, ?_, ?_⟩
  · unfold oddWordGain at *
    rw [singleRun, List.sum_cons, pow_add, g, Nat.mul_one]
  · change (2:Nat)^(k+1+oddLabelWordClock (List.replicate z 0)) = 2^(k+1+z)
    rw [d]
  · rw [singleRun, oddWordOffset, g]
    have eq : 1 + oddWordOffset (List.replicate z 0) = (2:Nat)^(z+1)-1 := by omega
    rw [eq]

private theorem pow_three_mod_two (k : Nat) : (3:Nat)^k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem pow_two_succ_mod_two (n : Nat) : (2:Nat)^(n+1) % 2 = 0 := by
  rw [pow_succ, Nat.mul_mod]
  simp

/-- The exact positive return forces divisibility by a much smaller
integer than the original affine numerator. -/
theorem singleRun_divisibility {k z x : Nat}
    (h : oddWordCycleStart (singleRun k z) = some x) :
    (3:Nat)^k < (2:Nat)^(k+1+z) ∧
    ((2:Nat)^(k+1+z) - (3:Nat)^k) ∣ ((2:Nat)^(z+1)-1) := by
  obtain ⟨_, xp, even, path⟩ := (oddWordCycleStart_eq_some _ x).mp h
  obtain ⟨g, den, c⟩ := singleRun_data k z
  have affine := (oddWordPath_closed_iff (singleRun k z) xp even).mp path
  rw [g, den, c] at affine
  have rp : 0 < (2:Nat)^(z+1)-1 := by
    have pp : 0 < (2:Nat)^z := by positivity
    rw [pow_succ]
    omega
  have cp : 0 < (2:Nat)^(k+1)*((2:Nat)^(z+1)-1) := by positivity
  have gt : (3:Nat)^k < (2:Nat)^(k+1+z) := by
    by_contra! bad
    have le := Nat.mul_le_mul_right (x+2) bad
    omega
  let d := (2:Nat)^(k+1+z) - (3:Nat)^k
  have dadd : d+(3:Nat)^k = (2:Nat)^(k+1+z) := Nat.sub_add_cancel gt.le
  have rem : d % 2 = 1 := by
    have hd := congrArg (fun n : Nat => n % 2) dadd
    have right : (2:Nat)^(k+1+z) % 2 = 0 := by
      rw [show k+1+z = (k+z)+1 by omega]
      exact pow_two_succ_mod_two (k+z)
    rw [Nat.add_mod, pow_three_mod_two, right] at hd
    omega
  have cop : Nat.Coprime d 2 := Nat.coprime_two_right.mpr ⟨d/2, by omega⟩
  have dvd : d ∣ (2:Nat)^(k+1)*((2:Nat)^(z+1)-1) := by
    refine ⟨x+2, ?_⟩
    have mul := congrArg (fun n : Nat => n*(x+2)) dadd
    rw [Nat.add_mul] at mul
    omega
  exact ⟨gt, (cop.pow_right (k+1)).dvd_of_dvd_mul_left dvd⟩

/-- The reduced arithmetic test is also sufficient. Positivity and the
parity of every step follow from an exact positive even fixed point. -/
theorem singleRun_cycle_iff (k z : Nat) (kp : 0 < k) :
    (∃ x, oddWordCycleStart (singleRun k z) = some x) ↔
      (3:Nat)^k < (2:Nat)^(k+1+z) ∧
      ((2:Nat)^(k+1+z)-(3:Nat)^k) ∣ ((2:Nat)^(z+1)-1) := by
  constructor
  · rintro ⟨x, hx⟩
    exact singleRun_divisibility hx
  · rintro ⟨gt, j, eq⟩
    have jp : 0 < j := by
      have pz : 0 < (2:Nat)^z := by positivity
      by_contra! no
      have zero : j = 0 := by omega
      rw [zero, Nat.mul_zero, pow_succ] at eq
      omega
    let d := (2:Nat)^(k+1+z)-(3:Nat)^k
    let a := (2:Nat)^(k+1)
    let q := a*j
    let x := q-2
    have four : 4 ≤ q := by
      calc
        4 ≤ a := Nat.pow_le_pow_right (show 0 < (2:Nat) by decide) (show 2 ≤ k+1 by omega)
        _ ≤ q := Nat.le_mul_of_pos_right _ jp
    have xp : 0 < x := by dsimp [x]; omega
    have x2 : x+2 = q := by dsimp [x]; omega
    have qe : q % 2 = 0 := by
      dsimp [q,a]
      rw [Nat.mul_mod, pow_two_succ_mod_two]
      simp
    have xe : x % 2 = 0 := by omega
    have dadd : d+(3:Nat)^k = (2:Nat)^(k+1+z) := Nat.sub_add_cancel gt.le
    obtain ⟨gain, den, offset⟩ := singleRun_data k z
    refine ⟨x, (oddWordCycleStart_eq_some _ x).mpr ⟨by simp [singleRun], xp, xe, ?_⟩⟩
    apply (oddWordPath_closed_iff _ xp xe).mpr
    rw [gain, den, offset, x2]
    calc
      (2:Nat)^(k+1+z)*q = (d+3^k)*q := by rw [dadd]
      _ = (3:Nat)^k*q + a*((2:Nat)^(z+1)-1) := by
        rw [Nat.add_mul, eq]
        change d*(a*j) + (3:Nat)^k*(a*j) = (3:Nat)^k*(a*j) + a*(d*j)
        ring

private theorem three_plus_two_le_four (k : Nat) (hk : 2 ≤ k) :
    (3:Nat)^k + 2^k ≤ 4^k := by
  have tail (j : Nat) : (3:Nat)^(j+2) + 2^(j+2) ≤ 4^(j+2) := by
    induction j with
    | zero => decide
    | succ j ih =>
      change (3:Nat)^((j+2)+1) + 2^((j+2)+1) ≤ 4^((j+2)+1)
      rw [pow_succ (3:Nat) (j+2), pow_succ (2:Nat) (j+2), pow_succ (4:Nat) (j+2)]
      omega
  rw [show k = (k-2)+2 by omega]
  exact tail (k-2)

theorem singleRun_zero_bound {k z x : Nat} (hk : 2 ≤ k)
    (h : oddWordCycleStart (singleRun k z) = some x) : z+1 < k := by
  obtain ⟨pos, dvd⟩ := singleRun_divisibility h
  have rp : 0 < (2:Nat)^(z+1)-1 := by
    have pp : 0 < (2:Nat)^z := by positivity
    rw [pow_succ]
    omega
  have small := Nat.le_of_dvd rp dvd
  by_contra! slow
  have power := Nat.pow_le_pow_right (show 0 < (2:Nat) by decide) slow
  have f : (2:Nat)^k * 2^(z+1) = 2^(k+1+z) := by
    rw [← pow_add, show k+(z+1) = k+1+z by omega]
  have e : ((2:Nat)^k-1)*2^k + 2^k = 4^k := by
    rw [Nat.sub_mul, Nat.one_mul, ← mul_pow]
    have nn : (2:Nat)^k ≤ (2*2)^k := Nat.pow_le_pow_left (by decide) _
    norm_num at nn ⊢
    omega
  have base := three_plus_two_le_four k hk
  have nonneg : (3:Nat)^k ≤ ((2:Nat)^k-1)*2^k := by omega
  have gain := Nat.mul_le_mul_left ((2:Nat)^k-1) power
  have e' : ((2:Nat)^k-1)*2^(z+1) + 2^(z+1) = 2^(k+1+z) := by
    calc
      ((2:Nat)^k-1)*2^(z+1) + 2^(z+1) = ((2^k-1)+1)*2^(z+1) := by
        rw [Nat.add_mul, Nat.one_mul]
      _ = 2^(k+1+z) := by
        rw [Nat.sub_add_cancel (Nat.succ_le_of_lt (show 0 < (2:Nat)^k by positivity)), f]
  omega

/-- For a returning single run, the positive odd-iteration count and total
shortened clock cannot share any divisor larger than one. -/
theorem singleRun_no_common_divisor {k z x r : Nat} (kp : 0 < k)
    (h : oddWordCycleStart (singleRun k z) = some x)
    (hr : 2 ≤ r) (dk : r ∣ k) (dclock : r ∣ k+1+z) : False := by
  obtain ⟨i, hi⟩ := dk
  obtain ⟨j, hj⟩ := dclock
  have ip : 0 < i := by
    by_contra! n
    have iz : i = 0 := by omega
    simp [iz] at hi
    omega
  have hk : 2 ≤ k := by
    rw [hi]
    exact hr.trans (Nat.le_mul_of_pos_right _ ip)
  have short := singleRun_zero_bound hk h
  obtain ⟨pos, dvd⟩ := singleRun_divisibility h
  have rp : 0 < (2:Nat)^(z+1)-1 := by
    have pp : 0 < (2:Nat)^z := by positivity
    rw [pow_succ]
    omega
  have small := Nat.le_of_dvd rp dvd
  let a := (2:Nat)^j
  let b := (3:Nat)^i
  have ap : a^r = (2:Nat)^(k+1+z) := by
    dsimp [a]
    rw [← pow_mul, Nat.mul_comm j r, ← hj]
  have bp : b^r = (3:Nat)^k := by
    dsimp [b]
    rw [← pow_mul, Nat.mul_comm i r, ← hi]
  have ba : b < a := by
    by_contra! bad
    have le := Nat.pow_le_pow_left bad r
    rw [ap, bp] at le
    omega
  have rex : (r-1)+1 = r := by omega
  have grow : b^r + a^(r-1) ≤ a^r := by
    have gp := Nat.pow_le_pow_left ba.le (r-1)
    calc
      b^r + a^(r-1) = b*b^(r-1) + a^(r-1) := by rw [← pow_succ', rex]
      _ ≤ (b+1)*a^(r-1) := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ gp) _
      _ ≤ a*a^(r-1) := Nat.mul_le_mul_right _ (by omega)
      _ = a^r := by rw [← pow_succ', rex]
  have range : k+1+z ≤ 2*(j*(r-1)) := calc
    k+1+z = r*j := hj
    _ ≤ (2*(r-1))*j := Nat.mul_le_mul_right _ (by omega)
    _ = 2*(j*(r-1)) := by ring
  have inside : z+1 ≤ j*(r-1) := by omega
  have pow_le := Nat.pow_le_pow_right (show 0 < (2:Nat) by decide) inside
  rw [pow_mul] at pow_le
  change (2:Nat)^(z+1) ≤ a^(r-1) at pow_le
  rw [ap, bp] at grow
  omega

theorem singleRun_clock_coprime {k z x : Nat} (kp : 0 < k)
    (h : oddWordCycleStart (singleRun k z) = some x) :
    Nat.Coprime k (k+1+z) := by
  change Nat.gcd k (k+1+z) = 1
  have pos := Nat.gcd_pos_of_pos_left (k+1+z) kp
  by_contra bad
  exact singleRun_no_common_divisor kp h (by omega)
    (Nat.gcd_dvd_left k (k+1+z)) (Nat.gcd_dvd_right k (k+1+z))

theorem singleRun_rotation_power_forbidden {u v : List Nat} {k z : Nat}
    (cut : u ++ v = singleRun k z) (kp : 0 < k)
    (bad : ¬ Nat.Coprime k (k+1+z)) (n x : Nat) :
    oddWordCycleStart (oddWordPower (v ++ u) (n+1)) ≠ some x := by
  intro h
  obtain ⟨y, hy⟩ :=
    (oddWordCycleStart_normalForm_iff u v _ n rfl).mp ⟨x, h⟩
  rw [cut] at hy
  exact bad (singleRun_clock_coprime kp hy)

theorem singleRun_den_lt_twice_gain {k z x : Nat} (kp : 0 < k)
    (h : oddWordCycleStart (singleRun k z) = some x) :
    (2:Nat)^(k+1+z) < 2*3^k := by
  obtain ⟨pos, dvd⟩ := singleRun_divisibility h
  have rp : 0 < (2:Nat)^(z+1)-1 := by
    have pp : 0 < (2:Nat)^z := by positivity
    rw [pow_succ]
    omega
  have small := Nat.le_of_dvd rp dvd
  have h2 : 2 ≤ (2:Nat)^k := by
    simpa using Nat.pow_le_pow_right (show 0 < (2:Nat) by decide) kp
  have factor : (2:Nat)^k * 2^(z+1) = 2^(k+1+z) := by
    rw [← pow_add, show k+(z+1) = k+1+z by omega]
  have wide : 2*2^(z+1) ≤ (2:Nat)^(k+1+z) :=
    (Nat.mul_le_mul_right _ h2).trans_eq factor
  omega

/-- The gain interval contains at most one possible power of two, so a
positive run length has at most one possible zero tail in a closed word. -/
theorem singleRun_unique_zero_tail {k z z' x y : Nat} (kp : 0 < k)
    (a : oddWordCycleStart (singleRun k z) = some x)
    (b : oddWordCycleStart (singleRun k z') = some y) : z = z' := by
  have nonincrease {i j s t : Nat}
      (c : oddWordCycleStart (singleRun k i) = some s)
      (d : oddWordCycleStart (singleRun k j) = some t) : j ≤ i := by
    by_contra! later
    have low := (singleRun_divisibility c).1
    have high := singleRun_den_lt_twice_gain kp d
    have le : k+1+i+1 ≤ k+1+j := by omega
    have pow := Nat.pow_le_pow_right (show 0 < (2:Nat) by decide) le
    rw [pow_succ (2:Nat) (k+1+i)] at pow
    omega
  exact Nat.le_antisymm (nonincrease b a) (nonincrease a b)

theorem even_run_odd_zero_tail_forbidden (u v x : Nat) (hu : 0 < u) :
    oddWordCycleStart (singleRun (2*u) (2*v+1)) ≠ some x := by
  intro h
  exact singleRun_no_common_divisor (by omega) h (Nat.le_refl _)
    ⟨u, rfl⟩ ⟨u+v+1, by omega⟩

theorem replay_fixtures :
    oddWordCycleStart (singleRun 1 0) = some 2 ∧
    oddWordCycleStart (singleRun 1 1) = none ∧
    oddWordCycleStart (singleRun 6 3) = none := by decide



end SingleRunCycles
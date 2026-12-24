import ForwardSeatBlock

/-! Positive integral cycles of the accelerated map with odd additive
parameter. The reduced denominator of a seat block is the exact parameter
divisibility obstruction. -/
namespace ChainReading

/-- One accelerated step with additive parameter d on the odd branch. -/
def scaledTc (d n : ℕ) : ℕ :=
  if n%2=0 then n/2 else (3*n+d)/2

/-- Parameter one is the ordinary accelerated Collatz map. -/
theorem scaledTc_one : scaledTc 1 = Accelerated.Tc := rfl

/-- A positive K-periodic path with the prescribed parity block. -/
def ScaledSeatBlockCycle (w : ℕ → Bool) (K d : ℕ) (v : ℕ → ℕ) : Prop :=
  (∀ j, 0 < v j) ∧ (∀ j, v (j+K) = v j) ∧
  (∀ j, v j%2 = (if w (j%K) then 1 else 0)) ∧
  (∀ j, v (j+1) = scaledTc d (v j))

private theorem reduced_factor_dvd_iff {D C d : ℕ} (dp : 0 < D) :
    D / Nat.gcd D C ∣ d ↔ D ∣ d*C := by
  let g := Nat.gcd D C
  have gp : 0 < g := Nat.gcd_pos_of_pos_left C dp
  have co : (D/g).Coprime (C/g) := Nat.coprime_div_gcd_div_gcd gp
  have eq : g*(d*(C/g)) = d*C := by
    rw [show g*(d*(C/g)) = d*((C/g)*g) by ring,Nat.div_mul_cancel (Nat.gcd_dvd_right D C)]
  have h := Nat.div_dvd_iff_dvd_mul (c := d*(C/g)) (Nat.gcd_dvd_left D C) gp
  rw [show Nat.gcd D C = g by rfl,eq] at h
  change D/g ∣ d ↔ D ∣ d*C
  exact ⟨fun v ↦ h.mp (dvd_mul_of_dvd_left v _),fun v ↦ co.dvd_of_dvd_mul_right (h.mpr v)⟩

private theorem scaled_step_double {d n : ℕ} (input : n%2 = 1) (odd : d%2 = 1) :
    2*scaledTc d n = 3*n+d := by
  rw [scaledTc,ite_eq_right (by omega)]
  have e := Nat.mod_add_div (3*n+d) 2
  omega

private theorem scaled_step_double_even {d n : ℕ} (input : n%2 = 0) :
    2*scaledTc d n = n := by
  rw [scaledTc,ite_eq_left input]
  have e := Nat.mod_add_div n 2
  omega

/-- The finite affine equation with additive parameter d. -/
theorem scaledSeatBlock_affine {w : ℕ → Bool} {K d : ℕ} {v : ℕ → ℕ}
    (odd : d%2 = 1) (parity : ∀ i < K, v i%2 = (if w i then 1 else 0))
    (step : ∀ i < K, v (i+1) = scaledTc d (v i)) :
    2^K*v K = 3^seatBlockOddCount w K*v 0+d*seatBlockDefect w K := by
  induction K with
  | zero => simp [seatBlockOddCount,seatBlockDefect]
  | succ k ih =>
    have e := ih (fun i hi ↦ parity i (by omega)) (fun i hi ↦ step i (by omega))
    have p := parity k (by omega)
    rw [step k (by omega),pow_succ,mul_assoc,seatBlockOddCount,seatBlockDefect]
    cases b : w k
    ·
      rw [scaled_step_double_even (by simpa [b] using p)]
      exact e
    · simp only [ite_true]
      rw [scaled_step_double (by simpa [b] using p) odd]
      calc
        _ = 3*(2^k*v k)+d*2^k := by ring
        _ = _ := by rw [e,pow_succ]; ring


private theorem rotate_add_self (w : ℕ → Bool) (K j : ℕ) :
    seatBlockRotate w K (j+K) = seatBlockRotate w K j := by
  funext i
  simp only [seatBlockRotate]
  rw [Nat.add_right_comm j K i, Nat.add_mod_right]

private theorem scaled_defect_rotate_zero (w : ℕ → Bool) (K : ℕ) :
    seatBlockDefect (seatBlockRotate w K 0) K = seatBlockDefect w K :=
  seatBlockDefect_congr (fun i hi ↦ by simp [seatBlockRotate,Nat.mod_eq_of_lt hi])

/-- Every point of a scaled cycle is forced by the affine defect of its
cyclically rotated block. -/
theorem scaledSeatBlockCycle_forced {w : ℕ → Bool} {K d : ℕ} {v : ℕ → ℕ}
    (hk : 0 < K) (odd : d%2=1) (gap : 3^seatBlockOddCount w K < 2^K)
    (cycle : ScaledSeatBlockCycle w K d v) (j : ℕ) :
    (2^K-3^seatBlockOddCount w K)*v j = d*seatBlockDefect (seatBlockRotate w K j) K := by
  obtain ⟨_,period,parity,step⟩ := cycle
  have h := scaledSeatBlock_affine (v := fun i ↦ v (j+i)) (w := seatBlockRotate w K j)
    (K := K) odd (fun i hi ↦ parity (j+i)) (fun i hi ↦ by rw [← Nat.add_assoc]; exact step (j+i))
  rw [Nat.add_zero,period,seatBlockOddCount_rotate w hk] at h
  have eq : (2^K-3^seatBlockOddCount w K + 3^seatBlockOddCount w K : ℕ) = 2^K :=
    Nat.sub_add_cancel gap.le
  conv at h => lhs; rw [← eq,add_mul]
  omega

/-- The reduced denominator divides the parameter of every positive
integer realization of the block. -/
theorem scaledSeatBlockCycle_parameter_dvd {w : ℕ → Bool} {K d : ℕ} {v : ℕ → ℕ}
    (hk : 0 < K) (odd : d%2=1) (gap : 3^seatBlockOddCount w K < 2^K)
    (cycle : ScaledSeatBlockCycle w K d v) :
    seatBlockReducedDenominator w K ∣ d := by
  have e := scaledSeatBlockCycle_forced hk odd gap cycle 0
  rw [scaled_defect_rotate_zero] at e
  exact (reduced_factor_dvd_iff (by omega : 0 < 2^K-3^seatBlockOddCount w K)).mpr ⟨v 0,e.symm⟩

/-- The positive periodic integral lift exists precisely when its odd
additive parameter is a multiple of the reduced denominator. If it exists,
the phase-indexed sequence of heights is unique. -/
theorem scaledSeatBlockCycle_iff_denominator_dvd (w : ℕ → Bool) {K d : ℕ}
    (hk : 0 < K) (odd : d%2=1) (gap : 3^seatBlockOddCount w K < 2^K)
    (cp : 0 < seatBlockDefect w K) :
    (∃! v, ScaledSeatBlockCycle w K d v) ↔ seatBlockReducedDenominator w K ∣ d := by
  let D := 2^K-3^seatBlockOddCount w K
  let C (j : ℕ) := seatBlockDefect (seatBlockRotate w K j) K
  have dp : 0 < D := by dsimp [D]; omega
  constructor
  · rintro ⟨v,h,_⟩
    exact scaledSeatBlockCycle_parameter_dvd hk odd gap h
  · intro dvd
    let v (j : ℕ) := d*C j / D
    have mulEq (j : ℕ) : D*v j = d*C j := by
      have rot : D/Nat.gcd D (C j) = seatBlockReducedDenominator w K := by
        have e := seatBlockReducedDenominator_rotate w hk gap j
        unfold seatBlockReducedDenominator at e
        rw [seatBlockOddCount_rotate w hk] at e
        exact e
      have div : D ∣ d*C j := (reduced_factor_dvd_iff dp).mp (rot ▸ dvd)
      dsimp [v]
      rw [mul_comm]
      exact Nat.div_mul_cancel div
    have balance (j : ℕ) : 2*C (j+1) =
        (if w (j%K) then 3*C j+D else C j) := by
      have h := seatBlock_rotate_defect_balance (seatBlockRotate w K j) hk
      rw [← seatBlockRotate_succ,seatBlockOddCount_rotate w hk] at h
      have delta : (2:ℤ)^K-3^seatBlockOddCount w K = (D:ℤ) := by
        dsimp [D]
        push_cast [Nat.cast_sub gap.le]
        rfl
      change (2:ℤ)*(C (j+1):ℤ) = if w (j%K) then
        3*(C j:ℤ)+((2:ℤ)^K-3^seatBlockOddCount w K) else (C j:ℤ) at h
      rw [delta] at h
      cases b : w (j%K) <;> simp [b] at h ⊢ <;> exact_mod_cast h
    have cpos (j : ℕ) : 0 < C j := by
      induction j with
      | zero => simpa only [C,scaled_defect_rotate_zero] using cp
      | succ j ih =>
        have h := balance j
        split at h <;> omega
    have positive (j : ℕ) : 0 < v j := by
      by_contra! no
      have eq : v j = 0 := by omega
      have m := mulEq j
      rw [eq,mul_zero] at m
      exact (Nat.ne_of_gt (Nat.mul_pos (by omega) (cpos j))) m.symm
    have periodic (j : ℕ) : v (j+K) = v j := by
      dsimp [v,C]
      rw [rotate_add_self]
    have stepBalance (j : ℕ) :
        2*v (j+1) = if w (j%K) then 3*v j+d else v j := by
      apply Nat.mul_left_cancel dp
      rw [show D*(2*v (j+1)) = 2*(D*v (j+1)) by ring,mulEq,mul_left_comm 2 d,balance]
      split
      · rw [mul_add,mul_add,mul_left_comm d 3,← mulEq j]
        ring
      · exact (mulEq j).symm
    have par (j : ℕ) : v j%2 = (if w (j%K) then 1 else 0) := by
      have h := stepBalance j
      cases b : w (j%K) <;> simp [b] at h ⊢ <;> omega
    have step (j : ℕ) : v (j+1) = scaledTc d (v j) := by
      have a := stepBalance j
      have b := par j
      unfold scaledTc
      cases e : w (j%K) <;> simp [e] at a b
      · rw [ite_eq_left b]
        omega
      · rw [ite_eq_right (by omega : ¬ v j%2=0)]
        omega
    refine ⟨v,⟨positive,periodic,par,step⟩,?_⟩
    intro u hu
    funext j
    exact Nat.mul_left_cancel dp ((scaledSeatBlockCycle_forced hk odd gap hu j).trans (mulEq j).symm)

/-- The reduced denominator itself is odd and is the smallest odd
parameter supporting the block. Larger odd multiples also support it. -/
theorem scaledSeatBlock_minimal_parameter (w : ℕ → Bool) {K : ℕ}
    (hk : 0 < K) (gap : 3^seatBlockOddCount w K < 2^K)
    (cp : 0 < seatBlockDefect w K) :
    (seatBlockReducedDenominator w K)%2 = 1 ∧
    (∃! v, ScaledSeatBlockCycle w K (seatBlockReducedDenominator w K) v) ∧
    ∀ d, d%2=1 → (∃ v, ScaledSeatBlockCycle w K d v) →
      seatBlockReducedDenominator w K ≤ d := by
  let A : ℕ := 2^K
  let B : ℕ := 3^seatBlockOddCount w K
  let D := A-B
  let C := seatBlockDefect w K
  let m := D/(Nat.gcd D C)
  have dm : m ∣ D := ⟨Nat.gcd D C,(Nat.div_mul_cancel (Nat.gcd_dvd_left D C)).symm⟩
  have mOdd : m%2=1 := by
    by_contra! no
    have me : m%2=0 := by omega
    have d2 := Nat.dvd_iff_mod_eq_zero.mp ((Nat.dvd_of_mod_eq_zero me).trans dm)
    have a2 : A%2=0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega : K ≠ 0))
    have b2 : B%2=1 := by dsimp [B]; rw [Nat.pow_mod]; simp
    have eq : D+B=A := Nat.sub_add_cancel gap.le
    omega
  refine ⟨mOdd,(scaledSeatBlockCycle_iff_denominator_dvd w hk mOdd gap cp).mpr (dvd_refl _),?_⟩
  rintro d odd ⟨v,h⟩
  have yes := (reduced_factor_dvd_iff (D := D) (C := C) (d := d) (by dsimp [D,A,B]; omega)).mpr
    ⟨v 0,by
      have f := scaledSeatBlockCycle_forced hk odd gap h 0
      rw [scaled_defect_rotate_zero] at f
      exact f.symm⟩
  exact Nat.le_of_dvd (by omega) yes

/-- The failed ordinary Collatz block 10101 has a positive five-step
realization for the odd parameter 5, with its concrete phase values. -/
theorem scaledSeatBlock_five_example :
    ∃ v, ScaledSeatBlockCycle (fun i ↦ i%2 == 0) 5 5 v ∧
      v 0 = 37 ∧ v 1 = 58 ∧ v 2 = 29 ∧ v 3 = 46 ∧ v 4 = 23 := by
  let w (i : ℕ) := i%2 == 0
  have gap : 3^seatBlockOddCount w 5 < 2^5 := by decide
  have cp : 0 < seatBlockDefect w 5 := by decide
  obtain ⟨v,h,_⟩ := (scaledSeatBlockCycle_iff_denominator_dvd w (by decide) (by decide) gap cp).mpr
    (by decide : seatBlockReducedDenominator w 5 ∣ 5)
  have f (j : ℕ) := scaledSeatBlockCycle_forced (by decide) (by decide) gap h j
  have a := f 0
  have b := f 1
  have c := f 2
  have d := f 3
  have e := f 4
  change 5*v 0 = 5*37 at a
  change 5*v 1 = 5*58 at b
  change 5*v 2 = 5*29 at c
  change 5*v 3 = 5*46 at d
  change 5*v 4 = 5*23 at e
  refine ⟨v,h,?_,?_,?_,?_,?_⟩ <;> omega

/-- The same word does not give a positive integer cycle for the ordinary
parameter, even though it is a genuine cycle at parameter 5. -/
theorem scaledSeatBlock_five_no_unscaled_realization :
    ¬ ∃ v, ScaledSeatBlockCycle (fun i ↦ i%2 == 0) 5 1 v := by
  rintro ⟨v,h⟩
  have e := scaledSeatBlockCycle_forced (by decide) (by decide) (by decide) h 0
  change 5*v 0 = 37 at e
  omega

/-- The exact factor shared by the parameter and any phase height is
the parameter divided by the minimal one. It is not phase-dependent. -/
theorem scaledSeatBlockCycle_gcd_eq_scale {w : ℕ → Bool} {K d : ℕ} {v : ℕ → ℕ}
    (hk : 0 < K) (odd : d%2=1) (gap : 3^seatBlockOddCount w K < 2^K)
    (cycle : ScaledSeatBlockCycle w K d v) (j : ℕ) :
    Nat.gcd d (v j) = d / seatBlockReducedDenominator w K := by
  let D := 2^K - 3^seatBlockOddCount w K
  let C := seatBlockDefect (seatBlockRotate w K j) K
  let g := Nat.gcd D C
  let m := seatBlockReducedDenominator w K
  let a := C/g
  let s := d/m
  have dp : 0 < D := by dsimp [D]; omega
  have gp : 0 < g := Nat.gcd_pos_of_pos_left C dp
  have mEq : m = D/g := by
    have e := seatBlockReducedDenominator_rotate w hk gap j
    unfold seatBlockReducedDenominator at e
    rw [seatBlockOddCount_rotate w hk] at e
    exact e.symm
  have df : g*m = D := by
    rw [mEq,mul_comm]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left D C)
  have cf : g*a = C := by
    dsimp [a]
    rw [mul_comm]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_right D C)
  have mp : 0 < m := by
    by_contra! he
    have ez : m = 0 := by omega
    rw [ez,mul_zero] at df
    omega
  have forced : D*v j = d*C := scaledSeatBlockCycle_forced hk odd gap cycle j
  have div : m ∣ d := scaledSeatBlockCycle_parameter_dvd hk odd gap cycle
  have ds : s*m = d := Nat.div_mul_cancel div
  have norm : m*v j = d*a := by
    apply Nat.mul_left_cancel gp
    calc
      g*(m*v j) = D*v j := by rw [← mul_assoc,df]
      _ = d*C := forced
      _ = g*(d*a) := by rw [← cf]; ring
  have scale : v j = s*a := by
    apply Nat.mul_left_cancel mp
    rw [norm,← ds]
    ring
  have cop : m.Coprime a := by
    rw [mEq]
    exact Nat.coprime_div_gcd_div_gcd gp
  change Nat.gcd d (v j) = s
  calc
    _ = Nat.gcd (s*m) (s*a) := by rw [ds,← scale]
    _ = _ := by rw [Nat.gcd_mul_left,cop.gcd_eq_one,mul_one]

/-- A primitive phase is equivalent to using the minimal parameter. -/
theorem scaledSeatBlockCycle_coprime_iff_minimal {w : ℕ → Bool} {K d : ℕ} {v : ℕ → ℕ}
    (hk : 0 < K) (odd : d%2=1) (gap : 3^seatBlockOddCount w K < 2^K)
    (cycle : ScaledSeatBlockCycle w K d v) (j : ℕ) :
    Nat.Coprime d (v j) ↔ d = seatBlockReducedDenominator w K := by
  let m := seatBlockReducedDenominator w K
  have h := scaledSeatBlockCycle_gcd_eq_scale hk odd gap cycle j
  have div : m ∣ d := scaledSeatBlockCycle_parameter_dvd hk odd gap cycle
  change Nat.gcd d (v j) = 1 ↔ d = m
  rw [h]
  constructor
  · intro q
    have eq := Nat.div_mul_cancel div
    rw [show d/m = 1 from q,one_mul] at eq
    exact eq.symm
  · intro eq
    have mp : 0 < m := by omega
    change d/m = 1
    rw [eq,Nat.div_self mp]

/-- A cycle at any feasible odd parameter is the phasewise odd dilation
of its unique cycle at the minimal parameter. -/
theorem scaledSeatBlockCycle_normalize {w : ℕ → Bool} {K d : ℕ} {v : ℕ → ℕ}
    (hk : 0 < K) (odd : d%2=1) (gap : 3^seatBlockOddCount w K < 2^K)
    (cp : 0 < seatBlockDefect w K) (cycle : ScaledSeatBlockCycle w K d v) :
    let m := seatBlockReducedDenominator w K
    ∃ u, ScaledSeatBlockCycle w K m u ∧
      (∀ j, v j = (d/m)*u j) ∧ ∀ j, Nat.Coprime m (u j) := by
  let m := seatBlockReducedDenominator w K
  have dp : 0 < 2^K-3^seatBlockOddCount w K := by omega
  obtain ⟨mOdd,⟨u,hu,_⟩,_⟩ := scaledSeatBlock_minimal_parameter w hk gap cp
  have div : m ∣ d := scaledSeatBlockCycle_parameter_dvd hk odd gap cycle
  have ds : (d/m)*m = d := Nat.div_mul_cancel div
  refine ⟨u,hu,fun j ↦ ?_,fun j ↦ ?_⟩
  · have h := scaledSeatBlockCycle_forced hk odd gap cycle j
    have e := scaledSeatBlockCycle_forced hk mOdd gap hu j
    apply Nat.mul_left_cancel dp
    rw [h,show (2^K-3^seatBlockOddCount w K)*((d/m)*u j) =
      (d/m)*((2^K-3^seatBlockOddCount w K)*u j) by ring,e,← mul_assoc,ds]
  · exact (scaledSeatBlockCycle_coprime_iff_minimal hk mOdd gap hu j).mpr rfl

/-- Odd dilation commutes with a single accelerated step when the
additive parameter is dilated as well. -/
theorem scaledTc_odd_dilation {d s : ℕ} (oddD : d%2 = 1) (oddS : s%2 = 1) (x : ℕ) :
    scaledTc (s*d) (s*x) = s*scaledTc d x := by
  have par (n : ℕ) : (s*n)%2 = n%2 := by
    rw [Nat.mul_mod,oddS,one_mul,Nat.mod_mod]
  apply Nat.mul_left_cancel (by decide : 0 < (2:ℕ))
  rcases Nat.mod_two_eq_zero_or_one x with h|h
  · rw [scaled_step_double_even (by rwa [par]),mul_left_comm 2 s,scaled_step_double_even h]
  · rw [scaled_step_double (by rwa [par]) (by rwa [par]),mul_left_comm 2 s,scaled_step_double h oddD]
    ring

/-- Dilation preserves the entire itinerary and the declared period. -/
theorem scaledSeatBlockCycle_odd_dilation {w : ℕ → Bool} {K d s : ℕ} {v : ℕ → ℕ}
    (oddD : d%2=1) (oddS : s%2=1) (cycle : ScaledSeatBlockCycle w K d v) :
    ScaledSeatBlockCycle w K (s*d) (fun j ↦ s*v j) := by
  obtain ⟨pos,period,parity,step⟩ := cycle
  refine ⟨fun j ↦ Nat.mul_pos (by omega) (pos j),?_ ,?_ ,?_⟩
  · intro j
    exact congrArg (s*·) (period j)
  · intro j
    rw [Nat.mul_mod,oddS,one_mul,Nat.mod_mod]
    exact parity j
  · intro j
    exact (congrArg (s*·) (step j)).trans (scaledTc_odd_dilation oddD oddS (v j)).symm

/-- The five-bit cycle at parameter 15 is the threefold dilation of the
one at parameter 5, and its common phase gcd is 3. -/
theorem scaledSeatBlock_fifteen_example :
    ∃ v, ScaledSeatBlockCycle (fun i ↦ i%2 == 0) 5 15 v ∧
      v 0 = 111 ∧ v 1 = 174 ∧ v 2 = 87 ∧ v 3 = 138 ∧ v 4 = 69 ∧
      ∀ j, Nat.gcd 15 (v j) = 3 := by
  obtain ⟨u,hu,h0,h1,h2,h3,h4⟩ := scaledSeatBlock_five_example
  have h : ScaledSeatBlockCycle (fun i ↦ i%2 == 0) 5 15 (fun i ↦ 3*u i) :=
    scaledSeatBlockCycle_odd_dilation (s := 3) (by decide) (by decide) hu
  refine ⟨fun i ↦ 3*u i,h,congrArg (3*·) h0,congrArg (3*·) h1,congrArg (3*·) h2,
    congrArg (3*·) h3,congrArg (3*·) h4,?_⟩
  intro j
  exact scaledSeatBlockCycle_gcd_eq_scale (by decide) (by decide) (by decide) h j

/-- Even dilation does not preserve the odd branch; the oddness of the
scale is not a cosmetic hypothesis. -/
theorem scaledTc_even_dilation_counterexample :
    scaledTc 2 (2*1) = 1 ∧ 2*scaledTc 1 1 = 4 := by decide

end ChainReading

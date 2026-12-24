import ForwardSeatWords

/-! A direct affine checker for repeating seat-comparison blocks. -/

namespace ChainReading
open Accelerated

/-- Number of rises in a finite Boolean block, independently of any orbit. -/
def seatBlockOddCount (w : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k+1 => seatBlockOddCount w k + if w k then 1 else 0

/-- The integral affine numerator accumulated from the block, with the
powers of 2 carried by the step positions. -/
def seatBlockDefect (w : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k+1 => if w k then 3*seatBlockDefect w k + 2^k else seatBlockDefect w k

/-- Evaluating the Boolean block along an actual parity word gives the
same endpoint as the integer affine expression. -/
theorem seatBlock_affine_of_parity {w : ℕ → Bool} {x K : ℕ}
    (word : ∀ i < K, TcIter i x%2 = (if w i then 1 else 0)) :
    oddCount K x = seatBlockOddCount w K ∧
      2^K*TcIter K x = 3^(seatBlockOddCount w K)*x+seatBlockDefect w K := by
  induction K with
  | zero => simp [TcIter,oddCount,seatBlockOddCount,seatBlockDefect]
  | succ k ih =>
    obtain ⟨q,h⟩ := ih (fun i hi ↦ word i (by omega))
    have e := word k (by omega)
    rw [oddCount_succ,TcIter_succ,seatBlockOddCount,seatBlockDefect,q,pow_succ,mul_assoc]
    cases r : w k
    · have ev : TcIter k x%2 = 0 := by simpa [r] using e
      have dbl : 2*Tc (TcIter k x) = TcIter k x := by
        rw [Tc,ite_eq_left ev]
        have e := Nat.mod_add_div (TcIter k x) 2
        omega
      simp only [ev,ite_true,add_zero,dbl]
      exact ⟨rfl,h⟩
    · have od : TcIter k x%2 = 1 := by simpa [r] using e
      have dbl : 2*Tc (TcIter k x) = 3*TcIter k x+1 := by
        rw [Tc,ite_eq_right (by omega)]
        have e := Nat.mod_add_div (3*TcIter k x+1) 2
        omega
      simp only [od,ite_true,ite_false,one_ne_zero,dbl,true_and]
      calc
        _ = 3*(2^k*TcIter k x)+2^k := by ring
        _ = _ := by rw [h,pow_succ]; ring

/-- A finite block has a given parity prefix exactly when its affine
numerator can be divided by the full binary modulus. -/
theorem seatBlock_parity_iff_affine_divisible (w : ℕ → Bool) (x K : ℕ) :
    (∀ i < K, TcIter i x%2 = (if w i then 1 else 0)) ↔
      2^K ∣ (3^(seatBlockOddCount w K)*x+seatBlockDefect w K) := by
  constructor
  · intro word
    rw [← (seatBlock_affine_of_parity word).2]
    exact dvd_mul_right _ _
  · intro dvd
    let A := 2^K
    let B := 3^seatBlockOddCount w K
    let C := seatBlockDefect w K
    obtain ⟨a,⟨small,word⟩,_⟩ := forward_parity_word_canonical K
      (fun i ↦ if w i then 1 else 0) (by intro i _; split <;> decide)
    have eq := (seatBlock_affine_of_parity word).2
    have dvdA : A ∣ B*a+C := by
      change 2^K ∣ 3^(seatBlockOddCount w K)*a+seatBlockDefect w K
      rw [← eq]
      exact dvd_mul_right _ _
    have cop : Nat.gcd A B = 1 := Nat.coprime_pow_primes _ _ (by decide) (by decide) (by decide)
    have modSum : Nat.ModEq A (B*x+C) (B*a+C) :=
      (Nat.modEq_zero_iff_dvd.mpr dvd).trans (Nat.modEq_zero_iff_dvd.mpr dvdA).symm
    have md := (Nat.ModEq.add_right_cancel' C modSum).cancel_left_of_coprime cop
    have residue : x % A = a := by
      change x % A = a % A at md
      exact md.trans (Nat.mod_eq_of_lt small)
    have form : x = a+2^K*(x/A) := by
      have h := (Nat.mod_add_div x A).symm
      rw [residue] at h
      exact h
    have same := (forward_shift_word_affine a K (x/A)).1
    intro i hi
    rw [form,← same i hi]
    exact word i hi

/-- Repeating a Boolean block is realized at x exactly when x is the
integral fixed point of its affine map. No representative start
has to be found. -/
theorem seatBlock_repeats_iff_fixed (w : ℕ → Bool) (K x : ℕ) (hk : 0 < K) :
    (∀ i, (adaptiveOriginalSeat x i < adaptiveOriginalSeat x (i+1)) ↔ w (i%K) = true) ↔
      2^K*x = 3^(seatBlockOddCount w K)*x+seatBlockDefect w K := by
  have modulo (i : ℕ) : (K+i)%K = i%K := by
    rw [Nat.add_mod,Nat.mod_self,zero_add,Nat.mod_mod]
  constructor
  · intro repeatWord
    have back : TcIter K x = x := (forward_seat_order_period_iff_return x K).mp (fun i ↦ by
      rw [repeatWord (K+i),repeatWord i,modulo])
    have pre : ∀ i < K, TcIter i x%2 = (if w i then 1 else 0) := by
      intro i hi
      have h := repeatWord i
      rw [adaptiveOriginalSeat_rises_iff,Nat.mod_eq_of_lt hi] at h
      cases b : w i <;> simp [b] at h ⊢ <;> omega
    simpa only [back] using (seatBlock_affine_of_parity pre).2
  · intro eq
    have dvd : 2^K ∣ 3^(seatBlockOddCount w K)*x+seatBlockDefect w K := by
      rw [← eq]
      exact dvd_mul_right _ _
    have pref := (seatBlock_parity_iff_affine_divisible w x K).mpr dvd
    have ident := (seatBlock_affine_of_parity pref).2
    rw [← eq] at ident
    have back := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^K) ident
    have period := (forward_seat_order_period_iff_return x K).mpr back
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases h : i < K
      · rw [Nat.mod_eq_of_lt h,adaptiveOriginalSeat_rises_iff,pref i h]
        cases w i <;> decide
      · let j := i-K
        have eqi : i = K+j := by dsimp [j]; omega
        have step := ih j (by dsimp [j]; omega)
        have md : i%K = j%K := by rw [eqi,modulo]
        rw [md,eqi]
        exact (period j).trans step

/-- Direct checker from an arbitrary Boolean block. No Collatz iterates
or representative start are computed. -/
def seatBlockLoopStart (w : ℕ → Bool) (K : ℕ) : Option ℕ :=
  let A := 2^K
  let B := 3^(seatBlockOddCount w K)
  let C := seatBlockDefect w K
  if 0 < K ∧ B < A ∧ 0 < C ∧ (A-B) ∣ C then some (C/(A-B)) else none

/-- Evaluating the direct checker gives the unique positive integral
realization of the infinite repetition of that Boolean block. -/
theorem seatBlockLoopStart_eq_some_iff (w : ℕ → Bool) (K x : ℕ) (hk : 0 < K) :
    seatBlockLoopStart w K = some x ↔
      0 < x ∧ ∀ i, (adaptiveOriginalSeat x i < adaptiveOriginalSeat x (i+1)) ↔
        w (i%K) = true := by
  rw [seatBlock_repeats_iff_fixed w K x hk]
  let A := 2^K
  let B := 3^(seatBlockOddCount w K)
  let C := seatBlockDefect w K
  let D := A-B
  have sum (gap : B < A) : D+B = A := Nat.sub_add_cancel gap.le
  have dpos (gap : B < A) : 0 < D := by dsimp [D]; omega
  constructor
  · intro h
    change (if 0 < K ∧ B < A ∧ 0 < C ∧ D ∣ C then some (C/D) else none) = some x at h
    split at h
    · rename_i good
      obtain ⟨_,gap,cp,dvd⟩ := good
      have ex := Option.some.inj h
      have prod : D*x = C := by
        rw [← ex,mul_comm]
        exact Nat.div_mul_cancel dvd
      have pos : 0 < x := by
        by_contra! no
        have z : x = 0 := by omega
        simp [z] at prod
        omega
      refine ⟨pos,?_⟩
      change A*x = B*x+C
      rw [← sum gap,add_mul,prod,add_comm]
    · contradiction
  · rintro ⟨xp,fix⟩
    change A*x = B*x+C at fix
    have back : TcIter K x = x :=
      (forward_seat_order_period_iff_return x K).mp (by
        have word := (seatBlock_repeats_iff_fixed w K x hk).mpr fix
        intro i
        rw [word (K+i),word i,Nat.add_mod,Nat.mod_self,zero_add,Nat.mod_mod])
    have word := (seatBlock_repeats_iff_fixed w K x hk).mpr fix
    have count : oddCount K x = seatBlockOddCount w K := by
      apply (seatBlock_affine_of_parity (w := w) (K := K) (x := x) ?_).1
      intro i hi
      have h := word i
      rw [adaptiveOriginalSeat_rises_iff,Nat.mod_eq_of_lt hi] at h
      cases b : w i <;> simp [b] at h ⊢ <;> omega
    have gap := forward_return_odd_ratio_subcritical xp hk back
    rw [count] at gap
    change B < A at gap
    rw [← sum gap,add_mul] at fix
    have ex : D*x = C := by omega
    have cp : 0 < C := ex ▸ Nat.mul_pos (dpos gap) xp
    have dvd : D ∣ C := ⟨x,ex.symm⟩
    change (if 0 < K ∧ B < A ∧ 0 < C ∧ D ∣ C then some (C/D) else none) = some x
    rw [ite_eq_left ⟨hk,gap,cp,dvd⟩,← ex,Nat.mul_div_cancel_left _ (dpos gap)]

/-- Read the cyclic block starting at position J. -/
def seatBlockRotate (w : ℕ → Bool) (K J : ℕ) : ℕ → Bool :=
  fun i ↦ w ((J+i)%K)

/-- Rotating an accepted block is realized by advancing its unique start
by exactly the same number of accelerated steps. -/
theorem seatBlockLoopStart_rotate {w : ℕ → Bool} {K x : ℕ} (hk : 0 < K)
    (h : seatBlockLoopStart w K = some x) (J : ℕ) :
    seatBlockLoopStart (seatBlockRotate w K J) K = some (TcIter J x) := by
  obtain ⟨hp,word⟩ := (seatBlockLoopStart_eq_some_iff w K x hk).mp h
  apply (seatBlockLoopStart_eq_some_iff _ K _ hk).mpr
  refine ⟨?_,fun i ↦ ?_⟩
  · rw [TcIter_eq_citer]
    exact CycleMinimal.citer_pos x hp _
  · rw [← forward_seat_rise_restart,word,seatBlockRotate]
    have m : (J+i)%K = (J+i%K)%K := by rw [Nat.add_mod J i,Nat.add_mod J (i%K),Nat.mod_mod]

    rw [m]

/-- The pure Boolean checker exposes the two-bit success and the five-bit
failure without computing a representative or simulating an orbit. -/
theorem seatBlockLoopStart_alternating_examples :
    seatBlockDefect (fun i ↦ i%2 == 0) 5 = 37 ∧
    seatBlockLoopStart (fun i ↦ i%2 == 0) 2 = some 1 ∧
    seatBlockLoopStart (fun i ↦ i%2 == 0) 5 = none := by decide

/-- Passing or failing the direct test is invariant under a cyclic change
of the starting position: the inverse shift is K-(J mod K). -/
theorem seatBlockLoopStart_rotate_exists (w : ℕ → Bool) {K : ℕ} (hk : 0 < K) (J : ℕ) :
    (∃ x, seatBlockLoopStart (seatBlockRotate w K J) K = some x) ↔
      ∃ x, seatBlockLoopStart w K = some x := by
  constructor
  · rintro ⟨x,h⟩
    let L := K-(J%K)
    have g := seatBlockLoopStart_rotate hk h L
    obtain ⟨hp,word⟩ := (seatBlockLoopStart_eq_some_iff _ K _ hk).mp g
    refine ⟨TcIter L x,(seatBlockLoopStart_eq_some_iff w K _ hk).mpr ⟨hp,fun i ↦ ?_⟩⟩
    have step := word i
    simp only [seatBlockRotate,Nat.add_mod_mod] at step
    have tot : J%K+L = K := by dsimp [L]; have h := Nat.mod_lt J hk; omega
    rw [← Nat.mod_add_mod J K (L+i),← Nat.add_assoc,tot,Nat.add_mod_left] at step
    exact step
  · rintro ⟨x,h⟩
    exact ⟨TcIter J x,seatBlockLoopStart_rotate hk h J⟩

/-- When the input is read from actual original seats, the same checker
can operate either on the bits or on the positive representative. -/
theorem seatBlockLoopStart_agrees_with_prefix (x K : ℕ)
    (hx : 0 < x) (bound : x ≤ 2^K) (hk : 0 < K) :
    seatBlockLoopStart (fun i ↦ decide (adaptiveOriginalSeat x i < adaptiveOriginalSeat x (i+1))) K =
      seatPrefixLoopStart x K := by
  have same (y : ℕ) :
      seatBlockLoopStart (fun i ↦ decide (adaptiveOriginalSeat x i < adaptiveOriginalSeat x (i+1))) K =
        some y ↔ seatPrefixLoopStart x K = some y := by
    rw [seatBlockLoopStart_eq_some_iff _ K y hk,seatPrefixLoopStart_eq_some_iff hx bound hk]
    simp only [decide_eq_true_eq,RepeatsSeatPrefix]
  cases h : seatPrefixLoopStart x K with
  | none =>
    cases e : seatBlockLoopStart _ K with
    | none => rfl
    | some y => have a := (same y).mp e; rw [h] at a; contradiction
  | some y => exact (same y).mpr h

end ChainReading

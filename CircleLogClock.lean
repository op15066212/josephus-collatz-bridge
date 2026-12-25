import ShortcutClockBarrier

namespace ShortcutClockBarrier
open CollatzIterate

/-- Exact integer powers suffice to obstruct any rational symmetric clock
strictly below the slope certified by those powers. -/
theorem standard_clock_barrier_log2_of_pow (u v p q : Nat)
    (hu : 0 < u) (hq : 0 < q) (powers : (3:Nat)^u ≤ 2^v)
    (slope : p*(u+v) < 2*q*u) (bound : Nat) :
    ∃ n > bound, n % 2 = 1 ∧
      ∀ a ≤ p*n.log2/q, ∀ b ≤ p*n.log2/q, ∀ m < n, citer a n ≠ citer b m := by
  let k := bound+p+1
  let A := 2*(u*k)-1
  have uki : 0 < u*k := Nat.mul_pos hu (by dsimp [k]; omega)
  have half : (A+1)/2 = u*k := by dsimp [A]; omega
  let M := 2^(u*k+1)*3^(u*k)
  obtain ⟨r, hr, progression⟩ := standard_clock_barrier_progression A A
  change r < 2^((A+1)/2+1)*3^((A+1)/2) at hr
  change ∀ t, (r+2^((A+1)/2+1)*3^((A+1)/2)*t)%2 = 1 ∧
    ∀ a ≤ A, ∀ b ≤ A, ∀ m < r+2^((A+1)/2+1)*3^((A+1)/2)*t,
      citer a (r+2^((A+1)/2+1)*3^((A+1)/2)*t) ≠ citer b m at progression
  rw [half] at hr progression
  change r < M at hr
  let n := r+M
  have low : bound < n := by
    have mul : (2:Nat)^(u*k+1) ≤ M := by
      dsimp [M]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    have pow : u*k+1 < (2:Nat)^(u*k+1) := Nat.lt_two_pow_self
    have le : k ≤ u*k := Nat.le_mul_of_pos_left _ hu
    dsimp [n,k] at *
    omega
  have high : n < 2^((u+v)*k+2) := by
    have tri : (3:Nat)^(u*k) ≤ 2^(v*k) := by
      rw [pow_mul, pow_mul]
      exact Nat.pow_le_pow_left powers k
    have cap : M ≤ 2^((u+v)*k+1) := by
      calc
        M ≤ 2^(u*k+1)*2^(v*k) := Nat.mul_le_mul_left _ tri
        _ = 2^((u+v)*k+1) := by
          rw [← pow_add]
          exact congrArg (fun e : Nat => (2:Nat)^e) (by ring)
    rw [pow_succ]
    dsimp [n]
    omega
  have log : n.log2 < (u+v)*k+2 := (Nat.log2_lt (by omega : n ≠ 0)).mpr high
  have strict : p*n.log2 < q*(A+1) := by
    have le := Nat.mul_le_mul_left p (show n.log2 ≤ (u+v)*k+1 by omega)
    have gap := Nat.mul_le_mul_right k (Nat.succ_le_of_lt slope)
    have eqA : A+1 = 2*(u*k) := by dsimp [A]; omega
    rw [eqA]
    have kp : p < k := by dsimp [k]; omega
    calc
      p*n.log2 ≤ p*((u+v)*k+1) := le
      _ = (p*(u+v))*k+p := by ring
      _ < (p*(u+v)+1)*k := by rw [Nat.add_mul, Nat.one_mul]; omega
      _ ≤ (2*q*u)*k := gap
      _ = q*(2*(u*k)) := by ring
  have clock : p*n.log2/q ≤ A := by
    have lt : p*n.log2/q < A+1 := (Nat.div_lt_iff_lt_mul hq).mpr (by simpa [Nat.mul_comm] using strict)
    omega
  have avoid := progression 1
  simp only [Nat.mul_one] at avoid
  exact ⟨n,low,avoid.1,fun a ha b hb m hm => avoid.2 a (ha.trans clock) b (hb.trans clock) m hm⟩

theorem standard_clock_barrier_log2_27_35 (bound : Nat) :
    ∃ n > bound, n % 2 = 1 ∧
      ∀ a ≤ 27*n.log2/35, ∀ b ≤ 27*n.log2/35, ∀ m < n, citer a n ≠ citer b m :=
  standard_clock_barrier_log2_of_pow 34 54 27 35 (by decide) (by decide) (by norm_num) (by decide) bound

/-- The original three-quarter bound, retained as a corollary. -/
theorem standard_clock_barrier_log2_three_quarters (bound : Nat) :
    ∃ n > bound, n % 2 = 1 ∧
      ∀ a ≤ 3*n.log2/4, ∀ b ≤ 3*n.log2/4, ∀ m < n, citer a n ≠ citer b m :=
  standard_clock_barrier_log2_of_pow 5 8 3 4 (by decide) (by decide) (by norm_num) (by decide) bound

end ShortcutClockBarrier

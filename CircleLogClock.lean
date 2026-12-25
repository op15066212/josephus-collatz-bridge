import ShortcutClockBarrier

namespace ShortcutClockBarrier
open CollatzIterate

/-- A Euclidean division estimate with enough slack to absorb one log bit. -/
private theorem clock_fits (p q u h k ell : Nat) (hq : 0 < q)
    (hu : 0 < u*k) (hp : p < k) (hs : p*h < 2*q*u)
    (he : ell ≤ h*k+1) : p*ell/q ≤ 2*(u*k)-1 := by
  have gap := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hs)
  have strict : p*ell < (2*(u*k))*q := calc
    p*ell ≤ p*(h*k+1) := Nat.mul_le_mul_left _ he
    _ = (p*h)*k+p := by ring
    _ < (p*h+1)*k := by rw [Nat.add_mul, Nat.one_mul]; omega
    _ ≤ (2*q*u)*k := gap
    _ = (2*(u*k))*q := by ring
  have lt := (Nat.div_lt_iff_lt_mul hq).mpr strict
  omega

/-- The two standard clocks may have different rational slopes. -/
theorem standard_clock_barrier_log2_asymmetric (u w v p s q : Nat)
    (hu : 0 < u) (hw : 0 < w) (hq : 0 < q) (powers : (3:Nat)^w ≤ 2^v)
    (left : p*(u+v) < 2*q*u) (right : s*(u+v) < 2*q*w) (bound : Nat) :
    ∃ n > bound, n % 2 = 1 ∧
      ∀ a ≤ p*n.log2/q, ∀ b ≤ s*n.log2/q, ∀ m < n, citer a n ≠ citer b m := by
  let k := bound+p+s+1
  let A := 2*(u*k)-1
  let B := 2*(w*k)-1
  have hk : 0 < k := by dsimp [k]; omega
  have up : 0 < u*k := Nat.mul_pos hu hk
  have wp : 0 < w*k := Nat.mul_pos hw hk
  have ha : (A+1)/2 = u*k := by dsimp [A]; omega
  have hb : (B+1)/2 = w*k := by dsimp [B]; omega
  let M := 2^(u*k+1)*3^(w*k)
  obtain ⟨r, hr, progression⟩ := standard_clock_barrier_progression A B
  change r < 2^((A+1)/2+1)*3^((B+1)/2) at hr
  change ∀ t, (r+2^((A+1)/2+1)*3^((B+1)/2)*t)%2 = 1 ∧
    ∀ a ≤ A, ∀ b ≤ B, ∀ m < r+2^((A+1)/2+1)*3^((B+1)/2)*t,
      citer a (r+2^((A+1)/2+1)*3^((B+1)/2)*t) ≠ citer b m at progression
  rw [ha,hb] at hr progression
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
    have tri : (3:Nat)^(w*k) ≤ 2^(v*k) := by
      rw [pow_mul,pow_mul]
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
  have lg : n.log2 ≤ (u+v)*k+1 := by
    have lt := (Nat.log2_lt (by omega : n ≠ 0)).mpr high
    omega
  have ca : p*n.log2/q ≤ A := clock_fits p q u (u+v) k n.log2 hq up (by dsimp [k]; omega) left lg
  have cb : s*n.log2/q ≤ B := clock_fits s q w (u+v) k n.log2 hq wp (by dsimp [k]; omega) right lg
  have avoid := progression 1
  simp only [Nat.mul_one] at avoid
  exact ⟨n,low,avoid.1,fun a h1 b h2 m hm => avoid.2 a (h1.trans ca) b (h2.trans cb) m hm⟩

/-- A full binary logarithm on the source side is insufficient when
paired with only three-fifths of the binary logarithm on the competing side. -/
theorem standard_clock_barrier_log2_1_three_fifths (bound : Nat) :
    ∃ n > bound, n % 2 = 1 ∧
      ∀ a ≤ n.log2, ∀ b ≤ 3*n.log2/5, ∀ m < n, citer a n ≠ citer b m := by
  simpa using standard_clock_barrier_log2_asymmetric 17 10 16 5 3 5
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) bound

/-- Equal exponents recover the symmetric budget. -/
theorem standard_clock_barrier_log2_of_pow (u v p q : Nat)
    (hu : 0 < u) (hq : 0 < q) (powers : (3:Nat)^u ≤ 2^v)
    (slope : p*(u+v) < 2*q*u) (bound : Nat) :
    ∃ n > bound, n % 2 = 1 ∧
      ∀ a ≤ p*n.log2/q, ∀ b ≤ p*n.log2/q, ∀ m < n, citer a n ≠ citer b m :=
  standard_clock_barrier_log2_asymmetric u u v p p q hu hu hq powers slope slope bound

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

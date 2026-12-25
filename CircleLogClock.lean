import ShortcutClockBarrier

namespace ShortcutClockBarrier
open CollatzIterate

/-- Even simultaneous clocks growing as three quarters of the binary logarithm
of the larger seed fail to find a smaller seed at arbitrarily large odd inputs. -/
theorem standard_clock_barrier_log2_three_quarters (bound : Nat) :
    ∃ n > bound, n % 2 = 1 ∧
      ∀ a ≤ 3*n.log2/4, ∀ b ≤ 3*n.log2/4, ∀ m < n, citer a n ≠ citer b m := by
  let k := bound+7
  let A := 10*k-1
  have half : (A+1)/2 = 5*k := by dsimp [A]; omega
  let M := 2^(5*k+1)*3^(5*k)
  obtain ⟨r, hr, progression⟩ := standard_clock_barrier_progression A A
  change r < 2^((A+1)/2+1)*3^((A+1)/2) at hr
  change ∀ q, (r+2^((A+1)/2+1)*3^((A+1)/2)*q)%2 = 1 ∧
    ∀ a ≤ A, ∀ b ≤ A, ∀ m < r+2^((A+1)/2+1)*3^((A+1)/2)*q,
      citer a (r+2^((A+1)/2+1)*3^((A+1)/2)*q) ≠ citer b m at progression
  rw [half] at hr progression
  change r < M at hr
  let n := r+M
  have low : bound < n := by
    have mul : (2:Nat)^(5*k+1) ≤ M := by
      dsimp [M]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    have pow : 5*k+1 < (2:Nat)^(5*k+1) := Nat.lt_two_pow_self
    dsimp [n, k] at *
    omega
  have high : n < 2^(13*k+2) := by
    have tri : (3:Nat)^(5*k) ≤ 2^(8*k) := by
      rw [pow_mul, pow_mul]
      exact Nat.pow_le_pow_left (by decide) k
    have cap : M ≤ 2^(13*k+1) := by
      calc
        M ≤ 2^(5*k+1)*2^(8*k) := Nat.mul_le_mul_left _ tri
        _ = 2^(13*k+1) := by rw [← pow_add]; congr 1; omega
    rw [pow_succ]
    dsimp [n]
    omega
  have log : n.log2 < 13*k+2 := (Nat.log2_lt (by omega : n ≠ 0)).mpr high
  have clock : 3*n.log2/4 ≤ A := by dsimp [A,k] at *; omega
  have avoid := progression 1
  simp only [Nat.mul_one] at avoid
  exact ⟨n,low,avoid.1,fun a ha b hb m hm => avoid.2 a (ha.trans clock) b (hb.trans clock) m hm⟩

end ShortcutClockBarrier

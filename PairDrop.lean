import PairedDescent
import WindowJosephus

open CollatzIterate JnextC CollatzBridgeNoMeet PairedDescent
namespace PairDrop

/-- 同步 k 对后再折半 a 次。两个端点不等式给出整条等差数列的首次下降证书。 -/
theorem sync_first_drop {k a x v : ℕ} (pos : 0 < x) (sync : 2^k ∣ x+1)
    (endpt : jiter k x = 2^a*v) (base : v < x ∧ x ≤ 2*v)
    (slope : 3^k ≤ 2^(k+a) ∧ 2^(k+a) ≤ 2*3^k) (t : ℕ) :
    FirstDrop (2^(k+a)*t+x) (2*k+a) ∧
    citer (2*k+a) (2^(k+a)*t+x) = 3^k*t+v := by
  let n := 2^(k+a)*t+x
  have hn : 0 < n := by unfold n; omega
  have hd : 2^k ∣ n+1 := by
    obtain ⟨u, hu⟩ := sync
    refine ⟨2^a*t+u, ?_⟩
    unfold n
    rw [Nat.add_assoc, hu, Nat.pow_add, Nat.mul_assoc, Nat.mul_add]
  have h : citer (2*k) n = 2^a*(3^k*t+v) := by
    rw [← jiter_eq_citer_two_mul_of_dvd k n hd]
    unfold n
    rw [Nat.pow_add, Nat.mul_assoc, jiter_add_modulus_mul, endpt]
    ring
  have hv : 3^k*t+v < n ∧ n ≤ 2*(3^k*t+v) := by
    have low := Nat.mul_le_mul_right t slope.1
    have high := Nat.mul_le_mul_right t slope.2
    rw [Nat.mul_assoc] at high
    unfold n
    omega
  exact ⟨halving_suffix n (2*k) a _ (fun i hi => prefix_ge k n i hn hd hi) h hv,
    citer_even_suffix n (2*k) a _ h⟩

/-- 只需模 32 余 23。第八步首次低于原起点。 -/
theorem first_drop_23_mod32 (t : ℕ) :
    FirstDrop (32*t+23) 8 ∧ citer 8 (32*t+23) = 27*t+20 := by
  exact sync_first_drop (k := 3) (a := 2) (x := 23) (v := 20)
    (by decide) (by decide) (by decide) (by decide) (by decide) t

/-- 同步三对并不能单独推出首次下降：另一支的端点反而更大。 -/
theorem other_branch (t : ℕ) :
    citer 8 (32*t+7) = 162*t+40 := by
  have h := odd_prefix_halving_lift 3 1 1 13 (2*t) (by decide) (by decide) (by decide)
  norm_num [← Nat.mul_assoc] at h
  change collatz (citer 7 (32*t+7)) = _
  rw [h, collatz_odd (by omega)]
  omega

/-- 模 32 余 23 时，恰好同步三对。 -/
theorem sync_mod32 (t : ℕ) :
    (∀ i ≤ 3, jiter i (32*t+23) = citer (2*i) (32*t+23)) ∧
    jiter 4 (32*t+23) ≠ citer 8 (32*t+23) := by
  apply (OrbitMass.PrimitiveWindows.first_mismatch_iff (k := 3) (by omega : 0 < 32*t+23)).mpr
  norm_num
  omega

/-- 同步三对且第四对失配的起点，恰有哪些在第八步首次下降？ -/
theorem fourth_pair_iff (x : ℕ) (pos : 0 < x)
    (sync : ∀ i ≤ 3, jiter i x = citer (2*i) x)
    (miss : jiter 4 x ≠ citer 8 x) :
    FirstDrop x 8 ↔ x % 32 = 23 := by
  have h := (OrbitMass.PrimitiveWindows.first_mismatch_iff (k := 3) pos).mp ⟨sync, miss⟩
  norm_num at h
  constructor
  · intro hd
    by_contra ne
    have e : x = 32*(x/32)+7 := (by omega)
    have g := other_branch (x/32)
    rw [← e] at g
    have := hd.1
    omega
  · intro hx
    have e : x = 32*(x/32)+23 := (by omega)
    have g := (first_drop_23_mod32 (x/32)).1
    rwa [← e] at g

/-- 比较同步段的端点与起点。 -/
theorem fourfold {x k : ℕ} (long : 4 ≤ k) (sync : 2^k ∣ x+1) :
    4*x < citer (2*k) x := by
  have slope : ∀ j : ℕ, 4 ≤ j → 5*2^j ≤ 3^j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j _ ih =>
      rw [Nat.pow_succ, Nat.pow_succ]
      omega
  obtain ⟨q, eq⟩ := sync
  have h := citer_two_mul_odd_residue_quotient k x q ⟨q, eq⟩ eq
  have le := Nat.mul_le_mul_right q (slope k long)
  rw [Nat.mul_assoc, ← eq, ← h] at le
  omega

/-- 同步四对后，下一对的两步都不能跌破起点。 -/
theorem long_prefix {x k : ℕ} (pos : 0 < x) (long : 4 ≤ k) (sync : 2^k ∣ x+1) :
    ∀ i ≤ 2*k+2, x ≤ citer i x := by
  have h := fourfold long sync
  have half : ∀ n, n ≤ 2 * collatz n := by
    intro n
    unfold collatz
    split <;> omega
  intro i hi
  by_cases small : i ≤ 2*k
  · exact prefix_ge k x i pos sync small
  have ha := half (citer (2*k) x)
  have hb := half (collatz (citer (2*k) x))
  rcases (show i = 2*k+1 ∨ i = 2*k+2 by omega) with rfl | rfl
  · change x ≤ collatz (citer (2*k) x)
    omega
  · change x ≤ collatz (collatz (citer (2*k) x))
    omega

/-- 同步两对后的第六步。 -/
theorem third_pair_iff {x : ℕ} (h : x % 8 = 3) :
    FirstDrop x 6 ↔ x % 16 = 3 := by
  constructor
  · intro drop
    by_contra bad
    have e : x = 16*(x/16)+11 := by omega
    have high : x ≤ citer 6 x := by
      have end4 := citer_two_mul_odd_residue_quotient 2 x (4*(x/16)+3)
        (by norm_num; omega) (by norm_num; omega)
      norm_num at end4
      change x ≤ collatz (collatz (citer 4 x))
      rw [collatz_even (n := citer 4 x) (by omega), collatz_odd (by omega)]
      omega
    exact (Nat.not_lt_of_ge high) drop.1
  · intro m
    have g := (sync_first_drop (k := 2) (a := 2) (x := 3) (v := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (x/16)).1
    norm_num at g
    rwa [show 16*(x/16)+3 = x by omega] at g

/-- 首次失配这一对的两步：哪一步会首次低于正起点？
    k 是失配之前同步的完整对数，允许为零。 -/
theorem mismatch_drop_iff {x k : ℕ} (pos : 0 < x)
    (sync : ∀ i ≤ k, jiter i x = citer (2*i) x)
    (miss : jiter (k+1) x ≠ citer (2*(k+1)) x) :
    (FirstDrop x (2*k+1) ↔ k ≤ 1 ∧ 1 < x) ∧
    (FirstDrop x (2*k+2) ↔
      (k = 2 ∧ x % 16 = 3) ∨ (k = 3 ∧ x % 32 = 23)) := by
  have hd := (OrbitMass.PrimitiveWindows.first_mismatch_iff pos).mp ⟨sync, miss⟩
  have exclude : FirstDrop x (2*k+1) → ¬ FirstDrop x (2*k+2) :=
    fun one two => (Nat.not_lt_of_ge (two.2 _ (by omega))) one.1
  have half : ∀ n, n ≤ 2 * collatz n := by
    intro n
    unfold collatz
    split <;> omega
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with rfl | rfl | rfl | rfl | long
  · norm_num at hd
    have drop : FirstDrop x 1 := by
      constructor
      · change collatz x < x
        rw [collatz_even (by omega)]
        omega
      · intro i hi
        rw [show i = 0 by omega]
        exact Nat.le_refl _
    exact ⟨iff_of_true drop (by omega), iff_of_false (exclude drop) (by omega)⟩
  · norm_num at hd
    by_cases h1 : x = 1
    · subst x
      simp [FirstDrop, citer, collatz]
    have eq : x = 4*(x/4)+1 := by omega
    have drop := (sync_first_drop (k := 1) (a := 1) (x := 5) (v := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (x/4-1)).1
    norm_num at drop
    rw [show 4*(x/4-1)+5 = x by omega] at drop
    exact ⟨iff_of_true drop (by omega), iff_of_false (exclude drop) (by omega)⟩
  · obtain ⟨q, eq⟩ := hd.1
    have h := citer_two_mul_odd_residue_quotient 2 x q ⟨q, eq⟩ eq
    have lo := half (citer 4 x)
    norm_num at hd h eq
    have no : ¬ FirstDrop x 5 := fun d => by
      have high : x ≤ collatz (citer 4 x) := by omega
      exact (Nat.not_lt_of_ge high) d.1
    norm_num
    exact ⟨no, third_pair_iff (by omega)⟩
  · obtain ⟨q, eq⟩ := hd.1
    have h := citer_two_mul_odd_residue_quotient 3 x q ⟨q, eq⟩ eq
    have lo := half (citer 6 x)
    norm_num at h eq
    have no : ¬ FirstDrop x 7 := fun d => by
      have high : x ≤ collatz (citer 6 x) := by omega
      exact (Nat.not_lt_of_ge high) d.1
    norm_num
    exact ⟨no, fourth_pair_iff x pos sync miss⟩
  · have safe := long_prefix pos long hd.1
    exact ⟨iff_of_false (fun d => (Nat.not_lt_of_ge (safe _ (by omega))) d.1) (by omega),
      iff_of_false (fun d => (Nat.not_lt_of_ge (safe _ (by omega))) d.1) (by omega)⟩

/-- 略去同步对数：除起点 1 外，只有五个模 32 类错过首个失配对。 -/
theorem five_exceptions {x k : ℕ} (pos : 0 < x)
    (sync : ∀ i ≤ k, jiter i x = citer (2*i) x)
    (miss : jiter (k+1) x ≠ citer (2*(k+1)) x) :
    (¬ FirstDrop x (2*k+1) ∧ ¬ FirstDrop x (2*k+2)) ↔
    x = 1 ∨ x % 32 = 7 ∨ x % 32 = 11 ∨ x % 32 = 15 ∨
      x % 32 = 27 ∨ x % 32 = 31 := by
  have h := mismatch_drop_iff pos sync miss
  rw [h.1, h.2]
  have hd := (OrbitMass.PrimitiveWindows.first_mismatch_iff pos).mp ⟨sync, miss⟩
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with rfl | rfl | rfl | rfl | long
  · norm_num at hd
    omega
  · norm_num at hd
    omega
  · norm_num at hd
    omega
  · norm_num at hd
    omega
  · have d : (2:ℕ)^4 ∣ x+1 := dvd_trans (Nat.pow_dvd_pow 2 long) hd.1
    norm_num at d
    omega

end PairDrop

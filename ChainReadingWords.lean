import ChainReading

/-! 有限奇轮标签字的精确起点余类。 -/
namespace ChainReading
private theorem count_eq_of_modEq {x y u v k l : ℕ}
    (a : NextWithOddCount x y k) (b : NextWithOddCount u v l)
    (hm : x ≡ u [MOD 2^(k+2)]) : l = k := by
  have xe := a.2.1
  have ue := b.2.1
  have hm' : 2 * (x/2) ≡ 2 * (u/2) [MOD 2 * 2^(k+1)] := by
    rwa [show 2*(x/2) = x by omega, show 2*(u/2) = u by omega, ← Nat.pow_succ']
  have e := (Nat.ModEq.mul_left_cancel' (by decide : (2:ℕ) ≠ 0) hm').add_right 1
  have aeq := nextWithOddCount_eq_factorization a
  have beq := nextWithOddCount_eq_factorization b
  have hk (r : ℕ) : 2^r ∣ x/2+1 ↔ r ≤ (x/2+1).factorization 2 :=
    Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 2) (by omega : x/2+1 ≠ 0)
  have hl (r : ℕ) : 2^r ∣ u/2+1 ↔ r ≤ (u/2+1).factorization 2 :=
    Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 2) (by omega : u/2+1 ≠ 0)
  have lo : k ≤ l := by
    rw [beq]
    apply (hl k).mp
    exact (e.dvd_iff (Nat.pow_dvd_pow 2 (by omega : k ≤ k+1))).mp ((hk k).mpr aeq.le)
  have hi : ¬ k+1 ≤ l := by
    intro h
    have d : 2^(k+1) ∣ u/2+1 := (hl (k+1)).mpr (by omega)
    have := (hk (k+1)).mp ((e.dvd_iff (dvd_refl _)).mpr d)
    omega
  omega

private theorem odd_label_target_modEq {x y u v k m : ℕ}
    (a : NextWithOddCount x y k) (b : NextWithOddCount u v k)
    (hm : x ≡ u [MOD 2^(k+1+m)]) : y ≡ v [MOD 2^m] := by
  obtain ⟨q, hq⟩ := Nat.modEq_iff_dvd.mp hm
  have eq := same_odd_count_affine_difference a b
  push_cast at hq
  rw [hq, pow_add (2 : ℤ) (k+1) m] at eq
  have z : (v : ℤ) - y = 2^m * (3^k * q) := by
    apply mul_left_cancel₀ (show (2 : ℤ)^(k+1) ≠ 0 by positivity)
    rw [eq]; ring
  apply Nat.modEq_iff_dvd.mpr
  exact ⟨3^k * q, by push_cast; exact z⟩

/-- 给正偶数的有限折半轨道逐边贴上奇轮次数。空字不作限制。 -/
def HasOddLabelWord : List ℕ → ℕ → Prop
  | [], _ => True
  | k :: w, x => ∃ y, NextWithOddCount x y k ∧ HasOddLabelWord w y

/-- 一段标签的加速时钟；精确起点余类还需末点的一个偶性位。 -/
def oddLabelWordClock (w : List ℕ) : ℕ := (w.map (· + 1)).sum

private theorem oddLabelWordClock_cons (k : ℕ) (w : List ℕ) :
    oddLabelWordClock (k :: w) = k+1+oddLabelWordClock w := rfl

private theorem hasOddLabelWord_lift (w : List ℕ) {x u : ℕ}
    (a : HasOddLabelWord w x) (up : 0 < u)
    (hm : x ≡ u [MOD 2^(oddLabelWordClock w+1)]) : HasOddLabelWord w u := by
  induction w generalizing x u with
  | nil => trivial
  | cons k w ih =>
    obtain ⟨y, a, tail⟩ := a
    rw [oddLabelWordClock_cons] at hm
    have hm' : x ≡ u [MOD 2^(k+2)] := hm.of_dvd (Nat.pow_dvd_pow 2 (by omega))
    have he : x ≡ u [MOD 2] := hm'.of_dvd (show 2 ∣ 2^(k+2) by
      simpa only [pow_one] using Nat.pow_dvd_pow 2 (by omega : 1 ≤ k+2))
    change x % 2 = u % 2 at he
    have ue : u % 2 = 0 := he.symm.trans a.2.1
    obtain ⟨v, edge⟩ := next_exists up ue
    obtain ⟨l, b⟩ := next_iff_exists_odd_count.mp edge
    have e := count_eq_of_modEq a b hm'
    subst l
    have step : y ≡ v [MOD 2^(oddLabelWordClock w+1)] :=
      odd_label_target_modEq a b (by simpa only [Nat.add_assoc] using hm)
    have hv : 0 < v := by
      obtain ⟨_, _, _, h⟩ := nextWithOddCount_iff_affine.mp b
      by_contra! notpos
      have zero : v = 0 := by omega
      have bound : 2^k ≤ 3^k := Nat.pow_le_pow_left (by decide) _
      have q : 1 < u/2+1 := by omega
      have hh : 3^k * 1 < 3^k*(u/2+1) := Nat.mul_lt_mul_of_pos_left q (by positivity)
      simp only [mul_one] at hh
      simp only [zero, zero_add, mul_one] at h
      omega
    exact ⟨v, b, ih tail hv step⟩

private theorem odd_label_source_modEq {x y u v k m : ℕ}
    (a : NextWithOddCount x y k) (b : NextWithOddCount u v k)
    (hm : y ≡ v [MOD 2^m]) : x ≡ u [MOD 2^(k+1+m)] := by
  obtain ⟨q, hq⟩ := Nat.modEq_iff_dvd.mp hm
  have eq := same_odd_count_affine_difference a b
  push_cast at hq
  rw [hq, ← mul_assoc, ← pow_add] at eq
  have hdiv : (2 : ℤ)^(k+1+m) ∣ (3 : ℤ)^k * ((u : ℤ) - x) := ⟨q, eq.symm⟩
  have hd := Int.natAbs_dvd_natAbs.mpr hdiv
  have h₂ : (2 : ℤ).natAbs = 2 := rfl
  have h₃ : (3 : ℤ).natAbs = 3 := rfl
  simp only [Int.natAbs_mul, Int.natAbs_pow, h₂, h₃] at hd
  have cop : Nat.Coprime (2^(k+1+m)) (3^k) :=
    ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have div := cop.dvd_of_dvd_mul_left hd
  apply Nat.modEq_iff_dvd.mpr
  apply Int.natAbs_dvd_natAbs.mp
  have castTwo : ((2 : ℕ) : ℤ).natAbs = 2 := rfl
  simpa only [Int.natCast_pow, Int.natAbs_pow, castTwo] using div

private theorem hasOddLabelWord_modEq (w : List ℕ) {x u : ℕ}
    (xe : x % 2 = 0) (ue : u % 2 = 0)
    (a : HasOddLabelWord w x) (b : HasOddLabelWord w u) :
    x ≡ u [MOD 2^(oddLabelWordClock w+1)] := by
  induction w generalizing x u with
  | nil =>
    change x % 2 = u % 2
    exact xe.trans ue.symm
  | cons k w ih =>
    obtain ⟨y, a, tail⟩ := a
    obtain ⟨v, b, tail'⟩ := b
    rw [oddLabelWordClock_cons, Nat.add_assoc]
    exact odd_label_source_modEq a b (ih a.2.2.1 b.2.2.1 tail tail')

/-- 在正偶数上，任一已实现的标签字恰好对应一个余类。 -/
theorem hasOddLabelWord_iff_modEq (w : List ℕ) {x u : ℕ}
    (xe : x % 2 = 0) (ue : u % 2 = 0) (up : 0 < u)
    (a : HasOddLabelWord w x) :
    HasOddLabelWord w u ↔ x ≡ u [MOD 2^(oddLabelWordClock w+1)] :=
  ⟨hasOddLabelWord_modEq w xe ue a, hasOddLabelWord_lift w a up⟩
/-- 单标签 [1] 的实例：模 8 精确；模 4 不能区分起点 2 和 6。 -/
example : HasOddLabelWord [1] 2 ∧ ¬ HasOddLabelWord [1] 6 := by
  have a : HasOddLabelWord [1] 2 :=
    ⟨2, nextWithOddCount_iff_affine.mpr (by decide), trivial⟩
  exact ⟨a, fun b ↦ (by decide : ¬ (2 ≡ 6 [MOD 8]))
    ((hasOddLabelWord_iff_modEq [1] rfl rfl (by decide) a).mp b)⟩

end ChainReading

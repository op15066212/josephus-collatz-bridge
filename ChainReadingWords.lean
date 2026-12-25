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

/-- 总加速步数就是折半边数加上边内奇轮的总次数。 -/
theorem oddLabelWordClock_eq_length_add_sum (w : List ℕ) :
    oddLabelWordClock w = w.length + w.sum := by
  induction w with
  | nil => rfl
  | cons k w ih =>
    change k+1+oddLabelWordClock w = w.length+1+(k+w.sum)
    omega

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

/-- 每个有限标签字都有一个正偶实现。 -/
theorem exists_hasOddLabelWord (w : List ℕ) : ∃ x, 0 < x ∧ x % 2 = 0 ∧ HasOddLabelWord w x := by
  induction w with
  | nil => exact ⟨2, by decide, rfl, trivial⟩
  | cons k w ih =>
    obtain ⟨y, _, ye, hw⟩ := ih
    let m := 2^(oddLabelWordClock w+1)
    let n := 3^k
    have hm : 0 < m := by dsimp [m]; positivity
    have hn : 0 < n := by dsimp [n]; positivity
    have cop : m.Coprime n := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
    obtain ⟨z, zy, zn⟩ := Nat.chineseRemainder cop y (n-1)
    let v := z + n*m
    have vy : v ≡ y [MOD m] := by
      have block : n*m ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left m n)
      simpa only [add_zero] using zy.add block
    have vn : v ≡ n-1 [MOD n] := by
      have block : n*m ≡ 0 [MOD n] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right n m)
      simpa only [add_zero] using zn.add block
    have evenMod : 2 ∣ m := by
      dsimp [m]
      simpa only [pow_one] using Nat.pow_dvd_pow 2 (by omega : 1 ≤ oddLabelWordClock w+1)
    have ve : v % 2 = 0 := by
      have h := vy.of_dvd evenMod
      change v % 2 = y % 2 at h
      exact h.trans ye
    have hv : 0 < v := by dsimp [v]; positivity
    have dvs : n ∣ v+1 := by
      apply Nat.modEq_zero_iff_dvd.mp
      have h := vn.add_right 1
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
      exact h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl n))
    obtain ⟨q, eq⟩ := dvs
    have ht : 1 < 2^k * q := by
      have positive : q ≠ 0 := by intro hz; simp [hz] at eq
      by_cases hk : k = 0
      · subst k; simp [n] at eq; simp; omega
      · have two : 2 ≤ 2^k := by
          simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ k)
        have ge := Nat.le_mul_of_pos_right (2^k) (Nat.pos_of_ne_zero positive)
        omega
    let x := 2 * (2^k * q - 1)
    have xp : 0 < x := by dsimp [x]; omega
    have xe : x % 2 = 0 := by dsimp [x]; omega
    have a : NextWithOddCount x v k := by
      refine nextWithOddCount_iff_affine.mpr ⟨xp, xe, ve, ?_⟩
      have hx : x/2+1 = 2^k*q := by dsimp [x]; omega
      rw [eq,hx]; dsimp [n]; ring
    exact ⟨x, xp, xe, v, a, (hasOddLabelWord_iff_modEq w ye ve hv hw).mpr vy.symm⟩

/-- 不必预先给出见证：每个有限标签字都定义非空的正偶起点余类。 -/
theorem oddLabelWord_exact_class (w : List ℕ) :
    ∃ x, 0 < x ∧ x % 2 = 0 ∧ ∀ u, 0 < u → u % 2 = 0 →
      (HasOddLabelWord w u ↔ x ≡ u [MOD 2^(oddLabelWordClock w+1)]) := by
  obtain ⟨x, xp, xe, a⟩ := exists_hasOddLabelWord w
  exact ⟨x, xp, xe, fun u up ue ↦ hasOddLabelWord_iff_modEq w xe ue up a⟩

/-- 每一条标签 0 的折半边就是一次单独除以 2。 -/
private theorem zeroWord_start_eq (v : ℕ → ℕ) (n : ℕ)
    (h : ∀ i < n, NextWithOddCount (v i) (v (i+1)) 0) : v 0 = 2^n * v n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := ih (fun i hi ↦ h i (by omega))
    obtain ⟨_, even, _, e⟩ := nextWithOddCount_iff_affine.mp (h n (by omega))
    have b : v n = 2 * v (n+1) := by
      simp at e
      omega
    rw [a, b, Nat.pow_succ, mul_assoc]

/-- 无限零字不能实现，虽然任意有限前缀都有正偶实现。 -/
theorem no_infinite_zero_odd_labels (v : ℕ → ℕ) :
    ¬ (∀ i, NextWithOddCount (v i) (v (i+1)) 0) := by
  intro h
  have e := zeroWord_start_eq v (v 0) (fun i _ ↦ h i)
  have p := (h (v 0)).1
  have le : 2^(v 0) ≤ 2^(v 0) * v (v 0) := Nat.le_mul_of_pos_right _ p
  exact (Nat.not_lt_of_ge (le.trans_eq e.symm)) (Nat.lt_two_pow_self (n := v 0))

/-- 前 n 个逐边标签。 -/
def oddLabelPrefix (label : ℕ → ℕ) (n : ℕ) : List ℕ := List.ofFn (fun i : Fin n ↦ label i)

private theorem oddLabelPrefix_succ (label : ℕ → ℕ) (n : ℕ) :
    oddLabelPrefix label (n+1) = label 0 :: oddLabelPrefix (fun i ↦ label (i+1)) n := by
  simp [oddLabelPrefix, List.ofFn_succ, Fin.val_succ]

private theorem hasOddLabelPrefix_mono (label : ℕ → ℕ) (n : ℕ) {x : ℕ}
    (h : HasOddLabelWord (oddLabelPrefix label (n+1)) x) :
    HasOddLabelWord (oddLabelPrefix label n) x := by
  induction n generalizing label x with
  | zero => trivial
  | succ n ih =>
    rw [oddLabelPrefix_succ] at h ⊢
    obtain ⟨y, a, b⟩ := h
    exact ⟨y, a, ih _ b⟩

private theorem all_prefixes_step {label : ℕ → ℕ} {x : ℕ}
    (h : ∀ n, HasOddLabelWord (oddLabelPrefix label n) x) :
    ∃ y, NextWithOddCount x y (label 0) ∧
      ∀ n, HasOddLabelWord (oddLabelPrefix (fun i ↦ label (i+1)) n) y := by
  have h1 := h 1
  rw [show 1 = 0+1 by decide, oddLabelPrefix_succ] at h1
  obtain ⟨y, a, _⟩ := h1
  refine ⟨y, a, fun n ↦ ?_⟩
  have hn := h (n+1)
  rw [oddLabelPrefix_succ] at hn
  obtain ⟨z, b, tail⟩ := hn
  have eq : z = y := next_unique (next_iff_exists_odd_count.mpr ⟨_, b⟩)
    (next_iff_exists_odd_count.mpr ⟨_, a⟩)
  rwa [eq] at tail

/-- 要求每个前缀由同一起点实现，恰好给出一个无限正整数轨道。 -/
theorem all_prefixes_iff_infinite_odd_labels (label : ℕ → ℕ) (x : ℕ) :
    (∀ n, HasOddLabelWord (oddLabelPrefix label n) x) ↔
    ∃ v : ℕ → ℕ, v 0 = x ∧ ∀ i, NextWithOddCount (v i) (v (i+1)) (label i) := by
  constructor
  · intro h
    let S (i : ℕ) := {y : ℕ // ∀ n, HasOddLabelWord (oddLabelPrefix (fun j ↦ label (i+j)) n) y}
    have step (i : ℕ) (y : S i) : ∃ z : S (i+1), NextWithOddCount y.val z.val (label i) := by
      obtain ⟨z, a, b⟩ := all_prefixes_step y.property
      refine ⟨⟨z, fun n ↦ ?_⟩, ?_⟩
      · have e : (fun j : ℕ ↦ label (i+(j+1))) = (fun j : ℕ ↦ label (i+1+j)) := by
          funext j
          congr 1
          omega
        have hn := b n
        rw [e] at hn
        exact hn
      · simpa only [Nat.add_zero] using a
    let base : S 0 := ⟨x, by simpa only [Nat.zero_add] using h⟩
    let orbit : (i : ℕ) → S i := Nat.rec base (fun i y ↦ Classical.choose (step i y))
    exact ⟨fun i ↦ (orbit i).val, rfl, fun i ↦ Classical.choose_spec (step i (orbit i))⟩
  · rintro ⟨v, hx, edges⟩ n
    have block (i : ℕ) : HasOddLabelWord (oddLabelPrefix (fun j ↦ label (i+j)) n) (v i) := by
      induction n generalizing i with
      | zero => trivial
      | succ n ih =>
        rw [oddLabelPrefix_succ]
        refine ⟨v (i+1), by simpa only [Nat.add_zero] using edges i, ?_⟩
        have e : (fun j : ℕ ↦ label (i+1+j)) = (fun j : ℕ ↦ label (i+(j+1))) := by
          funext j
          congr 1
          omega
        have hn := ih (i+1)
        rw [e] at hn
        exact hn
    simpa only [Nat.zero_add, hx] using block 0

private theorem leastOddPrefix_exists (label : ℕ → ℕ) (n : ℕ) :
    ∃ x, 0 < x ∧ x % 2 = 0 ∧ HasOddLabelWord (oddLabelPrefix label n) x :=
  exists_hasOddLabelWord _

/-- 第 n 个有限前缀的最小正偶实现。 -/
noncomputable def leastOddPrefixStart (label : ℕ → ℕ) (n : ℕ) : ℕ := by
  classical
  exact Nat.find (leastOddPrefix_exists label n)

private theorem leastOddPrefixStart_valid (label : ℕ → ℕ) (n : ℕ) :
    0 < leastOddPrefixStart label n ∧ leastOddPrefixStart label n % 2 = 0 ∧
      HasOddLabelWord (oddLabelPrefix label n) (leastOddPrefixStart label n) := by
  classical
  exact Nat.find_spec (leastOddPrefix_exists label n)

private theorem leastOddPrefixStart_le (label : ℕ → ℕ) {n x : ℕ}
    (h : 0 < x ∧ x % 2 = 0 ∧ HasOddLabelWord (oddLabelPrefix label n) x) :
    leastOddPrefixStart label n ≤ x := by
  classical
  exact Nat.find_min' (leastOddPrefix_exists label n) h

/-- 延长标签前缀只会缩小候选集合，因而最小见证单调。 -/
theorem leastOddPrefixStart_monotone (label : ℕ → ℕ) : Monotone (leastOddPrefixStart label) := by
  apply monotone_nat_of_le_succ
  intro n
  obtain ⟨hp, he, h⟩ := leastOddPrefixStart_valid label (n+1)
  exact leastOddPrefixStart_le label ⟨hp, he, hasOddLabelPrefix_mono label n h⟩

/-- 最小正偶起点不超过该前缀的余类模数。 -/
theorem leastOddPrefixStart_le_modulus (label : ℕ → ℕ) (n : ℕ) :
    leastOddPrefixStart label n ≤ 2^(oddLabelWordClock (oddLabelPrefix label n)+1) := by
  let w := oddLabelPrefix label n
  let M := 2^(oddLabelWordClock w+1)
  let x := leastOddPrefixStart label n
  obtain ⟨_, xe, h⟩ := leastOddPrefixStart_valid label n
  have hm : 0 < M := by dsimp [M]; positivity
  have hd : 2 ∣ M := by dsimp [M]; rw [pow_succ']; exact dvd_mul_right _ _
  let r := x % M
  by_cases hr : r = 0
  · have e : x ≡ M [MOD M] := by change r = M % M; simpa using hr
    have me : M % 2 = 0 := Nat.mod_eq_zero_of_dvd hd
    exact leastOddPrefixStart_le label ⟨hm, me, (hasOddLabelWord_iff_modEq w xe me hm h).mpr e⟩
  · have e : x ≡ r [MOD M] := by
      change r = (x % M) % M
      rw [Nat.mod_mod]
    have modTwo := e.of_dvd hd
    change x % 2 = r % 2 at modTwo
    have he : r % 2 = 0 := modTwo.symm.trans xe
    have hp : 0 < r := Nat.pos_of_ne_zero hr
    exact (leastOddPrefixStart_le label ⟨hp, he,
      (hasOddLabelWord_iff_modEq w xe he hp h).mpr e⟩).trans (Nat.mod_lt x hm).le

/-- 每次延长前缀时，最小起点的增量是旧模数的非负整数倍。 -/
theorem leastOddPrefixStart_dvd_succ_sub (label : ℕ → ℕ) (n : ℕ) :
    2^(oddLabelWordClock (oddLabelPrefix label n)+1) ∣
      leastOddPrefixStart label (n+1) - leastOddPrefixStart label n := by
  obtain ⟨_, xe, hx⟩ := leastOddPrefixStart_valid label n
  obtain ⟨hp, ye, hy⟩ := leastOddPrefixStart_valid label (n+1)
  have mono := leastOddPrefixStart_monotone label (Nat.le_succ n)
  exact (Nat.modEq_iff_dvd' mono).mp
    ((hasOddLabelWord_iff_modEq _ xe ye hp hx).mp (hasOddLabelPrefix_mono label n hy))

/-- 无限字有正整数实现，当且仅当所有有限前缀的最小起点有统一上界。 -/
theorem infinite_odd_labels_iff_bounded_minima (label : ℕ → ℕ) :
    (∃ v : ℕ → ℕ, ∀ i, NextWithOddCount (v i) (v (i+1)) (label i)) ↔
    ∃ B, ∀ n, leastOddPrefixStart label n ≤ B := by
  constructor
  · rintro ⟨v, a⟩
    have h := (all_prefixes_iff_infinite_odd_labels label (v 0)).mpr ⟨v, rfl, a⟩
    exact ⟨v 0, fun n ↦ leastOddPrefixStart_le label ⟨(a 0).1, (a 0).2.1, h n⟩⟩
  · rintro ⟨B, hb⟩
    have attain (B : ℕ) (hb : ∀ n, leastOddPrefixStart label n ≤ B) :
        ∃ t, ∀ n, leastOddPrefixStart label n ≤ leastOddPrefixStart label t := by
      induction B with
      | zero => exact ⟨0, fun n ↦ (hb n).trans (Nat.zero_le _)⟩
      | succ B ih =>
        by_cases e : ∃ t, B+1 = leastOddPrefixStart label t
        · obtain ⟨t, h⟩ := e
          exact ⟨t, fun n ↦ (hb n).trans_eq h⟩
        · apply ih
          intro n
          have hn := hb n
          have ne : B+1 ≠ leastOddPrefixStart label n := fun eq ↦ e ⟨n, eq⟩
          omega
    obtain ⟨t, ht⟩ := attain B hb
    have reachable (n m : ℕ) (hn : n ≤ m) {x : ℕ}
        (hx : HasOddLabelWord (oddLabelPrefix label m) x) : HasOddLabelWord (oddLabelPrefix label n) x := by
      induction m with
      | zero =>
        have e : n = 0 := by omega
        simpa only [e] using hx
      | succ m ih =>
        by_cases e : n = m+1
        · rwa [e]
        · exact ih (by omega) (hasOddLabelPrefix_mono label m hx)
    have h (n : ℕ) : HasOddLabelWord (oddLabelPrefix label n) (leastOddPrefixStart label t) := by
      let m := max n t
      have e : leastOddPrefixStart label m = leastOddPrefixStart label t :=
        (ht m).antisymm (leastOddPrefixStart_monotone label (le_max_right _ _))
      exact reachable n m (le_max_left _ _) (e ▸ (leastOddPrefixStart_valid label m).2.2)
    obtain ⟨v, _, hv⟩ := (all_prefixes_iff_infinite_odd_labels label _).mp h
    exact ⟨v, hv⟩

/-- 延长标签前缀时，以旧模数为单位的最小起点增量。 -/
noncomputable def oddPrefixCarry (label : ℕ → ℕ) (n : ℕ) : ℕ :=
  (leastOddPrefixStart label (n+1) - leastOddPrefixStart label n) /
    2^(oddLabelWordClock (oddLabelPrefix label n)+1)

/-- 每个增量是旧模数乘以一个小于新旧模数之比的数位。 -/
theorem oddPrefixCarry_spec (label : ℕ → ℕ) (n : ℕ) :
    let M := 2^(oddLabelWordClock (oddLabelPrefix label n)+1)
    leastOddPrefixStart label (n+1) = leastOddPrefixStart label n + M * oddPrefixCarry label n ∧
      oddPrefixCarry label n < 2^(label n+1) := by
  let M := 2^(oddLabelWordClock (oddLabelPrefix label n)+1)
  let x := leastOddPrefixStart label n
  let y := leastOddPrefixStart label (n+1)
  let d := oddPrefixCarry label n
  have sub : M * d = y-x := by
    change M * ((y-x)/M) = y-x
    rw [mul_comm, Nat.div_mul_cancel (leastOddPrefixStart_dvd_succ_sub label n)]
  have eq : y = x + M*d := by
    rw [sub, Nat.add_sub_of_le (leastOddPrefixStart_monotone label (Nat.le_succ n))]
  refine ⟨eq, ?_⟩
  have split : oddLabelPrefix label (n+1) = oddLabelPrefix label n ++ [label n] := by
    unfold oddLabelPrefix
    rw [List.ofFn_add]
    simp [List.ofFn_succ]
  have clock : oddLabelWordClock (oddLabelPrefix label (n+1)) =
      oddLabelWordClock (oddLabelPrefix label n) + (label n+1) := by
    simp [split, oddLabelWordClock, List.sum_append]
  have upper := leastOddPrefixStart_le_modulus label (n+1)
  rw [clock, show oddLabelWordClock (oddLabelPrefix label n) + (label n+1) + 1 =
    (oddLabelWordClock (oddLabelPrefix label n)+1) + (label n+1) by omega, pow_add] at upper
  have xpos : 0 < x := by
    classical
    change 0 < leastOddPrefixStart label n
    unfold leastOddPrefixStart
    exact (Nat.find_spec (exists_hasOddLabelWord (oddLabelPrefix label n))).1
  apply Nat.lt_of_mul_lt_mul_left (a := M)
  change y ≤ M * 2^(label n+1) at upper
  change M*d < M * 2^(label n+1)
  calc
    M*d < y := by rw [eq]; omega
    _ ≤ _ := upper

/-- 整条标签流有正偶实现，当且仅当从某处起不再需要非零提升数位。 -/
theorem infinite_odd_labels_iff_eventually_zero_carries (label : ℕ → ℕ) :
    (∃ v : ℕ → ℕ, ∀ i, NextWithOddCount (v i) (v (i+1)) (label i)) ↔
    ∃ N, ∀ n ≥ N, oddPrefixCarry label n = 0 := by
  rw [infinite_odd_labels_iff_bounded_minima]
  constructor
  · rintro ⟨B, bound⟩
    refine ⟨B, fun n hn ↦ ?_⟩
    let M := 2^(oddLabelWordClock (oddLabelPrefix label n)+1)
    have len : (oddLabelPrefix label n).length = n := by simp [oddLabelPrefix]
    have big : B < M := by
      apply lt_of_le_of_lt _ Nat.lt_two_pow_self
      rw [oddLabelWordClock_eq_length_add_sum, len]
      omega
    have eq := (oddPrefixCarry_spec label n).1
    change leastOddPrefixStart label (n+1) = _ + M * oddPrefixCarry label n at eq
    by_contra ne
    have hd : 1 ≤ oddPrefixCarry label n := Nat.pos_of_ne_zero ne
    have mul := Nat.mul_le_mul_left M hd
    simp only [mul_one] at mul
    have b := bound (n+1)
    omega
  · rintro ⟨N, zero⟩
    have eq (k : ℕ) : leastOddPrefixStart label (N+k) = leastOddPrefixStart label N := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← Nat.add_assoc, (oddPrefixCarry_spec label (N+k)).1, zero _ (by omega), mul_zero,
          add_zero, ih]
    refine ⟨leastOddPrefixStart label N, fun n ↦ ?_⟩
    by_cases hn : N ≤ n
    · have h := eq (n-N)
      rw [Nat.add_sub_of_le hn] at h
      exact h.le
    · exact leastOddPrefixStart_monotone label (by omega)

/-- 同时记录一段奇轮标签字的起点和末点。 -/
def OddWordPath : List ℕ → ℕ → ℕ → Prop
  | [], x, y => x = y ∧ y % 2 = 0
  | k :: w, x, z => ∃ y, NextWithOddCount x y k ∧ OddWordPath w y z

def oddWordGain (w : List ℕ) : ℕ := 3 ^ w.sum

def oddWordDen (w : List ℕ) : ℕ := 2 ^ oddLabelWordClock w

def oddWordOffset : List ℕ → ℕ
  | [] => 0
  | k :: w => 2^(k+1) * (oddWordGain w + oddWordOffset w)

private theorem oddWordDen_cons (k : ℕ) (w : List ℕ) :
    oddWordDen (k :: w) = 2^(k+1) * oddWordDen w := by
  change 2^((k+1) + oddLabelWordClock w) = _
  exact pow_add ..

private theorem oddWordGain_cons (k : ℕ) (w : List ℕ) :
    oddWordGain (k :: w) = 3^k * oddWordGain w := by
  change 3^(k+w.sum) = _
  exact pow_add ..

private theorem oddWordPath_of_word (w : List ℕ) {x : ℕ} (xe : x % 2 = 0)
    (h : HasOddLabelWord w x) : ∃ y, OddWordPath w x y := by
  induction w generalizing x with
  | nil => exact ⟨x, rfl, xe⟩
  | cons k w ih =>
    obtain ⟨y, a, b⟩ := h
    obtain ⟨z, c⟩ := ih a.2.2.1 b
    exact ⟨z, y, a, c⟩

private theorem oddWordPath_even (w : List ℕ) {x y : ℕ} (h : OddWordPath w x y) :
    y % 2 = 0 := by
  induction w generalizing x with
  | nil => exact h.2
  | cons k w ih =>
    obtain ⟨z, _, tail⟩ := h
    exact ih tail

private theorem oddWordPath_affine (w : List ℕ) {x y : ℕ} (h : OddWordPath w x y) :
    oddWordDen w * (y+2) = oddWordGain w * (x+2) + oddWordOffset w := by
  induction w generalizing x with
  | nil =>
    obtain ⟨rfl, _⟩ := h
    rfl
  | cons k w ih =>
    obtain ⟨z, a, tail⟩ := h
    obtain ⟨_, xe, _, edge⟩ := nextWithOddCount_iff_affine.mp a
    have eq : 2^(k+1)*(z+2) = 3^k*(x+2) + 2^(k+1) := by
      have e : 2*(x/2+1) = x+2 := by omega
      calc
        _ = 2*(2^k*(z+1)) + 2^(k+1) := by rw [pow_succ']; ring
        _ = 3^k*(2*(x/2+1)) + 2^(k+1) := by rw [edge]; ring
        _ = _ := by rw [e]
    rw [oddWordDen_cons, mul_assoc, ih tail, oddWordGain_cons, oddWordOffset]
    calc
      _ = oddWordGain w * (2^(k+1)*(z+2)) + 2^(k+1)*oddWordOffset w := by ring
      _ = _ := by rw [eq]; ring

/-- 对正偶起点和偶末点，仿射等式已足以认证整段标签路径。 -/
theorem oddWordPath_iff_affine (w : List ℕ) {x y : ℕ}
    (xp : 0 < x) (xe : x % 2 = 0) (ye : y % 2 = 0) :
    OddWordPath w x y ↔
      oddWordDen w * (y+2) = oddWordGain w * (x+2) + oddWordOffset w := by
  refine ⟨oddWordPath_affine w, fun hf ↦ ?_⟩
  obtain ⟨u, _, ue, uw⟩ := exists_hasOddLabelWord w
  obtain ⟨v, huv⟩ := oddWordPath_of_word w ue uw
  have av := oddWordPath_affine w huv
  have hv := oddWordPath_even w huv
  let D := oddWordDen w
  let A := oddWordGain w
  have eq : (A : ℤ) * ((x : ℤ) - u) = (D : ℤ) * ((y : ℤ) - v) := by
    have h₁ : (D : ℤ) * ((y : ℤ) + 2) = (A : ℤ) * ((x : ℤ) + 2) + (oddWordOffset w : ℤ) := by exact_mod_cast hf
    have h₂ : (D : ℤ) * ((v : ℤ) + 2) = (A : ℤ) * ((u : ℤ) + 2) + (oddWordOffset w : ℤ) := by exact_mod_cast av
    linear_combination h₂ - h₁
  have yve : (y : ℤ) - v = 2 * ((y / 2 : ℕ) - (v / 2 : ℕ) : ℤ) := by omega
  have hdiv : ((2*D : ℕ) : ℤ) ∣ (A : ℤ) * ((x : ℤ) - u) := by
    refine ⟨((y / 2 : ℕ) - (v / 2 : ℕ) : ℤ), ?_⟩
    rw [eq, yve]; push_cast; ring
  have hc : (2*D).Coprime A := by
    change (2*2^(oddLabelWordClock w)).Coprime (3^w.sum)
    rw [← Nat.pow_succ']
    exact ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have hnat := Int.natAbs_dvd_natAbs.mpr hdiv
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at hnat
  have hd := hc.dvd_of_dvd_mul_left hnat
  have hmod : u ≡ x [MOD 2^(oddLabelWordClock w+1)] := by
    apply Nat.modEq_iff_dvd.mpr
    apply Int.natAbs_dvd_natAbs.mp
    simpa only [Int.natAbs_natCast, Nat.pow_succ', D, oddWordDen] using hd
  have xw := (hasOddLabelWord_iff_modEq w ue xe xp uw).mpr hmod
  obtain ⟨z, hxz⟩ := oddWordPath_of_word w xe xw
  have ay := oddWordPath_affine w hxz
  have ep : oddWordDen w * (z+2) = oddWordDen w * (y+2) := ay.trans hf.symm
  have pos : 0 < oddWordDen w := by unfold oddWordDen; positivity
  have e := Nat.eq_of_mul_eq_mul_left pos ep
  have ez : z = y := by omega
  exact ez ▸ hxz

/-- 即使起点是正偶数，仿射等式本身也不保证末点为偶数。 -/
theorem oddWordPath_affine_without_even_target_counterexample :
    oddWordDen [0] * (1+2) = oddWordGain [0] * (2+2) + oddWordOffset [0] ∧
      ¬ OddWordPath [0] 2 1 := by
  refine ⟨by decide, ?_⟩
  rintro ⟨y, edge, rfl, _⟩
  exact (by decide : ¬ 1 % 2 = 0) edge.2.2.1

/-- 对正偶候选点，仿射不动点等式已足以认证闭路。 -/
theorem oddWordPath_closed_iff (w : List ℕ) {x : ℕ} (xp : 0 < x) (xe : x % 2 = 0) :
    OddWordPath w x x ↔
      oddWordDen w * (x+2) = oddWordGain w * (x+2) + oddWordOffset w :=
  oddWordPath_iff_affine w xp xe xe

/-- 非空标签字的仿射偏移严格为正。 -/
theorem oddWordOffset_pos {w : List ℕ} (h : w ≠ []) : 0 < oddWordOffset w := by
  cases w with
  | nil => contradiction
  | cons k w =>
    change 0 < 2^(k+1) * (3^w.sum + oddWordOffset w)
    positivity

/-- 一个非空标签字至多有一个正偶闭路起点。 -/
theorem oddWordPath_closed_unique {w : List ℕ} (hw : w ≠ []) {x y : ℕ}
    (hx : OddWordPath w x x) (hy : OddWordPath w y y) : x = y := by
  have a := oddWordPath_affine w hx
  have b := oddWordPath_affine w hy
  have pos := oddWordOffset_pos hw
  let D := oddWordDen w
  let A := oddWordGain w
  have gt : A < D := by
    by_contra! le
    have h := Nat.mul_le_mul_right (x+2) le
    change D*(x+2) = A*(x+2) + oddWordOffset w at a
    omega
  have c (z : ℕ) (h : D*(z+2) = A*(z+2)+oddWordOffset w) :
      (D-A)*(z+2) = oddWordOffset w := by
    rw [Nat.sub_mul]
    omega
  have e := Nat.eq_of_mul_eq_mul_left (by omega : 0 < D-A) ((c x a).trans (c y b).symm)
  omega

example : OddWordPath [1] 2 2 := (oddWordPath_closed_iff [1] (by decide) rfl).mpr (by decide)
example : ¬ ∃ x, 0 < x ∧ x % 2 = 0 ∧ OddWordPath [2] x x := by
  rintro ⟨x, xp, xe, h⟩
  have e := (oddWordPath_closed_iff [2] xp xe).mp h
  change 8*(x+2) = 9*(x+2)+8 at e
  omega


/-- 非空有限标签字的闭路候选；不模拟轨道。 -/
def oddWordCycleStart (w : List ℕ) : Option ℕ :=
  let d := oddWordDen w - oddWordGain w
  let c := oddWordOffset w
  let q := c / d
  if w ≠ [] ∧ 0 < d ∧ c % d = 0 ∧ 2 < q ∧ q % 2 = 0 then some (q - 2) else none

/-- 候选计算返回 x 当且仅当 x 是该非空字的正偶闭路起点。 -/
theorem oddWordCycleStart_eq_some (w : List ℕ) (x : ℕ) :
    oddWordCycleStart w = some x ↔ w ≠ [] ∧ 0 < x ∧ x % 2 = 0 ∧ OddWordPath w x x := by
  let d := oddWordDen w - oddWordGain w
  let c := oddWordOffset w
  let q := c / d
  change (if w ≠ [] ∧ 0 < d ∧ c % d = 0 ∧ 2 < q ∧ q % 2 = 0 then some (q-2) else none) = some x ↔ _
  split
  · rename_i h
    obtain ⟨hn, hd, hm, hq, he⟩ := h
    have dc : d*q = c := by
      have e := Nat.mod_add_div c d
      change c % d + d*q = c at e
      simpa only [hm, zero_add] using e
    have gt : oddWordGain w < oddWordDen w := by omega
    constructor
    · intro hx
      have e : q-2 = x := Option.some.inj hx
      have xp : 0 < x := by omega
      have xe : x % 2 = 0 := by omega
      refine ⟨hn, xp, xe, (oddWordPath_closed_iff w xp xe).mpr ?_⟩
      have eq : x+2 = q := by omega
      have mul := Nat.mul_le_mul_right q gt.le
      rw [Nat.sub_mul] at dc
      rw [eq]
      omega
    · rintro ⟨_, xp, xe, h⟩
      have e := (oddWordPath_closed_iff w xp xe).mp h
      have mul := Nat.mul_le_mul_right (x+2) gt.le
      have hdc : d*(x+2) = c := by dsimp [d, c]; rw [Nat.sub_mul]; omega
      have heq := Nat.eq_of_mul_eq_mul_left hd (dc.trans hdc.symm)
      congr 1
      omega
  · rename_i h
    refine ⟨by simp, ?_⟩
    rintro ⟨hn, xp, xe, path⟩
    exfalso
    have e := (oddWordPath_closed_iff w xp xe).mp path
    have pos := oddWordOffset_pos hn
    have gt : oddWordGain w < oddWordDen w := by
      by_contra! le
      have mul := Nat.mul_le_mul_right (x+2) le
      omega
    have hd : 0 < d := by omega
    have mul := Nat.mul_le_mul_right (x+2) gt.le
    have eq : d*(x+2) = c := by dsimp [d, c]; rw [Nat.sub_mul]; omega
    have hm : c % d = 0 := Nat.dvd_iff_mod_eq_zero.mp ⟨x+2, eq.symm⟩
    have dq : d*q = c := by
      have a := Nat.mod_add_div c d
      change c % d + d*q = c at a
      simpa only [hm, zero_add] using a
    have heq := Nat.eq_of_mul_eq_mul_left hd (dq.trans eq.symm)
    exact h ⟨hn, hd, hm, by omega, by omega⟩

example : oddWordCycleStart [1,1,1] = some 2 := by decide
example : oddWordCycleStart [0,2] = none := by decide
example : oddWordCycleStart [2] = none := by decide

/-- 标签字拼接时，分子与分母分别相乘。 -/
theorem oddWordGain_append (u v : List ℕ) :
    oddWordGain (u ++ v) = oddWordGain u * oddWordGain v := by
  simp only [oddWordGain, List.sum_append, pow_add]

theorem oddWordDen_append (u v : List ℕ) :
    oddWordDen (u ++ v) = oddWordDen u * oddWordDen v := by
  simp only [oddWordDen, oddLabelWordClock_eq_length_add_sum, List.length_append, List.sum_append]
  rw [show u.length + v.length + (u.sum + v.sum) =
    (u.length + u.sum) + (v.length + v.sum) by omega, pow_add]

/-- 标签字按先左后右运行，仿射偏移按右字增益与左字分母加权。 -/
theorem oddWordOffset_append (u v : List ℕ) :
    oddWordOffset (u ++ v) = oddWordGain v * oddWordOffset u +
      oddWordDen u * oddWordOffset v := by
  induction u with
  | nil => simp [oddWordOffset, oddWordDen, oddLabelWordClock_eq_length_add_sum]
  | cons k u ih =>
    simp only [List.cons_append, oddWordOffset, oddWordGain_append, ih]
    rw [oddWordDen_cons]
    ring

/-- 净倍率严格收缩的标签字，奇轮总数严格小于字长的两倍。 -/
private theorem oddWord_contracting_sum_bound {w : List ℕ}
    (gt : oddWordGain w < oddWordDen w) : w.sum < 2*w.length := by
  change 3^w.sum < 2^oddLabelWordClock w at gt
  rw [oddLabelWordClock_eq_length_add_sum] at gt
  by_contra! ge
  let d := w.sum - 2*w.length
  have split : w.sum = 2*w.length+d := by omega
  have base : 2^(3*w.length) ≤ 3^(2*w.length) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have extra : 2^d ≤ 3^d := Nat.pow_le_pow_left (by decide) _
  have bad : 2^(w.length+w.sum) ≤ 3^w.sum := by
    rw [split, show w.length+(2*w.length+d) = 3*w.length+d by omega, pow_add, pow_add]
    exact Nat.mul_le_mul base extra
  omega

/-- 任何非空闭路的奇轮总数，严格小于折半边数的两倍。 -/
theorem oddWordCycleStart_sum_lt_twice_length {w : List ℕ} {x : ℕ}
    (h : oddWordCycleStart w = some x) : w.sum < 2*w.length := by
  obtain ⟨hn, hp, he, path⟩ := (oddWordCycleStart_eq_some w x).mp h
  have pos := oddWordOffset_pos hn
  have fixed := (oddWordPath_closed_iff w hp he).mp path
  have gt : oddWordGain w < oddWordDen w := by
    by_contra! hle
    have mult := Nat.mul_le_mul_right (x+2) hle
    omega
  exact oddWord_contracting_sum_bound gt

/-- 逐层枚举长度恰为 n、总标签不超过预算的非负整数字。 -/
def oddWordsWithin : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | n+1, b => (List.range (b+1)).flatMap fun k => (oddWordsWithin n (b-k)).map (k :: ·)

private theorem mem_oddWordsWithin (w : List ℕ) (b : ℕ) (h : w.sum ≤ b) :
    w ∈ oddWordsWithin w.length b := by
  induction w generalizing b with
  | nil => simp [oddWordsWithin]
  | cons k w ih =>
    change k+w.sum ≤ b at h
    apply List.mem_flatMap.mpr
    exact ⟨k, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨w, ih _ (by omega), rfl⟩⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- 只用内核归约核完四折半边以内的所有候选。不对标签设置经验上限。 -/
theorem oddWordCycleStart_short_eq_two {w : List ℕ} {x : ℕ}
    (hn : w.length ≤ 4) (h : oddWordCycleStart w = some x) : x = 2 := by
  let catalogue := (List.range 5).flatMap (fun n ↦ oddWordsWithin n (2*n-1))
  have all : catalogue.all (fun w ↦ (oddWordCycleStart w).all (· == 2)) = true := by decide
  have bound := oddWordCycleStart_sum_lt_twice_length h
  have hw : w ∈ catalogue := List.mem_flatMap.mpr
    ⟨w.length, List.mem_range.mpr (by omega), mem_oddWordsWithin w _ (by omega)⟩
  have e := List.all_eq_true.mp all w hw
  simpa [h] using e


/-- 由折半边数上界和一个幂比较，推出闭路标签总和的上界。 -/
theorem oddWordCycleStart_sum_lt_of_barrier {w : List ℕ} {x N K : ℕ}
    (h : oddWordCycleStart w = some x) (hn : w.length ≤ N) (barrier : 2^(N+K) ≤ 3^K) :
    w.sum < K := by
  obtain ⟨hnil, xp, xe, path⟩ := (oddWordCycleStart_eq_some w x).mp h
  have pos := oddWordOffset_pos hnil
  have fixEq := (oddWordPath_closed_iff w xp xe).mp path
  have strict : oddWordGain w < oddWordDen w := by
    by_contra! le
    have mul := Nat.mul_le_mul_right (x+2) le
    omega
  change 3^w.sum < 2^oddLabelWordClock w at strict
  rw [oddLabelWordClock_eq_length_add_sum] at strict
  by_contra! ge
  let d := w.sum-K
  have eq : w.sum = K+d := by omega
  have le : 2^(w.length+w.sum) ≤ 3^w.sum := by
    rw [eq, ← Nat.add_assoc w.length K d, pow_add 2 (w.length+K) d, pow_add 3 K d]
    have pref : 2^(w.length+K) ≤ 2^(N+K) :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.add_le_add_right hn K)
    have tail : 2^d ≤ 3^d := Nat.pow_le_pow_left (by decide) d
    exact Nat.mul_le_mul (pref.trans barrier) tail
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
/-- 至多六条折半边的非空闭路，只能从 2 出发。 -/
theorem oddWordCycleStart_six_eq_two {w : List ℕ} {x : ℕ}
    (hn : w.length ≤ 6) (h : oddWordCycleStart w = some x) : x = 2 := by
  by_cases short : w.length ≤ 4
  · exact oddWordCycleStart_short_eq_two short h
  · rcases (show w.length = 5 ∨ w.length = 6 by omega) with len | len
    · have bound := oddWordCycleStart_sum_lt_of_barrier h (N := 5) (K := 9) (by omega) (by decide)
      have all : (oddWordsWithin 5 8).all (fun w ↦ (oddWordCycleStart w).all (· == 2)) = true :=
        by decide
      have mem := mem_oddWordsWithin w 8 (by omega)
      rw [len] at mem
      simpa [h] using List.all_eq_true.mp all w mem
    · have bound := oddWordCycleStart_sum_lt_of_barrier h (N := 6) (K := 11) hn (by decide)
      have mem := mem_oddWordsWithin w 10 (by omega)
      rw [len] at mem
      unfold oddWordsWithin at mem
      obtain ⟨k, hk, hm⟩ := List.mem_flatMap.mp mem
      have hk' : k < 11 := List.mem_range.mp hk
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
      have all : (oddWordsWithin 5 (10-k)).all
          (fun v ↦ (oddWordCycleStart (k::v)).all (· == 2)) = true := by
        interval_cases k <;> decide
      simpa [h] using List.all_eq_true.mp all v hv

/-- 每条以偶数结束的折半路径都可逐边标记，标签字长度就是边数。 -/
theorem nextN_exists_oddWordPath {n x y : ℕ} (h : NextN n x y) (hy : y % 2 = 0) :
    ∃ w : List ℕ, w.length = n ∧ OddWordPath w x y := by
  induction n generalizing x with
  | zero => exact ⟨[], rfl, h, hy⟩
  | succ n ih =>
    obtain ⟨z, step, tail⟩ := h
    obtain ⟨k, tagged⟩ := next_iff_exists_odd_count.mp step
    obtain ⟨w, len, path⟩ := ih tail
    exact ⟨k :: w, by simp [len], z, tagged, path⟩

/-- 忘记逐边标签，保留折半边数和两端。 -/
theorem oddWordPath_nextN {w : List ℕ} {x y : ℕ} (h : OddWordPath w x y) :
    NextN w.length x y := by
  induction w generalizing x with
  | nil => exact h.1
  | cons k w ih =>
    obtain ⟨z, edge, tail⟩ := h
    exact ⟨z, next_iff_exists_odd_count.mpr ⟨k, edge⟩, ih tail⟩

/-- 根对射线图上的任意非空闭路，恰对应一个由闭路判定器接受的同长度标签字。 -/
theorem graftedSteps_closed_iff_cycle_word {n : ℕ} (hn : 0 < n) (p : GraftedVertex) :
    GraftedSteps n p p ↔
      ∃ w : List ℕ, w.length = n ∧ oddWordCycleStart w = some (graftedDecode p).val := by
  let x := graftedDecode p
  rw [← graftedDecode_nextN]
  constructor
  · intro h
    obtain ⟨w, len, path⟩ := nextN_exists_oddWordPath h x.property.2
    have hw : w ≠ [] := by
      intro e
      simp [e] at len
      omega
    exact ⟨w, len, (oddWordCycleStart_eq_some w x.val).mpr ⟨hw, x.property.1, x.property.2, path⟩⟩
  · rintro ⟨w, len, result⟩
    have path := ((oddWordCycleStart_eq_some w x.val).mp result).2.2.2
    simpa only [len] using oddWordPath_nextN path

/-- 根对射线图中，长度一至四的闭路只能从解码值 2 出发。 -/
theorem graftedSteps_closed_short_eq_two {n : ℕ} {p : GraftedVertex}
    (hp : 0 < n) (hb : n ≤ 4) (h : GraftedSteps n p p) :
    (graftedDecode p).val = 2 := by
  obtain ⟨w, len, result⟩ := (graftedSteps_closed_iff_cycle_word hp p).mp h
  exact oddWordCycleStart_short_eq_two (len.trans_le hb) result

/-- 根对射线图的非空闭路在六条边以内时，解码起点只能是 2。 -/
theorem graftedSteps_closed_six_eq_two {n : ℕ} {p : GraftedVertex}
    (hp : 0 < n) (hb : n ≤ 6) (h : GraftedSteps n p p) : (graftedDecode p).val = 2 := by
  obtain ⟨w, len, cyc⟩ := (graftedSteps_closed_iff_cycle_word hp p).mp h
  exact oddWordCycleStart_six_eq_two (len.trans_le hb) cyc

/-- 偶数起点处，标签路径可以在任意两个子字的接缝处切开或拼合。 -/
theorem oddWordPath_append_iff (u v : List ℕ) {x z : ℕ} (xe : x % 2 = 0) :
    OddWordPath (u ++ v) x z ↔ ∃ y, OddWordPath u x y ∧ OddWordPath v y z := by
  induction u generalizing x with
  | nil =>
    change OddWordPath v x z ↔ ∃ y, (x = y ∧ y % 2 = 0) ∧ OddWordPath v y z
    exact ⟨fun h ↦ ⟨x, ⟨rfl, xe⟩, h⟩, fun ⟨_, ⟨rfl, _⟩, h⟩ ↦ h⟩
  | cons k u ih =>
    change (∃ y, NextWithOddCount x y k ∧ OddWordPath (u ++ v) y z) ↔
      ∃ s, (∃ y, NextWithOddCount x y k ∧ OddWordPath u y s) ∧ OddWordPath v s z
    constructor
    · rintro ⟨y, edge, rest⟩
      obtain ⟨s, pre, suf⟩ := (ih edge.2.2.1).mp rest
      exact ⟨s, ⟨y, edge, pre⟩, suf⟩
    · rintro ⟨s, ⟨y, edge, pre⟩, suf⟩
      exact ⟨y, edge, (ih edge.2.2.1).mpr ⟨s, pre, suf⟩⟩

/-- 换闭路起点等于旋转标签字；判定器返回的不是任意点，而是切口处的实际状态。 -/
theorem oddWordCycleStart_rotate (u v : List ℕ) {x : ℕ}
    (h : oddWordCycleStart (u ++ v) = some x) :
    ∃ y, OddWordPath u x y ∧ OddWordPath v y x ∧ oddWordCycleStart (v ++ u) = some y := by
  obtain ⟨hw, xp, xe, closed⟩ := (oddWordCycleStart_eq_some _ _).mp h
  obtain ⟨y, pre, suf⟩ := (oddWordPath_append_iff u v xe).mp closed
  have bound := nextN_source_le (oddWordPath_nextN pre)
  have yp : 0 < y := by
    by_contra! npos
    have : y = 0 := by omega
    simp [this] at bound
    omega
  have ye : y % 2 = 0 := by
    cases v with
    | nil => exact suf.1 ▸ xe
    | cons k v => obtain ⟨z, edge, _⟩ := suf; exact edge.2.1
  have hn : v ++ u ≠ [] := by
    intro eq
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp eq
    exact hw rfl
  exact ⟨y, pre, suf, (oddWordCycleStart_eq_some _ _).mpr
    ⟨hn, yp, ye, (oddWordPath_append_iff v u ye).mpr ⟨x, suf, pre⟩⟩⟩

/-- 能否闭合不依赖循环字的切口。 -/
theorem oddWordCycleStart_rotate_iff (u v : List ℕ) :
    (∃ x, oddWordCycleStart (u ++ v) = some x) ↔
      ∃ y, oddWordCycleStart (v ++ u) = some y := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, _, _, hy⟩ := oddWordCycleStart_rotate u v hx
    exact ⟨y, hy⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, _, _, hx⟩ := oddWordCycleStart_rotate v u hy
    exact ⟨x, hx⟩

/-- 串接同一个标签字 n 次。 -/
def oddWordPower (w : List ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => w ++ oddWordPower w n

private theorem oddWordPower_nil (n : ℕ) : oddWordPower [] n = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [oddWordPower, List.nil_append] using ih

private theorem oddWordPower_comm (w : List ℕ) (n : ℕ) :
    oddWordPower w n ++ w = w ++ oddWordPower w n := by
  induction n with
  | zero => simp [oddWordPower]
  | succ n ih => simp only [oddWordPower, List.append_assoc, ih]

/-- 重复一个字任意正次数不会产生新的闭路，也不会改变闭路起点。 -/
theorem oddWordCycleStart_power_eq_some (w : List ℕ) (n x : ℕ) :
    oddWordCycleStart (oddWordPower w (n+1)) = some x ↔ oddWordCycleStart w = some x := by
  constructor
  · intro h
    have hp : oddWordCycleStart (w ++ oddWordPower w n) = some x := h
    obtain ⟨y, first, _, rotated⟩ := oddWordCycleStart_rotate w (oddWordPower w n) hp
    rw [oddWordPower_comm] at rotated
    have ey : x = y := Option.some.inj (hp.symm.trans rotated)
    subst y
    obtain ⟨hw, xp, xe, _⟩ := (oddWordCycleStart_eq_some _ _).mp hp
    have wn : w ≠ [] := by
      rintro rfl
      exact hw (by simp only [List.nil_append, oddWordPower_nil])
    exact (oddWordCycleStart_eq_some w x).mpr ⟨wn, xp, xe, first⟩
  · intro h
    obtain ⟨hw, xp, xe, base⟩ := (oddWordCycleStart_eq_some w x).mp h
    have paths (m : ℕ) : OddWordPath (oddWordPower w m) x x := by
      induction m with
      | zero => exact ⟨rfl, xe⟩
      | succ m ih => exact (oddWordPath_append_iff w (oddWordPower w m) xe).mpr ⟨x, base, ih⟩
    have ne : oddWordPower w (n+1) ≠ [] := by
      intro e
      exact hw (List.append_eq_nil_iff.mp e).1
    exact (oddWordCycleStart_eq_some _ _).mpr ⟨ne, xp, xe, paths (n+1)⟩

/-- A checked factorization as a positive power of a rotated word preserves
the existence of a genuine closed path. This is the transport rule used after
computing a primitive rotation representative; minimality is not assumed. -/
theorem oddWordCycleStart_normalForm_iff (u v w : List ℕ) (n : ℕ)
    (factor : w = oddWordPower (v ++ u) (n + 1)) :
    (∃ x, oddWordCycleStart w = some x) ↔
      ∃ x, oddWordCycleStart (u ++ v) = some x := by
  subst w
  constructor
  · rintro ⟨x, closed⟩
    exact (oddWordCycleStart_rotate_iff u v).mpr
      ⟨x, (oddWordCycleStart_power_eq_some (v ++ u) n x).mp closed⟩
  · intro closed
    obtain ⟨x, hx⟩ := (oddWordCycleStart_rotate_iff u v).mp closed
    exact ⟨x, (oddWordCycleStart_power_eq_some (v ++ u) n x).mpr hx⟩

/-- Failure of the exact affine divisibility test rules out every
positive power of any rotation; a residue loop is not a substitute. -/
theorem oddWord_no_cycle_rotation_power_of_not_dvd (u v : List ℕ)
    (bad : oddWordOffset (u ++ v) % (oddWordDen (u ++ v) - oddWordGain (u ++ v)) ≠ 0)
    (n x : ℕ) :
    oddWordCycleStart (oddWordPower (v ++ u) (n + 1)) ≠ some x := by
  intro h
  have rot := (oddWordCycleStart_power_eq_some (v ++ u) n x).mp h
  obtain ⟨y, hy⟩ := (oddWordCycleStart_rotate_iff u v).mpr ⟨x, rot⟩
  simp [oddWordCycleStart, bad] at hy

/-- A seven-edge primitive word with positive affine denominator but
nonintegral return; all rotations and their positive repetitions fail. -/
theorem oddWord_seven_affine_obstruction (u v : List ℕ)
    (cut : u ++ v = [1, 2, 1, 1, 1, 1, 1]) (n x : ℕ) :
    oddWordCycleStart (oddWordPower (v ++ u) (n + 1)) ≠ some x := by
  apply oddWord_no_cycle_rotation_power_of_not_dvd u v
  rw [cut]
  decide

/-- 同一标签块反复出现时，相邻块端点的差每次乘以同一仿射斜率。 -/
theorem oddWordPath_repeat_displacement (w : List ℕ) (v : ℕ → ℕ) (n : ℕ)
    (h : ∀ i ≤ n, OddWordPath w (v i) (v (i+1))) :
    (oddWordDen w : ℤ)^n * ((v (n+1) : ℤ) - v n) =
      (oddWordGain w : ℤ)^n * ((v 1 : ℤ) - v 0) := by
  let D : ℤ := oddWordDen w
  let A : ℤ := oddWordGain w
  have aff (i : ℕ) (hi : i ≤ n) :
      D * ((v (i+1) : ℤ) + 2) = A * ((v i : ℤ) + 2) + (oddWordOffset w : ℤ) := by
    dsimp only [D, A]
    exact_mod_cast (oddWordPath_affine w (h i hi))
  have aux (i : ℕ) (hi : i ≤ n) :
      D^i * ((v (i+1) : ℤ) - v i) = A^i * ((v 1 : ℤ) - v 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have a := aff i (by omega)
      have b := aff (i+1) hi
      have diff : D * ((v (i+1+1) : ℤ) - v (i+1)) = A * ((v (i+1) : ℤ) - v i) := by
        linear_combination b - a
      rw [pow_succ D, pow_succ A, mul_assoc, diff, ← mul_left_comm, ih (by omega)]
      ring
  exact aux n le_rfl

/-- 至少重复 n+1 块，首块的位移就必须被第 n 次分母幂整除。 -/
theorem oddWordPath_repeat_dvd_first_displacement (w : List ℕ) (v : ℕ → ℕ) (n : ℕ)
    (h : ∀ i ≤ n, OddWordPath w (v i) (v (i+1))) :
    oddWordDen w ^ n ∣ ((v 1 : ℤ) - v 0).natAbs := by
  have e := congrArg Int.natAbs (oddWordPath_repeat_displacement w v n h)
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at e
  have cop : (oddWordDen w ^ n).Coprime (oddWordGain w ^ n) := by
    unfold oddWordDen oddWordGain
    rw [← pow_mul, ← pow_mul]
    exact ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  exact cop.dvd_of_dvd_mul_left ⟨_, e.symm⟩

/-- 非空块第一次若未回到起点，重复所需的首块位移至少指数增长。 -/
theorem oddWordPath_repeat_first_gap (w : List ℕ) (v : ℕ → ℕ) (n : ℕ) (hw : w ≠ [])
    (h : ∀ i ≤ n, OddWordPath w (v i) (v (i+1))) (hne : v 1 ≠ v 0) :
    2^n ≤ ((v 1 : ℤ) - v 0).natAbs := by
  have pos : 0 < ((v 1 : ℤ) - v 0).natAbs := Int.natAbs_pos.mpr (by omega)
  have clock : 1 ≤ oddLabelWordClock w := by
    rw [oddLabelWordClock_eq_length_add_sum]
    cases w with
    | nil => contradiction
    | cons k w => simp only [List.length_cons, List.sum_cons]; omega
  have two : 2 ≤ oddWordDen w := by
    change 2^1 ≤ 2 ^ oddLabelWordClock w
    exact Nat.pow_le_pow_right (by decide) clock
  exact (Nat.pow_le_pow_left two n).trans
    (Nat.le_of_dvd pos (oddWordPath_repeat_dvd_first_displacement w v n h))

/-- 无限重复同一个非空块，块端点从开始就已在闭路上。 -/
theorem oddWordPath_repeat_forever_closed (w : List ℕ) (v : ℕ → ℕ) (hw : w ≠ [])
    (h : ∀ i, OddWordPath w (v i) (v (i+1))) : v 1 = v 0 := by
  by_contra ne
  let gap := ((v 1 : ℤ) - v 0).natAbs
  have hgap : 2^gap ≤ gap := oddWordPath_repeat_first_gap w v gap hw (fun i _ ↦ h i) ne
  exact (Nat.not_lt_of_ge hgap) Nat.lt_two_pow_self

/-- 仿射分母大于增益时，给出标签路径不增长的精确阈值。 -/
theorem oddWordPath_le_source_iff {w : List ℕ} {x y : ℕ}
    (h : OddWordPath w x y) (hg : oddWordGain w < oddWordDen w) :
    y ≤ x ↔ oddWordOffset w ≤ (oddWordDen w - oddWordGain w) * (x+2) := by
  have hd : 0 < oddWordDen w := by omega
  have e := oddWordPath_affine w h
  have m := Nat.mul_le_mul_right (x+2) hg.le
  rw [Nat.sub_mul]
  constructor
  · intro hy
    have a := Nat.mul_le_mul_left (oddWordDen w) (show y+2 ≤ x+2 by omega)
    omega
  · intro hc
    have a : oddWordDen w * (y+2) ≤ oddWordDen w * (x+2) := by omega
    have b := Nat.le_of_mul_le_mul_left a hd
    omega

/-- 任意具有同一阈值 B 的收缩标签块，都将不超过 B 的状态送回该范围。 -/
theorem oddWordPath_le_barrier {w : List ℕ} {x y B : ℕ}
    (h : OddWordPath w x y) (hg : oddWordGain w < oddWordDen w)
    (hc : oddWordOffset w ≤ (oddWordDen w - oddWordGain w) * (B+2)) (hx : x ≤ B) : y ≤ B := by
  have hd : 0 < oddWordDen w := by omega
  have e := oddWordPath_affine w h
  have m := Nat.mul_le_mul_right (B+2) hg.le
  have le := Nat.mul_le_mul_left (oddWordGain w) (show x+2 ≤ B+2 by omega)
  rw [Nat.sub_mul] at hc
  have a : oddWordDen w * (y+2) ≤ oddWordDen w * (B+2) := by omega
  have b := Nat.le_of_mul_le_mul_left a hd
  omega

/-- 同一个阈值可控制任意变化的收缩块；不要求标签重复，也不要求块长度相同。 -/
theorem oddWordPath_varying_blocks_bounded (w : ℕ → List ℕ) (v : ℕ → ℕ) (B : ℕ)
    (path : ∀ i, OddWordPath (w i) (v i) (v (i+1)))
    (hg : ∀ i, oddWordGain (w i) < oddWordDen (w i))
    (hc : ∀ i, oddWordOffset (w i) ≤ (oddWordDen (w i) - oddWordGain (w i)) * (B+2)) :
    ∀ i, v i ≤ max (v 0) B := by
  let M := max (v 0) B
  have le : B ≤ M := le_max_right _ _
  have hM (i : ℕ) : oddWordOffset (w i) ≤ (oddWordDen (w i) - oddWordGain (w i)) * (M+2) :=
    (hc i).trans (Nat.mul_le_mul_left _ (by omega))
  intro i
  change v i ≤ M
  induction i with
  | zero => exact le_max_left _ _
  | succ i ih => exact oddWordPath_le_barrier (path i) (hg i) (hM i) ih

/-- 标签字的仿射偏移有一个只依赖字长和总次数的上界。 -/
theorem oddWordOffset_le_den_add_gain (w : List ℕ) :
    oddWordOffset w ≤ oddWordDen w + (2^w.length - 2) * oddWordGain w := by
  induction w with
  | nil => decide
  | cons k w ih =>
    cases w with
    | nil => simp [oddWordOffset, oddWordGain, oddWordDen, oddLabelWordClock]
    | cons l t =>
      let w := l :: t
      change oddWordOffset (k :: w) ≤ _
      have pow : (2 : ℕ) ≤ 2^w.length := by
        have hlen : 1 ≤ w.length := by simp [w]
        exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hlen
      have c : 1+(2^w.length-2) = 2^w.length-1 := by omega
      have f : 2^(k+1) ≤ 2*3^k := by
        rw [pow_succ']
        exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by decide) k)
      have e : 2^(k::w).length-2 = 2*(2^w.length-1) := by
        rw [List.length_cons, pow_succ]
        omega
      change 2^(k+1) * (oddWordGain w + oddWordOffset w) ≤
        oddWordDen (k :: w) + (2^(k :: w).length - 2) * oddWordGain (k :: w)
      rw [oddWordDen_cons k w, oddWordGain_cons k w, e]
      calc
        _ ≤ 2^(k+1) * (oddWordGain w + (oddWordDen w + (2^w.length-2)*oddWordGain w)) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left ih _)
        _ = 2^(k+1) * oddWordDen w + 2^(k+1) * ((2^w.length-1)*oddWordGain w) := by
          rw [← c]; ring
        _ ≤ 2^(k+1) * oddWordDen w + (2*3^k) * ((2^w.length-1)*oddWordGain w) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ f) _
        _ = _ := by ring

/-- 若收缩字仍未使端点下降，起点必落在可由字长与总次数计算的有限范围。 -/
theorem oddWordPath_nondescending_source_bound {w : List ℕ} {x y : ℕ}
    (h : OddWordPath w x y) (gain : oddWordGain w < oddWordDen w) (rise : x ≤ y) :
    (oddWordDen w - oddWordGain w) * (x+2) ≤
      oddWordDen w + (2^w.length-2)*oddWordGain w := by
  have aff := oddWordPath_affine w h
  have le := Nat.mul_le_mul_left (oddWordDen w) (show x+2 ≤ y+2 by omega)
  have mul := Nat.mul_le_mul_right (x+2) gain.le
  have bound := oddWordOffset_le_den_add_gain w
  rw [Nat.sub_mul]
  omega

/-- 给定字长上限，可为所有收缩却不下降的路径取同一个起点上界。 -/
theorem oddWordPath_short_nondescending_bound {w : List ℕ} {x y L : ℕ}
    (path : OddWordPath w x y) (contract : oddWordGain w < oddWordDen w)
    (rise : x ≤ y) (len : w.length ≤ L) : x+2 ≤ 2^(3*L) + 2^L * 2^(3*L) := by
  have sum := oddWord_contracting_sum_bound contract
  have den : oddWordDen w ≤ 2^(3*L) := by
    unfold oddWordDen
    rw [oddLabelWordClock_eq_length_add_sum]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have pow : 2^w.length-2 ≤ 2^L :=
    (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) len)
  calc
    x+2 = 1*(x+2) := by simp
    _ ≤ (oddWordDen w - oddWordGain w)*(x+2) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ oddWordDen w + (2^w.length-2)*oddWordGain w :=
      oddWordPath_nondescending_source_bound path contract rise
    _ ≤ _ := Nat.add_le_add den (Nat.mul_le_mul pow (contract.le.trans den))

/-- 起点每增加一个余类周期，末点增加两倍字增益。 -/
theorem oddWordPath_translate (w : List ℕ) {x y : ℕ}
    (xp : 0 < x) (xe : x % 2 = 0) (ye : y % 2 = 0) (t : ℕ) :
    OddWordPath w (x + 2 * oddWordDen w * t) (y + 2 * oddWordGain w * t) ↔
    OddWordPath w x y := by
  have xp' : 0 < x + 2 * oddWordDen w * t := by positivity
  have xe' : (x + 2 * oddWordDen w * t) % 2 = 0 := by
    rw [mul_assoc]; omega
  have ye' : (y + 2 * oddWordGain w * t) % 2 = 0 := by
    rw [mul_assoc]; omega
  rw [oddWordPath_iff_affine w xp' xe' ye', oddWordPath_iff_affine w xp xe ye]
  rw [show oddWordDen w * (y + 2 * oddWordGain w * t + 2) =
    oddWordDen w * (y+2) + oddWordDen w * (2 * oddWordGain w * t) by ring]
  rw [show oddWordGain w * (x + 2 * oddWordDen w * t + 2) + oddWordOffset w =
    (oddWordGain w * (x+2) + oddWordOffset w) + oddWordDen w * (2 * oddWordGain w * t) by ring]
  exact ⟨Nat.add_right_cancel, fun eq ↦ congrArg (· + _) eq⟩

private theorem hasOddLabelWord_of_path (w : List ℕ) {x y : ℕ}
    (h : OddWordPath w x y) : HasOddLabelWord w x := by
  induction w generalizing x with
  | nil => trivial
  | cons k w ih => obtain ⟨z, edge, tail⟩ := h; exact ⟨z, edge, ih tail⟩

/-- 给定有限前缀，其所有正偶实现的起点和末点由同一个自然数参数确定。 -/
theorem oddWordPath_iff_ray (label : ℕ → ℕ) (n : ℕ) {x y : ℕ}
    (xp : 0 < x) (xe : x % 2 = 0) :
    let w := oddLabelPrefix label n
    let a := leastOddPrefixStart label n
    OddWordPath w x y ↔ ∃ b t : ℕ, OddWordPath w a b ∧
      x = a + 2 * oddWordDen w * t ∧ y = b + 2 * oddWordGain w * t := by
  let w := oddLabelPrefix label n
  let a := leastOddPrefixStart label n
  obtain ⟨ap, ae, aw⟩ := leastOddPrefixStart_valid label n
  obtain ⟨b, ab⟩ := oddWordPath_of_word w ae aw
  have be := oddWordPath_even w ab
  constructor
  · intro path
    have xw := hasOddLabelWord_of_path w path
    have le : a ≤ x := leastOddPrefixStart_le label ⟨xp, xe, xw⟩
    have eq := (hasOddLabelWord_iff_modEq w ae xe xp aw).mp xw
    have dvd := (Nat.modEq_iff_dvd' le).mp eq
    obtain ⟨t, ht⟩ := dvd
    have ex : x = a + 2 * oddWordDen w * t := by
      rw [oddWordDen, ← Nat.pow_succ', ← ht, Nat.add_sub_of_le le]
    have p := (oddWordPath_translate w ap ae be t).mpr ab
    rw [← ex] at p
    have ye := oddWordPath_even w path
    have pe := oddWordPath_even w p
    have d : 0 < oddWordDen w := by unfold oddWordDen; positivity
    have same := Nat.eq_of_mul_eq_mul_left d
      (((oddWordPath_iff_affine w xp xe ye).mp path).trans
        ((oddWordPath_iff_affine w xp xe pe).mp p).symm)
    exact ⟨b, t, ab, ex, Nat.add_right_cancel same⟩
  · rintro ⟨b', t, hb, rfl, rfl⟩
    exact (oddWordPath_translate w ap ae (oddWordPath_even w hb) t).mpr hb

/-- 读出唯一的提升数位只需要旧前缀的增益和其最小起点所到达的末点。 -/
theorem oddPrefixCarry_iff_local (label : ℕ → ℕ) (n y t : ℕ)
    (hy : OddWordPath (oddLabelPrefix label n) (leastOddPrefixStart label n) y)
    (ht : t < 2^(label n+1)) :
    t = oddPrefixCarry label n ↔
      (y/2 + 1 + oddWordGain (oddLabelPrefix label n) * t).factorization 2 = label n := by
  let w := oddLabelPrefix label n
  let x := leastOddPrefixStart label n
  let d := oddPrefixCarry label n
  let k := label n
  let M := 2 * oddWordDen w
  let A := oddWordGain w
  have hm : M = 2^(oddLabelWordClock w+1) := by simp [M, oddWordDen, pow_succ']
  have split : oddLabelPrefix label (n+1) = w ++ [k] := by
    unfold w k oddLabelPrefix
    rw [List.ofFn_add]
    simp [List.ofFn_succ]
  obtain ⟨xp, xe, _⟩ := leastOddPrefixStart_valid label n
  have ye := oddWordPath_even w hy
  have pos (s : ℕ) : 0 < x + M*s := by exact lt_of_lt_of_le xp (Nat.le_add_right _ _)
  have even (s : ℕ) : (x + M*s) % 2 = 0 := by dsimp [M]; rw [mul_assoc]; omega
  have path (s : ℕ) : OddWordPath w (x+M*s) (y+2*A*s) :=
    (oddWordPath_translate w xp xe ye s).mpr hy
  have forw (s : ℕ) (h : HasOddLabelWord (w ++ [k]) (x+M*s)) :
      (y/2 + 1 + A*s).factorization 2 = k := by
    obtain ⟨z, full⟩ := oddWordPath_of_word _ (even s) h
    obtain ⟨u, pre, z', edge, _⟩ := (oddWordPath_append_iff w [k] (even s)).mp full
    have ha := (oddWordPath_iff_affine w (pos s) (even s) edge.2.1).mp pre
    have hb := (oddWordPath_iff_affine w (pos s) (even s)
      (oddWordPath_even w (path s))).mp (path s)
    have he := ha.trans hb.symm
    have eu : u = y+2*A*s := by
      have hd : 0 < oddWordDen w := by unfold oddWordDen; positivity
      have h := Nat.eq_of_mul_eq_mul_left hd he
      omega
    have e := (nextWithOddCount_eq_factorization edge).symm
    rw [eu, mul_assoc (2 : ℕ), show (y + 2*(A*s))/2+1 = y/2+1+A*s by omega] at e
    exact e
  have atD : HasOddLabelWord (w ++ [k]) (x+M*d) := by
    have he := (oddPrefixCarry_spec label n).1
    rw [← hm] at he
    rw [← split, ← he]
    exact (leastOddPrefixStart_valid label (n+1)).2.2
  refine ⟨fun h ↦ h.symm ▸ forw d atD, fun h ↦ ?_⟩
  have zp : 0 < y+2*A*t := by
    have hn := nextN_source_le (oddWordPath_nextN hy)
    by_contra! no
    have y0 : y = 0 := by omega
    simp [y0] at hn
    omega
  have ze : (y+2*A*t)%2 = 0 := by rw [mul_assoc]; omega
  obtain ⟨z, edge⟩ := next_exists zp ze
  obtain ⟨k', e⟩ := next_iff_exists_odd_count.mp edge
  have hk := nextWithOddCount_eq_factorization e
  rw [mul_assoc (2 : ℕ), show (y + 2*(A*t))/2+1 = y/2+1+A*t by omega, h] at hk
  rw [hk] at e
  have atT : HasOddLabelWord (w ++ [k]) (x+M*t) :=
    hasOddLabelWord_of_path _
      ((oddWordPath_append_iff w [k] (even t)).mpr ⟨_, path t, z, e, rfl, e.2.2.1⟩)
  have eq := (hasOddLabelWord_iff_modEq _ (even t) (even d) (pos d) atT).mp atD
  have clock : 2^(oddLabelWordClock (w ++ [k])+1) = M * 2^(k+1) := by
    rw [hm, ← pow_add]
    congr 1
    simp [oddLabelWordClock, List.sum_append]
    omega
  rw [clock] at eq
  have mod := (Nat.ModEq.mul_left_cancel' (show M ≠ 0 by rw [hm]; positivity))
    (Nat.ModEq.add_left_cancel' x eq)
  change t % 2^(k+1) = d % 2^(k+1) at mod
  have ht' : t < 2^(k+1) := ht
  have hd' : d < 2^(k+1) := (oddPrefixCarry_spec label n).2
  rw [Nat.mod_eq_of_lt ht', Nat.mod_eq_of_lt hd'] at mod
  exact mod

end ChainReading

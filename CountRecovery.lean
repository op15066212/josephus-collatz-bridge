import WindowJosephus
import Mathlib.Data.Int.CardIntervalMod

/-! Counting odd inputs in ordinary Collatz paths.
See docs/CountRecovery.md for the statements, conventions and examples. -/

open JnextC CollatzIterate JosephusW CollatzC
namespace OrbitMass.PrimitiveWindows

/-- 两等分时，每一对相隔半圈的窗口的偏差互为相反数。 -/
theorem half_complement {p x a : ℕ} (loop : citer (2*p) x=x)
    (avg : countOdd (2*p) x=2*a) (i : ℕ) :
    countOdd p (citer i x) + countOdd p (citer (p+i) x) = 2*a := by
  have h := partition_total 2 p (citer i x)
  rw [odd_shift loop,avg] at h
  simpa [Finset.sum_range_succ, Accelerated.citer_add] using h
#print axioms half_complement

/-- A strict crossing anywhere in a finite segment needs two consecutive hits. -/
theorem window_crossing {p x a : ℕ} (i m : ℕ)
    (cross : (countOdd p (citer i x) < a ∧ a < countOdd p (citer (m+i) x)) ∨
      (a < countOdd p (citer i x) ∧ countOdd p (citer (m+i) x) < a)) :
    ∃ j : ℕ, j+2 ≤ m ∧ countOdd p (citer (j+i) x) = a ∧
      countOdd p (citer (j+1+i) x) = a := by
  let f := fun n => countOdd p (citer (n+i) x)
  have ends : (f 0 < a ∧ a < f m) ∨ (a < f 0 ∧ f m < a) := by simpa [f] using cross
  have pair (z : ℕ) : oddBit z + oddBit (collatz z) ≤ 1 := by
    unfold oddBit collatz
    split <;> split <;> omega
  have step (n : ℕ) : f n ≤ f (n+1)+1 ∧ f (n+1) ≤ f n+1 ∧
      f n ≤ f (n+2)+1 ∧ f (n+2) ≤ f n+1 := by
    let z := citer (n+i) x
    have h := slide p z
    have k := slide p (collatz z)
    have e : citer p (collatz z) = collatz (citer p z) := by
      change citer p (citer 1 z) = citer (p+1) z
      rw [Accelerated.citer_add]
    rw [e] at k
    have u := pair z
    have v := pair (citer p z)
    have e₁ : f (n+1) = countOdd p (collatz z) := by
      unfold f z
      rw [show n+1+i = (n+i)+1 by omega]; rfl
    have e₂ : f (n+2) = countOdd p (collatz (collatz z)) := by
      unfold f z
      rw [show n+2+i = (n+i)+2 by omega]; rfl
    rw [e₁,e₂]
    change countOdd p z ≤ _ ∧ _ ≤ countOdd p z + 1 ∧ countOdd p z ≤ _ ∧ _ ≤ countOdd p z + 1
    omega
  by_contra bad
  have avoid (n : ℕ) (hn : n+2 ≤ m) : f n ≠ a ∨ f (n+1) ≠ a := by
    by_contra! eq
    exact bad ⟨n,hn,eq.1,eq.2⟩
  have side (n : ℕ) (hn : n+1 ≤ m) :
      (f 0 < a → f n ≤ a ∧ f (n+1) ≤ a) ∧ (a < f 0 → a ≤ f n ∧ a ≤ f (n+1)) := by
    induction n with
    | zero => have h := step 0; omega
    | succ n ih =>
      have prev := ih (by omega)
      have s := step n
      have t := step (n+1)
      rw [show n+2 = n+1+1 by rfl] at s
      have d := avoid n (by omega)
      omega
  have hp : 0 < m := by
    by_contra! h
    interval_cases m
    omega
  have last := side (m-1) (by omega)
  rw [show m-1+1 = m by omega] at last
  omega
#print axioms window_crossing

/-- 初窗若未平分奇数步，则半圈终点之前必有两个相邻的平分窗。 -/
theorem half_adjacent {p x a : ℕ} (loop : citer (2*p) x=x)
    (avg : countOdd (2*p) x=2*a) (i : ℕ) (hne : countOdd p (citer i x) ≠ a) :
    ∃ j : ℕ, j+2 ≤ p ∧ countOdd p (citer (j+i) x) = a ∧
      countOdd p (citer (j+1+i) x) = a := by
  apply window_crossing i p
  have h := half_complement loop avg i
  omega
#print axioms half_adjacent

/-- 只试半圈内的偶数偏移就足够，正半圈长度排除空搜索。 -/
theorem half_even_hit {p x a : ℕ} (hp : 0 < p) (loop : citer (2*p) x=x)
    (avg : countOdd (2*p) x=2*a) (i : ℕ) :
    ∃ j : ℕ, j < p ∧ j % 2 = 0 ∧ countOdd p (citer (j+i) x) = a := by
  by_cases h : countOdd p (citer i x) = a
  · exact ⟨0,hp,rfl,by simpa using h⟩
  obtain ⟨j,hj,e,e'⟩ := half_adjacent loop avg i h
  by_cases b : j % 2 = 0
  · exact ⟨j,by omega,b,e⟩
  · exact ⟨j+1,by omega,by omega,e'⟩
#print axioms half_even_hit

private theorem citer_succ_right (a n : Nat) : citer (a + 1) n = citer a (collatz n) := by
  show collatz (citer a n) = citer a (collatz n)
  exact citer_comm a n

/-- `countEven` 的移位。 -/
private theorem countEven_shift (a b n : Nat) :
    countEven (a + b) n = countEven a n + countEven b (citer a n) := by
  induction a generalizing n with
  | zero =>
    rw [Nat.zero_add]
    show countEven b n = countEven 0 n + countEven b (citer 0 n)
    rw [show citer 0 n = n from rfl, show countEven 0 n = 0 from rfl]
    omega
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 from by omega]
    rw [show countEven ((a + b) + 1) n
      = (if n % 2 = 0 then 1 else 0) + countEven (a + b) (collatz n) from rfl]
    rw [show countEven (a + 1) n
      = (if n % 2 = 0 then 1 else 0) + countEven a (collatz n) from rfl]
    rw [show citer (a + 1) n = citer a (collatz n) from citer_succ_right a n]
    rw [ih (collatz n)]
    omega

/-- 奇数上 `citer 2 y = jiter 1 y`。 -/
private theorem citer_two_eq_jiter_one_of_odd (y : Nat) (hy : y % 2 = 1) :
    citer 2 y = jiter 1 y := by
  have h2 : collatz y = 3 * y + 1 := collatz_odd hy
  have hodd : (3 * y + 1) % 2 = 0 := by omega
  rw [show citer 2 y = collatz (collatz y) from rfl, h2, collatz_even hodd]
  show (3 * y + 1) / 2 = JosephusW.jnext y
  rfl

/-- `jiter i (jiter 1 x) = jiter (i+1) x`。 -/
private theorem jiter_shift_one (i x : Nat) : jiter i (jiter 1 x) = jiter (i + 1) x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    show JosephusW.jnext (jiter i (jiter 1 x)) = JosephusW.jnext (jiter (i + 1) x)
    rw [ih]

/-- **前 `k` 步全奇 ⟹ `countEven (2k) x = k`**。 -/
private theorem countEven_two_mul_of_all_odd (k : Nat) :
    ∀ x, (∀ i < k, jiter i x % 2 = 1) → countEven (2 * k) x = k := by
  induction k with
  | zero => intro x _; simp [countEven]
  | succ k ih =>
    intro x h
    have h0 : x % 2 = 1 := h 0 (by omega)
    have hc : citer 2 x = jiter 1 x := citer_two_eq_jiter_one_of_odd x h0
    have hce2 : countEven 2 x = 1 := by
      show (if x % 2 = 0 then 1 else 0) + countEven 1 (collatz x) = 1
      rw [ite_eq_right (by omega : ¬ x % 2 = 0)]
      show 0 + ((if collatz x % 2 = 0 then 1 else 0) + countEven 0 (collatz (collatz x))) = 1
      rw [collatz_odd h0]
      rw [ite_eq_left (by omega : (3 * x + 1) % 2 = 0)]
      rfl
    rw [show 2 * (k + 1) = 2 + 2 * k from by omega, countEven_shift 2 (2 * k) x, hc]
    have hik : countEven (2 * k) (jiter 1 x) = k := by
      exact ih (jiter 1 x) (fun i hi => by
        rw [jiter_shift_one]
        exact h (i + 1) (by omega))
    omega

/-- 同上，奇数步数也配平。 -/
private theorem countOdd_two_mul_of_all_odd (k x : Nat) (h : ∀ i < k, jiter i x % 2 = 1) :
    countOdd (2 * k) x = k := by
  have hce := countEven_two_mul_of_all_odd k x h
  have hsum := count_add x (2 * k)
  omega

private theorem iter_add_mul_pow_three (k c n : Nat) :
    Josephus32.iter k (n + c * 3 ^ k) = Josephus32.iter k n + c * 2 ^ k := by
  induction k generalizing n c with
  | zero =>
      show n + c * 3 ^ 0 = n + c * 2 ^ 0
      norm_num
  | succ k ih =>
      rw [Josephus32.iter_succ, Josephus32.iter_succ]
      have hstep : Josephus32.step (n + c * 3 ^ (k + 1)) = Josephus32.step n + (2 * c) * 3 ^ k := by
        unfold Josephus32.step
        have expand : 2 * (n + c * 3 ^ (k + 1)) = 2 * n + (2 * c * 3 ^ k) * 3 := by
          rw [pow_succ]; ring
        rw [expand, Nat.add_mul_div_right _ _ (by norm_num : 0 < 3)]
      rw [hstep, ih]
      ring

open JosephusW

/-- Some balanced cut has two even endpoints, not just equal odd counts. -/
theorem half_even_ends {p x a : ℕ} (hp : 0 < p) (loop : citer (2*p) x=x)
    (avg : countOdd (2*p) x=2*a) (i : ℕ) :
    ∃ j < p, countOdd p (citer (j+i) x) = a ∧
      citer (j+i) x % 2 = 0 ∧ citer (p+(j+i)) x % 2 = 0 := by
  let f := fun n => countOdd p (citer (n+i) x)
  let ok := fun n => f n = a ∧ citer (n+i) x % 2 = 0 ∧ citer (p+(n+i)) x % 2 = 0
  have pick (n : ℕ) (h : f n = a) (k : f (n+1) = a) : ok n ∨ ok (n+1) := by
    have e := slide p (citer (n+i) x)
    rw [Accelerated.citer_add] at e
    have h' : countOdd p (collatz (citer (n+i) x)) = a := by
      simpa only [f, show n+1+i = n+i+1 by omega, citer] using k
    unfold f at h
    rw [h,h'] at e
    unfold oddBit at e
    by_cases he : citer (n+i) x % 2 = 0
    · left; refine ⟨h,he,?_⟩; split_ifs at e <;> omega
    have o₁ : citer (n+i) x % 2 = 1 := by omega
    have o₂ : citer (p+(n+i)) x % 2 = 1 := by split_ifs at e <;> omega
    right; refine ⟨k,?_⟩
    rw [show n+1+i = n+i+1 by omega, ← Nat.add_assoc, citer, citer, collatz_odd o₁, collatz_odd o₂]
    omega
  have adjacent : ∃ n < p, f n = a ∧ f (n+1) = a := by
    by_cases h : f 0 = a
    · by_cases k : f 1 = a
      · exact ⟨0,hp,h,k⟩
      obtain ⟨n,hn,e,d⟩ := half_adjacent loop avg (1+i) k
      exact ⟨n+1,by omega,by simpa only [f, Nat.add_assoc] using e,
        by simpa only [f, Nat.add_assoc] using d⟩
    obtain ⟨n,hn,e,d⟩ := half_adjacent loop avg i (by simpa [f] using h)
    exact ⟨n,by omega,e,d⟩
  obtain ⟨n,hn,e,d⟩ := adjacent
  rcases pick n e d with u | u
  · exact ⟨n,hn,u⟩
  by_cases b : n+1 < p
  · exact ⟨n+1,b,u⟩
  rw [show n+1 = p by omega] at u
  obtain ⟨hu,hv,hw⟩ := u
  have back : citer (p+(p+i)) x = citer i x := by
    rw [show p+(p+i) = i+2*p by omega, ← Accelerated.citer_add, loop]
  rw [back] at hw
  have t := half_complement loop avg i
  unfold f at hu
  exact ⟨0,hp,by simpa using (show countOdd p (citer i x) = a by omega),
    by simpa using hw, by simpa using hv⟩
#print axioms half_even_ends

/-- Both opposite cuts admit the same Josephus-to-Collatz conversion. -/
theorem half_joint_bridge {p x a : ℕ} (hp : 0 < p) (loop : citer (2*p) x=x)
    (avg : countOdd (2*p) x=2*a) (i : ℕ) :
    ∃ j < p, ∀ t ∈ ({j+i,p+(j+i)} : Finset ℕ),
      countOdd p (citer t x) = a ∧ jnext (citer t x) = 3 * citer (t+1) x := by
  obtain ⟨j,hj,e,h,k⟩ := half_even_ends hp loop avg i
  have t := half_complement loop avg (j+i)
  refine ⟨j,hj,?_⟩
  intro r hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl
  · exact ⟨e, jnext_even _ h⟩
  · exact ⟨by omega, jnext_even _ k⟩
#print axioms half_joint_bridge

/-- A cut and its opposite are even; the half starting here has a odd steps. -/
def evenCut (p x a i : ℕ) : Prop :=
  countOdd p (citer i x) = a ∧ citer i x % 2 = 0 ∧ citer (p+i) x % 2 = 0

/-- A balanced cut slides to another balanced window exactly when the end bits match. -/
theorem half_slide_eq {p x a i : ℕ} (h : countOdd p (citer i x) = a) :
    countOdd p (citer (i+1) x) = a ↔ citer i x % 2 = citer (p+i) x % 2 := by
  have e := slide p (citer i x)
  rw [Accelerated.citer_add, h] at e
  rw [citer]
  unfold oddBit at e
  split_ifs at e <;> omega

/-- If the ends here are odd, both neighbouring cuts are even and balanced. -/
theorem half_odd_neighbors {p x a i : ℕ} (h : countOdd p (citer (i+1) x) = a)
    (l : citer (i+1) x % 2 = 1) (r : citer (p+(i+1)) x % 2 = 1) :
    evenCut p x a i ∧ evenCut p x a (i+2) := by
  have pre (z : ℕ) (hz : collatz z % 2 = 1) : z % 2 = 0 := by
    unfold collatz at hz
    split at hz <;> omega
  have u := pre (citer i x) l
  have v : citer (p+i) x % 2 = 0 := by
    rw [← Nat.add_assoc] at r
    exact pre _ r
  have e := slide p (citer i x)
  rw [Accelerated.citer_add] at e
  change _ + _ = _ + countOdd p (citer (i+1) x) at e
  simp [oddBit,u,v,h] at e
  refine ⟨⟨e,u,v⟩,(half_slide_eq h).mpr (by omega),?_⟩
  rw [show p+(i+2) = p+(i+1)+1 by omega]
  change collatz (citer (i+1) x) % 2 = 0 ∧ collatz (citer (p+(i+1)) x) % 2 = 0
  rw [collatz_odd l, collatz_odd r]
  omega

/-- Detect the absence of any further even cut by counts alone. At j = p-1
    compare with the window at p. This local test needs no return assumption. -/
theorem half_unique_iff {p x a i : ℕ} (hp : 3 ≤ p) :
    (∀ j, 0 < j → j < p → ¬ evenCut p x a (i+j)) ↔
    (∀ j, 0 < j → j < p → countOdd p (citer (i+j) x) = a →
      countOdd p (citer (i+j+1) x) ≠ a) := by
  constructor
  · intro unique j hj lt e d
    have eq := (half_slide_eq e).mp d
    by_cases b : citer (i+j) x % 2 = 0
    · exact unique j hj lt ⟨e,b,by omega⟩
    rw [show i+j = i+(j-1)+1 by omega] at e eq b
    obtain ⟨u,v⟩ := half_odd_neighbors e (by omega) (by omega)
    by_cases h : j = 1
    · rw [show i+(j-1)+2 = i+2 by omega] at v
      exact unique 2 (by omega) (by omega) v
    exact unique (j-1) (by omega) (by omega) u
  · rintro test j hj lt ⟨h,l,r⟩
    exact test j hj lt h ((half_slide_eq h).mpr (by omega))

/-- A unique cut forces opposite branches on the second Josephus move. -/
theorem half_unique_split {p x a i : ℕ} (hp : 3 ≤ p)
    (cut : evenCut p x a i) (uniq : ∀ j, 0 < j → j < p → ¬ evenCut p x a (i+j)) :
    (citer i x % 4 = 0 ∧ citer (p+i) x % 4 = 2 ∨
     citer i x % 4 = 2 ∧ citer (p+i) x % 4 = 0) ∧
    jnext (citer i x) % 2 ≠ jnext (citer (p+i) x) % 2 := by
  obtain ⟨e,l,r⟩ := cut
  have next := (half_slide_eq e).mpr (by omega)
  have diff : citer (i+1) x % 2 ≠ citer (p+(i+1)) x % 2 := by
    intro same
    exact (half_unique_iff hp).mp uniq 1 (by omega) (by omega) next ((half_slide_eq next).mpr same)
  rw [← Nat.add_assoc, citer, citer, collatz_even l, collatz_even r] at diff
  rw [jnext_even _ l,jnext_even _ r,collatz_even l,collatz_even r]
  omega

#print axioms half_slide_eq
#print axioms half_odd_neighbors
#print axioms half_unique_iff
#print axioms half_unique_split

/-- Finite segments, not new cycles. For p=2 a unique cut need not split.
    For p=4 a split need not be unique; offset 3 is detected only by using 4. -/
theorem half_split_boundaries :
    (evenCut 2 6 1 0 ∧ ¬ evenCut 2 6 1 1 ∧ countOdd 2 (citer 2 6) = 1 ∧
      jnext 6 % 2 = jnext (citer 2 6) % 2) ∧
    (evenCut 4 4 1 0 ∧ evenCut 4 4 1 3 ∧ countOdd 4 (citer 2 4) = 2 ∧
      countOdd 4 (citer 4 4) = 1 ∧ jnext 4 % 2 ≠ jnext (citer 4 4) % 2) := by
  unfold evenCut; decide
#print axioms half_split_boundaries

open JosephusW

/-- Once a balanced even cut is unique, all window counts through offset p
    lie on one weak side of a. No return or balance of the other half is needed. -/
theorem half_unique_side {p x a i : ℕ} (hp : 3 ≤ p)
    (cut : evenCut p x a i) (uniq : ∀ j, 0 < j → j < p → ¬ evenCut p x a (i+j)) :
    (∀ j ≤ p, countOdd p (citer (i+j) x) ≤ a) ∨
    (∀ j ≤ p, a ≤ countOdd p (citer (i+j) x)) := by
  let f := fun j => countOdd p (citer (i+j) x)
  have h₁ : f 1 = a := (half_slide_eq cut.1).mpr (by rw [cut.2.1,cut.2.2])
  have test := (half_unique_iff hp).mp uniq
  have h₂ : f 2 ≠ a := by
    simpa only [f, Nat.add_assoc] using test 1 (by omega) (by omega) h₁
  have avoid (j : ℕ) (hj : j ≤ p) : ¬ ((f 2 < a ∧ a < f j) ∨ (a < f 2 ∧ f j < a)) := by
    intro bad
    have bj : 2 ≤ j := by
      have h₀ : f 0 = a := cut.1
      by_contra! h
      interval_cases j <;> omega
    obtain ⟨k,hk,e,d⟩ := window_crossing (p:=p) (x:=x) (a:=a) (i+2) (j-2) (by
      rw [show j-2+(i+2) = i+j by omega]; exact bad)
    rw [show k+(i+2) = i+(k+2) by omega] at e
    rw [show k+1+(i+2) = i+(k+2)+1 by omega] at d
    exact test (k+2) (by omega) (by omega) e d
  change (∀ j ≤ p, f j ≤ a) ∨ (∀ j ≤ p, a ≤ f j)
  rcases Nat.lt_or_gt_of_ne h₂ with h | h
  · left; intro j hj; have u := avoid j hj; omega
  · right; intro j hj; have u := avoid j hj; omega
#print axioms half_unique_side

/-- The predecessor bits at p and 2p are forced by the two successor bits.
    For a finite segment only the two window counts need to agree. -/
theorem half_unique_flanks {p x a i : ℕ} (hp : 3 ≤ p)
    (cut : evenCut p x a i) (uniq : ∀ j, 0 < j → j < p → ¬ evenCut p x a (i+j))
    (last : countOdd p (citer (i+p) x) = a) :
    citer (i+p-1) x % 2 = citer (p+i+1) x % 2 ∧
    citer (i+2*p-1) x % 2 = citer (i+1) x % 2 := by
  have test := (half_unique_iff hp).mp uniq
  have one := (half_slide_eq cut.1).mpr (by rw [cut.2.1,cut.2.2])
  have two := test 1 (by omega) (by omega) one
  have back : countOdd p (citer (i+p-1) x) ≠ a := by
    intro eq
    rw [show i+p-1 = i+(p-1) by omega] at eq
    apply test (p-1) (by omega) (by omega) eq
    rw [show i+(p-1)+1 = i+p by omega]; exact last
  have h := slide p (citer (i+1) x)
  have k := slide p (citer (i+p-1) x)
  rw [Accelerated.citer_add,one,← Nat.add_assoc] at h
  rw [Accelerated.citer_add,show p+(i+p-1) = i+2*p-1 by omega] at k
  change _ + _ = _ + countOdd p (citer (i+1+1) x) at h
  change _ + _ = _ + countOdd p (citer (i+p-1+1) x) at k
  rw [show i+p-1+1 = i+p by omega,last] at k
  have side : (countOdd p (citer (i+1+1) x) ≤ a ∧ countOdd p (citer (i+p-1) x) ≤ a) ∨
      (a ≤ countOdd p (citer (i+1+1) x) ∧ a ≤ countOdd p (citer (i+p-1) x)) := by
    rw [show i+p-1 = i+(p-1) by omega, Nat.add_assoc i 1 1]
    rcases half_unique_side hp cut uniq with u | u
    · exact Or.inl ⟨u _ (by omega),u _ (by omega)⟩
    · exact Or.inr ⟨u _ (by omega),u _ (by omega)⟩
  unfold oddBit at h k
  split_ifs at h k <;> omega
#print axioms half_unique_flanks

/-- An exact residue dictionary for all inputs, with no orbit assumptions. -/
theorem jiter_two_residue (y : ℕ) : jiter 2 y % 27 = 23 ↔ y % 12 = 10 := by
  change jnext (jnext y) % 27 = 23 ↔ _
  unfold jnext
  omega
#print axioms jiter_two_residue

/-- Odd, even, odd gives an exact two-step Josephus residue. -/
private theorem odd_even_odd {z : ℕ} (pre : z % 2 = 1) (post : collatz z % 4 = 2) :
    collatz z % 12 = 10 ∧ jiter 2 (collatz z) % 27 = 23 := by
  rw [collatz_odd pre] at post ⊢
  rw [jiter_two_residue]
  omega

/-- Return identifies the final endpoint with the first. The mod-4 branch
    2 is then 10 mod 12, and two Josephus steps land in 23 mod 27. -/
theorem half_unique_residue {p x a i : ℕ} (hp : 3 ≤ p)
    (cut : evenCut p x a i) (uniq : ∀ j, 0 < j → j < p → ¬ evenCut p x a (i+j))
    (last : countOdd p (citer (i+p) x) = a) (loop : citer (i+2*p) x = citer i x) :
    (citer i x % 4 = 0 ∧ citer (p+i) x % 12 = 10 ∧ jiter 2 (citer (p+i) x) % 27 = 23) ∨
    (citer (p+i) x % 4 = 0 ∧ citer i x % 12 = 10 ∧ jiter 2 (citer i x) % 27 = 23) := by
  obtain ⟨u,v⟩ := half_unique_flanks hp cut uniq last
  rw [citer,collatz_even cut.2.2] at u
  rw [citer,collatz_even cut.2.1] at v
  have e : collatz (citer (i+p-1) x) = citer (p+i) x := by
    change citer (i+p-1+1) x = _
    rw [show i+p-1+1 = p+i by omega]
  have d : collatz (citer (i+2*p-1) x) = citer i x := by
    change citer (i+2*p-1+1) x = _
    rw [show i+2*p-1+1 = i+2*p by omega,loop]
  rcases (half_unique_split hp cut uniq).1 with ⟨l,r⟩ | ⟨l,r⟩
  · left; refine ⟨l,?_⟩
    rw [← e]; exact odd_even_odd (by omega) (by rw [e,r])
  · right; refine ⟨r,?_⟩
    rw [← d]; exact odd_even_odd (by omega) (by rw [d,l])
#print axioms half_unique_residue

/-- Equal counts alone do not identify the terminal value with the initial one. -/
theorem no_return_boundary :
    evenCut 3 26 1 0 ∧ (∀ j, 0 < j → j < 3 → ¬ evenCut 3 26 1 j) ∧
      countOdd 3 (citer 3 26) = 1 ∧ citer 6 26 ≠ 26 ∧
      26 % 12 ≠ (10:ℕ) ∧ jiter 2 26 % 27 ≠ 23 := by
  refine ⟨by unfold evenCut; decide,?_,by decide⟩
  intro j hj hj'
  interval_cases j <;> unfold evenCut <;> decide
#print axioms no_return_boundary

open CollatzC

/-- One period of the input word changes the output by this much.
    An unpaired final odd step contributes a factor of two. -/
def branchGain (p r : ℕ) := 3^countOdd p r * 2^(bits p r - countEven p r)

/-- Translating any start in the same branch preserves the word and shifts its end. -/
theorem branch_shift {p r x : ℕ} (h : pattern p r = pattern p x) (t : ℕ) :
    pattern p r = pattern p (x + 2^bits p r * t) ∧
    citer p (x + 2^bits p r * t) = citer p x + branchGain p r * t := by
  let y := x + 2^bits p r * t
  have g : pattern p r = pattern p y := by
    apply (pattern_iff_bits _ _ _).mpr
    exact ((pattern_iff_bits _ _ _).mp h).trans (by
      unfold y Nat.ModEq
      rw [Nat.add_mul_mod_self_left])
  refine ⟨g,?_⟩
  have form (z : ℕ) (hz : pattern p r = pattern p z) :
      2^countEven p r * citer p z = 3^countOdd p r * z + cOf p r := by
    have odd := countOdd_pattern p hz
    have even : countEven p r = countEven p z := by
      have cr := count_add r p
      have cz := count_add z p
      omega
    rw [even,odd,cOf_pattern p hz,iterate_cOf]
  have le : countEven p r ≤ bits p r := by unfold bits; omega
  have gain : 2^countEven p r * branchGain p r = 3^countOdd p r * 2^bits p r := by
    unfold branchGain
    rw [mul_left_comm,← pow_add,Nat.add_sub_of_le le]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^countEven p r by positivity)
  change 2^countEven p r * citer p y = _
  rw [Nat.mul_add,form y g,form x h,← Nat.mul_assoc (2^countEven p r) (branchGain p r),gain]
  unfold y
  ring

/-- Cancel the common factor of the modulus and the step. -/
theorem branch_dvd {m s t : ℕ} (hm : 0 < m) :
    m ∣ s*t ↔ m / m.gcd s ∣ t := by
  constructor
  · intro d
    have h : s*t ≡ s*0 [MOD m] := by simpa [Nat.modEq_zero_iff_dvd] using d
    exact Nat.modEq_zero_iff_dvd.mp (h.cancel_left_div_gcd hm)
  · intro d
    have w := Nat.mul_dvd_mul (Nat.gcd_dvd_right m s) d
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at w

/-- Within one word, the output modulo B determines the input modulo n
    exactly when the reduced input period divides the reduced output period. -/
theorem branch_recover_iff {p r n B : ℕ} (hn : 0 < n) (hb : 0 < B) :
    (∀ x y, pattern p r = pattern p x → pattern p r = pattern p y →
      citer p x % B = citer p y % B → x % n = y % n) ↔
    n / n.gcd (2^bits p r) ∣ B / B.gcd (branchGain p r) := by
  have step (x t : ℕ) (hx : pattern p r = pattern p x) :
      (citer p x % B = citer p (x + 2^bits p r * t) % B ↔ B / B.gcd (branchGain p r) ∣ t) ∧
      (x % n = (x + 2^bits p r * t) % n ↔ n / n.gcd (2^bits p r) ∣ t) := by
    rw [(branch_shift hx t).2]
    constructor
    · change citer p x ≡ citer p x + _ [MOD B] ↔ _
      rw [Nat.modEq_iff_dvd' (by omega), Nat.add_sub_cancel_left, branch_dvd hb]
    · change x ≡ x + _ [MOD n] ↔ _
      rw [Nat.modEq_iff_dvd' (by omega), Nat.add_sub_cancel_left, branch_dvd hn]
  constructor
  · intro recover
    let t := B / B.gcd (branchGain p r)
    obtain ⟨u,v⟩ := step r t rfl
    exact v.mp (recover r _ rfl (branch_shift (x:=r) (p:=p) (r:=r) rfl t).1 (u.mpr dvd_rfl))
  · intro d
    have ordered (x y : ℕ) (hx : pattern p r = pattern p x) (hy : pattern p r = pattern p y)
        (le : x ≤ y) (eq : citer p x % B = citer p y % B) : x % n = y % n := by
      have diff := ((pattern_iff_bits _ _ _).mp hx).symm.trans ((pattern_iff_bits _ _ _).mp hy)
      obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' le).mp diff
      rw [show y = x + 2^bits p r * t by omega] at eq ⊢
      obtain ⟨u,v⟩ := step x t hx
      exact v.mpr (dvd_trans d (u.mp eq))
    intro x y hx hy eq
    rcases le_total x y with h | h
    · exact ordered x y hx hy h eq
    exact (ordered y x hy hx h eq.symm).symm

#print axioms branch_shift
#print axioms branch_dvd
#print axioms branch_recover_iff

/-- To recover a parameter modulo N from multiples of s modulo B,
    each prime factor of s costs its full power if it divides N. -/
theorem branch_prime_cost {N B s q M : ℕ} (hq : Nat.Prime q) (k : ℕ)
    (base : ∀ b, (∀ t, b ∣ s*t → N ∣ t) ↔ M ∣ b) :
    (∀ t, B ∣ (q^k*s)*t → N ∣ t) ↔ (if q ∣ N then q^k else 1) * M ∣ B := by
  by_cases h : q ∣ N
  · rw [ite_eq_left h]
    induction k generalizing B with
    | zero => simpa using base B
    | succ k ih =>
      constructor
      · intro recov
        obtain ⟨b,rfl⟩ := dvd_trans h (recov B (dvd_mul_left _ _))
        rw [pow_succ',mul_assoc]
        apply Nat.mul_dvd_mul_left
        apply (ih (B:=b)).mp
        intro t ht
        apply recov
        rw [pow_succ',mul_assoc q,mul_assoc q]
        exact Nat.mul_dvd_mul_left _ ht
      · rintro ⟨b,rfl⟩ t ht
        rw [pow_succ',mul_assoc q,mul_assoc q,mul_assoc q,mul_assoc q] at ht
        exact (ih (B:=q^k*M*b)).mpr (dvd_mul_right _ _) t
          (Nat.dvd_of_mul_dvd_mul_left hq.pos ht)
  · rw [ite_eq_right h,one_mul,← base]
    constructor
    · intro recov t ht
      apply recov
      rw [mul_assoc]
      exact dvd_mul_of_dvd_right ht _
    · intro recov t ht
      apply ((hq.coprime_iff_not_dvd.mpr h).symm.pow_right k).dvd_of_dvd_mul_left
      apply recov
      rw [mul_left_comm,← mul_assoc]
      exact ht

/-- Smallest positive output modulus for recovering the start in a given word. -/
def branchMod (p r n : ℕ) :=
  let N := n / n.gcd (2^bits p r)
  (if 3 ∣ N then 3^countOdd p r else 1) *
    ((if 2 ∣ N then 2^(bits p r - countEven p r) else 1) * N)

/-- All admissible positive output moduli are multiples of the stated minimum. -/
theorem branch_min_iff {p r n B : ℕ} (hn : 0 < n) (hb : 0 < B) :
    (∀ x y, pattern p r = pattern p x → pattern p r = pattern p y →
      citer p x % B = citer p y % B → x % n = y % n) ↔ branchMod p r n ∣ B := by
  let N := n / n.gcd (2^bits p r)
  have base (b : ℕ) : (∀ t, b ∣ 1*t → N ∣ t) ↔ N ∣ b := by
    simp only [one_mul]
    exact ⟨fun h => h b dvd_rfl,fun h _ d => dvd_trans h d⟩
  have two (b : ℕ) := branch_prime_cost (B:=b) Nat.prime_two (bits p r - countEven p r) base
  simp only [mul_one] at two
  rw [branch_recover_iff hn hb]
  have main := branch_prime_cost (B:=B) Nat.prime_three (countOdd p r) two
  refine Iff.trans ?_ main
  constructor
  · intro d t ht
    exact dvd_trans d ((branch_dvd hb).mp ht)
  · intro h
    exact h _ ((branch_dvd hb).mpr dvd_rfl)

#print axioms branch_prime_cost
#print axioms branch_min_iff

/-- The modulus in the divisibility criterion is itself admissible and least. -/
theorem branch_least {p r n : ℕ} (hn : 0 < n) :
    IsLeast {B : ℕ | 0 < B ∧ ∀ x y, pattern p r = pattern p x → pattern p r = pattern p y →
      citer p x % B = citer p y % B → x % n = y % n} (branchMod p r n) := by
  have pos : 0 < branchMod p r n := by
    have h : 0 < n / n.gcd (2^bits p r) :=
      Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hn)
    unfold branchMod
    dsimp only
    split_ifs <;> positivity
  refine ⟨⟨pos,(branch_min_iff hn pos).mpr dvd_rfl⟩,?_⟩
  rintro B ⟨hb,h⟩
  exact Nat.le_of_dvd hb ((branch_min_iff hn hb).mp h)

/-- Last odd step matters. On odd-even-odd, 2 fails for n=8 and 4 is optimal. -/
theorem branch_last_odd_example :
    pattern 3 3 = pattern 3 7 ∧ citer 3 3 = 16 ∧ citer 3 7 = 34 ∧
    citer 3 3 % 2 = citer 3 7 % 2 ∧ 3 % 8 ≠ (7:ℕ) % 8 ∧
    branchMod 3 3 8 = 4 ∧ branchMod 3 3 12 = 27 ∧ branchMod 3 3 5 = 5 := by
  decide

#print axioms branch_least
#print axioms branch_last_odd_example

/-- The two different three-step words EEO and OEE meet with equal counts. -/
theorem adjacent_three (t : ℕ) :
    citer 3 (8*t+4) = 6*t+4 ∧ citer 3 (8*t+5) = 6*t+4 ∧
    countOdd 3 (8*t+4) = 1 ∧ countOdd 3 (8*t+5) = 1 := by
  have e : collatz (8*t+4) = 4*t+2 := by rw [collatz_even (by omega)]; omega
  have f : collatz (4*t+2) = 2*t+1 := by rw [collatz_even (by omega)]; omega
  have g : collatz (8*t+5) = 24*t+16 := by rw [collatz_odd (by omega)]; omega
  have h : collatz (24*t+16) = 12*t+8 := by rw [collatz_even (by omega)]; omega
  simp only [citer, countOdd, e, f, g, h, collatz_odd (show (2*t+1)%2 = 1 by omega),
    collatz_even (show (12*t+8)%2 = 0 by omega)]
  split_ifs <;> omega

/-- A shifted alternating block, preceded by s extra halvings. -/
theorem count_shifted_pairs (k s z : ℕ) (h : 2^k ∣ z+1) :
    countOdd (s+2*k) (2^s*(2*z)) = k := by
  induction s with
  | succ s ih =>
    rw [Nat.succ_add, pow_succ', Nat.mul_assoc, countOdd, collatz_even (by omega)]
    rw [Nat.mul_div_cancel_left _ (by decide), ih]
    split <;> omega
  | zero =>
    simp only [Nat.zero_add,pow_zero,one_mul]
    have hc := countOdd_two_mul_of_all_odd k z ((jiter_odd_prefix_iff k z).mpr h)
    have hl := slide (2*k) (2*z)
    have e : collatz (2*z) = z := by rw [collatz_even (by omega)]; omega
    rw [e,hc] at hl
    have he : citer (2*k) (2*z) % 2 = 0 := by
      cases k with
      | zero => simp [citer]
      | succ k =>
        have ho := (jiter_odd_prefix_iff (k+1) z).mpr h k (by omega)
        rw [jiter_eq_citer_two_mul_of_dvd k z (dvd_trans (Nat.pow_dvd_pow _ (by omega)) h)] at ho
        rw [show 2*(k+1) = 2*k+1+1 by omega, citer, citer, citer_comm, e,collatz_odd ho]
        omega
    unfold oddBit at hl
    split_ifs at hl <;> omega

/-- Force 6*t+4 = 2^s*(2*z) and the next k paired moves at z. -/
theorem adjacent_tail (k s L : ℕ) :
    ∃ t z : ℕ, L ≤ t ∧ 6*t+4 = 2^s*(2*z) ∧ 2^k ∣ z+1 := by
  have cop : Nat.Coprime 3 (2^k) := (show Nat.Coprime 3 2 by decide).pow_right _
  obtain ⟨w,hw,hd⟩ := Nat.chineseRemainder cop (2^s*2+1) 0
  let z := w + 3*(2^k*(L+2)) - 1
  have hz : z+1 = w + 3*(2^k*(L+2)) := by
    have b : L+2 ≤ 2^k*(L+2) := Nat.le_mul_of_pos_left _ (by positivity)
    unfold z; omega
  have z3 : z ≡ 2^s*2 [MOD 3] := by
    unfold Nat.ModEq at hw ⊢; omega
  have y3 : 2^s*z ≡ 2 [MOD 3] := by
    apply (z3.mul_left (2^s)).trans
    rw [← Nat.mul_assoc, ← mul_pow]
    simpa using (((show 2*2 ≡ 1 [MOD 3] by decide).pow s).mul_right 2)
  have b : L+2 ≤ 2^k*(L+2) := Nat.le_mul_of_pos_left _ (by positivity)
  have c : z ≤ 2^s*z := Nat.le_mul_of_pos_left _ (by positivity)
  unfold Nat.ModEq at y3
  refine ⟨2^s*z/3,z,by omega,?_,?_⟩
  · rw [show 2^s*(2*z) = 2*(2^s*z) by ring]; omega
  rw [hz]
  exact dvd_add (Nat.modEq_zero_iff_dvd.mp hd)
    (dvd_mul_of_dvd_right (Nat.dvd_mul_right _ _) _)

/-- Losing the order of the parity bits can erase every nontrivial
    start residue, even when the full endpoint is known. -/
theorem count_adjacent_collision (p a L : ℕ) (ha : 0 < a) (hp : 2*a < p) :
    ∃ x, L < x ∧ countOdd p x = a ∧ countOdd p (x+1) = a ∧
      citer 3 x = citer 3 (x+1) ∧ citer p x = citer p (x+1) := by
  let k := a-1
  let s := p-2*a-1
  obtain ⟨t,z,ht,e,d⟩ := adjacent_tail k s L
  obtain ⟨u,v,b,c⟩ := adjacent_three t
  refine ⟨8*t+4,by omega,?_⟩
  rw [show 8*t+4+1 = 8*t+5 by omega,show p = 3+(s+2*k) by unfold s k; omega,
    odd_append 3,odd_append 3,b,c,u,v,e,count_shifted_pairs k s z d]
  rw [Nat.add_comm 3, ← Accelerated.citer_add (s+2*k) 3, ← Accelerated.citer_add (s+2*k) 3, u,v]
  unfold k
  simp only [and_true]
  omega

/-- Even recording the exact endpoint cannot recover any nontrivial residue. -/
theorem count_no_recovery (p a n B L : ℕ) (ha : 0 < a) (hp : 2*a < p) (hn : 2 ≤ n) :
    ¬ (∀ x y, L < x → L < y → countOdd p x = a → countOdd p y = a →
      citer p x % B = citer p y % B → x % n = y % n) := by
  obtain ⟨x,hl,hx,hy,_,e⟩ := count_adjacent_collision p a L ha hp
  intro recov
  have h : x ≡ x+1 [MOD n] := recov x (x+1) hl (by omega) hx hy (by rw [e])
  have d := (Nat.modEq_iff_dvd' (by omega : x ≤ x+1)).mp h
  have : n ∣ 1 := by simpa using d
  have := Nat.dvd_one.mp this
  omega

#print axioms adjacent_three
#print axioms count_shifted_pairs
#print axioms adjacent_tail
#print axioms count_adjacent_collision
#print axioms count_no_recovery

/-- A two-step block contains at most one odd input. When it contains one,
    the final value distinguishes OE (2 mod 3) from EO (1 mod 3). -/
theorem count_pair_bound (x : ℕ) : countOdd 2 x ≤ 1 := by
  simp only [countOdd, collatz]
  split_ifs <;> omega

theorem count_pairs_bound (a x : ℕ) : countOdd (2*a) x ≤ a := by
  induction a with
  | zero => simp [countOdd]
  | succ a ih =>
    rw [show 2*(a+1) = 2*a+2 by omega, odd_append]
    have h := count_pair_bound (citer (2*a) x)
    omega

/-- At saturation every two steps contain an odd input, so compression
    recovers the entire start, without knowing the order of the bits. -/
theorem count_pairs_decode (a x : ℕ) (hx : countOdd (2*a) x = a) :
    Josephus32.iter a (citer (2*a) x) = x := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [show 2*(a+1) = 2*a+2 by omega, odd_append] at hx
    have bx := count_pairs_bound a x
    have cx := count_pair_bound (citer (2*a) x)
    have h : countOdd 2 (citer (2*a) x) = 1 := by omega
    have u : citer (2*a) x % 4 ≠ 0 := by
      intro e
      have d : citer (2*a) x % 2 = 0 := by omega
      simp only [countOdd,collatz_even d, d] at h
      split_ifs at h <;> omega
    rw [show 2*(a+1) = 2+2*a by omega, ← Accelerated.citer_add, Josephus32.iter_succ]
    change Josephus32.iter a (Josephus32.step (collatz (collatz (citer (2*a) x)))) = x
    rw [(josephus_step_collatz_two_eq_self_iff _).mpr (Or.inr u)]
    exact ih (by omega)

/-- Pad to 2a steps. The extra segment must contain no odd input. -/
theorem count_pad_decode {p a x : ℕ} (hp : p ≤ 2*a) (hx : countOdd p x = a) :
    Josephus32.iter a (citer (2*a-p) (citer p x)) = x := by
  have h := odd_append p (2*a-p) x
  rw [show p+(2*a-p) = 2*a by omega,hx] at h
  have b := count_pairs_bound a x
  rw [Accelerated.citer_add, Nat.sub_add_cancel hp]
  exact count_pairs_decode a x (by omega)

theorem zero_count_decode {p x : ℕ} (hx : countOdd p x = 0) :
    2^p*citer p x = x := by
  induction p generalizing x with
  | zero => simp [citer]
  | succ p ih =>
    rw [countOdd] at hx
    split at hx
    · rename_i ev
      rw [citer_succ_right,pow_succ',Nat.mul_assoc,ih (by omega),collatz_even ev]
      omega
    · omega

/-- Sharp threshold for exact decoding from endpoint and odd count alone. -/
theorem count_decode_iff (p a L : ℕ) :
    (∀ x y, L < x → L < y → countOdd p x = a → countOdd p y = a →
      citer p x = citer p y → x = y) ↔ a = 0 ∨ p ≤ 2*a := by
  constructor
  · intro h
    by_contra! bad
    obtain ⟨x,hl,hx,hy,_,e⟩ := count_adjacent_collision p a L (by omega) bad.2
    have := h x (x+1) hl (by omega) hx hy e
    omega
  · intro h x y _ _ hx hy e
    rcases h with rfl | hp
    · exact (zero_count_decode hx).symm.trans (by rw [e,zero_count_decode hy])
    exact (count_pad_decode hp hx).symm.trans (by rw [e,count_pad_decode hp hy])

#print axioms count_pair_bound
#print axioms count_pairs_bound
#print axioms count_pairs_decode
#print axioms count_pad_decode
#print axioms zero_count_decode
#print axioms count_decode_iff

/-- Recovery with only the saturated count, uniformly beyond a cutoff. -/
def pairRecovery (a n B L : ℕ) : Prop :=
  ∀ x y, L < x → L < y → countOdd (2*a) x = a → countOdd (2*a) y = a →
    citer (2*a) x ≡ citer (2*a) y [MOD B] → x ≡ y [MOD n]

/-- The two alternating words, starting at z and 2z respectively. -/
theorem pair_alternating {a z q : ℕ} (h : z+1 = 2^a*q) :
    (countOdd (2*a) z = a ∧ citer (2*a) z + 1 = 3^a*q) ∧
    (countOdd (2*a) (2*z) = a ∧ citer (2*a) (2*z) + 2 = 2*(3^a*q)) := by
  have d : 2^a ∣ z+1 := ⟨q,h⟩
  have e := citer_two_mul_odd_residue_quotient a z q d h
  refine ⟨⟨countOdd_two_mul_of_all_odd a z ((jiter_odd_prefix_iff a z).mpr d),e⟩,
    by simpa using count_shifted_pairs a 0 z d,?_⟩
  cases a with
  | zero => simp at h; simp [citer]; omega
  | succ k =>
    have ho := (jiter_odd_prefix_iff (k+1) z).mpr d k (by omega)
    rw [jiter_eq_citer_two_mul_of_dvd k z (dvd_trans (Nat.pow_dvd_pow _ (by omega)) d)] at ho
    have f : collatz (2*z) = z := by rw [collatz_even (by omega)]; omega
    rw [show 2*(k+1) = 2*k+1+1 by omega, citer, citer, citer_comm, f, collatz_odd ho]
    rw [show 2*(k+1) = 2*k+1+1 by omega, citer, citer, collatz_odd ho,
      collatz_even (by omega)] at e
    omega

/-- Comparing two all-OE paths detects the remaining multiplier. -/
theorem pair_recover_shift {a n B L : ℕ} (h : pairRecovery a n B L)
    (c : ℕ) (hc : B ∣ 3^a*c) : n ∣ 2^a*c := by
  let q := L+2
  have big : L+2 ≤ 2^a*q := Nat.le_mul_of_pos_left _ (by positivity)
  let x := 2^a*q-1
  have hx : x+1 = 2^a*q := by unfold x; omega
  have hy : x+2^a*c+1 = 2^a*(q+c) := by rw [Nat.mul_add]; omega
  obtain ⟨u,e⟩ := (pair_alternating hx).1
  obtain ⟨v,f⟩ := (pair_alternating hy).1
  rw [Nat.mul_add] at f
  have w := h x (x+2^a*c) (by omega) (by omega) u v (by
    rw [Nat.modEq_iff_dvd' (by omega),show citer (2*a) (x+2^a*c) - citer (2*a) x = 3^a*c by omega]
    exact hc)
  simpa using (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mp w

/-- OE followed by k copies of EO. -/
theorem pair_mixed {k y r : ℕ} (h : 3*y+5 = 2^(k+1+1)*r) :
    countOdd (2*(k+1)) y = k+1 ∧ citer (2*(k+1)) y + 2 = 2*(3^k*r) := by
  rw [pow_succ',pow_succ',Nat.mul_assoc,Nat.mul_assoc] at h
  let z := 2^k*r-1
  have hz : z+1 = 2^k*r := by unfold z; omega
  have hy : y % 2 = 1 := by omega
  have he : (3*y+1) % 2 = 0 := by omega
  have e : citer 2 y = 2*z := by
    change collatz (collatz y) = _
    rw [collatz_odd hy,collatz_even he]
    omega
  have f : countOdd 2 y = 1 := by simp [countOdd,hy,collatz_odd hy,he]
  obtain ⟨u,v⟩ := (pair_alternating hz).2
  rw [show 2*(k+1) = 2+2*k by omega,odd_append,f,e,u,Nat.add_comm 2,
    ← Accelerated.citer_add (2*k) 2,e]
  exact ⟨by omega,v⟩

/-- A missing factor of three forces the target modulus to divide one. -/
theorem pair_recover_three {a n B L : ℕ} (hn : 2 ≤ n) (h : pairRecovery a n B L) :
    3^a ∣ B := by
  by_contra miss
  cases a with
  | zero => simp at miss
  | succ k =>
    obtain ⟨e,c,hc,hB⟩ := Nat.exists_eq_pow_mul_and_not_dvd
      (show B ≠ 0 by rintro rfl; simp at miss) 3 (by decide)
    have he : e ≤ k := by
      by_contra! g
      exact miss (hB ▸ dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 g) c)
    have d : B ∣ 3^k*c := hB ▸ Nat.mul_dvd_mul (Nat.pow_dvd_pow 3 he) dvd_rfl
    have dn := pair_recover_shift h c (by rw [pow_succ',Nat.mul_assoc]; exact dvd_mul_of_dvd_right d _)
    let u := 2^(k+1)*c
    have cop : Nat.Coprime 3 u :=
      ((show Nat.Coprime 3 2 by decide).pow_right _).mul_right
        (Nat.prime_three.coprime_iff_not_dvd.mpr hc)
    obtain ⟨t,ht,ht'⟩ : ∃ t : ℕ, u*t % 3 = 1 ∧ 3*L+6 ≤ u*t := by
      have hu := Nat.prime_three.coprime_iff_not_dvd.mp cop
      rw [Nat.dvd_iff_mod_eq_zero] at hu
      have b : 3*L+6 ≤ u*(3*L+6) := Nat.le_mul_of_pos_left _ (by omega)
      by_cases r : u%3 = 1
      · exact ⟨3*L+6+1,by rw [Nat.mul_add, Nat.mul_add, mul_left_comm u 3]; omega,by rw [Nat.mul_add]; omega⟩
      exact ⟨3*L+6+2,by rw [Nat.mul_add, Nat.mul_add, mul_left_comm u 3]; omega,by rw [Nat.mul_add]; omega⟩
    let z := u*t-1
    let y := (2*(u*t)-5)/3
    have hz : z+1 = u*t := by unfold z; omega
    have hy : 3*y+5 = 2*(u*t) := by unfold y; omega
    have zz : z+1 = 2^(k+1)*(c*t) := by rw [hz,← mul_assoc]
    have yy : 3*y+5 = 2^(k+1+1)*(c*t) := by rw [hy,pow_succ',mul_assoc]; ring
    obtain ⟨f,g⟩ := (pair_alternating zz).2
    obtain ⟨i,j⟩ := pair_mixed yy
    have bd : B ∣ 2*(3^k*(c*t)) := by
      rw [← mul_assoc (3^k)]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left d t) _
    have same : citer (2*(k+1)) (2*z) ≡ citer (2*(k+1)) y [MOD B] := by
      apply Nat.ModEq.add_right_cancel' 2
      rw [g,j,pow_succ',show 2*(3*3^k*(c*t)) = 3*(2*(3^k*(c*t))) by ring]
      exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right bd 3)).trans
        (Nat.modEq_zero_iff_dvd.mpr bd).symm
    have xy := h (2*z) y (by omega) (by omega) f i same
    have du : n ∣ u*t := dvd_mul_of_dvd_left dn t
    have zero : 2*z+2 ≡ 0 [MOD n] := Nat.modEq_zero_iff_dvd.mpr (by
      rw [show 2*z+2 = 2*(u*t) by omega]; exact dvd_mul_of_dvd_right du _)
    have yz := Nat.modEq_zero_iff_dvd.mp ((xy.symm.add_right 2).trans zero)
    have dy : n ∣ 3*y+5 := by rw [hy]; exact dvd_mul_of_dvd_right du _
    have one : n ∣ 1 := by
      have e : 3*(y+2) ≡ 3*y+5 [MOD n] :=
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right yz 3)).trans
          (Nat.modEq_zero_iff_dvd.mpr dy).symm
      have f := (Nat.modEq_iff_dvd' (by omega)).mp e.symm
      rwa [show 3*(y+2)-(3*y+5) = 1 by omega] at f
    have := Nat.dvd_one.mp one
    omega

/-- Exact threshold for all saturated words together, even above an arbitrary L. -/
theorem pair_recover_iff {a n B L : ℕ} (hn : 2 ≤ n) :
    pairRecovery a n B L ↔ 3^a * (n / n.gcd (2^a)) ∣ B := by
  constructor
  · intro h
    obtain ⟨c,rfl⟩ := pair_recover_three hn h
    exact Nat.mul_dvd_mul_left _ ((branch_dvd (by omega : 0 < n)).mp
      (pair_recover_shift h c dvd_rfl))
  · intro d x y _ _ hx hy eq
    have ordered (u v : ℕ) (le : u ≤ v) (same : u ≡ v [MOD B]) :
        Josephus32.iter a u ≡ Josephus32.iter a v [MOD n] := by
      obtain ⟨c,hc⟩ := dvd_trans d ((Nat.modEq_iff_dvd' le).mp same)
      let t := n / n.gcd (2^a) * c
      have e : v = u + t * 3^a := by
        rw [mul_assoc,mul_comm (3^a)] at hc
        unfold t
        omega
      have ht : n ∣ 2^a*t := (branch_dvd (by omega : 0 < n)).mpr (dvd_mul_right _ _)
      rw [e,iter_add_mul_pow_three, Nat.modEq_iff_dvd' (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left,mul_comm]
      exact ht
    rw [← count_pairs_decode a x hx,← count_pairs_decode a y hy]
    rcases le_total (citer (2*a) x) (citer (2*a) y) with h | h
    · exact ordered _ _ h eq
    exact (ordered _ _ h eq.symm).symm

#print axioms pair_alternating
#print axioms pair_recover_shift
#print axioms pair_mixed
#print axioms pair_recover_three
#print axioms pair_recover_iff

/-- The number of odd inputs is at most the ceiling of half the length. -/
theorem count_ceil_bound (p x : ℕ) : 2*countOdd p x ≤ p+1 := by
  have b := count_pairs_bound ((p+1)/2) x
  have e := odd_append p (2*((p+1)/2)-p) x
  rw [show p+(2*((p+1)/2)-p) = 2*((p+1)/2) by omega] at e
  omega

/-- At length 2k+1 the maximum forces the alternating word ending in odd. -/
theorem count_peak_iff (k x : ℕ) :
    countOdd (2*k+1) x = k+1 ↔ 2^(k+1) ∣ x+1 := by
  induction k generalizing x with
  | zero =>
    simp only [countOdd, Nat.dvd_iff_mod_eq_zero]
    split <;> omega
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+1+1 by omega, countOdd, pow_succ' 2 (k+1)]
    by_cases e : x%2 = 0
    · have h := count_pairs_bound (k+1) (collatz x)
      rw [show 2*(k+1) = 2*k+2 by omega] at h
      rw [ite_eq_left e]
      constructor
      · omega
      · intro d
        have h₂ : 2 ∣ x+1 := dvd_trans (Nat.dvd_mul_right _ _) d
        rw [Nat.dvd_iff_mod_eq_zero] at h₂
        omega
    have u : (3*x+1)%2 = 0 := by omega
    rw [ite_eq_right e, countOdd, collatz_odd (by omega), ite_eq_left u, collatz_even u]
    have c := (show Nat.Coprime 2 3 by decide).pow_left (k+2)
    rw [pow_succ' 2 (k+1)] at c
    have f : 2*((3*x+1)/2+1) = 3*(x+1) := by omega
    rw [← c.dvd_mul_left, ← f, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2), ← ih]
    omega

theorem count_peak_end {k x q : ℕ} (h : x+1 = 2^(k+1)*q) :
    countOdd (2*k+1) x = k+1 ∧ citer (2*k+1) x + 2 = (3^(k+1)*2)*q := by
  have d : 2^(k+1) ∣ x+1 := ⟨q,h⟩
  refine ⟨(count_peak_iff k x).mpr d,?_⟩
  have o := (jiter_odd_prefix_iff (k+1) x).mpr d k (by omega)
  rw [jiter_eq_citer_two_mul_of_dvd k x (dvd_trans (Nat.pow_dvd_pow _ (by omega)) d)] at o
  have u := (pair_alternating h).1.2
  rw [show 2*(k+1) = 2*k+1+1 by omega,citer,citer,collatz_odd o,collatz_even (by omega)] at u
  rw [citer,collatz_odd o,show 3^(k+1)*2*q = 2*(3^(k+1)*q) by ring]
  omega

/-- Recover a residue from the total step count, odd count and endpoint residue. -/
def countRecovery (p a n B L : ℕ) : Prop :=
  ∀ x y, L < x → L < y → countOdd p x = a → countOdd p y = a →
    citer p x ≡ citer p y [MOD B] → x ≡ y [MOD n]

/-- Cancel the input and output shifts on an affine family beyond any cutoff. -/
theorem count_affine_iff {p a n B L D G u v : ℕ} (hd : 0 < D) (hn : 0 < n)
    (src : ∀ x, countOdd p x = a → D ∣ x+u)
    (run : ∀ x q, x+u = D*q → countOdd p x = a ∧ citer p x+v = G*q) :
    countRecovery p a n B L ↔ ∀ t, B ∣ G*t → n / n.gcd D ∣ t := by
  constructor
  · intro h t ht
    let q := L+u+1
    have big : L+u+1 ≤ D*q := Nat.le_mul_of_pos_left _ hd
    let x := D*q-u
    have e : x+u = D*q := by unfold x; omega
    obtain ⟨hx,ex⟩ := run x q e
    obtain ⟨hy,ey⟩ := run (x+D*t) (q+t) (by rw [Nat.mul_add]; omega)
    rw [Nat.mul_add] at ey
    have eq : citer p x ≡ citer p (x+D*t) [MOD B] := by
      apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl v)
      rw [ex,ey]
      simpa using (Nat.modEq_zero_iff_dvd.mpr ht).symm.add_left (G*q)
    have r := h x (x+D*t) (by omega) (by omega) hx hy eq
    apply (branch_dvd hn).mp
    simpa using (Nat.modEq_iff_dvd' (Nat.le_add_right x (D*t))).mp r
  · intro h x y _ _ hx hy eq
    obtain ⟨q,hq⟩ := src x hx
    obtain ⟨r,hr⟩ := src y hy
    have z := eq.add_right v
    rw [(run x q hq).2,(run y r hr).2] at z
    have ord (l m : ℕ) (le : l ≤ m) (c : G*l ≡ G*m [MOD B]) :
        D*l ≡ D*m [MOD n] := by
      rw [Nat.modEq_iff_dvd' (Nat.mul_le_mul_left D le), ← Nat.mul_sub, branch_dvd hn]
      apply h
      rw [Nat.mul_sub]
      exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left G le)).mp c
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl u)
    rw [hq,hr]
    rcases le_total q r with le | le
    · exact ord _ _ le z
    · exact (ord _ _ le z.symm).symm

theorem zero_count_end {p x q : ℕ} (h : x = 2^p*q) :
    countOdd p x = 0 ∧ citer p x = q := by
  subst x
  induction p with
  | zero => simp [countOdd,citer]
  | succ p ih =>
    rw [pow_succ',Nat.mul_assoc,countOdd,citer_succ_right,
      collatz_even (by omega),Nat.mul_div_cancel_left _ (by decide)]
    split <;> omega

theorem zero_recover_iff {p n B L : ℕ} (hn : 0 < n) :
    countRecovery p 0 n B L ↔ n / n.gcd (2^p) ∣ B := by
  have e := count_affine_iff (p:=p) (a:=0) (B:=B) (L:=L) (D:=2^p)
    (G:=1) (u:=0) (v:=0) (by positivity) hn
    (fun x hx => ⟨citer p x,(zero_count_decode hx).symm⟩)
    (fun x q h => by simpa using zero_count_end (p:=p) (q:=q) (x:=x) h)
  rw [e]
  simp only [one_mul]
  exact ⟨fun h => h B dvd_rfl, fun h _ d => dvd_trans h d⟩

def peakMod (a n : ℕ) :=
  let N := n / n.gcd (2^a)
  (if 3 ∣ N then 3^a else 1) * ((if 2 ∣ N then 2 else 1) * N)

theorem peak_recover_iff {k n B L : ℕ} (hn : 0 < n) :
    countRecovery (2*k+1) (k+1) n B L ↔ peakMod (k+1) n ∣ B := by
  rw [count_affine_iff (D:=2^(k+1)) (G:=3^(k+1)*2) (u:=1) (v:=2)
    (by positivity) hn (fun x => (count_peak_iff k x).mp) (fun _ _ => count_peak_end)]
  let N := n / n.gcd (2^(k+1))
  have base (b : ℕ) : (∀ t, b ∣ 1*t → N ∣ t) ↔ N ∣ b := by
    simp only [one_mul]
    exact ⟨fun h => h b dvd_rfl,fun h _ d => dvd_trans h d⟩
  have two (b : ℕ) := branch_prime_cost (B:=b) Nat.prime_two 1 base
  simp only [pow_one, mul_one] at two
  exact branch_prime_cost Nat.prime_three (k+1) two

/-- Modes with no records and modes with collisions must be distinguished.
    Use 1 for an empty record and 0 for failure at every positive modulus. -/
def countMod (p a n : ℕ) :=
  if 2*a > p+1 then 1
  else if a = 0 then n / n.gcd (2^p)
  else if 2*a = p+1 then peakMod a n
  else if 2*a = p then 3^a * (n / n.gcd (2^a))
  else 0

/-- Complete classification for positive output moduli. A zero value of
    countMod means no positive B works. Empty records are vacuous. -/
theorem count_recover_iff {p a n B L : ℕ} (hn : 2 ≤ n) (hb : 0 < B) :
    countRecovery p a n B L ↔ countMod p a n ∣ B := by
  unfold countMod
  split
  · rename_i impossible
    refine ⟨fun _ => one_dvd _,?_⟩
    intro _ x y _ _ hx
    have h := count_ceil_bound p x
    omega
  split
  · subst a
    exact zero_recover_iff (by omega)
  split
  · cases a with
    | zero => omega
    | succ k =>
      have e : p = 2*k+1 := by omega
      subst p
      exact peak_recover_iff (by omega)
  split
  · subst p
    exact pair_recover_iff hn
  exact iff_of_false (count_no_recovery p a n B L (by omega) (by omega) hn)
    (by simp [hb.ne'])

theorem peak_comparison :
    countMod 3 2 5 = 5 ∧ countMod 4 2 5 = 45 ∧
    countMod 3 2 24 = 108 ∧ countMod 4 2 24 = 54 := by decide

#print axioms count_ceil_bound
#print axioms count_peak_iff
#print axioms count_peak_end
#print axioms count_affine_iff
#print axioms zero_count_end
#print axioms zero_recover_iff
#print axioms peak_recover_iff
#print axioms count_recover_iff
#print axioms peak_comparison

/-- Endpoints of 2a ordinary steps with exactly a odd inputs. -/
def pairEnd (a y : ℕ) : Prop := ∃ x, countOdd (2*a) x = a ∧ citer (2*a) x = y

/-- Reverse one pair. The two residues distinguish OE from EO. -/
theorem pairEnd_succ (a y : ℕ) :
    pairEnd (a+1) y ↔ (y%3 = 2 ∨ y%6 = 4) ∧ pairEnd a (Josephus32.step y) := by
  have block (x : ℕ) : (countOdd 2 x = 1 ∧ citer 2 x = y) ↔
      (y%3 = 2 ∨ y%6 = 4) ∧ x = Josephus32.step y := by
    change ((oddBit x + (oddBit (collatz x) + 0)) = 1 ∧ collatz (collatz x) = y) ↔ _
    unfold oddBit Josephus32.step collatz
    split_ifs <;> simp_all <;> omega
  constructor
  · rintro ⟨x,u,v⟩
    rw [show 2*(a+1) = 2*a+2 by omega, odd_append] at u
    rw [show 2*(a+1) = 2+2*a by omega, ← Accelerated.citer_add] at v
    have b := count_pairs_bound a x
    have c := count_pair_bound (citer (2*a) x)
    obtain ⟨d,e⟩ := (block _).mp ⟨by omega,v⟩
    exact ⟨d,x,by omega,e⟩
  · rintro ⟨d,x,u,v⟩
    obtain ⟨b,c⟩ := (block _).mpr ⟨d,v⟩
    refine ⟨x,?_,?_⟩
    · rw [show 2*(a+1) = 2*a+2 by omega, odd_append,u,b]
    · rw [show 2*(a+1) = 2+2*a by omega, ← Accelerated.citer_add,c]

/-- A full residue test, including the empty test at a = 0. -/
theorem pairEnd_test (a y : ℕ) :
    pairEnd a y ↔ ∀ i < a, Josephus32.iter i y % 3 = 2 ∨ Josephus32.iter i y % 6 = 4 := by
  induction a generalizing y with
  | zero => simp [pairEnd,countOdd,citer]
  | succ a ih =>
    rw [pairEnd_succ,ih]
    constructor
    · rintro ⟨d,h⟩ (_|i) hi
      · exact d
      exact h i (by omega)
    intro h
    exact ⟨h 0 (by omega),fun i hi => h (i+1) (by omega)⟩

/-- All odd endpoints lie in a single residue class. -/
theorem pairEnd_odd {a y : ℕ} (h : pairEnd a y) (hy : y%2 = 1) : 3^a ∣ y+1 := by
  induction a generalizing y with
  | zero => simp
  | succ a ih =>
    obtain ⟨r,u⟩ := (pairEnd_succ a y).mp h
    have b : Josephus32.step y % 2 = 1 := by unfold Josephus32.step; omega
    have d := ih u b
    have c : Nat.Coprime (3^(a+1)) 2 := (show Nat.Coprime 3 2 by decide).pow_left _
    apply c.dvd_of_dvd_mul_left
    rw [pow_succ',show 2*(y+1) = 3*(Josephus32.step y + 1) by unfold Josephus32.step; omega]
    exact Nat.mul_dvd_mul_left 3 d

/-- A full block of endpoint residues. -/
theorem pairEnd_shift (a y t : ℕ) :
    pairEnd a (y + 2*3^a*t) ↔ pairEnd a y := by
  induction a generalizing y t with
  | zero => simp [pairEnd,countOdd,citer]
  | succ a ih =>
    let q := 3^a*t
    have e : 2*3^(a+1)*t = 6*q := by unfold q; rw [pow_succ]; ring
    have s : Josephus32.step (y+6*q) = Josephus32.step y + 2*3^a*(2*t) := by
      rw [show 2*3^a*(2*t) = 4*q by unfold q; ring]
      unfold Josephus32.step
      omega
    rw [e,pairEnd_succ,pairEnd_succ,s,ih]
    have r : (y+6*q)%3 = y%3 := by omega
    have u : (y+6*q)%6 = y%6 := by omega
    rw [r,u]

/-- Precisely the multiples of twice the ternary block are periods. -/
theorem pairEnd_period_iff {a : ℕ} (ha : 0 < a) (T : ℕ) :
    (∀ y, pairEnd a (y+T) ↔ pairEnd a y) ↔ 2*3^a ∣ T := by
  constructor
  · intro per
    have pos : 0 < 2^a := by positivity
    let z := 2^a-1
    have h : z+1 = 2^a*1 := by unfold z; omega
    have k : (2*z+1)+1 = 2^a*2 := by unfold z; omega
    obtain ⟨u,e⟩ := (pair_alternating h).2
    obtain ⟨v,f⟩ := (pair_alternating k).1
    let y := citer (2*a) (2*z)
    have even : pairEnd a y := ⟨_,u,rfl⟩
    have odd : pairEnd a (y+1) := ⟨_,v,by unfold y; omega⟩
    have eq : y+2 = 2*3^a := by unfold y; omega
    have d : 3^a ∣ y+2 := by rw [eq]; exact dvd_mul_left _ _
    have shift := (per (y+1+T)).mpr ((per (y+1)).mpr odd)
    have w := pairEnd_odd shift (by omega)
    have add : 3^a ∣ 2*T := by
      have t := Nat.dvd_sub w d
      rwa [show y+1+T+T+1-(y+2) = 2*T by omega] at t
    have cop : Nat.Coprime (3^a) 2 := (show Nat.Coprime 3 2 by decide).pow_left _
    have div := cop.dvd_of_dvd_mul_left add
    apply cop.symm.mul_dvd_of_dvd_of_dvd _ div
    by_contra bad
    have b := pairEnd_odd ((per y).mpr even) (by omega)
    have m := Nat.dvd_sub (dvd_add d div) b
    rw [show y+2+T-(y+T+1) = 1 by omega] at m
    have l : 3^1 ∣ 1 := dvd_trans (Nat.pow_dvd_pow 3 ha) m
    norm_num at l
  · rintro ⟨t,rfl⟩ y
    exact pairEnd_shift a y t

#print axioms pairEnd_succ
#print axioms pairEnd_test
#print axioms pairEnd_odd
#print axioms pairEnd_shift
#print axioms pairEnd_period_iff

/-- Reachable representatives in the block of length 2·3^a.
    For a = 0 this covers two minimal periods. -/
noncomputable def pairResidues (a : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (2*3^a)).filter (pairEnd a)

theorem mem_pairResidues {a y : ℕ} :
    y ∈ pairResidues a ↔ y < 2*3^a ∧ pairEnd a y := by
  classical
  simp [pairResidues]

/-- The top representative is the only odd one, also for the initial block. -/
theorem pairResidues_odd (a y : ℕ) :
    y ∈ pairResidues a ∧ y%2 = 1 ↔ y = 2*3^a-1 := by
  rw [mem_pairResidues]
  have pos : 0 < 3^a := by positivity
  constructor
  · rintro ⟨⟨lt,h⟩,b⟩
    obtain ⟨q,d⟩ := pairEnd_odd h b
    have odd : 3^a % 2 = 1 := by
      rw [Nat.pow_mod,show 3%2 = 1 by decide,one_pow]; decide
    have qlt : q ≤ 2 := by
      by_contra! u
      have e := Nat.mul_le_mul_left (3^a) u
      omega
    interval_cases q <;> omega
  · rintro rfl
    have hp : 0 < 2^a := by positivity
    obtain ⟨h,e⟩ := (pair_alternating (a:=a) (z:=2^a*2-1) (q:=2) (by omega)).1
    exact ⟨⟨by omega,_,h,by omega⟩,by omega⟩


/-- An admissible even endpoint compresses to 1 or 2 mod 4. Each old class
    has exactly one representative of this form in two old blocks. -/
theorem pair_lift (P r : ℕ) (hp : P%2 = 1) (hr : r < 2*P) :
    ∃! y, y < 6*P ∧ y%2 = 0 ∧ (y%3 = 2 ∨ y%6 = 4) ∧
      Josephus32.step y % (2*P) = r := by
  have reduce (y : ℕ) (h : y < 6*P) :
      Josephus32.step y % (2*P) = r ↔
        Josephus32.step y = r ∨ Josephus32.step y = r+2*P := by
    have b : Josephus32.step y < 4*P := by unfold Josephus32.step; omega
    by_cases lo : Josephus32.step y < 2*P
    · rw [Nat.mod_eq_of_lt lo]; omega
    have e : Josephus32.step y = (Josephus32.step y - 2*P)+2*P := by omega
    conv_lhs => lhs; rw [e]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨z,low,hz,good⟩ : ∃ z, z < 4*P ∧ (z = r ∨ z = r+2*P) ∧
      (z%4 = 1 ∨ z%4 = 2) := by
    by_cases h : r%4 = 1 ∨ r%4 = 2
    · exact ⟨r,by omega,Or.inl rfl,h⟩
    exact ⟨r+2*P,by omega,Or.inr rfl,by omega⟩
  have classify (v : ℕ) (ev : v%2 = 0) (ok : v%3 = 2 ∨ v%6 = 4) :
      (Josephus32.step v%4 = 1 ∨ Josephus32.step v%4 = 2) ∧
      v = (3*Josephus32.step v+2)/2 := by
    have w : v%6 = 2 ∨ v%6 = 4 := by omega
    unfold Josephus32.step
    rcases w with w|w <;> omega
  let y := (3*z+2)/2
  have hy : y < 6*P := by unfold y; omega
  have facts : y%2 = 0 ∧ (y%3 = 2 ∨ y%6 = 4) ∧ Josephus32.step y = z := by
    unfold Josephus32.step y
    rcases good with h|h <;> omega
  refine ⟨y,⟨hy,facts.1,facts.2.1,(reduce y hy).mpr (facts.2.2.symm ▸ hz)⟩,?_⟩
  rintro v ⟨hv,ev,ok,eq⟩
  have t := (reduce v hv).mp eq
  obtain ⟨c,d⟩ := classify v ev ok
  have u : Josephus32.step v = z := by omega
  rw [d,u]

theorem pairEnd_mod (a y : ℕ) :
    pairEnd a (y % (2*3^a)) ↔ pairEnd a y := by
  have h := pairEnd_shift a (y % (2*3^a)) (y / (2*3^a))
  rw [Nat.mod_add_div] at h
  exact h.symm

/-- Compression modulo the old block bijects new even residues with old residues. -/
theorem pair_even_card (a : ℕ) :
    ((pairResidues (a+1)).filter (fun y => y%2 = 0)).card = (pairResidues a).card := by
  have hp : 3^a % 2 = 1 := by rw [Nat.pow_mod,show 3%2 = 1 by decide,one_pow]; decide
  have width : 2*3^(a+1) = 6*3^a := by rw [pow_succ]; ring
  refine Finset.card_bij (fun y _ => Josephus32.step y % (2*3^a)) ?_ ?_ ?_
  · intro y hy
    obtain ⟨m,_⟩ := Finset.mem_filter.mp hy
    have h := (pairEnd_succ a y).mp (mem_pairResidues.mp m).2
    exact mem_pairResidues.mpr ⟨Nat.mod_lt _ (by positivity), (pairEnd_mod _ _).mpr h.2⟩
  · intro y hy z hz eq
    simp only [Finset.mem_filter, mem_pairResidues, width, pairEnd_succ] at hy hz
    exact (pair_lift (3^a) (Josephus32.step z % (2*3^a)) hp (Nat.mod_lt _ (by positivity))).unique
      ⟨hy.1.1,hy.2,hy.1.2.1,eq⟩ ⟨hz.1.1,hz.2,hz.1.2.1,rfl⟩
  · intro r hr
    obtain ⟨lt,e⟩ := mem_pairResidues.mp hr
    obtain ⟨y,⟨ly,ev,b,d⟩,_⟩ := pair_lift (3^a) r hp lt
    refine ⟨y,?_,d⟩
    simp only [Finset.mem_filter, mem_pairResidues, width, pairEnd_succ]
    exact ⟨⟨ly,b,(pairEnd_mod _ _).mp (d.symm ▸ e)⟩,ev⟩

/-- Exactly a+2 admissible residues in a block. For a ≥ 1 the block is minimal. -/
theorem pairResidues_card (a : ℕ) : (pairResidues a).card = a+2 := by
  induction a with
  | zero =>
    have e : pairResidues 0 = Finset.range 2 := by
      ext y
      simp [mem_pairResidues,pairEnd,citer,countOdd]
    rw [e]; rfl
  | succ a ih =>
    let b := 2*3^(a+1)-1
    let even := (pairResidues (a+1)).filter (fun y => y%2 = 0)
    have h := (pairResidues_odd (a+1) b).mpr rfl
    have out : b ∉ even := by
      intro m
      have u := (Finset.mem_filter.mp m).2
      omega
    have cover : pairResidues (a+1) = insert b even := by
      ext y
      rw [Finset.mem_insert]
      constructor
      · intro m
        by_cases e : y%2 = 0
        · exact Or.inr (Finset.mem_filter.mpr ⟨m,e⟩)
        exact Or.inl ((pairResidues_odd _ _).mp ⟨m,by omega⟩)
      · rintro (rfl | m)
        · exact h.1
        exact (Finset.mem_filter.mp m).1
    rw [cover,Finset.card_insert_of_notMem out]
    unfold even
    rw [pair_even_card,ih]

#print axioms pairResidues_odd
#print axioms pair_lift
#print axioms pairEnd_mod
#print axioms pair_even_card
#print axioms pairResidues_card

/-- Starts whose ordinary 2a-step trajectory uses exactly a odd inputs. -/
def pairStart (a x : ℕ) := countOdd (2*a) x = a

/-- Restricted to these starts, the endpoint map strictly preserves order. -/
theorem pairStart_order {a x z : ℕ} (hx : pairStart a x) (hz : pairStart a z) :
    citer (2*a) x < citer (2*a) z ↔ x < z := by
  have mono (u v : ℕ) (hu : pairStart a u) (hv : pairStart a v)
      (le : citer (2*a) u ≤ citer (2*a) v) : u ≤ v := by
    have m := Josephus32.iter_mono a le
    rwa [count_pairs_decode a u hu,count_pairs_decode a v hv] at m
  constructor
  · intro lt
    have le := mono _ _ hx hz lt.le
    exact lt_of_le_of_ne le (by intro h; subst z; omega)
  · intro lt
    by_contra! h
    exact (not_le_of_gt lt) (mono _ _ hz hx h)

/-- The greatest representatives of the two blocks correspond. -/
theorem pairStart_top (a : ℕ) :
    pairStart a (2^(a+1)-1) ∧ citer (2*a) (2^(a+1)-1) = 2*3^a-1 := by
  have h : 2^(a+1)-1+1 = 2^a*2 := by
    rw [pow_succ]
    have : 0 < 2^a := by positivity
    omega
  obtain ⟨u,v⟩ := (pair_alternating h).1
  exact ⟨u,by omega⟩

/-- The two exact block cutoffs agree for every admissible trajectory. -/
theorem pairStart_block {a x : ℕ} (hx : pairStart a x) :
    citer (2*a) x < 2*3^a ↔ x < 2^(a+1) := by
  obtain ⟨ht,et⟩ := pairStart_top a
  have h := pairStart_order ht hx
  rw [et] at h
  have u : 0 < 2^(a+1) := by positivity
  have v : 0 < 3^a := by positivity
  omega

/-- The first input block has the same number of representatives as the output block. -/
theorem pairStart_card (a : ℕ) :
    ((Finset.range (2^(a+1))).filter (fun x => countOdd (2*a) x = a)).card = a+2 := by
  rw [← pairResidues_card]
  refine Finset.card_bij (fun x _ => citer (2*a) x) ?_ ?_ ?_
  · intro x hx
    obtain ⟨b,h⟩ := Finset.mem_filter.mp hx
    exact mem_pairResidues.mpr ⟨(pairStart_block h).mpr (Finset.mem_range.mp b),x,h,rfl⟩
  · intro x hx y hy eq
    have e := congrArg (Josephus32.iter a) eq
    rwa [count_pairs_decode a x (Finset.mem_filter.mp hx).2,
      count_pairs_decode a y (Finset.mem_filter.mp hy).2] at e
  · intro y hy
    obtain ⟨b,x,h,rfl⟩ := mem_pairResidues.mp hy
    exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((pairStart_block h).mp b),h⟩,rfl⟩

/-- There is exactly one class of even starts. -/
theorem pairStart_even {a x : ℕ} (ha : 0 < a) (hx : x%2 = 0) :
    pairStart a x ↔ 2^(a+1) ∣ x+2 := by
  cases a with
  | zero => omega
  | succ k =>
    unfold pairStart
    rw [show 2*(k+1) = 2*k+1+1 by omega, countOdd, collatz_even hx,
      ite_eq_left hx, zero_add, count_peak_iff, pow_succ' 2 (k+1),
      show x+2 = 2*(x/2+1) by omega, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]

/-- Move any admissible start and endpoint together by whole blocks. -/
theorem pairStart_shift (a x t : ℕ) :
    pairStart a (x+2^(a+1)*t) ↔ pairStart a x := by
  have transfer (u v : ℕ) (h : pairStart a u) (eq : u ≡ v [MOD 2^(a+1)]) :
      pairStart a v := by
    have bound : bits (2*a) u ≤ a+1 := by
      have c := count_add u (2*a)
      unfold pairStart at h
      unfold bits
      split <;> omega
    have word := (pattern_iff_bits (2*a) u v).mpr (eq.of_dvd (Nat.pow_dvd_pow _ bound))
    exact (countOdd_pattern _ word).symm.trans h
  have e : x+2^(a+1)*t ≡ x [MOD 2^(a+1)] := by
    unfold Nat.ModEq
    rw [Nat.add_mul_mod_self_left]
  exact ⟨fun h => transfer _ _ h e,fun h => transfer _ _ h e.symm⟩

/-- Precisely the multiples of the input block length are periods. -/
theorem pairStart_period_iff {a : ℕ} (ha : 0 < a) (T : ℕ) :
    (∀ x, pairStart a (x+T) ↔ pairStart a x) ↔ 2^(a+1) ∣ T := by
  constructor
  · intro per
    let x := 2^(a+1)-2
    have d : 4 ∣ 2^(a+1) := Nat.pow_dvd_pow 2 (by omega : 2 ≤ a+1)
    have base : x+2 = 2^(a+1) := by
      have b : 0 < 2^(a+1) := by positivity
      unfold x
      omega
    have hx := (pairStart_even (x:=x) ha (by omega)).mpr (by rw [base])
    have h := (per x).mpr hx
    have twice := (pairStart_even (x:=x+T+T) ha (by omega)).mp ((per _).mpr h)
    have m := dvd_trans d twice
    have one := (pairStart_even (x:=x+T) ha (by omega)).mp h
    have diff := Nat.dvd_sub one (dvd_refl (2^(a+1)))
    rwa [show x+T+2-2^(a+1) = T by omega] at diff
  · rintro ⟨t,rfl⟩ x
    exact pairStart_shift a x t

#print axioms pairStart_order
#print axioms pairStart_top
#print axioms pairStart_block
#print axioms pairStart_card
#print axioms pairStart_even
#print axioms pairStart_shift
#print axioms pairStart_period_iff

/-- The initial odd-even run stops after j pairs, or fills the block. -/
def pairCut (a x j : ℕ) : Prop :=
  j ≤ a ∧ 2^j ∣ x+1 ∧ (j = a ∨ ¬ 2^(j+1) ∣ x+1)

theorem pairCut_exists (a x : ℕ) : ∃ j, pairCut a x j := by
  obtain ⟨j,q,hq,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : x+1 ≠ 0) 2 (by decide)
  by_cases h : a ≤ j
  · exact ⟨a,le_rfl,dvd_trans (Nat.pow_dvd_pow 2 h) ⟨q,e⟩,Or.inl rfl⟩
  refine ⟨j,by omega,⟨q,e⟩,Or.inr ?_⟩
  rw [e,pow_succ,Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2^j)]
  exact hq

/-- Exact scaled displacement for an admissible block at its cut. -/
theorem pairCut_formula {a x j : ℕ} (h : pairStart a x) (cut : pairCut a x j) :
    2^a * (citer (2*a) x + 2) = 3^a * (x+1) + 2^j * 3^(a-j) := by
  obtain ⟨le,⟨q,eq⟩,stop⟩ := cut
  obtain ⟨b,e⟩ := (pair_alternating eq).1
  by_cases full : j = a
  · subst j
    rw [eq,Nat.sub_self,pow_zero,show citer (2*a) x+2 = 3^a*q+1 by omega]
    ring
  let m := a-j
  let z := citer (2*j) x
  have odd : q%2 = 1 := by
    have f := stop.resolve_left full
    rw [eq,pow_succ,Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2^j),
      Nat.dvd_iff_mod_eq_zero] at f
    omega
  have ev : z%2 = 0 := by
    have w := congrArg (fun n : ℕ => n%2) e
    change (z+1)%2 = (3^j*q)%2 at w
    rw [Nat.mul_mod,Nat.pow_mod,show 3%2 = 1 by decide,one_pow,odd] at w
    omega
  have tail : pairStart m z := by
    unfold pairStart at h ⊢
    rw [show 2*a = 2*j+2*m by unfold m; omega,odd_append,b] at h
    change countOdd (2*m) (citer (2*j) x) = m
    have : j + m = a := Nat.add_sub_of_le le
    omega
  obtain ⟨r,hr⟩ := (pairStart_even (show 0 < m by unfold m; omega) ev).mp tail
  rw [pow_succ'] at hr
  have d : z/2+1 = 2^m*r := by rw [Nat.mul_assoc] at hr; omega
  have u := (pair_alternating d).2.2
  rw [show 2*(z/2) = z by omega] at u
  have p : z+1 = 3^j*q := e
  have f : citer (2*a) x + 2 = 2*(3^m*r) := by
    unfold z at u
    rwa [Accelerated.citer_add,show 2*m+2*j = 2*a by unfold m; omega] at u
  rw [f,eq]
  change _ = _ + 2^j*3^m
  rw [show a = j+m by unfold m; omega,pow_add,pow_add]
  have rel : 2*2^m*r = 3^j*q+1 := by omega
  linear_combination 2^j*3^m * rel

/-- Every cut occurs, even beyond any prescribed lower bound. -/
theorem pairCut_realize (a j L : ℕ) (le : j ≤ a) :
    ∃ x, L < x ∧ pairStart a x ∧ pairCut a x j := by
  let m := a-j
  have hp : 0 < 2^(m+1) := by positivity
  have cop := Nat.coprime_pow_primes j (m+1) Nat.prime_three Nat.prime_two (by decide)
  obtain ⟨w,hw,hd⟩ := Nat.chineseRemainder cop 0 (2^(m+1)-1)
  obtain ⟨u,hu⟩ := Nat.modEq_zero_iff_dvd.mp hw
  let q := u+2^(m+1)*(L+2)
  have big : L+2 ≤ q := by
    have := Nat.le_mul_of_pos_left (L+2) hp
    unfold q; omega
  have d : 2^(m+1) ∣ 3^j*q+1 := by
    have h : 2^(m+1) ∣ w+1 := by
      have e := hd.add_right 1
      rw [Nat.sub_add_cancel hp] at e
      exact Nat.modEq_zero_iff_dvd.mp (e.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
    rw [hu] at h
    unfold q
    rw [Nat.mul_add, Nat.add_right_comm]
    exact dvd_add h (dvd_mul_of_dvd_right (Nat.dvd_mul_right _ _) _)
  let x := 2^j*q-1
  have b : q ≤ 2^j*q := Nat.le_mul_of_pos_left _ (by positivity)
  have eq : x+1 = 2^j*q := by unfold x; omega
  obtain ⟨f,h⟩ := (pair_alternating eq).1
  have two : 2 ∣ 3^j*q+1 := dvd_trans (by rw [pow_succ]; exact Nat.dvd_mul_left _ _) d
  rw [Nat.dvd_iff_mod_eq_zero] at two
  refine ⟨x,by omega,?_,le,⟨q,eq⟩,Or.inr ?_⟩
  · have tail : pairStart m (citer (2*j) x) := by
      by_cases hm : m = 0
      · simp [pairStart,hm,countOdd]
      apply (pairStart_even (by omega) (by omega)).mpr
      rwa [show citer (2*j) x+2 = 3^j*q+1 by omega]
    unfold pairStart at tail ⊢
    rw [show 2*a = 2*j+2*m by unfold m; omega,odd_append,f,tail]
    exact Nat.add_sub_of_le le
  rw [eq,pow_succ,Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2^j)]
  intro ev
  have t := dvd_mul_of_dvd_right ev (3^j)
  rw [Nat.dvd_iff_mod_eq_zero] at t
  omega

def pairError (a j : ℕ) := 3^a + 2^j * 3^(a-j) - 2*2^a

theorem pairError_floor {a j : ℕ} (le : j ≤ a) :
    2^a ≤ 2^j * 3^(a-j) := by
  have h := Nat.mul_le_mul_left (2^j) (Nat.pow_le_pow_left (by decide : 2 ≤ 3) (a-j))
  rwa [← pow_add,Nat.add_sub_of_le le] at h

theorem pairError_strict {a i j : ℕ} (lt : i < j) (le : j ≤ a) :
    pairError a j < pairError a i := by
  have u := Nat.mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ (by decide : (2:ℕ)<3) (by decide) (by omega : j-i ≠ 0))
    (by positivity : 0 < 2^i * 3^(a-j))
  rw [show 2^i * 3^(a-j) * 2^(j-i) = 2^j * 3^(a-j) by
        rw [Nat.mul_right_comm, ← pow_add,Nat.add_sub_of_le (by omega)],
      Nat.mul_assoc, ← pow_add,show a-j+(j-i) = a-i by omega] at u
  have b := pairError_floor le
  have d := Nat.pow_le_pow_left (by decide : 2 ≤ 3) a
  unfold pairError
  omega

theorem pairCut_error {a x j : ℕ} (h : pairStart a x) (cut : pairCut a x j) :
    2^a*citer (2*a) x = 3^a*x + pairError a j := by
  have f := pairCut_formula h cut
  rw [Nat.mul_add,Nat.mul_add,mul_one] at f
  have b := pairError_floor cut.1
  have d := Nat.pow_le_pow_left (by decide : 2 ≤ 3) a
  unfold pairError
  omega

/-- The scaled correction takes precisely the listed values above any cutoff. -/
theorem pairError_iff (a L d : ℕ) :
    (∃ x, L < x ∧ pairStart a x ∧ 2^a*citer (2*a) x = 3^a*x + d) ↔
    ∃ j ≤ a, d = pairError a j := by
  constructor
  · rintro ⟨x,_,h,e⟩
    obtain ⟨j,c⟩ := pairCut_exists a x
    exact ⟨j,c.1,Nat.add_left_cancel (e.symm.trans (pairCut_error h c))⟩
  · rintro ⟨j,le,rfl⟩
    obtain ⟨x,b,h,c⟩ := pairCut_realize a j L le
    exact ⟨x,b,h,pairCut_error h c⟩

/-- Sharp bounds. The lower endpoint is attained on the full odd-even
    prefix and the upper endpoint on the even starts for a positive. -/
theorem pairError_extrema {a x : ℕ} (ha : 0 < a) (h : pairStart a x) :
    let d := 2^a*citer (2*a) x - 3^a*x
    3^a-2^a ≤ d ∧ d ≤ 2*(3^a-2^a) ∧
    (d = 3^a-2^a ↔ 2^a ∣ x+1) ∧ (d = 2*(3^a-2^a) ↔ x%2 = 0) := by
  obtain ⟨j,c⟩ := pairCut_exists a x
  have le := c.1
  have u : pairError a a = 3^a-2^a := by
    unfold pairError
    rw [Nat.sub_self,pow_zero,mul_one]
    omega
  have v : pairError a 0 = 2*(3^a-2^a) := by
    unfold pairError
    rw [Nat.sub_zero,pow_zero,one_mul]
    omega
  have low : pairError a a ≤ pairError a j ∧ (pairError a j = pairError a a ↔ 2^a ∣ x+1) := by
    rcases le.eq_or_lt with e | lt
    · subst j; exact ⟨le_rfl,iff_of_true rfl c.2.1⟩
    have s := pairError_strict lt (le_refl a)
    exact ⟨s.le,iff_of_false s.ne' (fun d => (c.2.2.resolve_left lt.ne)
      (dvd_trans (Nat.pow_dvd_pow _ lt) d))⟩
  have high : pairError a j ≤ pairError a 0 ∧ (pairError a j = pairError a 0 ↔ x%2 = 0) := by
    by_cases e : j = 0
    · subst j
      have b := c.2.2.resolve_left (by omega)
      rw [Nat.dvd_iff_mod_eq_zero] at b
      exact ⟨le_rfl,iff_of_true rfl (by omega)⟩
    have s := pairError_strict (by omega : 0 < j) le
    have b : 2 ∣ x+1 := dvd_trans (by simpa using Nat.pow_dvd_pow 2 (by omega : 1 ≤ j)) c.2.1
    rw [Nat.dvd_iff_mod_eq_zero] at b
    exact ⟨s.le,iff_of_false s.ne (by omega)⟩
  rw [u] at low
  rw [v] at high
  dsimp only
  rw [pairCut_error h c,Nat.add_sub_cancel_left]
  exact ⟨low.1,high.1,low.2,high.2⟩

/-- Translate the whole input block and its endpoint by corresponding periods. -/
theorem pairStart_translate {a x : ℕ} (h : pairStart a x) (t : ℕ) :
    citer (2*a) (x+2^(a+1)*t) = citer (2*a) x + 2*3^a*t := by
  obtain ⟨j,c⟩ := pairCut_exists a x
  have div (k : ℕ) (le : k ≤ a+1) :
      2^k ∣ x+2^(a+1)*t+1 ↔ 2^k ∣ x+1 := by
    rw [Nat.add_right_comm]
    exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 le) t)).symm
  have b := c.1
  have cut : pairCut a (x+2^(a+1)*t) j := by
    unfold pairCut
    rw [div j (by omega),div (j+1) (by omega)]
    exact c
  apply Nat.mul_left_cancel (by positivity : 0 < 2^a)
  rw [pairCut_error ((pairStart_shift a x t).mpr h) cut, Nat.mul_add (2^a),
    pairCut_error h c, pow_succ]
  ring

#print axioms pairCut_exists
#print axioms pairCut_formula
#print axioms pairCut_realize
#print axioms pairError_strict
#print axioms pairCut_error
#print axioms pairError_iff
#print axioms pairError_extrema
#print axioms pairStart_translate

/-- The number of factors of three in y+2, stopped at a. -/
def endCut (a y m : ℕ) : Prop :=
  m ≤ a ∧ 3^m ∣ y+2 ∧ (m = a ∨ ¬ 3^(m+1) ∣ y+2)

theorem endCut_exists (a y : ℕ) : ∃ m, endCut a y m := by
  obtain ⟨i,q,hq,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : y+2 ≠ 0) 3 (by decide)
  by_cases h : a ≤ i
  · exact ⟨a,le_rfl,dvd_trans (Nat.pow_dvd_pow 3 h) ⟨q,e⟩,Or.inl rfl⟩
  refine ⟨i,by omega,⟨q,e⟩,Or.inr ?_⟩
  rw [e,pow_succ,Nat.mul_dvd_mul_iff_left (by positivity : 0 < 3^i)]
  exact hq

theorem endCut_unique {a y m n : ℕ} (h : endCut a y m) (g : endCut a y n) : m = n := by
  have bound (i k : ℕ) (u : endCut a y i) (v : endCut a y k) : k ≤ i := by
    by_contra! lt
    have le := v.1
    exact (u.2.2.resolve_left (by omega)) (dvd_trans (Nat.pow_dvd_pow 3 lt) v.2.1)
  exact le_antisymm (bound n m g h) (bound m n h g)

/-- The initial OE run and the terminal EO run add up to the number of pairs. -/
theorem pairCut_reverse {a x j : ℕ} (h : pairStart a x) (cut : pairCut a x j) :
    endCut a (citer (2*a) x) (a-j) := by
  have e := pairCut_formula h cut
  have le := cut.1
  have cop := Nat.coprime_pow_primes (a-j) a Nat.prime_three Nat.prime_two (by decide)
  refine ⟨by omega,cop.dvd_of_dvd_mul_left ?_,?_⟩
  · rw [e]
    exact dvd_add (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 (by omega)) _) (dvd_mul_left _ _)
  · by_cases b : a-j = a
    · exact Or.inl b
    right
    intro d
    have u : 3^(a-j+1) ∣ 3^a*(x+1) := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 (by omega)) _
    have v := Nat.dvd_sub (dvd_mul_of_dvd_right d (2^a)) u
    rw [e,Nat.add_sub_cancel_left] at v
    have z := (Nat.coprime_pow_primes (a-j+1) j Nat.prime_three Nat.prime_two
      (by decide)).dvd_of_dvd_mul_left v
    rw [pow_succ] at z
    have t := Nat.dvd_of_mul_dvd_mul_left (show 0 < 3^(a-j) by positivity)
      (show 3^(a-j)*3 ∣ 3^(a-j)*1 by simpa using z)
    norm_num at t

/-- Remove the factors common to both sides of the displacement identity. -/
theorem pairCut_reduce {j m x y q w : ℕ} (hx : x+1 = 2^j*q) (hy : y+2 = 3^m*w)
    (e : 2^(j+m)*(y+2) = 3^(j+m)*(x+1) + 2^j*3^m) :
    2^m*w = 3^j*q+1 := by
  rw [hx,hy,pow_add,pow_add] at e
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^j * 3^m by positivity)
  linear_combination e

/-- Rebuild the two alternating runs from the reduced equation. -/
theorem pairEnd_rebuild {j m y q w : ℕ} (hy : y+2 = 3^m*w)
    (par : m = 0 ∨ y%2 = 0) (e : 2^m*w = 3^j*q+1) :
    pairStart (j+m) (2^j*q-1) ∧ citer (2*(j+m)) (2^j*q-1) = y := by
  have pos : 0 < w := by by_contra! hw; simp [Nat.eq_zero_of_le_zero hw] at hy
  have qpos : 0 < q := by
    by_contra! hq
    rw [Nat.eq_zero_of_le_zero hq,mul_zero,zero_add] at e
    have h := Nat.le_mul_of_pos_left w (by positivity : 0 < 2^m)
    have hw : w = 1 := by omega
    rw [hw,mul_one] at hy e
    cases m with
    | zero => simp at hy
    | succ m => rw [pow_succ] at e; omega
  let x := 2^j*q-1
  have hx : x+1 = 2^j*q := by
    have : 0 < 2^j*q := by positivity
    unfold x
    omega
  obtain ⟨u,v⟩ := (pair_alternating hx).1
  change pairStart (j+m) x ∧ citer (2*(j+m)) x = y
  by_cases b : m = 0
  · subst m
    simp only [pow_zero,one_mul] at e hy
    exact ⟨u,by rw [Nat.add_zero]; omega⟩
  have wy : w % 2 = 0 := by
    have ey := par.resolve_left b
    have odd : 3^m%2 = 1 := by rw [Nat.pow_mod,show 3%2 = 1 by decide,one_pow]; decide
    have z := congrArg (fun r : ℕ => r%2) hy
    change (y+2)%2 = 3^m*w%2 at z
    rw [Nat.mul_mod,odd,one_mul] at z
    omega
  let z := citer (2*j) x
  have f : z+2 = 2^m*w := by unfold z; omega
  have g : 2^m*w = 2*(2^m*(w/2)) := by
    calc
      _ = 2^m*(2*(w/2)) := by rw [show 2*(w/2) = w by omega]
      _ = _ := by ring
  have r : z/2+1 = 2^m*(w/2) := by omega
  obtain ⟨c,d⟩ := (pair_alternating r).2
  rw [show 2*(z/2) = z by omega] at c d
  have dy : y+2 = 2*(3^m*(w/2)) := by
    rw [hy,mul_left_comm,show 2*(w/2) = w by omega]
  unfold pairStart
  rw [Nat.mul_add,odd_append,u,Nat.add_comm (2*j),← Accelerated.citer_add]
  exact ⟨congrArg (j+·) c, Nat.add_right_cancel (d.trans dy.symm)⟩

/-- One parity test and one divisibility test suffice for any proposed endpoint. -/
theorem pairEnd_direct {a y m w : ℕ} (cut : endCut a y m) (hy : y+2 = 3^m*w) :
    pairEnd a y ↔ (m = 0 ∨ y%2 = 0) ∧ 3^(a-m) ∣ 2^m*w-1 := by
  have le := cut.1
  constructor
  · rintro ⟨x,h,rfl⟩
    constructor
    · by_cases b : m = 0
      · exact Or.inl b
      right
      by_contra ne
      have odd := pairEnd_odd (a:=a) ⟨x,h,rfl⟩ (by omega)
      have d := dvd_trans (Nat.pow_dvd_pow 3 (by omega : 1 ≤ m)) cut.2.1
      have u := dvd_trans (Nat.pow_dvd_pow 3 (by omega : 1 ≤ a)) odd
      norm_num at d u
      omega
    obtain ⟨j,c⟩ := pairCut_exists a x
    have b := endCut_unique cut (pairCut_reverse h c)
    have lt := c.1
    obtain ⟨q,hq⟩ := c.2.1
    have e := pairCut_formula h c
    have f := pairCut_reduce hq hy (by rw [show j+m = a by omega, b]; exact e)
    rw [show a-m = j by omega,f,Nat.add_sub_cancel]
    exact dvd_mul_right _ _
  · rintro ⟨par,q,hq⟩
    have pos : 0 < w := by by_contra! hw; simp [Nat.eq_zero_of_le_zero hw] at hy
    have hp : 0 < 2^m*w := by positivity
    obtain ⟨u,v⟩ := pairEnd_rebuild (j:=a-m) (q:=q) hy par (by omega)
    rw [Nat.sub_add_cancel le] at u v
    exact ⟨_,u,v⟩

/-- Recover the unique start without iterating the compression map. -/
theorem pairEnd_inverse {a x m w : ℕ} (h : pairStart a x)
    (cut : endCut a (citer (2*a) x) m) (hy : citer (2*a) x+2 = 3^m*w) :
    x = 2^(a-m)*((2^m*w-1)/3^(a-m))-1 := by
  obtain ⟨j,c⟩ := pairCut_exists a x
  have b := endCut_unique cut (pairCut_reverse h c)
  have le := c.1
  obtain ⟨q,hq⟩ := c.2.1
  have e := pairCut_formula h c
  have f := pairCut_reduce hq hy (by rw [show j+m = a by omega, b]; exact e)
  rw [show a-m = j by omega,f,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by positivity),← hq]
  omega

#print axioms endCut_exists
#print axioms endCut_unique
#print axioms pairCut_reverse
#print axioms pairCut_reduce
#print axioms pairEnd_rebuild
#print axioms pairEnd_direct
#print axioms pairEnd_inverse

/-- One cut, viewed on the input and output sides. -/
def cutStarts (a j x : ℕ) : Prop := pairStart a x ∧ pairCut a x j

def cutEnds (a j y : ℕ) : Prop := ∃ x, cutStarts a j x ∧ citer (2*a) x = y

def cutWidth (a j : ℕ) := if j = a then 2^a else 2^(a+1)
def cutHeight (a j : ℕ) := if j = a then 3^a else 2*3^a

theorem cutStarts_full (a x : ℕ) : cutStarts a a x ↔ 2^a ∣ x+1 := by
  refine ⟨fun h => h.2.2.1,fun d => ?_⟩
  obtain ⟨q,hq⟩ := d
  exact ⟨(pair_alternating hq).1.1,le_rfl,⟨q,hq⟩,Or.inl rfl⟩

theorem cutEnds_full (a y : ℕ) : cutEnds a a y ↔ 3^a ∣ y+1 := by
  constructor
  · rintro ⟨x,h,rfl⟩
    obtain ⟨q,hq⟩ := (cutStarts_full a x).mp h
    exact ⟨q,(pair_alternating hq).1.2⟩
  · rintro ⟨q,hq⟩
    have qp : 0 < q := by by_contra! b; simp [Nat.eq_zero_of_le_zero b] at hq
    have p : 0 < 2^a*q := by positivity
    have e : 2^a*q-1+1 = 2^a*q := by omega
    exact ⟨_,(cutStarts_full _ _).mpr ⟨q,e⟩,by have := (pair_alternating e).1.2; omega⟩

/-- Two starts with the same cut have congruent endpoints and vice versa.
    The affine equation first gives the base powers, and parity adds a factor two. -/
theorem cut_congr {a j x z : ℕ} (hx : cutStarts a j x) (hz : cutStarts a j z) :
    x ≡ z [MOD cutWidth a j] ∧ citer (2*a) x ≡ citer (2*a) z [MOD cutHeight a j] := by
  let y := citer (2*a) x
  let w := citer (2*a) z
  have ex := pairCut_formula hx.1 hx.2
  have ez := pairCut_formula hz.1 hz.2
  have cop := Nat.coprime_pow_primes a a Nat.prime_two Nat.prime_three (by decide)
  have base : x ≡ z [MOD 2^a] := by
    have e : 2^a*(y+2) ≡ 2^a*(w+2) [MOD 2^a] :=
      (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right _ _)).trans
        (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right _ _)).symm
    unfold y w at e
    rw [ex,ez] at e
    exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
      (Nat.ModEq.cancel_left_of_coprime cop.gcd_eq_one
        (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) e))
  have out : y ≡ w [MOD 3^a] := by
    have e : 3^a*(x+1) ≡ 3^a*(z+1) [MOD 3^a] :=
      (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right _ _)).trans
        (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right _ _)).symm
    have u := e.add_right (2^j*3^(a-j))
    rw [← ex,← ez] at u
    exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl 2)
      (Nat.ModEq.cancel_left_of_coprime cop.symm.gcd_eq_one u)
  unfold cutWidth cutHeight
  split
  · exact ⟨base,out⟩
  next ne =>
    have even (v : ℕ) (h : cutStarts a j v) : citer (2*a) v % 2 = 0 := by
      have c := pairCut_reverse h.1 h.2
      obtain ⟨q,hq⟩ := c.2.1
      have u := ((pairEnd_direct c hq).mp ⟨v,h.1,rfl⟩).1
      have le := h.2.1
      omega
    have b : y ≡ w [MOD 2] := (even _ hx).trans (even _ hz).symm
    have more := b.add_right 2 |>.mul_left' (2^a)
    unfold y w at more
    rw [ex,ez,← pow_succ] at more
    have big := Nat.coprime_pow_primes (a+1) a Nat.prime_two Nat.prime_three (by decide)
    exact ⟨Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
      (Nat.ModEq.cancel_left_of_coprime big.gcd_eq_one
        (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) more)),
      (Nat.modEq_and_modEq_iff_modEq_mul ((show Nat.Coprime 2 3 by decide).pow_right a)).mp ⟨b,out⟩⟩

theorem cutEnds_iff {a j y : ℕ} (le : j ≤ a) :
    cutEnds a j y ↔ pairEnd a y ∧ endCut a y (a-j) := by
  constructor
  · rintro ⟨x,⟨h,c⟩,rfl⟩
    exact ⟨⟨x,h,rfl⟩,pairCut_reverse h c⟩
  · rintro ⟨⟨x,h,rfl⟩,c⟩
    obtain ⟨k,hk⟩ := pairCut_exists a x
    have d := endCut_unique c (pairCut_reverse h hk)
    have lk := hk.1
    have eq : j = k := by omega
    exact ⟨x,⟨h,eq.symm ▸ hk⟩,rfl⟩

theorem cutStarts_class {a j x : ℕ} (h : cutStarts a j x) (z : ℕ) :
    cutStarts a j z ↔ x ≡ z [MOD cutWidth a j] := by
  refine ⟨fun g => (cut_congr h g).1,?_⟩
  intro e
  unfold cutWidth at e
  split at e
  · subst j
    exact (cutStarts_full a z).mpr (((e.add_right 1).dvd_iff dvd_rfl).mp
      ((cutStarts_full a x).mp h))
  next ne =>
    have le := h.2.1
    have shift (t : ℕ) : pairStart a (t % 2^(a+1)) ↔ pairStart a t := by
      have u := pairStart_shift a (t % 2^(a+1)) (t / 2^(a+1))
      rw [Nat.mod_add_div] at u
      exact u.symm
    have hz := (shift z).mp (by rw [← show x % 2^(a+1) = z % 2^(a+1) from e]
                                exact (shift x).mpr h.1)
    have v := (e.add_right 1).dvd_iff (Nat.pow_dvd_pow 2 (show j ≤ a+1 by omega))
    have w := (e.add_right 1).dvd_iff (Nat.pow_dvd_pow 2 (show j+1 ≤ a+1 by omega))
    exact ⟨hz,le,v.mp h.2.2.1,Or.inr (fun d => (h.2.2.2.resolve_left ne) (w.mpr d))⟩

theorem cutEnds_class {a j y : ℕ} (h : cutEnds a j y) (z : ℕ) :
    cutEnds a j z ↔ y ≡ z [MOD cutHeight a j] := by
  obtain ⟨x,hx,rfl⟩ := h
  refine ⟨?_,?_⟩
  · rintro ⟨v,hv,rfl⟩
    exact (cut_congr hx hv).2
  intro e
  unfold cutHeight at e
  split at e
  · subst j
    exact (cutEnds_full a z).mpr (((e.add_right 1).dvd_iff dvd_rfl).mp
      ((cutEnds_full a _).mp ⟨x,hx,rfl⟩))
  next ne =>
    have le := hx.2.1
    have h := pairCut_reverse hx.1 hx.2
    have eq : citer (2*a) x % (2*3^a) = z % (2*3^a) := e
    have v := (e.add_right 2).dvd_iff (dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3
      (show a-j ≤ a by omega)) 2)
    refine (cutEnds_iff le).mpr ⟨(pairEnd_mod a z).mp ?_,h.1,v.mp h.2.1,?_⟩
    · rw [← eq]; exact (pairEnd_mod a _).mpr ⟨x,hx.1,rfl⟩
    by_cases b : a-j = a
    · exact Or.inl b
    have d := h.2.2.resolve_left b
    have w := (e.add_right 2).dvd_iff (dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3
      (show a-j+1 ≤ a by omega)) 2)
    exact Or.inr (fun b => d (w.mpr b))

/-- Any nonempty single congruence class has precisely these periods. -/
theorem class_period_iff {P : ℕ → Prop} {D x : ℕ} (cls : ∀ z, P z ↔ x ≡ z [MOD D])
    (T : ℕ) : (∀ z, P (z+T) ↔ P z) ↔ D ∣ T := by
  have step (z : ℕ) : z ≡ z+T [MOD D] ↔ D ∣ T := by
    rw [Nat.modEq_iff_dvd' (Nat.le_add_right z T),Nat.add_sub_cancel_left]
  constructor
  · intro h
    exact (step x).mp ((cls _).mp ((h x).mpr ((cls x).mpr (Nat.ModEq.refl x))))
  · intro d z
    rw [cls,cls]
    exact ⟨fun e => e.trans ((step z).mpr d).symm,fun e => e.trans ((step z).mpr d)⟩

theorem cut_periods {a j : ℕ} (le : j ≤ a) (T : ℕ) :
    ((∀ x, cutStarts a j (x+T) ↔ cutStarts a j x) ↔ cutWidth a j ∣ T) ∧
    ((∀ y, cutEnds a j (y+T) ↔ cutEnds a j y) ↔ cutHeight a j ∣ T) := by
  obtain ⟨x,_,h,c⟩ := pairCut_realize a j 0 le
  have hx : cutStarts a j x := ⟨h,c⟩
  have hy : cutEnds a j (citer (2*a) x) := ⟨x,hx,rfl⟩
  exact ⟨class_period_iff (cutStarts_class hx) T,class_period_iff (cutEnds_class hy) T⟩

/-- A correction value identifies the cut, for a fixed number of pairs. -/
theorem cut_error_iff {a j x : ℕ} (le : j ≤ a) (h : pairStart a x) :
    cutStarts a j x ↔ 2^a * citer (2*a) x = 3^a * x + pairError a j := by
  refine ⟨fun u => pairCut_error h u.2,?_⟩
  intro e
  obtain ⟨k,c⟩ := pairCut_exists a x
  have d := Nat.add_left_cancel (e.symm.trans (pairCut_error h c))
  rcases Nat.lt_trichotomy j k with lt | eq | gt
  · exact ((pairError_strict lt c.1).ne' d).elim
  · exact ⟨h,eq.symm ▸ c⟩
  · exact ((pairError_strict gt le).ne d).elim

#print axioms cut_error_iff
#print axioms cutStarts_full
#print axioms cutEnds_full
#print axioms cut_congr
#print axioms cutEnds_iff
#print axioms cutStarts_class
#print axioms cutEnds_class
#print axioms cut_periods

/-- The correction gap separates the two edge factors from the distance. -/
theorem pairError_gap {a i j : ℕ} (lt : i < j) (le : j ≤ a) :
    pairError a i - pairError a j = 2^i * 3^(a-j) * (3^(j-i)-2^(j-i)) := by
  have b := pairError_floor le
  have c := pairError_floor (lt.le.trans le)
  have d := Nat.pow_le_pow_left (by decide : 2 ≤ 3) a
  rw [Nat.mul_sub, Nat.mul_assoc (2^i), ← pow_add, show a-j+(j-i) = a-i by omega,
    Nat.mul_right_comm (2^i), ← pow_add, Nat.add_sub_of_le lt.le]
  unfold pairError
  omega

/-- At positive distance the last factor is coprime to both 2 and 3. -/
theorem pairGap_coprime {d : ℕ} (hd : 0 < d) :
    Nat.Coprime 2 (3^d - 2^d) ∧ Nat.Coprime 3 (3^d - 2^d) := by
  have h := Nat.pow_le_pow_left (by decide : 2 ≤ 3) d
  have e := Nat.sub_add_cancel h
  have u : 2 ∣ 2^d := Nat.pow_dvd_pow 2 (show 1 ≤ d by omega)
  have v : 3 ∣ 3^d := Nat.pow_dvd_pow 3 (show 1 ≤ d by omega)
  have c := (show Nat.Coprime 2 3 by decide).pow_right d
  have f := (show Nat.Coprime 3 2 by decide).pow_right d
  rw [Nat.prime_two.coprime_iff_not_dvd] at c
  rw [Nat.prime_two.coprime_iff_not_dvd]
  rw [Nat.prime_three.coprime_iff_not_dvd] at f
  rw [Nat.prime_three.coprime_iff_not_dvd]
  constructor
  · intro b
    apply c
    rw [← e]
    exact dvd_add b u
  · intro b
    apply f
    exact (Nat.dvd_add_iff_right b).mpr (by rw [e]; exact v)

/-- All collisions for a modulus with its 2 and 3 factors removed. -/
theorem pairError_collision {a i j m : ℕ} (lt : i < j) (le : j ≤ a)
    (u v : ℕ) (h2 : m.Coprime 2) (h3 : m.Coprime 3) :
    pairError a i ≡ pairError a j [MOD 2^u * 3^v * m] ↔
      u ≤ i ∧ v ≤ a-j ∧ m ∣ 3^(j-i)-2^(j-i) := by
  have eq : pairError a i ≡ pairError a j [MOD 2^u * 3^v * m] ↔
      2^u * 3^v * m ∣ 2^i * 3^(a-j) * (3^(j-i)-2^(j-i)) := by
    rw [← pairError_gap lt le, ← Nat.modEq_iff_dvd' (pairError_strict lt le).le]
    exact ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩
  rw [eq]
  obtain ⟨c2,c3⟩ := pairGap_coprime (show 0 < j-i by omega)
  have cp := (h2.pow_right i).mul_right (h3.pow_right (a-j))
  constructor
  · intro d
    have xy := dvd_trans (dvd_mul_right _ m) d
    have x := dvd_trans (dvd_mul_right _ (3^v)) xy
    have y := dvd_trans (dvd_mul_left (3^v) (2^u)) xy
    have z := dvd_trans (dvd_mul_left m (2^u * 3^v)) d
    have u3 := Nat.coprime_pow_primes u (a-j) Nat.prime_two Nat.prime_three (by decide)
    have v2 := Nat.coprime_pow_primes v i Nat.prime_three Nat.prime_two (by decide)
    rw [(c2.pow_left u).dvd_mul_right, u3.dvd_mul_right,
        Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)] at x
    rw [(c3.pow_left v).dvd_mul_right, v2.dvd_mul_left,
        Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)] at y
    exact ⟨x,y,cp.dvd_of_dvd_mul_left z⟩
  · rintro ⟨x,y,z⟩
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 x) (Nat.pow_dvd_pow 3 y)) z

/-- No two cuts in the prescribed range have the same correction residue. -/
def separatesCuts (a B : ℕ) : Prop :=
  ∀ i j : ℕ, i < j → j ≤ a → ¬ pairError a i ≡ pairError a j [MOD B]

/-- Only the distances that still fit between the two edges need checking. -/
theorem separatesCuts_iff {m : ℕ} (a u v : ℕ) (h2 : m.Coprime 2) (h3 : m.Coprime 3) :
    separatesCuts a (2^u * 3^v * m) ↔
      ∀ d : ℕ, 0 < d → d+u+v ≤ a → ¬ m ∣ 3^d - 2^d := by
  constructor
  · intro h d hd fit b
    apply h u (u+d) (by omega) (by omega)
    exact (pairError_collision (by omega) (by omega) u v h2 h3).mpr
      ⟨le_rfl,by omega,by rwa [Nat.add_sub_cancel_left]⟩
  · intro h i j lt le eq
    obtain ⟨x,y,z⟩ := (pairError_collision lt le u v h2 h3).mp eq
    exact h (j-i) (by omega) (by omega) z

/-- For powers of two and three alone the sum of the exponents is decisive. -/
theorem separatesCuts_smooth (a u v : ℕ) :
    separatesCuts a (2^u * 3^v) ↔ a ≤ u+v := by
  have h := separatesCuts_iff a u v (m:=1) (by simp) (by simp)
  rw [mul_one] at h
  rw [h]
  constructor
  · intro t
    by_contra! b
    exact t 1 (by omega) (by omega) (one_dvd _)
  · intro t d pos fit
    omega

#print axioms pairError_gap
#print axioms pairGap_coprime
#print axioms pairError_collision
#print axioms separatesCuts_iff
#print axioms separatesCuts_smooth

/-- The first positive gap giving equal powers. This includes m = 1. -/
def firstGap (m r : ℕ) : Prop :=
  0 < r ∧ m ∣ 3^r-2^r ∧ ∀ d : ℕ, 0 < d → m ∣ 3^d-2^d → r ≤ d

theorem firstGap_exists {m : ℕ} (h2 : m.Coprime 2) (h3 : m.Coprime 3) :
    ∃ r, firstGap m r := by
  have pos : 0 < m := by
    by_contra! e
    simp [Nat.eq_zero_of_le_zero e] at h2
  have ex : ∃ d : ℕ, 0 < d ∧ m ∣ 3^d-2^d := by
    refine ⟨m.totient, Nat.totient_pos.mpr pos, ?_⟩
    apply (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (by decide : 2 ≤ 3) m.totient)).mp
    exact (Nat.ModEq.pow_totient h2.symm).trans (Nat.ModEq.pow_totient h3.symm).symm
  exact ⟨Nat.find ex,(Nat.find_spec ex).1,(Nat.find_spec ex).2,
    fun _ hd hit => Nat.find_min' ex ⟨hd,hit⟩⟩

def cutResidues (a B n : ℕ) :=
  (Finset.range n).image (fun j => pairError a j % B)

/-- Exactly the indices from u+r through a-v repeat an earlier residue. -/
theorem cut_repeat_iff {a j m r : ℕ} (le : j ≤ a) (u v : ℕ)
    (h2 : m.Coprime 2) (h3 : m.Coprime 3) (hr : firstGap m r) :
    pairError a j % (2^u*3^v*m) ∈ cutResidues a (2^u*3^v*m) j ↔
      u+r ≤ j ∧ j+v ≤ a := by
  rw [cutResidues, Finset.mem_image]
  have pos := hr.1
  constructor
  · rintro ⟨i,hi,e⟩
    have lt := Finset.mem_range.mp hi
    obtain ⟨b,c,d⟩ := (pairError_collision lt le u v h2 h3).mp e
    have gap := hr.2.2 (j-i) (by omega) d
    omega
  · rintro ⟨b,c⟩
    refine ⟨j-r,Finset.mem_range.mpr (by omega),?_⟩
    apply (pairError_collision (by omega : j-r < j) le u v h2 h3).mpr
    exact ⟨by omega,by omega,by rw [show j-(j-r) = r by omega]; exact hr.2.1⟩

/-- Count first occurrences up to but excluding n. The subtracted
    interval is empty when the two edges overlap. -/
theorem cutResidues_prefix {a m r : ℕ} (u v : ℕ) (h2 : m.Coprime 2) (h3 : m.Coprime 3)
    (hr : firstGap m r) (n : ℕ) (le : n ≤ a+1) :
    (cutResidues a (2^u*3^v*m) n).card = n - (min n (a+1-v) - (u+r)) := by
  induction n with
  | zero => simp [cutResidues]
  | succ n ih =>
    have prev := ih (by omega)
    have step : cutResidues a (2^u*3^v*m) (n+1) =
        insert (pairError a n % (2^u*3^v*m)) (cutResidues a (2^u*3^v*m) n) := by
      rw [cutResidues, Finset.range_add_one, Finset.image_insert, cutResidues]
    rw [step]
    have rep := cut_repeat_iff (a:=a) (j:=n) (by omega) u v h2 h3 hr
    by_cases same : u+r ≤ n ∧ n+v ≤ a
    · rw [Finset.insert_eq_of_mem (rep.mpr same)]
      omega
    · rw [Finset.card_insert_of_notMem (mt rep.mp same)]
      omega

/-- The exact number of distinct correction residues modulo a factored B. -/
theorem cutResidues_card {m r : ℕ} (a u v : ℕ) (h2 : m.Coprime 2) (h3 : m.Coprime 3)
    (hr : firstGap m r) :
    (cutResidues a (2^u*3^v*m) (a+1)).card = min (a+1) (u+v+r) := by
  rw [cutResidues_prefix u v h2 h3 hr _ le_rfl]
  omega

#print axioms firstGap_exists
#print axioms cut_repeat_iff
#print axioms cutResidues_prefix
#print axioms cutResidues_card

/-- Every gap is a multiple of the first return, and conversely. -/
theorem firstGap_dvd_iff {m r : ℕ} (h2 : m.Coprime 2) (hr : firstGap m r) (d : ℕ) :
    m ∣ 3^d-2^d ↔ r ∣ d := by
  have p (k : ℕ) : 2^(r*k) ≡ 3^(r*k) [MOD m] := by
    rw [pow_mul,pow_mul]
    exact ((Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (by decide : 2 ≤ 3) r)).mpr hr.2.1).pow k
  rw [← Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (by decide : 2 ≤ 3) d)]
  constructor
  · intro e
    have l := Nat.mod_lt d hr.1
    have small : 2^(d%r) ≡ 3^(d%r) [MOD m] := by
      apply Nat.ModEq.cancel_left_of_coprime (h2.pow_right (r*(d/r))).gcd_eq_one
      apply Nat.ModEq.trans _ ((p (d/r)).symm.mul_right (3^(d%r)))
      rw [← pow_add, ← pow_add, Nat.div_add_mod]
      exact e
    by_contra bad
    have b : 0 < d%r := Nat.pos_of_ne_zero (fun z => bad (Nat.dvd_of_mod_eq_zero z))
    exact (not_le_of_gt l) (hr.2.2 _ b ((Nat.modEq_iff_dvd'
      (Nat.pow_le_pow_left (by decide : 2 ≤ 3) (d%r))).mp small))
  · rintro ⟨k,rfl⟩
    exact p k

/-- A cut outside the middle interval cannot share its residue with another cut. -/
theorem cut_same_iff {a i j m r : ℕ} (hi : i ≤ a) (hj : j ≤ a) (u v : ℕ)
    (h2 : m.Coprime 2) (h3 : m.Coprime 3) (hr : firstGap m r) :
    pairError a i % (2^u*3^v*m) = pairError a j % (2^u*3^v*m) ↔
      i = j ∨ (u ≤ i ∧ i+v ≤ a ∧ u ≤ j ∧ j+v ≤ a ∧ i ≡ j [MOD r]) := by
  have ordered (x y : ℕ) (lt : x < y) (le : y ≤ a) :
      pairError a x % (2^u*3^v*m) = pairError a y % (2^u*3^v*m) ↔
      u ≤ x ∧ y+v ≤ a ∧ x ≡ y [MOD r] := by
    change pairError a x ≡ pairError a y [MOD 2^u*3^v*m] ↔ _
    rw [pairError_collision lt le u v h2 h3, firstGap_dvd_iff h2 hr,
      Nat.modEq_iff_dvd' lt.le]
    have e : v ≤ a-y ↔ y+v ≤ a := by omega
    rw [e]
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · rw [ordered i j lt hj]
    unfold Nat.ModEq
    omega
  · subst j
    simp
  · rw [eq_comm,ordered j i gt hi]
    unfold Nat.ModEq
    omega

/-- All group numbers sharing the correction residue of j. -/
def cutFiber (a B j : ℕ) :=
  (Finset.range (a+1)).filter (fun i => pairError a i % B = pairError a j % B)

/-- Exact multiplicity, with the remainder allocated from the left edge. -/
theorem cutFiber_card {a j m r : ℕ} (hj : j ≤ a) (u v : ℕ)
    (h2 : m.Coprime 2) (h3 : m.Coprime 3) (hr : firstGap m r) :
    (cutFiber a (2^u*3^v*m) j).card =
      if u ≤ j ∧ j+v ≤ a then
        (a+1-u-v)/r + if (j-u)%r < (a+1-u-v)%r then 1 else 0
      else 1 := by
  split
  next middle =>
    rw [← Nat.count_modEq_card _ hr.1, Nat.count_eq_card_filter_range]
    refine Finset.card_bij (fun i _ => i-u) ?_ ?_ ?_
    · intro i hi
      obtain ⟨b,e⟩ := Finset.mem_filter.mp hi
      have le := Finset.mem_range.mp b
      obtain ⟨l,t,c⟩ : u ≤ i ∧ i+v ≤ a ∧ i ≡ j [MOD r] := by
        rcases (cut_same_iff (by omega : i ≤ a) hj u v h2 h3 hr).mp e with eq | h
        · subst i; exact ⟨middle.1,middle.2,Nat.ModEq.refl _⟩
        exact ⟨h.1,h.2.1,h.2.2.2.2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩
      apply Nat.ModEq.add_left_cancel' u
      rwa [Nat.add_sub_of_le l,Nat.add_sub_of_le middle.1]
    · intro i hi k hk eq
      simp only [cutFiber,Finset.mem_filter,Finset.mem_range] at hi hk
      have b := (cut_same_iff (by omega : i ≤ a) hj u v h2 h3 hr).mp hi.2
      have c := (cut_same_iff (by omega : k ≤ a) hj u v h2 h3 hr).mp hk.2
      omega
    · intro t ht
      obtain ⟨b,c⟩ := Finset.mem_filter.mp ht
      have l := Finset.mem_range.mp b
      refine ⟨u+t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩,by omega⟩
      apply (cut_same_iff (by omega : u+t ≤ a) hj u v h2 h3 hr).mpr
      refine Or.inr ⟨by omega,by omega,middle.1,middle.2,?_⟩
      simpa only [Nat.add_sub_of_le middle.1] using Nat.ModEq.add_left u c
  next edge =>
    have e : cutFiber a (2^u*3^v*m) j = {j} := by
      ext i
      simp only [cutFiber,Finset.mem_filter,Finset.mem_range,Finset.mem_singleton]
      constructor
      · rintro ⟨b,c⟩
        rcases (cut_same_iff (by omega : i ≤ a) hj u v h2 h3 hr).mp c with eq | h
        · exact eq
        exact (edge ⟨h.2.2.1,h.2.2.2.1⟩).elim
      · rintro rfl; exact ⟨by omega,rfl⟩
    rw [e,Finset.card_singleton]

/-- The bound compares middle groups only, not the two singleton edges. -/
theorem cutFiber_balanced {a i j m r u v : ℕ} (hi : u ≤ i ∧ i+v ≤ a)
    (hj : u ≤ j ∧ j+v ≤ a) (h2 : m.Coprime 2) (h3 : m.Coprime 3) (hr : firstGap m r) :
    (cutFiber a (2^u*3^v*m) i).card ≤ (cutFiber a (2^u*3^v*m) j).card + 1 := by
  rw [cutFiber_card (by omega : i ≤ a) u v h2 h3 hr,
    cutFiber_card (by omega : j ≤ a) u v h2 h3 hr,ite_eq_left hi,ite_eq_left hj]
  split_ifs <;> omega

#print axioms firstGap_dvd_iff
#print axioms cut_same_iff
#print axioms cutFiber_card
#print axioms cutFiber_balanced

/-- Uniform recovery of two residues from the correction alone.
    Set either target modulus to 1 to ignore that coordinate. -/
def deltaRecovery (a B n t : ℕ) : Prop :=
  ∀ i j x z, cutStarts a i x → cutStarts a j z →
    pairError a i ≡ pairError a j [MOD B] →
    x ≡ z [MOD n] ∧ citer (2*a) x ≡ citer (2*a) z [MOD t]

/-- Even exact knowledge of the cut leaves the full alternating progression. -/
theorem delta_caps {a B n t : ℕ} (h : deltaRecovery a B n t) :
    n ∣ 2^a ∧ t ∣ 3^a := by
  obtain ⟨x,_,p,c⟩ := pairCut_realize a a 0 le_rfl
  have hx : cutStarts a a x := ⟨p,c⟩
  have hy : cutEnds a a (citer (2*a) x) := ⟨x,hx,rfl⟩
  have next (w D : ℕ) : w ≡ w+D [MOD D] := by
    rw [Nat.modEq_iff_dvd' (Nat.le_add_right w D), Nat.add_sub_cancel_left]
  have xs := (cutStarts_class hx _).mpr (next x (cutWidth a a))
  obtain ⟨z,hz,eq⟩ := (cutEnds_class hy _).mpr (next _ (cutHeight a a))
  have ex := (h a a _ _ hx xs (Nat.ModEq.refl _)).1
  have ey := (h a a _ _ hx hz (Nat.ModEq.refl _)).2
  rw [eq] at ey
  have dx := (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mp ex
  have dy := (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mp ey
  simpa [cutWidth,cutHeight] using And.intro dx dy

/-- Any two conflated cuts bound the recoverable powers at opposite edges. -/
theorem delta_collision_caps {a B n t i j : ℕ} (h : deltaRecovery a B n t)
    (lt : i < j) (le : j ≤ a) (eq : pairError a i ≡ pairError a j [MOD B]) :
    n ∣ 2^i ∧ t ∣ 3^(a-j) := by
  obtain ⟨x,_,px,cx⟩ := pairCut_realize a i 0 (lt.le.trans le)
  obtain ⟨z,_,pz,cz⟩ := pairCut_realize a j 0 le
  obtain ⟨ex,ey⟩ := h i j x z ⟨px,cx⟩ ⟨pz,cz⟩ eq
  obtain ⟨dn,dt⟩ := delta_caps h
  obtain ⟨k,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dn
  obtain ⟨l,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp dt
  constructor
  · apply Nat.pow_dvd_pow
    by_contra! bad
    have same := (ex.add_right 1).dvd_iff (Nat.pow_dvd_pow 2 bad)
    exact (cx.2.2.resolve_left (by omega)) (same.mpr
      (dvd_trans (Nat.pow_dvd_pow 2 lt) cz.2.1))
  · apply Nat.pow_dvd_pow
    by_contra! bad
    have same := (ey.add_right 2).dvd_iff (Nat.pow_dvd_pow 3 bad)
    have endx := pairCut_reverse px cx
    have endz := pairCut_reverse pz cz
    exact (endz.2.2.resolve_left (by omega)) (same.mp
      (dvd_trans (Nat.pow_dvd_pow 3 (by omega)) endx.2.1))

/-- A single distance fitting the central interval yields both sharp
    obstructions, using its leftmost and rightmost possible placements. -/
theorem delta_recover_iff {a m n t : ℕ} (u v : ℕ) (h2 : m.Coprime 2) (h3 : m.Coprime 3) :
    deltaRecovery a (2^u*3^v*m) n t ↔
    n ∣ 2^a ∧ t ∣ 3^a ∧ (separatesCuts a (2^u*3^v*m) ∨ (n ∣ 2^u ∧ t ∣ 3^v)) := by
  constructor
  · intro h
    obtain ⟨dn,dt⟩ := delta_caps h
    refine ⟨dn,dt,?_⟩
    by_cases s : separatesCuts a (2^u*3^v*m)
    · exact Or.inl s
    right
    rw [separatesCuts_iff a u v h2 h3] at s
    push Not at s
    obtain ⟨d,pos,fit,hit⟩ := s
    have place (i : ℕ) (lo : u ≤ i) (hi : i+d+v ≤ a) :
        n ∣ 2^i ∧ t ∣ 3^(a-(i+d)) := by
      have lt : i < i+d := by omega
      exact delta_collision_caps h lt (by omega)
        ((pairError_collision lt (by omega) u v h2 h3).mpr
          ⟨lo,by omega,by rwa [Nat.add_sub_cancel_left]⟩)
    have last := (place (a-v-d) (by omega) (by omega)).2
    rw [show a-(a-v-d+d) = v by omega] at last
    exact ⟨(place u le_rfl (by omega)).1,last⟩
  · rintro ⟨dn,dt,s⟩ i j x z hx hz eq
    by_cases same : i = j
    · subst j
      obtain ⟨f,g⟩ := cut_congr hx hz
      have d : 2^a ∣ cutWidth a i := by
        unfold cutWidth; split
        · exact dvd_rfl
        · exact Nat.pow_dvd_pow 2 (by omega)
      have e : 3^a ∣ cutHeight a i := by
        unfold cutHeight; split
        · exact dvd_rfl
        · exact Nat.dvd_mul_left _ _
      exact ⟨f.of_dvd (dvd_trans dn d),g.of_dvd (dvd_trans dt e)⟩
    obtain ⟨r,hr⟩ := firstGap_exists h2 h3
    obtain ⟨bi,ci,bj,cj,_⟩ :=
      ((cut_same_iff hx.2.1 hz.2.1 u v h2 h3 hr).mp eq).resolve_left same
    rcases s with sep | ⟨d,e⟩
    · rcases lt_or_gt_of_ne same with lt|gt
      · exact (sep i j lt hz.2.1 eq).elim
      exact (sep j i gt hx.2.1 eq.symm).elim
    have congr (w k : ℕ) (hw : cutStarts a k w) (b : u ≤ k) (c : k+v ≤ a) :
        w+1 ≡ 0 [MOD n] ∧ citer (2*a) w+2 ≡ 0 [MOD t] :=
      ⟨Nat.modEq_zero_iff_dvd.mpr (dvd_trans d (dvd_trans (Nat.pow_dvd_pow _ b) hw.2.2.1)),
       Nat.modEq_zero_iff_dvd.mpr (dvd_trans e (dvd_trans (Nat.pow_dvd_pow _ (by omega))
         (pairCut_reverse hw.1 hw.2).2.1))⟩
    obtain ⟨p,q⟩ := congr x i hx bi ci
    obtain ⟨f,g⟩ := congr z j hz bj cj
    exact ⟨Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) (p.trans f.symm),
      Nat.ModEq.add_right_cancel (Nat.ModEq.refl 2) (q.trans g.symm)⟩

#print axioms delta_caps
#print axioms delta_collision_caps
#print axioms delta_recover_iff

end OrbitMass.PrimitiveWindows

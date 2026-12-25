import CollatzIterate
import Mathlib.Tactic.Ring

/-! Replay finite standard Collatz clock words on whole affine families.
An odd coefficient is rejected: in that case parity is not uniform in the parameter. -/
namespace AffineMeeting
open CollatzIterate

structure Form where
  slope : Nat
  offset : Nat
  deriving DecidableEq, Repr

def Form.eval (f : Form) (q : Nat) : Nat := f.slope * q + f.offset

def Form.step (f : Form) (odd : Bool) : Option Form :=
  if f.slope % 2 != 0 then none
  else if odd then
    if f.offset % 2 == 1 then some ⟨3 * f.slope, 3 * f.offset + 1⟩ else none
  else
    if f.offset % 2 == 0 then some ⟨f.slope / 2, f.offset / 2⟩ else none

theorem Form.step_sound {f g : Form} {odd : Bool} (h : f.step odd = some g) (q : Nat) :
    f.eval q % 2 = (if odd then 1 else 0) ∧ collatz (f.eval q) = g.eval q := by
  rcases f with ⟨a, b⟩
  have divMul {a : Nat} (ha : a % 2 = 0) : a / 2 * q * 2 = a * q := by
    rw [Nat.mul_right_comm, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ha)]
  by_cases ha : a % 2 = 0
  · cases odd
    · by_cases hb : b % 2 = 0
      · simp [Form.step, ha, hb] at h
        subst g
        have hq := divMul ha
        have he : (a * q + b) % 2 = 0 := by omega
        refine ⟨he, ?_⟩
        simp only [Form.eval, collatz_even he]
        omega
      · simp [Form.step, ha, hb] at h
    · by_cases hb : b % 2 = 1
      · simp [Form.step, ha, hb] at h
        subst g
        have hq := divMul ha
        have he : (a * q + b) % 2 = 1 := by omega
        refine ⟨he, ?_⟩
        simp only [Form.eval, collatz_odd he, Nat.mul_assoc]
        omega
      · simp [Form.step, ha, hb] at h
  · simp [Form.step, ha] at h

/-- Words are stored in chronological order, `true` for an odd step. -/
def replay : Form → List Bool → Option Form
  | f, [] => some f
  | f, bit :: rest => (f.step bit).bind fun g => replay g rest

theorem replay_sound {f g : Form} {w : List Bool} (h : replay f w = some g) (q : Nat) :
    citer w.length (f.eval q) = g.eval q := by
  have advance (n x : Nat) : citer (n + 1) x = citer n (collatz x) := by
    induction n with
    | zero => rfl
    | succ n ih => change collatz (citer (n + 1) x) = collatz (citer n (collatz x)); rw [ih]
  induction w generalizing f with
  | nil =>
      simp [replay] at h
      subst g
      rfl
  | cons bit rest ih =>
      cases hs : f.step bit with
      | none => simp [replay, hs] at h
      | some mid =>
          have tail : replay mid rest = some g := by simpa [replay, hs] using h
          rw [List.length_cons, advance, (Form.step_sound hs q).2]
          exact ih tail

/-- Exact parity along the integer orbit, not merely parity of the affine output. -/
def Follows : List Bool → Nat → Prop
  | [], _ => True
  | bit :: rest, x => x % 2 = (if bit then 1 else 0) ∧ Follows rest (collatz x)

theorem replay_follows {f g : Form} {w : List Bool} (h : replay f w = some g) (q : Nat) :
    Follows w (f.eval q) := by
  induction w generalizing f with
  | nil => trivial
  | cons bit rest ih =>
      cases hs : f.step bit with
      | none => simp [replay, hs] at h
      | some mid =>
          have tail : replay mid rest = some g := by simpa [replay, hs] using h
          obtain ⟨parity, step⟩ := Form.step_sound hs q
          exact ⟨parity, step.symm ▸ ih tail⟩
/-- Sufficient coefficientwise comparison, uniform in the natural parameter. -/
def Form.below (f u : Form) : Bool := decide (f.slope ≤ u.slope ∧ f.offset ≤ u.offset)

theorem Form.below_sound {f u : Form} (h : Form.below f u = true) (q : Nat) : f.eval q ≤ u.eval q := by
  obtain ⟨hs, hb⟩ := of_decide_eq_true h
  exact Nat.add_le_add (Nat.mul_le_mul_right q hs) hb

/-- Check odd instants on the word, with a conservative unconditional endpoint check. -/
def oddHeightCheck (u : Form) : Form → List Bool → Bool
  | f, [] => Form.below f u
  | f, bit :: w =>
    (if bit then Form.below f u else true) &&
      match f.step bit with
      | none => false
      | some g => oddHeightCheck u g w

theorem oddHeightCheck_sound {u f : Form} {w : List Bool} (h : oddHeightCheck u f w = true)
    (q t : Nat) (ht : t ≤ w.length) (parity : citer t (f.eval q) % 2 = 1) :
    citer t (f.eval q) ≤ u.eval q := by
  have advance (n x : Nat) : citer (n + 1) x = citer n (collatz x) := by
    induction n with
    | zero => rfl
    | succ n ih => change collatz (citer (n + 1) x) = collatz (citer n (collatz x)); rw [ih]
  induction w generalizing f t with
  | nil =>
    have eq : t = 0 := by simpa using ht
    subst t
    exact Form.below_sound h q
  | cons bit w ih =>
    cases hs : f.step bit with
    | none => simp [oddHeightCheck, hs] at h
    | some g =>
      have both : ((if bit then Form.below f u else true) = true) ∧ oddHeightCheck u g w = true := by
        simpa only [oddHeightCheck, hs, Bool.and_eq_true] using h
      obtain ⟨p, e⟩ := Form.step_sound hs q
      cases t with
      | zero =>
        cases bit with
        | false =>
          change f.eval q % 2 = 0 at p
          change f.eval q % 2 = 1 at parity
          omega
        | true => exact Form.below_sound both.1 q
      | succ t =>
        rw [advance, e] at parity ⊢
        exact ih both.2 t (by simpa only [List.length_cons, Nat.succ_le_succ_iff] using ht) parity

structure Certificate where
  large : Form
  small : Form
  left : List Bool
  right : List Bool
  deriving Repr

/-- Include positivity, strict order, and genuinely different clocks in the check. -/
def Certificate.check (c : Certificate) : Bool :=
  decide (0 < c.small.offset ∧ c.small.offset < c.large.offset ∧
    c.small.slope ≤ c.large.slope ∧ c.left.length ≠ c.right.length) &&
      match replay c.large c.left, replay c.small c.right with
      | some l, some r => decide (l = r)
      | _, _ => false

theorem Certificate.sound {c : Certificate} (h : c.check = true) (q : Nat) :
    0 < c.small.eval q ∧ c.small.eval q < c.large.eval q ∧
    c.left.length ≠ c.right.length ∧
    citer c.left.length (c.large.eval q) = citer c.right.length (c.small.eval q) := by
  unfold Certificate.check at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨order, paths⟩ := h
  obtain ⟨hp, hb, ha, hk⟩ := of_decide_eq_true order
  have hm := Nat.mul_le_mul_right q ha
  cases hl : replay c.large c.left <;> cases hr : replay c.small c.right <;>
    simp [hl, hr] at paths
  exact ⟨by unfold Form.eval; omega, by unfold Form.eval; omega, hk,
    (replay_sound hl q).trans (paths ▸ (replay_sound hr q).symm)⟩

/-- Successful checks also certify the parity words independently of the final equality. -/
theorem Certificate.follows {c : Certificate} (h : c.check = true) (q : Nat) :
    Follows c.left (c.large.eval q) ∧ Follows c.right (c.small.eval q) := by
  unfold Certificate.check at h
  simp only [Bool.and_eq_true] at h
  have paths := h.2
  cases hl : replay c.large c.left <;> cases hr : replay c.small c.right <;>
    simp [hl, hr] at paths
  exact ⟨replay_follows hl q, replay_follows hr q⟩

/-- Turn the standard trace (true = even) into the replay convention
(true = odd). -/
def clockWord (k n : Nat) : List Bool := (pattern k n).map (!·)

theorem clockWord_length (k n : Nat) : (clockWord k n).length = k := by
  simp [clockWord, pattern_length]

private theorem citer_head (k n : Nat) : citer (k+1) n = citer k (collatz n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change collatz (citer (k+1) n) = collatz (citer k (collatz n))
    rw [ih]

/-- Run a concrete trace on an affine input with a dyadic parity allowance.
Allocating one dyadic factor per standard step gives terminal gain
`2 * 6^(odd count)` in this choice of input parameter. -/
theorem replay_clockWord_scaled (k n u : Nat) :
    replay ⟨2^(k+1) * u, n⟩ (clockWord k n) =
      some ⟨2 * 6^countOdd k n * u, citer k n⟩ := by
  induction k generalizing n u with
  | zero => simp [clockWord, pattern, replay, countOdd, citer]
  | succ k ih =>
    let L := 2^(k+1)
    have coef : 2^(k+1+1) * u = 2 * (L * u) := by
      dsimp [L]
      rw [pow_succ (2 : Nat) (k+1)]
      ring
    have parity : (2 * (L * u)) % 2 = 0 := by omega
    by_cases even : n % 2 = 0
    · have hstep : Form.step ⟨2^(k+1+1) * u, n⟩ false =
          some ⟨L*u, collatz n⟩ := by
        rw [coef, collatz_even even]
        have half : 2 * (L * u) / 2 = L * u := by omega
        simp [Form.step, parity, even, half]
      have hword : clockWord (k+1) n = false :: clockWord k (collatz n) := by
        simp [clockWord, pattern, even]
      rw [hword, replay, hstep]
      simp only [Option.bind_some, citer_head, countOdd, ite_eq_left even, zero_add]
      exact ih _ _
    · have odd : n % 2 = 1 := by omega
      have hstep : Form.step ⟨2^(k+1+1) * u, n⟩ true =
          some ⟨L * (6*u), collatz n⟩ := by
        rw [coef, collatz_odd odd]
        have left : 3 * (2 * (L * u)) = L * (6*u) := by ring
        simp [Form.step, parity, odd, left]
      have hword : clockWord (k+1) n = true :: clockWord k (collatz n) := by
        simp [clockWord, pattern, even]
      rw [hword, replay, hstep]
      simp only [Option.bind_some, citer_head, countOdd, ite_eq_right even]
      have trans := ih (collatz n) (6*u)
      change replay ⟨L * (6*u), collatz n⟩ (clockWord k (collatz n)) = _ at trans
      rw [trans, pow_add, pow_one]
      congr 2
      ring

/-- Balance the common output slopes using the opposite odd counts. -/
def liftMeeting (n m a b : Nat) : Certificate :=
  ⟨⟨2^(a+1)*6^countOdd b m, n⟩, ⟨2^(b+1)*6^countOdd a n, m⟩,
    clockWord a n, clockWord b m⟩

/-- For this explicit two-sided affine lift, the entire certificate succeeds
exactly when the concrete meeting and directional slope inequality hold. -/
theorem liftMeeting_check_iff (n m a b : Nat) :
    (liftMeeting n m a b).check = true ↔
      0 < m ∧ m < n ∧ a ≠ b ∧
      2^(b+1)*6^countOdd a n ≤ 2^(a+1)*6^countOdd b m ∧ citer a n = citer b m := by
  have swap : 2*6^countOdd a n*6^countOdd b m =
      2*6^countOdd b m*6^countOdd a n := by ring
  unfold Certificate.check liftMeeting
  simp only [clockWord_length, replay_clockWord_scaled, swap, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨pos, small, order, clocks⟩, eq⟩
    exact ⟨pos, small, clocks, order, congrArg Form.offset eq⟩
  · rintro ⟨pos, small, clocks, order, hit⟩
    exact ⟨⟨pos, small, order, clocks⟩, by rw [hit]⟩

/-- Exact coalescence lifts for every parameter even when order does not.
The slope condition checks the additional requirement for a reduction. -/
theorem liftMeeting_meets_iff (n m a b q : Nat) :
    citer a ((liftMeeting n m a b).large.eval q) =
        citer b ((liftMeeting n m a b).small.eval q) ↔ citer a n = citer b m := by
  have left := replay_sound (replay_clockWord_scaled a n (6^countOdd b m)) q
  have right := replay_sound (replay_clockWord_scaled b m (6^countOdd a n)) q
  simp only [clockWord_length] at left right
  change citer a ((liftMeeting n m a b).large.eval q) = _ at left
  change citer b ((liftMeeting n m a b).small.eval q) = _ at right
  rw [left, right]
  simp only [Form.eval]
  rw [show 2*6^countOdd a n*6^countOdd b m = 2*6^countOdd b m*6^countOdd a n by ring]
  omega

/-- The two input slopes are in the required order precisely when the
left prefix's gain is at most the right prefix's gain (cross-multiplied). -/
theorem liftMeeting_slope_iff (n m a b : Nat) :
    (liftMeeting n m a b).small.slope ≤ (liftMeeting n m a b).large.slope ↔
      3^countOdd a n * 2^countEven b m ≤ 3^countOdd b m * 2^countEven a n := by
  let u := countOdd a n
  let v := countOdd b m
  let e := countEven a n
  let d := countEven b m
  have sa : a = e + u := (count_add n a).symm
  have sb : b = d + v := (count_add m b).symm
  change 2^(b+1)*6^u ≤ 2^(a+1)*6^v ↔ 3^u*2^d ≤ 3^v*2^e
  let M : Nat := 2^(1+u+v)
  have Mp : 0 < M := Nat.pow_pos (by decide)
  have left : (2 : Nat)^(b+1)*6^u = M*(3^u*2^d) := by
    rw [sb, show (6 : Nat) = 2 * 3 by decide, mul_pow]
    dsimp [M]
    simp only [pow_add]
    ring
  have right : (2 : Nat)^(a+1)*6^v = M*(3^v*2^e) := by
    rw [sa, show (6 : Nat) = 2 * 3 by decide, mul_pow]
    dsimp [M]
    simp only [pow_add]
    ring
  rw [left, right]
  exact ⟨fun h => Nat.le_of_mul_le_mul_left h Mp, Nat.mul_le_mul_left M⟩

/-- Delaying the right clock by two visits to the trivial cycle preserves
the meeting at 4 but changes the directional lift: the later right slope
is larger, and already parameter one reverses the seed order. -/
theorem liftMeeting_clock_order_fixture :
    (liftMeeting 5 3 3 5).check = true ∧
    (liftMeeting 5 3 3 11).check = false ∧
    citer 3 5 = citer 11 3 ∧
    (liftMeeting 5 3 3 11).large.eval 1 < (liftMeeting 5 3 3 11).small.eval 1 := by decide

/-- Public bridge from one directed unequal-clock witness to a certificate:
the only numerical compatibility condition beyond that witness is the
cross-multiplied gain comparison. -/
theorem liftMeeting_check_of_gain {n m a b : Nat}
    (pos : 0 < m) (small : m < n) (clocks : a ≠ b) (hit : citer a n = citer b m)
    (gain : 3^countOdd a n * 2^countEven b m ≤ 3^countOdd b m * 2^countEven a n) :
    (liftMeeting n m a b).check = true :=
  (liftMeeting_check_iff n m a b).mpr
    ⟨pos, small, clocks, (liftMeeting_slope_iff n m a b).mpr gain, hit⟩

/-- Any certified lift with a positive smaller-side stride implies that the
canonical lift from the same concrete meeting and clocks is certified.
Thus changing strides cannot rescue failure of the gain-order test. -/
theorem liftMeeting_complete_of_positive_stride {c : Certificate}
    (h : c.check = true) (stride : 0 < c.small.slope) :
    (liftMeeting c.large.offset c.small.offset c.left.length c.right.length).check = true := by
  let n := c.large.offset
  let m := c.small.offset
  let a := c.left.length
  let b := c.right.length
  have base : 0 < m ∧ m < n ∧ a ≠ b ∧ citer a n = citer b m := by
    simpa [Form.eval, n, m, a, b] using c.sound h 0
  obtain ⟨pos, smaller, clocks, hit⟩ := base
  apply (liftMeeting_check_iff n m a b).mpr
  refine ⟨pos, smaller, clocks, ?_, hit⟩
  have order : c.small.slope ≤ c.large.slope := by
    have hc := h
    unfold Certificate.check at hc
    simp only [Bool.and_eq_true] at hc
    exact (of_decide_eq_true hc.1).2.2.1
  have translated := (c.sound h (2^(a+b+1))).2.2.2
  change citer a (c.large.eval (2^(a+b+1))) = citer b (c.small.eval (2^(a+b+1))) at translated
  have lform : c.large.eval (2^(a+b+1)) =
      (Form.mk (2^(a+1)*(2^b*c.large.slope)) n).eval 1 := by
    unfold Form.eval n
    rw [show a+b+1 = (a+1)+b by omega, pow_add]
    ring
  have rform : c.small.eval (2^(a+b+1)) =
      (Form.mk (2^(b+1)*(2^a*c.small.slope)) m).eval 1 := by
    unfold Form.eval m
    rw [show a+b+1 = (b+1)+a by omega, pow_add]
    ring
  have left := replay_sound (replay_clockWord_scaled a n (2^b*c.large.slope)) 1
  have right := replay_sound (replay_clockWord_scaled b m (2^a*c.small.slope)) 1
  simp only [clockWord_length] at left right
  rw [lform, rform, left, right] at translated
  simp only [Form.eval, mul_one] at translated
  rw [hit] at translated
  have slopes : (2^(b+1)*6^countOdd a n)*c.large.slope =
      (2^(a+1)*6^countOdd b m)*c.small.slope := by
    have l : (2^(b+1)*6^countOdd a n)*c.large.slope =
        2*6^countOdd a n*(2^b*c.large.slope) := by rw [pow_succ (2 : Nat) b]; ring
    have r : (2^(a+1)*6^countOdd b m)*c.small.slope =
        2*6^countOdd b m*(2^a*c.small.slope) := by rw [pow_succ (2 : Nat) a]; ring
    rw [l, r]
    omega
  have hle := Nat.mul_le_mul_left (2^(b+1)*6^countOdd a n) order
  rw [slopes] at hle
  exact Nat.le_of_mul_le_mul_right hle stride

/-- Existence at fixed offsets and clocks reduces to this one
canonical check. Zero-slope constant records are deliberately excluded. -/
theorem liftMeeting_check_iff_exists_positive_lift (n m a b : Nat) :
    (liftMeeting n m a b).check = true ↔
      ∃ c : Certificate, c.check = true ∧ 0 < c.small.slope ∧
        c.large.offset = n ∧ c.small.offset = m ∧ c.left.length = a ∧ c.right.length = b := by
  constructor
  · intro h
    refine ⟨liftMeeting n m a b, h, ?_, rfl, rfl, clockWord_length a n, clockWord_length b m⟩
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  · rintro ⟨c, checked, stride, hn, hm, ha, hb⟩
    simpa only [hn, hm, ha, hb] using liftMeeting_complete_of_positive_stride checked stride

/-- This genuine meeting cannot be rescued by any other positive strides
with the same seed offsets and clocks. -/
theorem no_positive_lift_for_late_fixture :
    ¬ ∃ c : Certificate, c.check = true ∧ 0 < c.small.slope ∧
      c.large.offset = 5 ∧ c.small.offset = 3 ∧ c.left.length = 3 ∧ c.right.length = 11 := by
  intro witness
  have invalid := liftMeeting_clock_order_fixture.2.1
  have valid := (liftMeeting_check_iff_exists_positive_lift 5 3 3 11).mpr witness
  rw [invalid] at valid
  nomatch valid

private theorem clockCounts_append (a b x : Nat) :
    countOdd (a+b) x = countOdd a x + countOdd b (citer a x) ∧
    countEven (a+b) x = countEven a x + countEven b (citer a x) := by
  have head (k n : Nat) : citer (k+1) n = citer k (collatz n) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change collatz (citer (k+1) n) = collatz (citer k (collatz n))
      rw [ih]
  induction a generalizing x with
  | zero => simp [countOdd, countEven, citer]
  | succ a ih =>
    obtain ⟨odd, even⟩ := ih (collatz x)
    rw [Nat.succ_add, head]
    constructor
    · rw [countOdd, countOdd, odd, Nat.add_assoc]
    · rw [countEven, countEven, even, Nat.add_assoc]

/-- Simultaneous continuation of a meeting preserves the relative gain:
both prefix gains are multiplied by the gain of the very same suffix. -/
theorem liftMeeting_check_iff_append_common_tail {n m a b : Nat}
    (meet : citer a n = citer b m) (t : Nat) :
    (liftMeeting n m (a+t) (b+t)).check = true ↔
      (liftMeeting n m a b).check = true := by
  have tail (k l x : Nat) : citer (k+l) x = citer l (citer k x) := by
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [Nat.add_succ]
      change collatz (citer (k+l) x) = collatz (citer l (citer k x))
      rw [ih]
  have hnext : citer (a+t) n = citer (b+t) m := by rw [tail, tail, meet]
  have clauses (u v : Nat) (h : citer u n = citer v m) :
      (liftMeeting n m u v).check = true ↔
       0 < m ∧ m < n ∧ u ≠ v ∧
       3^countOdd u n * 2^countEven v m ≤ 3^countOdd v m * 2^countEven u n := by
    rw [liftMeeting_check_iff]
    have gain := liftMeeting_slope_iff n m u v
    change (2^(v+1)*6^countOdd u n ≤ 2^(u+1)*6^countOdd v m ↔ _) at gain
    rw [gain]
    simp only [h, and_true]
  rw [clauses _ _ hnext, clauses _ _ meet]
  have clock : a+t ≠ b+t ↔ a ≠ b := by omega
  rw [clock]
  obtain ⟨lo, le⟩ := clockCounts_append a t n
  obtain ⟨ro, re⟩ := clockCounts_append b t m
  rw [lo, le, ro, re, meet]
  let u := countOdd t (citer b m)
  let v := countEven t (citer b m)
  let g := 3^u * 2^v
  have pos : 0 < g := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have l : 3^(countOdd a n+u)*2^(countEven b m+v) =
      g * (3^countOdd a n*2^countEven b m) := by
    dsimp [g]
    rw [pow_add, pow_add]
    ac_rfl
  have r : 3^(countOdd b m+u)*2^(countEven a n+v) =
      g * (3^countOdd b m*2^countEven a n) := by
    dsimp [g]
    rw [pow_add, pow_add]
    ac_rfl
  change (0 < m ∧ m < n ∧ a ≠ b ∧
      3^(countOdd a n+u)*2^(countEven b m+v) ≤ 3^(countOdd b m+u)*2^(countEven a n+v)) ↔ _
  rw [l, r]
  exact and_congr_right (fun _ => and_congr_right (fun _ => and_congr_right (fun _ =>
    ⟨fun h => Nat.le_of_mul_le_mul_left h pos, Nat.mul_le_mul_left g⟩)))

/-- For fixed relative clocks, there is a least point of coalescence
on that diagonal if there is a meeting at all. Testing the canonical
certificate there is equivalent to testing it at the supplied clocks. -/
theorem first_diagonal_meeting_check {n m a b : Nat}
    (hit : citer a n = citer b m) :
    ∃ i j t, a = i+t ∧ b = j+t ∧
      citer i n = citer j m ∧
      (∀ u < min i j, citer (i-min i j+u) n ≠ citer (j-min i j+u) m) ∧
      (liftMeeting n m a b).check = (liftMeeting n m i j).check := by
  classical
  let d := min a b
  let A := a - d
  let B := b - d
  have ha : A+d=a := by dsimp [A,d]; have := min_le_left a b; omega
  have hb : B+d=b := by dsimp [B,d]; have := min_le_right a b; omega
  have existsHit : ∃ s, citer (A+s) n = citer (B+s) m := ⟨d, by rw [ha,hb]; exact hit⟩
  let u := Nat.find existsHit
  have found : citer (A+u) n = citer (B+u) m := Nat.find_spec existsHit
  have ud : u ≤ d := Nat.find_min' existsHit (by rw [ha,hb]; exact hit)
  let i := A+u
  let j := B+u
  let t := d-u
  have ea : a = i+t := by dsimp [i,t]; omega
  have eb : b = j+t := by dsimp [j,t]; omega
  have minEq : min i j = u := by
    have az : A=0 ∨ B=0 := by
      by_cases h : a ≤ b
      · left; simp [A, d, min_eq_left h]
      · right; simp [B, d, min_eq_right (by omega : b ≤ a)]
    rcases az with h | h
    · dsimp [i,j]; rw [h, Nat.zero_add, min_eq_left (by omega)]
    · dsimp [i,j]; rw [h, Nat.zero_add, min_eq_right (by omega)]
  refine ⟨i,j,t,ea,eb,found,?_,?_⟩
  · intro k lk
    rw [minEq] at lk ⊢
    have eqi : i-u=A := by dsimp [i]; omega
    have eqj : j-u=B := by dsimp [j]; omega
    rw [eqi,eqj]
    intro earlier
    have low : u ≤ k := Nat.find_min' existsHit earlier
    omega
  · have iff := liftMeeting_check_iff_append_common_tail found t
    change (liftMeeting n m (i+t) (j+t)).check = true ↔ (liftMeeting n m i j).check = true at iff
    rw [← ea,← eb] at iff
    exact Bool.eq_iff_iff.mpr iff

/-- Reserve one factor of two per actual halving, plus one for uniform
parity at odd steps. The output stride no longer contains odd-step dyadic factors. -/
theorem replay_clockWord_even_scaled (k n u : Nat) :
    replay ⟨2^(countEven k n+1)*u, n⟩ (clockWord k n) =
      some ⟨2*3^countOdd k n*u, citer k n⟩ := by
  induction k generalizing n u with
  | zero => simp [clockWord, pattern, replay, countEven, countOdd, citer]
  | succ k ih =>
    let L := 2^(countEven k (collatz n)+1)
    have Lform : L = 2*(2^countEven k (collatz n)) := by dsimp [L]; rw [pow_succ']
    by_cases even : n % 2 = 0
    · have coef : 2^(countEven (k+1) n+1)*u = 2*(L*u) := by
        rw [countEven, ite_eq_left even, show 1+countEven k (collatz n)+1 =
          (countEven k (collatz n)+1)+1 by omega, pow_succ']
        dsimp [L]
        ring
      have hstep : Form.step ⟨2^(countEven (k+1) n+1)*u, n⟩ false =
          some ⟨L*u, collatz n⟩ := by
        rw [coef, collatz_even even]
        have mod0 : (2*(L*u))%2 = 0 := by omega
        have half : 2*(L*u)/2 = L*u := by omega
        simp [Form.step, mod0, even, half]
      have w : clockWord (k+1) n = false :: clockWord k (collatz n) := by
        simp [clockWord, pattern, even]
      rw [w, replay, hstep]
      simp only [Option.bind_some, citer_head, countOdd, ite_eq_left even, zero_add]
      exact ih _ _
    · have odd : n%2 = 1 := by omega
      have coef : 2^(countEven (k+1) n+1)*u = L*u := by
        simp only [countEven, ite_eq_right even, zero_add, L]
      have hstep : Form.step ⟨2^(countEven (k+1) n+1)*u, n⟩ true =
          some ⟨L*(3*u), collatz n⟩ := by
        rw [coef, collatz_odd odd]
        have mod0 : (L*u)%2 = 0 := by rw [Lform, Nat.mul_assoc]; omega
        have scale : 3*(L*u) = L*(3*u) := by ring
        simp [Form.step, mod0, odd, scale]
      have w : clockWord (k+1) n = true :: clockWord k (collatz n) := by
        simp [clockWord, pattern, even]
      rw [w, replay, hstep]
      simp only [Option.bind_some, citer_head, countOdd, ite_eq_right even]
      have ihLift := ih (collatz n) (3*u)
      change replay ⟨L*(3*u), collatz n⟩ (clockWord k (collatz n)) = _ at ihLift
      rw [ihLift, pow_add, pow_one]
      congr 2
      ring

/-- A smaller choice of balanced dyadic strides: ignore odd steps when
allocating the factors of two needed to keep parity uniform. -/
def liftMeetingHalvings (n m a b : Nat) : Certificate :=
  ⟨⟨2^(countEven a n+1)*3^countOdd b m, n⟩,
    ⟨2^(countEven b m+1)*3^countOdd a n, m⟩, clockWord a n, clockWord b m⟩

theorem liftMeetingHalvings_check_iff (n m a b : Nat) :
    (liftMeetingHalvings n m a b).check = true ↔ (liftMeeting n m a b).check = true := by
  rw [liftMeeting_check_iff]
  have h := liftMeeting_slope_iff n m a b
  change (2^(b+1)*6^countOdd a n ≤ 2^(a+1)*6^countOdd b m ↔ _) at h
  rw [h]
  have swap : 2*3^countOdd a n*3^countOdd b m = 2*3^countOdd b m*3^countOdd a n := by ring
  have gain :
      (2 : Nat)^(countEven b m+1)*3^countOdd a n ≤ 2^(countEven a n+1)*3^countOdd b m ↔
        3^countOdd a n * 2^countEven b m ≤ 3^countOdd b m * 2^countEven a n := by
    rw [pow_succ', pow_succ']
    have lh : (2 * 2^countEven b m)*3^countOdd a n = 2*(3^countOdd a n*2^countEven b m) := by ring
    have rh : (2 * 2^countEven a n)*3^countOdd b m = 2*(3^countOdd b m*2^countEven a n) := by ring
    rw [lh, rh]
    exact ⟨fun p => Nat.le_of_mul_le_mul_left p (by decide), Nat.mul_le_mul_left 2⟩
  unfold Certificate.check liftMeetingHalvings
  simp only [clockWord_length, replay_clockWord_even_scaled, swap, Bool.and_eq_true, decide_eq_true_eq, gain]
  constructor
  · rintro ⟨⟨pos, small, slopes, clocks⟩, hit⟩
    exact ⟨pos, small, clocks, slopes, congrArg Form.offset hit⟩
  · rintro ⟨pos, small, clocks, slopes, hit⟩
    exact ⟨⟨pos, small, slopes, clocks⟩, by rw [hit]⟩

/-- A halving consumes one binary factor, whereas an odd step only tests
for an even slope. The empty word imposes no parity constraint. -/
def dyadicNeed : List Bool → Nat
    | [] => 0
    | false :: w => dyadicNeed w + 1
    | true :: w => max 1 (dyadicNeed w)

theorem replay_clockWord_iff_exact_dyadic (k n s : Nat) :
    (∃ g, replay ⟨s, n⟩ (clockWord k n) = some g) ↔
      2^dyadicNeed (clockWord k n) ∣ s := by
  induction k generalizing n s with
  | zero => simp [clockWord, pattern, replay, dyadicNeed]
  | succ k ih =>
    by_cases h : n % 2 = 0
    · have w : clockWord (k+1) n = false :: clockWord k (collatz n) := by
        simp [clockWord, pattern, h]
      rw [w]
      let d := dyadicNeed (clockWord k (collatz n))
      change (∃ g, replay ⟨s,n⟩ (false :: clockWord k (collatz n)) = some g) ↔ 2^(d+1) ∣ s
      have two : (2 : Nat) ∣ 2^(d+1) := by
        simpa only [pow_one] using Nat.pow_dvd_pow 2 (by omega : 1 ≤ d+1)
      by_cases h2 : s % 2 = 0
      · have one : 2 * (s/2) = s := by omega
        have path : replay ⟨s,n⟩ (false :: clockWord k (collatz n)) =
            replay ⟨s/2,collatz n⟩ (clockWord k (collatz n)) := by
          simp [replay, Form.step, h, h2, collatz_even h]
        rw [path, ih]
        change 2^d ∣ s/2 ↔ 2^(d+1) ∣ s
        rw [pow_succ']
        constructor
        · rintro ⟨q, eq⟩
          refine ⟨q, one.symm.trans ?_⟩
          rw [eq, Nat.mul_assoc]
        · rintro ⟨q, eq⟩
          refine ⟨q, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_⟩
          exact one.trans (eq.trans (Nat.mul_assoc ..))
      · have hn : ¬ 2^(d+1) ∣ s := fun div => h2 (Nat.dvd_iff_mod_eq_zero.mp (two.trans div))
        have sOdd : s % 2 = 1 := by omega
        simp [replay, Form.step, sOdd, hn]
    · have ho : n%2 = 1 := by omega
      have w : clockWord (k+1) n = true :: clockWord k (collatz n) := by
        simp [clockWord, pattern, h]
      rw [w]
      let d := dyadicNeed (clockWord k (collatz n))
      change (∃ g, replay ⟨s,n⟩ (true :: clockWord k (collatz n)) = some g) ↔ 2^(max 1 d) ∣ s
      have two : (2 : Nat) ∣ 2^(max 1 d) := by
        simpa only [pow_one] using Nat.pow_dvd_pow 2 (le_max_left 1 d)
      by_cases h2 : s % 2 = 0
      · have path : replay ⟨s,n⟩ (true :: clockWord k (collatz n)) =
            replay ⟨3*s,collatz n⟩ (clockWord k (collatz n)) := by
          simp [replay, Form.step, h2, ho, collatz_odd ho]
        rw [path, ih]
        change 2^d ∣ 3*s ↔ 2^(max 1 d) ∣ s
        have cop := (show Nat.Coprime 2 3 by decide).pow_left d
        constructor
        · intro div
          have hd := cop.dvd_of_dvd_mul_left div
          by_cases p : 1 ≤ d
          · simpa only [max_eq_right p] using hd
          · simpa only [max_eq_left (by omega : d ≤ 1), pow_one] using Nat.dvd_iff_mod_eq_zero.mpr h2
        · intro div
          have hd := (Nat.pow_dvd_pow 2 (le_max_right 1 d)).trans div
          exact dvd_mul_of_dvd_right hd 3
      · have hn : ¬ 2^(max 1 d) ∣ s := fun div => h2 (Nat.dvd_iff_mod_eq_zero.mp (two.trans div))
        have sOdd : s % 2 = 1 := by omega
        simp [replay, Form.step, sOdd, hn]

/-- Every successful replay preserves the exact rational slope amplification,
with the denominator cleared by the actual total number of halvings. -/
theorem replay_clockWord_exact_output_slope {k n s : Nat} {g : Form}
    (h : replay ⟨s,n⟩ (clockWord k n) = some g) :
    2^countEven k n * g.slope = 3^countOdd k n * s := by
  induction k generalizing n s with
  | zero =>
    have eq : (⟨s,n⟩ : Form) = g := by simpa [clockWord, pattern, replay] using h
    simp [countEven, countOdd, ← eq]
  | succ k ih =>
    have evenSlope : s % 2 = 0 := by
      by_contra! ne
      have odd : s%2 = 1 := by omega
      simp [clockWord, pattern, replay, Form.step, odd] at h
    by_cases even : n%2 = 0
    · have w : clockWord (k+1) n = false :: clockWord k (collatz n) := by
        simp [clockWord, pattern, even]
      rw [w] at h
      have h' : replay ⟨s/2,collatz n⟩ (clockWord k (collatz n)) = some g := by
        simpa [replay, Form.step, even, evenSlope, collatz_even even] using h
      have scale := ih h'
      rw [countEven, countOdd, ite_eq_left even, ite_eq_left even, zero_add, pow_add, pow_one,
        Nat.mul_assoc, scale]
      have twice : 2*(s/2) = s := by omega
      rw [← Nat.mul_left_comm, twice]
    · have odd : n%2 = 1 := by omega
      have w : clockWord (k+1) n = true :: clockWord k (collatz n) := by
        simp [clockWord, pattern, even]
      rw [w] at h
      have h' : replay ⟨3*s,collatz n⟩ (clockWord k (collatz n)) = some g := by
        simpa [replay, Form.step, odd, evenSlope, collatz_odd odd] using h
      rw [countEven, countOdd, ite_eq_right even, ite_eq_right even, zero_add, ih h',
        pow_add, pow_one]
      ac_rfl

def mod48 : Certificate := ⟨⟨48, 3⟩, ⟨18, 1⟩, [true, false, true, false, false], [true]⟩
def mod576 : Certificate := ⟨⟨576, 207⟩, ⟨486, 175⟩, [true, false, true, false, true, false, true, false, false], [true]⟩
def mod64 : Certificate := ⟨⟨64, 15⟩, ⟨54, 13⟩, [true, false, true, false, true, false, true, false, false], [true]⟩
def mod512 : Certificate := ⟨⟨512, 367⟩, ⟨486, 349⟩, [true, false, true, false, true, false, true, false, false, true, false, true, false, false], [true]⟩

/-- Compatibility with all three previously proved affine families, plus a new one. -/
theorem reference_checks :
    mod48.check = true ∧ mod576.check = true ∧ mod64.check = true ∧ mod512.check = true := by
  decide

/-- Reject a parity error, an unrelated endpoint, and non-strict order. -/
theorem rejected_checks :
    ({mod64 with left := false :: mod64.left.tail}).check = false ∧
    ({mod64 with small := ⟨54, 11⟩}).check = false ∧
    ({mod64 with small := mod64.large}).check = false := by
  decide

end AffineMeeting

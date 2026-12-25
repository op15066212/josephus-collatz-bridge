import CollatzIterate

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

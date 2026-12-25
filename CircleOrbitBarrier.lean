import CircleAffineMillion

namespace JosephusCircleRecovery.CircleReduction
open CollatzIterate

/-- A minimal uncovered positive seed forbids the entire lower interval in its
meeting class, not merely in its own forward orbit. -/
def LeastEscape (r : Nat) : Prop :=
  0 < r ∧ ¬ Fits r ∧ ∀ m, 0 < m → m < r → Fits m

theorem leastEscape_exists (h : ¬ ∀ n, 0 < n → Fits n) : ∃ r, LeastEscape r := by
  classical
  have ex : ∃ n, 0 < n ∧ ¬ Fits n := by
    apply Classical.byContradiction
    intro no
    exact h (fun n p => Classical.byContradiction (fun nf => no ⟨n,p,nf⟩))
  have spec := Nat.find_spec ex
  refine ⟨Nat.find ex, spec.1, spec.2, ?_⟩
  intro m pos lt
  apply Classical.byContradiction
  intro no
  exact Nat.find_min ex lt ⟨pos,no⟩

theorem LeastEscape.meeting_floor {r m a b : Nat} (h : LeastEscape r)
    (pos : 0 < m) (meet : citer a r = citer b m) : r ≤ m := by
  by_contra! lt
  exact h.2.1 (fits_of_meeting meet (h.2.2 m pos lt))

theorem LeastEscape.orbit_floor {r : Nat} (h : LeastEscape r) (t : Nat) :
    r ≤ citer t r :=
  h.meeting_floor (CycleMinimal.citer_pos r h.1 t) (b := 0) rfl

theorem LeastEscape.odd {r : Nat} (h : LeastEscape r) : r % 2 = 1 := by
  have lo := h.orbit_floor 1
  change r ≤ collatz r at lo
  by_cases e : r % 2 = 0
  · rw [collatz_even e] at lo
    have := h.1
    omega
  · omega

theorem LeastEscape.million_floor {r : Nat} (h : LeastEscape r) : 1048576 ≤ r := by
  by_contra! low
  exact h.2.1 (fits_below_1048576 h.1 low)

theorem LeastEscape.affine_floor {r : Nat} (h : LeastEscape r)
    {c : AffineMeeting.Certificate} (checked : c.check = true)
    (t q : Nat) (visit : citer t r = c.large.eval q) : r ≤ c.small.eval q := by
  obtain ⟨pos,_,_,meet⟩ := c.sound checked q
  apply h.meeting_floor pos (a := c.left.length+t) (b := c.right.length)
  rw [CollatzBridgeSuff.cadd, visit]
  exact meet

/-- This is a test of the height of a visit, not an exclusion of the
residue class at arbitrary height. -/
theorem LeastEscape.middle_visit {r : Nat} (h : LeastEscape r) (t : Nat) :
    let x := citer t r
    (x % 512 = 287 → 512*r ≤ 486*x + 294) ∧
    (x % 512 = 411 → 512*r + 96 ≤ 288*x) ∧
    (x % 512 = 487 → 512*r ≤ 432*x + 48) := by
  let x := citer t r
  have rep := Nat.mod_add_div x 512
  change (x % 512 = 287 → 512*r ≤ 486*x + 294) ∧ (x % 512 = 411 → 512*r + 96 ≤ 288*x) ∧ (x % 512 = 487 → 512*r ≤ 432*x + 48)
  refine ⟨?_,?_,?_⟩
  · intro hr
    have a := h.affine_floor (c := middle287) middle_all_checked.1 t (x/512) (by
      change x = 512*(x/512)+287
      omega)
    change r ≤ 486*(x/512)+273 at a
    omega
  · intro hr
    have a := h.affine_floor (c := middle411) middle_all_checked.2.1 t (x/512) (by
      change x = 512*(x/512)+411
      omega)
    change r ≤ 288*(x/512)+231 at a
    omega
  · intro hr
    have a := h.affine_floor (c := middle487) middle_all_checked.2.2 t (x/512) (by
      change x = 512*(x/512)+487
      omega)
    change r ≤ 432*(x/512)+411 at a
    omega

/-- A finite list of affine certificates cannot cover every odd seed from
any bounded base, even when the chain checker has unrestricted depth.
The obstruction avoids the first reduction, not just chains of bounded depth. -/
theorem affineChain_fixed_catalogue_fails (certs : List AffineMeeting.Certificate)
    (floor bound : Nat) :
    ∃ n > bound, n % 2 = 1 ∧ ∀ fuel, affineChainCheck certs floor fuel n = false := by
  have clocks : ∃ A B : Nat, ∀ c ∈ certs, c.left.length ≤ A ∧ c.right.length ≤ B := by
    induction certs with
    | nil => exact ⟨0, 0, by simp⟩
    | cons c cs ih =>
      obtain ⟨A, B, h⟩ := ih
      refine ⟨max c.left.length A, max c.right.length B, ?_⟩
      intro d hd
      rcases List.mem_cons.mp hd with e | mem
      · subst d
        exact ⟨le_max_left _ _, le_max_left _ _⟩
      · exact ⟨(h d mem).1.trans (le_max_right _ _), (h d mem).2.trans (le_max_right _ _)⟩
  obtain ⟨A, B, clock⟩ := clocks
  let M := 2 ^ ((A + 1) / 2 + 1) * 3 ^ ((B + 1) / 2)
  obtain ⟨r, _, avoid⟩ := ShortcutClockBarrier.standard_clock_barrier_progression A B
  let q := max floor bound + 1
  let n := r + M * q
  have mp : 0 < M := by dsimp [M]; positivity
  have large : max floor bound < n := by
    have step : q ≤ M * q := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right q (show 1 ≤ M by omega)
    dsimp only [n] at *
    dsimp only [q] at *
    omega
  have excl := avoid q
  change n % 2 = 1 ∧ ∀ a ≤ A, ∀ b ≤ B, ∀ m < n, citer a n ≠ citer b m at excl
  refine ⟨n, (le_max_right _ _).trans_lt large, excl.1, ?_⟩
  intro fuel
  cases pass : affineChainCheck certs floor fuel n with
  | false => rfl
  | true =>
    exfalso
    have chain := (affineChainCheck_iff certs floor fuel n).mp pass
    cases chain with
    | base _ small => exact (not_lt_of_ge ((le_max_left floor bound).trans large.le)) small
    | @link k n m c mem edge more =>
      simp only [affineChild] at edge
      split at edge
      · rename_i good
        obtain ⟨_, lt, _, meet⟩ := c.sound good.1 ((n - c.large.offset) / c.large.slope)
        rw [good.2.2] at lt meet
        exact excl.2 _ (clock c mem).1 _ (clock c mem).2 _ lt meet
      · contradiction

end JosephusCircleRecovery.CircleReduction

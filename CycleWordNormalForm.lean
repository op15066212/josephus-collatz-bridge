import ChainReadingWords
import Mathlib.Data.List.Lex
import Mathlib.Data.List.Rotate

/-! Verified normal-form selection for finite even-return label words.
The arithmetic acceptance rule is the existing exact positive-integer replay
checker. Choosing a representative does not bound the remaining word lengths. -/
namespace ChainReading.CycleWordNormalForm

def IsRootLength (w : List Nat) (k : Nat) : Prop :=
  0 < k ∧ oddWordPower (w.take k) (w.length / k) = w

instance (w : List Nat) (k : Nat) : Decidable (IsRootLength w k) :=
  inferInstanceAs (Decidable (_ ∧ _ = w))

private def scanRoot (w : List Nat) (start : Nat) : Nat → Option Nat
  | 0 => none
  | fuel + 1 => if IsRootLength w start then some start else scanRoot w (start + 1) fuel

private theorem scanRoot_spec (w : List Nat) (start fuel : Nat) :
    match scanRoot w start fuel with
    | none => ∀ k, start ≤ k → k < start + fuel → ¬ IsRootLength w k
    | some j => (start ≤ j ∧ j < start + fuel ∧ IsRootLength w j) ∧
        ∀ k, start ≤ k → k < j → ¬ IsRootLength w k := by
  induction fuel generalizing start with
  | zero =>
    simp only [scanRoot, Nat.add_zero]
    omega
  | succ fuel ih =>
    by_cases yes : IsRootLength w start
    · simp only [scanRoot, ite_eq_left yes]
      exact ⟨⟨le_rfl, by omega, yes⟩, fun k hk hj => by omega⟩
    · simp only [scanRoot, ite_eq_right yes]
      have noStart : ¬ IsRootLength w start := yes
      have prev := ih (start + 1)
      cases h : scanRoot w (start + 1) fuel with
      | none =>
        simp only [h] at prev ⊢
        intro k low high
        by_cases eq : k = start
        · simpa only [eq] using yes
        · exact prev k (by omega) (by omega)
      | some j =>
        simp only [h] at prev ⊢
        rcases prev with ⟨⟨lo, hi, yes⟩, noSmall⟩
        refine ⟨⟨by omega, by omega, yes⟩, ?_⟩
        intro k low high
        by_cases eq : k = start
        · simpa only [eq] using noStart
        · exact noSmall k (by omega) high

def rootLength (w : List Nat) : Nat := (scanRoot w 1 w.length).getD 0

def root (w : List Nat) : List Nat := w.take (rootLength w)

theorem rootLength_spec {w : List Nat} (nonempty : w ≠ []) :
    0 < rootLength w ∧ rootLength w ≤ w.length ∧ IsRootLength w (rootLength w) ∧
      ∀ k, 0 < k → k < rootLength w → ¬ IsRootLength w k := by
  have len : 0 < w.length := List.length_pos_iff.mpr nonempty
  have full : IsRootLength w w.length := by
    refine ⟨len, ?_⟩
    simp [oddWordPower, Nat.div_self len]
  have spec := scanRoot_spec w 1 w.length
  unfold rootLength
  cases choice : scanRoot w 1 w.length with
  | none =>
    simp only [choice] at spec
    exact False.elim (spec w.length (by omega) (by omega) full)
  | some j =>
    simp only [choice] at spec
    obtain ⟨⟨lo, hi, valid⟩, least⟩ := spec
    change 0 < j ∧ j ≤ w.length ∧ IsRootLength w j ∧
      ∀ k, 0 < k → k < j → ¬ IsRootLength w k
    exact ⟨by omega, by omega, valid, fun k hk hj => least k (by omega) hj⟩

private theorem length_power (v : List Nat) (t : Nat) :
    (oddWordPower v t).length = v.length * t := by
  induction t with
  | zero => simp [oddWordPower]
  | succ n ih => simp [oddWordPower, ih, Nat.mul_succ, Nat.add_comm]

theorem root_shortest {w : List Nat} (ne : w ≠ [])
    {v : List Nat} {t : Nat} (factor : oddWordPower v (t + 1) = w) :
    (root w).length ≤ v.length := by
  have sp := rootLength_spec ne
  have neV : v ≠ [] := by
    intro h
    subst v
    have ln := length_power ([] : List Nat) (t + 1)
    rw [factor] at ln
    exact ne (List.length_eq_zero_iff.mp (by simpa using ln))
  have posV : 0 < v.length := List.length_pos_iff.mpr neV
  have len := length_power v (t + 1)
  rw [factor] at len
  have take : w.take v.length = v := by
    rw [← factor, oddWordPower]
    simp
  have times : w.length / v.length = t + 1 := by
    rw [len, Nat.mul_div_cancel_left _ posV]
  have valid : IsRootLength w v.length := ⟨posV, by rwa [take, times]⟩
  have least : rootLength w ≤ v.length := by
    by_contra! h
    exact sp.2.2.2 _ posV h valid
  simpa [root, List.length_take, Nat.min_eq_left sp.2.1] using least

private abbrev LexLT := List.Lex (fun a b : Nat => a < b)

private def lexMin (best : List Nat) : List (List Nat) → List Nat
  | [] => best
  | next :: more => lexMin (if LexLT next best then next else best) more

private theorem lex_le_total (a b : List Nat) : ¬ LexLT a b → a = b ∨ LexLT b a := by
  intro h
  by_cases h' : LexLT b a
  · exact Or.inr h'
  · exact Or.inl (Std.Trichotomous.trichotomous a b h h')

private theorem lex_lt_trans {a b c : List Nat} (h : LexLT a b) (g : LexLT b c) :
    LexLT a c := by
  induction h generalizing c with
  | nil => cases g <;> exact List.Lex.nil
  | rel h =>
    cases g with
    | rel g => exact List.Lex.rel (Nat.lt_trans h g)
    | cons _ => exact List.Lex.rel h
  | cons h ih =>
    cases g with
    | rel g => exact List.Lex.rel g
    | cons g => exact List.Lex.cons (ih g)
private theorem lex_le_trans {a b c : List Nat} :
    (a = b ∨ LexLT a b) → (b = c ∨ LexLT b c) → a = c ∨ LexLT a c := by
  rintro (rfl | h) (rfl | h')
  · exact Or.inl rfl
  · exact Or.inr h'
  · exact Or.inr h
  · exact Or.inr (lex_lt_trans h h')

private theorem lexMin_spec (best : List Nat) (others : List (List Nat)) :
    lexMin best others ∈ best :: others ∧
      ∀ v ∈ best :: others, lexMin best others = v ∨ LexLT (lexMin best others) v := by
  induction others generalizing best with
  | nil => simp [lexMin]
  | cons next more ih =>
    by_cases h : LexLT next best
    · simp only [lexMin, h, ite_true]
      obtain ⟨member, le⟩ := ih next
      refine ⟨List.mem_cons_of_mem _ member, ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with eq | tail
      · subst v
        exact lex_le_trans (le next List.mem_cons_self) (Or.inr h)
      · exact le v tail
    · simp only [lexMin, h, ite_false]
      obtain ⟨member, le⟩ := ih best
      refine ⟨?_, ?_⟩
      · rcases List.mem_cons.mp member with eq | tail
        · exact List.mem_cons.mpr (Or.inl eq)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ tail)
      · intro v hv
        rcases List.mem_cons.mp hv with eq | tail
        · subst v
          exact le best List.mem_cons_self
        · rcases List.mem_cons.mp tail with eq | rest
          · subst v
            exact lex_le_trans (le best List.mem_cons_self)
              ((lex_le_total next best h).imp Eq.symm id)
          · exact le v (List.mem_cons_of_mem _ rest)

def leastRotation (w : List Nat) : List Nat :=
  lexMin w ((List.range w.length).map w.rotate)

theorem leastRotation_spec (w : List Nat) :
    (∃ i, leastRotation w = w.rotate i) ∧
      ∀ i, leastRotation w = w.rotate i ∨ LexLT (leastRotation w) (w.rotate i) := by
  obtain ⟨mem, least⟩ := lexMin_spec w ((List.range w.length).map w.rotate)
  constructor
  · rcases List.mem_cons.mp mem with eq | tail
    · exact ⟨0, by simpa [leastRotation] using eq⟩
    · obtain ⟨i, _, hi⟩ := List.mem_map.mp tail
      exact ⟨i, hi.symm⟩
  · intro i
    by_cases h : w = []
    · subst w
      simp [leastRotation, lexMin]
    · have pos : 0 < w.length := List.length_pos_iff.mpr h
      rw [← List.rotate_mod]
      exact least _ (List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨i % w.length, List.mem_range.mpr (Nat.mod_lt _ pos), rfl⟩))

def normalize (w : List Nat) : List Nat := leastRotation (root w)

/-- Reduction to the least rotation of the shortest root preserves existence
of an exact positive-integer cycle, with no restriction on word length. -/
theorem cycle_iff_normalize (w : List Nat) :
    (∃ x, oddWordCycleStart w = some x) ↔
      ∃ y, oddWordCycleStart (normalize w) = some y := by
  by_cases h : w = []
  · subst w
    simp [normalize, root, leastRotation, lexMin]
  · have sp := rootLength_spec h
    have pos : 0 < w.length := List.length_pos_iff.mpr h
    have times : 0 < w.length / rootLength w := Nat.div_pos sp.2.1 sp.1
    have factor : oddWordPower (root w) (w.length / rootLength w) = w := sp.2.2.1.2
    obtain ⟨i, hi⟩ := (leastRotation_spec (root w)).1
    have rot : normalize w = (root w).rotate (i % (root w).length) :=
      hi.trans (List.rotate_mod _ _).symm
    have cut : i % (root w).length ≤ (root w).length :=
      le_of_lt (Nat.mod_lt _ (by
        simp [root, List.length_take, Nat.min_eq_left sp.2.1, sp.1]))
    let left := (root w).take (i % (root w).length)
    let right := (root w).drop (i % (root w).length)
    have original : left ++ right = root w := List.take_append_drop _ _
    rw [List.rotate_eq_drop_append_take cut] at rot
    exact (oddWordCycleStart_normalForm_iff right left w _
      (by rw [original, Nat.sub_add_cancel (by omega : 1 ≤ w.length / rootLength w)]; exact factor.symm)).trans
      (by rw [rot])

private theorem mem_power_iff (v : List Nat) (k n : Nat) :
    k ∈ oddWordPower v (n + 1) ↔ k ∈ v := by
  induction n with
  | zero => simp [oddWordPower]
  | succ n ih => rw [oddWordPower, List.mem_append, ih, or_self]

/-- Normalization preserves which labels appear, in particular whether the
word contains any label other than the trivial-cycle label 1. -/
theorem mem_normalize_iff (w : List Nat) (k : Nat) : k ∈ normalize w ↔ k ∈ w := by
  by_cases h : w = []
  · subst w
    simp [normalize, root, leastRotation, lexMin]
  · have sp := rootLength_spec h
    have times : 0 < w.length / rootLength w := Nat.div_pos sp.2.1 sp.1
    have factor : oddWordPower (root w) (w.length / rootLength w) = w := sp.2.2.1.2
    obtain ⟨i, hi⟩ := (leastRotation_spec (root w)).1
    change normalize w = (root w).rotate i at hi
    have hp := mem_power_iff (root w) k (w.length / rootLength w - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ w.length / rootLength w), factor] at hp
    exact (by rw [hi, List.mem_rotate]; exact hp.symm)

theorem fixtures :
    normalize [] = [] ∧
    normalize [3, 2, 3, 2] = [2, 3] ∧
    normalize [1, 1, 1] = [1] ∧
    normalize [0, 1, 0, 2] = [0, 1, 0, 2] ∧
    oddWordCycleStart (normalize [1, 1, 1]) = some 2 ∧
    oddWordCycleStart (normalize [1, 2, 1, 1, 1, 1, 1]) = none := by
  decide

end ChainReading.CycleWordNormalForm

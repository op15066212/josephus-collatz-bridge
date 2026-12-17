import DeadlineSearch

namespace DeadlineSearch

/-- 两个永远通过的起点：第一个超期者存在，但后者永远无法排除。 -/
def persistent : Test where
  pass := fun _ x => x = 1 ∨ x = 2
  shorter := by
    intro d e x _ h
    exact h
  witness := by
    intro d
    exact ⟨1, by simp⟩

theorem persistent_minimum (d : Nat) : M persistent d = 1 := by
  apply Nat.le_antisymm
  · exact (spec persistent d).2 1 ⟨by omega, Or.inl rfl⟩
  · exact (spec persistent d).1.1

theorem persistent_over_iff (f : Nat → Nat) (x : Nat) :
    Over persistent f x ↔ x = 1 ∨ x = 2 := by
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    exact ⟨by omega, h⟩

theorem persistent_no_unique_over (f : Nat → Nat) :
    Over persistent f 1 ∧ Over persistent f 2 ∧ 1 ≠ 2 := by
  exact ⟨(persistent_over_iff f 1).2 (Or.inl rfl),
    (persistent_over_iff f 2).2 (Or.inr rfl), by omega⟩

theorem persistent_record_iff (x : Nat) :
    RecordAt persistent x ↔ x = 1 := by
  constructor
  · rintro ⟨d, h⟩
    rw [persistent_minimum] at h
    exact h.symm
  · rintro rfl
    exact ⟨0, persistent_minimum 0⟩

/-- 只问前两项有没有超期者，保留第二项就够了，但唯一纪录是第一项。 -/
theorem fixed_bound_not_first :
    Covers persistent (fun x => x = 2) 2 ∧ RecordAt persistent 1 ∧ (1 : Nat) ≠ 2 := by
  refine ⟨?_, (persistent_record_iff 1).2 rfl, by omega⟩
  intro f _ _
  exact ⟨2, Nat.le_refl 2, rfl, (persistent_no_unique_over f).2.1⟩

end DeadlineSearch

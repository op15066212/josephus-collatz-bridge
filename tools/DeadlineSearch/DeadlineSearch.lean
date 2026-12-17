import Init

/-! 只用自然数的良序性和前缀性质。起点从 1 开始，期限可以为 0。 -/
namespace DeadlineSearch

/-- 通过较长期限就通过较短期限。每个期限至少有一个正起点通过。 -/
structure Test where
  pass : Nat → Nat → Prop
  shorter : ∀ {d e x}, d ≤ e → pass e x → pass d x
  witness : ∀ d, ∃ x, 0 < x ∧ pass d x

def Increasing (f : Nat → Nat) : Prop := ∀ ⦃x y⦄, 0 < x → x ≤ y → f x ≤ f y

def Over (p : Test) (f : Nat → Nat) (x : Nat) : Prop := 0 < x ∧ p.pass (f x) x

/-- 对一个已知非空的集合取最小元，无需可判定性。 -/
theorem least {Q : Nat → Prop} {n : Nat} (h : Q n) :
    ∃ x, Q x ∧ ∀ y, Q y → x ≤ y := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    exact Classical.byCases (p := ∃ y, y < n ∧ Q y)
      (fun e => e.elim fun y hy => ih y hy.1 hy.2)
      (fun e => ⟨n, h, fun y hy => Nat.le_of_not_lt fun lt => e ⟨y, lt, hy⟩⟩)

/-- M d 是通过 d 步检查的最小正起点。 -/
noncomputable def M (p : Test) (d : Nat) : Nat :=
  Classical.choose (least (Q := fun x => 0 < x ∧ p.pass d x) (Classical.choose_spec (p.witness d)))

theorem spec (p : Test) (d : Nat) :
    (0 < M p d ∧ p.pass d (M p d)) ∧ ∀ y, 0 < y ∧ p.pass d y → M p d ≤ y := by
  exact Classical.choose_spec (least (Q := fun x => 0 < x ∧ p.pass d x) (Classical.choose_spec (p.witness d)))

variable {p : Test} {f : Nat → Nat}

/-- 首个超期者是不动点。 -/
theorem first_fixed (hf : Increasing f) {x : Nat} (h : Over p f x)
    (prior : ∀ y, y < x → ¬ Over p f y) : M p (f x) = x := by
  have sm := spec p (f x)
  exact Nat.le_antisymm (sm.2 x h) (Nat.le_of_not_lt fun lt => prior _ lt ⟨sm.1.1, p.shorter (hf sm.1.1 (Nat.le_of_lt lt)) sm.1.2⟩)

/-- 上界 B 包含在查询范围内。 -/
theorem bounded_fixed (hf : Increasing f) (B : Nat) :
    (∃ x, x ≤ B ∧ Over p f x) ↔ (∃ x, x ≤ B ∧ M p (f x) = x) := by
  constructor
  · rintro ⟨x, hb, hx⟩
    obtain ⟨y, hy, lo⟩ := least (Q := Over p f) hx
    exact ⟨y, Nat.le_trans (lo x hx) hb, first_fixed hf hy (fun z hz ho => Nat.not_lt_of_ge (lo z ho) hz)⟩
  · rintro ⟨x, hb, e⟩
    have sm := (spec p (f x)).1
    rw [e] at sm
    exact ⟨x, hb, sm⟩

/-- 跳查不会后退，也不会漏过更小的超期者。 -/
theorem jump (hf : Increasing f) {x : Nat} (hx : 0 < x)
    (prior : ∀ y, y < x → ¬ Over p f y) :
    x ≤ M p (f x) ∧ ∀ y, y < M p (f x) → ¬ Over p f y := by
  have s := spec p (f x)
  constructor
  · exact Nat.le_of_not_lt fun lt => prior _ lt ⟨s.1.1, p.shorter (hf s.1.1 (Nat.le_of_lt lt)) s.1.2⟩
  · intro y hy oy
    have xy : x ≤ y := Nat.le_of_not_lt fun h => prior y h oy
    exact Nat.not_lt_of_ge (s.2 y ⟨oy.1, p.shorter (hf hx xy) oy.2⟩) hy

/-- 包含零期限的判据。 -/
theorem all_deadlines (hf : Increasing f) :
    (∀ x, ¬ Over p f x) ↔ (∀ d, d < f (M p d)) := by
  constructor
  · intro no d
    have s := (spec p d).1
    exact Nat.lt_of_not_ge fun le => no _ ⟨s.1, p.shorter le s.2⟩
  · intro hd x ox
    have s := spec p (f x)
    exact Nat.not_lt_of_ge (hf s.1.1 (s.2 x ox)) (hd (f x))

/-- 只考察正期限时，要求第一个起点的期限为正。 -/
theorem positive_deadlines (hf : Increasing f) (h1 : 0 < f 1) :
    (∀ x, ¬ Over p f x) ↔ (∀ d, 0 < d → d < f (M p d)) := by
  rw [all_deadlines hf]
  constructor
  · exact fun h d _ => h d
  · intro h d
    cases d with
    | zero => exact Nat.lt_of_lt_of_le h1 (hf (by omega) (spec p 0).1.1)
    | succ d => exact h _ (by omega)

/-- 刷新纪录：存在一个期限，此起点通过，而更早的正起点都不通过。 -/
def RecordAt (p : Test) (x : Nat) : Prop := ∃ d, M p d = x

/-- 只检查刷新纪录的正起点就够了。不要求期限有统一上界。 -/
theorem records_iff (hf : Increasing f) (B : Nat) :
    (∃ x, x ≤ B ∧ Over p f x) ↔
    (∃ x, x ≤ B ∧ RecordAt p x ∧ Over p f x) := by
  constructor
  · intro h
    obtain ⟨x, hb, e⟩ := (bounded_fixed hf B).mp h
    have s := (spec p (f x)).1
    rw [e] at s
    exact ⟨x, hb, ⟨f x, e⟩, s⟩
  · rintro ⟨x, hb, _, hx⟩
    exact ⟨x, hb, hx⟩

/-- 不论选哪一个不减期限，表内总能在同一前缀发现超期。 -/
def Covers (p : Test) (keep : Nat → Prop) (B : Nat) : Prop :=
  ∀ f, Increasing f → (∃ x, x ≤ B ∧ Over p f x) →
    ∃ x, x ≤ B ∧ keep x ∧ Over p f x

/-- 同时服务所有前缀时，纪录是按包含关系最小的通用候选集。 -/
theorem covers_prefixes_iff {B : Nat} {keep : Nat → Prop} :
    (∀ b, b ≤ B → Covers p keep b) ↔
    (∀ x, x ≤ B → RecordAt p x → keep x) := by
  constructor
  · intro all x bound recx
    obtain ⟨d, rfl⟩ := recx
    obtain ⟨y, hy, kept, pass⟩ :=
      all _ bound (fun _ => d) (fun _ _ _ _ => Nat.le_refl d) ⟨_, Nat.le_refl _, (spec p d).1⟩
    have eq := Nat.le_antisymm hy ((spec p d).2 _ pass)
    exact eq ▸ kept
  · intro keepAll b hb f hf h
    obtain ⟨x, hx, recx, over⟩ := (records_iff hf b).mp h
    exact ⟨x, hx, keepAll x (Nat.le_trans hx hb) recx, over⟩

/-- 只问固定范围里是否有人超期。若其余起点最终都能被排除，
    两档期限就能让指定纪录成为范围内唯一的超期者。 -/
theorem isolate_record {x B L : Nat} (hx : RecordAt p x) (hb : x ≤ B)
    (late : ∀ y, x < y → y ≤ B → ¬ p.pass L y) :
    ∃ f, Increasing f ∧ x ≤ B ∧ Over p f x ∧ ∀ y, y ≤ B → Over p f y → y = x := by
  obtain ⟨d, eq⟩ := hx
  have s := spec p d
  rw [eq] at s
  let g := fun y : Nat => if y ≤ x then d else max d L
  refine ⟨g, ?_, hb, ?_, ?_⟩
  · intro i j _ ij
    unfold g
    split <;> split <;> omega
  · unfold Over g
    simpa using s.1
  · intro y byB over
    obtain ⟨pos, pass⟩ := over
    unfold g at pass
    split at pass
    · exact Nat.le_antisymm (by omega) (s.2 y ⟨pos, pass⟩)
    · exact False.elim (late y (by omega) byB (p.shorter (Nat.le_max_right d L) pass))

/-- 只有一个查询上界时，若存在统一淘汰期限，也不能再删纪录。 -/
theorem covers_bound_iff {B L : Nat} {keep : Nat → Prop}
    (finite : ∀ y, 0 < y → y ≤ B → ¬ p.pass L y) :
    Covers p keep B ↔ (∀ x, x ≤ B → RecordAt p x → keep x) := by
  constructor
  · intro covers x hx recx
    obtain ⟨f, hf, hxb, overx, unique⟩ :=
      isolate_record recx hx (fun y hy hyB => finite y (by omega) hyB)
    obtain ⟨y, hy, kept, overy⟩ := covers f hf ⟨x, hx, overx⟩
    have eq := unique y hy overy
    exact eq ▸ kept
  · intro keepAll f hf h
    obtain ⟨x, hx, recx, over⟩ := (records_iff hf B).mp h
    exact ⟨x, hx, keepAll x hx recx, over⟩

end DeadlineSearch

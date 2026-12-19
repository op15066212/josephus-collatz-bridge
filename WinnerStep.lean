import OrbitMass

/-! 按单独折半取样：相位漂移的整数证书。见 docs/WinnerWindows.md。 -/
namespace WinnerStep
open OW OrbitMass MixedGap JosephusStep

/-- 首个超过两倍人数的报三阈值。 -/
def cut (x : ℕ) := D 3 (dfind 3 (2*x))

/-- 一次奇轮同时保持两个有序比值。 -/
theorem odd_pair {x : ℕ} (odd : x%2=1) :
    let z := (3*x+1)/2
    x * cut z ≤ z * cut x ∧ (z+1) * cut x ≤ (x+1) * cut z := by
  intro z
  have hz : 2*z = 3*x+1 := by unfold z; omega
  have hx : 0 < x := by omega
  have h : 3*cut x ≤ 2*cut z ∧ 2*cut z ≤ 3*cut x+1 := by
    unfold cut z
    rw [miss_eq hx, miss_eq (by omega), miss_odd odd]
    omega
  have h0 : 2*x < cut x := dfind_spec 3 _ (by decide)
  constructor <;> nlinarith [Nat.mul_le_mul_left x h.2, Nat.mul_le_mul_left (x+1) h.1,
    congrArg (fun t ↦ t * cut x) hz]

/-- 报三获胜是否落在前三分之一决定单独折半时的指标退量。 -/
def retreat (y : ℕ) := if 3 * J 3 y < y then 1 else 2

/-- 最后一次折半前后的阈值夹逼。 -/
theorem last_pair {y : ℕ} (pos : 0 < y) :
    let d := retreat y
    3^d * cut y ≤ 2^d * cut (2*y) ∧
      2^d * cut (2*y) ≤ 3^d * (cut y+1) := by
  intro d
  have e : dfind 3 (2*y) + d = dfind 3 (2*(2*y)) := by
    have h := (half_index y pos).1
    have u := reset_iff_third pos
    unfold reset at u
    unfold d retreat
    simpa only [u] using h
  have v := D_three_recover (dfind 3 (2*y)) d
  rw [e] at v
  have lo := (Nat.le_div_iff_mul_le (by positivity : 0 < 3^d)).mp v.ge
  have hi := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3^d)).mp (Nat.lt_succ_of_le v.le)
  unfold cut
  constructor <;> nlinarith only [lo, hi]

/-- 从 x 连做任意多奇轮至 2y，再单独折半。去对数后即 1 ≤ exp(E) ≤ 1+1/x。 -/
theorem drift {x y a : ℕ} (p : Walk x a 0 (2*y)) (hx : 0 < x) (hy : 0 < y) :
    let d := retreat y
    x * 3^d * cut y ≤ 2*y * 2^d * cut x ∧
    2*y * 2^d * cut x ≤ (x+1) * 3^d * cut y := by
  intro d
  have run : ∀ {u b z : ℕ}, Walk u b 0 z → 0 < u →
      u * cut z ≤ z * cut u ∧ (z+1) * cut u ≤ (u+1) * cut z := by
    intro u b z w hu
    generalize e : 0 = k at w
    induction w with
    | done => exact ⟨le_rfl, le_rfl⟩
    | even => omega
    | @odd x o s y odd _ ih =>
      let v := (3*x+1)/2
      have hv : 0 < v := by unfold v; omega
      have cv : 0 < cut v := by have := dfind_spec 3 (2*v) (by decide); unfold cut; omega
      obtain ⟨l, h⟩ := odd_pair odd
      obtain ⟨l', h'⟩ := ih hv e
      constructor <;> apply Nat.le_of_mul_le_mul_left _ cv
      · nlinarith only [Nat.mul_le_mul_left (cut x) l', Nat.mul_le_mul_left (cut y) l]
      · nlinarith only [Nat.mul_le_mul_left (cut y) h, Nat.mul_le_mul_left (cut x) h']
  obtain ⟨l,h⟩ := run p hx
  obtain ⟨l',h'⟩ := last_pair hy
  have cy : 2*y < cut y := dfind_spec 3 _ (by decide)
  constructor
  · nlinarith only [Nat.mul_le_mul_left (2^d) l, Nat.mul_le_mul_left x l']
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*y+1 by omega)
    nlinarith only [Nat.mul_le_mul_left (2*y*2^d) h, Nat.mul_le_mul_left (2*y*(x+1)) h',
      Nat.mul_le_mul_left ((x+1)*3^d) cy.le]

#print axioms odd_pair
#print axioms last_pair
#print axioms drift

end WinnerStep

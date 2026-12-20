import OrbitMass
import JnextC
import CycleMinimal

/-! # 约瑟夫单步与奇到奇的 Syracuse 块

标准时钟用 citer；resets 的时钟把一次奇步及随后一次折半合成一轮。
-/
namespace SyracuseLedger
open CollatzIterate JosephusW MixedGap OrbitMass OW

/-- 两种时钟的单步因子，包含零。 -/
theorem josephus_step_factor (x : ℕ) :
    jnext x = 3 ^ (1 - x % 2) * collatz^[1 + x % 2] x := by
  by_cases h : x % 2 = 0
  · rw [h]
    exact JnextC.jnext_even x h
  · have ho : x % 2 = 1 := by omega
    rw [ho]
    change jnext x = 1 * collatz (collatz x)
    simp only [Nat.one_mul]
    exact JnextC.jnext_odd x ho

/-- 从奇数 x 到下一奇数 y，折半总数为 s+1。 -/
structure Block (x s y : ℕ) : Prop where
  start : x % 2 = 1
  factor : 3*x+1 = 2^(s+1)*y
  finish : y % 2 = 1

/-- 任意奇数都可以切出一个完整块。 -/
theorem block_exists {x : ℕ} (h : x % 2 = 1) : ∃ s y, Block x s y := by
  have split : ∀ n : ℕ, 0 < n → ∃ s y, n = 2^s*y ∧ y%2 = 1 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases hn' : n%2 = 1
      · exact ⟨0, n, by simp, hn'⟩
      obtain ⟨s, y, e, hy⟩ := ih (n/2) (by omega) (by omega)
      refine ⟨s+1, y, ?_, hy⟩
      rw [Nat.pow_succ', Nat.mul_assoc, ← e]
      omega
  obtain ⟨s, y, e, hy⟩ := split ((3*x+1)/2) (by omega)
  refine ⟨s, y, h, ?_, hy⟩
  rw [Nat.pow_succ', Nat.mul_assoc, ← e]
  omega

/-- 一个块在混合时钟中恰为一奇轮及 s 次单独折半。 -/
theorem Block.walk {x s y : ℕ} (b : Block x s y) : Walk x 1 s y := by
  have halves (n : ℕ) : Walk (2^n*y) 0 n y := by
    induction n with
    | zero => simpa using Walk.done y
    | succ n ih =>
      rw [Nat.pow_succ', Nat.mul_assoc]
      apply Walk.even (by omega)
      rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      exact ih
  apply Walk.odd b.start
  rw [b.factor, Nat.pow_succ', Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact halves s

/-- 标准时长、标准奇步数和报三重置数的无截断恒等式。 -/
theorem Block.ledger {x s y : ℕ} (b : Block x s y) :
    citer (s+2) x = y ∧ countOdd (s+2) x = 1 ∧
    dfind 3 (2*y) + 2*s = dfind 3 (2*x) + 1 + resets (s+1) x := by
  have ht := b.walk.standard
  have hx := b.start
  have hr := index_balance b.walk (by omega)
  rw [show s+2 = 2*1+s by omega, Nat.add_comm s 1]
  exact ⟨ht.1, ht.2, hr⟩

/-- 全称首次下降目标。 -/
def Descent : Prop := ∀ x : ℕ, 1 < x → ∃ n, citer n x < x

/-- 这里只证明等价，不假设统一的首降时间。 -/
theorem descent_iff_reaches_one :
    Descent ↔ ∀ x : ℕ, 0 < x → ∃ n, citer n x = 1 := by
  constructor
  · intro drop x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro pos
      by_cases h : x = 1
      · exact ⟨0, by simp [citer, h]⟩
      obtain ⟨n, hn⟩ := drop x (by omega)
      obtain ⟨m, hm⟩ := ih _ hn (CycleMinimal.citer_pos x pos n)
      exact ⟨m+n, by rw [← Accelerated.citer_add]; exact hm⟩
  · intro reach x hx
    obtain ⟨n, hn⟩ := reach x (by omega)
    exact ⟨n, by omega⟩

end SyracuseLedger

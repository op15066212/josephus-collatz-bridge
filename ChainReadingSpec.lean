import ChainReading

/-! 论文中使用的命题。用原始加速轮表达相邻关系，独立于 Next 的定义。
这些 example 让 Lean 检查完整类型；同名但改变条件或放宽上界的证明不可替代。 -/
namespace ChainReadingSpec

open Accelerated ChainReading Finset

private def adjacent (x y : ℕ) : Prop :=
  0 < x ∧ x % 2 = 0 ∧ y % 2 = 0 ∧ ∃ k : ℕ,
    y = TcIter k (Tc x) ∧ ∀ i < k, TcIter i (Tc x) % 2 = 1

example (x : ℕ) (pos : 0 < x) :
    root x % 3 = 1 ∧ ∃ k : ℕ, JosephusW.jnext^[k] (root x) = x :=
  root_spec x pos

example {x : ℕ} (pos : 0 < x) (ev : x % 2 = 0) : ∃! y, adjacent x y :=
  next_total pos ev

example {x y : ℕ} (step : adjacent x y) (unit : x % 3 ≠ 0) :
    x = max (root x) (2 * root y) :=
  recover step unit

example {x y : ℕ} : adjacent x y ↔
    0 < x ∧ x % 2 = 0 ∧ y % 2 = 0 ∧
      ∃ k : ℕ, 2 ^ k * (y + 1) = 3 ^ k * (x / 2 + 1) :=
  next_iff_affine

example {N : ℕ} {v : ℕ → ℕ} (path : ∀ i < N, adjacent (v i) (v (i+1)))
    (unit : v 0 % 3 ≠ 0) (distinct : Set.InjOn v ↑(range N)) :
    N ≤ 2 * ((range N).image (fun i => root (v i))).card + 1 :=
  disperse path unit distinct

example {N : ℕ} {v : ℕ → ℕ} (pos : 0 < N) (path : ∀ i < N, adjacent (v i) (v (i+1)))
    (distinct : Set.InjOn v ↑(range N)) (closed : v N = v 0) :
    N ≤ 2 * ((range N).image (fun i => root (v i))).card :=
  cycle_bound pos path distinct closed

end ChainReadingSpec

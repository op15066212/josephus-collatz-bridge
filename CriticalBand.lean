import OrbitMass
import Mathlib.Tactic.Linarith

namespace OrbitMass.CriticalBand
open MixedGap CollatzIterate

/-- Odd shortcut steps followed by one unpaired halving. -/
def Next (x y : ℕ) : Prop := ∃ o, Walk x o 0 (2*y)

def InBand (m x : ℕ) : Prop := m ≤ x ∧ 3*(x+1) ≤ 4*(m+1)

private theorem mono {x k z : ℕ} (w : Walk x k 0 z) : x ≤ z := by
  generalize e : 0 = s at w
  induction w with
  | done => exact le_rfl
  | odd h _ ih => have := ih e; omega
  | even => omega

private theorem splitStep {m x y : ℕ} (p : 0 < m) (hx : InBand m x) (hy : InBand m y)
    (w : Next x y) : 4*y = 3*x+1 ∨ 8*y = 9*x+5 := by
  unfold InBand at hx hy
  obtain ⟨k,w⟩ := w
  generalize e : 2*y = z at w
  cases w with
  | done => omega
  | odd h w =>
    cases w with
    | done => omega
    | odd h' w =>
      cases w with
      | done => omega
      | odd h'' w => have := mono w; omega

private theorem triple {m a b c d : ℕ} (p : 1 < m)
    (ha : InBand m a) (hb : InBand m b) (hc : InBand m c) (hd : InBand m d)
    (wa : Next a b) (wb : Next b c) (wc : Next c d) :
    (4*b = 3*a+1 ∧ 8*c = 9*b+5 ∧ 8*d = 9*c+5) ∨
    (8*b = 9*a+5 ∧ 4*c = 3*b+1 ∧ 8*d = 9*c+5) ∨
    (8*b = 9*a+5 ∧ 8*c = 9*b+5 ∧ 4*d = 3*c+1) := by
  have q : 0 < m := by omega
  have sa := splitStep q ha hb wa
  have sb := splitStep q hb hc wb
  have sc := splitStep q hc hd wc
  unfold InBand at *
  rcases sa with s|s <;> rcases sb with t|t <;> rcases sc with u|u <;>
    first | exact .inl ⟨s,t,u⟩ | exact .inr (.inl ⟨s,t,u⟩) | exact .inr (.inr ⟨s,t,u⟩) | omega

-- The word 1221 forces a ≤ 45 but also a ≡ 505 (mod 1024).
private theorem noPair {m a b c d e : ℕ} (ha : InBand m a) (he : InBand m e)
    (s : 4*b = 3*a+1) (t : 8*c = 9*b+5) (u : 8*d = 9*c+5) (v : 4*e = 3*d+1) : False := by
  have eq : 1024*e = 729*a+1519 := by linarith only [s,t,u,v]
  clear s t u v
  unfold InBand at *
  have small : a ≤ 45 := by linarith [ha.2,he.1]
  by_cases h : 361*e ≤ 257*a+535
  · linarith only [eq,h]
  · linarith only [eq,small,show 257*a+536 ≤ 361*e by exact Nat.succ_le_of_lt (not_le.mp h)]

private theorem clash {a b : ℕ} (s : 4*b = 3*a+1) (t : 8*b = 9*a+5) : False := by omega

/-- Seven successive post-halving records in a shifted 4:3 band are trivial. -/
theorem seven {m a b c d e f g : ℕ} (p : 0 < m)
    (ha : InBand m a)
    (hb : InBand m b)
    (hc : InBand m c)
    (hd : InBand m d)
    (he : InBand m e)
    (hf : InBand m f)
    (hg : InBand m g)
    (wa : Next a b)
    (wb : Next b c)
    (wc : Next c d)
    (wd : Next d e)
    (we : Next e f)
    (wf : Next f g) :
    a=1 ∧ b=1 ∧ c=1 ∧ d=1 ∧ e=1 ∧ f=1 ∧ g=1 := by
  by_cases q : 1 < m
  · have s := triple q ha hb hc hd wa wb wc
    have t := triple q hd he hf hg wd we wf
    have r := triple q hb hc hd he wb wc wd
    have u := triple q hc hd he hf wc wd we
    rcases s with ⟨s,j,k⟩|⟨i,s,k⟩|⟨i,j,s⟩
    · rcases r with ⟨v,_,_⟩|⟨_,v,_⟩|⟨_,_,v⟩
      · exact (clash v j).elim
      · exact (clash v k).elim
      · exact (noPair ha he s j k v).elim
    · rcases u with ⟨v,_,_⟩|⟨_,v,_⟩|⟨_,v,w⟩
      · exact (clash v k).elim
      · rcases r with ⟨_,_,z⟩|⟨z,_,_⟩|⟨z,_,_⟩
        · exact (clash v z).elim
        · exact (clash s z).elim
        · exact (clash s z).elim
      · exact (noPair hb hf s k v w).elim
    · rcases u with ⟨_,v,w⟩|⟨z,_,_⟩|⟨z,_,_⟩
      · rcases t with ⟨z,_,_⟩|⟨_,z,_⟩|⟨_,_,z⟩
        · exact (clash z v).elim
        · exact (clash z w).elim
        · exact (noPair hc hg s v w z).elim
      · exact (clash s z).elim
      · exact (clash s z).elim
  · unfold InBand at *
    omega

/-- An unbounded family attaining length six, even for the unshifted band. -/
theorem sharp (t : ℕ) : ∃ a b c d e f : ℕ, t < d ∧ d ≤ a ∧ d ≤ b ∧ d ≤ c ∧ d ≤ e ∧ d ≤ f ∧
    3*a ≤ 4*d ∧ 3*b ≤ 4*d ∧ 3*c ≤ 4*d ∧ 3*e ≤ 4*d ∧ 3*f ≤ 4*d ∧
    Next a b ∧ Next b c ∧ Next c d ∧ Next d e ∧ Next e f := by
  refine ⟨10107+16384*t,11371+18432*t,12793+20736*t,9595+15552*t,10795+17496*t,12145+19683*t,
    by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
    ⟨2,?_⟩,⟨2,?_⟩,⟨1,?_⟩,⟨2,?_⟩,⟨2,?_⟩⟩
  all_goals
    repeat' refine .odd (by omega) ?_
    exact (show ∀ x y : ℕ, x=y → Walk x 0 0 y from fun x _ h => h ▸ Walk.done x) _ _ (by omega)

#print axioms seven
#print axioms sharp
end OrbitMass.CriticalBand

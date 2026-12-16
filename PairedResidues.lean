import PairedDescent
open CollatzIterate PairedDescent

/-! ## Which pairs have first drops at 19 and 8?

`exact19` gives both directions for every odd parameter, not a search up to a cutoff.
We certify affine progressions and use finite enumeration only to cover the residues.
-/
namespace PairedResidues

set_option maxHeartbeats 2000000

/-- First drop below a fixed threshold x when starting at y. -/
def From (x y n : ℕ) := citer n y < x ∧ ∀ i < n, x ≤ citer i y
theorem fromStep (x y n : ℕ) :
    From x y (n+1) ↔ x ≤ y ∧ From x (collatz y) n := by
  have step (j : ℕ) : citer (j+1) y = citer j (collatz y) :=
    CollatzBridgeSuff.cadd j 1 y
  unfold From
  rw [step]
  constructor
  · rintro ⟨h,g⟩
    refine ⟨g 0 (by omega), h, ?_⟩
    intro i hi
    rw [← step]
    exact g _ (by omega)
  · rintro ⟨h,g,u⟩
    refine ⟨g,?_⟩
    intro i hi
    cases i with
    | zero => exact h
    | succ j => rw [step]; exact u _ (by omega)

/-- Compare an affine trajectory c*t+d with its original threshold a*t+b.
A true result certifies the proposed answer w for all natural t.
A false result is inconclusive: split the progression and try again. -/
def chk (a b : ℕ) (w : Bool) : ℕ → ℕ → ℕ → Bool
  | 0, c, d => if w then decide (c ≤ a ∧ d < b) else decide (a ≤ c ∧ b ≤ d)
  | n+1, c, d =>
    if c ≤ a ∧ d < b then !w else
    if a ≤ c ∧ b ≤ d ∧ c%2=0 then
      if d%2=0 then chk a b w n (c/2) (d/2) else chk a b w n (3*c) (3*d+1)
    else false

/-- Successful certificates decide the first-drop assertion uniformly in t. -/
theorem sound (a b : ℕ) (w : Bool) (t n c d : ℕ) (h : chk a b w n c d = true) :
    From (a*t+b) (c*t+d) n ↔ w = true := by
  induction n generalizing c d with
  | zero =>
    have e : From (a*t+b) (c*t+d) 0 ↔ c*t+d < a*t+b := by simp [From, citer]
    rw [e]
    cases w <;> simp [chk] at h ⊢
    · exact Nat.add_le_add (Nat.mul_le_mul_right _ h.1) h.2
    · exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ h.1) h.2
  | succ n ih =>
    rw [fromStep]
    rw [chk] at h
    split at h
    · rename_i lt
      have m := Nat.mul_le_mul_right t lt.1
      cases w <;> simp_all only [Bool.not_true, Bool.not_false, Bool.false_eq_true, iff_false]; omega
    · split at h
      · rename_i H
        have le := Nat.add_le_add (Nat.mul_le_mul_right t H.1) H.2.1
        rw [and_iff_right le]
        have ev : c*t=2*(c/2*t) := by rw [← mul_assoc,Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero H.2.2)]
        split at h
        · rw [collatz_even (by omega), show (c*t+d)/2=c/2*t+d/2 by omega]
          exact ih _ _ h
        · rw [collatz_odd (by omega),show 3*(c*t+d)+1=3*c*t+(3*d+1) by ring]
          exact ih _ _ h
      · contradiction

theorem classify (a b n : ℕ) (w : Bool) (h : chk a b w n a b = true) (t : ℕ) :
    FirstDrop (a*t+b) n ↔ w = true := sound a b w t n a b h

def Good (q : ℕ) := FirstDrop (16*q-1) 19 ∧ FirstDrop (24*q-1) 8

-- The twelve progressions below partition the odd integers.
theorem part1 (t : ℕ) : ¬ Good (8*t+1) := by
  unfold Good
  rw [show 16*(8*t+1)-1=128*t+15 by omega, classify 128 15 19 false (by decide) t]
  simp

theorem part5 (t : ℕ) : ¬ Good (16*t+5) := by
  unfold Good
  rw [show 16*(16*t+5)-1=256*t+79 by omega, classify 256 79 19 false (by decide) t]
  simp

theorem part13 (t : ℕ) : ¬ Good (128*t+13) := by
  unfold Good
  rw [show 16*(128*t+13)-1=2048*t+207 by omega, classify 2048 207 19 false (by decide) t]
  simp

theorem part77 (t : ℕ) : Good (256*t+77) := by
  unfold Good
  rw [show 16*(256*t+77)-1=4096*t+1231 by omega, classify 4096 1231 19 true (by decide) t]
  rw [show 24*(256*t+77)-1=6144*t+1847 by omega, classify 6144 1847 8 true (by decide) t]
  simp

theorem part205 (t : ℕ) : ¬ Good (256*t+205) := by
  unfold Good
  rw [show 16*(256*t+205)-1=4096*t+3279 by omega, classify 4096 3279 19 false (by decide) t]
  simp

theorem part45 (t : ℕ) : ¬ Good (128*t+45) := by
  unfold Good
  rw [show 16*(128*t+45)-1=2048*t+719 by omega, classify 2048 719 19 false (by decide) t]
  simp

theorem part109 (t : ℕ) : ¬ Good (128*t+109) := by
  unfold Good
  rw [show 16*(128*t+109)-1=2048*t+1743 by omega, classify 2048 1743 19 false (by decide) t]
  simp

theorem part29 (t : ℕ) : Good (256*t+29) := by
  unfold Good
  rw [show 16*(256*t+29)-1=4096*t+463 by omega, classify 4096 463 19 true (by decide) t]
  rw [show 24*(256*t+29)-1=6144*t+695 by omega, classify 6144 695 8 true (by decide) t]
  simp

theorem part157 (t : ℕ) : ¬ Good (256*t+157) := by
  unfold Good
  rw [show 16*(256*t+157)-1=4096*t+2511 by omega, classify 4096 2511 19 false (by decide) t]
  simp

theorem part93 (t : ℕ) : ¬ Good (128*t+93) := by
  unfold Good
  rw [show 16*(128*t+93)-1=2048*t+1487 by omega, classify 2048 1487 19 false (by decide) t]
  simp

theorem part61 (t : ℕ) : ¬ Good (64*t+61) := by
  unfold Good
  rw [show 16*(64*t+61)-1=1024*t+975 by omega, classify 1024 975 19 false (by decide) t]
  simp

theorem part3 (t : ℕ) : ¬ Good (4*t+3) := by
  unfold Good
  rw [show 24*(4*t+3)-1=96*t+71 by omega, classify 96 71 8 false (by decide) t]
  simp

set_option maxRecDepth 8192 in
/-- The exact two residue classes for the ordered first-drop times (19, 8). -/
theorem exact19 (q : ℕ) (hq : q%2=1) :
    (FirstDrop (16*q-1) 19 ∧ FirstDrop (24*q-1) 8) ↔
    q%256=29 ∨ q%256=77 := by
  change Good q ↔ _
  have cover : ∀ n : Fin 256, n.val%2=1 → (n.val%8=1 ∨ n.val%16=5 ∨ n.val%128=13 ∨ n.val%256=77 ∨ n.val%256=205 ∨ n.val%128=45 ∨ n.val%128=109 ∨ n.val%256=29 ∨ n.val%256=157 ∨ n.val%128=93 ∨ n.val%64=61 ∨ n.val%4=3) := by decide
  have c := cover ⟨q%256, by omega⟩ (by dsimp; omega)
  dsimp only at c
  have w4 : q%256%4=q%4 := Nat.mod_mod_of_dvd _ (by decide)
  have w8 : q%256%8=q%8 := Nat.mod_mod_of_dvd _ (by decide)
  have w16 : q%256%16=q%16 := Nat.mod_mod_of_dvd _ (by decide)
  have w64 : q%256%64=q%64 := Nat.mod_mod_of_dvd _ (by decide)
  have w128 : q%256%128=q%128 := Nat.mod_mod_of_dvd _ (by decide)
  have w256 : q%256%256=q%256 := Nat.mod_mod_of_dvd _ (by decide)
  simp only [w4,w8,w16,w64,w128,w256] at c
  rcases c with h | h | h | h | h | h | h | h | h | h | h | h
  · have a := part1 (q/8)
    rw [show 8*(q/8)+1=q by omega] at a
    exact iff_of_false a (by omega)
  · have a := part5 (q/16)
    rw [show 16*(q/16)+5=q by omega] at a
    exact iff_of_false a (by omega)
  · have a := part13 (q/128)
    rw [show 128*(q/128)+13=q by omega] at a
    exact iff_of_false a (by omega)
  · have a := part77 (q/256)
    rw [show 256*(q/256)+77=q by omega] at a
    exact iff_of_true a (by omega)
  · have a := part205 (q/256)
    rw [show 256*(q/256)+205=q by omega] at a
    exact iff_of_false a (by omega)
  · have a := part45 (q/128)
    rw [show 128*(q/128)+45=q by omega] at a
    exact iff_of_false a (by omega)
  · have a := part109 (q/128)
    rw [show 128*(q/128)+109=q by omega] at a
    exact iff_of_false a (by omega)
  · have a := part29 (q/256)
    rw [show 256*(q/256)+29=q by omega] at a
    exact iff_of_true a (by omega)
  · have a := part157 (q/256)
    rw [show 256*(q/256)+157=q by omega] at a
    exact iff_of_false a (by omega)
  · have a := part93 (q/128)
    rw [show 128*(q/128)+93=q by omega] at a
    exact iff_of_false a (by omega)
  · have a := part61 (q/64)
    rw [show 64*(q/64)+61=q by omega] at a
    exact iff_of_false a (by omega)
  · have a := part3 (q/4)
    rw [show 4*(q/4)+3=q by omega] at a
    exact iff_of_false a (by omega)

/-- Reducing the modulus to 128 merges each good class with a bad one. -/
theorem counter128 : 29%128=(157:ℕ)%128 ∧ 77%128=(205:ℕ)%128 ∧
    FirstDrop (16*157-1) 32 ∧ FirstDrop (24*157-1) 8 ∧
    FirstDrop (16*205-1) 32 ∧ FirstDrop (24*205-1) 8 := by
  unfold FirstDrop
  decide
end PairedResidues

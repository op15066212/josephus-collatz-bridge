import CollatzIterate
import LeastCounterexample

/-! Curated finite-block descent criterion from the companion Josephus–Collatz research line.
The residue selector is explicit; the orbit-hit and size-budget hypotheses are not removed here. -/

namespace BlockDescent
open CollatzIterate
set_option maxHeartbeats 4000000

private theorem joinSteps (a b n : Nat) : citer (a+b) n = citer b (citer a n) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg collatz ih

-- 每一步只化简已确定奇偶性的最内层表达式。
theorem orbit7 (t : Nat) : citer 11 (128*t+7) = 81*t+5 := by
  simp only [citer]
  rw [show collatz (128*t+7) = 384*t+22 by rw [collatz_odd (by omega)]; omega]
  rw [show collatz (384*t+22) = 192*t+11 by rw [collatz_even (by omega)]; omega]
  rw [show collatz (192*t+11) = 576*t+34 by rw [collatz_odd (by omega)]; omega]
  rw [show collatz (576*t+34) = 288*t+17 by rw [collatz_even (by omega)]; omega]
  rw [show collatz (288*t+17) = 864*t+52 by rw [collatz_odd (by omega)]; omega]
  rw [show collatz (864*t+52) = 432*t+26 by rw [collatz_even (by omega)]; omega]
  rw [show collatz (432*t+26) = 216*t+13 by rw [collatz_even (by omega)]; omega]
  rw [show collatz (216*t+13) = 648*t+40 by rw [collatz_odd (by omega)]; omega]
  rw [show collatz (648*t+40) = 324*t+20 by rw [collatz_even (by omega)]; omega]
  rw [show collatz (324*t+20) = 162*t+10 by rw [collatz_even (by omega)]; omega]
  rw [show collatz (162*t+10) = 81*t+5 by rw [collatz_even (by omega)]; omega]

theorem orbit15 (t : Nat) : citer 11 (128*t+15) = 81*t+10 := by
  simp only [citer]
  rw [show collatz (128*t+15) = 384*t+46 by rw [collatz_odd (by omega)]; omega]
  rw [show collatz (384*t+46) = 192*t+23 by rw [collatz_even (by omega)]; omega]
  rw [show collatz (192*t+23) = 576*t+70 by rw [collatz_odd (by omega)]; omega]
  rw [show collatz (576*t+70) = 288*t+35 by rw [collatz_even (by omega)]; omega]
  rw [show collatz (288*t+35) = 864*t+106 by rw [collatz_odd (by omega)]; omega]
  rw [show collatz (864*t+106) = 432*t+53 by rw [collatz_even (by omega)]; omega]
  rw [show collatz (432*t+53) = 1296*t+160 by rw [collatz_odd (by omega)]; omega]
  rw [show collatz (1296*t+160) = 648*t+80 by rw [collatz_even (by omega)]; omega]
  rw [show collatz (648*t+80) = 324*t+40 by rw [collatz_even (by omega)]; omega]
  rw [show collatz (324*t+40) = 162*t+20 by rw [collatz_even (by omega)]; omega]
  rw [show collatz (162*t+20) = 81*t+10 by rw [collatz_even (by omega)]; omega]

theorem orbit219 (t : Nat) : citer 13 (256*t+219) = 243*t+209 := by
  simp only [citer]
  rw [show collatz (256*t+219) = 768*t+658 by rw [collatz_odd (by omega)]; omega]
  rw [show collatz (768*t+658) = 384*t+329 by rw [collatz_even (by omega)]; omega]
  rw [show collatz (384*t+329) = 1152*t+988 by rw [collatz_odd (by omega)]; omega]
  rw [show collatz (1152*t+988) = 576*t+494 by rw [collatz_even (by omega)]; omega]
  rw [show collatz (576*t+494) = 288*t+247 by rw [collatz_even (by omega)]; omega]
  rw [show collatz (288*t+247) = 864*t+742 by rw [collatz_odd (by omega)]; omega]
  rw [show collatz (864*t+742) = 432*t+371 by rw [collatz_even (by omega)]; omega]
  rw [show collatz (432*t+371) = 1296*t+1114 by rw [collatz_odd (by omega)]; omega]
  rw [show collatz (1296*t+1114) = 648*t+557 by rw [collatz_even (by omega)]; omega]
  rw [show collatz (648*t+557) = 1944*t+1672 by rw [collatz_odd (by omega)]; omega]
  rw [show collatz (1944*t+1672) = 972*t+836 by rw [collatz_even (by omega)]; omega]
  rw [show collatz (972*t+836) = 486*t+418 by rw [collatz_even (by omega)]; omega]
  rw [show collatz (486*t+418) = 243*t+209 by rw [collatz_even (by omega)]; omega]

theorem orbit95 (t : Nat) : citer 13 (256*t+95) = 243*t+91 := by
  simp only [citer]
  rw [show collatz (256*t+95) = 768*t+286 by rw [collatz_odd (by omega)]; omega]
  rw [show collatz (768*t+286) = 384*t+143 by rw [collatz_even (by omega)]; omega]
  rw [show collatz (384*t+143) = 1152*t+430 by rw [collatz_odd (by omega)]; omega]
  rw [show collatz (1152*t+430) = 576*t+215 by rw [collatz_even (by omega)]; omega]
  rw [show collatz (576*t+215) = 1728*t+646 by rw [collatz_odd (by omega)]; omega]
  rw [show collatz (1728*t+646) = 864*t+323 by rw [collatz_even (by omega)]; omega]
  rw [show collatz (864*t+323) = 2592*t+970 by rw [collatz_odd (by omega)]; omega]
  rw [show collatz (2592*t+970) = 1296*t+485 by rw [collatz_even (by omega)]; omega]
  rw [show collatz (1296*t+485) = 3888*t+1456 by rw [collatz_odd (by omega)]; omega]
  rw [show collatz (3888*t+1456) = 1944*t+728 by rw [collatz_even (by omega)]; omega]
  rw [show collatz (1944*t+728) = 972*t+364 by rw [collatz_even (by omega)]; omega]
  rw [show collatz (972*t+364) = 486*t+182 by rw [collatz_even (by omega)]; omega]
  rw [show collatz (486*t+182) = 243*t+91 by rw [collatz_even (by omega)]; omega]

def selected (n : Nat) : Bool :=
  n % 128 == 7 || n % 128 == 15 || n % 256 == 219 || n % 256 == 95

private theorem finishBlock (x n : Nat) (h : selected x = true)
    (b : x ≤ n ∨ 243*x + 287 < 256*n) : citer 11 x < n ∨ citer 13 x < n := by
  simp only [selected, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((h | h) | h) | h
  · left
    rw [show x = 128*(x/128)+7 by omega, orbit7]
    omega
  · left
    rw [show x = 128*(x/128)+15 by omega, orbit15]
    omega
  · right
    rw [show x = 256*(x/256)+219 by omega, orbit219]
    omega
  · right
    rw [show x = 256*(x/256)+95 by omega, orbit95]
    omega

theorem exact7 (a n t : Nat) (h : citer a n = 128*t+7) :
    citer (a+11) n < n ↔ 81*t+5 < n := by
  rw [joinSteps a 11, h, orbit7]

theorem exact15 (a n t : Nat) (h : citer a n = 128*t+15) :
    citer (a+11) n < n ↔ 81*t+10 < n := by
  rw [joinSteps a 11, h, orbit15]

theorem exact219 (a n t : Nat) (h : citer a n = 256*t+219) :
    citer (a+13) n < n ↔ 243*t+209 < n := by
  rw [joinSteps a 13, h, orbit219]

theorem exact95 (a n t : Nat) (h : citer a n = 256*t+95) :
    citer (a+13) n < n ↔ 243*t+91 < n := by
  rw [joinSteps a 13, h, orbit95]

theorem selected_drop (n : Nat) (h : selected n = true) : citer 11 n < n ∨ citer 13 n < n :=
  finishBlock n n h (.inl (Nat.le_refl n))

theorem after_prefix (a n : Nat) (h : selected (citer a n) = true)
    (budget : 243 * citer a n + 287 < 256 * n) :
    citer (a+11) n < n ∨ citer (a+13) n < n := by
  rw [joinSteps a 11, joinSteps a 13]
  exact finishBlock _ _ h (.inr budget)


/-- If m were a least counterexample, any visit to a selected residue must lie
above the exact height threshold forced by the prefix-budget descent lemma. -/
theorem least_selected_visit_height {m a : ℕ} (hm : LeastCounterexample.IsLeast m)
    (hit : selected (CollatzIterate.citer a m) = true) :
    256*m ≤ 243*CollatzIterate.citer a m+287 := by
  by_contra h
  have drop := after_prefix a m hit (by omega)
  rcases drop with d | d
  · exact (LeastCounterexample.least_not_descend m hm (a+11)) d
  · exact (LeastCounterexample.least_not_descend m hm (a+13)) d

/-- The selected block's standard duration and exact endpoint. -/
def selectedBlock (x : ℕ) : Option (ℕ × ℕ) :=
  if x % 128 = 7 then some (11, 81*(x/128)+5)
  else if x % 128 = 15 then some (11, 81*(x/128)+10)
  else if x % 256 = 219 then some (13, 243*(x/256)+209)
  else if x % 256 = 95 then some (13, 243*(x/256)+91)
  else none

theorem selectedBlock_isSome (x : ℕ) : (selectedBlock x).isSome = selected x := by
  unfold selectedBlock selected
  split <;> rename_i h7
  · simp [h7]
  · split <;> rename_i h15
    · simp [h15]
    · split <;> rename_i h219
      · simp [h219]
      · split <;> rename_i h95 <;> simp [h7, h15, h219, h95]

theorem selectedBlock_endpoint {x d y : ℕ} (h : selectedBlock x = some (d,y)) :
    (d = 11 ∨ d = 13) ∧ citer d x = y := by
  unfold selectedBlock at h
  split at h <;> rename_i h7
  · obtain ⟨rfl,rfl⟩ := Option.some.inj h
    exact ⟨Or.inl rfl, by conv_lhs => rw [show x = 128*(x/128)+7 by omega, orbit7]⟩
  · split at h <;> rename_i h15
    · obtain ⟨rfl,rfl⟩ := Option.some.inj h
      exact ⟨Or.inl rfl, by conv_lhs => rw [show x = 128*(x/128)+15 by omega, orbit15]⟩
    · split at h <;> rename_i h219
      · obtain ⟨rfl,rfl⟩ := Option.some.inj h
        exact ⟨Or.inr rfl, by conv_lhs => rw [show x = 256*(x/256)+219 by omega, orbit219]⟩
      · split at h <;> rename_i h95
        · obtain ⟨rfl,rfl⟩ := Option.some.inj h
          exact ⟨Or.inr rfl, by conv_lhs => rw [show x = 256*(x/256)+95 by omega, orbit95]⟩
        · contradiction

/-- Each selected visit of a hypothetical least counterexample has a
block-specific lower bound: even its exact prescribed endpoint is at least the start. -/
theorem least_selectedBlock_endpoint {m a d y : ℕ} (hm : LeastCounterexample.IsLeast m)
    (h : selectedBlock (citer a m) = some (d,y)) : m ≤ y := by
  have e := (selectedBlock_endpoint h).2
  have e' : citer (a+d) m = y := by
    rwa [joinSteps]
  rw [← e']
  exact Nat.le_of_not_gt (LeastCounterexample.least_not_descend m hm (a+d))

end BlockDescent

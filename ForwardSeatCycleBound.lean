import ChainReadingCollatz
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
open Accelerated
namespace ChainReading

private def terminalWithin (fuel x : ℕ) : Bool :=
  if x == 1 then true else
  match fuel with
  | 0 => false
  | k+1 => terminalWithin k (Tc x)

private theorem terminalWithin_sound {fuel x : ℕ} (he : terminalWithin fuel x = true) :
    ∃ k, TcIter k x = 1 := by
  induction fuel generalizing x with
  | zero =>
    by_cases xx : x = 1
    · exact ⟨0,xx⟩
    · simp [terminalWithin,xx] at he
  | succ k ih =>
    by_cases xx : x = 1
    · exact ⟨0,xx⟩
    · have t : terminalWithin k (Tc x) = true := by simpa [terminalWithin,xx] using he
      obtain ⟨i,e⟩ := ih t
      exact ⟨1+i,by rw [TcIter_add_bridge]; exact e⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem check_floor4096 :
    ((List.range 4095).all (fun i ↦ terminalWithin 150 (i+1))) = true := by
  decide +kernel

theorem forward_small_starts_hit_one {x : ℕ} (xp : 0 < x) (small : x < 4096) :
    ∃ k, TcIter k x = 1 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
  apply terminalWithin_sound (fuel := 150)
  exact List.all_eq_true.mp check_floor4096 i (List.mem_range.mpr (by omega))

private def cycleDepthForOddCount (q : ℕ) : ℕ :=
  Nat.log 2 (3^q) + 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
set_option exponentiation.threshold 3000 in
private theorem check_gain146 :
    ∀ q : Fin 147, 12289^q.val < 2^(cycleDepthForOddCount q.val+12*q.val) := by
  decide +kernel

/-- One integer transfer lemma for all checked floors and odd-count caps.
Only the minimal admissible depth for each q needs to be checked. -/
private theorem forward_return_odd_bound_from_floor
    {x K L P Q : ℕ} (xp : 0 < x) (kp : 0 < K) (closed : TcIter K x = x)
    (floor : ∀ j < K, L ≤ TcIter j x) (form : L = 2^P)
    (certificate : ∀ q : Fin Q, (3*L+1)^q.val <
      2^(cycleDepthForOddCount q.val+P*q.val)) :
    Q ≤ oddCount K x := by
  let q := oddCount K x
  have strict : 3^q < 2^K := forward_return_odd_ratio_subcritical xp kp closed
  have growth : 2^K*L^q ≤ (3*L+1)^q := by
    have h := forward_oddCount_upper_of_floor floor
    rw [closed] at h
    exact Nat.le_of_mul_le_mul_right h xp
  have depth : cycleDepthForOddCount q ≤ K := by
    have nz : (3:ℕ)^q ≠ 0 := by positivity
    exact Nat.succ_le_of_lt ((Nat.log_lt_iff_lt_pow (by decide : 1 < (2:ℕ)) nz).mpr strict)
  by_contra! small
  have ht := certificate ⟨q,small⟩
  change (3*L+1)^q < 2^(cycleDepthForOddCount q+P*q) at ht
  have lform : L^q = 2^(P*q) := by rw [form,pow_mul]
  rw [lform,← pow_add] at growth
  have p := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.add_le_add_right depth (P*q))
  exact (Nat.not_lt_of_ge (p.trans growth)) ht

/-- A return whose positive orbit has not visited 1 must use more than
146 rises and at least 233 accelerated steps. -/
theorem forward_nonterminal_return_clock_bounds {x K : ℕ}
    (xp : 0 < x) (kp : 0 < K) (closed : TcIter K x = x)
    (avoids : ∀ j, TcIter j x ≠ 1) :
    147 ≤ adaptiveRawOrderClock x K-K ∧ 233 ≤ K := by
  have floor : ∀ j < K, 4096 ≤ TcIter j x := by
    intro j _
    by_contra! small
    have pos : 0 < TcIter j x := by
      rw [TcIter_eq_citer]
      exact CycleMinimal.citer_pos x xp _
    obtain ⟨k,hit⟩ := forward_small_starts_hit_one pos small
    exact avoids (j+k) (by rw [TcIter_add_bridge,hit])
  let q := oddCount K x
  have strict : 3^q < 2^K := forward_return_odd_ratio_subcritical xp kp closed
  have qlarge : 147 ≤ q :=
    forward_return_odd_bound_from_floor xp kp closed floor (L := 4096) (P := 12)
      (by decide) check_gain146
  have qPow : (3:ℕ)^147 ≤ 3^q := Nat.pow_le_pow_right (by decide) qlarge
  have edge : (2:ℕ)^232 < 3^147 := by decide
  have large : 233 ≤ K := by
    by_contra! small
    have l : (2:ℕ)^K ≤ 2^232 := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.not_lt_of_ge (l.trans (edge.le.trans qPow))) strict
  rw [adaptiveRawOrderClock_eq,Nat.add_sub_cancel_left]
  exact ⟨qlarge,large⟩

private theorem forward_track_index_mod {x K : ℕ} (hk : 0 < K)
    (closed : TcIter K x = x) (j : ℕ) : TcIter j x = TcIter (j%K) x := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases small : j < K
    · rw [Nat.mod_eq_of_lt small]
    · have eq : K+(j-K) = j := by omega
      calc
        TcIter j x = TcIter (K+(j-K)) x := congrArg (fun l ↦ TcIter l x) eq.symm
        _ = TcIter (j-K) x := by rw [TcIter_add_bridge,closed]
        _ = TcIter ((j-K)%K) x := ih (j-K) (by omega)
        _ = TcIter (j%K) x := by
          have md := congrArg (·%K) eq
          rw [Nat.add_mod_left] at md
          rw [md]

/-- It suffices to test the K seat heights in the proposed return, rather
than to assert an infinite avoidance hypothesis. -/
theorem forward_nonterminal_return_window_clock_bounds {x K : ℕ}
    (xp : 0 < x) (kp : 0 < K) (closed : TcIter K x = x)
    (avoids : ∀ j < K, TcIter j x ≠ 1) :
    147 ≤ adaptiveRawOrderClock x K-K ∧ 233 ≤ K :=
  forward_nonterminal_return_clock_bounds xp kp closed (fun j ↦ by
    rw [forward_track_index_mod kp closed j]
    exact avoids _ (Nat.mod_lt j kp))

/-- The two gain inequalities do not by themselves exclude the next
pair of counts. This is arithmetic feasibility, not a cycle witness. -/
theorem forward_clock_bound_gain_boundary :
    (3:ℕ)^147 < 2^233 ∧ (2:ℕ)^233*4096^147 ≤ 12289^147 := by
  set_option exponentiation.threshold 3500 in decide


/-- An eight-step mask for minima of forward trajectories. A residue is
kept if no prefix has both nonpositive base displacement and strict
contraction of its lift increment. -/
def seatMinimumResidues8 : List ℕ :=
  (List.range 256).filter fun r ↦ (List.range 8).all fun i ↦
    decide (¬(TcIter (i+1) r ≤ r ∧ 3^oddCount (i+1) r < 2^(i+1)))

theorem seatMinimumResidues8_count : seatMinimumResidues8.length = 19 := by decide

/-- A start above the base block that never drops must belong to the mask. -/
theorem seatMinimumResidues8_necessary {x : ℕ} (big : 256 ≤ x)
    (floor : ∀ j, x ≤ TcIter j x) : x%256 ∈ seatMinimumResidues8 := by
  let r := x%256
  let t := x/256
  have rp : r < 256 := Nat.mod_lt _ (by decide)
  have tp : 0 < t := Nat.div_pos big (by decide)
  have xb : r+256*t = x := Nat.mod_add_div _ _
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr rp,List.all_eq_true.mpr (fun i hi ↦ ?_)⟩
  have il := List.mem_range.mp hi
  apply decide_eq_true
  rintro ⟨base,strict⟩
  let l := i+1
  let u := 2^(8-l)*t
  have up : 0 < u := Nat.mul_pos (by positivity) tp
  have lift : 2^l*u = 256*t := by
    dsimp [u]
    rw [← mul_assoc,← pow_add,Nat.add_sub_cancel' (by dsimp [l]; omega : l ≤ 8)]
    rfl
  have eq := (forward_shift_word_affine r l u).2.2
  rw [lift,xb] at eq
  have gain : 3^oddCount l r*u < 2^l*u :=
    Nat.mul_lt_mul_of_pos_right (show 3^oddCount l r < 2^l from strict) up
  rw [lift] at gain
  have h := floor l
  rw [eq,← xb] at h
  change TcIter l r ≤ r at base
  omega

private theorem forward_closed_minimum {x K : ℕ} (closed : TcIter K x = x) :
    ∃ y i, TcIter i x = y ∧ TcIter K y = y ∧
      (∀ j, y ≤ TcIter j y) ∧ ∀ j, y ≤ TcIter j x := by
  classical
  let m : ℕ := Nat.find (show ∃ z, ∃ i, TcIter i x = z from ⟨x,0,rfl⟩)
  have has : ∃ i, TcIter i x = m :=
    Nat.find_spec (show ∃ z, ∃ i, TcIter i x = z from ⟨x,0,rfl⟩)
  obtain ⟨i,h⟩ := has
  have b (j : ℕ) : m ≤ TcIter j x :=
    Nat.find_min' (show ∃ z, ∃ i, TcIter i x = z from ⟨x,0,rfl⟩) ⟨j,rfl⟩
  refine ⟨m,i,h,?_,?_,b⟩
  · rw [← h,← TcIter_add_bridge,Nat.add_comm,TcIter_add_bridge,closed]
  · intro j
    rw [← h,← TcIter_add_bridge]
    rw [h]
    exact b (i+j)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem check_screened_floor32768 :
    ((List.range 112).all fun t ↦ seatMinimumResidues8.all fun r ↦
      terminalWithin 200 (256*(t+16)+r)) = true := by
  decide +kernel

/-- The least height of a positive trajectory avoiding 1 cannot fall
below 32768 if the least height is attained at the start. -/
theorem forward_minimum_avoiding_one_floor32768 {y : ℕ}
    (pos : 0 < y) (least : ∀ j, y ≤ TcIter j y) (avoids : ∀ j, TcIter j y ≠ 1) :
    32768 ≤ y := by
  by_contra! small
  have low : 4096 ≤ y := by
    by_contra! k
    obtain ⟨i,h⟩ := forward_small_starts_hit_one pos k
    exact avoids i h
  have mem := seatMinimumResidues8_necessary (by omega : 256 ≤ y) least
  have rt := Nat.mod_add_div y 256
  let t := y/256 - 16
  have range : t ∈ List.range 112 := List.mem_range.mpr (by dsimp [t]; omega)
  have rep : 256*(t+16)+y%256 = y := by dsimp [t]; omega
  have pass := List.all_eq_true.mp (List.all_eq_true.mp check_screened_floor32768 t range) _ mem
  rw [rep] at pass
  obtain ⟨i,h⟩ := terminalWithin_sound pass
  exact avoids i h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
set_option exponentiation.threshold 7000 in
private theorem check_gain305 :
    ∀ q : Fin 306, 98305^q.val < 2^(cycleDepthForOddCount q.val+15*q.val) := by
  decide +kernel

set_option exponentiation.threshold 7000 in
/-- The screened minimum and exact integer growth bounds now exclude
every shorter nonterminal return than 485 accelerated steps. -/
theorem forward_nonterminal_return_screened_clock_bounds {x K : ℕ}
    (xp : 0 < x) (kp : 0 < K) (closed : TcIter K x = x)
    (avoids : ∀ j < K, TcIter j x ≠ 1) :
    306 ≤ adaptiveRawOrderClock x K-K ∧ 485 ≤ K := by
  have no (j : ℕ) : TcIter j x ≠ 1 := by
    rw [forward_track_index_mod kp closed j]
    exact avoids _ (Nat.mod_lt j kp)
  obtain ⟨y,i,yi,_,least,bound⟩ := forward_closed_minimum closed
  have pos : 0 < y := by
    rw [← yi,TcIter_eq_citer]
    exact CycleMinimal.citer_pos x xp _
  have fy := forward_minimum_avoiding_one_floor32768 pos least
    (fun j ↦ by rw [← yi,← TcIter_add_bridge]; exact no (i+j))
  have floor (j : ℕ) : 32768 ≤ TcIter j x := fy.trans (bound j)
  let q := oddCount K x
  have strict : 3^q < 2^K := forward_return_odd_ratio_subcritical xp kp closed
  have big : 306 ≤ q :=
    forward_return_odd_bound_from_floor xp kp closed (fun j _ ↦ floor j) (L := 32768) (P := 15)
      (by decide) check_gain305
  have qPow : (3:ℕ)^306 ≤ 3^q := Nat.pow_le_pow_right (by decide) big
  have edge : (2:ℕ)^484 ≤ 3^306 := by
    set_option exponentiation.threshold 600 in decide
  have long : 485 ≤ K := by
    by_contra! small
    have c : (2:ℕ)^K ≤ 2^484 := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.not_lt_of_ge (c.trans (edge.trans qPow))) strict
  rw [adaptiveRawOrderClock_eq,Nat.add_sub_cancel_left]
  exact ⟨big,long⟩

theorem forward_screened_gain_boundary :
    (3:ℕ)^306 < 2^485 ∧ (2:ℕ)^485*32768^306 ≤ 98305^306 := by
  set_option exponentiation.threshold 7000 in decide

/-- Six pages use the same 19-residue mask as the existing floor proof.
The largest retained input needs exactly 223 shortcut steps to reach 1. -/
private def page131072 (block : Nat) : Bool :=
  (List.range 64).all fun t => seatMinimumResidues8.all fun r =>
    terminalWithin 223 (256 * (128 + 64 * block + t) + r)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
private theorem page131072_check (block : Nat) (hb : block < 6) : page131072 block = true := by
  interval_cases block <;> decide +kernel

theorem forward_minimum_avoiding_one_floor131072 {y : Nat}
    (pos : 0 < y) (least : ∀ j, y ≤ TcIter j y) (avoids : ∀ j, TcIter j y ≠ 1) :
    131072 ≤ y := by
  by_contra! top
  have low := forward_minimum_avoiding_one_floor32768 pos least avoids
  have mem := seatMinimumResidues8_necessary (by omega : 256 ≤ y) least
  let i := y / 256 - 128
  let b := i / 64
  let t := i % 64
  have hb : b < 6 := by dsimp [b, i]; omega
  have ht : t ∈ List.range 64 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have eq := Nat.mod_add_div i 64
  have py := Nat.mod_add_div y 256
  have rep : 256 * (128 + 64 * b + t) + y % 256 = y := by
    change t + 64 * b = i at eq
    dsimp [i] at eq
    omega
  have check := page131072_check b hb
  unfold page131072 at check
  have v := List.all_eq_true.mp (List.all_eq_true.mp check t ht) _ mem
  rw [rep] at v
  obtain ⟨k, found⟩ := terminalWithin_sound v
  exact avoids k found

/-- Transport a positive Collatz growth window at any integer floor through
a pair of adjacent rational bounds. No logarithms or exponent table are trusted. -/
theorem floor_growth_farey_transfer
    {L q K A B C D : Nat} (qpos : 0 < q) (bpos : 0 < B) (dpos : 0 < D)
    (strict : 3 ^ q < 2 ^ K) (growth : 2 ^ K * L ^ q ≤ (3 * L + 1) ^ q)
    (low : 2 ^ A ≤ 3 ^ B) (high : (3 * L + 1) ^ D < 2 ^ C * L ^ D)
    (adjacent : B * C = D * A + 1) : B + D ≤ q ∧ A*q < B*K ∧ D*K < C*q := by
  have lo : A*q < B*K := by
    have pow1 := Nat.pow_le_pow_left low q
    have pow2 := Nat.pow_lt_pow_left strict (by omega : B ≠ 0)
    have chain : (2 : Nat)^(A*q) < 2^(B*K) := by
      calc
        (2 : Nat)^(A*q) = (2^A)^q := pow_mul _ _ _
        _ ≤ ((3 : Nat)^B)^q := pow1
        _ = ((3 : Nat)^q)^B := by rw [← pow_mul, ← pow_mul, Nat.mul_comm B q]
        _ < (2^K)^B := pow2
        _ = 2^(B*K) := by rw [← pow_mul, Nat.mul_comm K B]
    by_contra! le
    exact (Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) le)) chain
  have hi : D*K < C*q := by
    have pow1 := Nat.pow_le_pow_left growth D
    have pow2 := Nat.pow_lt_pow_left high (by omega : q ≠ 0)
    have cancel : (2 : Nat)^(D*K) * L^(D*q) < 2^(C*q) * L^(D*q) := by
      calc
        (2 : Nat)^(D*K) * L^(D*q) = (2^K * L^q)^D := by
          rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm D K, Nat.mul_comm D q]
        _ ≤ ((3*L+1)^q)^D := pow1
        _ = ((3*L+1)^D)^q := by rw [← pow_mul, ← pow_mul, Nat.mul_comm q D]
        _ < (2^C * L^D)^q := pow2
        _ = 2^(C*q) * L^(D*q) := by rw [mul_pow, pow_mul, pow_mul]
    have chain := Nat.lt_of_mul_lt_mul_right cancel
    by_contra! le
    exact (Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) le)) chain
  have gap : D*(A*q+1)+B ≤ B*(C*q) := by
    calc
      _ ≤ D*(B*K)+B :=
        Nat.add_le_add_right (Nat.mul_le_mul_left D (Nat.succ_le_of_lt lo)) _
      _ = B*(D*K+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left B (Nat.succ_le_of_lt hi)
  rw [show D*(A*q+1)+B = (D*A)*q+(B+D) by ring,
    show B*(C*q) = (D*A)*q+q by rw [← Nat.mul_assoc, adjacent, Nat.add_mul, one_mul]] at gap
  exact ⟨by omega, lo, hi⟩

set_option exponentiation.threshold 21000 in
/-- This arithmetic illustration assumes the floor: it does not establish
that a hypothetical cycle stays above it. -/
theorem floor330750_conditional_clock {q K : Nat} (qpos : 0 < q)
    (strict : 3 ^ q < 2 ^ K) (growth : 2^K * 330750^q ≤ 992251^q) :
    1636 ≤ q ∧ 2593 ≤ K := by
  obtain ⟨qbig, lo, _⟩ := floor_growth_farey_transfer
    (L := 330750) (A := 1054) (B := 665) (C := 1539) (D := 971)
    qpos (by decide) (by decide) strict growth (by decide) (by decide) (by decide)
  exact ⟨qbig, by omega⟩

/-- The growth inequality at a positive clock is impossible with zero odd
steps: it would require `2^K ≤ 1`. -/
private theorem oddClock_pos_of_growth {L q K : Nat}
    (kp : 0 < K) (growth : 2^K * L^q ≤ (3*L+1)^q) : 0 < q := by
  by_contra! nq
  have q0 : q = 0 := by omega
  have lower : (2 : Nat)^1 ≤ 2^K := Nat.pow_le_pow_right (by decide) (by omega)
  simp [q0] at growth
  simp at lower
  omega

set_option exponentiation.threshold 6500 in
/-- The special adjacent window for the first enlarged floor. -/
theorem floor131072_farey_clock {q K : Nat} (kp : 0 < K)
    (strict : 3^q < 2^K) (growth : 2^K * 131072^q ≤ 393217^q) :
    971 ≤ q ∧ 1539 ≤ K := by
  obtain ⟨big, lo, _⟩ := floor_growth_farey_transfer
    (L := 131072) (A := 1054) (B := 665) (C := 485) (D := 306)
    (oddClock_pos_of_growth (L := 131072) kp growth) (by decide) (by decide)
    strict growth (by decide) (by decide) (by decide)
  exact ⟨big, by omega⟩

/-- The screened floor lifts the respective odd and accelerated clocks
to 971 and 1539; their sum is the standard clock. -/
theorem forward_nonterminal_return_screened_clock_bounds_2510 {x K : Nat}
    (xp : 0 < x) (kp : 0 < K) (closed : TcIter K x = x)
    (avoids : ∀ j < K, TcIter j x ≠ 1) :
    971 ≤ adaptiveRawOrderClock x K - K ∧ 1539 ≤ K := by
  have no (j : Nat) : TcIter j x ≠ 1 := by
    rw [forward_track_index_mod kp closed j]
    exact avoids _ (Nat.mod_lt j kp)
  obtain ⟨y,i,yi,_,least,bound⟩ := forward_closed_minimum closed
  have pos : 0 < y := by
    rw [← yi,TcIter_eq_citer]
    exact CycleMinimal.citer_pos x xp _
  have fy := forward_minimum_avoiding_one_floor131072 pos least
    (fun j ↦ by rw [← yi,← TcIter_add_bridge]; exact no (i+j))
  have floor (j : Nat) : 131072 ≤ TcIter j x := fy.trans (bound j)
  let q := oddCount K x
  have strict : 3^q < 2^K := forward_return_odd_ratio_subcritical xp kp closed
  have growth : 2^K * 131072^q ≤ 393217^q := by
    have h := forward_oddCount_upper_of_floor (fun j (_ : j < K) ↦ floor j)
    rw [closed] at h
    exact Nat.le_of_mul_le_mul_right h xp
  obtain ⟨big, long⟩ := floor131072_farey_clock kp strict growth
  rw [adaptiveRawOrderClock_eq,Nat.add_sub_cancel_left]
  exact ⟨big,long⟩


private def dropsWithin (fuel low x : Nat) : Bool :=
  if x < low then true else
  match fuel with
  | 0 => false
  | k+1 => dropsWithin k low (Tc x)

private theorem dropsWithin_sound {fuel low x : Nat} (h : dropsWithin fuel low x = true) :
    ∃ j, TcIter j x < low := by
  induction fuel generalizing x with
  | zero =>
    by_cases hx : x < low
    · exact ⟨0, hx⟩
    · simp [dropsWithin, hx] at h
  | succ fuel ih =>
    by_cases hx : x < low
    · exact ⟨0, hx⟩
    · have next : dropsWithin fuel low (Tc x) = true := by simpa [dropsWithin, hx] using h
      obtain ⟨j, drop⟩ := ih next
      exact ⟨1+j, by rw [TcIter_add_bridge]; exact drop⟩

private def page330752 (p : Nat) : Bool :=
  (List.range 60).all fun t => seatMinimumResidues8.all fun r =>
    let x := 256 * (512 + 60 * p + t) + r
    dropsWithin 164 x x

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem page330752_check (p : Nat) (hp : p < 13) : page330752 p = true := by
  interval_cases p <;> decide +kernel

theorem forward_minimum_avoiding_one_floor330752 {y : Nat}
    (pos : 0 < y) (least : ∀ j, y ≤ TcIter j y) (avoids : ∀ j, TcIter j y ≠ 1) :
    330752 ≤ y := by
  by_contra! top
  have low := forward_minimum_avoiding_one_floor131072 pos least avoids
  have mem := seatMinimumResidues8_necessary (by omega : 256 ≤ y) least
  let i := y / 256 - 512
  let p := i / 60
  let t := i % 60
  have hp : p < 13 := by dsimp [p, i]; omega
  have ht : t ∈ List.range 60 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have eq := Nat.mod_add_div i 60
  have hy := Nat.mod_add_div y 256
  have rep : 256 * (512 + 60 * p + t) + y % 256 = y := by
    change t + 60 * p = i at eq
    dsimp [i] at eq
    omega
  have all := page330752_check p hp
  unfold page330752 at all
  have h := List.all_eq_true.mp (List.all_eq_true.mp all t ht) _ mem
  change dropsWithin 164 (256 * (512 + 60*p + t) + y%256) (256 * (512 + 60*p + t) + y%256) = true at h
  rw [rep] at h
  obtain ⟨j, drop⟩ := dropsWithin_sound h
  exact (Nat.not_lt_of_ge (least j)) drop

/-- The new screen checks first strict descents, not full paths to one.
The weaker floor 330750 already suffices for the adjacent window. -/
theorem forward_nonterminal_return_screened_clock_bounds_4229 {x K : Nat}
    (xp : 0 < x) (kp : 0 < K) (closed : TcIter K x = x)
    (avoids : ∀ j < K, TcIter j x ≠ 1) :
    1636 ≤ adaptiveRawOrderClock x K - K ∧ 2593 ≤ K := by
  have no (j : Nat) : TcIter j x ≠ 1 := by
    rw [forward_track_index_mod kp closed j]
    exact avoids _ (Nat.mod_lt j kp)
  obtain ⟨y,i,yi,_,least,bound⟩ := forward_closed_minimum closed
  have pos : 0 < y := by
    rw [← yi,TcIter_eq_citer]
    exact CycleMinimal.citer_pos x xp _
  have fy := forward_minimum_avoiding_one_floor330752 pos least
    (fun j ↦ by rw [← yi,← TcIter_add_bridge]; exact no (i+j))
  have floor (j : Nat) : 330750 ≤ TcIter j x := (by decide : 330750 ≤ 330752).trans (fy.trans (bound j))
  let q := oddCount K x
  have strict : 3^q < 2^K := forward_return_odd_ratio_subcritical xp kp closed
  have growth : 2^K * 330750^q ≤ 992251^q := by
    have h := forward_oddCount_upper_of_floor (fun j (_ : j < K) ↦ floor j)
    rw [closed] at h
    exact Nat.le_of_mul_le_mul_right h xp
  obtain ⟨big, long⟩ := floor330750_conditional_clock (oddClock_pos_of_growth (L := 330750) kp growth) strict growth
  rw [adaptiveRawOrderClock_eq,Nat.add_sub_cancel_left]
  exact ⟨big,long⟩


end ChainReading

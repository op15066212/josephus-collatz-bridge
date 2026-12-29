import ForwardSeatPrefixCount
import CycleWordActualWindow

/-! An entire family of bounded-run noncontracting seat words. A
diagonal choice excludes all natural starts, with no long odd runs. -/
namespace ChainReading
open Accelerated
open _root_.JosephusCircleRecovery.CycleWordActualWindow

private def seatBalancedBit (b : Bool) (i : ℕ) : Bool :=
  decide (i<3) || (if b then i==3 else i==4)

private def seatBalancedCount (b : Bool) : ℕ → ℕ
  | 0 => 0
  | i+1 => seatBalancedCount b i + (if seatBalancedBit b i then 1 else 0)

private theorem seatBalancedCount_safe : ∀ b : Bool, ∀ i : Fin 7,
    2^i.val ≤ 3^seatBalancedCount b i.val := by decide +kernel

/-- After the given stem, choose independently between 111100 and
111010. Both have noncontractive prefixes and the same full gain. -/
def seatBalancedWord (k r : ℕ) (b : ℕ → Bool) (i : ℕ) : Bool :=
  if i<k then TcIter i r%2 == 1
  else seatBalancedBit (b ((i-k)/6)) ((i-k)%6)

private theorem seatBalancedWord_block (k r : ℕ) (b : ℕ → Bool) (n i : ℕ) (hi : i<6) :
    seatBalancedWord k r b (k+6*n+i) = seatBalancedBit (b n) i := by
  unfold seatBalancedWord
  have a : ¬ k+6*n+i < k := by omega
  have e : k+6*n+i-k = 6*n+i := by omega
  have div : (6*n+i)/6=n := by omega
  have rem : (6*n+i)%6=i := by omega
  rw [ite_eq_right a,e,div,rem]

/-- The block choices are recoverable from the seat word. -/
theorem seatBalancedWord_injective (k r : ℕ) :
    Function.Injective (seatBalancedWord k r) := by
  intro b c h
  funext n
  have eq := congrFun h (k+6*n+3)
  rw [seatBalancedWord_block k r b n 3 (by decide),
      seatBalancedWord_block k r c n 3 (by decide)] at eq
  simpa [seatBalancedBit] using eq

private theorem seat_odd_count_congr {x y j : ℕ} (word : SameForwardParity x y j) :
    oddCount j x = oddCount j y := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [oddCount_succ,oddCount_succ,word j (Nat.lt_succ_self j)]
    exact congrArg (· + _) (ih (fun l hl ↦ word l (by omega)))

private theorem seatBalancedWord_count {k r N x : ℕ} {b : ℕ → Bool}
    (word : ∀ i<N, TcIter i x%2 = (if seatBalancedWord k r b i then 1 else 0))
    (n t : ℕ) (ht : t≤6) (hN : k+6*n+t≤N) :
    oddCount (k+6*n+t) x = oddCount (k+6*n) x + seatBalancedCount (b n) t := by
  induction t with
  | zero => simp [seatBalancedCount]
  | succ t ih =>
    rw [Nat.add_succ,oddCount_succ,word _ (by omega),
        seatBalancedWord_block k r b n t (by omega),seatBalancedCount,ih (by omega) (by omega)]
    cases seatBalancedBit (b n) t <;> simp [Nat.add_assoc]

/-- At every finite depth the canonical residue has no contractive
prefix, for every sequence of block choices. -/
theorem seatBalancedWord_prefix_safe {k r : ℕ} (initial : seatPrefixSafe k r)
    (b : ℕ → Bool) (N : ℕ) : seatPrefixSafe N (seatWordRepresentative (seatBalancedWord k r b) N) := by
  let w := seatBalancedWord k r b
  let x := seatWordRepresentative w N
  have word := (seatWordRepresentative_spec w N).2
  change ∀ j≤N, 2^j ≤ 3^oddCount j x
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hN
    by_cases stem : j≤k
    · have same : SameForwardParity x r j := by
        intro i hi
        rw [word i (by omega)]
        have e : i<k := by omega
        simp only [w,seatBalancedWord,ite_eq_left e,beq_iff_eq]
        have two := Nat.mod_lt (TcIter i r) (by decide : 0<2)
        split <;> omega
      rw [seat_odd_count_congr same]
      exact initial j stem
    · let n := (j-k-1)/6
      let t := (j-k-1)%6+1
      have e : k+6*n+t=j := by dsimp [n,t]; omega
      have t6 : t≤6 := by dsimp [t]; omega
      have base : 2^(k+6*n) ≤ 3^oddCount (k+6*n) x := ih _ (by dsimp [t] at e; omega) (by omega)
      have cnt := seatBalancedWord_count word n t t6 (by omega : k+6*n+t≤N)
      calc
        _ = 2^(k+6*n)*2^t := by rw [← pow_add,e]
        _ ≤ 3^oddCount (k+6*n) x * 3^seatBalancedCount (b n) t :=
          Nat.mul_le_mul base (seatBalancedCount_safe (b n) ⟨t,by omega⟩)
        _ = _ := by rw [← pow_add,← cnt,e]

/-- Each entire block contributes four odd steps, independent of
the choice; the coefficient is multiplied by 81/64 per block. -/
theorem seatBalancedWord_boundary_oddCount (k r : ℕ) (b : ℕ → Bool) (n : ℕ) :
    let x := seatWordRepresentative (seatBalancedWord k r b) (k+6*n)
    oddCount (k+6*n) x = oddCount k r+4*n := by
  intro x
  have word := (seatWordRepresentative_spec (seatBalancedWord k r b) (k+6*n)).2
  have stem : SameForwardParity x r k := by
    intro i hi
    rw [word i (by omega)]
    simp only [seatBalancedWord,ite_eq_left hi,beq_iff_eq]
    have two := Nat.mod_lt (TcIter i r) (by decide : 0<2)
    split <;> omega
  have cnt (m : ℕ) (hm : m≤n) : oddCount (k+6*m) x = oddCount k r+4*m := by
    induction m with
    | zero => simpa using seat_odd_count_congr stem
    | succ m ih =>
      have eq : k+6*(m+1)=k+6*m+6 := by omega
      have full (c : Bool) : seatBalancedCount c 6=4 := by cases c <;> decide
      rw [eq,seatBalancedWord_count word m 6 (by decide) (by omega),full,ih (by omega)]
      omega
  exact cnt n le_rfl

/-- Canonical starts form a compatible residue system at all depths. -/
theorem seatBalancedWord_residue_compatible (k r : ℕ) (b : ℕ → Bool) {M N : ℕ} (h : M≤N) :
    seatWordRepresentative (seatBalancedWord k r b) N % 2^M =
      seatWordRepresentative (seatBalancedWord k r b) M := by
  apply seatWordRepresentative_mod_of_prefix
  intro i hi
  exact (seatWordRepresentative_spec _ N).2 i (hi.trans_le h)

/-- Every five consecutive symbols in the tail contain an even step. -/
theorem seatBalancedWord_even_within_five (k r : ℕ) (b : ℕ → Bool) {j : ℕ} (tail : k≤j) :
    ∃ i<5, seatBalancedWord k r b (j+i) = false := by
  let n := (j-k)/6
  let t := (j-k)%6
  have e : j=k+6*n+t := by dsimp [n,t]; omega
  have h : t<6 := by dsimp [t]; omega
  by_cases zero : t=0
  · have base : j=k+6*n := by omega
    cases bit : b n
    · refine ⟨3,by decide,?_⟩
      rw [base,seatBalancedWord_block k r b n 3 (by decide),bit]
      decide
    · refine ⟨4,by decide,?_⟩
      rw [base,seatBalancedWord_block k r b n 4 (by decide),bit]
      decide
  · refine ⟨5-t,by omega,?_⟩
    have target : j+(5-t)=k+6*n+5 := by omega
    rw [target,seatBalancedWord_block k r b n 5 (by decide)]
    cases b n <;> decide

/-- Pick block n to disagree with the natural start n at its third
zero-based position. This does not change the block's gain. -/
def seatDiagonalBalancedChoice (k : ℕ) (n : ℕ) : Bool :=
  TcIter (k+6*n+3) n%2 == 0

theorem seatBalancedWord_diagonal_excludes (k r x : ℕ) :
    ∃ i, TcIter i x%2 ≠ (if seatBalancedWord k r (seatDiagonalBalancedChoice k) i then 1 else 0) := by
  refine ⟨k+6*x+3,?_⟩
  rw [seatBalancedWord_block k r (seatDiagonalBalancedChoice k) x 3 (by decide)]
  have bit (b : Bool) : seatBalancedBit b 3=b := by cases b <;> decide
  rw [bit]
  simp only [seatDiagonalBalancedChoice,beq_iff_eq]
  have two := Nat.mod_lt (TcIter (k+6*x+3) x) (by decide : 0<2)
  split <;> omega

/-- Each finite stage has arbitrarily high actual no-drop starts
even when the complete infinite word has no natural start. -/
theorem seatBalancedWord_large_lifts {k r : ℕ} (initial : seatPrefixSafe k r)
    (b : ℕ → Bool) (N t : ℕ) (large : N≤3*t) :
    let x := seatWordRepresentative (seatBalancedWord k r b) N+2^N*t
    ∀ j≤N, x ≤ TcIter j x :=
  (seat_window_stable_lifts _ _ _ large).mpr (seatBalancedWord_prefix_safe initial b N)

/-- No uniform finite prefix forces a decrease: above any threshold H,
one can choose a positive start that does not decrease for the first N Tc steps.
This is a finite-prefix obstruction only; it asserts no infinite nondecreasing orbit. -/
theorem no_uniform_noncontracting_horizon :
    ∀ N H : ℕ, ∃ x, H≤x ∧ 0<x ∧ ∀ j≤N, x≤TcIter j x := by
  intro N H
  let b : ℕ → Bool := fun _ => false
  have initial : seatPrefixSafe 0 0 := by
    intro j hj
    have : j=0 := by omega
    subst j
    simp [oddCount]
  let t := N+H+1
  let x := seatWordRepresentative (seatBalancedWord 0 0 b) N + 2^N*t
  refine ⟨x, ?_, ?_, ?_⟩
  · have hp : 1≤2^N := Nat.one_le_pow N 2 (by decide)
    have hm : H≤2^N*t := by
      have ht : H≤t := by dsimp [t]; omega
      calc
        H ≤ 1*t := by simpa only [one_mul] using ht
        _ ≤ 2^N*t := Nat.mul_le_mul_right t hp
    dsimp [x]
    omega
  · dsimp [x]
    positivity
  · dsimp [x,t]
    exact seatBalancedWord_large_lifts initial b N (N+H+1) (by omega)

/-- The same absence of a uniform finite noncontracting horizon holds in
the standard Collatz clock, by the exact Tc-to-citer prefix transfer. -/
theorem no_uniform_standard_noncontracting_horizon :
    ∀ N H : ℕ, ∃ x, H≤x ∧ 0<x ∧
      ∀ t≤N, x≤CollatzIterate.citer t x := by
  intro N H
  obtain ⟨x,hx,pos,hacc⟩ := no_uniform_noncontracting_horizon N H
  exact ⟨x,hx,pos, accelerated_prefix_noncontractive_implies_standard_prefix hacc⟩

end ChainReading

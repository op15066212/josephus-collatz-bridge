import ForwardSeatWords
import ForwardSeatCycleBound

/-! Exact first-descent thresholds within a fixed binary input class.
This concerns a prescribed finite horizon, not eventual descent. -/
namespace ChainReading
open Accelerated

/-- For a fixed full prefix class, return the least lift index that drops
at its endpoint. None means that no lift drops at that endpoint. -/
def seatEndpointDescentThreshold (r K : ℕ) : Option ℕ :=
  let a := 2^K
  let b := 3^oddCount K r
  let y := TcIter K r
  if b < a then
    some (if y < r then 0 else (y-r)/(a-b)+1)
  else none

/-- A return word whose slope is at least one cannot decrease any
nonnegative height. -/
private theorem seat_noncontracting_no_drop {r K : ℕ}
    (gain : 2^K ≤ 3^oddCount K r) : r ≤ TcIter K r := by
  have h := (reverseHistory_oddCount_bound K r).1
  exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right r gain).trans h) (by positivity)

theorem seatEndpointDescentThreshold_spec (r K t : ℕ) :
    TcIter K (r+2^K*t) < r+2^K*t ↔
      ∃ m, seatEndpointDescentThreshold r K = some m ∧ m ≤ t := by
  let a := 2^K
  let b := 3^oddCount K r
  let y := TcIter K r
  rw [(forward_shift_word_affine r K t).2.2]
  change y+b*t < r+a*t ↔ _
  unfold seatEndpointDescentThreshold
  change _ ↔ ∃ m, (if b<a then some (if y<r then 0 else (y-r)/(a-b)+1) else none) = some m ∧ m ≤ t
  by_cases gap : b<a
  · rw [ite_eq_left gap]
    have eq : a*t = (a-b)*t+b*t := by rw [← Nat.add_mul,Nat.sub_add_cancel gap.le]
    rw [eq]
    have dp : 0 < a-b := by omega
    by_cases drop : y<r
    · rw [ite_eq_left drop]
      exact ⟨fun _ ↦ ⟨0,rfl,Nat.zero_le _⟩,fun _ ↦ by omega⟩
    · rw [ite_eq_right drop]
      have h : y+b*t < r+((a-b)*t+b*t) ↔ (y-r)/(a-b)+1 ≤ t := by
        rw [← Nat.lt_iff_add_one_le,Nat.div_lt_iff_lt_mul dp,mul_comm t]
        omega
      rw [h]
      constructor
      · exact fun le ↦ ⟨_,rfl,le⟩
      · rintro ⟨m,e,le⟩
        exact (Option.some.inj e).symm ▸ le
  · rw [ite_eq_right gap]
    have le : a ≤ b := by omega
    have no : r ≤ y := seat_noncontracting_no_drop le
    have scaled := Nat.mul_le_mul_right t le
    constructor
    · intro h
      omega
    · rintro ⟨m,e,_⟩
      cases e

/-- In a finite prefix of an entire lifted word, smaller horizons use
the same lift with a rescaled increment. -/
theorem seatPrefixLift_descent_iff {r K j t : ℕ} (hj : j ≤ K) :
    TcIter j (r+2^K*t) < r+2^K*t ↔
      ∃ m, seatEndpointDescentThreshold r j = some m ∧ m ≤ 2^(K-j)*t := by
  have eq : 2^j*(2^(K-j)*t) = 2^K*t := by
    rw [← mul_assoc,← pow_add,Nat.add_sub_cancel' hj]
  simpa only [eq] using seatEndpointDescentThreshold_spec r j (2^(K-j)*t)

/-- If one lift drops at a given prefix, every larger lift in the
same residue class drops at that prefix too. -/
theorem seatPrefixLift_descent_monotone {r K j t u : ℕ} (hj : j ≤ K) (le : t ≤ u)
    (drop : TcIter j (r+2^K*t) < r+2^K*t) :
    TcIter j (r+2^K*u) < r+2^K*u := by
  obtain ⟨m,e,h⟩ := (seatPrefixLift_descent_iff hj).mp drop
  exact (seatPrefixLift_descent_iff hj).mpr ⟨m,e,h.trans (Nat.mul_le_mul_left _ le)⟩

/-- At depth five, the same parity word can be rising at its base
and decreasing at its first lifted start. -/
theorem seatEndpointDescentThreshold_example :
    seatEndpointDescentThreshold 1 5 = some 1 ∧
      TcIter 5 1 = 2 ∧ TcIter 5 33 = 29 ∧
      (∀ t : ℕ, TcIter 5 (1+32*t) < 1+32*t ↔ 1 ≤ t) := by
  refine ⟨by decide,by decide,by decide,fun t ↦ ?_⟩
  have e : seatEndpointDescentThreshold 1 5 = some 1 := by decide
  have h := seatEndpointDescentThreshold_spec 1 5 t
  rw [e,show (2:ℕ)^5 = 32 by decide] at h
  rw [h]
  constructor
  · rintro ⟨m,h,le⟩
    have eq : 1 = m := Option.some.inj h
    rw [eq]
    exact le
  · exact fun le ↦ ⟨1,rfl,le⟩

/-- Take the least of the lift thresholds offered by all prefixes up
to K. For prefix j, round the threshold up after dividing it by the
lift increment 2^(K-j). -/
def seatWindowDescentThreshold (r K : ℕ) : Option ℕ :=
  (List.range K).foldl (fun best i ↦
    match seatEndpointDescentThreshold r (i+1) with
    | none => best
    | some m =>
      let step := 2^(K-(i+1))
      let t := (m+step-1)/step
      match best with
      | none => some t
      | some v => some (min v t)) none

private theorem seat_window_fold_spec (r K : ℕ) (indices : List ℕ) (best : Option ℕ) (t : ℕ) :
    (∃ m, (indices.foldl (fun best i ↦
      match seatEndpointDescentThreshold r (i+1) with
      | none => best
      | some m =>
        let step := 2^(K-(i+1))
        let v := (m+step-1)/step
        match best with
        | none => some v
        | some a => some (min a v)) best) = some m ∧ m ≤ t) ↔
      (∃ m, best = some m ∧ m ≤ t) ∨
      ∃ i ∈ indices, ∃ m, seatEndpointDescentThreshold r (i+1) = some m ∧
        m ≤ 2^(K-(i+1))*t := by
  induction indices generalizing best with
  | nil => simp
  | cons i is ih =>
    rw [List.foldl_cons,ih]
    have ceil (m : ℕ) : (m+2^(K-(i+1))-1)/2^(K-(i+1)) ≤ t ↔
        m ≤ 2^(K-(i+1))*t := by
      let s : ℕ := 2^(K-(i+1))
      have pos : 0 < s := by dsimp [s]; positivity
      change (m+s-1)/s ≤ t ↔ m ≤ s*t
      rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul pos, Nat.succ_mul,mul_comm t s]
      omega
    let P (j : ℕ) :=
      ∃ m, seatEndpointDescentThreshold r (j+1) = some m ∧ m ≤ 2^(K-(j+1))*t
    have mem : (∃ j ∈ i::is, P j) ↔ P i ∨ ∃ j ∈ is, P j := by
      constructor
      · rintro ⟨j,h,p⟩
        rcases List.mem_cons.mp h with eq | h
        · exact Or.inl (eq ▸ p)
        · exact Or.inr ⟨j,h,p⟩
      · rintro (p | ⟨j,h,p⟩)
        · exact ⟨i,List.mem_cons_self,p⟩
        · exact ⟨j,List.mem_cons_of_mem _ h,p⟩
    change (_ ∨ ∃ j ∈ is, P j) ↔ (_ ∨ ∃ j ∈ i::is, P j)
    rw [mem]
    cases ht : seatEndpointDescentThreshold r (i+1) with
    | none => simp [P,ht]
    | some m =>
      cases best <;> simp [P,ht,ceil,min_le_iff,or_assoc]

/-- The window threshold is exact for hitting a strict descent at
some time in 1,...,K. The empty window always returns none. -/
theorem seatWindowDescentThreshold_spec (r K t : ℕ) :
    (∃ j, 0 < j ∧ j ≤ K ∧ TcIter j (r+2^K*t) < r+2^K*t) ↔
      ∃ m, seatWindowDescentThreshold r K = some m ∧ m ≤ t := by
  unfold seatWindowDescentThreshold
  rw [seat_window_fold_spec]
  simp only [reduceCtorEq,false_and,exists_false,false_or,List.mem_range]
  constructor
  · rintro ⟨j,hj,hK,h⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact ⟨i,by omega,(seatPrefixLift_descent_iff hK).mp h⟩
  · rintro ⟨i,hi,h⟩
    have le : i+1 ≤ K := by omega
    exact ⟨i+1,by omega,le,(seatPrefixLift_descent_iff le).mpr h⟩

/-- At eight rounds the earlier 19-class mask is exact, not just a
necessary filter: every retained class has no descent within eight
rounds, while every excluded class drops for every positive lift. -/
theorem seatMinimumResidues8_iff_no_lift_descent {r t : ℕ} (hr : r < 256) (ht : 0 < t) :
    r ∈ seatMinimumResidues8 ↔
      ∀ j ≤ 8, r+256*t ≤ TcIter j (r+256*t) := by
  have h : ∀ a : Fin 256, if a.val ∈ seatMinimumResidues8 then
      seatWindowDescentThreshold a.val 8 = none else
      seatWindowDescentThreshold a.val 8 = some 0 ∨ seatWindowDescentThreshold a.val 8 = some 1 := by
    decide +kernel
  have c := h ⟨r,hr⟩
  change (if r ∈ seatMinimumResidues8 then _ else _) at c
  have spec := seatWindowDescentThreshold_spec r 8 t
  rw [show (2:ℕ)^8 = 256 by decide] at spec
  constructor
  · intro mem j hj
    by_contra! drop
    have jp : 0 < j := by
      by_contra! z
      have eq : j = 0 := by omega
      simp [eq,TcIter] at drop
    obtain ⟨m,e,_⟩ := spec.mp ⟨j,jp,hj,drop⟩
    rw [ite_eq_left mem,e] at c
    cases c
  · intro no
    by_contra mem
    rw [ite_eq_right mem] at c
    obtain ⟨j,_,jK,drop⟩ := spec.mpr (c.elim (fun e ↦ ⟨0,e,by omega⟩) (fun e ↦ ⟨1,e,by omega⟩))
    exact (Nat.not_lt_of_ge (no j jK)) drop

end ChainReading

import SyracuseLedger
import ForwardSeatWords

/-! The exact integer chart behind the index ledger: a band number
and an in-band offset. The retained offset, not the ledger alone,
allows the dynamics to be read in both directions. -/
namespace JosephusOrbitChart
open OW Accelerated MixedGap

/-- The band is numbered by its lower wall; the ledger index is band+1.
The chart is for positive natural starts, hence its doubled height
is positive and even. -/
@[ext] structure State where
  band : ℕ
  offset : ℕ
  upper : D 3 band + offset < D 3 (band+1)
  even : (D 3 band + offset)%2=0

def State.doubled (c : State) : ℕ := D 3 c.band + c.offset

theorem State.doubled_pos (c : State) : 0<c.doubled :=
  lt_of_lt_of_le (D_pos 3 (by decide) c.band) (Nat.le_add_right _ _)

def height (c : State) : ℕ := c.doubled/2

theorem twice_height (c : State) : 2*height c=c.doubled := by
  have even : c.doubled%2=0 := c.even
  unfold height
  omega

theorem height_pos (c : State) : 0<height c := by
  have h := c.doubled_pos
  have eq := twice_height c
  omega

/-- The first strict upper wall of a positive doubled height. -/
def chart (x : ℕ) (hx : 0<x) : State := by
  let i := dfind 3 (2*x)
  have ip : 0 < i := by
    have hi : 2*x < D 3 i := dfind_spec 3 (2*x) (by decide)
    by_contra! z
    have e : i=0 := by omega
    rw [e] at hi
    change 2*x<1 at hi
    omega
  have low := dfind_min 3 (2*x) (i-1) (by omega)
  have up : 2*x < D 3 i := dfind_spec 3 (2*x) (by decide)
  have e : i-1+1=i := by omega
  refine ⟨i-1,2*x-D 3 (i-1),?_,?_⟩
  · rw [e]
    omega
  · omega

theorem chart_doubled (x : ℕ) (hx : 0<x) : (chart x hx).doubled = 2*x := by
  have hi : 2*x < D 3 (dfind 3 (2*x)) := dfind_spec 3 (2*x) (by decide)
  have hpos : 0 < dfind 3 (2*x) := by
    by_contra! h
    have eq : dfind 3 (2*x)=0 := by omega
    rw [eq] at hi
    change 2*x<1 at hi
    omega
  have low := dfind_min 3 (2*x) (dfind 3 (2*x)-1) (by omega)
  change D 3 (dfind 3 (2*x)-1)+(2*x-D 3 (dfind 3 (2*x)-1)) = 2*x
  omega

theorem height_chart (x : ℕ) (hx : 0<x) : height (chart x hx)=x := by
  unfold height
  rw [chart_doubled]
  omega

theorem index_eq (c : State) : dfind 3 (2*height c)=c.band+1 := by
  rw [twice_height]
  have up : c.doubled < D 3 (c.band+1) := c.upper
  have low : D 3 c.band ≤ c.doubled := Nat.le_add_right _ _
  apply Nat.le_antisymm
  · by_contra! h
    exact (Nat.not_lt_of_ge (dfind_min 3 c.doubled (c.band+1) h)) up
  · by_contra! h
    have le : dfind 3 c.doubled ≤ c.band := by omega
    have mono : D 3 (dfind 3 c.doubled) ≤ D 3 c.band := by
      obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le le
      rw [e]
      exact D_mono_iter 3 (by decide) _ d
    exact (Nat.not_lt_of_ge (mono.trans low)) (dfind_spec 3 c.doubled (by decide))

theorem chart_height (c : State) : chart (height c) (height_pos c)=c := by
  apply State.ext
  · change dfind 3 (2*height c)-1=c.band
    rw [index_eq]
    omega
  · change 2*height c-D 3 (dfind 3 (2*height c)-1)=c.offset
    rw [index_eq,twice_height]
    simp [State.doubled]

/-- Both inverse laws hold, with no convergence assumption. -/
def equivalence : {x : ℕ // 0<x} ≃ State where
  toFun x := chart x.val x.property
  invFun c := ⟨height c,height_pos c⟩
  left_inv x := Subtype.ext (height_chart x.val x.property)
  right_inv := chart_height

private theorem tc_pos {x : ℕ} (hx : 0<x) : 0<Tc x := by
  unfold Tc
  split <;> omega

def step (c : State) : State := chart (Tc (height c)) (tc_pos (height_pos c))

/-- The update on doubled height, computed without losing the low bits. -/
def update (n : ℕ) : ℕ := if n%4=0 then n/2 else (3*n+2)/2

theorem step_doubled (c : State) : (step c).doubled = update c.doubled := by
  rw [step,chart_doubled,← twice_height c]
  unfold update Tc
  by_cases h : height c % 2=0
  · rw [ite_eq_left h,ite_eq_left (by omega : (2*height c)%4=0)]
    omega
  · rw [ite_eq_right h,ite_eq_right (by omega : (2*height c)%4≠0)]
    omega

theorem height_step (c : State) : height (step c)=Tc (height c) :=
  height_chart _ _

theorem iterate_height (c : State) (n : ℕ) :
    height (step^[n] c) = TcIter n (height c) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',height_step,TcIter_succ,ih]

/-- Meetings at any two accelerated times (including unequal times)
are preserved and reflected. The index alone cannot give this law. -/
theorem meeting_iff (c d : State) (m n : ℕ) :
    step^[m] c = step^[n] d ↔ TcIter m (height c) = TcIter n (height d) := by
  rw [← iterate_height,← iterate_height]
  constructor
  · exact congrArg height
  · intro eq
    simpa only [Equiv.apply_symm_apply] using congrArg equivalence (Subtype.ext eq :
      equivalence.symm (step^[m] c)=equivalence.symm (step^[n] d))

/-- Exact overlap of the index ledger with the lossless chart.
The counts use the same accelerated clock (o+s) as the chart. -/
theorem ledger {c d : State} {o s : ℕ} (path : Walk (height c) o s (height d)) :
    (d.band+1)+2*s = (c.band+1)+o+OrbitMass.resets (o+s) (height c) := by
  simpa only [index_eq] using OrbitMass.index_balance path (height_pos c)

theorem path_glue (c : State) (m n : ℕ) :
    step^[m+n] c = step^[n] (step^[m] c) := by
  rw [Nat.add_comm m n,Function.iterate_add_apply]

/-- The positive inverse fibre is exactly a mandatory halving
predecessor and, on one residue class, a second odd predecessor.
The formula operates on chart data alone. -/
theorem step_preimage_iff (c d : State) :
    step c=d ↔ c.doubled=2*d.doubled ∨
      (d.doubled%6=4 ∧ c.doubled=(2*d.doubled-2)/3) := by
  have inj : Function.Injective State.doubled := by
    intro x y eq
    have same : height x=height y := congrArg (· / 2) eq
    simpa only [chart_height] using congrArg (fun u : {x : ℕ // 0<x} ↦ chart u.val u.property)
      (Subtype.ext same : (⟨height x,height_pos x⟩ : {x : ℕ // 0<x})=⟨height y,height_pos y⟩)
  rw [← inj.eq_iff,step_doubled]
  have ec : c.doubled%2=0 := c.even
  have ed : d.doubled%2=0 := d.even
  have pd := d.doubled_pos
  unfold update
  by_cases h : c.doubled%4=0
  · rw [ite_eq_left h]
    omega
  · rw [ite_eq_right h]
    omega

/-- A level index alone loses enough information that two starts
with the same index can separate after one step. -/
theorem index_only_loses_successor :
    dfind 3 (2*4)=dfind 3 (2*5) ∧
    dfind 3 (2*Tc 4)≠dfind 3 (2*Tc 5) := by decide +kernel

open ChainReading in
/-- Bounded-height realizations at arbitrarily large depths already force
one positive natural start. The realizing starts may vary with depth. -/
theorem cofinal_bounded_seat_realizations (rise : ℕ → Bool) :
    (∃ B, ∀ N, ∃ K ≥ N, ∃ x, 0 < x ∧ x ≤ B ∧
      ∀ i < K, TcIter i x % 2 = (if rise i then 1 else 0)) ↔
    (∃ x > 0, ∀ i, (adaptiveOriginalSeat x i < adaptiveOriginalSeat x (i+1)) ↔
      rise i = true) := by
  classical
  constructor
  · rintro ⟨B, h⟩
    apply (forward_positive_infinite_seat_word_iff rise).mpr
    refine ⟨⟨B, ?_⟩, ?_⟩
    · intro N
      obtain ⟨K,hK,x,_,bound,word⟩ := h N
      have eq := seatWordRepresentative_mod_of_prefix rise word
      exact ((seatWordRepresentative_monotone rise hK).trans
        (eq ▸ Nat.mod_le x (2^K))).trans bound
    · obtain ⟨K,hK,x,pos,bound,word⟩ := h (B+1)
      by_contra! no
      have z : ∀ i < K, TcIter i 0 % 2 = (if rise i then 1 else 0) := by
        intro i hi
        have eq : rise i = false := Bool.eq_false_iff.mpr (no i)
        have zero (i : ℕ) : TcIter i 0 = 0 := by
          induction i with
          | zero => rfl
          | succ i ih => rw [TcIter_succ,ih]; rfl
        simp [eq, zero]
      have eq := (seatWordRepresentative_mod_of_prefix rise word).trans
        (seatWordRepresentative_mod_of_prefix rise z).symm
      have big : x < 2^K := (bound.trans_lt (by omega : B < B+1)).trans
        ((Nat.lt_two_pow_self (n := B+1)).trans_le
          (Nat.pow_le_pow_right (by decide) hK))
      rw [Nat.mod_eq_of_lt big,Nat.zero_mod] at eq
      omega
  · rintro ⟨x,pos,word⟩
    refine ⟨x, fun N ↦ ⟨N,le_rfl,x,pos,le_rfl,?_⟩⟩
    intro i _
    have eq := word i
    rw [adaptiveOriginalSeat_rises_iff] at eq
    cases h : rise i <;> simp [h] at eq ⊢ <;> omega

/-- At a first-sweep boundary the quotient gives the number of
deletions and the remainder gives the wrap offset. With the step
size fixed they recover the original circle size. -/
theorem sweep_coordinates_injective {q : ℕ} :
    Function.Injective (fun N : ℕ ↦ (N/q, N%q)) := by
  intro A B eq
  have div := congrArg Prod.fst eq
  have rem := congrArg Prod.snd eq
  change A/q = B/q at div
  change A%q = B%q at rem
  calc
    A = A%q+q*(A/q) := (Nat.mod_add_div A q).symm
    _ = B := by rw [div,rem,Nat.mod_add_div]

/-- Recursive inverse layers in chart coordinates; inverse gluing
does not require the discarded elimination history. -/
theorem inverse_layer_succ_iff (c d : State) (n : ℕ) :
    step^[n+1] c=d ↔ ∃ u : State, step^[n] c=u ∧
      (u.doubled=2*d.doubled ∨ (d.doubled%6=4 ∧ u.doubled=(2*d.doubled-2)/3)) := by
  rw [Function.iterate_succ_apply',step_preimage_iff]
  exact ⟨fun h ↦ ⟨_,rfl,h⟩,fun ⟨_,eq,h⟩ ↦ eq ▸ h⟩

end JosephusOrbitChart

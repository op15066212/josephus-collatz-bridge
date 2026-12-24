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

theorem doubled_injective : Function.Injective State.doubled := by
  intro x y eq
  have same : height x=height y := congrArg (· / 2) eq
  simpa only [chart_height] using congrArg (fun u : {x : ℕ // 0<x} ↦ chart u.val u.property)
    (Subtype.ext same : (⟨height x,height_pos x⟩ : {x : ℕ // 0<x})=⟨height y,height_pos y⟩)

/-- The positive inverse fibre is exactly a mandatory halving
predecessor and, on one residue class, a second odd predecessor.
The formula operates on chart data alone. -/
theorem step_preimage_iff (c d : State) :
    step c=d ↔ c.doubled=2*d.doubled ∨
      (d.doubled%6=4 ∧ c.doubled=(2*d.doubled-2)/3) := by
  rw [← doubled_injective.eq_iff,step_doubled]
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

/-- One inverse step in ordinary height units. -/
theorem step_preimage_height_iff (c d : State) :
    step c=d ↔ height c=2*height d ∨
      (height d%3=2 ∧ 3*height c+1=2*height d) := by
  rw [step_preimage_iff,← twice_height c,← twice_height d]
  omega

/-- The largest candidate is the all-halving history. Any other
history contains an odd step and lies strictly below a third of it. -/
theorem inverse_layer_gap {c d : State} {n : ℕ} (h : step^[n] c=d) :
    height c=2^n*height d ∨ 3*height c < 2^n*height d := by
  induction n generalizing d with
  | zero =>
    have : c=d := h
    exact Or.inl (by simp [this])
  | succ n ih =>
    obtain ⟨u,hu,hd⟩ := (inverse_layer_succ_iff c d n).mp h
    have next : step u=d := (step_preimage_iff u d).mpr hd
    rcases (step_preimage_height_iff u d).mp next with twice|⟨_,odd⟩
    · rw [pow_succ, mul_assoc, ← twice]
      exact ih hu
    · right
      have small : height c ≤ 2^n*height u := by
        rcases ih hu with h|h <;> omega
      have a := Nat.mul_le_mul_left 3 small
      have b := Nat.mul_lt_mul_of_pos_left (show 3*height u < 2*height d by omega)
        (by positivity : 0<2^n)
      calc
        3*height c ≤ 2^n*(3*height u) := by simpa only [mul_left_comm] using a
        _ < 2^n*(2*height d) := b
        _ = 2^(n+1)*height d := by rw [pow_succ,mul_assoc]

/-- The all-halving predecessor at every depth, expressed as a chart. -/
def inverseTop (d : State) (n : ℕ) : State :=
  chart (2^n*height d) (Nat.mul_pos (by positivity) (height_pos d))

@[simp] theorem height_inverseTop (d : State) (n : ℕ) :
    height (inverseTop d n)=2^n*height d := height_chart _ _

theorem inverseTop_hits (d : State) (n : ℕ) : step^[n] (inverseTop d n)=d := by
  induction n with
  | zero =>
    change inverseTop d 0=d
    simpa [inverseTop] using chart_height d
  | succ n ih =>
    have e : step (inverseTop d (n+1))=inverseTop d n := by
      apply (step_preimage_height_iff _ _).mpr
      left
      simp only [height_inverseTop,pow_succ]
      ring
    rw [Function.iterate_succ_apply,e,ih]

theorem inverseTop_unique {c d : State} {n : ℕ} (h : height c=2^n*height d) :
    c=inverseTop d n := by
  apply doubled_injective
  rw [← twice_height c,← twice_height (inverseTop d n),height_inverseTop,h]

/-- At a multiple of three the inverse tree does not branch at any
depth: repeated doublings remain multiples of three. -/
theorem inverse_layer_of_mod_three_zero (d : State) (mod3 : height d%3=0)
    (c : State) (n : ℕ) : step^[n] c=d ↔ c=inverseTop d n := by
  refine ⟨?_,fun h ↦ h ▸ inverseTop_hits d n⟩
  induction n generalizing d with
  | zero =>
    intro h
    change c=d at h
    apply inverseTop_unique
    simp [h]
  | succ n ih =>
    intro h
    obtain ⟨u,hu,hd⟩ := (inverse_layer_succ_iff c d n).mp h
    have next : step u=d := (step_preimage_iff u d).mpr hd
    have even : height u=2*height d := by
      rcases (step_preimage_height_iff u d).mp next with h | ⟨h,_⟩
      · exact h
      · omega
    have m : height u%3=0 := by omega
    have e := ih u m hu
    apply inverseTop_unique
    rw [e,height_inverseTop,even,pow_succ,mul_assoc]

private theorem scaled_mod_three {y : ℕ} (h : y%3≠0) (n : ℕ) :
    (2^n*y)%3≠0 := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    omega

private theorem second_at_two (d : State) (h : height d%3≠0) :
    ∃ c : State, step^[2] c=d ∧ height c=4*height d/3 := by
  let y := height d
  have pos : 0 < y := height_pos d
  have nonzero : y%3≠0 := h
  let z := 4*y/3
  have zp : 0 < z := by dsimp [z]; omega
  let c := chart z zp
  have ch : height c=z := height_chart _ _
  by_cases one : y%3=1
  · have a : step c=inverseTop d 1 := by
      apply (step_preimage_height_iff _ _).mpr
      right
      rw [ch,height_inverseTop]
      change (2*y)%3=2 ∧ 3*z+1=2*(2*y)
      dsimp [z]
      omega
    refine ⟨c,?_,ch⟩
    rw [Function.iterate_succ_apply,a]
    exact inverseTop_hits d 1
  · have two : y%3=2 := by omega
    let w := (2*y-1)/3
    have wp : 0 < w := by dsimp [w]; omega
    let u := chart w wp
    have uh : height u=w := height_chart _ _
    have e : step c=u := by
      apply (step_preimage_height_iff _ _).mpr
      left
      rw [ch,uh]
      dsimp [z,w]
      omega
    have k : step u=d := by
      apply (step_preimage_height_iff _ _).mpr
      right
      rw [uh]
      change y%3=2 ∧ 3*w+1=2*y
      dsimp [w]
      omega
    refine ⟨c,?_,ch⟩
    rw [Function.iterate_succ_apply,e]
    exact k

/-- Once the depth is at least two, a terminal height not divisible by
three has a second largest predecessor of height floor(top / 3). -/
theorem inverse_layer_second_max (d : State) (n : ℕ) (deep : 2≤n)
    (mod3 : height d%3≠0) :
    ∃ c : State, step^[n] c=d ∧ height c=(2^n*height d)/3 ∧
      c≠inverseTop d n ∧ ∀ v : State, step^[n] v=d → v≠inverseTop d n →
        height v ≤ height c := by
  obtain ⟨w,e⟩ := Nat.exists_eq_add_of_le deep
  have m : height (inverseTop d w)%3≠0 := by
    rw [height_inverseTop]
    exact scaled_mod_three mod3 w
  obtain ⟨c,hit,size⟩ := second_at_two (inverseTop d w) m
  have h : step^[n] c=d := by
    rw [e,path_glue,hit,inverseTop_hits]
  have eq : height c=(2^n*height d)/3 := by
    rw [size,height_inverseTop,e,pow_add,mul_assoc]
    rfl
  refine ⟨c,h,eq,?_,?_⟩
  · intro same
    have positive : 0<2^n*height d := Nat.mul_pos (by positivity) (height_pos d)
    rw [same,height_inverseTop] at eq
    omega
  · intro v hv ne
    rcases inverse_layer_gap hv with h | h
    · exact (ne (inverseTop_unique h)).elim
    · rw [eq]
      omega

/-- Inverse layers glue with a unique intermediate state at a
specified depth. In particular, the pieces indexed by different
intermediate states are disjoint, even when later paths coalesce. -/
theorem inverse_layer_glue_unique (c d : State) (m n : ℕ) :
    step^[m+n] c=d ↔ ∃! u : State, step^[m] c=u ∧ step^[n] u=d := by
  rw [path_glue]
  constructor
  · intro h
    exact ⟨step^[m] c, ⟨rfl,h⟩,fun _ hu ↦ hu.1.symm⟩
  · rintro ⟨u,⟨first,last⟩,_⟩
    rwa [first]

private theorem liftWalk {x o s y : ℕ} (p : Walk x o s y) (k : ℕ) :
    Walk (x+2^(o+s)*k) o s (y+3^o*k) := by
  induction p generalizing k with
  | done x => simpa using Walk.done (x+k)
  | @even x o s y he p ih =>
    have eq : 2^(o+(s+1))*k = 2*(2^(o+s)*k) := by
      rw [← Nat.add_assoc,pow_succ',Nat.mul_assoc]
    rw [eq]
    exact Walk.even (by omega) (by
      rw [show (x+2*(2^(o+s)*k))/2 = x/2+2^(o+s)*k by omega]
      exact ih k)
  | @odd x o s y ho p ih =>
    have eq : 2^(o+1+s)*k = 2*(2^(o+s)*k) := by
      rw [show o+1+s=o+s+1 by omega,pow_succ',Nat.mul_assoc]
    have target : 3^(o+1)*k = 3^o*(3*k) := by rw [pow_succ,Nat.mul_assoc]
    have shift : 2^(o+s)*(3*k) = 3*(2^(o+s)*k) := by ac_rfl
    rw [eq,target]
    exact Walk.odd (by omega) (by
      rw [show (3*(x+2*(2^(o+s)*k))+1)/2 = (3*x+1)/2+2^(o+s)*(3*k) by
        rw [shift]
        omega]
      exact ih (3*k))

private theorem lowerWalkNat {x' o s y' : ℕ} (p : Walk x' o s y') :
    ∀ y k, y'=y+3^o*k →
      ∃ x, (0 < y → 0 < x) ∧ x'=x+2^(o+s)*k ∧ Walk x o s y := by
  induction p with
  | done x =>
    intro y k h
    exact ⟨y,id,by simpa using h,.done y⟩
  | @even x' o s y' he p ih =>
    intro y k h
    obtain ⟨u,hu,eq,path⟩ := ih y k h
    have pow : 2^(o+(s+1))*k = 2*(2^(o+s)*k) := by
      rw [← Nat.add_assoc,pow_succ',Nat.mul_assoc]
    refine ⟨2*u,fun hy ↦ by have := hu hy; omega,by rw [pow]; omega, Walk.even (by omega) ?_⟩
    simpa using path
  | @odd x' o s y' ho p ih =>
    intro y k h
    have target : 3^(o+1)*k = 3^o*(3*k) := by rw [pow_succ,Nat.mul_assoc]
    have pow : 2^(o+1+s)*k = 2*(2^(o+s)*k) := by
      rw [show o+1+s=o+s+1 by omega,pow_succ',Nat.mul_assoc]
    have shift : 2^(o+s)*(3*k) = 3*(2^(o+s)*k) := by ac_rfl
    rw [target] at h
    obtain ⟨u,_,eq,path⟩ := ih y (3*k) h
    rw [shift] at eq
    let x := (2*u-1)/3
    have hx : 0 < x := by dsimp [x]; omega
    have parity : x%2=1 := by dsimp [x]; omega
    have readout : (3*x+1)/2 = u := by dsimp [x]; omega
    have start : x'=x+2^(o+1+s)*k := by rw [pow]; dsimp [x]; omega
    exact ⟨x,fun _ ↦ hx,start,.odd parity (by rwa [readout])⟩

private theorem lowerWalk {x' o s y' : ℕ} (p : Walk x' o s y') :
    ∀ y k, 0 < y → y'=y+3^o*k →
      ∃ x, 0 < x ∧ x'=x+2^(o+s)*k ∧ Walk x o s y := by
  intro y k hy h
  obtain ⟨x,pos,eq,path⟩ := lowerWalkNat p y k h
  exact ⟨x,pos hy,eq,path⟩

/-- Translating a positive target by a multiple of `3^o` translates
the entire inverse layer with `o` odd and `s` even steps, without
introducing small starts below the translated image. -/
def inverseLayerTranslation (o s y k : ℕ) (hy : 0<y) :
    {x // Walk x o s y} ≃ {x // Walk x o s (y+3^o*k)} where
  toFun x := ⟨x.val+2^(o+s)*k,liftWalk x.property k⟩
  invFun x := ⟨x.val-2^(o+s)*k,by
    obtain ⟨u,_,eq,walk⟩ := lowerWalk x.property y k hy rfl
    convert walk using 1
    omega⟩
  left_inv x := Subtype.ext (by change (x.val+2^(o+s)*k)-2^(o+s)*k=x.val; omega)
  right_inv x := Subtype.ext (by
    obtain ⟨u,_,eq,_⟩ := lowerWalk x.property y k hy rfl
    change (x.val-2^(o+s)*k)+2^(o+s)*k=x.val
    omega)

private theorem walk_start_pos {x o s y : ℕ} (p : Walk x o s y) (hy : 0<y) : 0<x := by
  obtain ⟨u,hu,eq,_⟩ := lowerWalk p y 0 hy (by simp)
  simp only [Nat.mul_zero,Nat.add_zero] at eq
  exact eq.symm ▸ hu

/-- Apply the translation in Josephus chart coordinates by decoding
and re-encoding. The shifted start height is still an exact readout. -/
def chart_inverse_layer_translation (d : State) (o s k : ℕ) :
    {c : State // Walk (height c) o s (height d)} ≃
      {c : State // Walk (height c) o s (height d+3^o*k)} := by
  let coordinateEquiv (y : ℕ) (hy : 0<y) :
      {c : State // Walk (height c) o s y} ≃ {x // Walk x o s y} :=
    { toFun := fun c ↦ ⟨height c,c.property⟩
      invFun := fun x ↦ ⟨chart x.val (walk_start_pos x.property hy), by
        rw [height_chart]
        exact x.property⟩
      left_inv := fun c ↦ Subtype.ext (chart_height c)
      right_inv := fun x ↦ Subtype.ext (height_chart _ (walk_start_pos x.property hy)) }
  exact (coordinateEquiv (height d) (height_pos d)).trans <|
    (inverseLayerTranslation o s (height d) k (height_pos d)).trans <|
      (coordinateEquiv (height d+3^o*k) (by have := height_pos d; omega)).symm

private theorem walk_zero_eq {x y : ℕ} (p : Walk x 0 0 y) : x=y := by
  cases p
  rfl

/-- The target residue modulo three alone does not determine
whether the two-odd inverse layer is empty. -/
theorem inverse_layer_mod_three_insufficient :
    5%3=8%3 ∧ (¬ ∃ x, Walk x 2 0 5) ∧ Walk 3 2 0 8 := by
  refine ⟨rfl,?_,Walk.odd (by decide) (Walk.odd (by decide) (Walk.done 8))⟩
  rintro ⟨x,p⟩
  cases p with
  | @odd _ _ _ _ ho p =>
    cases p with
    | @odd _ _ _ _ ho' p =>
      have finish := walk_zero_eq p
      omega

private theorem walk_all_odd_balance {x q s y : ℕ} (path : Walk x q s y) (zero : s=0) :
    3^q*(x+1)=2^q*(y+1) := by
  induction path with
  | done x => simp
  | @even _ _ s _ _ _ _ => omega
  | @odd x q s y odd tail ih =>
    have step : 3*(x+1)=2*(((3*x+1)/2)+1) := by omega
    calc
      3^(q+1)*(x+1) = 3^q*(3*(x+1)) := by rw [pow_succ,Nat.mul_assoc]
      _ = 2*(3^q*(((3*x+1)/2)+1)) := by rw [step]; ac_rfl
      _ = 2^(q+1)*(y+1) := by rw [ih zero,pow_succ',Nat.mul_assoc]

private theorem walk_all_odd_construct (q v : ℕ) (hv : 0<v) :
    Walk (2^q*v-1) q 0 (3^q*v-1) := by
  induction q generalizing v with
  | zero => simpa using Walk.done (v-1)
  | succ q ih =>
    have vx : 2^(q+1)*v = 2*(2^q*v) := by rw [pow_succ',Nat.mul_assoc]
    have vy : 3^(q+1)*v = 3^q*(3*v) := by rw [pow_succ,Nat.mul_assoc]
    have shift : 2^q*(3*v) = 3*(2^q*v) := by ac_rfl
    have p : 0 < (2:ℕ)^q*v := by positivity
    rw [vx,vy]
    apply Walk.odd (by omega)
    rw [show (3*(2*(2^q*v)-1)+1)/2 = 2^q*(3*v)-1 by rw [shift]; omega]
    exact ih (3*v) (by omega)

private theorem walk_all_odd_target_dvd {x q y : ℕ} (h : Walk x q 0 y) : 3^q ∣ y+1 := by
  have c : Nat.Coprime (3^q) (2^q) :=
    ((show Nat.Coprime 3 2 by decide).pow_left q).pow_right q
  exact c.dvd_of_dvd_mul_left ⟨x+1,(walk_all_odd_balance h rfl).symm⟩

/-- A consecutive-odd inverse layer is empty unless the target is
-1 modulo `3^q`. It is a singleton on that residue class. -/
theorem all_odd_inverse_layer_iff (q y : ℕ) :
    (∃! x, Walk x q 0 y) ↔ 3^q ∣ y+1 := by
  constructor
  · rintro ⟨x,h,_⟩
    exact walk_all_odd_target_dvd h
  · rintro ⟨v,eq⟩
    have hv : 0<v := by
      by_contra h
      have : v=0 := by omega
      simp [this] at eq
    have end_ : 3^q*v-1=y := by omega
    have p := walk_all_odd_construct q v hv
    rw [end_] at p
    refine ⟨_,p,fun x h ↦ ?_⟩
    have same := (walk_all_odd_balance h rfl).trans (walk_all_odd_balance p rfl).symm
    have cancel := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (3:ℕ)^q) same
    omega

/-- Existence and unique existence coincide in a consecutive-odd inverse layer. -/
theorem all_odd_inverse_layer_exists_iff (q y : ℕ) :
    (∃ x, Walk x q 0 y) ↔ 3^q ∣ y+1 := by
  constructor
  · rintro ⟨x,h⟩
    exact walk_all_odd_target_dvd h
  · intro h
    obtain ⟨x,path,_⟩ := (all_odd_inverse_layer_iff q y).mpr h
    exact ⟨x,path⟩

/-- A shift preserves nonemptiness of every positive target's
consecutive-odd inverse layer exactly when it is a multiple of
`3^q`. In particular, no smaller positive uniform period works
for the fixed-`q` inverse layer family allowing zero even steps. -/
theorem all_odd_inverse_layer_period_iff (q p : ℕ) :
    (∀ y > 0, (∃ x, Walk x q 0 y) ↔ ∃ x, Walk x q 0 (y+p)) ↔ 3^q ∣ p := by
  simp only [all_odd_inverse_layer_exists_iff]
  constructor
  · intro period
    let y := 3^q*2-1
    have hpow : 0 < (3:ℕ)^q := by positivity
    have hy : 0 < y := by dsimp [y]; omega
    have eq : y+1=3^q*2 := by dsimp [y]; omega
    have base : 3^q ∣ y+1 := ⟨2,eq⟩
    have hit := (period y hy).mp base
    rw [show y+p+1=y+1+p by omega] at hit
    exact (Nat.dvd_add_iff_right base).mpr hit
  · intro h y _
    rw [show y+p+1=y+1+p by omega]
    exact Nat.dvd_add_iff_left h

/-- The same sharp terminal residue selects a unique starting
Josephus chart state for an all-odd path. -/
theorem chart_all_odd_inverse_layer_iff (q : ℕ) (d : State) :
    (∃! c : State, Walk (height c) q 0 (height d)) ↔ 3^q ∣ height d+1 := by
  constructor
  · rintro ⟨c,h,_⟩
    exact walk_all_odd_target_dvd h
  · intro h
    obtain ⟨x,path,unique⟩ := (all_odd_inverse_layer_iff q (height d)).mpr h
    let c := chart x (walk_start_pos path (height_pos d))
    have hc : height c=x := height_chart x _
    refine ⟨c, ?_, fun u p ↦ ?_⟩
    · show Walk (height c) q 0 (height d)
      rwa [hc]
    · apply doubled_injective
      rw [← twice_height u,← twice_height c,hc,unique _ p]

/-- A walk preserves corresponding cutoffs in its two radices.
The start block width is `2^(o+s)`; the terminal width is `3^o`. -/
theorem walk_radix_cutoff {x o s y : ℕ} (path : Walk x o s y) (k : ℕ) :
    x < 2^(o+s)*k ↔ y < 3^o*k := by
  induction path generalizing k with
  | done x => simp
  | @even x o s y he _ ih =>
    have source : 2^(o+(s+1))*k = 2*(2^(o+s)*k) := by
      rw [← Nat.add_assoc,pow_succ',Nat.mul_assoc]
    rw [source,← ih k]
    omega
  | @odd x o s y ho _ ih =>
    have source : 2^(o+1+s)*k = 2*(2^(o+s)*k) := by
      rw [show o+1+s=o+s+1 by omega,pow_succ',Nat.mul_assoc]
    have target : 3^(o+1)*k = 3^o*(3*k) := by rw [pow_succ,Nat.mul_assoc]
    have middle : 2^(o+s)*(3*k) = 3*(2^(o+s)*k) := by ac_rfl
    rw [source,target,← ih (3*k),middle]
    omega

/-- The binary block number at the start equals the ternary block
number at the end. This is an equality, not just an affine shift
conditional on both walks already existing. -/
theorem walk_radix_quotient {x o s y : ℕ} (path : Walk x o s y) :
    x/2^(o+s)=y/3^o := by
  have cut (k : ℕ) : x/2^(o+s)<k ↔ y/3^o<k := by
    rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < (2:ℕ)^(o+s)),
      Nat.div_lt_iff_lt_mul (by positivity : 0 < (3:ℕ)^o)]
    simpa only [Nat.mul_comm k] using walk_radix_cutoff path k
  have left := (cut (y/3^o+1)).mpr (Nat.lt_succ_self _)
  have right := (cut (x/2^(o+s)+1)).mp (Nat.lt_succ_self _)
  omega

/-- Exact bounded representative for an arbitrary mixed walk:
strip the common block number, retaining only the two remainders.
Zero remainders are allowed even when the original walk is positive. -/
theorem walk_radix_decomposition (x o s y : ℕ) :
    Walk x o s y ↔
      x/2^(o+s)=y/3^o ∧ Walk (x%2^(o+s)) o s (y%3^o) := by
  constructor
  · intro p
    have q := walk_radix_quotient p
    have split : x = x%2^(o+s)+2^(o+s)*(y/3^o) := by
      rw [← q,Nat.mod_add_div]
    obtain ⟨u,_,eq,base⟩ := lowerWalkNat p (y%3^o) (y/3^o) (Nat.mod_add_div y _).symm
    have same : u=x%2^(o+s) := by omega
    exact ⟨q,same ▸ base⟩
  · rintro ⟨q,base⟩
    have split : x%2^(o+s)+2^(o+s)*(y/3^o) = x := by
      rw [← q,Nat.mod_add_div]
    have lift := liftWalk base (y/3^o)
    rwa [split,Nat.mod_add_div] at lift

/-- Decoding the two Josephus chart states gives exactly the same
finite representative; its residues need not themselves be states. -/
theorem chart_walk_radix_decomposition (c d : State) (o s : ℕ) :
    Walk (height c) o s (height d) ↔
      height c/2^(o+s)=height d/3^o ∧
        Walk (height c%2^(o+s)) o s (height d%3^o) :=
  walk_radix_decomposition (height c) o s (height d)

/-- For a fixed residue pair, descent is a single linear comparison
in the common block number. Both slope directions are explicit. -/
theorem walk_radix_descent_iff {x o s y : ℕ} (path : Walk x o s y) :
    y<x ↔
      if 3^o ≤ 2^(o+s) then
        y%3^o < x%2^(o+s)+(2^(o+s)-3^o)*(x/2^(o+s))
      else
        y%3^o+(3^o-2^(o+s))*(x/2^(o+s)) < x%2^(o+s) := by
  have q := walk_radix_quotient path
  have xsplit := Nat.mod_add_div x (2^(o+s))
  have ysplit := Nat.mod_add_div y (3^o)
  rw [← q] at ysplit
  by_cases h : 3^o ≤ 2^(o+s)
  · rw [ite_eq_left h]
    have mulEq : 2^(o+s)*(x/2^(o+s)) =
        (2^(o+s)-3^o)*(x/2^(o+s))+3^o*(x/2^(o+s)) := by
      rw [← Nat.add_mul,Nat.sub_add_cancel h]
    omega
  · rw [ite_eq_right h]
    have mulEq : 3^o*(x/2^(o+s)) =
        (3^o-2^(o+s))*(x/2^(o+s))+2^(o+s)*(x/2^(o+s)) := by
      rw [← Nat.add_mul,Nat.sub_add_cancel (by omega : 2^(o+s)≤3^o)]
    omega

/-- There is exactly one binary lift digit making the first
terminal ordinate agree with the next binary start residue. -/
theorem radix_glue_digit (b o n c : ℕ) (hc : c < 2^n) :
    ∃! t, t < 2^n ∧ (b+3^o*t)%2^n=c := by
  have pos : 0 < (2:ℕ)^n := by positivity
  have cop : Nat.Coprime (2^n) (3^o) :=
    ((show Nat.Coprime 2 3 by decide).pow_left n).pow_right o
  have cancel {t u : ℕ} (ht : t < 2^n) (hu : u < 2^n)
      (eq : (b+3^o*t)%2^n=(b+3^o*u)%2^n) : t=u := by
    have add : b+3^o*t ≡ b+3^o*u [MOD 2^n] := eq
    have mul := Nat.ModEq.add_left_cancel' b add
    have small := Nat.ModEq.cancel_left_of_coprime cop mul
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt hu] using small
  let f (t : Fin (2^n)) : Fin (2^n) := ⟨(b+3^o*t.val)%2^n,Nat.mod_lt _ pos⟩
  have inj : Function.Injective f := by
    intro t u eq
    exact Fin.ext (cancel t.isLt u.isLt (congrArg Fin.val eq))
  obtain ⟨t,eq⟩ := Finite.surjective_of_injective inj ⟨c,hc⟩
  have hit : (b+3^o*t.val)%2^n=c := congrArg Fin.val eq
  exact ⟨t.val,⟨t.isLt,hit⟩,fun u hu ↦ cancel hu.1 t.isLt (hu.2.trans hit.symm)⟩

private theorem walk_comp_counts {a b c o₁ s₁ o₂ s₂ : ℕ}
    (first : Walk a o₁ s₁ b) (second : Walk b o₂ s₂ c) :
    Walk a (o₁+o₂) (s₁+s₂) c := by
  induction first with
  | done => simpa using second
  | @odd x o s y hx p ih =>
    simpa only [Nat.succ_add] using Walk.odd hx (ih second)
  | @even x o s y hx p ih =>
    simpa only [Nat.succ_add] using Walk.even hx (ih second)

private theorem radix_join_lt {a A t W : ℕ} (ha : a < A) (ht : t < W) :
    a+A*t < A*W := by
  calc
    _ < A+A*t := Nat.add_lt_add_right ha _
    _ = A*(t+1) := by rw [Nat.mul_succ,Nat.add_comm]
    _ ≤ A*W := Nat.mul_le_mul_left A (Nat.succ_le_of_lt ht)

/-- Glue two bounded representatives. One computes a single
binary digit and the intermediate quotient; no full trajectory
has to be recomputed. The result is again a bounded representative. -/
theorem walk_radix_glue {a b c d o₁ s₁ o₂ s₂ : ℕ}
    (first : Walk a o₁ s₁ b) (second : Walk c o₂ s₂ d)
    (ha : a < 2^(o₁+s₁)) (hc : c < 2^(o₂+s₂)) :
    ∃! t,
      t < 2^(o₂+s₂) ∧ (b+3^o₁*t)%2^(o₂+s₂)=c ∧
      a+2^(o₁+s₁)*t < 2^((o₁+o₂)+(s₁+s₂)) ∧
      d+3^o₂*((b+3^o₁*t)/2^(o₂+s₂)) < 3^(o₁+o₂) ∧
      Walk (a+2^(o₁+s₁)*t) (o₁+o₂) (s₁+s₂)
        (d+3^o₂*((b+3^o₁*t)/2^(o₂+s₂))) := by
  obtain ⟨t,⟨ht,rem⟩,unique⟩ := radix_glue_digit b o₁ (o₂+s₂) c hc
  have match_ : c+2^(o₂+s₂)*((b+3^o₁*t)/2^(o₂+s₂))=b+3^o₁*t := by
    rw [← rem,Nat.mod_add_div]
  have last := liftWalk second ((b+3^o₁*t)/2^(o₂+s₂))
  rw [match_] at last
  have content := walk_comp_counts (liftWalk first t) last
  have bound : a+2^(o₁+s₁)*t < 2^((o₁+o₂)+(s₁+s₂)) := by
    rw [show o₁+o₂+(s₁+s₂)=o₁+s₁+(o₂+s₂) by omega,
      show (2:ℕ)^(o₁+s₁+(o₂+s₂))=2^(o₁+s₁)*2^(o₂+s₂) from pow_add ..]
    exact radix_join_lt ha ht
  have bound' := (walk_radix_cutoff content 1).mp (by simpa using bound)
  exact ⟨t,⟨ht,rem,bound,by simpa using bound',content⟩,
    fun u h ↦ unique u ⟨h.1,h.2.1⟩⟩

/-- The binary digit obtained by gluing a first representative
to an already glued pair is the combined digit obtained by
gluing in the opposite order. This is the mixed-radix carry law. -/
theorem radix_glue_group_digits
    (b₁ b₂ c₃ o₁ o₂ n₂ n₃ t₁₂ t₂₃ tL tR : ℕ)
    (h₁₂ : t₁₂ < 2^n₂) (h₂₃ : t₂₃ < 2^n₃) (hL : tL < 2^n₃)
    (hR : tR < 2^(n₂+n₃))
    (hit₂₃ : (b₂+3^o₂*t₂₃)%2^n₃=c₃)
    (hitL : (b₂+3^o₂*((b₁+3^o₁*t₁₂)/2^n₂)+3^(o₁+o₂)*tL)%2^n₃=c₃)
    (hitR : (b₁+3^o₁*tR)%2^(n₂+n₃)=(b₁+3^o₁*t₁₂)%2^n₂+2^n₂*t₂₃) :
    tR=t₁₂+2^n₂*tL := by
  let z := b₁+3^o₁*t₁₂
  let r := z%2^n₂
  let q := z/2^n₂
  let u := q+3^o₁*tL
  have rlt : r < 2^n₂ := Nat.mod_lt _ (by positivity)
  have split : z=r+2^n₂*q := (Nat.mod_add_div _ _).symm
  have merged : b₂+3^o₂*u=b₂+3^o₂*q+3^(o₁+o₂)*tL := by
    dsimp only [u]
    rw [pow_add]
    ring
  have congr : b₂+3^o₂*u ≡ b₂+3^o₂*t₂₃ [MOD 2^n₃] := by
    change (b₂+3^o₂*u)%2^n₃=(b₂+3^o₂*t₂₃)%2^n₃
    rw [merged,hit₂₃]
    exact hitL
  have cop : Nat.Coprime (2^n₃) (3^o₂) :=
    ((show Nat.Coprime 2 3 by decide).pow_left n₃).pow_right o₂
  have urem : u%2^n₃=t₂₃ := by
    have h := Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_left_cancel' b₂ congr)
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt h₂₃] using h
  have usplit : u=t₂₃+2^n₃*(u/2^n₃) := by
    nth_rw 1 [← Nat.mod_add_div u (2^n₃)]
    rw [urem]
  have proposed : b₁+3^o₁*(t₁₂+2^n₂*tL) = r+2^n₂*u := calc
    _ = z+2^n₂*(3^o₁*tL) := by dsimp only [z]; ring
    _ = _ := by rw [split]; dsimp only [u]; ring
  have cut : r+2^n₂*t₂₃ < 2^(n₂+n₃) := by
    rw [pow_add]
    exact radix_join_lt rlt h₂₃
  have prop_lt : t₁₂+2^n₂*tL < 2^(n₂+n₃) := by
    rw [pow_add]
    exact radix_join_lt h₁₂ hL
  have residue : (b₁+3^o₁*(t₁₂+2^n₂*tL))%2^(n₂+n₃)=r+2^n₂*t₂₃ := by
    rw [proposed]
    have regroup : r+2^n₂*u=2^(n₂+n₃)*(u/2^n₃)+(r+2^n₂*t₂₃) := by
      nth_rw 1 [usplit]
      rw [pow_add]
      ring
    rw [regroup]
    have hm : (2^(n₂+n₃)*(u/2^n₃)+(r+2^n₂*t₂₃))%2^(n₂+n₃)
        = (r+2^n₂*t₂₃)%2^(n₂+n₃) := Nat.ModEq.modulus_mul_add
    exact hm.trans (Nat.mod_eq_of_lt cut)
  obtain ⟨t,_,uniq⟩ := radix_glue_digit b₁ o₁ (n₂+n₃) (r+2^n₂*t₂₃) cut
  exact (uniq tR ⟨hR,hitR⟩).trans (uniq _ ⟨prop_lt,residue⟩).symm

/-- If both parenthesizations are built by the gluing rule, they
have the same bounded representative, including the terminal
ordinate. The latter follows from determinism of the walk. -/
theorem walk_radix_grouping_eq
    {a b₁ b₂ c₃ dL dR o₁ o₂ n₁ n₂ n₃ t₁₂ t₂₃ tL tR o s : ℕ}
    (h₁₂ : t₁₂ < 2^n₂) (h₂₃ : t₂₃ < 2^n₃) (hL : tL < 2^n₃)
    (hR : tR < 2^(n₂+n₃))
    (hit₂₃ : (b₂+3^o₂*t₂₃)%2^n₃=c₃)
    (hitL : (b₂+3^o₂*((b₁+3^o₁*t₁₂)/2^n₂)+3^(o₁+o₂)*tL)%2^n₃=c₃)
    (hitR : (b₁+3^o₁*tR)%2^(n₂+n₃)=(b₁+3^o₁*t₁₂)%2^n₂+2^n₂*t₂₃)
    (left : Walk (a+2^n₁*t₁₂+2^(n₁+n₂)*tL) o s dL)
    (right : Walk (a+2^n₁*tR) o s dR) :
    a+2^n₁*t₁₂+2^(n₁+n₂)*tL=a+2^n₁*tR ∧ dL=dR := by
  have digit := radix_glue_group_digits b₁ b₂ c₃ o₁ o₂ n₂ n₃ t₁₂ t₂₃ tL tR
    h₁₂ h₂₃ hL hR hit₂₃ hitL hitR
  have source : a+2^n₁*t₁₂+2^(n₁+n₂)*tL=a+2^n₁*tR := by
    rw [digit,pow_add]
    ring
  rw [source] at left
  exact ⟨source,left.standard.1.symm.trans right.standard.1⟩

/-- The nonnegative affine offset is positive if the walk has an
odd step. No bounds on the starting height are needed. -/
theorem walk_radix_weight {x o s y : ℕ} (p : Walk x o s y) :
    3^o*x ≤ 2^(o+s)*y ∧ (0<o → 3^o*x < 2^(o+s)*y) := by
  induction p with
  | done x => simp
  | @even x o s y he p ih =>
    have hx : 2*(x/2)=x := by omega
    have exponent : o+(s+1)=o+s+1 := by omega
    rw [exponent,pow_succ',Nat.mul_assoc]
    constructor
    · calc
        _ = 2*(3^o*(x/2)) := by nth_rw 1 [← hx]; ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ ih.1
    · intro h
      calc
        _ = 2*(3^o*(x/2)) := by nth_rw 1 [← hx]; ac_rfl
        _ < _ := Nat.mul_lt_mul_of_pos_left (ih.2 h) (by decide)
  | @odd x o s y ho p ih =>
    have hx : 3*x < 2*((3*x+1)/2) := by omega
    have exponent : o+1+s=o+s+1 := by omega
    have strict : 3^(o+1)*x < 2^(o+1+s)*y := calc
      _ = 3^o*(3*x) := by rw [pow_succ,Nat.mul_assoc]
      _ < 3^o*(2*((3*x+1)/2)) := Nat.mul_lt_mul_of_pos_left hx (by positivity)
      _ = 2*(3^o*((3*x+1)/2)) := by ac_rfl
      _ ≤ 2*(2^(o+s)*y) := Nat.mul_le_mul_left _ ih.1
      _ = _ := by rw [exponent,pow_succ',Nat.mul_assoc]
    exact ⟨strict.le,fun _ ↦ strict⟩

theorem walk_return_contracts {x o s : ℕ} (p : Walk x o s x)
    (hn : 0<o+s) : 3^o<2^(o+s) := by
  by_cases ho : 0<o
  · by_contra! ge
    exact (not_lt_of_ge (Nat.mul_le_mul_right x ge)) ((walk_radix_weight p).2 ho)
  · have zero : o=0 := by omega
    subst o
    cases s with
    | zero => omega
    | succ s =>
      simp only [pow_zero,Nat.zero_add,pow_succ']
      have h : 0 < (2:ℕ)^s := by positivity
      omega

/-- A bounded prefix representative gives an exact diagonal test
for a contracting layer, without searching along its lift ray. -/
theorem walk_radix_return_at_iff {a b o s : ℕ} (base : Walk a o s b)
    (contract : 3^o<2^(o+s)) (k : ℕ) :
    Walk (a+2^(o+s)*k) o s (a+2^(o+s)*k) ↔ a+(2^(o+s)-3^o)*k=b := by
  have lift := liftWalk base k
  have scale : 2^(o+s)*k = (2^(o+s)-3^o)*k+3^o*k := by
    rw [← Nat.add_mul,Nat.sub_add_cancel contract.le]
  constructor
  · intro closed
    have eq := closed.standard.1.symm.trans lift.standard.1
    omega
  · intro diagonal
    have eq : b+3^o*k=a+2^(o+s)*k := by omega
    rwa [eq] at lift

/-- For a canonical contracting representative, the positive
return is either absent or unique. The criterion is a single
divisibility test on the bounded endpoint difference. -/
theorem walk_radix_positive_return_iff {a b o s : ℕ}
    (base : Walk a o s b) (ha : a<2^(o+s)) (contract : 3^o<2^(o+s)) :
    (∃! x, 0<x ∧ x%2^(o+s)=a ∧ Walk x o s x) ↔
      0<b ∧ a≤b ∧ (2^(o+s)-3^o) ∣ b-a := by
  let A := 2^(o+s)
  let D := A-3^o
  have Apos : 0<A := by positivity
  have Dpos : 0<D := by dsimp only [D,A]; omega
  have le : D≤A := Nat.sub_le ..
  have split {x : ℕ} (h : x%A=a) : x=a+A*(x/A) := by rw [← h,Nat.mod_add_div]
  have diagonal {x : ℕ} (h : x%A=a) (p : Walk x o s x) : a+D*(x/A)=b := by
    have eq := split h
    obtain path : Walk (a+A*(x/A)) o s (a+A*(x/A)) := eq ▸ p
    exact (walk_radix_return_at_iff base contract _).1 path
  constructor
  · rintro ⟨x,⟨xp,xrem,path⟩,_⟩
    have h := diagonal xrem path
    have bpos : 0<b := by
      by_contra h0
      have prod : D*(x/A)=0 := by omega
      have k0 := (Nat.mul_eq_zero.mp prod).resolve_left (Nat.ne_of_gt Dpos)
      have eq := split xrem
      rw [k0,Nat.mul_zero,Nat.add_zero] at eq
      omega
    have div : b-a=D*(x/A) := by omega
    exact ⟨bpos,by omega,⟨x/A,div⟩⟩
  · rintro ⟨bp,ab,k,eq⟩
    change b-a=D*k at eq
    have balance : a+D*k=b := by omega
    have xrem : (a+A*k)%A=a := by
      have hm : (A*k+a)%A=a%A := Nat.ModEq.modulus_mul_add
      rw [Nat.add_comm,hm,Nat.mod_eq_of_lt ha]
    have xle : b≤a+A*k := by
      rw [← balance]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right k le) a
    have loop := (walk_radix_return_at_iff base contract k).2 balance
    refine ⟨a+A*k,⟨lt_of_lt_of_le bp xle,xrem,loop⟩,?_⟩
    rintro x ⟨_,rem,path⟩
    have eq' := diagonal rem path
    have same : D*(x/A)=D*k := by omega
    have k' := Nat.eq_of_mul_eq_mul_left Dpos same
    rw [split rem,k']

/-- The positive-return criterion survives passage to Josephus
chart states, with the same uniqueness in the entire start fibre. -/
theorem chart_radix_positive_return_iff {a b o s : ℕ}
    (base : Walk a o s b) (ha : a<2^(o+s)) (contract : 3^o<2^(o+s)) :
    (∃! c : State, height c%2^(o+s)=a ∧ Walk (height c) o s (height c)) ↔
      0<b ∧ a≤b ∧ (2^(o+s)-3^o) ∣ b-a := by
  rw [← walk_radix_positive_return_iff base ha contract]
  constructor
  · rintro ⟨c,⟨rem,p⟩,unique⟩
    refine ⟨height c,⟨height_pos c,rem,p⟩,?_⟩
    rintro x ⟨hx,rem',p'⟩
    let c' := chart x hx
    have hc : height c'=x := height_chart _ _
    have ec := unique c' (by
      change height c'%2^(o+s)=a ∧ Walk (height c') o s (height c')
      rw [hc]
      exact ⟨rem',p'⟩)
    exact hc.symm.trans (congrArg height ec)
  · rintro ⟨x,⟨hx,rem,p⟩,unique⟩
    let c := chart x hx
    have hc : height c=x := height_chart _ _
    refine ⟨c,?_ ,?_⟩
    · change height c%2^(o+s)=a ∧ Walk (height c) o s (height c)
      rw [hc]
      exact ⟨rem,p⟩
    · rintro c' ⟨rem',p'⟩
      have eq := unique (height c') ⟨height_pos c',rem',p'⟩
      apply doubled_injective
      rw [← twice_height c',← twice_height c,hc,eq]

private theorem tcIter_first (n x : ℕ) :
    TcIter (n+1) x=TcIter n (Tc x) := by
  rw [show n+1=1+n by omega,ChainReading.TcIter_add_bridge]
  rfl

private theorem oddCount_first (n x : ℕ) :
    oddCount (n+1) x=(if x%2=0 then 0 else 1)+oddCount n (Tc x) := by
  induction n with
  | zero =>
    simp only [oddCount,TcIter,Nat.zero_add,Nat.add_zero]
    rfl
  | succ n ih =>
    rw [oddCount_succ (n+1) x,ih,tcIter_first,oddCount_succ n (Tc x),Nat.add_assoc]

/-- The mixed-walk relation reads exactly the accelerated endpoint
and odd count, with no choice of labels or intermediate times. -/
theorem walk_accel_readout {x o s y : ℕ} (p : Walk x o s y) :
    TcIter (o+s) x=y ∧ oddCount (o+s) x=o := by
  induction p with
  | done x => exact ⟨rfl,rfl⟩
  | @even x o s y he _ ih =>
    have first : Tc x=x/2 := by simp [Tc,he]
    rw [show o+(s+1)=o+s+1 by omega,tcIter_first,oddCount_first,first,ite_eq_left he,Nat.zero_add]
    exact ih
  | @odd x o s y ho _ ih =>
    have hn : x%2≠0 := by omega
    have first : Tc x=(3*x+1)/2 := by simp [Tc,hn]
    rw [show o+1+s=o+s+1 by omega,tcIter_first,oddCount_first,first,ite_eq_right hn,ih.1,ih.2]
    exact ⟨rfl,Nat.add_comm 1 o⟩

/-- Compute the only possible positive return from one bounded
representative. Invalid differences and noncontracting layers
produce `none`. -/
def walkReturnCandidate (a b o s : ℕ) : Option ℕ :=
  let A := 2^(o+s)
  let B := 3^o
  let D := A-B
  if B<A ∧ 0<b ∧ a≤b ∧ (b-a)%D=0
    then some (a+A*((b-a)/D)) else none

theorem walkReturnCandidate_spec {a b o s x : ℕ}
    (base : Walk a o s b) (ha : a < 2^(o+s)) (hn : 0<o+s) :
    walkReturnCandidate a b o s=some x ↔
      0<x ∧ x%2^(o+s)=a ∧ Walk x o s x := by
  let A := 2^(o+s)
  let B := 3^o
  let D := A-B
  let Good := B<A ∧ 0<b ∧ a≤b ∧ (b-a)%D=0
  change (if Good then some (a+A*((b-a)/D)) else none)=some x ↔ _
  have closedData {x : ℕ} (hx : 0<x) (rem : x%A=a) (loop : Walk x o s x) :
      Good ∧ x=a+A*((b-a)/D) := by
    have gain := walk_return_contracts loop hn
    have Dpos : 0<D := by dsimp only [D,A,B]; omega
    have split : x=a+A*(x/A) := by rw [← rem,Nat.mod_add_div]
    have p : Walk (a+A*(x/A)) o s (a+A*(x/A)) := split ▸ loop
    have diagonal : a+D*(x/A)=b := (walk_radix_return_at_iff base gain _).mp p
    have bp : 0<b := by
      by_contra h
      have mul : D*(x/A)=0 := by omega
      have k0 := (Nat.mul_eq_zero.mp mul).resolve_left (Nat.ne_of_gt Dpos)
      rw [k0,Nat.mul_zero,Nat.add_zero] at split
      omega
    have diff : b-a=D*(x/A) := by omega
    refine ⟨⟨gain,bp,by omega,Nat.mod_eq_zero_of_dvd ⟨_,diff⟩⟩,?_⟩
    rw [diff,Nat.mul_div_cancel_left _ Dpos,← split]
  constructor
  · intro eq
    split at eq
    next hg =>
      have same : a+A*((b-a)/D)=x := Option.some.inj eq
      have gain : 3^o<2^(o+s) := hg.1
      have ⟨y,hy,_⟩ := (walk_radix_positive_return_iff base ha gain).mpr
        ⟨hg.2.1,hg.2.2.1,Nat.dvd_of_mod_eq_zero hg.2.2.2⟩
      obtain ⟨yp,rem,loop⟩ := hy
      have align := (closedData yp rem loop).2
      exact (align.trans same) ▸ ⟨yp,rem,loop⟩
    next => contradiction
  · rintro ⟨xp,rem,loop⟩
    obtain ⟨good,eq⟩ := closedData xp rem loop
    rw [ite_eq_left good,← eq]

/-- Executable positive return checker for one start residue and
an arbitrary positive accelerated depth. -/
def radixReturnCandidate (n a : ℕ) : Option ℕ :=
  walkReturnCandidate a (TcIter n a) (oddCount n a) (n-oddCount n a)

/-- The executable answer is exact for all natural starting heights,
not just for starts searched up to any fixed cutoff. -/
theorem radixReturnCandidate_spec {n a x : ℕ} (hn : 0<n) (ha : a<2^n) :
    radixReturnCandidate n a=some x ↔
      0<x ∧ x%2^n=a ∧ TcIter n x=x := by
  obtain ⟨o,s,b,len,base⟩ := walk_exists a n
  have read := walk_accel_readout base
  rw [len] at read
  have es : n-o=s := by omega
  unfold radixReturnCandidate
  rw [read.1,read.2,es,walkReturnCandidate_spec base (by rwa [len]) (by rwa [len]),len]
  constructor
  · rintro ⟨xp,rem,loop⟩
    have h := (walk_accel_readout loop).1
    rw [len] at h
    exact ⟨xp,rem,h⟩
  · rintro ⟨xp,rem,loop⟩
    obtain ⟨o',s',y,len',walk⟩ := walk_exists x n
    have ey := (walk_accel_readout walk).1
    rw [len',loop] at ey
    subst y
    have rest := ((walk_radix_decomposition x o' s' x).mp walk).2
    rw [len',rem] at rest
    have odd := (walk_accel_readout rest).2
    rw [len',read.2] at odd
    have even : s'=s := by omega
    exact ⟨xp,rem,by simpa only [← odd,even] using walk⟩

/-- Scan only the canonical binary residues at a fixed depth. -/
def radixReturnScan (n : ℕ) : List ℕ :=
  (List.range (2^n)).filterMap (radixReturnCandidate n)

theorem mem_radixReturnScan_iff {n x : ℕ} (hn : 0<n) :
    x ∈ radixReturnScan n ↔ 0<x ∧ TcIter n x=x := by
  simp only [radixReturnScan,List.mem_filterMap,List.mem_range]
  constructor
  · rintro ⟨a,ha,h⟩
    obtain ⟨xp,_,loop⟩ := (radixReturnCandidate_spec hn ha).mp h
    exact ⟨xp,loop⟩
  · rintro ⟨xp,loop⟩
    have ha : x%2^n<2^n := Nat.mod_lt _ (by positivity)
    exact ⟨x%2^n,ha,(radixReturnCandidate_spec hn ha).mpr ⟨xp,rfl,loop⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000 in
/-- Kernel-reduced return lists for depths 1 through 12.
A return at one of these depths need not have that least period. -/
theorem radixReturnScan_first_twelve :
    (List.range 12).map (fun i ↦ radixReturnScan (i+1)) =
      [[],[1,2],[],[1,2],[],[1,2],[],[1,2],[],[1,2],[],[1,2]] := by
  decide +kernel

end JosephusOrbitChart

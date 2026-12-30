import JosephusTrunkReplay
namespace RankCut
open InverseClockChecker CollatzBridgeSuff CollatzIterate CollatzBridgeNoMeet JosephusPeakBridge

/-- No walk contained below H can reach z from a source below n. -/
def Safe (n H z : Nat) : Prop :=
  ∀ b w, citer b w=z → (∀ j≤b, citer j w≤H) → n≤w

theorem back {n H z : Nat} (lo : n≤z)
    (prev : ∀ i p : Nat, p%2=1 → 2^i*z≤H → 2^i*z=3*p+1 → Safe n H p) : Safe n H z := by
  suffices all : ∀ b w i : Nat, citer b w=2^i*z → (∀ j≤b, citer j w≤H) → n≤w by
    intro b w e bd
    exact all b w 0 (by simpa) bd
  intro b
  induction b with
  | zero =>
    intro w i e _
    rw [citer] at e
    rw [e]
    exact lo.trans (Nat.le_mul_of_pos_left _ (by positivity))
  | succ b ih =>
    intro w i e bd
    have cap := bd (b+1) le_rfl
    rw [e] at cap
    rw [citer] at e
    have small := fun j (le : j≤b) => bd j (by omega)
    rcases Nat.mod_two_eq_zero_or_one (citer b w) with even|odd
    · rw [collatz_even even] at e
      exact ih w (i+1) (by rw [pow_succ,Nat.mul_right_comm];omega) small
    rw [collatz_odd odd] at e
    exact prev i _ odd cap e.symm b w rfl small

theorem div3 {n H z : Nat} (lo : n≤z) (m : z%3=0) : Safe n H z := by
  refine back lo ?_
  intro i p _ _ e
  have d := Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero m) (2^i)
  rw [e] at d
  omega

theorem small_power {H z i : Nat} (cut : H<32*z) (cap : 2^i*z≤H) : i<5 := by
  by_contra! big
  have e := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 0<2) big)
  norm_num at e
  omega

/-- At the first side branch, either the label itself or its only
possible odd predecessor is a multiple of three. -/
theorem side {n H x : Nat} (lo : n≤x) (cut : H<48*n+16)
    (phase : x%9=6 ∨ x%3=2) : Safe n H (4*x+1) := by
  rcases phase with m|m
  · refine back (by omega) ?_
    intro i p odd cap e
    have lt : i<4 := by
      by_contra! big
      have h := Nat.mul_le_mul_right (4*x+1) (Nat.pow_le_pow_right (by decide : 0<2) big)
      change 16*(4*x+1)≤2^i*(4*x+1) at h
      omega
    have mx : x=9*(x/9)+6 := by omega
    interval_cases i <;> norm_num at e <;> try omega
    have pp : p=48*(x/9)+33 := by omega
    exact div3 (by omega) (by omega)
  exact div3 (by omega) (by omega)

theorem step {n H x y : Nat} (lo : n≤x) (cut : H<48*n+16)
    (phase : x%9=6 ∨ x%3=2) (eq : 2*y=3*x+1) (safe : Safe n H x) : Safe n H y := by
  refine back (by omega) ?_
  intro i p odd cap e
  have lt := small_power (by omega : H<32*y) cap
  interval_cases i <;> norm_num at e <;> try omega
  · rwa [show p=x by omega]
  rw [show p=4*x+1 by omega]
  exact side lo cut phase

def Protected (n H x : Nat) := ∀ a, (∀ j≤a, citer j x≤H) → Safe n H (citer a x)

theorem block {n H x k q : Nat} (lo : n≤x) (cut : H<48*n+16)
    (phase : x%9=6 ∨ x%3=2) (safe : Safe n H x)
    (run : x+1=2^(k+1)*q) (low : H+2<2*3^(k+1)*q) : Protected n H x := by
  induction k generalizing x q with
  | zero =>
    have o : x%2=1 := by norm_num at run;omega
    norm_num at low run
    intro a bd
    cases a with
    | zero => exact safe
    | succ a =>
      have h := bd 1 (by omega)
      rw [citer,citer,collatz_odd o] at h
      omega
  | succ k ih =>
    rw [pow_succ,Nat.mul_right_comm] at run
    rw [pow_succ,← Nat.mul_assoc,Nat.mul_right_comm (2*_) 3] at low
    have o : x%2=1 := by omega
    let y := (3*x+1)/2
    have eq : 2*y=3*x+1 := by dsimp [y];omega
    have sy := step lo cut phase eq safe
    have next : Protected n H y := ih (q:=3*q) (by omega) (Or.inr (by omega)) sy (by rw [← Nat.mul_assoc,Nat.mul_comm _ 3,Nat.mul_assoc];omega) (by rw [← Nat.mul_assoc,Nat.mul_right_comm _ 3];omega)
    have first : citer 1 x=2*y := by rw [citer,citer,collatz_odd o,eq]
    have second : citer 2 x=y := by rw [citer,first,collatz_even (by omega)];omega
    intro a bd
    match a with
    | 0 => exact safe
    | 1 =>
      intro b w hit cap
      apply sy (b+1) w
      · rw [citer,hit];exact second
      intro j le
      by_cases l : j≤b
      · exact cap j l
      rw [show j=b+1 by omega,citer,hit,first,collatz_even (by omega)]
      have h := bd 1 le_rfl
      rw [first] at h;omega
    | a+2 =>
      rw [Nat.add_comm a 2,CollatzLeastCounterexample.citer_add,second]
      apply next
      intro j le
      rw [← second,← CollatzLeastCounterexample.citer_add]
      exact bd _ (by omega)

/-- Any smaller source meeting this prefix must pay for the end of the
prefix or for the first possible reverse branch with five doublings. -/
theorem rank_lower {n H k q : Nat} (res : n%9=6) (run : n+1=2^(k+1)*q)
    (clear : OddClearedAt n H) : 48*n+16≤H ∨ 2*3^(k+1)*q≤H+2 := by
  by_contra! small
  have ok := block le_rfl small.1 (Or.inl res) (div3 le_rfl (by omega)) run small.2
  obtain ⟨x,y,hx,lt,e⟩ := clear
  have path := (peak_component_iff_josephus_rank x.val y.val).mpr (by simpa using e)
  obtain ⟨a,b,hit,front,back⟩ := (peak_component_iff_common_iterate _ _).mp path
  rw [hx] at hit front
  have := ok a (fun j l => (front j l).2) b _ hit.symm (fun j l => (back j l).2)
  omega
theorem run_bound {j x q : Nat} (run : x+1=2^j*q) :
    ∀ t≤2*j, citer t x+2≤2*3^j*q := by
  induction j generalizing x q with
  | zero =>
    intro t le
    norm_num at run le ⊢
    rw [show t=0 by omega,citer];omega
  | succ j ih =>
    have short : x+1=2^j*(2*q) := by rw [pow_succ,Nat.mul_assoc] at run;exact run
    intro t le
    have last := JnextC.citer_two_mul_odd_residue_quotient j x (2*q) ⟨_,short⟩ short
    rw [← Nat.mul_assoc,Nat.mul_right_comm _ 2] at last
    rw [pow_succ,← Nat.mul_assoc,Nat.mul_right_comm _ 3,Nat.mul_assoc 2 (3^j) q]
    by_cases h : t≤2*j
    · have z := ih short t h
      rw [← Nat.mul_assoc,Nat.mul_right_comm _ 2,Nat.mul_assoc 2 (3^j) q] at z
      omega
    have one : citer (2*j+1) x=3*citer (2*j) x+1 := by rw [citer,collatz_odd (by omega)]
    by_cases e : t=2*j+1
    · rw [e,one];omega
    rw [show t=2*j+1+1 by omega,citer,one,collatz_even (by omega)]
    omega

theorem paired_upper {j n q H : Nat} (big : 1<n) (run : n+1=2^(j+1)*q)
    (phase : (3^j*q)%4=3) (cap : 2*3^(j+1)*q≤H+2) : OddClearedAt n H := by
  let w := n/2
  have short : w+1=2^j*q := by
    rw [pow_succ,Nat.mul_right_comm] at run
    dsimp [w];omega
  have eq : n=2*w+1 := by rw [pow_succ,Nat.mul_right_comm] at run;omega
  have meet := JosephusTrunkReplay.paired_doubling_prefix_meets short phase
  rw [← eq] at meet
  have front (t : Nat) (le : t≤2*j+3) : citer t n≤H := by
    by_cases l : t≤2*(j+1)
    · have := run_bound run t l;omega
    have endval := JnextC.citer_two_mul_odd_residue_quotient (j+1) n q ⟨_,run⟩ run
    rw [pow_succ,Nat.mul_right_comm] at endval
    have := run_bound run (2*(j+1)) le_rfl
    rw [show t=2*(j+1)+1 by omega,citer,collatz_even (by omega)]
    omega
  have back (t : Nat) (le : t≤2*j+2) : citer t w≤H := by
    by_cases l : t≤2*j
    · have h := run_bound short t l
      rw [pow_succ,← Nat.mul_assoc,Nat.mul_right_comm _ 3] at cap
      omega
    by_cases last : t=2*j+2
    · rw [last,← meet];exact front _ le_rfl
    have endval := JnextC.citer_two_mul_odd_residue_quotient j w q ⟨_,short⟩ short
    have h := run_bound short (2*j) le_rfl
    rw [show t=2*j+1 by omega,citer,collatz_even (by omega)]
    rw [pow_succ,← Nat.mul_assoc,Nat.mul_right_comm _ 3] at cap
    omega
  have p : 0<w := by omega
  let x : PeakState H := ⟨n,by omega,front 0 (by omega)⟩
  let y : PeakState H := ⟨w,p,back 0 (by omega)⟩
  have path : Relation.EqvGen PeakEdge x y := by
    apply (peak_component_iff_common_iterate x y).mpr
    exact ⟨_,_,meet,fun i l => ⟨CycleMinimal.citer_pos n (by omega) i,front i l⟩,
      fun i l => ⟨CycleMinimal.citer_pos w p i,back i l⟩⟩
  obtain ⟨z,low,e⟩ := (smaller_peak_source_iff_josephus_rank x).mp
    ⟨y,show w<n by omega,path⟩
  exact ⟨core x,z,oddAnchor_odd (show n%2=1 by omega),low,e⟩

/-- In these seven families the peak of the alternating prefix is
unavoidable, even if the other source and both clocks may vary. -/
theorem exact_seven {j n q H : Nat} (res : n%9=6) (run : n+1=2^(j+1)*q)
    (phase : (3^j*q)%4=3) (small : j≤6) :
    OddClearedAt n H ↔ 2*3^(j+1)*q≤H+2 := by
  refine ⟨?_,paired_upper (by omega) run phase⟩
  intro clear
  rcases rank_lower res run clear with high|h
  · interval_cases j <;> norm_num at run ⊢ <;> omega
  exact h

/-- The first omitted depth already permits a different smaller source.
This example attains the other term of rank_lower exactly. -/
theorem eight_sharp (H : Nat) :
    OddClearedAt 58623 H ↔ 2813920≤H := by
  constructor
  · intro clear
    have := rank_lower (k:=7) (q:=229) (by decide : 58623%9=6) (by decide) clear
    norm_num at this
    omega
  intro cap
  let x : PeakState H := ⟨58623,by decide,by omega⟩
  let y : PeakState H := ⟨45695,by decide,by omega⟩
  have path : Relation.EqvGen PeakEdge x y := by
    apply (peak_component_iff_common_iterate x y).mpr
    refine ⟨1,42,show citer 1 58623=citer 42 45695 by decide +kernel,?_,?_⟩
    · intro i le
      change 0<citer i 58623 ∧ citer i 58623≤H
      refine ⟨CycleMinimal.citer_pos _ (by decide) _,le_trans ?_ cap⟩
      interval_cases i <;> decide +kernel
    intro i le
    change 0<citer i 45695 ∧ citer i 45695≤H
    refine ⟨CycleMinimal.citer_pos _ (by decide) _,le_trans ?_ cap⟩
    interval_cases i <;> decide +kernel
  obtain ⟨z,low,e⟩ := (smaller_peak_source_iff_josephus_rank x).mp
    ⟨y,show 45695<58623 by decide,path⟩
  exact ⟨core x,z,oddAnchor_odd (show 58623%2=1 by decide),low,e⟩
end RankCut

import RankDistance
import JosephusCircleRecovery

namespace ReturnIndex
open CollatzIterate CollatzBridgeNoMeet

/-- Defer the target clock until every allowed source prefix has ended. -/
def Late (k : Nat) : Prop :=
  ∃ t≥35, ∃ l<k, Link l (citer t (Y k))

private theorem last_crossing {n B : Nat} (ini : n≤B)
    (inj : Function.Injective (fun t => citer t n)) :
    ∃ z : Nat, z%3≠0 ∧ z≤3*B+1 ∧ (∀ t, B<citer t z) ∧
      ∃ j, citer j n=z := by
  let S := {t : Nat | citer t n ≤ B}
  have fin : S.Finite := (Set.finite_Iic B).preimage inj.injOn
  have h0 : 0 ∈ S := ini
  obtain ⟨j,hj,hmax⟩ := fin.exists_maximal (show S.Nonempty from ⟨0,h0⟩)
  have up (t : Nat) (gt : j<t) : B<citer t n := by
    by_contra! h
    exact (Nat.not_le_of_gt gt) (hmax h gt.le)
  change citer j n≤B at hj
  have step := up (j+1) (by omega)
  rw [citer] at step
  have odd : citer j n%2=1 := by
    by_contra! e
    rw [collatz_even (by omega)] at step
    omega
  refine ⟨citer (j+1) n,?_,?_,?_,j+1,rfl⟩
  · rw [citer,collatz_odd odd];omega
  · rw [citer,collatz_odd odd];omega
  · intro t
    rw [← CollatzBridgeSuff.cadd]
    exact up _ (by omega)

private theorem source_lower {B z l : Nat} (hz : B<z) (link : Link l z) :
    2*B < 3*Y l := by
  obtain ⟨s,b,lt,_,eq⟩ := link
  have low := Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide : 0<2)
    (show 1≤s by omega))
  have high := Nat.mul_le_mul_left (2^s) (show B+1≤z from hz)
  rw [Nat.mul_add,Nat.mul_one] at high
  have := Nat.pow_lt_pow_right (by decide : 1<2) lt
  norm_num at low
  omega

/-- An injective orbit supplies an obstruction at every height above its start.
The obstructing index need not be the same at different heights. -/
theorem obstruction {n B : Nat} (ini : n≤B)
    (inj : Function.Injective (fun t => citer t n)) :
    ∃ k, 2*B < 3*Y k ∧ 3*Y k < 2^34*(3*B+1) ∧ ¬Late k ∧
      ∃ i j, citer i (Y k) = citer j n := by
  classical
  obtain ⟨z,nz,cap,up,j,hj⟩ := last_crossing ini inj
  let P := fun l => ∃ t, Link l (citer t z)
  obtain ⟨l,link,bnd,_⟩ := one_odd z nz
  have ex : ∃ l, P l := ⟨l,0,link⟩
  let k := Nat.find ex
  obtain ⟨t,ht⟩ := (show P k from Nat.find_spec ex)
  obtain ⟨e,le,eq⟩ := valid (citer_preserves_not_mod_three t z nz) ht
  refine ⟨k,source_lower (up t) ht,?_,?_,e,t+j,?_⟩
  · have kl : k≤l := Nat.find_min' ex (show P l from ⟨0,link⟩)
    have cmp := Nat.mul_le_mul_left (2^34) cap
    unfold Y at *
    omega
  · rintro ⟨u,hu,m,lt,hit⟩
    apply Nat.find_min ex lt
    refine ⟨u-e+t,?_⟩
    rw [CollatzBridgeSuff.cadd,← eq,← CollatzBridgeSuff.cadd,Nat.sub_add_cancel (by omega)]
    exact hit
  · rw [CollatzBridgeSuff.cadd,hj,eq]

open JosephusCircleRecovery

/-- Arbitrarily high bands with no permanent late miss. -/
def Bands : Prop := ∀ N : Nat, ∃ B≥N, ∀ k,
    2*B < 3*Y k → 3*Y k < 2^34*(3*B+1) → Late k

theorem stay_from_band {r B : Nat} (odd : r%2=1) (ini : r≤B)
    (good : ∀ k, 2*B < 3*Y k → 3*Y k < 2^34*(3*B+1) → Late k) :
    ∃ N, circleOddSeatStayCheck N r=true := by
  have dup : ¬ Function.Injective (fun t => citer t r) := by
    intro inj
    obtain ⟨k,lo,hi,bad,_⟩ := obstruction ini inj
    exact bad (good k lo hi)
  unfold Function.Injective at dup
  push Not at dup
  obtain ⟨i,j,eq,ne⟩ := dup
  have repeatPair : ∃ i j, i<j ∧ citer i r=citer j r := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨i,j,h,eq⟩
    · exact ⟨j,i,h,eq.symm⟩
  obtain ⟨a,b,lt,same⟩ := repeatPair
  have shift (m : Nat) : citer (b+m) r=citer (a+m) r := by
    rw [Nat.add_comm b,Nat.add_comm a,CollatzBridgeSuff.cadd,
      CollatzBridgeSuff.cadd m a,same]
  obtain ⟨obs,hobs⟩ := (exists_circleSweepRealizesOrbit_iff_eventually_periodic r).mpr
    ⟨a,b,lt,same,shift⟩
  exact ⟨_,((circleSweepRealizesOrbit_iff_check odd).mp hobs).2⟩

/-- Exact split. Neither the cofinal bands nor cycle clearance are assumed proved. -/
theorem band_criterion :
    (∀ n, 0<n → ∃ t, citer t n=1) ↔
    Bands ∧ (∀ N, circleOddCycleCheck N=false) := by
  constructor
  · intro h
    refine ⟨?_,(collatz_iff_circleOddCoverage_and_cycleClear.mp h).2⟩
    intro N
    refine ⟨N+32768,by omega,?_⟩
    intro k lo _
    have big : 269<k := by unfold Y at lo;omega
    obtain ⟨t,ht⟩ := h (Y k) (by unfold Y;omega)
    obtain ⟨u,le,hit⟩ := reaches_one_after_bound _ t 35 ht
    exact ⟨u,le,269,big,hit ▸ (show Link 269 1 from ⟨16,0,by decide,by decide,by decide⟩)⟩
  · rintro ⟨bands,clear⟩
    apply collatz_iff_circleOddCoverage_and_cycleClear.mpr
    refine ⟨?_,clear⟩
    intro r odd
    obtain ⟨B,le,good⟩ := bands r
    exact stay_from_band odd le good
end ReturnIndex

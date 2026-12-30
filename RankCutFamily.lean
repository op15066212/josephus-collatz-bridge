import RankCut

/-! The eighth-depth exception attains the other branch of the lower bound
on an entire progression. The source and both clocks are explicit. -/
namespace RankCutFamily
open AffineMeeting RankCut JosephusPeakBridge InverseClockChecker CollatzBridgeSuff CollatzIterate

def cert : Certificate := ⟨⟨44079842304,58623⟩,⟨34359738368,45695⟩,[true],
 [true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,false,false ]⟩

def ceiling : Form := ⟨705277476864,937973⟩

theorem odd_bounded {u f : Form} {w : List Bool} (ok : oddHeightCheck u f w=true)
    (a H : Nat) (lo : f.eval a≤H) (hi : 3*u.eval a+1≤H) :
    ∀ j≤w.length, citer j (f.eval a)≤H := by
  intro j
  induction j with
  | zero => exact fun _ => lo
  | succ j ih =>
    intro le
    rw [citer]
    rcases Nat.mod_two_eq_zero_or_one (citer j (f.eval a)) with e|o
    · rw [collatz_even e]
      have := ih (by omega)
      omega
    rw [collatz_odd o]
    have := oddHeightCheck_sound ok a j (by omega) o
    omega

theorem exact_family (a H : Nat) : OddClearedAt (44079842304*a+58623) H ↔
    48*(44079842304*a+58623)+16≤H := by
  let n := 44079842304*a+58623
  let w := 34359738368*a+45695
  have res : n%9=6 := by dsimp [n];omega
  have run : n+1=2^(7+1)*(172186884*a+229) := by dsimp [n];omega
  constructor
  · intro clear
    have h := rank_lower res run clear
    dsimp [n] at h
    omega
  intro cap
  have old : w<n := by dsimp [w,n];omega
  have wp : 0<w := by dsimp [w];omega
  have big : 0<n := by omega
  change 48*n+16≤H at cap
  have up : 3*ceiling.eval a+1≤H := by
    apply le_trans _ cap
    dsimp [ceiling,Form.eval,n];ring_nf;exact le_rfl
  have nl : n≤H := (Nat.le_mul_of_pos_left n (by decide : 0<48)).trans ((Nat.le_add_right _ _).trans cap)
  have wl : w≤H := old.le.trans nl
  have no : n%2=1 := by dsimp [n];omega
  have ne : cert.large.eval a=n := rfl
  have we : cert.small.eval a=w := rfl
  have fl := odd_bounded (by decide +kernel : oddHeightCheck ceiling cert.large cert.left=true)
    a H nl up
  have fr := odd_bounded (by decide +kernel : oddHeightCheck ceiling cert.small cert.right=true)
    a H wl up
  have eq := (Certificate.sound (by decide +kernel : cert.check=true) a).2.2.2
  rw [ne,we] at eq
  rw [ne] at fl
  rw [we] at fr
  let x : PeakState H := ⟨n,big,nl⟩
  let y : PeakState H := ⟨w,wp,wl⟩
  have path : Relation.EqvGen PeakEdge x y := by
    apply (peak_component_iff_common_iterate x y).mpr
    exact ⟨_,_,eq,fun i l => ⟨CycleMinimal.citer_pos n big i,fl i l⟩,
      fun i l => ⟨CycleMinimal.citer_pos w wp i,fr i l⟩⟩
  obtain ⟨z,low,e⟩ := (smaller_peak_source_iff_josephus_rank x).mp ⟨y,old,path⟩
  exact ⟨core x,z,oddAnchor_odd no,low,e⟩
theorem depth_eight (a : Nat) :
    let n := 44079842304*a+58623
    let q := 172186884*a+229
    n%9=6 ∧ n+1=2^8*q ∧ (3^7*q)%4=3 ∧ 48*n+16<2*3^8*q-2 := by
  dsimp
  omega
end RankCutFamily

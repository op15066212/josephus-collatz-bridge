import CollatzBridgeNoMeet
open CollatzIterate CollatzBridgeNoMeet
namespace PairedDescent

def FirstDrop (x t : ℕ) : Prop := citer t x < x ∧ ∀ i < t, x ≤ citer i x

theorem halving_test (x v p r A D : ℕ) (hp : 0 < p)
    (hx : 27*x+43 = A*r) (hu : 27*(p*v)+27 = D*r)
    (hlo : A*p ≤ 2*D) (hhi : D*r + 43*p < A*p*r + 27) :
    v < x ∧ x ≤ 2*v := by
  have low := Nat.mul_le_mul_right r hlo
  have hx' := congrArg (fun w : ℕ => p*w) hx
  ring_nf at low hx' hhi hu
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a := p)
    nlinarith only [hx', hhi, hu]
  · apply Nat.le_of_mul_le_mul_left _ hp
    nlinarith only [hx', low, hu, hp]

theorem halving_suffix (x b L v : ℕ)
    (hh : ∀ i ≤ b, x ≤ citer i x)
    (hu : citer b x = 2^L*v) (hv : v < x ∧ x ≤ 2*v) :
    FirstDrop x (b+L) := by
  refine ⟨(citer_even_suffix x b L v hu).symm ▸ hv.1, ?_⟩
  intro i hi
  by_cases ib : i ≤ b
  · exact hh i ib
  let j := i-b
  have hj : j < L := by dsimp [j]; omega
  have hz : citer b x = 2^j * (2^(L-j)*v) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hj.le, hu]
  rw [show i = b+j by dsimp [j]; omega, citer_even_suffix x b j _ hz]
  exact hv.2.trans (Nat.mul_le_mul_right v
    (show 2 ≤ 2^(L-j) from Nat.pow_one 2 ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ L-j by omega)))

theorem paired_drop (N L q r v : ℕ) (hq : q % 2 = 1) (hr : r % 2 = 1)
    (eq : 27*q+1 = 2^(N+2)*r) (ev : 3^(N+1)*r = 2^L*v+1)
    (lo : 2^(N+6)*2^L ≤ 2*3^(N+4))
    (hi : 3^(N+4)*r + 43*2^L < 2^(N+6)*2^L*r + 27) :
    citer 2 (16*q-1) = 24*q-1 ∧ FirstDrop (24*q-1) 8 ∧
    FirstDrop (16*q-1) (10+2*N+L) := by
  let z := 2^N*(3*r)-1
  have e : 81*q-1 = 4*z := by
    dsimp [z]
    rw [pow_add] at eq
    ring_nf at eq ⊢
    omega
  have h3 := odd_prefix_exit 3 (3*q) (by omega)
  have h4 := odd_prefix_exit 4 q hq
  norm_num [← mul_assoc] at h3 h4
  have k3 : citer 8 (24*q-1) = z :=
    citer_even_suffix _ 6 2 z (h3.1.trans e)
  have k4 : citer 10 (16*q-1) = z :=
    citer_even_suffix _ 8 2 z (h4.1.trans e)
  have p3 := fun i => prefix_ge 3 (24*q-1) i (by omega) (by norm_num; omega)
  have p4 := fun i => prefix_ge 4 (16*q-1) i (by omega) (by norm_num; omega)
  refine ⟨?_, ⟨by omega, ?_⟩, ?_⟩
  · change collatz (collatz (16*q-1)) = _
    rw [collatz_odd (n := 16*q-1) (by omega), collatz_even (n := 3*(16*q-1)+1) (by omega)]
    omega
  · intro i h
    by_cases a : i ≤ 6
    · exact p3 i a
    · rw [show i = 7 by omega, h3.2.2]; omega
  · have nh := odd_prefix_exit N (3*r) (by omega)
    have nz : z+1 = 2^N*(3*r) := by
      have : 0 < 2^N*(3*r) := by
        have rr : 0 < r := by omega
        positivity
      dsimp [z]; omega
    apply halving_suffix _ _ _ v
    · intro i hi'
      by_cases a : i ≤ 8
      · exact p4 i a
      by_cases b : i = 9
      · rw [b,h4.2.2]; omega
      have pre := prefix_ge N z (i-10) (by omega) ⟨3*r,nz⟩ (by omega)
      rw [show i = i-10+10 by omega, CollatzBridgeSuff.cadd, k4]
      omega
    · rw [add_comm, CollatzBridgeSuff.cadd, k4, show citer (2*N) z = _ from nh.1]
      rw [pow_succ] at ev
      rw [← mul_assoc, ev]; omega
    · apply halving_test _ _ _ r (2^(N+6)) (3^(N+4)) (by positivity) _ _ lo hi
      · rw [pow_add] at eq ⊢
        ring_nf at eq ⊢
        omega
      · rw [show N+4 = N+1+3 by omega, pow_add]
        rw [mul_right_comm, ev]; ring

theorem parameters (N L K : ℕ) (hL : 0 < L) :
    ∃ r q v : ℕ, K < r ∧ q % 2 = 1 ∧ r % 2 = 1 ∧
      27*q+1 = 2^(N+2)*r ∧ 3^(N+1)*r = 2^L*v+1 := by
  have pp : 1 < 2^L := Nat.one_lt_pow (by omega) (by decide)
  obtain ⟨a,_,ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    ((by decide : Nat.Coprime 2 27).pow_left (N+2)) (by decide)
  obtain ⟨b,_,hb⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    (((by decide : Nat.Coprime 3 2).pow_left (N+1)).pow_right L) pp
  obtain ⟨s,sa,sb⟩ := Nat.chineseRemainder
    ((by decide : Nat.Coprime 27 2).pow_right L) a b
  let r := s + (K+1)*2^L*27
  have kr : K < r := by
    have h := Nat.mul_le_mul_left (K+1) pp.le
    rw [mul_one] at h
    dsimp [r]; omega
  have ra : r ≡ a [MOD 27] := Nat.add_mul_modulus_modEq_iff.mpr sa
  have rb : r ≡ b [MOD 2^L] := by
    dsimp [r]; rw [mul_right_comm]; exact Nat.add_mul_modulus_modEq_iff.mpr sb
  have ar : (2^(N+2)*r)%27 = 1 := (ra.mul_left _).trans (show 2^(N+2)*a ≡ 1 [MOD 27] from ha)
  have br : (3^(N+1)*r)%2^L = 1 := by
    exact Eq.trans (rb.mul_left (3^(N+1))) hb
  have eq := Nat.mod_add_div (2^(N+2)*r) 27
  have ev := Nat.mod_add_div (3^(N+1)*r) (2^L)
  rw [ar, add_comm] at eq
  rw [br, add_comm] at ev
  refine ⟨r,_,_,kr,?_,?_,eq,ev.symm⟩
  · have aux : ∀ q u : ℕ, 27*q+1 = 2*u → q%2 = 1 := by intros; omega
    apply aux _ (2^(N+1)*r)
    rw [eq, pow_succ]; ring
  · have h := Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 hL)
      (show 3^(N+1)*r ≡ 1 [MOD 2^L] by
        show _ % _ = _ % _
        rw [br, Nat.mod_eq_of_lt pp])
    change 3^(N+1)*r % 2 = 1 at h
    rw [Nat.mul_mod, Nat.pow_mod] at h
    norm_num at h
    exact h

/-- For each positive N use the least L with 3^(N+4) < 2^(N+6+L).
There are arbitrarily large q at this same pair of finite first-drop times. -/
theorem many_pairs (N : ℕ) (hN : 0 < N) :
    ∃ L : ℕ, 0 < L ∧ 3^(N+4) < 2^(N+6+L) ∧
      (∀ j < L, 2^(N+6+j) ≤ 3^(N+4)) ∧
      ∀ B : ℕ, ∃ q : ℕ, B < q ∧ q%2 = 1 ∧
        citer 2 (16*q-1) = 24*q-1 ∧ FirstDrop (24*q-1) 8 ∧
        FirstDrop (16*q-1) (10+2*N+L) := by
  have big : ∃ l : ℕ, 3^(N+4) < 2^(N+6+l) :=
    ⟨3^(N+4), Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))⟩
  let L := Nat.find big
  have high : 3^(N+4) < 2^(N+6+L) := Nat.find_spec big
  have low : ∀ j < L, 2^(N+6+j) ≤ 3^(N+4) :=
    fun _ hj => le_of_not_gt (Nat.find_min big hj)
  have bound : 2^(N+6) ≤ 3^(N+4) := by
    have hh : 2^N ≤ (3:ℕ)^N := Nat.pow_le_pow_left (by decide) N
    rw [pow_add, pow_add]
    norm_num
    omega
  have pos : 0 < L := by
    by_contra! he
    rw [show L = 0 by omega, add_zero] at high
    omega
  refine ⟨L,pos,high,low,?_⟩
  intro B
  obtain ⟨r,q,v,kr,hq,hr,eq,ev⟩ := parameters N L (27*B+1+43*2^L) pos
  have qr : r ≤ 2^(N+2)*r := by
    simpa using Nat.mul_le_mul_right r (show 1 ≤ (2:ℕ)^(N+2) by exact Nat.pow_pos (by decide))
  refine ⟨q,by omega,hq,paired_drop N L q r v hq hr eq ev ?_ ?_⟩
  · rw [← pow_add, show N+6+L = N+6+(L-1)+1 by omega, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 (low (L-1) (by omega))
  · rw [← pow_add]
    have h := Nat.mul_le_mul_right r high
    rw [Nat.succ_mul] at h
    omega

end PairedDescent

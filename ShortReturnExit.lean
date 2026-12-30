import CollatzIterate
import Mathlib.Tactic.Ring

/-! Short Josephus–Collatz return streaks in the standard Collatz clock.
The exit criterion compares the endpoint with the original seed, not
merely with the state immediately before the final halvings. -/

namespace ShortReturnExit
open CollatzIterate

private theorem join (a b x : Nat) : citer (a+b) x=citer b (citer a x) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg collatz ih

private theorem short_block_clock (q : Nat) :
    citer 1 (32*q+25)=96*q+76 ∧ citer 2 (32*q+25)=48*q+38 ∧
    citer 3 (32*q+25)=24*q+19 ∧ citer 4 (32*q+25)=72*q+58 ∧
    citer 5 (32*q+25)=36*q+29 := by
  have e1 : citer 1 (32*q+25)=96*q+76 := by
    change collatz (32*q+25)=96*q+76
    rw [collatz_odd (by omega)]; omega
  have e2 : citer 2 (32*q+25)=48*q+38 := by
    change collatz (citer 1 (32*q+25))=48*q+38
    rw [e1,collatz_even (by omega)]; omega
  have e3 : citer 3 (32*q+25)=24*q+19 := by
    change collatz (citer 2 (32*q+25))=24*q+19
    rw [e2,collatz_even (by omega)]; omega
  have e4 : citer 4 (32*q+25)=72*q+58 := by
    change collatz (citer 3 (32*q+25))=72*q+58
    rw [e3,collatz_odd (by omega)]; omega
  have e5 : citer 5 (32*q+25)=36*q+29 := by
    change collatz (citer 4 (32*q+25))=36*q+29
    rw [e4,collatz_even (by omega)]; omega
  exact ⟨e1,e2,e3,e4,e5⟩

/-- The label `(2,1)` is a five-step first return to `1 mod 4` on this class. -/
theorem short_first_return (q : Nat) :
    citer 5 (32*q+25)=36*q+29 ∧ (36*q+29)%4=1 ∧
      ∀ i : Nat, 0<i → i<5 → citer i (32*q+25)%4≠1 := by
  obtain ⟨e1,e2,e3,e4,e5⟩ := short_block_clock q
  refine ⟨e5,by omega,?_⟩
  intro i lo hi
  have casesI : i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases casesI with h|h|h|h
  · rw [h,e1]; omega
  · rw [h,e2]; omega
  · rw [h,e3]; omega
  · rw [h,e4]; omega

/-- The starting congruence forces the entire n-block prefix on this
same seed. No existence of a chosen return word is assumed. -/
theorem short_streak (n x q : Nat) (entry : x+7=4*8^n*q) :
    citer (5*n) x+7=4*9^n*q ∧
      ∀ i<n, ∃ r : Nat, citer (5*i) x=32*r+25 := by
  induction n generalizing x q with
  | zero =>
    refine ⟨?_,fun i h => False.elim (Nat.not_lt_zero i h)⟩
    simpa only [citer,Nat.mul_zero,pow_zero,Nat.mul_one] using entry
  | succ n ih =>
    let v := (8:Nat)^n*q
    have entry' : x+7=32*v := by
      rw [entry,pow_succ]
      dsimp only [v]; ring
    let r := v-1
    have vr : v=r+1 := by dsimp only [r]; omega
    have xr : x=32*r+25 := by rw [vr] at entry'; omega
    let y := 36*r+29
    have step : citer 5 x=y := by
      rw [xr]
      exact (short_first_return r).1
    have sy : y+7=4*8^n*(9*q) := by
      calc
        _ = 36*(r+1) := by dsimp only [y]; ring
        _ = 36*v := by rw [← vr]
        _ = _ := by dsimp only [v]; ring
    obtain ⟨endEq,blocks⟩ := ih y (9*q) sy
    refine ⟨?_,?_⟩
    · rw [show 5*(n+1)=5+5*n by omega,join,step,endEq,pow_succ]
      ring
    · intro i hi
      cases i with
      | zero => exact ⟨r,xr⟩
      | succ i =>
        obtain ⟨r',rr⟩ := blocks i (by omega)
        refine ⟨r',?_⟩
        rw [show 5*(i+1)=5+5*i by omega,join,step,rr]

/-- Exact comparison after a short streak and an odd step followed by
b certified halvings. The comparison has no unknown orbit-height term. -/
theorem short_exit_exact {n x q b z : Nat} (entry : x+7=4*8^n*q)
    (exitEq : 3*citer (5*n) x+1=2^b*z) :
    citer (5*n+1+b) x=z ∧
      (z<x ↔ 12*9^n*q < 2^b*x+20) := by
  let y := citer (5*n) x
  have shifted : y+7=4*(9^n*q) := by
    calc
      _ = 4*9^n*q := (short_streak n x q entry).1
      _ = _ := by ring
  have odd : y%2=1 := by omega
  have first : citer (5*n+1) x=2^b*z := by
    change collatz y=2^b*z
    rw [collatz_odd odd]
    exact exitEq
  have ex : 3*y+1=2^b*z := exitEq
  have val : 12*9^n*q=2^b*z+20 := calc
    _ = 3*(4*(9^n*q)) := by ring
    _ = 3*(y+7) := by rw [shifted]
    _ = (3*y+1)+20 := by ring
    _ = _ := by rw [ex]
  refine ⟨citer_even_suffix x (5*n+1) b z first,?_⟩
  rw [val]
  constructor
  · intro h
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (by decide))) 20
  · intro h
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right h)

/-- A disjoint fourth-streak family: the 24th standard step descends
for every seed in the class, not just for the least representative. -/
theorem descent_mod131072_81913 (x : Nat) (h : x%131072=81913) :
    citer 24 x=49205+78732*(x/131072) ∧ citer 24 x<x := by
  let k := x/131072
  have xk : x=81913+131072*k := by
    have v := Nat.mod_add_div x 131072
    rw [h] at v
    exact v.symm
  have entry : x+7=4*8^4*(5+8*k) := by rw [xk]; norm_num; ring
  have y := (short_streak 4 x (5+8*k) entry).1
  change citer 20 x+7=26244*(5+8*k) at y
  have exitEq : 3*citer (5*4) x+1=2^3*(49205+78732*k) := by
    change 3*citer 20 x+1=8*(49205+78732*k)
    omega
  have endEq : citer 24 x=49205+78732*k := (short_exit_exact entry exitEq).1
  exact ⟨endEq,by rw [endEq,xk]; omega⟩

private theorem short_streak_sample_ge {n x q : Nat} (entry : x+7=4*8^n*q) :
    ∀ i≤n, x≤citer (5*i) x := by
  intro i
  induction i with
  | zero => intro _; exact le_rfl
  | succ i ih =>
    intro hi
    obtain ⟨r,hr⟩ := (short_streak n x q entry).2 i (Nat.lt_of_succ_le hi)
    have next : citer (5*(i+1)) x=36*r+29 := by
      rw [show 5*(i+1)=5*i+5 by omega,join,hr]
      exact (short_first_return r).1
    have le := ih (by omega)
    rw [hr] at le
    rw [next]
    omega

/-- For the full family q = 4k+2, the first exit after n short returns
is a two-halving return and descends locally. It descends from the
original seed exactly for n = 1 or n = 2, and increases it for n ≥ 3.
The comparisons concern the sampled return states. -/
theorem short_streak_two_halving_exit (n k : Nat) (hn : 1≤n) :
    let q := 4*k+2
    let x := 4*8^n*q-7
    let y := citer (5*n) x
    let z := 3*9^n*q-5
    (∀ i≤n, x≤citer (5*i) x) ∧
      citer (5*n+3) x=z ∧ z%4=1 ∧ z<y ∧
      (∀ i : Nat, 0<i → i<3 → citer i y%4≠1) ∧
      (z<x ↔ n≤2) ∧ (3≤n → x<z) := by
  dsimp only
  let q := 4*k+2
  let x := 4*8^n*q-7
  let y := citer (5*n) x
  let z := 3*9^n*q-5
  change (∀ i≤n, x≤citer (5*i) x) ∧
    citer (5*n+3) x=z ∧ z%4=1 ∧ z<y ∧
    (∀ i : Nat, 0<i → i<3 → citer i y%4≠1) ∧
    (z<x ↔ n≤2) ∧ (3≤n → x<z)
  have hq : 2≤q := by dsimp only [q]; omega
  have a8 : 8≤(8:Nat)^n := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<(8:Nat)) hn
  have a9 : 9≤(9:Nat)^n := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<(9:Nat)) hn
  have umin : 16≤(8:Nat)^n*q := (show 16≤8*2 by decide).trans (Nat.mul_le_mul a8 hq)
  have vmin : 18≤(9:Nat)^n*q := (show 18≤9*2 by decide).trans (Nat.mul_le_mul a9 hq)
  have entry : x+7=4*8^n*q := by
    dsimp only [x]
    rw [Nat.mul_assoc]
    omega
  have xs : x+7=4*(8^n*q) := by rw [entry,Nat.mul_assoc]
  have xp : 1<x := by omega
  have ys : y+7=4*(9^n*q) := by
    have e := (short_streak n x q entry).1
    rw [Nat.mul_assoc] at e
    exact e
  have zs : z+5=3*(9^n*q) := by
    dsimp only [z]
    rw [Nat.mul_assoc]
    omega
  have yodd : y%2=1 := by omega
  have exitEq : 3*y+1=4*z := by omega
  have zmod : z%4=1 := by
    have pmod : (9:Nat)^n%4=1 := by rw [Nat.pow_mod]; simp
    have qmod : q%4=2 := by dsimp only [q]; omega
    have vmod : ((9:Nat)^n*q)%4=2 := by rw [Nat.mul_mod,pmod,qmod]
    omega
  have zlt : z<y := by omega
  have clock : citer (5*n+3) x=z :=
    (short_exit_exact (b:=2) entry (show 3*citer (5*n) x+1=2^2*z from exitEq)).1
  have h₁ : citer 1 y=4*z := by change collatz y=4*z; rw [collatz_odd yodd]; exact exitEq
  have h₂ : citer 2 y=2*z := by
    change collatz (citer 1 y)=2*z
    rw [h₁,collatz_even (by omega)]
    omega
  have late (big : 3≤n) : x<z := by
    let r := n-3
    have nr : n=3+r := by dsimp only [r]; omega
    have base : (4:Nat)*8^n≤3*9^n := by
      rw [nr,pow_add (8:Nat),pow_add (9:Nat),← Nat.mul_assoc 4,← Nat.mul_assoc 3]
      change 2048*8^r≤2187*9^r
      exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) r)
    have cmp := Nat.mul_le_mul_right q base
    rw [Nat.mul_assoc (4:Nat),Nat.mul_assoc (3:Nat),← xs,← zs] at cmp
    omega
  refine ⟨short_streak_sample_ge entry,clock,zmod,zlt,?_,?_,late⟩
  · intro i lo hi
    have h : i=1 ∨ i=2 := by omega
    rcases h with h|h
    · rw [h,h₁]; omega
    · rw [h,h₂]; omega
  · constructor
    · intro lt
      by_contra no
      exact Nat.lt_asymm lt (late (by omega))
    · intro le
      rw [← Nat.mul_assoc 4] at xs
      rw [← Nat.mul_assoc 3] at zs
      have casesN : n=1 ∨ n=2 := by omega
      rcases casesN with h|h
      · rw [h] at xs zs
        change x+7=32*q at xs
        change z+5=27*q at zs
        omega
      · rw [h] at xs zs
        change x+7=256*q at xs
        change z+5=243*q at zs
        omega

-- Lift a solution modulo 2^h by choosing the parity of the quotient.
private theorem odd_linear_dvd_power (a c h : Nat) (odd : a%2=1) :
    ∃ k v : Nat, a*k+c=2^h*v := by
  induction h with
  | zero => exact ⟨0,c,by simp⟩
  | succ h ih =>
    obtain ⟨k,v,eq⟩ := ih
    by_cases even : v%2=0
    · refine ⟨k,v/2,?_⟩
      rw [eq,pow_succ,Nat.mul_assoc,show 2*(v/2)=v by omega]
    · refine ⟨k+2^h,(v+a)/2,?_⟩
      have e : 2*((v+a)/2)=v+a := by omega
      calc
        _ = (a*k+c)+2^h*a := by ring
        _ = 2^h*(v+a) := by rw [eq]; ring
        _ = _ := by rw [pow_succ,Nat.mul_assoc,e]

/-- For each length n ≥ 3, an entire progression of the previous
nondecreasing exit seeds has a later layer return below the original seed.
The chosen k is held fixed along each trajectory. -/
theorem second_exit_recovers_seed_with_factor (n : Nat) (hn : 3≤n) :
    ∃ k₀ : Nat, ∀ j : Nat,
      let k := k₀+2^(n+2)*j
      let q := 4*k+2
      let x := 4*8^n*q-7
      let z := 3*9^n*q-5
      ∃ w : Nat, citer (5*n+3) x=z ∧ x<z ∧
        citer (6*n+6) x=w ∧ w%4=1 ∧ w<x ∧ 3*z+1=2^(n+2)*w := by
  let A := (9:Nat)^(n+1)
  let H := (2:Nat)^n
  let C := (A-7)/2
  let P := (2:Nat)^(n+2)
  have hp : P=4*H := by dsimp only [P,H]; rw [pow_add]; ring
  have Aodd : A%2=1 := by dsimp only [A]; rw [Nat.pow_mod]; simp
  have hpH : 1≤H := Nat.pow_pos (show 0<(2:Nat) by decide)
  have A9H : 9*H≤A := by
    dsimp only [A,H]
    rw [pow_succ,Nat.mul_comm 9]
    exact Nat.mul_le_mul_right 9 (Nat.pow_le_pow_left (by decide) n)
  have ce : 2*C+7=A := by dsimp only [C]; omega
  have hc : C-H+H=C := by omega
  obtain ⟨k₀,l,base⟩ := odd_linear_dvd_power A (C-H) (n+2) Aodd
  change A*k₀+(C-H)=P*l at base
  refine ⟨k₀,?_⟩
  intro j
  dsimp only
  let k := k₀+P*j
  let q := 4*k+2
  let x := 4*8^n*q-7
  let z := 3*9^n*q-5
  let w := 4*(l+A*j)+1
  change ∃ v, citer (5*n+3) x=z ∧ x<z ∧ citer (6*n+6) x=v ∧ v%4=1 ∧ v<x ∧ 3*z+1=2^(n+2)*v
  have recovery : A*k+C=H*w := by
    calc
      _ = (A*k₀+(C-H))+H+A*P*j := by
        dsimp only [k]
        conv_lhs => rw [← hc]
        ring
      _ = _ := by rw [base,hp]; dsimp only [w]; ring
  have qlo : 2≤q := by dsimp only [q]; omega
  have nq : 1≤n := by omega
  have umin : 16≤(8:Nat)^n*q := (show 16≤8*2 by decide).trans
    (Nat.mul_le_mul (by simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<(8:Nat)) nq) qlo)
  have vmin : 18≤(9:Nat)^n*q := (show 18≤9*2 by decide).trans
    (Nat.mul_le_mul (by simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<(9:Nat)) nq) qlo)
  have xs : x+7=4*(8^n*q) := by dsimp only [x]; rw [Nat.mul_assoc]; omega
  have zs : z+5=3*(9^n*q) := by dsimp only [z]; rw [Nat.mul_assoc]; omega
  have cost : 3*z+1+14=A*q := calc
    _ = 3*(z+5) := by ring
    _ = _ := by rw [zs]; dsimp only [A]; rw [pow_succ]; ring
  have bill : A*q=4*(A*k+C)+14 := calc
    _ = 4*A*k+2*A := by dsimp only [q]; ring
    _ = 4*A*k+2*(2*C+7) := by rw [ce]
    _ = _ := by ring
  have exit : 3*z+1=P*w := by
    rw [recovery] at bill
    rw [hp,Nat.mul_assoc]
    omega
  have first := short_streak_two_halving_exit n k nq
  dsimp only at first
  rcases first with ⟨_,atZ,zmod,_,_,_,over⟩
  have atZ' : citer (5*n+3) x=z := atZ
  have zodd : z%2=1 := by
    change z%4=1 at zmod
    omega
  have e1 : citer 1 z=2^(n+2)*w := by
    change collatz z=P*w
    rw [collatz_odd zodd]
    exact exit
  have e2 := citer_even_suffix z 1 (n+2) w e1
  have xlo : (8:Nat)^n*q≤x := by omega
  have ale : A≤4*16^n := by
    let t := n-3
    have en : n=3+t := by dsimp only [t]; omega
    dsimp only [A]
    rw [en,show 3+t+1=4+t by omega,pow_add (9:Nat),pow_add (16:Nat),← Nat.mul_assoc 4]
    change 6561*9^t≤16384*16^t
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) t)
  have drop : w<x := by
    apply Nat.lt_of_mul_lt_mul_left (a:=P)
    calc
      _ = 3*z+1 := exit.symm
      _ < A*q := by omega
      _ ≤ (4*16^n)*q := Nat.mul_le_mul_right _ ale
      _ = P*(8^n*q) := by
        rw [hp,show (16:Nat)=2*8 by decide,mul_pow]
        dsimp only [H]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ xlo
  refine ⟨w,atZ',over hn,?_,by dsimp only [w]; omega,drop,exit⟩
  rw [show 6*n+6=(5*n+3)+(1+(n+2)) by omega,join,atZ']
  exact e2

/-- The later layer return of each selected orbit is below its own seed. -/
theorem second_exit_recovers_seed (n : Nat) (hn : 3≤n) :
    ∃ k₀ : Nat, ∀ j : Nat,
      let k := k₀+2^(n+2)*j
      let q := 4*k+2
      let x := 4*8^n*q-7
      let z := 3*9^n*q-5
      ∃ w : Nat, citer (5*n+3) x=z ∧ x<z ∧
        citer (6*n+6) x=w ∧ w%4=1 ∧ w<x := by
  obtain ⟨k₀,h⟩ := second_exit_recovers_seed_with_factor n hn
  refine ⟨k₀,?_⟩
  intro j
  obtain ⟨w,h₁,h₂,h₃,h₄,h₅,_⟩ := h j
  exact ⟨w,h₁,h₂,h₃,h₄,h₅⟩

/-- For every prescribed positive number of initial odd–even pairs, there
is a seed outside the easy `1 mod 4` layer whose later sampled descent
repays the growth from before entry. This is existence in each layer,
not descent for every seed in the layer. -/
theorem longer_return_repays_entry (s : Nat) (hs : 0<s) :
    ∃ r : Nat, 0<r ∧
      let n := s+3
      let x := 2^(s+1)*r-1
      let y := citer (2*s) x
      let z := citer (2*s+(5*n+3)) x
      let w := citer (2*s+(6*n+6)) x
      x%4=3 ∧ (∀ t<2*s, citer t x%4≠1) ∧
      y%4=1 ∧ x<y ∧ y<z ∧ w%4=1 ∧ w<x := by
  let n := s+3
  let U := (8:Nat)^n
  let P := (2:Nat)^(n+2)
  let A := (9:Nat)^(n+1)
  let X := (2:Nat)^s
  let Y := (3:Nat)^s
  have Upos : 0<U := Nat.pow_pos (by decide)
  have Xpos : 0<X := Nat.pow_pos (by decide)
  have Ypos : 0<Y := Nat.pow_pos (by decide)
  have Yodd : Y%2=1 := by dsimp only [Y]; rw [Nat.pow_mod]; simp
  obtain ⟨k₀,hk⟩ := second_exit_recovers_seed_with_factor n (by dsimp [n]; omega)
  -- Match the required entry using only the free seed parameter.
  let B := 2*U*(4*k₀+2)-3
  let m := 3*n+1+2+(n+2)
  let M := (2:Nat)^m
  let D := M*B-B
  have Mpos : 0<M := Nat.pow_pos (by decide)
  have Mform : M=2*U*4*P := by
    dsimp only [M,m,U,P]
    simp only [pow_add,pow_mul,pow_one,show (2:Nat)^3=8 by decide,
      show (2:Nat)^2=4 by decide]
    ring
  have Bform : B+3=2*U*(4*k₀+2) := by
    have h := Nat.mul_le_mul (show 2≤2*U by omega) (show 2≤4*k₀+2 by omega)
    dsimp only [B]
    omega
  have Bpos : 0<B := by
    have h := Nat.mul_le_mul (show 2≤2*U by omega) (show 2≤4*k₀+2 by omega)
    omega
  have Dform : D+B=M*B := by
    exact Nat.sub_add_cancel (by simpa using Nat.mul_le_mul_right B (show 1≤M by omega))
  obtain ⟨r₀,l,h₀⟩ := odd_linear_dvd_power Y D m Yodd
  change Y*r₀+D=M*l at h₀
  let r := r₀+M*B
  let j := l+(Y-1)*B
  have rpos : 0<r := Nat.add_pos_right _ (Nat.mul_pos Mpos Bpos)
  have Yr : Y*r=B+M*j := by
    have hY : Y-1+1=Y := by omega
    have hA : Y*(M*B)=M*B+M*((Y-1)*B) := by
      calc
        _ = (Y-1+1)*(M*B) := by rw [hY]
        _ = _ := by ring
    calc
      _ = (Y*r₀+D)+B+M*((Y-1)*B) := by
        dsimp only [r]
        rw [Nat.mul_add,hA,← Dform]
        ring
      _ = _ := by rw [h₀]; dsimp only [j]; ring
  let q := 4*(k₀+P*j)+2
  let x := 2^(s+1)*r-1
  let y := 4*U*q-7
  let z := 3*9^n*q-5
  have eqQ : 2*U*q=Y*r+3 := by
    calc
      _ = 2*U*(4*k₀+2)+M*j := by dsimp only [q]; rw [Mform]; ring
      _ = _ := by rw [← Bform,Yr]; omega
  have eqY : y=2*Y*r-1 := by
    dsimp only [y]
    rw [show 4*U*q=2*(2*U*q) by ring,eqQ]
    ring_nf
    omega
  have atY : citer (2*s) x=y := by
    have h := citer_odd_blocks s 1 r rpos
    rw [Nat.add_comm 1 s,pow_one] at h
    exact h.trans eqY.symm
  have pre (i : Nat) (hi : i<s) : citer (2*i) x%4=3 := by
    have h := citer_odd_blocks i (s+1-i) r rpos
    rw [show (s+1-i)+i=s+1 by omega] at h
    change citer (2*i) x=2^(s+1-i)*3^i*r-1 at h
    rw [h,show s+1-i=2+(s-1-i) by omega,pow_add,show (2:Nat)^2=4 by decide]
    simp only [Nat.mul_assoc]
    have hp : 0<2^(s-1-i)*(3^i*r) :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.pow_pos (by decide)) rpos)
    omega
  have xmod : x%4=3 := pre 0 hs
  have before (t : Nat) (ht : t<2*s) : citer t x%4≠1 := by
    let i := t/2
    have hi : i<s := by dsimp only [i]; omega
    have hp := pre i hi
    by_cases he : t%2=0
    · have ht' : t=2*i := by dsimp only [i]; omega
      rw [ht',hp]
      decide
    · have ht' : t=2*i+1 := by dsimp only [i]; omega
      rw [ht']
      change collatz (citer (2*i) x)%4≠1
      rw [collatz_odd (by omega)]
      omega
  have ymod : y%4=1 := by
    dsimp only [y]
    rw [Nat.mul_assoc]
    have qp : 0<q := by dsimp only [q]; omega
    have hp : 2≤U*q := by
      have h := Nat.mul_le_mul (show 1≤U by omega) (show 2≤q by dsimp only [q]; omega)
      simpa using h
    omega
  have xpos' : 0<X*r := Nat.mul_pos Xpos rpos
  have xEq : x=2*(X*r)-1 := by dsimp only [x,X]; rw [pow_succ]; ring_nf
  have grow : x<y := by
    have hYX : X<Y := Nat.pow_lt_pow_left (by decide) (by omega)
    have h := Nat.mul_lt_mul_of_pos_right hYX rpos
    rw [xEq,eqY,Nat.mul_assoc]
    omega
  obtain ⟨w,hz,hgain,hw,hwmod,_,hfactor⟩ := hk j
  change citer (5*n+3) y=z at hz
  change y<z at hgain
  change citer (6*n+6) y=w at hw
  change 3*z+1=P*w at hfactor
  have cost : P*w+14=A*q := by
    have qlo : 2≤q := by dsimp only [q]; omega
    have Vpos : 0<(9:Nat)^n := Nat.pow_pos (by decide)
    have vmin : 2≤(9:Nat)^n*q := by
      simpa using Nat.mul_le_mul (show 1≤(9:Nat)^n by omega) qlo
    have zs : z+5=3*(9^n*q) := by dsimp only [z]; rw [Nat.mul_assoc]; omega
    rw [← hfactor]
    calc
      _ = 3*(z+5) := by ring
      _ = _ := by rw [zs]; dsimp only [A]; rw [pow_succ]; ring
  have coeff : A*8*Y≤4*U*P*X := by
    have h : 6561*(27:Nat)^s ≤ 8192*32^s :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) s)
    rw [show (27:Nat)=9*3 by decide,mul_pow,
      show (32:Nat)=8*(2*2) by decide,mul_pow,mul_pow] at h
    have hh := Nat.mul_le_mul_left 8 h
    dsimp only [A,U,P,Y,X,n]
    simp only [pow_add]
    ring_nf at hh ⊢
    exact hh
  have wlt : w<x := by
    have hlt : w<X*r := by
      apply Nat.lt_of_mul_lt_mul_left (a:=4*U*P)
      have e : 4*U*q≤8*Y*r := by
        have hp : 0<Y*r := Nat.mul_pos Ypos rpos
        rw [show 4*U*q=2*(2*U*q) by ring,eqQ,Nat.mul_assoc]
        omega
      calc
        _ = 4*U*(P*w) := by ring
        _ < 4*U*(A*q) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        _ = A*(4*U*q) := by ring
        _ ≤ A*(8*Y*r) := Nat.mul_le_mul_left _ e
        _ = (A*8*Y)*r := by ring
        _ ≤ (4*U*P*X)*r := Nat.mul_le_mul_right _ coeff
        _ = _ := by ring
    rw [xEq]
    omega
  have atZ : citer (2*s+(5*n+3)) x=z := by rw [join,atY]; exact hz
  have atW : citer (2*s+(6*n+6)) x=w := by rw [join,atY]; exact hw
  refine ⟨r,rpos,?_⟩
  change x%4=3 ∧ (∀ t<2*s, citer t x%4≠1) ∧
    citer (2*s) x%4=1 ∧ x<citer (2*s) x ∧
    citer (2*s) x<citer (2*s+(5*n+3)) x ∧
    citer (2*s+(6*n+6)) x%4=1 ∧ citer (2*s+(6*n+6)) x<x
  simpa only [atY,atZ,atW] using And.intro xmod ⟨before,ymod,grow,hgain,hwmod,wlt⟩

/-- Between short returns the orbit can dip, but not below three quarters
of its entry height. This holds at every standard step, not just at return times. -/
private theorem short_streak_standard_window {n y q : Nat} (entry : y+7=4*8^n*q) :
    ∀ t≤5*n, 3*y≤4*citer t y ∧ (citer t y%4=1 ↔ t%5=0) := by
  intro t ht
  let i := t/5
  let j := t%5
  have ti : t=5*i+j := by dsimp only [i,j]; omega
  have jin : j<5 := by dsimp only [j]; omega
  have ii : i≤n := by omega
  have base := short_streak_sample_ge entry i ii
  by_cases hj : j=0
  · have he : t=5*i := by omega
    have hm : citer t y%4=1 := by
      rw [he]
      by_cases hie : i=n
      · rw [hie]
        have hend := (short_streak n y q entry).1
        rw [Nat.mul_assoc] at hend
        omega
      · obtain ⟨v,hv⟩ := (short_streak n y q entry).2 i (by omega)
        rw [hv]
        omega
    refine ⟨?_,by dsimp only [j] at hj; simp [hm,hj]⟩
    rw [he]
    omega
  · obtain ⟨v,hv⟩ := (short_streak n y q entry).2 i (by omega)
    have value : citer t y=citer j (32*v+25) := by rw [ti,join,hv]
    rw [hv] at base
    rw [value]
    have hm := (short_first_return v).2.2 j (by omega) jin
    refine ⟨?_,by change _ ↔ j=0; simp [hm,hj]⟩
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := short_block_clock v
    have hcases : j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
    rcases hcases with h|h|h|h
    · rw [h,h₁]; omega
    · rw [h,h₂]; omega
    · rw [h,h₃]; omega
    · rw [h,h₄]; omega

private theorem before_first_layer (s r t : Nat) (rpos : 0<r) (ht : t<2*s) :
    let x := 2^(s+1)*r-1
    x≤citer t x ∧ citer t x%4≠1 := by
  let x := 2^(s+1)*r-1
  let i := t/2
  have hi : i<s := by dsimp only [i]; omega
  have hs : (s+1-i)+i=s+1 := by omega
  have val := citer_odd_blocks i (s+1-i) r rpos
  rw [hs] at val
  change citer (2*i) x=2^(s+1-i)*3^i*r-1 at val
  have hig : x≤citer (2*i) x := by
    have aux : 2^(s+1)*r ≤ 2^(s+1-i)*3^i*r := by
      conv_lhs => rw [← hs,pow_add]
      exact Nat.mul_le_mul_right r
        (Nat.mul_le_mul_left (2^(s+1-i)) (Nat.pow_le_pow_left (by decide : (2:Nat)≤3) i))
    rw [val]
    exact Nat.sub_le_sub_right aux 1
  have hmod : citer (2*i) x%4=3 := by
    rw [val,show s+1-i=2+(s-1-i) by omega,pow_add,show (2:Nat)^2=4 by decide]
    simp only [Nat.mul_assoc]
    have hp : 0<2^(s-1-i)*(3^i*r) :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.pow_pos (by decide)) rpos)
    omega
  change x≤citer t x ∧ citer t x%4≠1
  by_cases he : t%2=0
  · have h : t=2*i := by dsimp only [i]; omega
    rw [h,hmod]
    exact ⟨hig,by decide⟩
  · have h : t=2*i+1 := by dsimp only [i]; omega
    rw [h]
    change x≤collatz (citer (2*i) x) ∧ collatz (citer (2*i) x)%4≠1
    rw [collatz_odd (by omega)]
    omega

private theorem entry_short_window {s r n q : Nat} (hs : 0<s) (rpos : 0<r)
    (entry : 2*3^s*r-1+7=4*8^n*q) :
    let x := 2^(s+1)*r-1
    ∀ t≤2*s+5*n, x≤citer t x ∧
      (citer t x%4=1 ↔ 2*s≤t ∧ (t-2*s)%5=0) := by
  let x := 2^(s+1)*r-1
  let y := 2*3^s*r-1
  have atY : citer (2*s) x=y := by
    have h := citer_odd_blocks s 1 r rpos
    rw [Nat.add_comm 1 s,pow_one] at h
    exact h
  have ratio : 4*x≤3*y := by
    have coeff : 4*2^s≤3*3^s := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show s≠0 by omega)
      rw [hk,pow_succ,pow_succ]
      have hc := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by decide : (2:Nat)≤3) k)
      omega
    have hh := Nat.mul_le_mul_right r coeff
    rw [Nat.mul_assoc,Nat.mul_assoc] at hh
    have hpos : 0<2^s*r := Nat.mul_pos (Nat.pow_pos (by decide)) rpos
    dsimp only [x,y]
    rw [pow_succ]
    rw [show (2:Nat)^s*2*r=2*(2^s*r) by ring,Nat.mul_assoc]
    omega
  change ∀ t≤2*s+5*n, x≤citer t x ∧
    (citer t x%4=1 ↔ 2*s≤t ∧ (t-2*s)%5=0)
  intro t ht
  by_cases h : t<2*s
  · obtain ⟨a,b⟩ := before_first_layer s r t rpos h
    change x≤citer t x at a
    change citer t x%4≠1 at b
    exact ⟨a,by omega⟩
  · let b := t-2*s
    have bmax : b≤5*n := by dsimp only [b]; omega
    have clock : citer t x=citer b y := by
      rw [show t=2*s+b by dsimp only [b]; omega,join,atY]
    obtain ⟨floor,ret⟩ := short_streak_standard_window entry b bmax
    change 3*y≤4*citer b y at floor
    change (citer b y%4=1 ↔ b%5=0) at ret
    change x≤citer t x ∧ (citer t x%4=1 ↔ 2*s≤t ∧ b%5=0)
    rw [clock,ret]
    exact ⟨by omega,by omega⟩

/-- Fix the first entrance time `2*s`. Even after arbitrarily many later
five-step first returns, a suitably chosen seed need not have descended at
any standard step. This rules out a bound based only on that entrance time. -/
theorem no_uniform_descent_at_fixed_layer_entry (s n : Nat) (hs : 0<s) :
    ∃ r : Nat, 0<r ∧
      let x := 2^(s+1)*r-1
      x%4=3 ∧
        ∀ t≤2*s+5*n, x≤citer t x ∧
          (citer t x%4=1 ↔ 2*s≤t ∧ (t-2*s)%5=0) := by
  let Y := (3:Nat)^s
  have Yodd : Y%2=1 := by dsimp only [Y]; rw [Nat.pow_mod]; simp
  obtain ⟨r,q,eq⟩ := odd_linear_dvd_power Y 3 (3*n+1) Yodd
  have Mform : (2:Nat)^(3*n+1)=2*8^n := by
    rw [pow_add,pow_mul,pow_one,show (2:Nat)^3=8 by decide,Nat.mul_comm]
  rw [Mform,Nat.mul_assoc] at eq
  have rpos : 0<r := by
    by_contra h
    have hr : r=0 := by omega
    rw [hr,Nat.mul_zero,Nat.zero_add] at eq
    omega
  let x := 2^(s+1)*r-1
  let y := 2*Y*r-1
  have atY : citer (2*s) x=y := by
    have h := citer_odd_blocks s 1 r rpos
    rw [Nat.add_comm 1 s,pow_one] at h
    exact h
  have entry : y+7=4*8^n*q := by
    have e : 4*8^n*q=2*(2*(8^n*q)) := by ring
    rw [e,← eq]
    dsimp only [y]
    rw [Nat.mul_assoc]
    omega
  have xmod : x%4=3 := by
    dsimp only [x]
    rw [show s+1=2+(s-1) by omega,pow_add,show (2:Nat)^2=4 by decide,Nat.mul_assoc]
    have hp : 0<2^(s-1)*r := Nat.mul_pos (Nat.pow_pos (by decide)) rpos
    omega
  exact ⟨r,rpos,xmod,entry_short_window hs rpos entry⟩

private theorem factorUntil (b u : Nat) (hb : 1<b) (hu : 0<u) :
    ∃ e r : Nat, 0<r ∧ r%b≠0 ∧ u=b^e*r := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases h : u%b=0
    · have eu : u=b*(u/b) := by
        have hh := Nat.mod_add_div u b
        rw [h,Nat.zero_add] at hh
        exact hh.symm
      have hp : 0<u/b := by
        apply Nat.pos_of_ne_zero
        intro hz
        rw [hz,Nat.mul_zero] at eu
        omega
      obtain ⟨e,r,hr,rm,eq⟩ := ih (u/b) (Nat.div_lt_self hu hb) hp
      refine ⟨e+1,r,hr,rm,?_⟩
      calc
        u = b*(u/b) := eu
        _ = b*(b^e*r) := by rw [eq]
        _ = b^(e+1)*r := by rw [pow_succ]; ring
    · exact ⟨0,u,hu,h,by simp⟩

/-- For an arbitrary fixed seed in `3 mod 4`, the first layer entrance
and the end of the maximal consecutive short-return streak are finite.
No standard step up to that cutoff descends below the original seed. -/
theorem fixed_seed_short_streak_cutoff (x : Nat) (xm : x%4=3) :
    ∃ s n : Nat, 0<s ∧
      (∀ t≤2*s+5*n, x≤citer t x ∧
        (citer t x%4=1 ↔ 2*s≤t ∧ (t-2*s)%5=0)) ∧
      citer (2*s+5*n) x%32≠25 ∧
      ((∃ t : Nat, citer t x<x) ↔
        ∃ t : Nat, citer t (citer (2*s+5*n) x)<x) := by
  obtain ⟨e,r,rpos,rm,equ⟩ := factorUntil 2 (x+1) (by decide) (by omega)
  have he : 2≤e := by
    by_contra hc
    have ee : e=0 ∨ e=1 := by omega
    rcases ee with h|h
    · rw [h,pow_zero,Nat.one_mul] at equ
      omega
    · rw [h,pow_one] at equ
      omega
  let s := e-1
  have hs : 0<s := by dsimp only [s]; omega
  have es : e=s+1 := by dsimp only [s]; omega
  have seed : x=2^(s+1)*r-1 := by rw [es] at equ; omega
  let y := 2*3^s*r-1
  have Aodd : (3:Nat)^s%2=1 := by rw [Nat.pow_mod]; simp
  have productOdd : (3:Nat)^s*r%2=1 := by rw [Nat.mul_mod,Aodd]; omega
  have ym : y%4=1 := by
    dsimp only [y]
    rw [Nat.mul_assoc]
    omega
  have atY : citer (2*s) x=y := by
    rw [seed]
    have h := citer_odd_blocks s 1 r rpos
    rw [Nat.add_comm 1 s,pow_one] at h
    exact h
  have fact : y+7=4*((y+7)/4) := by omega
  obtain ⟨n,q,_,qm,qn⟩ := factorUntil 8 ((y+7)/4) (by decide) (by omega)
  have entry : y+7=4*8^n*q := by rw [fact,qn,Nat.mul_assoc]
  have all : ∀ t≤2*s+5*n, x≤citer t x ∧
        (citer t x%4=1 ↔ 2*s≤t ∧ (t-2*s)%5=0) := by
    simpa only [← seed] using entry_short_window hs rpos entry
  have ex : citer (2*s+5*n) x%32≠25 := by
    rw [join,atY]
    intro hm
    have z := (short_streak n y q entry).1
    rw [Nat.mul_assoc] at z
    have a : (9:Nat)^n%8=1 := by rw [Nat.pow_mod]; simp
    have p : (9:Nat)^n*q%8≠0 := by rw [Nat.mul_mod,a,Nat.one_mul]; simpa using qm
    omega
  refine ⟨s,n,hs,all,ex,?_⟩
  constructor
  · rintro ⟨t,ht⟩
    have h : 2*s+5*n≤t := by
      by_contra hn
      exact (Nat.not_lt_of_ge (all t (by omega)).1) ht
    refine ⟨t-(2*s+5*n),?_⟩
    rw [← join,show 2*s+5*n+(t-(2*s+5*n))=t by omega]
    exact ht
  · rintro ⟨t,ht⟩
    exact ⟨2*s+5*n+t,by rw [join]; exact ht⟩

/-- The closed shape consisting of n five-step short blocks and one odd
step followed by b halvings forces this exact integer equation.
No bound on the period or on the seed is assumed. -/
theorem single_exit_cycle_equation {n x q b : Nat} (entry : x+7=4*8^n*q)
    (hb : 2≤b) (exitEq : 3*citer (5*n) x+1=2^b*x) :
    q*2^(3*n+b)+5 = q*3^(2*n+1)+7*2^(b-2) := by
  let y := citer (5*n) x
  have hy : y+7=4*9^n*q := (short_streak n x q entry).1
  have hz : 3*y+1=2^b*x := exitEq
  have e : 2^b*(4*8^n*q)+20=12*9^n*q+7*2^b := by
    rw [← entry]
    calc
      _ = (2^b*x)+20+7*2^b := by ring
      _ = 3*(y+7)+7*2^b := by rw [← hz]; ring
      _ = _ := by rw [hy]; ring
  have a : (2:Nat)^(3*n+b)=8^n*2^b := by rw [pow_add,pow_mul]; rfl
  have g : (3:Nat)^(2*n+1)=3*9^n := by rw [pow_add,pow_mul,pow_one]; ring
  have bpow : (2:Nat)^b=4*2^(b-2) := by
    conv_lhs => rw [show b=2+(b-2) by omega,pow_add]
    rfl
  apply Nat.eq_of_mul_eq_mul_left (show 0<4 by decide)
  calc
    _ = 2^b*(4*8^n*q)+20 := by rw [a]; ring
    _ = 12*9^n*q+7*2^b := e
    _ = _ := by rw [g,bpow]; ring

/-- A fixed actual exit can meet a strictly smaller source even if the
entire prefix through that exit stays at or above the original seed.
The smaller source is the one-odd-step, one-halving inverse of the endpoint. -/
theorem direct_exit_smaller_source {x t b z : Nat} (odd : citer t x%2=1)
    (eq : 3*citer t x+1=2^b*z) (zmod : z%3=2)
    (before : ∀ i≤t, x≤citer i x) (floor : x≤z) (gap : 2*z<3*x+1) :
    ∃ w, 0<w ∧ w<x ∧ 3*w+1=2*z ∧ citer 2 w=z ∧
      citer (t+1+b) x=z ∧ ∀ i≤t+1+b, x≤citer i x := by
  let w := (2*z-1)/3
  have fac : 3*w+1=2*z := by dsimp only [w]; omega
  have wp : 0<w := by omega
  have wl : w<x := by omega
  have meet : citer 2 w=z := by
    change collatz (collatz w)=z
    have wo : w%2=1 := by omega
    rw [collatz_odd wo,fac,collatz_even (by omega)]
    omega
  have next : citer (t+1) x=2^b*z := by
    change collatz (citer t x)=2^b*z
    rw [collatz_odd odd]
    exact eq
  have suffix (j : Nat) (hj : j≤b) :
      citer (t+1+j) x=2^(b-j)*z := by
    apply citer_even_suffix x (t+1) j (2^(b-j)*z)
    rw [← Nat.mul_assoc,← pow_add,show j+(b-j)=b by omega]
    exact next
  refine ⟨w,wp,wl,fac,meet,?_,?_⟩
  · simpa using suffix b (by omega)
  · intro i hi
    by_cases h : i≤t
    · exact before i h
    · rw [show i=t+1+(i-(t+1)) by omega,suffix _ (by omega)]
      have hp : 1≤(2:Nat)^(b-(i-(t+1))) := Nat.pow_pos (by decide)
      have hz := Nat.mul_le_mul_right z hp
      rw [Nat.one_mul] at hz
      exact floor.trans hz

/-- Realizes the short-prefix meeting certificate for a whole class
outside the elementary three-step descent layer. No seed in this class
has strict descent at any of these first eighteen standard steps. -/
theorem short_exit_meeting_mod8192_7847 (k : Nat) :
    let x := 7847+8192*k
    let w := 5587+5832*k
    let z := 8381+8748*k
    x%4=3 ∧ 0<w ∧ w<x ∧ citer 2 w=z ∧
      citer 18 x=z ∧ ∀ i≤18, x≤citer i x := by
  let x := 7847+8192*k
  let z := 8381+8748*k
  let r := 981+1024*k
  let q := 69+72*k
  let y := 17657+18432*k
  have rp : 0<r := by dsimp only [r]; omega
  have xs : x=2^(2+1)*r-1 := by dsimp only [x,r]; omega
  have ys : y=2*3^2*r-1 := by dsimp only [y,r]; omega
  have entry : y+7=4*8^2*q := by dsimp only [y,q]; omega
  have first : citer 4 x=y := by
    rw [xs,ys]
    exact citer_odd_blocks 2 1 r rp
  have hwin := entry_short_window (s:=2) (n:=2) (q:=q) (by decide) rp (by rw [← ys]; exact entry)
  have before : ∀ i≤14, x≤citer i x := by
    intro i hi
    rw [xs]
    exact (hwin i hi).1
  have endEq := (short_streak 2 y q entry).1
  have last : citer 14 x=22349+23328*k := by
    rw [show 14=4+5*2 by decide,join,first]
    dsimp only [q] at endEq
    omega
  obtain ⟨w,wp,wl,fac,meet,atZ,noDescent⟩ :=
    direct_exit_smaller_source (x:=x) (t:=14) (b:=3) (z:=z)
      (by rw [last]; omega) (by rw [last]; dsimp only [z]; omega)
      (by dsimp only [z]; omega) before (by dsimp only [x,z]; omega)
      (by dsimp only [x,z]; omega)
  have wEq : w=5587+5832*k := by dsimp only [z] at fac; omega
  subst w
  exact ⟨by omega,wp,wl,meet,atZ,noDescent⟩

/-- This class is excluded from the least-positive-counterexample
problem by the meeting, not by asserting that the shared endpoint is
smaller than the original seed. -/
theorem short_exit_meeting_reaches_one_of_smaller (k : Nat)
    (smaller : ∀ w, 0<w → w<7847+8192*k → ∃ a, citer a w=1) :
    ∃ a, citer a (7847+8192*k)=1 := by
  obtain ⟨_,wp,wl,fromW,fromX,_⟩ := short_exit_meeting_mod8192_7847 k
  obtain ⟨a,hit⟩ := smaller _ wp wl
  cases a with
  | zero => simp [citer] at hit; omega
  | succ a =>
    cases a with
    | zero =>
      change collatz (5587+5832*k)=1 at hit
      have ho : (5587+5832*k)%2=1 := by omega
      rw [collatz_odd ho] at hit
      omega
    | succ a =>
      refine ⟨18+a,?_⟩
      rw [join,fromX,← fromW,← join]
      simpa only [show a+1+1=2+a by omega] using hit

/-- The residue test is essential for this particular inverse: the
exit 13 is within the height window of 11, but no one-step odd source
followed by one halving can land there. -/
theorem direct_exit_smaller_source_residue_needed :
    citer 5 11=13 ∧ 11≤13 ∧ 2*13<3*11+1 ∧
      (∀ i≤5, 11≤citer i 11) ∧ ¬ ∃ w : Nat, 3*w+1=2*13 := by
  refine ⟨by decide,by decide,by decide,?_,by omega⟩
  intro i hi
  have casesI : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases casesI with h|h|h|h|h|h <;> rw [h] <;> decide

/-- At an endpoint at or above the original seed, this is the complete
test for smaller sources with exactly one odd step and a positive
number of halvings, not just a sufficient choice of a halving count. -/
theorem smaller_one_odd_source_iff {x z : Nat} (floor : x≤z) :
    (∃ w b : Nat, 0<w ∧ w<x ∧ 0<b ∧ 3*w+1=2^b*z) ↔
      z%3=2 ∧ 2*z<3*x+1 := by
  constructor
  · rintro ⟨w,b,wp,wl,bp,eq⟩
    have one : b=1 := by
      by_contra h
      have le : 4≤(2:Nat)^b := by
        simpa only [show (2:Nat)^2=4 by decide] using
          Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 2≤b by omega)
      have hz := Nat.mul_le_mul_right z le
      rw [← eq] at hz
      omega
    rw [one,pow_one] at eq
    omega
  · rintro ⟨zm,gap⟩
    let w := (2*z-1)/3
    have eq : 3*w+1=2*z := by dsimp only [w]; omega
    exact ⟨w,1,by omega,by omega,by decide,by simpa only [pow_one] using eq⟩

-- Propagate the coefficient alongside a single reference trajectory.
private def clockRate (x a : Nat) : Nat → Nat
  | 0 => a
  | t+1 =>
    if citer t x%2=0 then clockRate x a t/2 else 3*clockRate x a t

private theorem citer_clock_lift (x a t k : Nat)
    (aligned : ∀ j<t, clockRate x a j%2=0) :
    citer t (x+a*k)=citer t x+clockRate x a t*k := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let y := citer t x
    let r := clockRate x a t
    have hr : r%2=0 := aligned t (by omega)
    have hm : (y+r*k)%2=y%2 := by
      rw [Nat.add_mod,Nat.mul_mod,hr,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]
    change collatz (citer t (x+a*k))=collatz y+clockRate x a (t+1)*k
    rw [ih (fun j hj => aligned j (by omega))]
    change collatz (y+r*k)=collatz y+clockRate x a (t+1)*k
    by_cases he : y%2=0
    · have h : (y+r*k)%2=0 := hm.trans he
      rw [collatz_even h,collatz_even he,clockRate,ite_eq_left he]
      change (y+r*k)/2=y/2+(r/2)*k
      have yr : 2*(y/2)=y := by omega
      have rr : 2*(r/2)=r := by omega
      rw [show y+r*k=2*(y/2+(r/2)*k) by rw [Nat.mul_add,← Nat.mul_assoc,yr,rr]]
      exact Nat.mul_div_cancel_left _ (by decide)
    · have ho : y%2=1 := by omega
      rw [collatz_odd (hm.trans ho),collatz_odd ho,clockRate,ite_eq_right he]
      change 3*(y+r*k)+1=3*y+1+3*r*k
      ring

private theorem two_odd_meeting_reference (t : Nat) (ht : t≤38) :
    let y := citer t 31999
    let r := clockRate 31999 25165824 t
    31999≤y ∧ 25165824≤r ∧ r%3=0 ∧
      (y%3≠2 ∨ (3*31999+1≤2*y ∧ 3*25165824≤2*r)) ∧
      (t<38 → r%2=0) := by
  have h : (List.range 39).all (fun t =>
    let y := citer t 31999
    let r := clockRate 31999 25165824 t
    decide (31999≤y ∧ 25165824≤r ∧ r%3=0 ∧
      (y%3≠2 ∨ (3*31999+1≤2*y ∧ 3*25165824≤2*r)) ∧
      (t<38 → r%2=0))) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h t (List.mem_range.mpr (by omega)))

/-- A class where the smaller-source search must go beyond one odd step:
no descent and no one-odd-plus-halvings certificate at any of the first
38 target steps, but a smaller source meets at time 38 using two odd steps. -/
theorem two_odd_meeting_mod25165824_31999 (k : Nat) :
    let x := 31999+25165824*k
    let w := 24327+19131876*k
    let z := 54737+43046721*k
    0<w ∧ w<x ∧ citer 38 x=z ∧ citer 4 w=z ∧ countOdd 4 w=2 ∧
      ∀ t≤38, x≤citer t x ∧
        ¬ ∃ u b : Nat, 0<u ∧ u<x ∧ 0<b ∧ 3*u+1=2^b*citer t x := by
  let x := 31999+25165824*k
  let w := 24327+19131876*k
  let z := 54737+43046721*k
  have target (t : Nat) (ht : t≤38) : citer t x =
      citer t 31999+clockRate 31999 25165824 t*k := by
    exact citer_clock_lift _ _ _ _ (fun j hj =>
      (two_odd_meeting_reference j (by omega)).2.2.2.2 (by omega))
  have atZ : citer 38 x=z := by
    rw [target 38 (by decide)]
    rfl
  have align : ∀ j<4, clockRate 24327 19131876 j%2=0 := by
    intro j h
    have all : (List.range 4).all (fun i =>
      decide (clockRate 24327 19131876 i%2=0)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp all j (List.mem_range.mpr h))
  have fromW : citer 4 w=z := by
    change citer 4 (24327+19131876*k)=z
    rw [citer_clock_lift _ _ _ _ align]
    rfl
  have co : countOdd 4 w=2 := by
    have p : w%2=1 := by dsimp only [w]; omega
    have a : collatz w=72982+57395628*k := by rw [collatz_odd p]; dsimp only [w]; omega
    have b : collatz (72982+57395628*k)=36491+28697814*k := by
      rw [collatz_even (by omega)]; omega
    have c : collatz (36491+28697814*k)=109474+86093442*k := by
      rw [collatz_odd (by omega)]; omega
    simp only [countOdd, a,b,c,show ¬ w%2=0 by omega,
      show (72982+57395628*k)%2=0 by omega,
      show ¬ (36491+28697814*k)%2=0 by omega,
      show (109474+86093442*k)%2=0 by omega,
      ite_eq_left,ite_false]
  refine ⟨by omega,by omega,atZ,fromW,co,?_⟩
  intro t ht
  let y := citer t 31999
  let r := clockRate 31999 25165824 t
  obtain ⟨hy,hr,hr3,hm,_⟩ := two_odd_meeting_reference t ht
  change 31999≤y at hy
  change 25165824≤r at hr
  change r%3=0 at hr3
  change y%3≠2 ∨ (3*31999+1≤2*y ∧ 3*25165824≤2*r) at hm
  have te : citer t x=y+r*k := target t ht
  have floor : x≤citer t x := by
    rw [te]
    exact Nat.add_le_add hy (Nat.mul_le_mul_right k hr)
  refine ⟨floor,?_⟩
  intro one
  obtain ⟨zm,height⟩ := (smaller_one_odd_source_iff floor).mp one
  rw [te] at zm height
  rcases hm with h|⟨h,hk⟩
  · rw [Nat.add_mod,Nat.mul_mod,hr3,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod] at zm
    exact h zm
  · have hkk := Nat.mul_le_mul_right k hk
    rw [Nat.mul_assoc,Nat.mul_assoc] at hkk
    dsimp only [x] at height
    omega

/-- The short-word entrance divisibility is necessary as well as
sufficient: a genuine string of short blocks cannot come from another
residue whose iterated formula only agrees at its endpoint. -/
theorem short_streak_factor (n w : Nat) (hw : w%4=1)
    (labels : ∀ i < n, ∃ r : Nat, citer (5*i) w=32*r+25) :
    ∃ q : Nat, w+7=4*8^n*q ∧ citer (5*n) w+7=4*9^n*q := by
  induction n generalizing w with
  | zero =>
    refine ⟨(w+7)/4,?_,?_⟩
    · simp only [pow_zero,Nat.mul_one]; omega
    · simp only [citer,pow_zero,Nat.mul_one]; omega
  | succ n ih =>
    obtain ⟨r,wr⟩ := labels 0 (by omega)
    change w=32*r+25 at wr
    let y := citer 5 w
    have hy : y=36*r+29 := by
      dsimp only [y]
      rw [wr]
      exact (short_first_return r).1
    have ym : y%4=1 := by omega
    have tail : ∀ i < n, ∃ s : Nat, citer (5*i) y=32*s+25 := by
      intro i hi
      obtain ⟨s,hs⟩ := labels (i+1) (by omega)
      rw [show 5*(i+1)=5+5*i by omega,join] at hs
      exact ⟨s,hs⟩
    obtain ⟨q,hq,_⟩ := ih y ym tail
    have div9 : 8^n ∣ 9*(r+1) := by
      have e : 4*(9*(r+1))=4*(8^n*q) := by
        rw [Nat.mul_assoc] at hq
        rw [← hq,hy]
        omega
      exact ⟨q,Nat.eq_of_mul_eq_mul_left (by decide) e⟩
    have cop : Nat.Coprime (8^n) 9 := (by decide : Nat.Coprime 8 9).pow_left n
    obtain ⟨u,eu⟩ := cop.dvd_of_dvd_mul_left div9
    have start : w+7=4*8^(n+1)*u := by
      rw [wr,pow_succ,show 32*r+25+7=32*(r+1) by omega,eu]
      ring
    exact ⟨u,start,(short_streak (n+1) w u start).1⟩

/-- Solve the backwards smaller-source question for any prescribed
number of actual short blocks. No bound on seed sizes enters. -/
theorem short_inverse_smaller_iff (x z n : Nat) :
    (∃ w : Nat, 0 < w ∧ w < x ∧ w%4=1 ∧ citer (5*n) w=z ∧
      ∀ i < n, ∃ r : Nat, citer (5*i) w=32*r+25) ↔
    ∃ q : Nat, z+7=4*9^n*q ∧ 7 < 4*8^n*q ∧ 4*8^n*q < x+7 := by
  constructor
  · rintro ⟨w,wp,wx,wm,hit,word⟩
    obtain ⟨q,hstart,hend⟩ := short_streak_factor n w wm word
    rw [hit] at hend
    exact ⟨q,hend,by omega,by omega⟩
  · rintro ⟨q,hend,hp,hsmall⟩
    let w := 4*8^n*q-7
    have entry : w+7=4*8^n*q := by dsimp only [w]; omega
    have mod4 : w%4=1 := by rw [Nat.mul_assoc] at entry; omega
    obtain ⟨hit,word⟩ := short_streak n w q entry
    exact ⟨w,by omega,by omega,mod4,by omega,word⟩

/-- Once the full factor of 9 has been removed from the endpoint's
shifted coordinate, testing its deepest short inverse suffices. -/
theorem short_inverse_maximal_depth {x z N Q : Nat}
    (factor : z+7=4*9^N*Q) (last : Q%9≠0) :
    (∃ n w : Nat, 0 < w ∧ w < x ∧ w%4=1 ∧ citer (5*n) w=z ∧
      ∀ i < n, ∃ r : Nat, citer (5*i) w=32*r+25) ↔
    7 < 4*8^N*Q ∧ 4*8^N*Q < x+7 := by
  have hQ : 0 < Q := by omega
  constructor
  · rintro ⟨n,w,wp,wx,wm,hit,labels⟩
    obtain ⟨q,endEq,_,small⟩ :=
      (short_inverse_smaller_iff x z n).mp ⟨w,wp,wx,wm,hit,labels⟩
    have pp : 4*9^N > 0 := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    have hn : n ≤ N := by
      apply Nat.le_of_not_gt
      intro h
      have powEq : 9^n=9^N*(9*9^(n-(N+1))) := by
        conv_lhs => rw [show n=N+(1+(n-(N+1))) by omega,pow_add,pow_add,pow_one]
      have e : (4*9^N)*Q=(4*9^N)*(9*(9^(n-(N+1))*q)) := by
        rw [← factor,endEq,powEq]
        ring
      have q9 := Nat.eq_of_mul_eq_mul_left pp e
      exact last (by rw [q9,Nat.mul_mod]; simp)
    have expEq : n+(N-n)=N := by omega
    have qEq : q=9^(N-n)*Q := by
      have e : (4*9^n)*q=(4*9^n)*(9^(N-n)*Q) := by
        have scale : (9:Nat)^N=9^n*9^(N-n) := by
          conv_lhs => rw [← expEq,pow_add]
        rw [← endEq,factor,scale]
        ring
      exact Nat.eq_of_mul_eq_mul_left
        (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) e
    have le : 4*8^N*Q≤4*8^n*q := by
      have v := Nat.pow_le_pow_left (by decide : (8:Nat)≤9) (N-n)
      calc
        _ = (4*8^n)*(8^(N-n)*Q) := by
          conv_lhs => rw [← expEq,pow_add]
          ring
        _ ≤ (4*8^n)*(9^(N-n)*Q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ v)
        _ = _ := by rw [qEq]
    have pos : 7 < 4*8^N*Q := by
      cases N with
      | zero =>
        simp only [pow_zero,Nat.mul_one] at factor ⊢
        omega
      | succ N =>
        rw [pow_succ]
        have u : 0 < 8^N*Q := Nat.mul_pos (Nat.pow_pos (by decide)) hQ
        rw [show 4*((8:Nat)^N*8)*Q=32*(8^N*Q) by ring]
        omega
    exact ⟨pos,Nat.lt_of_le_of_lt le small⟩
  · rintro ⟨pos,small⟩
    obtain ⟨w,h⟩ := (short_inverse_smaller_iff x z N).mpr ⟨Q,factor,pos,small⟩
    exact ⟨N,w,h⟩

/-- Two routes meet at the first layer entrance: the original seed
takes a single odd-even pair, while the alternative source takes
exactly t+1 short returns. The comparison switches at four short blocks. -/
theorem short_reverse_meets_first_entrance (t q : Nat) (hq : 0 < q) :
    let x := 24*9^t*q-5
    let w := 4*8^(t+1)*q-7
    let y := 4*9^(t+1)*q-7
    0 < w ∧ x%4=3 ∧ citer 2 x=y ∧ citer (5*(t+1)) w=y ∧
      (∀ i≤2, x≤citer i x) ∧ (w<x ↔ 3≤t) := by
  let x := 24*9^t*q-5
  let w := 4*8^(t+1)*q-7
  let y := 4*9^(t+1)*q-7
  have a9 : 0 < (9:Nat)^t*q := Nat.mul_pos (Nat.pow_pos (by decide)) hq
  have a8 : 0 < (8:Nat)^t*q := Nat.mul_pos (Nat.pow_pos (by decide)) hq
  have xs : x+5=24*(9^t*q) := by dsimp only [x]; rw [Nat.mul_assoc]; omega
  have ws : w+7=32*(8^t*q) := by
    dsimp only [w]
    rw [pow_succ,show 4*((8:Nat)^t*8)*q=32*(8^t*q) by ring]
    omega
  have ys : y+7=36*(9^t*q) := by
    dsimp only [y]
    rw [pow_succ,show 4*((9:Nat)^t*9)*q=36*(9^t*q) by ring]
    omega
  have entry : w+7=4*8^(t+1)*q := by rw [ws,pow_succ]; ring
  have yEq : y+7=4*9^(t+1)*q := by rw [ys,pow_succ]; ring
  have wp : 0 < w := by omega
  have xm : x%4=3 := by omega
  have at1 : citer 1 x=3*x+1 := by
    change collatz x=3*x+1
    exact collatz_odd (by omega)
  have at2 : citer 2 x=y := by
    change collatz (citer 1 x)=y
    rw [at1,collatz_even (by omega : (3*x+1)%2=0)]
    omega
  have atW : citer (5*(t+1)) w=y := by
    have h := (short_streak (t+1) w q entry).1
    omega
  refine ⟨wp,xm,at2,atW,?_,?_⟩
  · intro i hi
    have casesI : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases casesI with h|h|h
    · subst i; exact Nat.le_refl _
    · rw [h,at1]; omega
    · rw [h,at2]; omega
  · constructor
    · intro small
      by_contra h
      have e : t=0 ∨ t=1 ∨ t=2 := by omega
      rcases e with h0|h1|h2
      · rw [h0] at xs ws
        simp only [pow_zero,Nat.one_mul] at xs ws
        omega
      · rw [h1] at xs ws
        simp only [pow_one] at xs ws
        omega
      · rw [h2] at xs ws
        simp only [show (9:Nat)^2=81 by decide,show (8:Nat)^2=64 by decide] at xs ws
        omega
    · intro ht
      have et : t=3+(t-3) := by omega
      have h : 32*8^t≤24*9^t := by
        rw [et,pow_add,pow_add,← Nat.mul_assoc,← Nat.mul_assoc]
        change 16384*8^(t-3)≤17496*9^(t-3)
        exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
      have hq' := Nat.mul_le_mul_right q h
      rw [Nat.mul_assoc,Nat.mul_assoc] at hq'
      omega

/-- For endpoints of exact short inverse depth t+1, no other number
of short blocks can supply a smaller source on the failing side. -/
theorem short_reverse_first_entrance_exists_iff (t q : Nat) (hq : 0 < q)
    (hq9 : q%9≠0) :
    let x := 24*9^t*q-5
    let y := 4*9^(t+1)*q-7
    (∃ n w : Nat, 0 < w ∧ w < x ∧ w%4=1 ∧ citer (5*n) w=y ∧
      ∀ i < n, ∃ r : Nat, citer (5*i) w=32*r+25) ↔ 3≤t := by
  let x := 24*9^t*q-5
  let y := 4*9^(t+1)*q-7
  let w := 4*8^(t+1)*q-7
  have yEq : y+7=4*9^(t+1)*q := by
    have hp : 0 < (9:Nat)^t*q := Nat.mul_pos (Nat.pow_pos (by decide)) hq
    dsimp only [y]
    rw [pow_succ,show 4*((9:Nat)^t*9)*q=36*(9^t*q) by ring]
    omega
  obtain ⟨wp,_,_,_,_,compare⟩ := short_reverse_meets_first_entrance t q hq
  change 0 < w at wp
  change (w < x ↔ 3≤t) at compare
  change (∃ n u : Nat, 0 < u ∧ u < x ∧ u%4=1 ∧ citer (5*n) u=y ∧
    ∀ i < n, ∃ r : Nat, citer (5*i) u=32*r+25) ↔ 3≤t
  rw [short_inverse_maximal_depth yEq hq9,← compare]
  dsimp only [w] at wp ⊢
  omega

/-- Following a pure short streak preserves the least pure-short
source. In particular it cannot create a new source below a fixed
threshold, however many short blocks are traversed. -/
theorem short_inverse_invariant_along_streak {x y n q : Nat}
    (entry : y+7=4*8^n*q) :
    (∃ j w : Nat, 0 < w ∧ w < x ∧ w%4=1 ∧ citer (5*j) w=citer (5*n) y ∧
      ∀ i < j, ∃ r : Nat, citer (5*i) w=32*r+25) ↔
    (∃ j w : Nat, 0 < w ∧ w < x ∧ w%4=1 ∧ citer (5*j) w=y ∧
      ∀ i < j, ∃ r : Nat, citer (5*i) w=32*r+25) := by
  have hq : 0 < q := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,Nat.mul_zero] at entry
    omega
  obtain ⟨m,Q,_,last,factor⟩ := factorUntil 9 q (by decide) hq
  have qLast : (8^n*Q)%9≠0 := by
    intro bad
    have h : 9 ∣ 8^n*Q := Nat.dvd_of_mod_eq_zero bad
    have co : Nat.Coprime 9 (8^n) := (by decide : Nat.Coprime 9 8).pow_right n
    exact last (Nat.mod_eq_zero_of_dvd (co.dvd_of_dvd_mul_left h))
  have yFact : y+7=4*9^m*(8^n*Q) := by rw [entry,factor]; ring
  have zFact : citer (5*n) y+7=4*9^(n+m)*Q := by
    rw [(short_streak n y q entry).1,factor,pow_add]
    ring
  rw [short_inverse_maximal_depth zFact last,short_inverse_maximal_depth yFact qLast]
  rw [pow_add]
  have e : 4*(8^n*8^m)*Q=4*8^m*(8^n*Q) := by ring
  rw [e]

/-- When entry takes at least two odd-even pairs, its shifted coordinate
has no factor 9. Neither entry nor any subsequent pure-short return
can receive a strictly smaller source through a pure-short word. -/
theorem long_entry_short_returns_no_smaller {s r n q : Nat}
    (hs : 2 ≤ s) (rp : 0 < r)
    (entry : (2*3^s*r-1)+7=4*8^n*q) :
    let x := 2^(s+1)*r-1
    (∀ a ≤ 2*s+5*n, x ≤ citer a x) ∧
    ∀ j ≤ n, ¬ ∃ k w : Nat, 0 < w ∧ w < x ∧ w%4=1 ∧
      citer (5*k) w=citer (2*s+5*j) x ∧
      ∀ i < k, ∃ v : Nat, citer (5*i) w=32*v+25 := by
  let x := 2^(s+1)*r-1
  let y := 2*3^s*r-1
  have atY : citer (2*s) x=y := by
    have h := citer_odd_blocks s 1 r rp
    simpa only [Nat.add_comm 1 s,pow_one] using h
  have h9 : (y+7)%9=6 := by
    have e : (3:Nat)^s=9*3^(s-2) := by
      conv_lhs => rw [show s=2+(s-2) by omega,pow_add]
      rfl
    have p : 0 < 3^s*r := Nat.mul_pos (Nat.pow_pos (by decide)) rp
    have hy : y+7=2*(3^s*r)+6 := by dsimp only [y]; rw [Nat.mul_assoc]; omega
    rw [hy,e]
    have v : 2*(9*3^(s-2)*r)+6=9*(2*3^(s-2)*r)+6 := by ring
    rw [v]
    omega
  change y+7=4*8^n*q at entry
  have yFact : y+7=4*9^0*((y+7)/4) := by
    rw [Nat.mul_assoc] at entry
    rw [pow_zero,Nat.mul_one]
    omega
  have last : ((y+7)/4)%9≠0 := by
    intro bad
    simp only [pow_zero,Nat.mul_one] at yFact
    omega
  have pref := entry_short_window (show 0 < s by omega) rp entry
  have xy : x ≤ y := by
    have h := (pref (2*s) (by omega)).1
    change x ≤ citer (2*s) x at h
    simpa only [atY] using h
  refine ⟨fun a ha => (pref a ha).1,?_⟩
  intro j hj
  have ej : j+(n-j)=n := by omega
  have start : y+7=4*8^j*(8^(n-j)*q) := by
    have e : (8:Nat)^n=8^j*8^(n-j) := by
      conv_lhs => rw [← ej,pow_add]
    rw [entry,e]
    ring
  change ¬ ∃ k w : Nat, 0 < w ∧ w < x ∧ w%4=1 ∧
    citer (5*k) w=citer (2*s+5*j) x ∧
    ∀ i < k, ∃ v : Nat, citer (5*i) w=32*v+25
  rw [join,atY,short_inverse_invariant_along_streak start,
    short_inverse_maximal_depth yFact last]
  simp only [pow_zero,Nat.mul_one] at yFact ⊢
  omega

/-- For every fixed seed in `7 mod 8`, the first layer entrance and
every subsequent initial short return have no strictly smaller
pure-short source. The maximal run length here is read from this seed. -/
theorem fixed_mod8_seven_short_cutoff_no_smaller (x : Nat) (hx : x%8=7) :
    ∃ s n : Nat, 2 ≤ s ∧
      (∀ t ≤ 2*s+5*n, x ≤ citer t x ∧
        (citer t x%4=1 ↔ 2*s≤t ∧ (t-2*s)%5=0)) ∧
      citer (2*s+5*n) x%32≠25 ∧
      ∀ j ≤ n, ¬ ∃ k w : Nat, 0 < w ∧ w < x ∧ w%4=1 ∧
        citer (5*k) w=citer (2*s+5*j) x ∧
        ∀ i < k, ∃ r : Nat, citer (5*i) w=32*r+25 := by
  obtain ⟨e,r,rp,rm,factor⟩ := factorUntil 2 (x+1) (by decide) (by omega)
  have he : 3 ≤ e := by
    apply Nat.le_of_not_gt
    intro hn
    have casesE : e=0 ∨ e=1 ∨ e=2 := by omega
    rcases casesE with h|h|h
    · rw [h,pow_zero,Nat.one_mul] at factor
      omega
    · rw [h,pow_one] at factor
      omega
    · rw [h,show (2:Nat)^2=4 by decide] at factor
      omega
  let s := e-1
  have es : e=s+1 := by dsimp only [s]; omega
  have hs : 2 ≤ s := by dsimp only [s]; omega
  have seed : x=2^(s+1)*r-1 := by rw [es] at factor; omega
  let y := 2*3^s*r-1
  have atY : citer (2*s) x=y := by
    rw [seed]
    have h := citer_odd_blocks s 1 r rp
    simpa only [Nat.add_comm 1 s,pow_one] using h
  have ym : y%4=1 := by
    have a : (3:Nat)^s%2=1 := by rw [Nat.pow_mod]; simp
    have b : (3:Nat)^s*r%2=1 := by rw [Nat.mul_mod,a]; omega
    dsimp only [y]
    rw [Nat.mul_assoc]
    omega
  have fact : y+7=4*((y+7)/4) := by omega
  obtain ⟨n,q,_,qm,qn⟩ := factorUntil 8 ((y+7)/4) (by decide) (by omega)
  have entry : y+7=4*8^n*q := by rw [fact,qn,Nat.mul_assoc]
  have ex : citer (2*s+5*n) x%32≠25 := by
    rw [join,atY]
    intro hm
    have z := (short_streak n y q entry).1
    rw [Nat.mul_assoc] at z
    have a : (9:Nat)^n%8=1 := by rw [Nat.pow_mod]; simp
    have b : (9:Nat)^n*q%8≠0 := by rw [Nat.mul_mod,a,Nat.one_mul]; simpa using qm
    omega
  have all := entry_short_window (show 0 < s by omega) rp entry
  have no := (long_entry_short_returns_no_smaller hs rp entry).2
  rw [← seed] at all no
  exact ⟨s,n,hs,all,ex,no⟩

/-- After exactly two entry pairs and at least two short blocks, a
direct three-halving exit really supplies a smaller one-odd source
exactly up to four short blocks. The threshold compares with the
original seed, not the layer entrance. -/
theorem two_pair_three_halving_meeting_iff {r n q u : Nat}
    (hr : 3 ≤ r) (hn : 2 ≤ n)
    (entry : (2*3^2*r-1)+7=4*8^n*q)
    (exitEq : 3*citer (5*n) (2*3^2*r-1)+1=2^3*u) :
    let x := 8*r-1
    x ≤ u ∧ citer (4+5*n+4) x=u ∧
      ((∃ w b : Nat, 0 < w ∧ w < x ∧ 0 < b ∧ 3*w+1=2^b*u) ↔ n≤4) ∧
      (n≤4 → ∃ w : Nat, 0 < w ∧ w < x ∧ citer 2 w=u ∧
        ∀ a ≤ 4+5*n+4, x ≤ citer a x) := by
  let x := 8*r-1
  let y := 2*3^2*r-1
  let z := citer (5*n) y
  have rp : 0 < r := by omega
  change y+7=4*8^n*q at entry
  change 3*z+1=2^3*u at exitEq
  have yEq : y+7=18*r+6 := by
    dsimp only [y]
    rw [show (3:Nat)^2=9 by decide]
    omega
  have base : 8^n*(z+7)=9^n*(18*r+6) := by
    rw [← yEq,entry]
    change 8^n*(citer (5*n) y+7)=_
    rw [(short_streak n y q entry).1]
    ring
  have up (m : Nat) (hm : n≤m) : 8^m*(z+7)≤9^m*(18*r+6) := by
    have h : m=n+(m-n) := by omega
    have le := Nat.pow_le_pow_left (by decide : (8:Nat)≤9) (m-n)
    have h8 : (8:Nat)^m=8^(m-n)*8^n := by
      conv_lhs => rw [h,pow_add]
      rw [Nat.mul_comm]
    have h9 : (9:Nat)^m=9^(m-n)*9^n := by
      conv_lhs => rw [h,pow_add]
      rw [Nat.mul_comm]
    rw [h8,h9,Nat.mul_assoc,Nat.mul_assoc,base]
    exact Nat.mul_le_mul_right _ le
  have down (m : Nat) (hm : m≤n) : 9^m*(18*r+6)≤8^m*(z+7) := by
    have h : n=m+(n-m) := by omega
    have h8 : (8:Nat)^n=8^(n-m)*8^m := by
      conv_lhs => rw [h,pow_add]
      rw [Nat.mul_comm]
    have h9 : (9:Nat)^n=9^(n-m)*9^m := by
      conv_lhs => rw [h,pow_add]
      rw [Nat.mul_comm]
    rw [h8,h9,Nat.mul_assoc,Nat.mul_assoc] at base
    have le := Nat.pow_le_pow_left (by decide : (8:Nat)≤9) (n-m)
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (n:=n-m) (by decide : 0<(8:Nat)))
    rw [base]
    exact Nat.mul_le_mul_right _ le
  have floor : x≤u := by
    have h := down 2 hn
    change 81*(18*r+6)≤64*(z+7) at h
    change 3*z+1=8*u at exitEq
    dsimp only [x]
    omega
  have zm : u%3=2 := by
    change 3*z+1=8*u at exitEq
    omega
  have gap : (2*u<3*x+1) ↔ n≤4 := by
    change 3*z+1=8*u at exitEq
    dsimp only [x]
    constructor
    · intro small
      apply Nat.le_of_not_gt
      intro hn5
      have h := down 5 hn5
      change 59049*(18*r+6)≤32768*(z+7) at h
      omega
    · intro hn4
      have h := up 4 hn4
      change 4096*(z+7)≤6561*(18*r+6) at h
      omega
  have atY : citer 4 x=y := by
    have h := citer_odd_blocks 2 1 r rp
    simpa only [pow_one] using h
  have reached : citer (4+5*n+4) x=u := by
    rw [show 4+5*n+4=4+(5*n+1+3) by omega,join,atY]
    exact (short_exit_exact entry exitEq).1
  have same : citer (4+5*n) x=z := by rw [join,atY]
  have zodd : z%2=1 := by
    have h := (short_streak n y q entry).1
    change z+7=4*9^n*q at h
    rw [Nat.mul_assoc] at h
    omega
  have before : ∀ a≤4+5*n, x≤citer a x := by
    intro a ha
    exact (entry_short_window (s:=2) (by decide) rp entry a ha).1
  refine ⟨floor,reached,?_,?_⟩
  · rw [smaller_one_odd_source_iff floor,gap]
    simp [zm]
  · intro hn4
    obtain ⟨w,wp,wx,_,meet,_,all⟩ := direct_exit_smaller_source
      (t:=4+5*n) (b:=3) (z:=u) (by rw [same]; exact zodd)
      (by rw [same]; exact exitEq) zm before floor (gap.mpr hn4)
    exact ⟨w,wp,wx,meet,fun a ha => all a (by omega)⟩

/-- Immediately before a halving that crosses the original seed,
a smaller source can enter the even state by a single odd step
exactly when the other branch is arithmetically available. -/
theorem pre_descent_odd_source_iff {x z : Nat}
    (drop : z/2 < x) :
    (∃ w : Nat, 0 < w ∧ w < x ∧ w%2=1 ∧ collatz w=z) ↔ z%6=4 := by
  constructor
  · rintro ⟨w,_,_,odd,meet⟩
    rw [collatz_odd odd] at meet
    omega
  · intro hm
    let w := (z-1)/3
    have fact : 3*w+1=z := by dsimp only [w]; omega
    have odd : w%2=1 := by omega
    have ht : collatz w=z := (collatz_odd odd).trans fact
    exact ⟨w,by omega,by omega,odd,ht⟩

private theorem five_block_reference (t : Nat) (ht : t≤44) :
    let y := citer t 1223335
    let a := clockRate 1223335 402653184 t
    (t<44 → a%2=0) ∧
    (t<44 → 1223335≤y ∧ 402653184≤a) := by
  have check : (List.range 45).all (fun t =>
    let y := citer t 1223335
    let a := clockRate 1223335 402653184 t
    decide ((t<44 → a%2=0) ∧ (t<44 → 1223335≤y ∧ 402653184≤a)))=true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp check t (List.mem_range.mpr (by omega)))

/-- The five-block case that fails at exit still has a later common
state with a smaller positive origin, before the first strict descent.
The reference trace is lifted exactly to the entire progression. -/
theorem five_short_blocks_later_meeting (k : Nat) :
    let x := 1223335+402653184*k
    let q := 21+6912*k
    let z := 4960109+1632586752*k
    let u := 1860041+612220032*k
    let v := 2354116+774840978*k
    let w := 784705+258280326*k
    x%8=7 ∧ citer 4 x+7=4*8^5*q ∧
      (∀ j<5, ∃ r : Nat, citer (4+5*j) x=32*r+25) ∧
      citer 29 x=z ∧ z%32≠25 ∧ 3*z+1=8*u ∧ u%2=1 ∧ citer 33 x=u ∧
      (¬ ∃ w b : Nat, 0 < w ∧ w < x ∧ 0 < b ∧ 3*w+1=2^b*u) ∧
      (∀ a<44, x≤citer a x) ∧
      0<w ∧ w<x ∧ citer 1 w=v ∧ citer 43 x=v ∧ citer 44 x<x := by
  let x := 1223335+402653184*k
  let q := 21+6912*k
  let z := 4960109+1632586752*k
  let u := 1860041+612220032*k
  let v := 2354116+774840978*k
  let w := 784705+258280326*k
  have clock (t : Nat) (ht : t≤44) :
      citer t x=citer t 1223335+clockRate 1223335 402653184 t*k := by
    exact citer_clock_lift _ _ _ _ (fun j hj =>
      (five_block_reference j (by omega)).1 (by omega))
  have at4 : citer 4 x=2752505+905969664*k := by rw [clock 4 (by decide)]; rfl
  have at29 : citer 29 x=z := by rw [clock 29 (by decide)]; rfl
  have at33 : citer 33 x=u := by rw [clock 33 (by decide)]; rfl
  have at43 : citer 43 x=v := by rw [clock 43 (by decide)]; rfl
  have at44 : citer 44 x=1177058+387420489*k := by rw [clock 44 (by decide)]; rfl
  have entry : citer 4 x+7=4*8^5*q := by
    rw [at4,show (8:Nat)^5=32768 by decide]
    omega
  have labels (j : Nat) (hj : j<5) : ∃ r : Nat, citer (4+5*j) x=32*r+25 := by
    rw [join]
    exact (short_streak 5 (citer 4 x) q entry).2 j hj
  have nonDrop (a : Nat) (ha : a<44) : x≤citer a x := by
    rw [clock a (by omega)]
    have le := (five_block_reference a (by omega)).2 ha
    exact Nat.add_le_add le.1 (Nat.mul_le_mul_right k le.2)
  have exitFloor : x≤u := at33 ▸ nonDrop 33 (by decide)
  have noExit : ¬ ∃ w b : Nat, 0 < w ∧ w < x ∧ 0 < b ∧ 3*w+1=2^b*u := by
    rw [smaller_one_odd_source_iff exitFloor]
    omega
  have lastOdd : citer 1 w=v := by
    change collatz w=v
    rw [collatz_odd (by omega : w%2=1)]
    omega
  refine ⟨by omega,entry,labels,at29,by omega,by omega,by omega,at33,noExit,nonDrop,
    by omega,by omega,lastOdd,at43,?_⟩
  rw [at44]
  omega

private theorem exit_mod_three {y b u : Nat}
    (h : 3*y+1=2^b*u) : u%3=2 ↔ b%2=1 := by
  have scale (k : Nat) : (4:Nat)^k%3=1 := by rw [Nat.pow_mod]; simp
  have hb : b=2*(b/2)+b%2 := by omega
  have pow : (2:Nat)^b%3=(2:Nat)^(b%2)%3 := by
    conv_lhs => rw [hb,pow_add,pow_mul,show (2:Nat)^2=4 by decide,
      Nat.mul_mod,scale,Nat.one_mul,Nat.mod_mod]
  have eq : (1:Nat)=((2^(b%2)%3)*(u%3))%3 := by
    calc
      _ = (3*y+1)%3 := by omega
      _ = (2^b*u)%3 := by rw [h]
      _ = _ := by rw [Nat.mul_mod,pow]
  rcases Nat.mod_two_eq_zero_or_one b with h0|h1
  · rw [h0,pow_zero,show (1:Nat)%3=1 by decide,Nat.one_mul,Nat.mod_mod] at eq
    omega
  · rw [h1,pow_one,show (2:Nat)%3=2 by decide] at eq
    omega

/-- Compare with the original seed at every state of an odd exit's
halving tail: a smaller source using just one odd step and then any
number of halvings (possibly none) can land only on its last two states. -/
theorem exit_tail_one_odd_source_iff {x y b u j : Nat}
    (floor : x≤u) (odd : u%2=1) (exitEq : 3*y+1=2^b*u) :
    (∃ w a : Nat, 0 < w ∧ w < x ∧ w%2=1 ∧ 3*w+1=2^a*(2^j*u)) ↔
      b%2=1 ∧ j≤1 ∧ 2*u<3*x+1 := by
  constructor
  · rintro ⟨w,a,wp,wx,wo,eq⟩
    rw [← Nat.mul_assoc,← pow_add] at eq
    have pos : 0 < a+j := by
      apply Nat.pos_of_ne_zero
      intro hz
      rw [hz,pow_zero,Nat.one_mul] at eq
      omega
    obtain ⟨um, gap⟩ := (smaller_one_odd_source_iff floor).1 ⟨w,a+j,wp,wx,pos,eq⟩
    have le : j≤1 := by
      apply Nat.le_of_not_gt
      intro hj
      have hp : 4≤(2:Nat)^(a+j) := by
        simpa only [show (2:Nat)^2=4 by decide] using
          Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 2≤a+j by omega)
      have h := Nat.mul_le_mul_right u hp
      rw [← eq] at h
      omega
    exact ⟨(exit_mod_three exitEq).1 um,le,gap⟩
  · rintro ⟨hb,hj,gap⟩
    have um := (exit_mod_three exitEq).2 hb
    let w := (2*u-1)/3
    have h : 3*w+1=2*u := by dsimp only [w]; omega
    refine ⟨w,1-j,by omega,by omega,by omega,?_⟩
    rw [← Nat.mul_assoc,← pow_add,show 1-j+j=1 by omega,pow_one,h]

/-- Two odd steps with one intervening and two terminal halvings give a
direct smaller-source construction at the mod-9 class missed by an
even exit's one-odd inverse test. -/
theorem two_odd_direct_source {x u : Nat} (um : u%9=4)
    (gap : 8*u<9*x+5) :
    ∃ w : Nat, 0 < w ∧ w < x ∧ citer 5 w=u ∧ countOdd 5 w=2 := by
  let w := (8*u-5)/9
  let v := (4*u-1)/3
  have h : 9*w+5=8*u := by dsimp only [w]; omega
  have hv : 3*v+1=4*u := by dsimp only [v]; omega
  have odd : w%2=1 := by omega
  have vOdd : v%2=1 := by omega
  have eq2 : citer 2 w=v := by
    change collatz (collatz w)=v
    rw [collatz_odd odd,collatz_even (by omega)]
    omega
  have eq3 : citer 3 w=2^2*u := by
    change collatz (citer 2 w)=2^2*u
    rw [eq2,collatz_odd vOdd,hv]
    rfl
  have e1 : collatz w=3*w+1 := collatz_odd odd
  have e2 : collatz (3*w+1)=v := by
    change citer 2 w=v at eq2
    change collatz (collatz w)=v at eq2
    simpa only [e1] using eq2
  have e3 : collatz v=4*u := (collatz_odd vOdd).trans hv
  have e4 : collatz (4*u)=2*u := by rw [collatz_even (by omega)]; omega
  refine ⟨w,by omega,by omega,citer_even_suffix w 3 2 u eq3,?_⟩
  have hw : w%2≠0 := by omega
  have hh : (3*w+1)%2=0 := by omega
  have hv' : v%2≠0 := by omega
  have eu : (4*u)%2=0 := by omega
  have eu' : (2*u)%2=0 := by omega
  simp [countOdd,e1,e2,e3,e4,hw,hh,hv',eu,eu']

/-- A family of actual eight-halving exits at which all one-odd suffix
searches fail, yet the two-odd construction succeeds at the endpoint.
There is no strict descent through that same endpoint. -/
theorem eight_halving_exit_two_odd_family (k : Nat) :
    let x := 8921424798452402335563167+38685626227668133590597632*k
    let u := 8940073377975101769529507+38766491335360039793593446*k
    x%32=31 ∧ citer 137 x=u ∧ u%2=1 ∧
      (∀ i≤137, x≤citer i x) ∧
      (∀ j, ¬ ∃ w a : Nat, 0 < w ∧ w < x ∧ w%2=1 ∧
        3*w+1=2^a*(2^j*u)) ∧
      ∃ w : Nat, 0 < w ∧ w < x ∧ citer 5 w=u ∧ countOdd 5 w=2 := by
  let r := 278794524951637572986349+1208925819614629174706176*k
  let q := 2391+10368*k
  let x := 8921424798452402335563167+38685626227668133590597632*k
  let u := 8940073377975101769529507+38766491335360039793593446*k
  let y := 2*3^4*r-1
  let z := citer 120 y
  have xs : x=2^(4+1)*r-1 := by
    rw [show (2:Nat)^(4+1)=32 by decide]
    omega
  have rp : 0 < r := by omega
  have atY : citer 8 x=y := by
    rw [xs]
    exact citer_odd_blocks 4 1 r rp
  have entry : y+7=4*8^24*q := by
    dsimp only [y]
    rw [show (3:Nat)^4=81 by decide,show 4*(8:Nat)^24=18889465931478580854784 by decide]
    omega
  have hz : z+7=4*9^24*q := (short_streak 24 y q entry).1
  have exitEq : 3*z+1=2^8*u := by
    rw [show 4*(9:Nat)^24=319065772307490039453444 by decide] at hz
    rw [show (2:Nat)^8=256 by decide]
    omega
  have zs : citer 128 x=z := by
    rw [show 128=8+120 by decide,join,atY]
  have up : x≤u := by omega
  have uodd : u%2=1 := by omega
  have zodd : z%2=1 := by
    rw [Nat.mul_assoc] at hz
    omega
  have first : citer 129 x=2^8*u := by
    change collatz (citer 128 x)=_
    rw [zs,collatz_odd zodd,exitEq]
  have tail (j : Nat) (hj : j≤8) : citer (129+j) x=2^(8-j)*u := by
    apply citer_even_suffix x 129 j (2^(8-j)*u)
    rw [← Nat.mul_assoc,← pow_add,show j+(8-j)=8 by omega]
    exact first
  have before (i : Nat) (hi : i≤137) : x≤citer i x := by
    by_cases ht : i≤128
    · rw [xs]
      exact (entry_short_window (s:=4) (n:=24) (q:=q) (by decide) rp entry i ht).1
    · rw [show i=129+(i-129) by omega,tail _ (by omega)]
      have h : 1≤(2:Nat)^(8-(i-129)) := Nat.pow_pos (by decide)
      have ub := Nat.mul_le_mul_right u h
      rw [Nat.one_mul] at ub
      exact up.trans ub
  refine ⟨by omega,?_,uodd,before,?_,two_odd_direct_source (by omega) (by omega)⟩
  · simpa only [Nat.sub_self,pow_zero,Nat.one_mul] using tail 8 (by decide)
  · intro j bad
    have h := (exit_tail_one_odd_source_iff (j:=j) up uodd exitEq).1 bad
    exact (by decide : ¬ (8:Nat)%2=1) h.1

private theorem pow_two_mod_nine (b : Nat) :
    (2:Nat)^b%9=2^(b%6)%9 := by
  have scale (k : Nat) : (64:Nat)^k%9=1 := by rw [Nat.pow_mod]; simp
  have hb : b=6*(b/6)+b%6 := by omega
  conv_lhs => rw [hb,pow_add,pow_mul,show (2:Nat)^6=64 by decide,
    Nat.mul_mod,scale,Nat.one_mul,Nat.mod_mod]

private theorem even_exit_mod_nine {y b u : Nat} (ym : y%3=2) (even : b%2=0)
    (exitEq : 3*y+1=2^b*u) : u%3=1 ∧ (u%9=4 ↔ b%6=2) := by
  have hb : (1:Nat)=(2^b*u)%3 := by rw [← exitEq]; omega
  have nz : u%3≠0 := by
    intro h
    rw [Nat.mul_mod,h,Nat.mul_zero] at hb
    contradiction
  have neq : u%3≠2 := by
    intro h
    have he := (exit_mod_three exitEq).mp h
    omega
  have eq : (7:Nat)=((2^(b%6)%9)*(u%9))%9 := by
    calc
      _ = (3*y+1)%9 := by omega
      _ = (2^b*u)%9 := by rw [exitEq]
      _ = _ := by rw [Nat.mul_mod,pow_two_mod_nine]
  refine ⟨by omega,?_⟩
  have casesB : b%6=0 ∨ b%6=2 ∨ b%6=4 := by omega
  rcases casesB with h|h|h
  · rw [h,show (2:Nat)^0%9=1 by decide,Nat.one_mul,Nat.mod_mod] at eq
    omega
  · rw [h,show (2:Nat)^2%9=4 by decide] at eq
    omega
  · rw [h,show (2:Nat)^4%9=7 by decide] at eq
    omega

/-- At an odd exit reached by an even number of halvings after a state
`y ≡ 2 (mod 3)`, all two-odd alternatives reduce to one word: odd,
even, odd, even, even. The arithmetic test is necessary and sufficient. -/
theorem even_exit_two_odd_source_iff {x y b u : Nat} (floor : x≤u)
    (ym : y%3=2) (even : b%2=0) (exitEq : 3*y+1=2^b*u) :
    (∃ w v a c : Nat, 0 < w ∧ w < x ∧ 0 < a ∧ 0 < c ∧
      3*w+1=2^a*v ∧ 3*v+1=2^c*u) ↔ b%6=2 ∧ 8*u<9*x+5 := by
  obtain ⟨um,mod9⟩ := even_exit_mod_nine ym even exitEq
  constructor
  · rintro ⟨w,v,a,c,wp,wx,ap,cp,h1,h2⟩
    have eq : 2^(a+c)*u=9*w+3+2^a := by
      calc
        _ = 2^a*(2^c*u) := by rw [pow_add,Nat.mul_assoc]
        _ = 2^a*(3*v+1) := by rw [← h2]
        _ = 3*(2^a*v)+2^a := by ring
        _ = _ := by rw [← h1]; ring
    have small : a+c≤3 := by
      apply Nat.le_of_not_gt
      intro large
      let H := (2:Nat)^(a+c-1)
      have ge : 8≤H := by
        simpa only [show (2:Nat)^3=8 by decide] using
          Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 3≤a+c-1 by omega)
      have le : 2^a≤H := Nat.pow_le_pow_right (by decide) (by omega)
      have hH : 2^(a+c)=H*2 := by
        conv_lhs => rw [show a+c=(a+c-1)+1 by omega,pow_succ]
      have up : 0 < u := by omega
      have tail : H*(2*u-1)+H=2^(a+c)*u := by
        rw [hH,Nat.mul_assoc]
        have h : 2*u-1+1=2*u := by omega
        simpa only [Nat.mul_add,Nat.mul_one] using congrArg (fun v => H*v) h
      have contra := Nat.mul_le_mul_right (2*u-1) ge
      omega
    have casesAC : (a=1 ∧ c=1) ∨ (a=1 ∧ c=2) ∨ (a=2 ∧ c=1) := by omega
    rcases casesAC with ⟨ha,hc⟩|⟨ha,hc⟩|⟨ha,hc⟩
    · rw [ha,hc] at eq
      change 4*u=9*w+3+2 at eq
      omega
    · rw [ha,hc] at eq
      change 8*u=9*w+3+2 at eq
      exact ⟨mod9.mp (by omega),by omega⟩
    · rw [ha,hc] at eq
      change 8*u=9*w+3+4 at eq
      omega
  · rintro ⟨hm,gap⟩
    have un := mod9.mpr hm
    let w := (8*u-5)/9
    let v := (4*u-1)/3
    have hw : 9*w+5=8*u := by dsimp only [w]; omega
    have hv : 3*v+1=4*u := by dsimp only [v]; omega
    refine ⟨w,v,1,2,by omega,by omega,by decide,by decide,?_,?_⟩
    · rw [pow_one]
      omega
    · exact hv

/-- The exact even-exit test constructs a real smaller source, rather
than only an affine word satisfying congruences. -/
theorem even_exit_smaller_source_of_window {x y b u : Nat}
    (ym : y%3=2) (b6 : b%6=2) (exitEq : 3*y+1=2^b*u)
    (gap : 8*u<9*x+5) :
    ∃ w : Nat, 0 < w ∧ w < x ∧ citer 5 w=u ∧ countOdd 5 w=2 := by
  have even : b%2=0 := by omega
  exact two_odd_direct_source ((even_exit_mod_nine ym even exitEq).2.mpr b6) gap

/-- Height alone cannot replace the exit-clock congruence. The same
actual exit has the requisite height window and four halvings, not
eight; neither one nor two odd steps in the specified inverse shapes
can give a smaller source at its endpoint. -/
theorem four_halving_two_odd_obstruction :
    citer 13 927=5285 ∧ citer 18 927=991 ∧ 8*991<9*927+5 ∧
    (∀ t≤18, 927≤citer t 927) ∧
    ¬ ∃ w v a c : Nat, 0 < w ∧ w < 927 ∧ 0 < a ∧ 0 < c ∧
      3*w+1=2^a*v ∧ 3*v+1=2^c*991 := by
  refine ⟨by decide,by decide,by decide,?_,?_⟩
  · intro t ht
    have all : (List.range 19).all (fun i => decide (927≤citer i 927))=true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp all t (List.mem_range.mpr (by omega)))
  · rw [even_exit_two_odd_source_iff (y:=5285) (b:=4)
      (by decide) (by decide) (by decide) (by decide)]
    decide

/-- Reverse closure of the three terminal states below the strict
ceiling `4*v`; no bound on the length of a competing path is needed. -/
theorem forced_peak_before_join {v x w n : Nat} (vr : v%6=1)
    (xv : x≤v) (wx : w<x) (meet : citer n w=3*v+1) :
    ∃ i≤n, 4*v≤citer i w := by
  let tail (z : Nat) : Prop := z=3*v+1 ∨ z=v ∨ z=2*v
  have back {z : Nat} (lt : z<4*v) (hz : tail (collatz z)) : tail z := by
    rcases Nat.mod_two_eq_zero_or_one z with h|h
    · rw [collatz_even h] at hz
      rcases hz with ht|ht|ht
      · exfalso; omega
      · exact Or.inr (Or.inr (by omega))
      · exfalso; omega
    · rw [collatz_odd h] at hz
      rcases hz with ht|ht|ht
      · exact Or.inr (Or.inl (by omega))
      · exfalso; omega
      · exfalso; omega
  have cut (t : Nat) (below : ∀ i≤t, citer i w<4*v)
      (hit : tail (citer t w)) : tail w := by
    induction t with
    | zero => exact hit
    | succ t ih =>
      exact ih (fun i hi => below i (by omega)) (back (below t (by omega)) hit)
  by_contra! blocked
  have h : tail (citer n w) := Or.inl meet
  rcases cut n blocked h with ht|ht|ht <;> omega

/-- A parity-preserving lift of a finite orbit trace can be certified by
computing just the base trajectory and its perturbation coefficient. -/
private def peakTrace (r m : Nat) : Nat → Nat × Nat
  | 0 => (r,m)
  | t+1 =>
    let (a,b) := peakTrace r m t
    (collatz a, if a%2=0 then b/2 else 3*b)

private theorem peakTrace_read (r m k n : Nat)
    (even : ∀ i<n, (peakTrace r m i).2%2=0) :
    citer n (r+m*k)=(peakTrace r m n).1+(peakTrace r m n).2*k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have en := even n (by omega)
    rw [show citer (n+1) (r+m*k)=collatz (citer n (r+m*k)) from rfl,
      ih (fun i hi => even i (by omega))]
    cases h : peakTrace r m n with
    | mk a b =>
      simp only [peakTrace, h]
      rw [h] at en
      change b%2=0 at en
      change collatz (a+b*k)=collatz a+(if a%2=0 then b/2 else 3*b)*k
      have bk : b*k=2*(b/2*k) := by
        rw [← Nat.mul_assoc, show 2*(b/2)=b by omega]
      rcases Nat.mod_two_eq_zero_or_one a with ha|ha
      · rw [ite_eq_left ha, collatz_even ha, collatz_even (by omega)]
        omega
      · rw [ite_eq_right (by omega), collatz_odd ha, collatz_odd (by omega)]
        ring

private theorem peakTrace_even_of_all {r m n : Nat}
    (check : (List.range n).all (fun i => decide ((peakTrace r m i).2%2=0))=true) :
    ∀ i<n, (peakTrace r m i).2%2=0 := by
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp check i (List.mem_range.mpr hi))

/-- The ceiling is sharp for every threshold in the displayed interval.
The same short witness stays below or at the ceiling, while every path
from below the threshold, with arbitrary clock, must attain it or exceed it. -/
theorem exact_competing_peak {x k : Nat}
    (lo : 7+32*k<x) (hi : x≤13+54*k) :
    let v := 13+54*k
    let u := 3*v+1
    (∀ w n : Nat, w<x → citer n w=u → ∃ i≤n, 4*v≤citer i w) ∧
    let w := 7+32*k
    0<w ∧ w<x ∧ citer 8 w=u ∧
      citer 5 w=4*v ∧ ∀ i≤8, citer i w≤4*v := by
  dsimp only
  have read (i : Nat) (h : i≤8) :=
    peakTrace_read 7 32 k i (fun j hj => peakTrace_even_of_all (n:=8) (by decide)
      j (by omega))
  refine ⟨fun w n small eq =>
    forced_peak_before_join (by omega) hi small eq,by omega,lo,?_,?_,?_⟩
  · rw [read 8 (by decide)]
    change 40+162*k=_
    omega
  · rw [read 5 (by decide)]
    change 52+216*k=_
    omega
  · intro i h
    rw [read i h]
    have check : (List.range 9).all (fun j => decide
        ((peakTrace 7 32 j).1≤52 ∧ (peakTrace 7 32 j).2≤216))=true := by decide
    obtain ⟨h1,h2⟩ := of_decide_eq_true
      (List.all_eq_true.mp check i (List.mem_range.mpr (by omega)))
    have h3 := Nat.mul_le_mul_right k h2
    omega

/-- The earlier four-halving obstruction belongs to a family that meets
a strictly smaller source farther on, before any strict descent. The
lower bound is exact over all competing paths, not just eight steps. -/
theorem exact_peak_family_after_four_halvings (k : Nat) :
    let x := 927+262144*k
    let v := 1255+354294*k
    let w := 743+209952*k
    let u := 991+279936*k
    3*citer 13 x+1=16*u ∧ u%2=1 ∧ citer 18 x=u ∧
    (¬ ∃ z v a c : Nat, 0<z ∧ z<x ∧ 0<a ∧ 0<c ∧
      3*z+1=2^a*v ∧ 3*v+1=2^c*u) ∧ citer 29 x=3*v+1 ∧
    (∀ i≤29, x≤citer i x) ∧ (0<w ∧ w<x) ∧
    citer 8 w=3*v+1 ∧ citer 5 w=4*v ∧ (∀ i≤8, citer i w≤4*v) ∧
    ∀ z n : Nat, z<x → citer n z=3*v+1 → ∃ i≤n, 4*v≤citer i z := by
  dsimp only
  have read (i : Nat) (h : i≤29) :=
    peakTrace_read 927 262144 k i (fun j hj => peakTrace_even_of_all (n:=29)
      (by decide) j (by omega))
  have cert := exact_competing_peak (x:=927+262144*k)
    (k:=23+6561*k) (by omega) (by omega)
  dsimp only at cert
  rw [show 13+54*(23+6561*k)=1255+354294*k by omega,
    show 7+32*(23+6561*k)=743+209952*k by omega] at cert
  rcases cert with ⟨bound,wp,ws,meet,peak,below⟩
  have readY : citer 13 (927+262144*k)=5285+1492992*k := by
    rw [read 13 (by decide)]
    rfl
  have exitEq : 3*citer 13 (927+262144*k)+1=(2:Nat)^4*(991+279936*k) := by
    rw [readY,show (2:Nat)^4=16 by decide]
    omega
  refine ⟨exitEq,by omega,?_,?_,?_,?_,⟨wp,ws⟩,meet,peak,below,bound⟩
  · rw [read 18 (by decide)]
    rfl
  · rw [even_exit_two_odd_source_iff (b:=4) (by omega)
      (by rw [readY]; omega) (by decide) exitEq]
    simp
  · rw [read 29 (by decide)]
    change 3766+1062882*k=_
    omega
  · intro i hi
    rw [read i hi]
    have check : (List.range 30).all (fun j => decide
        (927≤(peakTrace 927 262144 j).1 ∧ 262144≤(peakTrace 927 262144 j).2))=true := by decide
    obtain ⟨h1,h2⟩ := of_decide_eq_true
      (List.all_eq_true.mp check i (List.mem_range.mpr (by omega)))
    have h3 := Nat.mul_le_mul_right k h2
    omega

end ShortReturnExit

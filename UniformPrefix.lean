import AffineMeeting
import MeetingBarrier

/-! Compare a common pair of parity words, fixed clocks without fixed
words, and clock budgets along the progression starting at 4647. -/
namespace UniformPrefix
open AffineMeeting CollatzIterate InverseClockChecker

theorem even_limit {k n s : Nat} {g : Form} (pos : 0<s) (lt : s<256)
    (h : replay ⟨s,n⟩ (clockWord k n)=some g) : countEven k n≤7 := by
  have e := replay_clockWord_exact_output_slope h
  have cop : Nat.Coprime (2^countEven k n) (3^countOdd k n) :=
    (by decide : Nat.Coprime 2 3).pow _ _
  have d := cop.dvd_of_dvd_mul_left (show 2^countEven k n ∣ 3^countOdd k n*s from ⟨_,e.symm⟩)
  have le := Nat.le_of_dvd pos d
  by_contra! big
  have := Nat.pow_le_pow_right (by decide : 0<2) (show 8≤countEven k n by omega)
  omega

theorem even_mono {a b : Nat} (le : a≤b) (m : Nat) : countEven a m≤countEven b m := by
  induction a generalizing b m with
  | zero => simp [countEven]
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      rw [countEven,countEven]
      exact Nat.add_le_add_left (ih (by omega) _) _

theorem bound_left {a s : Nat} {g : Form} (pos : 0<s) (lt : s<256)
    (h : replay ⟨s,4647⟩ (clockWord a 4647)=some g) :
    a≤12 ∧ 0<g.slope ∧ g.slope<2187 ∧ (a=12 → g.slope=243) := by
  have l := even_limit pos lt h
  have a12 : a≤12 := by
    by_contra! big
    have u := even_mono (show 13≤a by omega) 4647
    rw [show countEven 13 4647=8 by decide] at u
    omega
  have e := replay_clockWord_exact_output_slope h
  refine ⟨a12,?_⟩
  have check : ∀ k : Fin 13, 3^countOdd k.val 4647 ≤ 8*2^countEven k.val 4647 := by decide +kernel
  have sz := Nat.mul_le_mul_right s (check ⟨a,by omega⟩)
  change 3^countOdd a 4647*s≤8*2^countEven a 4647*s at sz
  rw [← e,Nat.mul_comm 8,Nat.mul_assoc] at sz
  have bound := Nat.le_of_mul_le_mul_left sz (by positivity)
  have positive : 0<g.slope := by
    by_contra! z
    rw [show g.slope=0 by omega,Nat.mul_zero] at e
    have hp : 0<3^countOdd a 4647*s := by positivity
    omega
  refine ⟨positive,by omega,?_⟩
  rintro rfl
  rw [show countEven 12 4647=7 by decide,show countOdd 12 4647=5 by decide] at e
  omega

theorem no_meet : boundedSmallerMeeting 4647 11 13=false := by decide +kernel

theorem last_even {m t b : Nat} {g : Form} (odd : g.slope%2=1)
    (h : replay ⟨t,m⟩ (clockWord (b+1) m)=some g) : citer b m%2=0 := by
  induction b generalizing m t with
  | zero =>
    rw [citer]
    by_contra! ne
    have o : m%2=1 := by omega
    have even : t%2=0 := by
      by_contra! z
      simp [replay,clockWord,pattern,Form.step,show t%2=1 by omega] at h
    simp [clockWord,pattern,Form.step,replay,o,even] at h
    subst g
    simp at odd
    omega
  | succ b ih =>
    have even : t%2=0 := by
      by_contra! z
      simp [replay,clockWord,pattern,Form.step,show t%2=1 by omega] at h
    rw [show b+1=1+b by omega,CollatzLeastCounterexample.citer_add]
    change citer b (collatz m)%2=0
    rcases Nat.mod_two_eq_zero_or_one m with e|o
    · apply ih (t:=t/2)
      simpa [replay,clockWord,pattern,Form.step,even,e,collatz_even e] using h
    apply ih (t:=3*t)
    simpa [replay,clockWord,pattern,Form.step,even,o,collatz_odd o] using h

def Uniform (s : Nat) : Prop :=
  ∃ m t a b : Nat, 0<m ∧ m<4647 ∧ t≤s ∧
    ∃ g, replay ⟨s,4647⟩ (clockWord a 4647)=some g ∧
         replay ⟨t,m⟩ (clockWord b m)=some g

theorem minimum : Uniform 256 ∧ ∀ s, 0<s → Uniform s → 256≤s := by
  constructor
  · exact ⟨2941,162,12,1,by decide,by decide,by decide,⟨486,8824⟩,by decide,by decide⟩
  rintro s pos ⟨m,t,a,b,_,sm,le,g,lh,rh⟩
  by_contra! low
  obtain ⟨al,gp,gl,last⟩ := bound_left pos low lh
  have hit := (replay_sound lh 0).trans (replay_sound rh 0).symm
  simp only [clockWord_length,Form.eval,Nat.mul_zero,Nat.zero_add] at hit
  have scale := replay_clockWord_exact_output_slope rh
  have tp : 0<t := by
    by_contra! z
    rw [show t=0 by omega,Nat.mul_zero] at scale
    have : 0<2^countEven b m*g.slope := by positivity
    omega
  have ev := even_limit tp (by omega) rh
  have od : countOdd b m≤6 := by
    have cop := (by decide : Nat.Coprime 3 2).pow (countOdd b m) (countEven b m)
    have dv := cop.dvd_of_dvd_mul_left (show 3^countOdd b m ∣ 2^countEven b m*g.slope from ⟨_,scale⟩)
    have sz := Nat.le_of_dvd gp dv
    by_contra! big
    have := Nat.pow_le_pow_right (by decide : 0<3) (show 7≤countOdd b m by omega)
    omega
  have bl : b≤13 := by have := count_add m b;omega
  have reject := (boundedSmallerMeeting_false_iff _ _ _).mp no_meet
  have eq : a=12 := by
    by_contra! h
    exact reject a (by omega) b bl m sm hit
  subst a
  rw [show citer 12 4647=8824 by decide] at hit
  cases b with
  | zero => rw [citer] at hit;omega
  | succ b =>
    have even := last_even (by rw [last rfl]) rh
    rw [citer,collatz_even even] at hit
    apply reject 11 le_rfl b (by omega) m sm
    rw [show citer 11 4647=17648 by decide]
    omega
theorem follow_word {l : List Bool} {x : Nat} (h : Follows l x) :
    l=clockWord l.length x := by
  induction l generalizing x with
  | nil => rfl
  | cons bit l ih =>
    rw [Follows] at h
    have eq := ih h.2
    have p := h.1
    cases bit <;> simp at p <;> simp [clockWord,pattern,p] at eq ⊢ <;> exact eq

theorem next_clock (t n : Nat) : citer (t+1) n=citer t (collatz n) := by
  rw [Nat.add_comm,CollatzLeastCounterexample.citer_add];rfl

theorem forward {l : List Bool} {f : Form} (h : ∀ k, Follows l (f.eval k)) :
    ∃ g, replay f l=some g := by
  induction l generalizing f with
  | nil => exact ⟨f,rfl⟩
  | cons bit l ih =>
    simp only [Follows] at h
    have p := (h 0).1
    have q := (h 1).1
    simp only [Form.eval,Nat.mul_zero,Nat.zero_add,Nat.mul_one] at p q
    have even : f.slope%2=0 := by omega
    obtain ⟨g,step⟩ : ∃ g, f.step bit=some g := by
      cases bit <;> simp at p <;> simp [Form.step,even,p]
    obtain ⟨v,e⟩ := ih (f:=g) (fun k => by rw [← (Form.step_sound step k).2];exact (h k).2)
    exact ⟨v,by simp [replay,step,e]⟩

theorem backward {l : List Bool} {g : Form} (m : Nat → Nat)
    (h : ∀ k, Follows l (m k)) (hit : ∀ k, citer l.length (m k)=g.eval k) :
    ∃ f : Form, replay f l=some g ∧ ∀ k, m k=f.eval k := by
  induction l generalizing m with
  | nil => exact ⟨g,rfl,hit⟩
  | cons bit l ih =>
    simp only [Follows] at h
    simp only [List.length_cons,next_clock] at hit
    obtain ⟨u,r,e⟩ := ih (fun k => collatz (m k)) (fun k => (h k).2) hit
    have p (k : Nat) := (h k).1
    cases bit with
    | false =>
      refine ⟨⟨2*u.slope,2*u.offset⟩,?_,?_⟩
      · simp [replay,Form.step,r]
      intro k
      have eq := e k
      rw [collatz_even (p k),Form.eval] at eq
      have o : m k%2=0 := p k
      simp only [Form.eval,Nat.mul_assoc];omega
    | true =>
      have eq (k : Nat) : 3*m k+1=u.slope*k+u.offset := by
        have z := e k
        rw [collatz_odd (p k)] at z
        exact z
      have h0 := eq 0
      have h1 := eq 1
      simp only [Nat.mul_zero,Nat.zero_add,Nat.mul_one] at h0 h1
      have a : m 0%2=1 := p 0
      have b : m 1%2=1 := p 1
      let t := m 1-m 0
      have scale : 3*t=u.slope := by dsimp [t];omega
      have even : t%2=0 := by dsimp [t];omega
      refine ⟨⟨t,m 0⟩,?_,?_⟩
      · simp [replay,Form.step,a,even,h0,scale,r]
      intro k
      have z := eq k
      rw [← scale,Nat.mul_assoc] at z
      simp only [Form.eval];omega

/-- The witness is selected separately for each index, after the words. -/
def FixedPair (s : Nat) : Prop :=
  ∃ l r : List Bool, ∀ k : Nat, ∃ m : Nat, 0<m ∧ m<s*k+4647 ∧
    Follows l (s*k+4647) ∧ Follows r m ∧ citer l.length (s*k+4647)=citer r.length m

theorem fixed_iff (s : Nat) : FixedPair s ↔ Uniform s := by
  constructor
  · rintro ⟨l,r,h⟩
    choose m hm using h
    have left (k : Nat) : Follows l ((⟨s,4647⟩ : Form).eval k) := (hm k).2.2.1
    obtain ⟨g,hl⟩ := forward left
    obtain ⟨⟨t,w⟩,hr,eq⟩ := backward (g:=g) m (fun k => (hm k).2.2.2.1)
      (fun k => ((hm k).2.2.2.2).symm.trans (replay_sound hl k))
    have start := hm 0
    rw [eq] at start
    simp only [Form.eval,Nat.mul_zero,Nat.zero_add] at start
    have le : t≤s := by
      by_contra! big
      have v := (hm 4647).2.1
      rw [eq] at v
      change t*4647+w<s*4647+4647 at v
      omega
    refine ⟨w,t,l.length,r.length,start.1,start.2.1,le,g,?_,?_⟩
    · rwa [← follow_word start.2.2.1]
    rwa [← follow_word start.2.2.2.1]
  rintro ⟨m,t,a,b,p,lo,le,g,hl,hr⟩
  refine ⟨clockWord a 4647,clockWord b m,?_⟩
  intro k
  have order := Nat.mul_le_mul_right k le
  exact ⟨t*k+m,by omega,by omega,replay_follows hl k,replay_follows hr k,
    (replay_sound hl k).trans (replay_sound hr k).symm⟩

theorem fixed_minimum : FixedPair 256 ∧ ∀ s, 0<s → FixedPair s → 256≤s :=
  ⟨(fixed_iff _).mpr minimum.1,fun s p h => minimum.2 s p ((fixed_iff s).mp h)⟩
end UniformPrefix

open CollatzIterate AffineMeeting

namespace FixedPairClocks

theorem blocked (j w : Nat) (lo : w<4775+256*j) :
    citer 12 (4775+256*j) ≠ citer 1 w := by
  have replayed : replay ⟨256,4775⟩ (clockWord 12 4775)=some ⟨486,9067⟩ := by decide +kernel
  have e := replay_sound replayed j
  simp only [clockWord_length,Form.eval] at e
  rw [Nat.add_comm 4775,e,citer,citer]
  rcases Nat.mod_two_eq_zero_or_one w with even|odd
  · rw [collatz_even even];omega
  rw [collatz_odd odd];omega

theorem necessity {s : Nat}
    (ok : ∀ k, ∃ w, 0<w ∧ w<4647+s*k ∧ citer 12 (4647+s*k)=citer 1 w) :
    256∣s := by
  suffices all : ∀ i≤8, 2^i∣s from all 8 le_rfl
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro small
    obtain ⟨u,eq⟩ := ih (by omega)
    rcases Nat.mod_two_eq_zero_or_one u with even|odd
    · exact ⟨u/2,by rw [eq,pow_succ,Nat.mul_assoc,show 2*(u/2)=u by omega]⟩
    obtain ⟨w,_,lo,hit⟩ := ok (2^(7-i))
    have p : s*2^(7-i)=128*u := by
      rw [eq,Nat.mul_right_comm,← pow_add,show i+(7-i)=7 by omega];rfl
    have z : 4647+s*2^(7-i)=4775+256*(u/2) := by omega
    rw [z] at lo hit
    exact (blocked _ _ lo hit).elim

theorem twelve_one (s : Nat) :
    (∀ k, ∃ w, 0<w ∧ w<4647+s*k ∧ citer 12 (4647+s*k)=citer 1 w) ↔ 256∣s := by
  refine ⟨necessity,?_⟩
  rintro ⟨d,rfl⟩ k
  rw [Nat.mul_assoc]
  exact ⟨_,stride_256_from_4647 (d*k)⟩
end FixedPairClocks

namespace FixedClocks
open CollatzIterate MeetingBarrier

theorem excludes {s : Nat} (thin : ∃ u, Nat.Coprime u 6 ∧ s ∣ 24*u)
    (A B H : Nat) :
    ∃ k : Nat, H<4647+s*k ∧ ∀ a≤A, ∀ w<4647+s*k, ∀ b,
        countOdd b w≤B → citer a (4647+s*k)≠citer b w := by
  obtain ⟨u,co,dv⟩ := thin
  let m := 2^(A+3)
  let n := 3^(3*B+1)
  have mp : 0<m := by dsimp [m];positivity
  have np : 0<n := by dsimp [n];positivity
  have up : 0<u := by by_contra! h;rw [show u=0 by omega] at co;norm_num at co
  have a8 : 8∣m := Nat.pow_dvd_pow 2 (by omega : 3≤A+3)
  have a3 : 3∣n := dvd_pow_self _ (by omega : 3*B+1≠0)
  have mn : Nat.Coprime m n := (by decide : Nat.Coprime 2 3).pow _ _
  have um : Nat.Coprime u m := (co.of_dvd_right (by decide : 2∣6)).pow_right _
  have un : Nat.Coprime u n := (co.of_dvd_right (by decide : 3∣6)).pow_right _
  have umn := um.mul_right un
  obtain ⟨v,hv,hz⟩ := Nat.chineseRemainder mn (m-1) 0
  obtain ⟨r,hr,hu⟩ := Nat.chineseRemainder umn.symm v 4647
  let x := r + m*n*u*(H+4648)
  have large : H+4648≤x := le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos mp np) up))
    (Nat.le_add_left _ _)
  have hmn : x ≡ v [MOD m*n] := by
    apply Nat.ModEq.trans _ hr
    exact Nat.ModEq.add_left r (Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left (dvd_mul_right (m*n) u) _))
  have ux : x ≡ 4647 [MOD u] := by
    apply Nat.ModEq.trans _ hu
    exact Nat.ModEq.add_left r (Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left (dvd_mul_left u (m*n)) _))
  have h := ((hmn.of_dvd (dvd_mul_right m n)).trans hv).add_right 1
  rw [Nat.sub_add_cancel mp] at h
  have two : m∣x+1 := Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  have three : n∣x := Nat.modEq_zero_iff_dvd.mp ((hmn.of_dvd (dvd_mul_left n m)).trans hz)
  have e8 := a8.trans two
  have e3 := a3.trans three
  have e24 : 24∣x-4647 := by omega
  have eu : u∣x-4647 := (Nat.modEq_iff_dvd' (by omega : 4647≤x)).mp ux.symm
  have u24 : Nat.Coprime u 24 := co.pow_right 3 |>.of_dvd_right (by decide)
  obtain ⟨k,hk⟩ := dv.trans (u24.symm.mul_dvd_of_dvd_of_dvd e24 eu)
  have eq : 4647+s*k=x := by omega
  refine ⟨k,by omega,?_⟩
  rw [eq]
  have rej : InverseClockChecker.boundedSmallerMeeting x A (3*B-1)=false := by
    apply (InverseClockChecker.boundedSmallerMeeting_false_iff _ _ _).mpr
    intro a ha b hb w lt
    exact no_early_meeting (A:=A+1) (B:=3*B) two three (by omega) (by omega) lt
  exact fun _ ha _ lt _ h => InverseClockChecker.odd_budget_excluded_of_rejected rej ha lt h
theorem impossible (s : Nat) (thin : ∃ u, Nat.Coprime u 6 ∧ s ∣ 24*u) :
    ¬∃ a b : Nat, ∀ k : Nat, ∃ w : Nat, 0<w ∧ w<4647+s*k ∧ citer a (4647+s*k)=citer b w := by
  rintro ⟨a,b,h⟩
  obtain ⟨k,_,no⟩ := excludes thin a b 0
  obtain ⟨w,_,lt,hit⟩ := h k
  exact no a le_rfl w lt b (by have := count_add w b;omega) hit
end FixedClocks

open CollatzIterate AffineMeeting
namespace ClockChoice

theorem split (k : Nat) :
    (k%2=0 → citer 7 (3+16*k)<3+16*k) ∧
    (k%2=1 → citer 8 (3+16*k)<3+16*k) := by
  have w : replay ⟨16,3⟩ (clockWord 6 3)=some ⟨9,2⟩ := by decide +kernel
  have h := replay_sound w k
  simp only [clockWord_length,Form.eval] at h
  rw [Nat.add_comm (16*k) 3] at h
  constructor
  · intro even
    rw [citer,h,collatz_even (by omega)]
    omega
  intro odd
  rw [citer,citer,h,collatz_odd (n:=9*k+2) (by omega),collatz_even (by omega)]
  omega

theorem separated :
    (∀ k, ∃ a, (a=7 ∨ a=8) ∧ 0<citer a (3+16*k) ∧ citer a (3+16*k)<3+16*k) ∧
    ¬∃ a, (a=7 ∨ a=8) ∧ ∀ k, citer a (3+16*k)<3+16*k := by
  constructor
  · intro k
    rcases Nat.mod_two_eq_zero_or_one k with e|o
    · exact ⟨7,Or.inl rfl,CycleMinimal.citer_pos _ (by omega) _,(split k).1 e⟩
    exact ⟨8,Or.inr rfl,CycleMinimal.citer_pos _ (by omega) _,(split k).2 o⟩
  rintro ⟨a,rfl|rfl,all⟩
  · exact (by decide : ¬citer 7 (3+16*1)<3+16*1) (all 1)
  exact (by decide : ¬citer 8 (3+16*0)<3+16*0) (all 0)
end ClockChoice

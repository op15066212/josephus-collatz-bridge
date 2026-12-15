import JOW
import CollatzBridgeNoMeet
import ModFourDescent
import Mathlib.Tactic

/-! 报三的尾部获胜位置是全域收敛的充分检验集。这里只证明等价归约。
反向提升 x ↦ 4x+1 保留奇数轨道的共同后继，并非声称正向轨道会命中尾部。
每批提升 389 次，同时将 D 的下标增加 1330；二者倍率之比略大于 1。 -/
namespace TailBridge
open OW JosephusStep CollatzIterate

private theorem bounds (i a : Nat) :
    3^a*D 3 i ≤ 2^a*D 3 (i+a) ∧ 2^a*(D 3 (i+a)+1) ≤ 3^a*(D 3 i+1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have d : D 3 (i+a+1) = (3*D 3 (i+a)+1)/2 := rfl
    have lo := Nat.mul_le_mul_left (2^a) (by omega : 3*D 3 (i+a) ≤ 2*D 3 (i+a+1))
    have hi := Nat.mul_le_mul_left (2^a) (by omega : 2*(D 3 (i+a+1)+1) ≤ 3*(D 3 (i+a)+1))
    rw [← Nat.add_assoc, pow_succ,pow_succ]
    constructor <;> nlinarith only [lo,hi,ih.1,ih.2]

def lift (x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => 4*lift x k+1

private theorem scaled (x k : Nat) : 3*lift x k+1 = 4^k*(3*x+1) := by
  induction k with
  | zero => simp [lift]
  | succ k ih => rw [lift,pow_succ]; nlinarith [ih]

set_option exponentiation.threshold 1400 in
private theorem advance {x i : Nat} (hx : 100000 ≤ x) (lo : x ≤ D 3 i) (hi : D 3 i ≤ 2*x) :
    20000*D 3 (i+1330)*x ≥ (20000*D 3 i+x)*lift x 389 ∧
    1000*D 3 (i+1330) ≤ 2001*lift x 389 := by
  obtain ⟨l,u⟩ := bounds i 1330
  have e := scaled x 389
  norm_num at l u e
  constructor
  · nlinarith only [Nat.mul_le_mul_right x l, Nat.mul_le_mul_right x lo, Nat.mul_le_mul_left (D 3 i) hx, Nat.mul_le_mul_right (20000*D 3 i+x) e.le, hx,lo]
  · omega

private theorem merge {x : Nat} (odd : x%2 = 1) (k : Nat) :
    lift x k % 2 = 1 ∧ x ≤ lift x k ∧ citer (2*k+1) (lift x k) = citer 1 x := by
  induction k with
  | zero => simp [lift,odd]
  | succ k ih =>
    rw [lift]
    refine ⟨by omega,by omega,?_⟩
    rw [show 2*(k+1)+1 = 3+2*k by omega, CycleMod3.citer_add,citer_three_four_mul_add_one]
    have h := ih.2.2
    rw [Nat.add_comm,CycleMod3.citer_add,show citer 1 (lift x k) = 3*lift x k+1 from collatz_odd ih.1] at h
    exact h

private theorem cross (n x i : Nat) (hx : 100000 ≤ x) (odd : x%2=1)
    (lo : (40000-n)*x ≤ 20000*D 3 i) (base : x ≤ D 3 i) (hi : D 3 i ≤ 2*x) :
    ∃ y k, x ≤ y ∧ y%4=1 ∧ 999*y ≤ 1000*J 3 y ∧ citer k y = citer 1 x := by
  induction n using Nat.strong_induction_on generalizing x i with
  | h n ih =>
    obtain ⟨a,b⟩ := advance hx base hi
    obtain ⟨o,g,h⟩ := merge odd 389
    by_cases pos : 2*lift x 389 < D 3 (i+1330)
    · have le : dfind 3 (2*lift x 389) ≤ i+1330 := by
        by_contra! lt
        have := dfind_min 3 _ _ lt
        omega
      have v := D_mono_iter 3 (by decide) (dfind 3 (2*lift x 389)) (i+1330-dfind 3 (2*lift x 389))
      rw [Nat.add_sub_of_le le] at v
      refine ⟨_,_,g,by rw [show 389 = 388+1 by decide,lift]; omega,?_,h⟩
      rw [J_ow 3 (by decide) _ (by omega)]
      change 999 * lift x 389 ≤ 1000*(3*lift x 389 - D 3 (dfind 3 (2*lift x 389)))
      omega
    · push Not at pos
      have v := Nat.mul_le_mul_right (lift x 389) lo
      have q : ((40000-n) + 1)*lift x 389 ≤ 20000*D 3 (i+1330) := by
        apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < x)
        nlinarith only [a,v]
      have nz : 0 < n := by
        by_contra! z
        have zn : n = 0 := by omega
        rw [zn] at q
        omega
      have rem : (40000-(n-1))*lift x 389 ≤ 20000*D 3 (i+1330) :=
        le_trans (Nat.mul_le_mul_right _ (by omega)) q
      have base' : lift x 389 ≤ D 3 (i+1330) := by
        apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 20000*x)
        nlinarith only [a, Nat.mul_le_mul_right (lift x 389) base]
      obtain ⟨y,k,le,oy,near,e⟩ := ih (n-1) (by omega) _ _ (hx.trans g) o rem base' pos
      refine ⟨y,k+2*389,g.trans le,oy,near,?_⟩
      rw [CycleMod3.citer_add,e,← CycleMod3.citer_add,Nat.add_comm]
      exact h

/-- 对每个奇数和任意下限，在同一汇合类中找到任意大的尾部代表。 -/
theorem representative (x L : Nat) (odd : x%2=1) :
    ∃ y k, L ≤ y ∧ y%4=1 ∧ 999*y ≤ 1000*J 3 y ∧ citer k y = citer 1 x := by
  let z := lift x (L+100000)
  have ge (k : Nat) : k ≤ lift x k := by
    induction k with
    | zero => omega
    | succ k ih => rw [lift]; omega
  have big : L+100000 ≤ z := ge _
  obtain ⟨o,_,h⟩ := merge odd (L+100000)
  have d := dfind_spec 3 z (by decide)
  have upper : D 3 (dfind 3 z) ≤ 2*z := by
    generalize e : dfind 3 z = j
    cases j with
    | zero => simp [D]; omega
    | succ j =>
      have v := dfind_min 3 z j (by omega)
      change (3*D 3 j+1)/2 ≤ 2*z
      omega
  obtain ⟨y,k,le,oy,near,e⟩ := cross 20000 z _ (by omega) o (by omega : (40000-20000)*z ≤ 20000*D 3 (dfind 3 z)) d.le upper
  refine ⟨y,k+2*(L+100000),by omega,oy,near,?_⟩
  rw [CycleMod3.citer_add,e,← CycleMod3.citer_add,Nat.add_comm]
  exact h
#print axioms representative

/-- 任意大的尾部奇数代表足以检验全体正整数的收敛。 -/
theorem collatz_iff_tail (L : Nat) :
    (∀ x : Nat, 0 < x → ∃ k, citer k x = 1) ↔
    (∀ y : Nat, L ≤ y → y%4=1 → 999*y ≤ 1000*J 3 y → ∃ k, citer k y = 1) := by
  constructor
  · intro all y _ odd _
    exact all y (by omega)
  intro tail x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro pos
    by_cases odd : x%2=1
    · obtain ⟨y,k,ge,o,near,eq⟩ := representative x L odd
      exact CollatzBridgeNoMeet.reaches_one_of_common_iterate x y 1 k eq.symm (tail y ge o near)
    · obtain ⟨k,hit⟩ := ih (x/2) (by omega) (by omega)
      refine ⟨1+k,?_⟩
      rw [CycleMod3.citer_add,show citer 1 x = x/2 from collatz_even (n:=x) (by omega),hit]
#print axioms collatz_iff_tail

/-- 代表自身三步下降，并不直接给原起点的下降见证。 -/
theorem representative_drop {y : Nat} (big : 1 < y) (mod4 : y%4=1) : citer 3 y < y := by
  obtain ⟨m,hm,rfl⟩ : ∃ m : Nat, 1 ≤ m ∧ y = 4*m+1 := ⟨y/4,by omega,by omega⟩
  exact citer_three_four_mul_add_one_lt m hm


/-- 4x+1 提升的共同后继之前，始终不低于原数。 -/
theorem lift_prefix (x k t : Nat) (odd : x%2=1) (le : t ≤ 2*k+1) :
    x ≤ citer t (lift x k) := by
  induction k generalizing t with
  | zero =>
    rw [lift]
    interval_cases t
    · exact le_rfl
    · rw [show citer 1 x = 3*x+1 from collatz_odd odd]; omega
  | succ k ih =>
    obtain ⟨o,g,_⟩ := merge odd k
    rw [lift]
    by_cases lt : t < 3
    · interval_cases t
      · change x ≤ 4*lift x k+1; omega
      · rw [show citer 1 (4*lift x k+1) = 3*(4*lift x k+1)+1 from collatz_odd (four_mul_add_one_odd _)]
        omega
      · change x ≤ collatz (collatz (4*lift x k+1))
        rw [collatz_odd (four_mul_add_one_odd _),collatz_even (by omega)]
        omega
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ t)
      rw [CycleMod3.citer_add,citer_three_four_mul_add_one,← collatz_odd o]
      have h := ih (1+d) (by omega)
      rw [CycleMod3.citer_add] at h
      exact h

theorem lift_drop_iff (x k : Nat) (odd : x%2=1) :
    (∃ t, citer t (lift x k) < x) ↔ ∃ t, citer t x < x := by
  constructor
  · rintro ⟨t,h⟩
    have le : 2*k+1 ≤ t := by
      by_contra! lt
      exact h.not_ge (lift_prefix x k t odd lt.le)
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [CycleMod3.citer_add,(merge odd k).2.2,← CycleMod3.citer_add] at h
    exact ⟨_,h⟩
  · rintro ⟨t,h⟩
    have pos : 1 ≤ t := by
      by_contra! lt
      rw [show t = 0 by omega,citer] at h
      omega
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le pos
    refine ⟨2*k+1+d,?_⟩
    rw [CycleMod3.citer_add,(merge odd k).2.2,← CycleMod3.citer_add]
    exact h
#print axioms lift_drop_iff

private theorem speed (k y : Nat) : y ≤ 2^k * citer k y := by
  induction k with
  | zero => simp [citer]
  | succ k ih =>
    rw [citer, pow_succ, Nat.mul_assoc]
    apply ih.trans
    apply Nat.mul_le_mul_left
    unfold collatz
    split <;> omega

/-- 对同一奇数 x，任何预先指定的检查期限都可能看不到代表降到 x。 -/
theorem delayed (x B : Nat) (odd : x%2=1) :
    ∃ y k, y%4=1 ∧ 999*y ≤ 1000*J 3 y ∧ citer k y = citer 1 x ∧
      citer 3 y < y ∧ ∀ t ≤ B, x < citer t y := by
  obtain ⟨y,k,ge,o,near,hit⟩ := representative x (2^B*x+2) odd
  refine ⟨y,k,o,near,hit,representative_drop (by omega) o,?_⟩
  intro t le
  by_contra! bad
  have := (speed t y).trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) le) bad)
  omega
#print axioms delayed

/-- 严格低于原数才是有效的下降。 -/
theorem collatz_iff_transfer :
    (∀ x : Nat, 0 < x → ∃ k, citer k x = 1) ↔
    (∀ x : Nat, 1 < x → x%2=1 → ∃ y k t, x ≤ y ∧ y%4=1 ∧
      999*y ≤ 1000*J 3 y ∧ citer k y = citer 1 x ∧ citer t y < x) := by
  constructor
  · intro all x big odd
    obtain ⟨y,k,ge,o,near,hit⟩ := representative x x odd
    obtain ⟨t,e⟩ := all y (by omega)
    exact ⟨y,k,t,ge,o,near,hit,by omega⟩
  intro transfer x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro pos
    by_cases one : x=1
    · exact ⟨0,one⟩
    by_cases odd : x%2=1
    · obtain ⟨y,k,t,ge,_,_,hit,lt⟩ := transfer x (by omega) odd
      apply CollatzBridgeNoMeet.reaches_one_of_common_iterate x y 1 k hit.symm
      have yp : 0 < citer t y := by
        clear lt hit
        induction t with
        | zero => simp [citer]; omega
        | succ t h => rw [citer]; unfold collatz; split <;> omega
      obtain ⟨d,e⟩ := ih _ lt yp
      exact ⟨t+d,by rw [CycleMod3.citer_add,e]⟩
    · obtain ⟨d,e⟩ := ih (x/2) (by omega) (by omega)
      exact ⟨1+d,by rw [CycleMod3.citer_add,show citer 1 x = x/2 from collatz_even (n:=x) (by omega),e]⟩
#print axioms collatz_iff_transfer
end TailBridge

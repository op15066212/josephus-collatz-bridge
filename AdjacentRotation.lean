import OrbitMass

namespace OrbitMass
open MixedGap CollatzIterate

private theorem evenTail (s x : ℕ) : Walk (2^s*x) 0 s x := by
  induction s with
  | zero => simpa using Walk.done x
  | succ s ih =>
    rw [pow_succ',mul_assoc]
    exact .even (by omega) (by rw [show 2*(2^s*x)/2 = 2^s*x by omega]; exact ih)

private theorem jumpTail (k s v x y : ℕ) (e : x+1=2^k*v) (h : 3^k*v=2^s*y+1) :
    Walk x k s y := by
  induction k generalizing v x with
  | zero =>
    simp only [pow_zero,one_mul] at e h
    rw [show x=2^s*y by omega]
    exact evenTail s y
  | succ k ih =>
    rw [pow_succ',mul_assoc] at e
    rw [pow_succ,mul_assoc] at h
    refine .odd (by omega) (ih (3*v) _ ?_ h)
    rw [mul_left_comm]; omega

private theorem liftOne (n : ℕ) : ∃ a : ℕ, 3^(2^n) = 2^n*a+1 := by
  induction n with
  | zero => exact ⟨2, by norm_num⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    cases n with
    | zero => exact ⟨4, by norm_num⟩
    | succ n =>
      refine ⟨a+2^n*a^2, ?_⟩
      rw [pow_succ 2 (n+1),pow_mul,ha,pow_succ 2 n]; ring

private theorem ratioPow (n : ℕ) : (n+1)*2^(2*n) ≤ 3^(2*n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.mul_succ,pow_add,pow_add]
    have H := Nat.mul_le_mul_right (2^(2*n)) (show (n+1+1)*4 ≤ (n+1)*9 by omega)
    linarith only [H,ih]

private theorem prependHalves {x o s y : ℕ} (w : Walk x o s y) (d : ℕ) :
    Walk (2^d*x) o (d+s) y := by
  induction d with
  | zero => simpa using w
  | succ d ih =>
    rw [pow_succ',mul_assoc,Nat.succ_add]
    exact .even (by omega) (by rw [show 2*(2^d*x)/2=2^d*x by omega];exact ih)

private theorem twoBound (x : ℕ) : collatz (collatz x) + 1 ≤ 2*(x+1) := by
  by_cases h : x%2=0
  · rw [collatz_even h]; unfold collatz; split <;> omega
  · rw [collatz_odd (by omega : x%2=1), collatz_even (by omega : (3*x+1)%2=0)]; omega

private theorem tailBound (m v : ℕ) : citer (2*m) v + 1 ≤ 2^m*(v+1) := by
  induction m with
  | zero => simp [citer]
  | succ m ih =>
    rw [Nat.mul_succ, citer, citer, pow_succ']
    rw [mul_assoc]
    exact (twoBound _).trans (Nat.mul_le_mul_left 2 ih)

/-- 一对起点同时满足两种比较：同折半次数，及连续 N+1 个共同标准时刻。 -/
theorem joint_rotation_growth (d N B L : ℕ) {α : ℝ} (ha : 0 ≤ α) (hb : α < 1) :
    ∃ x ≥ L, 0 < x ∧ 2^d ∣ x ∧ RotationRun x (d+N) α ∧ RotationRun (x+2^d) (d+N) α ∧
    ∃ k ≥ N, (∀ s ≤ N, ∃ u v, Walk x k (d+s) u ∧ Walk (x+2^d) 0 (d+s) v ∧
      resets (k+(d+s)) x = resets (d+s) (x+2^d) ∧ B*x < u ∧ (0 < d+s → v < x+2^d)) ∧
      ∀ s ≤ N, B*x < citer (2*k+(d+s)) x ∧ citer (2*k+(d+s)) (x+2^d) < x+2^d := by
  let n := 2^N*(B*2^d+1)+2^N*(2*N+3)
  let k := 2*n
  have hn : N < n := by
    have h := Nat.mul_le_mul_right (2*N+3) (show 1 ≤ 2^N from Nat.one_le_pow N 2 (by decide))
    unfold n; omega
  have kn : N ≤ k := by unfold k; omega
  let M := 2^(k+N)
  have mp : 0 < M := by unfold M; positivity
  have hr : 2^k ≤ M := Nat.pow_le_pow_right (by decide) (by omega : k ≤ k+N)
  let D := 2^d
  have dp : 0<D := by unfold D; positivity
  have small : 2^k-1 < M := by omega
  obtain ⟨z,zl,zp,zr,band⟩ := rotation_band (d+N) (D*M) (D*(2^k-1)) L D
    (by positivity) (Nat.mul_lt_mul_of_pos_left small dp) ha hb
  let x := (2^k-1) + M*(z/(D*M))
  have zx : z=D*x := by
    have eq := Nat.mod_add_div z (D*M)
    rw [zr,mul_assoc,← mul_add] at eq
    exact eq.symm
  have rx := band z (by omega) (by omega)
  have ry := band (z+D) (by omega) (by omega)
  let v := 1+2^N*(z/(D*M))
  have ex : x+1 = 2^k*v := by
    have ep : 0 < 2^k := by positivity
    unfold v; rw [mul_add,mul_one,← mul_assoc,← pow_add]; unfold x M; omega
  have m3 : 3^k % 2^N = 1 % 2^N := by
    obtain ⟨a,h⟩ := liftOne N
    rw [show k=2^N*(2*(B*2^d+1)+2*(2*N+3)) by unfold k n; ring,pow_mul,h]
    exact (show 2^N*a+1 ≡ 1 [MOD 2^N] from by simp [Nat.ModEq, Nat.add_mod]).pow (2*(B*2^d+1)+2*(2*N+3)) |>.trans (by simp [Nat.ModEq])
  have ev : 3^k*v ≡ 1 [MOD 2^N] := by
    have hh : v ≡ 1 [MOD 2^N] := by unfold v; simp [Nat.ModEq, Nat.add_mod]
    simpa only [mul_one] using (show 3^k ≡ 1 [MOD 2^N] from m3).mul hh
  have both : ∀ s ≤ N, ∃ u w, Walk z k (d+s) u ∧ Walk (z+D) 0 (d+s) w ∧
      resets (k+(d+s)) z = resets (d+s) (z+D) ∧ B*z < u ∧ (0 < d+s → w < z+D) := by
    intro s hs
    have vp : 0 < v := by unfold v; omega
    have hv : 1 ≤ 3^k*v := Nat.succ_le_of_lt (by positivity)
    have hd : 2^s ∣ 3^k*v-1 := dvd_trans (pow_dvd_pow 2 hs) ((Nat.modEq_iff_dvd' hv).mp ev.symm)
    obtain ⟨u,hu⟩ := hd
    have h : 3^k*v=2^s*u+1 := by omega
    have p := jumpTail k s v x u ex h
    let w := 2^(k-s)*v
    have hw : x+1=2^s*w := by unfold w;rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (hs.trans kn),ex]
    have q : Walk (x+1) 0 s w := hw.symm ▸ evenTail s w
    have P : Walk z k (d+s) u := by rw [zx];exact prependHalves p d
    have Q : Walk (z+D) 0 (d+s) w := by rw [zx,← mul_add_one];exact prependHalves q d
    refine ⟨u,w,P,Q,by simpa only [zero_add] using (rx (d+s) (by omega) k u P).trans (ry (d+s) (by omega) 0 w Q).symm,?_,?_⟩
    · have h1 : 2^s*(B*2^d+1) < n+1 := by
        have h0 := Nat.mul_le_mul_right (B*2^d+1) (Nat.pow_le_pow_right (by decide : 0<2) hs)
        unfold n;omega
      have h2 := Nat.mul_lt_mul_of_pos_right h1 (by omega : 0 < x+1)
      have h3 : (n+1)*(x+1) ≤ 3^k*v := by rw [ex,← mul_assoc]; exact Nat.mul_le_mul_right _ (ratioPow n)
      have h4 := h2.trans_le h3
      rw [h,mul_assoc] at h4
      have h5 := Nat.le_of_mul_le_mul_left (by omega : 2^s*((B*2^d+1)*(x+1)) ≤ 2^s*u) (by positivity)
      rw [zx,← mul_assoc];unfold D; nlinarith
    · intro pos
      rw [zx,← mul_add_one,hw,← mul_assoc];unfold D;rw [← pow_add];exact lt_mul_of_one_lt_left (by unfold w; positivity) (one_lt_pow₀ (by decide) pos.ne')
  refine ⟨z,zl,by omega,⟨x,zx⟩,rx,ry,k,kn,both,?_⟩
  intro s hs
  obtain ⟨u,w,P,_,_,high,_⟩ := both s hs
  refine ⟨by rw [P.standard.1]; exact high,?_⟩
  have hn2 : 2*N+2 ≤ n := by
    have hh := Nat.mul_le_mul_right (2*N+3) (show 1 ≤ 2^N by exact Nat.one_le_pow N 2 (by decide))
    unfold n;omega
  have vp : 0<v := by unfold v;omega
  have hy : z+D=2^(d+k)*v := by rw [zx,←mul_add_one,ex,pow_add,mul_assoc]
  have Q : Walk (z+D) 0 (d+k) v := hy.symm ▸ evenTail (d+k) v
  have eq : citer (d+k) (z+D) = v := by simpa using Q.standard.1
  change citer (2*k+(d+s)) (z+D) < z+D
  rw [show 2*k+(d+s)=s+(2*n+(d+k)) by omega,← Accelerated.citer_add,← Accelerated.citer_add,eq]
  have hsingle (m y : ℕ) : citer m y + 1 ≤ 4^m*(y+1) := by
    induction m with
    | zero => simp [citer]
    | succ m ih =>
      rw [citer,pow_succ',mul_assoc]
      apply le_trans _ (Nat.mul_le_mul_left 4 ih)
      unfold collatz;split <;> omega
  have hbound := (hsingle s (citer (2*n) v)).trans (Nat.mul_le_mul_left _ (tailBound n v))
  rw [hy]
  suffices 4^s*(2^n*(v+1)) ≤ 2^(d+k)*v by omega
  have hw := Nat.mul_le_mul_left (4^s*2^n) (show v+1 ≤ 2*v by omega)
  rw [mul_assoc] at hw
  apply hw.trans
  rw [←mul_assoc,show 4=(2:ℕ)^2 by decide,←pow_mul,←pow_add,←pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
#print axioms joint_rotation_growth

/-- 即使同时给定 d 位低位和任意旋转前缀，仍可在共同折半 d 次后分叉。 -/
theorem delayed_rotation_growth (d N B L : ℕ) {α : ℝ} (ha : 0 ≤ α) (hb : α < 1) :
    ∃ x ≥ L, 0 < x ∧ 2^d ∣ x ∧ RotationRun x (d+N) α ∧ RotationRun (x+2^d) (d+N) α ∧
    ∃ k ≥ N, ∀ s ≤ N, ∃ u v, Walk x k (d+s) u ∧ Walk (x+2^d) 0 (d+s) v ∧
      resets (k+(d+s)) x = resets (d+s) (x+2^d) ∧ B*x < u ∧ (0 < d+s → v < x+2^d) := by
  obtain ⟨z,zl,zp,zd,rx,ry,k,kn,both,_⟩ := joint_rotation_growth d N B L ha hb
  exact ⟨z,zl,zp,zd,rx,ry,k,kn,both⟩
#print axioms delayed_rotation_growth

/-- 任意旋转前缀，在相邻起点上同时实现纯折半和任意倍增长。 -/
theorem adjacent_rotation_growth (N B L : ℕ) {α : ℝ} (ha : 0 ≤ α) (hb : α < 1) :
    ∃ x ≥ L, 0 < x ∧ RotationRun x N α ∧ RotationRun (x+1) N α ∧
    ∃ k ≥ N, ∀ s ≤ N, ∃ u v, Walk x k s u ∧ Walk (x+1) 0 s v ∧
      resets (k+s) x = resets s (x+1) ∧ B*x < u ∧ (0 < s → v < x+1) := by
  simpa using delayed_rotation_growth 0 N B L ha hb
#print axioms adjacent_rotation_growth


open CollatzIterate CollatzC

/-- 给定真实奇偶字、旋转截距与任意有限重数，可同时实现整段等间距起点。 -/
theorem rotation_grid (p z N H L : ℕ) {α : ℝ} (ha : 0 ≤ α) (hb : α < 1) :
    ∃ x ≥ L, 0 < x ∧ ∀ i ≤ H,
      pattern p z = pattern p (x + i * 2^bits p z) ∧
      RotationRun (x + i * 2^bits p z) N α := by
  let m := 2^bits p z
  have hm : 0 < m := by unfold m; positivity
  obtain ⟨x,hx,hp,hr,band⟩ := rotation_band N m (z%m) L (H*m) hm (Nat.mod_lt _ hm) ha hb
  refine ⟨x,hx,by omega,?_⟩
  intro i hi
  constructor
  · rw [pattern_iff_bits]
    change z%m = (x+i*m)%m
    rw [Nat.add_mul_mod_self_right,hr]
  · exact band _ (by omega) (Nat.add_le_add_left (Nat.mul_le_mul_right m hi) x)

/-- 同一真实奇偶字：额外指定任意有限旋转前缀，不改变最短碰撞间距。 -/
theorem rotation_collision_iff (p z N W L : ℕ) {α : ℝ} (ha : 0 ≤ α) (hb : α < 1) :
    (∃ x ≥ L, 0 < x ∧ ∃ y > x, y-x ≤ W ∧ pattern p z = pattern p x ∧
      pattern p z = pattern p y ∧ RotationRun x N α ∧ RotationRun y N α) ↔
    2^bits p z ≤ W := by
  constructor
  · rintro ⟨x,_,_,y,hxy,hw,hx,hy,_,_⟩
    have h := ((pattern_iff_bits _ _ _).mp hx).symm.trans ((pattern_iff_bits _ _ _).mp hy)
    exact (Nat.le_of_dvd (by omega : 0 < y-x) ((Nat.modEq_iff_dvd' hxy.le).mp h)).trans hw
  · intro h
    obtain ⟨x,xl,xp,g⟩ := rotation_grid p z N 1 L ha hb
    have a := g 0 (by decide)
    have b := g 1 le_rfl
    simp only [zero_mul,add_zero] at a
    simp only [one_mul] at b
    have : 0 < 2^bits p z := by positivity
    exact ⟨x,xl,xp,_,by omega,by omega,a.1,b.1,a.2,b.2⟩

/-- 对全部长度 p 的奇偶字取最坏情形，界限同样可达。 -/
theorem rotation_worst_iff (p N W L : ℕ) {α : ℝ} (ha : 0 ≤ α) (hb : α < 1) :
    (∃ x ≥ L, 0 < x ∧ ∃ y > x, y-x ≤ W ∧ pattern p x = pattern p y ∧
      RotationRun x N α ∧ RotationRun y N α) ↔ 2^((p+1)/2) ≤ W := by
  constructor
  · rintro ⟨x,_,_,y,hxy,hw,h,_,_⟩
    exact (word_separation hxy h).trans hw
  · intro h
    obtain ⟨z,_,lt,pat,dist⟩ := sharp_word p
    have hd := (Nat.modEq_iff_dvd' lt.le).mp ((pattern_iff_bits _ _ _).mp pat)
    have bound := (Nat.le_of_dvd (by omega : 0 < citer 2 z-z) hd).trans (dist.le.trans h)
    obtain ⟨x,xl,xp,y,xy,w,px,py,rx,ry⟩ := (rotation_collision_iff p z N W L ha hb).mpr bound
    exact ⟨x,xl,xp,y,xy,w,px.symm.trans py,rx,ry⟩

/-- 观测窗口宽 W（端点差），可容纳 H+1 个同读数起点的精确判据。 -/
theorem rotation_pack_iff (p z N H W L : ℕ) {α : ℝ} (ha : 0 ≤ α) (hb : α < 1) :
    (∃ f : ℕ → ℕ, StrictMono f ∧ L ≤ f 0 ∧ 0 < f 0 ∧ f H - f 0 ≤ W ∧
      ∀ i ≤ H, pattern p z = pattern p (f i) ∧ RotationRun (f i) N α) ↔
    H * 2^bits p z ≤ W := by
  let m := 2^bits p z
  have mp : 0 < m := by unfold m; positivity
  constructor
  · rintro ⟨f,mono,_,_,w,h⟩
    have sep : ∀ i ≤ H, f 0 + i*m ≤ f i := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        intro hi
        have lt : f i < f (i+1) := mono (Nat.lt_succ_self i)
        have a := (pattern_iff_bits _ _ _).mp (h i (by omega)).1
        have b := (pattern_iff_bits _ _ _).mp (h (i+1) hi).1
        have dv : m ∣ f (i+1)-f i := (Nat.modEq_iff_dvd' lt.le).mp (a.symm.trans b)
        have step := Nat.le_of_dvd (by omega : 0 < f (i+1)-f i) dv
        have := ih (by omega)
        rw [Nat.succ_mul]; exact (by omega : f 0 + (i*m + m) ≤ f (i+1))
    have := sep H le_rfl
    change H*m ≤ W
    omega
  · intro h
    obtain ⟨x,xl,xp,g⟩ := rotation_grid p z N H L ha hb
    refine ⟨fun i => x+i*m, ?_, by simpa using xl, by simpa using xp, ?_, g⟩
    · intro i j lt
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right lt mp) x
    · simpa [m] using h

#print axioms rotation_pack_iff
#print axioms rotation_grid
#print axioms rotation_collision_iff
#print axioms rotation_worst_iff

end OrbitMass

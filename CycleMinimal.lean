import CollatzC
import CycleMod3

/-!
# 正环的最小点

把一个正返回轨道的最小值与其首尾奇偶性分开形式化。这里的最小点
是轨道中的某个点，不把任意返回起点误当成最小点。
-/
namespace CycleMinimal

open CollatzIterate CollatzC CycleMod3

def orbit (p n : Nat) : List Nat := (List.range p).map (fun i => citer i n)

theorem orbit_length (p n : Nat) : (orbit p n).length = p := by
  simp [orbit]

theorem citer_pos (n : Nat) (hn : 0 < n) : ∀ k, 0 < citer k n
  | 0 => hn
  | k + 1 => by
      by_cases hmod : (citer k n) % 2 = 0
      · rw [show citer (k + 1) n = collatz (citer k n) from rfl,
          collatz_even hmod]
        have hcur := citer_pos n hn k
        omega
      · have hmod1 : (citer k n) % 2 = 1 := by omega
        rw [show citer (k + 1) n = collatz (citer k n) from rfl,
          collatz_odd hmod1]
        omega

theorem orbit_mem (p n i : Nat) (hi : i < p) : citer i n ∈ orbit p n := by
  apply List.mem_map.mpr
  exact ⟨i, List.mem_range.mpr hi, rfl⟩

theorem orbit_fixed (n p i : Nat) (h : citer p n = n) :
    citer p (citer i n) = citer i n := by
  calc
    citer p (citer i n) = citer (i + p) n := by
      symm
      exact citer_add i p n
    _ = citer (p + i) n := by rw [Nat.add_comm]
    _ = citer i (citer p n) := by exact citer_add p i n
    _ = citer i n := by rw [h]

theorem min_point (n p : Nat) (hn : 0 < n) (hp : 0 < p)
    (_h : citer p n = n) :
    ∃ m i, i < p ∧ citer i n = m ∧
      (∀ b, b ∈ orbit p n → m ≤ b) ∧ 0 < m := by
  have hne : orbit p n ≠ [] := by
    intro hz
    have hlen : (orbit p n).length = 0 := by rw [hz]; rfl
    rw [orbit_length] at hlen
    omega
  have hmin_none : (orbit p n).min? ≠ none := by
    intro hnone
    exact hne (List.min?_eq_none_iff.mp hnone)
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists.mp hmin_none
  have hchar := (List.min?_eq_some_iff).mp hm.symm
  rcases hchar with ⟨hm_mem, hm_le⟩
  rcases List.mem_map.mp hm_mem with ⟨i, hi, him⟩
  have hi_lt : i < p := List.mem_range.mp hi
  have hm_pos : 0 < m := by
    rw [← him]
    exact citer_pos n hn i
  exact ⟨m, i, hi_lt, him, hm_le, hm_pos⟩

theorem next_index (i p : Nat) (hi : i < p) :
    (if i + 1 < p then i + 1 else 0) < p := by
  split
  · assumption
  · omega

theorem next_value (n p i : Nat) (hi : i < p) (h : citer p n = n) :
    collatz (citer i n) = citer (if i + 1 < p then i + 1 else 0) n := by
  by_cases hnext : i + 1 < p
  · simp only [hnext, ↓reduceIte]
    rw [show collatz (citer i n) = citer 1 (citer i n) from rfl]
    rw [← citer_add i 1 n]
  · have hip : i + 1 = p := by omega
    simp only [hnext, ↓reduceIte]
    rw [show collatz (citer i n) = citer 1 (citer i n) from rfl]
    rw [← citer_add i 1 n, hip, h]
    rfl

theorem pred_value (n p i : Nat) (hi : i < p) (hp : 0 < p)
    (h : citer p n = n) :
    ∃ j, j < p ∧ citer j n =
      (if i = 0 then citer (p - 1) n else citer (i - 1) n) ∧
      collatz (citer j n) = citer i n := by
  by_cases hi0 : i = 0
  · subst i
    refine ⟨p - 1, ?_, ?_, ?_⟩
    · omega
    · simp
    · rw [show collatz (citer (p - 1) n) = citer 1 (citer (p - 1) n) from rfl]
      rw [← citer_add (p - 1) 1 n]
      have hpform : p - 1 + 1 = p := by omega
      rw [hpform, h]
      rfl
  · have hi1 : 1 ≤ i := by omega
    refine ⟨i - 1, ?_, ?_, ?_⟩
    · omega
    · simp [hi0]
    · rw [show collatz (citer (i - 1) n) = citer 1 (citer (i - 1) n) from rfl]
      rw [← citer_add (i - 1) 1 n]
      have hiform : i - 1 + 1 = i := by omega
      rw [hiform]

theorem minimal_cycle_endpoints (n p : Nat) (hn : 0 < n) (hp : 0 < p)
    (h : citer p n = n) :
    ∃ m i j, i < p ∧ j < p ∧ citer i n = m ∧ citer j n =
      (if i = 0 then citer (p - 1) n else citer (i - 1) n) ∧
      (∀ b, b ∈ orbit p n → m ≤ b) ∧ m ≤ n ∧ citer p m = m ∧ 0 < m ∧
      m % 2 = 1 ∧ (citer j n) % 2 = 0 := by
  obtain ⟨m, i, hi, him, hmin, hmpos⟩ := min_point n p hn hp h
  have hnexti := next_index i p hi
  have hnext := next_value n p i hi h
  have hm_fixed : citer p m = m := by
    rw [← him]
    exact orbit_fixed n p i h
  have hm_le_n : m ≤ n := by
    exact hmin n (orbit_mem p n 0 (by omega))
  have hnext_mem : citer (if i + 1 < p then i + 1 else 0) n ∈ orbit p n :=
    orbit_mem p n _ hnexti
  have hmin_next : m ≤ collatz m := by
    calc
      m ≤ citer (if i + 1 < p then i + 1 else 0) n := hmin _ hnext_mem
      _ = collatz (citer i n) := hnext.symm
      _ = collatz m := by rw [him]
  have hm_odd : m % 2 = 1 := by
    by_cases hmeven : m % 2 = 0
    · rw [collatz_even hmeven] at hmin_next
      have hmhalf : m / 2 < m := by omega
      omega
    · omega
  obtain ⟨j, hj, hjval, hpred⟩ := pred_value n p i hi hp h
  have hpred_mem : citer j n ∈ orbit p n := orbit_mem p n j hj
  have hmin_pred : m ≤ citer j n := hmin _ hpred_mem
  rw [him] at hpred
  have hpred_even : (citer j n) % 2 = 0 := by
    by_cases hodd : (citer j n) % 2 = 1
    · rw [collatz_odd hodd] at hpred
      omega
    · omega
  exact ⟨m, i, j, hi, hj, him, hjval, hmin, hm_le_n, hm_fixed, hmpos, hm_odd, hpred_even⟩

#print axioms CycleMinimal.minimal_cycle_endpoints
end CycleMinimal

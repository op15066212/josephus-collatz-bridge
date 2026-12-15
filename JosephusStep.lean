import CollatzIterate

/-!
# 候选 1（不动点集同构）为什么必空：J 没有不动点，collatz 有

先考察以下问题：

    用「不动点」：J_q 与 citer 的不动点集，是否同构

本文件给出一个判据，说明这条在字面意义上必空。

## 一、J 的定义与「无不动点」

    J q 0     = 0
    J q (n+1) = (J q n + q) % (n+1)

（即 J_q(n) = (J_q(n-1) + q) mod n，J_q(1) = 0。0-indexed 的经典约瑟夫递推。）

关键事实：**J_q(n) < n，对任意 q 和 n > 0。**
所以方程 J_q(n) = n 无解 —— J 的不动点集恒空。

python 跑过：q=3，n<=500，J_3(n)==n 一个都没有。

## 二、collatz 有不动点，也有环

    collatz 0 = 0

所以 collatz 的不动点集非空，且 citer 的环非空（CycleOf 有居民）。

## 三、所以「不动点集同构」是空的

两个集合一个恒空、一个非空，不可能同构。**这不是「还没找到」，是可证的否定。**

## 四、这与 Bridge 形状的关系

    Bridge := { f : Nat ~ Nat // f o jstep = citer o f }

f 双射把不动点映到不动点，所以 jstep 与 collatz 的不动点集必等势。
若 jstep 的 n 分量严格递减（J 那侧），不动点集空；collatz 非空。**Bridge 空。**

**但这不是说「两边无关」**：J 的「一步」让 n 递减，collatz 的「一步」保持量级 ——
它们是两个不同的动力系统，桥必须是一个「编码」而不是「同构」。
编码可以丢结构（比如把 n 的分量投影掉，只剩词），同构不行。

## 怎么红

tests/bad/Josephus_fixedpoint.lean.bad：断言存在 n 使 J_q(n) = n。
由 J_lt 立刻矛盾。
-/

namespace JosephusStep

/-- 0-indexed 约瑟夫递推：J_q(n) = (J_q(n-1) + q) mod n，J_q(0) = 0。 -/
def J (q : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (J q n + q) % (n + 1)

/-- **J 的值永远小于下标**。这是「J 无不动点」的全部理由。 -/
theorem J_lt (q n : Nat) (h : 0 < n) : J q n < n := by
  cases n with
  | zero => omega
  | succ m => exact Nat.mod_lt _ (Nat.succ_pos m)

/-- 推论：J_q 没有不动点。 -/
theorem J_no_fixedpoint (q n : Nat) (h : 0 < n) : J q n ≠ n := by
  have := J_lt q n h
  omega

/-- 对照：collatz 有一个不动点。 -/
theorem collatz_has_fixedpoint : CollatzIterate.collatz 0 = 0 := by decide

/-- 前几个值（q = 3，n = 0..7）：0, 0, 1, 1, 0, 3, 0, 3 -/
theorem J_three_values :
    J 3 0 = 0 ∧ J 3 1 = 0 ∧ J 3 2 = 1 ∧ J 3 3 = 1 ∧
    J 3 4 = 0 ∧ J 3 5 = 3 ∧ J 3 6 = 0 ∧ J 3 7 = 3 := by
  decide

end JosephusStep

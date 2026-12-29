# 约瑟夫与考拉兹：对象对应、已证桥与缺口

**范围。** 这张图记录仓库里已经证明的对应关系，不宣称两个递推在所有对象上完全等价。座号、轨道有界和命中 1 是不同命题；每条桥都标明方向和条件。

## 对象图

```mermaid
flowchart LR
  subgraph J["约瑟夫一侧：固定报 3 的首圈"]
    R["幸存者排名 s"]
    S["首圈原座号 φ(s)=s+floor((s−1)/2)"]
    N["有限圆环容量 N"]
    R -->|"firstSweepSeat；排名可逆恢复"| S
    S -->|"φ(s)≤N"| N
  end

  subgraph C["考拉兹一侧：固定起点 r 的标准轨道"]
    X["状态 n_t=citer(t,r)"]
    P["奇态时刻 O_r={t | n_t 奇}"]
    B["整条标准轨道有统一上界 B"]
    T["标准轨道最终周期"]
    X -->|"标准迭代：奇步 3n+1；偶步 n/2"| P
    P -->|"奇态有界；奇步至多 3B+1，偶步下降"| B
    B -->|"有限状态鸽笼"| T
  end
  S -->|"odd s: φ(s)+1=citer(2,s); even s: φ(s)+1=3*collatz(s)"| X

  N <-->|"对固定 r：有限容量覆盖 iff 整轨道有界"| B
  X -->|"circleSweepRealizesOrbit：每个奇步读出后两态"| Q["有效单圈摘要 obs"]
  Q <-->|"已证 iff"| T
  N -->|"容量生成并校验摘要"| Q
  X -->|"奇轮标签 k；NextWithOddCount"| W["有限标签字 w"]
  W -->|"gain、den、offset 仿射恒等式"| F["闭字固定点 / 周期"]
  F -->|"非平凡周期给出某容量的 checker 见证"| N
  G["全局命中 1"] <-->|"已证等价归约"| A["每个奇起点有限圈覆盖<br/>且所有容量无非平凡周期"]
```

全局覆盖的量词是“对每个正奇起点 r，存在容量 N(r)”，不要求一个容量覆盖所有起点。下面的轨道—容量等价逐个固定 r。

## 已证明的桥

### 1. 首圈排名与座号互逆

固定报 3 的首圈幸存者排名 s>0 对应原座号
`φ(s)=firstSweepSeat(3,s)=s+floor((s-1)/2)`。
`firstSweepSeat_spec` 证明该座号存活且排名为 s；`firstSweepSeat_count` 给出反向恢复。`firstSweepSeat_three_succ_eq_jnext` 证明 `φ(s)+1=Jnext(s)`。再结合 `JnextC.jnext_odd`，对正奇 s 有 `φ(s)+1=citer(2,s)`；对正偶 s 则是 `φ(s)+1=3*collatz(s)`。所以它只在奇态对应标准考拉兹两步；偶态是不同的加速变换，不能把约瑟夫递推全域等同于考拉兹轨道。两条分支已形式化在 `CycleWordActualWindow.lean`。
这不能逐步推广成无修正的幂次共轭：`JnextC.jiter_expand` 保留损耗项 `lost`，且 Lean 反例 `JnextC.jiter_two_two_factor_counterexample` 核实 `jiter 2 2 = 5`、`citer 3 2 = 2`，所以 `jiter 2 2 ≠ 3 * citer 3 2`。整轨道对应必须保留奇偶造成的累计修正，不能把两步单态公式直接乘起来。

### 2. 固定起点容量覆盖等价于整条轨道有界

Lean 定理 `JosephusCircleRecovery.CycleWordActualWindow.fixed_odd_orbit_circle_iff_orbit_bounded` 证明：对固定正奇起点 r，

`(∃ N, circleOddSeatStayCheck N r = true) ↔ (∃ B, ∀ t, citer t r ≤ B)`.

已有 checker 定理把左侧展开为每个奇态座号满足 `firstSweepSeat 3 (citer t r) ≤ N`。因 s≤φ(s)≤2s，容量界先界住所有奇态。奇态下一步至多 3N+1，偶态折半下降，归纳得整条轨道上界 3N+1。反过来，若整条轨道不超过 B，则每个奇态座号不超过 2B，取容量 N=2B 即可。

这座双向桥刻画的是覆盖，不推出命中 1：有界轨道仍可能进入非平凡周期。另有 `fixed_circle_forces_eventual_periodic` 将有界 + 有限值鸽笼接上：每个容量覆盖的固定轨道最终重复，且重复后整段循环。因此“排除非平凡周期”正是覆盖能升级为全局收敛所需的另一环；最终周期也可能是 1 的平凡周期。

### 3. 完整单圈读数等价于最终周期

`circleSweepRealizesOrbit x obs` 记录同一份经过验证的报 3 圆环摘要 obs，并要求对每个奇态时刻 t，幸存者座位 s 同时读出 `citer (t+1) x = 2*(s+1)` 和 `citer (t+2) x = s+1`。这保留奇步及其紧随折半的两态，不是只比较一个容量数字。

`circleSweepRealizesOrbit_iff_check` 将全轨道单圈读数双向化为“摘要校验通过，且所有奇态首圈座号都在摘要容量内”。`exists_circleSweepRealizesOrbit_iff_eventually_periodic` 对任意起点 x 证明：存在这样的摘要，当且仅当整条轨道最终周期。进一步，Lean 定理 `fixed_odd_circle_iff_eventually_periodic` 把两者合成：对固定正奇起点 r，存在 N 使 `circleOddSeatStayCheck N r = true`，当且仅当 `citer` 轨道最终周期。有限上界通过鸽笼给出重复；最终周期反过来给出有限前缀与周期段的统一容量。

所以这条完整读数桥精确连接“一个圆环能承载该整条轨道”与“该轨道最终循环”，却不声称最终循环一定是 1。

### 4. 标签字保持精确块演化

`NextWithOddCount x y k` 记录两个偶端点间的折半次数及其间奇态；`OddWordPath w x y` 按顺序拼接这些块。`oddWordPath_standard_counts` 把标签字接到标准时钟

`p = length(w) + 2 * sum(w)`，

并精确给出奇步数 `sum(w)`、偶步数 `length(w)+sum(w)` 和末状态。闭字还满足仿射恒等式

`den(w) * (y+2) = gain(w) * (x+2) + offset(w)`.

当 y=x 时它成为闭路固定点条件。非平凡闭路可被某个容量的 checker 检出；反向也已证明从 checker 周期构造闭合非平凡字。因此字表示保留了轨道顺序和标准时钟，不只是计数近似。
### 5. 加速 Tc 时钟与标准考拉兹时钟

Accelerated.Tc 在偶态走一个标准 Collatz 步，在奇态走两个标准步；TcIter_eq_citer 给出精确时钟换算 TcIter j x = citer (j + oddCount j x) x。新定理 accelerated_prefix_noncontractive_implies_standard_prefix 证明：若前 N 个加速状态都不低于固定起点 x，那么前 N 个标准状态也都不低于 x。奇态时钟跳过的唯一中间态是 3x+1 型，严格大于奇态本身。逐个 N 另选起点的有限前缀例子不能替代某个固定起点的无限轨道结论。
定理 `accelerated_never_below_iff_standard_never_below` 把结论提升为整条轨道的双向对应：固定起点 x 的所有 TcIter 状态都不小于 x，当且仅当所有 citer 状态都不小于 x。标准时钟中的奇态跳过值 3x+1 高于该奇态，故加速前缀到标准前缀的方向不丢下界；反向在精确时刻 `j + oddCount j x` 取样即可。它消除了“两个时钟对这项全称轨道性质是否一致”的桥接义务，但没有证明任一起点最终低于自身；逐个有限 N 选出的高起点也仍不构成一个不下降的无限轨道。
新增 `collatz_iff_every_start_has_strict_drop`：考拉兹全局命中 1 等价于每个 x>1 都有某个标准时刻 t 使 `citer t x < x`。反向证明对起点作强归纳，在下降后的正整数上继续，并以 `citer` 的时钟拼接合成命中时刻。结合上一条双向时钟定理，未解决义务可等价表述为：每个 x>1 的 Tc 轨道必须有状态低于 x；这仍是需要证明的全称下降断言，不是已有结论。
`accelerated_drop_iff_josephus_split_descent` 再把这个全称下降义务与现有 `CollatzBridgeNoMeet.reaches_one_iff_split_descent` 合并：每个 x>1 的 Tc 轨道有低于 x 的状态，当且仅当对每个 x>1、每个满足 `2^k ∣ x+1` 且 `JnextC.jiter k x` 为偶数的分岔，标准轨道都能从该半值降到 x 以下。它明确了从约瑟夫分岔到整条加速轨道下降的双向接点；两边全称命题尚未证明。
这里的分岔下标不是额外自由参数：`jiter_odd_prefix_iff` 把 `2^k ∣ x+1` 精确翻译成前 k 个约瑟夫输入全奇；若第 k 项偶，则 k 是首个偶项。`first_even_split_index_unique` 证明这样的 k 至多一个，`CollatzShortcut.exists_first_orbit_split` 给出存在性。因此每个起点恰有一个待处理的首分岔。

## 总命题与尚未接通的桥

Lean 定理 `collatz_iff_all_odd_eventually_periodic_and_cycle_clear` 把全局目标精确拆为：

`所有正整数标准轨道命中 1`

当且仅当

`每个正奇起点的标准轨道最终周期，且每个容量都没有非平凡周期见证`。

其中“每个正奇起点最终周期”由固定起点定理等价翻译成“每个正奇起点能被某个有限容量覆盖”。进一步，`collatz_iff_all_odd_periodic_and_no_normalized_cycle_word` 用 `clear_iff_excludes_normalized_words` 把第二项双向翻译为：每个含非 1 标签的规范字都被周期起点检查器拒绝。这是全局目标和规范字对象的精确 iff，不是对任一全称义务的证明；终证仍须证明两项全称条件。


闭周期还必须满足计数密度界，包括规范闭字的 `389 * sum(w) < 665 * length(w)`。这不提供统一字长上界。已形式化的 `density_bound_alone_has_unbounded_nontrivial_words` 说明密度与非平凡标签条件单独不足；其构造不保证是闭合接受路径，不是 Collatz 反例。

**距离无条件终证仍缺：**

1. 对每个正奇起点证明整条标准轨道有界，亦即找到某个有限圈容量覆盖该轨道。
2. 排除任意容量上的非平凡周期，或给出等价的任意周期长度排除证明。
3. 将两项汇合为全体正整数的奇 3n+1、偶 n/2 迭代必到 1，并独立核实证明依赖。

因此目前已给出对象图、一座固定起点容量—整轨道有界双向桥，以及闭字的精确轨道桥；完整无条件全局理论和考拉兹终证尚未完成。

## 可复核入口

- [容量—有界等价与周期字定理](../CycleWordActualWindow.lean)
- [实际奇偶步计数与密度界](../CycleActualCounts.lean)
- [全局归约与容量 checker](../JosephusCircleRecovery.lean)
- [标签块、标准时钟及仿射恒等式](../ChainReadingWords.lean) · [轨道对应](../ChainReadingCollatz.lean)

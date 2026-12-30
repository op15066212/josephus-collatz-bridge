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
这里的分岔下标不是额外自由参数：`jiter_odd_prefix_iff` 把 `2^k ∣ x+1` 精确翻译成前 k 个约瑟夫输入全奇；若第 k 项偶，则 k 是首个偶项。新定理 `CollatzShortcut.unique_first_even_split_index` 对每个 x>0 证明这样的 k 存在且唯一。于是起点到首分岔下标是一个全域单值映射，且 `JnextC.jiter_even_split_next_eq_three_citer` 给出分岔后的下一态精确关系。
`JnextC.jiter_even_split_next_eq_three_citer` 补上首个偶分岔后的相邻态映射：若前 k 个输入全奇且第 k 态偶，则 `jiter (k+1) x = 3 * citer (2*k+1) x`。分岔态 y 的 Josephus 下一态是 `3*(y/2)`，标准轨道下一态是 `y/2`，因此两边此处有精确的因子 3 对应；该式本身不提供下降或收敛。
再结合前缀损耗闭式 `lost_eq_three_pow_sub_two_pow_of_odd_prefix`，已将首分岔提升为单值精确端点公式：`CollatzShortcut.unique_first_even_split_affine_and_successor` 对每个 x>0 给出唯一 k，并给出商态 `jiter k x = (3^k*(x+1))/2^k - 1`、仿射式 `2^k*(jiter k x+1)=3^k*(x+1)`，以及后继式 `jiter (k+1) x=3*citer (2*k+1) x`。这是全域定义的分段编码及其端点/后继对应；它仍未给出逐段轨道有界、下降或排除非平凡周期的结论。
更强地，`JnextC.jiter_prefix_endpoint_range` 证明固定 k 时端点映射的像恰好是 `3^k ∣ y+1` 的数：`(∃ x, 2^k ∣ x+1 ∧ jiter k x = y) ↔ 3^k ∣ y+1`。反向构造取 `x=2^k q−1`（其中 `y+1=3^k q`），再用精确仿射式消去公共的 `2^k`。因此每个固定奇前缀长度的映射在其 2-adic 输入层与 3-adic 输出层之间是满射；这不是所有起点轨道全局收敛的结论，也没有推出各层拼接后保持下降。
进一步，`JnextC.first_even_endpoint_odd_quotient_range` 把输入限制到精确首偶层：`x+1=2^k q` 且 q 奇，当且仅当对应端点 `jiter k x=y` 满足 `y+1=3^k q` 且同一个 q 奇。于是首分岔下标 k 不变，剩余奇商 q 在 Josephus 的 2-adic 输入编码与端点的 3-adic 编码间保持不变。这是该层的双向参数化，但没有连接不同 k 层的后续状态下降。
与之配套，`CollatzShortcut.unique_positive_split_coordinates` 把每个正起点唯一编码为 `(k,q)`（q 奇），并且 `positive_start_of_split_coordinates` 反向重建每个满足 `2^k q>1` 的这类坐标。排除的唯一边界对 `(0,1)` 对应自然数起点 0。因此正整数与首分岔坐标之间是精确双射，且块端点保持同一个 q；该双射尚未给出跨块迭代的下降不变量。
更进一步，`CollatzShortcut.split_coordinate_transition` 把跨层一步也精确编码：若当前首分岔坐标为 `(k,q)`，下一 Jnext 状态自身的唯一坐标 `(k',q')` 满足 `2^(k'+1)q'+1=3^(k+1)q`。这给出了层间更新的整除/商约束，连接不同 k 层；但尚未从该递推证明全局 q 或轨道高度下降，核心 Collatz 缺口仍在。
同时，`split_coordinate_transition_growth` 证明每次坐标更新都严格增大编码输入尺度：`3^k q < 2^k' q'`。这排除了该编码状态自身的重复，给出一个可用的单调量；但编码尺度增长不等于标准 Collatz 数值下降，尚不能据此推出命中 1。

### 6. 短返回连续发生时的退出下降

[ShortReturnExit.lean](../ShortReturnExit.lean) 把标签 `(2,1)` 译成恰好五个标准步的首次 `1 mod 4` 返回。若固定起点满足 `x+7=4·8^n·q`，则前 `n` 个这样的返回都由它自己的轨道实现，第 `5n` 步的状态 `y` 满足 `y+7=4·9^n·q`。若再有 `3y+1=2^b z`，则 `z<x` 当且仅当 `12·9^n·q<2^b x+20`：比较的是整段终点与原起点，不只是最后一段是否下降。

例如每个 `x=81913+131072k` 都在第 24 个标准步到达 `49205+78732k<x`。这是该余数类的逐点下降证书，可接入第五节的强归纳；其他起点依然需要独立的下降证书。

**三步退出不一定偿还前面的上升。** `short_streak_two_halving_exit` 给出整族实际轨道：对任意 `n≥1` 和 `k≥0`，取 `q=4k+2`、`x=4·8^n·q−7`。前 `n` 次短返回都不低于 `x`，且随后的三步首次返回从 `y=citer(5n,x)` 降到 `z=3·9^n·q−5<y`。但 `z<x` 当且仅当 `n≤2`；若 `n≥3`，则 `z>x`。因此“等短返回结束，再用第一次局部下降完成归纳”这条路线不成立。该反例只涉及采样的返回状态，不声称中间标准步没有下降，也不声称这些起点永远不下降。

**对一个子族，下一次返回降到原起点以下。** `second_exit_recovers_seed` 证明：对每个 `n≥3`，存在一个 `k₀`，使所有 `k=k₀+2^(n+2)j`（`j≥0`）对应的起点仍在第 `5n+3` 步到达 `z>x`，但从这个 `z` 继续走一个奇步和恰好 `n+2` 个偶步，就在第 `6n+6` 步到达 `w≡1 (mod 4)` 且 `w<x`。证明逐次提升模 2 的同余，选定 `k₀`，使 `3z+1=2^(n+2)w`；选定起点后没有更换轨道。该整族因此有严格下降证书，可接回第五节的强归纳；它不覆盖同一 `n` 的所有 `k`，更不证明任意正起点的后续返回必下降。

**覆盖边界。** 本节的起点都满足 `x≡1 (mod 4)` 且 `x>1`；[已有的三步下降定理](../ModFourDescent.lean) 已为这些起点提供更早的严格下降。这里新增的是约瑟夫返回采样下的精确轨道与下降时刻，不增加标准时钟下已知会下降的起点范围。用于终证时，不能把 `1 mod 4` 层内的下降当作入层前原起点的下降；接下来要控制入层前的增长，或直接为尚无证书的固定起点证明严格下降。

### 7. 从层外起点偿还入层前的增长

[ShortReturnExit.lean](../ShortReturnExit.lean) 的 `longer_return_repays_entry` 把上一节接回层外起点。给定任意正整数 `s`，可构造 `x=2^(s+1)·r−1≡3 (mod 4)`：它在第 `2s` 个标准步首次进入 `1 mod 4`，入口 `y>x`；再取 `n=s+3`，第 `2s+5n+3` 步仍在 `z>y`，但第 `2s+6n+6=8s+24` 步已到达 `w<x`。例如 `s=1` 可取 `x=4521979`，相应的 `y,z,w` 分别为 `6782969,8148757,381973`。

证明在起点处解一个二进同余来匹配入口和退出分解，随后一直沿同一条轨道；用 `6561·27^s ≤ 8192·32^s` 比较尾段与原起点，而不只比较 `w` 和入口 `y`。这为每个首次入层时刻提供了至少一个可接强归纳的层外起点；**不证明固定的任意 `r` 都满足同余或存在另一段偿还增长的后缀**。从构造见证推进到任意固定起点的后缀存在性，仍是待证义务。

### 8. 固定起点的短返回切点

`fixed_seed_short_streak_cutoff` 不另选起点。对给定的任意 `x≡3 (mod 4)`，从 `x+1=2^(s+1)r`（`r` 为奇数）读出首次进入 `1 mod 4` 的时刻 `2s`。设入口为 `y`，从 `(y+7)/4=8^nq`（`q` 不被 8 整除）读出紧接着的连续短块数 `n`；这里的短块特指从 `25 mod 32` 启动的 `(2,1)` 型。第 `2s+5n` 步到达 `z≢25 (mod 32)`，且截至该步的**所有标准步**都没有跌破原起点 `x`，包括两次返回之间的中间步。例如 `x=59` 时，首次入层在第 2 步、入口为 89，短块末端在第 7 步、值为 101。

因此，对这个固定的 `x`，严格下降证书当且仅当从切点 `z` 出发的实际后缀有某一步低于 **`x`**。与之相对，`no_uniform_descent_at_fixed_layer_entry` 证明：即使固定首次入层时刻 `2s`，仍可为每个 `n` 找到不同起点，使前 `2s+5n` 步都不下降。前者排除了单条轨道在这段短块内无限停留；后者排除了只依赖首次入层时刻的统一下降期限。两者都不保证切点之后存在跌破 `x` 的后缀。

**排除一种任意长度的闭合返回字。** [短块＋一次直接折半退出](ShortExitCycle.md)证明：任意多个 `(2,1)` 五步短块后，若只接一个奇步与连续折半，不可能回到原起点（零短块时仅有 1 的循环）。这是排环义务的独立进展；含其他返回形状的闭路尚未排除。 同一坐标还排除了[恰有两次直接退出的非平凡闭字](ShortExitCycle.md#5-同一坐标再排除恰有两次直接退出的闭字)，两段短块数和折半数无需相同；固定轨道不能最终反复读到这种字。

同一坐标已[排除三次及四次直接退出的非平凡闭字](ShortExitCycle.md#6-任意固定出口数有限搜索归约三次与四次的完整排除)；任意固定出口数有有限归约，而无出口数的全称排除。固定不重复轨道若最终只用这两类块，则[短块不能长期低密度](ShortExitCycle.md#7-固定的不重复轨道短块不能长期稀疏)；还须证明任一固定轨道实际后缀下降，不能把这个标签前提当作通用。
**优先推进固定起点的实际返回字。** 这条路线直接保留原起点与标准时钟，能逐段核对是否严格跌破原起点；无需先选择覆盖容量。最重要的断点是：走出已证明有限的短块前缀后，怎样迫使同一条轨道出现下降后缀。本轮在[固定轨道的重复字](ShortExitCycle.md#4-对固定轨道的后果连无限重复的返回字也排除)上排除了一个不限长度的最终重复形状；仍缺对其他周期字和不断换形状的轨道的控制。有限圆环覆盖是另一条归约，不是原目标的独立要求。
**不下降也能排除一类最小反例。** [`direct_exit_smaller_source`](../ShortReturnExit.lean#L807) 证明：固定原起点 `x`；它走到一个实际奇步和连续折半的出口 `z`，若这个前缀不低于 `x`，且 `z≡2 (mod 3)`、`x≤z`、`2z<3x+1`，则严格更小的正起点 `w=(2z−1)/3` 能两步到同一出口。这个逆分支的算术已有[更小前驱判据](../CollatzBridgeNoMeet.lean)作为背景；新增的是把它用在固定原轨道实际走过、且全程未下降的短返回前缀。

[`short_exit_meeting_mod8192_7847`](../ShortReturnExit.lean#L844) 对整个余数类给出证书：`x=7847+8192k` 的前 18 步都不低于自身；它在第 18 步与 `w=5587+5832k` 的第 2 步相遇于 `z=8381+8748k`。若假设 `x` 是最小正反例，`w<x` 已能到 1，公共后缀便排除这个反例。不必也不能把 `w` 误作原轨道的下降状态。对照例 `11→34→17→52→26→13` 的出口也在高度窗内，却因 `13≡1 (mod 3)` 没有这个两步逆分支；这不排除其他相遇方式。

**相同条件下的比较。** [`smaller_one_odd_source_iff`](../ShortReturnExit.lean#L917) 证明：只要 `z≥x`，来自任何 `0<w<x`、只走一个奇步再连续折半到 `z` 的路径，都只能折半一次；上面的同余和高度条件因而也是必要条件。逐步复算 `k=0,1,17,1024` 的相遇与不下降，验证了时钟和代数公式的一致性；所有 `k` 的范围以 Lean 为证。这个分支证书接入已有[较小源或下降的强归纳](../CollatzBridgeNoMeet.lean#L623)，仍没有保证每条剩余固定轨道都有较小源。


### 9. 按实际奇步数限制较小源搜索

**同一个界跨不同前缀成立。** 假设 `w<x≤T^p(w)`，记从较小源 `w` 出发的这 `p` 个标准步实际包含 `O` 个奇步、`E` 个偶步。每个奇步至多把正数乘 4，每个偶步除以 2；因此 `2^E·T^p(w)≤4^O·w`。由严格小源和终点高度得 `E<2O`，即 [`p<3O`](../CycleActualCounts.lean#L106)。证明不需原轨道有界，也不需按余数类重新推导。如果源前缀的奇态均至少为 `F>0`，同一论证给出 [`F^O·2^E<(3F+1)^O`](../CycleActualCounts.lean#L90)。这复用的是经典乘积估计，而不是把它作为首创。

与[既有逆时钟检查器](../InverseClockChecker.lean)的接口：在给定的目标状态 `z≥x`，要完整搜出至多 `B≥1` 个源奇步的较小来源，只需向后搜至 `3B−1` 个标准步，并按真实奇步计数筛选见证。不限定来源的开头是奇步，也不要求目标与来源的时钟同步。关键缺口仍是**存在性**：没有证明任意剩余固定起点必会下降，或有一个目标时刻和奇步预算能找到较小来源。

**区分两套办法的整类证据。** 对每个 `k≥0`，[Lean 证明](../ShortReturnExit.lean#L987)从 `x=31999+25165824k` 出发的前 38 步始终不低于 `x`，而且每个状态都不接受“一奇步接至少一次折半”的较小源。但是 `w=24327+19131876k<x` 走四步（实际两个奇步）就与第 38 步相遇。例 `k=0` 的公共值为 54737，`k=1` 为 43101458。整个余数类通过对同一参考轨道的仿射提升证明，不靠枚举无限起点。它接入已有[合流强归纳](../CollatzBridgeNoMeet.lean#L614)，不声称是第一次为这类点提供任意形式的收敛证书。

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
- [Jnext 整数化损耗与奇前缀桥](../JnextC.lean) · [每个正起点的唯一首偶分岔](../CollatzShortcut.lean)
- [全局归约与容量 checker](../JosephusCircleRecovery.lean)
- [标签块、标准时钟及仿射恒等式](../ChainReadingWords.lean) · [轨道对应](../ChainReadingCollatz.lean)

## 首个偶分岔后的永久严格分离

新增 Lean 定理 `CollatzShortcut.split_coordinate_transition_permanent_gap` 把已有的跨层坐标递推和两轨道比较合并成一条对每个正起点成立的定理。存在首偶分岔层 `k` 与奇数 `q,q'`，满足
`x+1=2^k q`、`JnextC.jiter k x+1=3^k q`，并有下一层坐标递推
`2^(k'+1) q' + 1 = 3^(k+1) q`。从该层起，对每个 `m>k`，
`(CollatzShortcut.step^[m]) x < JnextC.jiter m x`。

这里 `k` 是首个偶的 Josephus 输入：`x+1=2^k q` 与奇数 `q` 给出前 `k` 个输入全奇；端点式给出第 `k` 个输入为偶。结合 `shortcut_iterate_eq_iff`，两种迭代在 `m≤k` 时相等，在所有 `m>k` 时严格分开，因此一旦分岔便永不重合。对象、分岔位置、跨层坐标和全程比较均有 Lean 证明。

这座桥仍未给出 Collatz 轨道有界或最终到 1，也未排除非平凡周期；永久严格分离本身不决定差距会否有界。下一义务仍是从这些逐层递推推出所有起点的轨道结论，或独立排除全部非平凡周期。

可复核证明入口：[CollatzShortcut.lean](../CollatzShortcut.lean)，定理 `split_coordinate_transition_permanent_gap`；底层相等充要条件为 `shortcut_iterate_eq_iff`。

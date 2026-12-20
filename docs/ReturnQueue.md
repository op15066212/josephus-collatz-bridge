# 回流与重排队列

[文档 D00068](https://op15066212.github.io/josephus-collatz-bridge/documents.html#D00068) · [公开文档索引](https://op15066212.github.io/josephus-collatz-bridge/documents.html)

更新时间：2026-12-18。按来源版本和依赖逐项核对；这是一张队列，不等于成果发布或原创认证。

| 候选 | 来源 | 证据状态 | 处理决定 |
|---|---|---|---|
| OffsetMerge | 公开提交 fee3ef6；OffsetMerge.lean、check-offset-merge.py | 公开仓 Lean 构建与 Python 3.14.10 独立复算均退出码 0（513/2048/134 组） | 保留现有公开专题；总仓未单独登记文件，回流由公开证据台账追踪 |
| PairDrop | 公开提交 8401539；PairDrop.lean、check-pair-drop.py | 公开仓 Lean 构建与 Python 3.14.10 独立复算均退出码 0（32000 连续输入及 24 个长前缀） | 保留现有公开专题；作为首次失配主题下的有限模 32 分类，不重复建主题 |
| MultiExit | [公开源码](../MultiExit.lean#L1378) 与 [分块公式](BlockCorrection.md) | 基线 fee3ef6 已含两文件；单独核对 classify、corrected_count、zero_short、one_extra、unique_extra 的公理依赖 | 撤回“未发布”，无需重复搬运；unique_extra 仍需 LogGap14 |
| half_even_hit | 公开 CountRecovery.lean 已有同名定理；总仓 PrimitiveWindows 只是重复位置 | 公开仓 lake build 已覆盖；曾误判为待回流，复制尝试因缺少 window_crossing 失败后已撤销 | 已公开，无需回流；作为周期窗口辅助引理，不单独升榜 |
| hitOne_iff_eventually_three 等 | 总仓 WindowJosephus.lean 的后段 | 依赖总仓专用 JosephusCollatzBridge、JosephusFromCollatz；公开仓缺失 | 暂不复制；先抽取最小依赖闭包后再复编 |
| ValleyBudget 全文件 | 1959 行；导入 JnextC、CycleEndpointBound、ReachesOne 与 Mathlib.Tactic | 依赖多个公开仓缺失模块 | 不整文件搬运；先抽出核心定理和最小依赖 |
| WinnerInterval 全文件 | 573 行；导入 BlockDescent、CycleEndpointBound | 依赖较大闭包 | 不整文件搬运；作为循环问题条件性候选 |

## 失效审查规则

- 定理、假设、实现、数据、外部界或依赖版本变化时，先停用相关排名结论，再查所有引用和下游验收。
- 若反例推翻原命题，记录旧说法、最小反例、撤回提交和仍成立的子结论；禁止只改标题掩盖撤回。
- 若仅依赖闭包或环境失败，标为“受阻 / 未验证”，不误报为数学反例。
- 新定理若与既有主题同一对象、同一量词，只追加证据并复评分，不因新增文件重开号码。
- 重大突破层只在解决开放问题或证明广泛应用时考虑；阶段性探索、构造和局部形式化仍按实际层级登记。

# 第 3 章审查整改清单

[项目首页](../README.md#chapter3-review) · [第 3 章覆盖表](Chapter3Coverage.md) · [路线第 8 项](BookMap.md#step-8) · [只读审查报告](第3章_HOCBF理论库只读审查报告_763f844.pdf) · [更新规则](#update)

**已验收 3 / 16 项。** 三项 P1 已全部完成，下一项为 [P2-01](#p2-01)。第 3 章路线 7 / 7 与整改分别计数。尚未进行本章最终复审或发布。

审查基线为 [763f844](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/tree/763f844e9426d3060e5c3f3fefa32f916e725ad7)。[PR #20](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/20) 仅归档报告，合并形成 [db7fa68](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/db7fa684e5d0d761002c8352e09929f13d1590b9)。[分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/49870374654)、[合并请求](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/49870449135)及[主分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/49871805373)的 `build` 和 `release-check-tests` 均通过。以上记录只覆盖报告检查点，后续整改单独复验。

| 等级 | 已验收 | 待处理 | 范围 |
| --- | ---: | ---: | --- |
| P0 | 0 | 0 | 本轮未发现阻断项 |
| [P1](#p1) | 3 | 0 | 原书覆盖、直达通道、增广系数 |
| [P2](#p2) | 0 | 10 | 量词、执行条件、应用及复用测试 |
| [P3](#p3) | 0 | 3 | 索引、空族与引用说明 |
| **合计** | **3** | **13** | 报告第 3–4 页的 16 项发现 |

以下页码指审查报告。原书页码见[逐项覆盖表](Chapter3Coverage.md#formulas)。报告第 16–17 页的丢列和直达系数候选已转为[反例 47](Chapter3Coverage.md#ce-47)和[反例 48](Chapter3Coverage.md#ce-48)。其余候选按条目单独验收。基线内的 16 个反例和后续新增的反例均不另计整改项。

<a id="p1"></a>

## P1 · 优先整改

<a id="p1-01"></a>

### P1-01　逐式覆盖与量词差异　｜　已验收

**依据**　报告第 3、5–9、18 页。路线只统计既定任务，无法逐条查明哪些原书读法已经验证、哪些需要补充假设、哪些仍仅有示例。

**处置**　[公式](Chapter3Coverage.md#formulas)、[定义](Chapter3Coverage.md#definitions)、[定理](Chapter3Coverage.md#theorems)、[例与注记](Chapter3Coverage.md#examples)及[图示](Chapter3Coverage.md#figures)逐项登记。另列无编号目标与约束、反例 31–46 及未覆盖部分。对[式 (3.19) 与定理 3.3](Chapter3Coverage.md#quantifiers)分别记录主交集上的上确界、逐点取值、实际联合决策、单解投影与全体原解提升。

**验收**　按本地参考书 PDF 第 36–46 页核对 21 + 5 + 3 + 4 + 4 + 3 共 40 个编号对象。核对源码行、[定理索引](TheoremIndex.md)双向链接和原书范围。按[入库标准](TheoremAdmission.md#criteria)同步维护规则，复验 `lake test` 与路线一致性。本项只更新文档。对下列问题的说明不构成其数学验收。

**2026 年 12 月 17 日 · 本地复验**　以 `db7fa68` 为比较基线。已核对 40 个编号对象与书页、63 条索引双向引用、16 个反例及 16 个整改编号。构建、全库测试和路线检查通过。公理审查覆盖 158 个模块、3,343 个声明（含自动生成项）。309 条公开定理与引理的编号、总入口可见性和历史检查通过。

<a id="p1-02"></a>

### P1-02　指定直达通道的保留　｜　已验收

**依据**　报告第 16 页。[定义 3.5](Chapter3Coverage.md#def-3-5) 的重构条件允许某个方向的系数恒为零，输入合法性和整行非零不能排除丢列。

**处置**　保留通用接口。新增[固定扩展的保留条件](../ILeanSafeAutonomyCBF/HOCBF/DirectChannels.lean#L33)和[存在量词加强版](../ILeanSafeAutonomyCBF/HOCBF/DirectChannels.lean#L120)。[IHOCBF-015 至 IHOCBF-021](Chapter3Coverage.md#direct-channels)区分物理重构、逐列阶数、实际递推行和允许域内的变化。末级非零须逐列核实，低阶消失从同一证书推出。加强版可沿用原见证得到通用版。

**验收**　[反例 47](Assumptions.md#dropped-direct-channel)按原模型验证阶数 $(2,2,1)$、[末级行 $(1,0,1)$](../Tests/Counterexamples/DirectChannels.lean#L35)和[主行取零的联合决策](../Tests/Counterexamples/DirectChannels.lean#L67)。二维决策空间上，[丢列扩展](../Tests/Counterexamples/DirectChannels.lean#L55)和[标准嵌入](../Examples/DirectChannels.lean#L194)可同时存在。另在[一维决策空间](../Tests/DirectChannels.lean#L18)排除所有加强版见证，证明反向一般不成立。对[受限输入域](../Tests/DirectChannels.lean#L98)验证保留两列仍可能无法沿第二列移动。上述结论均不依赖印刷系数相等。

**2026 年 12 月 17 日 · 本地复验**　以 `v0.2.0` 和 `db7fa68` 分别复核编号历史。主库构建、全库测试与公理审查通过，覆盖 162 个模块、3,426 个声明（含自动生成项）。316 条公开定理与引理通过索引、总入口和历史检查。使用 `LEAN_NUM_THREADS=2` 依次重放主库 69 个模块（含总入口）、示例 24 个、测试 69 个，全部通过 Lean 内核检查，重放清单与源码逐项一致。独立下游水箱工程构建及重放通过，[通道调用示例](LibraryUsage.md#direct-channels)在本地和下游均通过严格编译。路线一致性检查通过。复核 40 个原书编号对象、70 组索引双向引用、17 个本章反例及全部 16 个整改编号。

<a id="p1-03"></a>

### P1-03　直达系数与印刷式的关系　｜　已验收

**依据**　报告第 15、17 页。[仿射分解](TheoremIndex.md#ihocbf-006)给出完整递推值对新决策的仿射性。由此无法直接读出原漂移公式中的直达系数。

**处置**　[IHOCBF-022 至 IHOCBF-030](Chapter3Coverage.md#direct-coefficient)覆盖二阶、标量辅助状态的情形。固定辅助决策，实际值与保留零直达输入截距、仅替换直达系数的比较值之差为 $sL_{g_n}L_{g_s}b$。检查[逐方向及区间相等条件](LibraryUsage.md#direct-coefficient)，并区分余项能否依赖直达决策。对非空受限域，独立余项存在当且仅当修正项在域内恒定。对全空间则须处处为零。一般阶继续使用实际增广递推。

**验收**　[常系数正例](../Tests/DirectCoefficient.lean#L67)给出相同的联合判定。[反例 48](Assumptions.md#direct-coefficient)从[状态相关模型](../Examples/ShortChannel.lean#L40)推导二阶主链，验证[同一允许决策](../Tests/Counterexamples/DirectCoefficient.lean#L75)在两种算法下分别得到 $1/4$ 和 $-1/8$。两行在该状态的[上确界均为正无穷](../Tests/Counterexamples/DirectCoefficient.lean#L110)。结论限于直达系数和余项的具体读法，不否定使用完整递推的条件安全定理。

**2026 年 12 月 17 日 · 三项 P1 本地复验**　主库构建及全库测试通过。以 `v0.2.0` 和 `db7fa68` 分别核对定理历史。公理审查覆盖 166 个模块、3,516 个声明（含自动生成项），325 条公开定理与引理通过索引、总入口及历史检查。主库 70 个模块（含总入口）、示例 25 个、测试 71 个全部通过内核重放，清单与源码一致。独立下游水箱工程构建与重放通过。[区间判据调用示例](LibraryUsage.md#direct-coefficient)在主项目和下游通过严格编译。路线检查与 13 项发布检查测试通过。核对 40 个原书编号对象、79 组定理索引双向引用、18 个本章反例及全部 16 个整改编号。

<a id="p2"></a>

## P2 · 可用条件与验证

| 编号 | 状态 | 报告页 | 验收目标 |
| --- | --- | --- | --- |
| <a id="p2-01"></a>P2-01 | 待处理 | 13 | 分开已有半轴解、有限段保持和解延拓。核对同一初值下的存在条件和有限逃逸负例。 |
| <a id="p2-02"></a>P2-02 | 待处理 | 12 | 保留[反例 37](Chapter3Coverage.md#ce-37) 的原量词，验证所有合格起点解全程通过印刷行的更强对照。 |
| <a id="p2-03"></a>P2-03 | 待处理 | 19 | 区分物理坐标与全部辅助状态有界，增加高阶初值正例及内部状态无界对照。 |
| <a id="p2-04"></a>P2-04 | 待处理 | 13、24 | 增补正阶输出提取及带时间覆盖的执行投影，测试零阶、切换点和有限累积时刻。 |
| <a id="p2-05"></a>P2-05 | 待处理 | 23 | 对[反例 44](Chapter3Coverage.md#ce-44)补同初态、同输入盒下连续安全而采样失败的对照。 |
| <a id="p2-06"></a>P2-06 | 待处理 | 21 | 将[反例 45](Chapter3Coverage.md#ce-45)的最优决策代回实际段，分别检查硬行与物理速度。 |
| <a id="p2-07"></a>P2-07 | 待处理 | 22 | 验证指定软行和对称初始条件下的跨段转向结论，保留打破对称的正例。 |
| <a id="p2-08"></a>P2-08 | 待处理 | 14 | 为 ACC 车速正值域提供沿解条件、原参数正例和越域反例。 |
| <a id="p2-09"></a>P2-09 | 待处理 | 29 | 用具体见证调用 [IHOCBF-008](TheoremIndex.md#ihocbf-008)、[IHOCBF-014](TheoremIndex.md#ihocbf-014)、[HSD-008](TheoremIndex.md#hsd-008)。 |
| <a id="p2-10"></a>P2-10 | 待处理 | 10–11 | 证明逐层严格正初值的有限段推论，核对零层障碍和逐级选择增益的适用条件。 |

<a id="p3"></a>

## P3 · 索引与说明

| 编号 | 状态 | 报告页 | 验收目标 |
| --- | --- | --- | --- |
| <a id="p3-01"></a>P3-01 | 待处理 | 24 | 核对 HSD-007 和 HSD-010 的签名，分列直接返回值和由裕度提取的中间事实。 |
| <a id="p3-02"></a>P3-02 | 待处理 | 10 | 补空方向族的量词说明，验证空族与非空族。 |
| <a id="p3-03"></a>P3-03 | 待处理 | 9 | 在原有例与注记说明中统一跨章引用、指数 CBF 等价范围和图示参数来源。 |

<a id="update"></a>

## 更新规则

1. 依报告编号把状态从“待处理”更新为“进行中”或“已验收”。按条记录变更、见证、验证结果和仍适用的限制。失效时恢复待处理并说明原因。
2. 纯文档项核对原书和实际声明。数学项按[入库流程](TheoremAdmission.md#verify)验证，给出声明、测试及反例链接。解析候选不计入已验证成果。
3. 同步更新本页汇总、[首页](../README.md#chapter3-review)和下一项。改变覆盖范围时一并维护[原书覆盖表](Chapter3Coverage.md#update)、索引和假设。保留原始 PDF 及检查点，整改不改变全书路线计数。

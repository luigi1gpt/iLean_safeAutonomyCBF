# 第 3 章审查整改清单

[项目首页](../README.md#chapter3-review) · [第 3 章覆盖表](Chapter3Coverage.md) · [路线第 8 项](BookMap.md#step-8) · [初审报告](第3章_HOCBF理论库只读审查报告_763f844.pdf) · [最终复审报告](第3章_最终复审与版本发布条件核查_a4645ac.pdf) · [复审修订记录](#final-review) · [更新规则](#update)

**已验收 16 / 16 项。** P1 已完成 3 / 3，P2 已完成 10 / 10，P3 已完成 3 / 3。[P2-01 至 P2-04](#p2-checkpoint)、[P2-05 至 P2-07](#p2-sampling-checkpoint)、[P2-08 至 P2-10](#p2-final-checkpoint) 分别对应 `b5776f4`、`933a0b4`、`71f6b9a`。[P3-01 至 P3-03](#p3-checkpoint)合并形成 `a4645ac`。第 3 章路线 7 / 7 与整改分别计数。[最终复审](#final-review)新增的五项说明修订和两项版本准备已完成，成果随 [`v0.3.0`](Release.md#v0-3-0) 发布。

审查基线为 [763f844](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/tree/763f844e9426d3060e5c3f3fefa32f916e725ad7)。[PR #20](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/20) 仅归档报告，合并形成 [db7fa68](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/db7fa684e5d0d761002c8352e09929f13d1590b9)。[分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/49870374654)、[合并请求](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/49870449135)及[主分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/49871805373)的 `build` 和 `release-check-tests` 均通过。以上记录只覆盖报告检查点，后续整改单独复验。

| 等级 | 已验收 | 待处理 | 范围 |
| --- | ---: | ---: | --- |
| P0 | 0 | 0 | 本轮未发现阻断项 |
| [P1](#p1) | 3 | 0 | 原书覆盖、直达通道、增广系数 |
| [P2](#p2) | 10 | 0 | 量词、执行条件、应用及复用测试 |
| [P3](#p3) | 3 | 0 | 索引、空族与引用说明 |
| **合计** | **16** | **0** | 报告第 3–4 页的 16 项发现 |

以下页码指审查报告。原书页码见[逐项覆盖表](Chapter3Coverage.md#formulas)。报告第 16–17 页的丢列和直达系数候选已转为[反例 47](Chapter3Coverage.md#ce-47)和[反例 48](Chapter3Coverage.md#ce-48)。报告第 13 页的有限时间逃逸候选已转为[反例 49](Chapter3Coverage.md#ce-49)。第 12 页的全称条件候选已转为[反例 50](Chapter3Coverage.md#ce-50)。第 19 页的内部状态无界候选已转为[反例 51](Chapter3Coverage.md#ce-51)。第 13、24 页的零阶与有限累积候选已转为[反例 52](Chapter3Coverage.md#ce-52)、[反例 53](Chapter3Coverage.md#ce-53)。第 23 页连续安全而采样越界的候选已登记为[反例 54](Chapter3Coverage.md#ce-54)。第 21 页的保持段候选已登记为[反例 55](Chapter3Coverage.md#ce-55)。第 14 页的 ACC 越域候选已登记为[反例 56](Chapter3Coverage.md#ce-56)。第 10 页的逐点与统一选增益问题已登记为[反例 57](Chapter3Coverage.md#ce-57)。基线内的 16 个反例和后续新增的反例均不另计整改项。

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

**验收**　[常系数正例](../Tests/DirectCoefficient.lean#L67)给出相同的联合判定。[反例 48](Assumptions.md#case-48)从[状态相关模型](../Examples/ShortChannel.lean#L40)推导二阶主链，验证[同一允许决策](../Tests/Counterexamples/DirectCoefficient.lean#L75)在两种算法下分别得到 $1/4$ 和 $-1/8$。两行在该状态的[上确界均为正无穷](../Tests/Counterexamples/DirectCoefficient.lean#L110)。结论限于直达系数和余项的具体读法，不否定使用完整递推的条件安全定理。

**2026 年 12 月 17 日 · 三项 P1 本地复验**　主库构建及全库测试通过。以 `v0.2.0` 和 `db7fa68` 分别核对定理历史。公理审查覆盖 166 个模块、3,516 个声明（含自动生成项），325 条公开定理与引理通过索引、总入口及历史检查。主库 70 个模块（含总入口）、示例 25 个、测试 71 个全部通过内核重放，清单与源码一致。独立下游水箱工程构建与重放通过。[区间判据调用示例](LibraryUsage.md#direct-coefficient)在主项目和下游通过严格编译。路线检查与 13 项发布检查测试通过。核对 40 个原书编号对象、79 组定理索引双向引用、18 个本章反例及全部 16 个整改编号。

**P1 检查点**　[PR #21](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/21) 合并形成 [1d8f763](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/1d8f763fb7c92efeb53b51fb47c463738cf8beb2)。[分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50045763991)、[合并请求](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50045825319)和[主分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50047109748)验证通过。该记录截至 P1，后续整改另行验证。

<a id="p2"></a>

## P2 · 可用条件与验证

| 编号 | 状态 | 报告页 | 验收目标 |
| --- | --- | --- | --- |
| <a id="p2-01"></a>P2-01 | [已验收](#p2-01-evidence) | 13 | 分开已有半轴解、有限段保持和解延拓。核对同一初值下的存在条件和有限逃逸负例。 |
| <a id="p2-02"></a>P2-02 | [已验收](#p2-02-evidence) | 12 | 保留[反例 37](Chapter3Coverage.md#ce-37) 的原量词，验证所有合格起点解全程通过印刷行的更强对照。 |
| <a id="p2-03"></a>P2-03 | [已验收](#p2-03-evidence) | 19 | 区分物理坐标与全部辅助状态有界，增加高阶初值正例及内部状态无界对照。 |
| <a id="p2-04"></a>P2-04 | [已验收](#p2-04-evidence) | 13、24 | 增补正阶输出提取及带时间覆盖的执行投影，测试零阶、切换点和有限累积时刻。 |
| <a id="p2-05"></a>P2-05 | [已验收](#p2-05-evidence) | 23 | 对[反例 44](Chapter3Coverage.md#ce-44)补同初态、同输入盒下连续安全而采样失败的对照。 |
| <a id="p2-06"></a>P2-06 | [已验收](#p2-06-evidence) | 21 | 将[反例 45](Chapter3Coverage.md#ce-45)的最优决策代回实际段，分别检查硬行与物理速度。 |
| <a id="p2-07"></a>P2-07 | [已验收](#p2-07-evidence) | 22 | 验证指定软行和对称初始条件下的跨段转向结论，保留打破对称的正例。 |
| <a id="p2-08"></a>P2-08 | [已验收](#p2-08-evidence) | 14 | 为 ACC 车速正值域提供沿解条件、原参数正例和越域反例。 |
| <a id="p2-09"></a>P2-09 | [已验收](#p2-09-evidence) | 29 | 用具体见证调用 [IHOCBF-008](TheoremIndex.md#ihocbf-008)、[IHOCBF-014](TheoremIndex.md#ihocbf-014)、[HSD-008](TheoremIndex.md#hsd-008)。 |
| <a id="p2-10"></a>P2-10 | [已验收](#p2-10-evidence) | 10–11 | 证明逐层严格正初值的有限段推论，核对零层障碍和逐级选择增益的适用条件。 |

<a id="p2-01-evidence"></a>

### P2-01　指定初值的存在性与保留有限段的延拓　｜　已验收

**依据**　报告第 13 页。从 `1d8f763` 开始，保留原有定义和定理的量词，另行登记 [14 条公开定理与引理](Chapter3Coverage.md#continuation)。[证明与适用范围](Assumptions.md#continuation)区分有限段保持、对已有半轴解的不变性和实际存在一条全局安全解。

| 核查项 | 结论与证据 |
| --- | --- |
| 1. 定理 3.1–3.3 的量词 | [逐条核对](Chapter3Coverage.md#continuation)每个版本使用的时间域、全部初值、比较条件与实际决策。不从对已有解的全称断言提取存在性。 |
| 2. 有限段保持 | 复用 HOBF 和 HOCBF 的 `mem_on`，补齐[辅助链和增广联合交集](../ILeanSafeAutonomyCBF/HOCBF/Interval.lean#L26)的区间版本，给出[三条定理的测试](../Tests/Continuation.lean#L51)。 |
| 3. 指定初值 | [任意时刻与状态的半轴解见证](../ILeanSafeAutonomyCBF/Dynamics/Continuation.lean#L27)与该时刻的前向完备性分开定义。零时刻与原接口等价。 |
| 4. 安全解存在 | [同初值合成](TheoremIndex.md#inv-025)要求见证与安全初值的时刻、状态都相同。 |
| 5. 延拓 | [实际终点充要条件](TheoremIndex.md#dyn-016)保留整个闭区间。[统一正步长](TheoremIndex.md#dyn-017)与[完整场的 Lipschitz 充分条件](TheoremIndex.md#dyn-018)提供存在性，涵盖[时变场和单点区间](../Tests/Continuation.lean#L36)。 |
| 6. 有限时间逃逸 | [反例 49](Assumptions.md#finite-escape-49)的[反馈全局 Lipschitz](../Tests/Counterexamples/HOCBFEscape.lean#L142)，二阶末级行处处为零，指定初值的安全轨迹只到 $\pi/2$ 之前。[任意初值的严格时长界](../Tests/Counterexamples/HOCBFEscape.lean#L84)排除了其他解越过临界时刻的可能。 |
| 7. 前向完备对照 | 仅把 $r'=1+r^2$ 改为 $r'=0$，证明[任意时刻的前向完备性](../Examples/CompleteChain.lean#L33)、[同一初值的安全解和安全重启](../Tests/Continuation.lean#L16)。 |
| 8. 入库 | 同步[架构](Architecture.md#continuation)、[调用示例](LibraryUsage.md#continuation)、[定理索引](TheoremIndex.md#dyn-013)、[编号历史](TheoremHistory.tsv)和[原书清单](BookMap.md#step-8)。 |

**本地复验 · 2026 年 12 月 17 日**　主库和 `Checks` 构建通过。分别对照 `1d8f763` 与 `v0.2.0` 运行全库测试。公理审查覆盖 174 个模块、3,602 个声明（含自动生成项）。339 条公开定理与引理通过索引、总入口与编号历史检查。主库 74 个模块（含总入口）、示例 27 个、测试 73 个全部通过 Lean 内核重放，清单与源码一致。独立下游工程构建及水箱模块重放通过。两段调用示例在主项目与下游通过严格编译。路线检查与 13 项发布检查测试通过。已核对 40 个原书编号对象、93 组定理索引双向引用、19 个本章反例及全部 16 个整改编号。

**结论边界**　完整闭环的全局存在性需独立论证。这里的前向完备性要求每个指定初值至少有一条半轴解，未把所有局部解的唯一性纳入定义。印刷式的加强量词单列于 [P2-02](#p2-02-evidence)，执行投影仍见 [P2-04](#p2-04)。

<a id="p2-02-evidence"></a>

### P2-02　所有合格起点解上的印刷式约束　｜　已验收

**依据**　报告第 12 页，原书印刷第 21–22 页（PDF 第 38–39 页）。保留[反例 37](Chapter3Coverage.md#ce-37)及其全部声明，新增[反例 50](Chapter3Coverage.md#ce-50)验证更强的量词。原模型与新模型分别可查，避免把更换漂移后得到的结论归给原模型。

| 核查项 | 结论与证据 |
| --- | --- |
| 1. 核对原文 | [定义 3.3、式 (3.6)–(3.7) 和定理 3.2](Chapter3Coverage.md#book-inputs-from)分别涉及上确界、实际控制输入以及沿解各时刻的要求。 |
| 2. 原有证据 | [反例 37](../Tests/Counterexamples/HOCBF.lean#L391)已验证交集内逐点合格及一条越界解全程合格。 |
| 3. 形式化加强量词 | [`SatisfiesBookInputsFrom`](../ILeanSafeAutonomyCBF/HOCBF/ForwardInvariance.lean#L167) 固定反馈并量化所有从初始交集出发的半轴解，离开交集后继续检查。[HOCBF-038](TheoremIndex.md#hocbf-038)从全状态成立推出该条件。 |
| 4. 排除原模型 | 从 $(1,-4)$ 出发时任意正时刻均[违反印刷式](../Tests/Counterexamples/HOCBFOriginalScope.lean#L39)。另从 $(1,-3)$ 出发给出[严格初值核查](../Tests/Counterexamples/HOCBFOriginalScope.lean#L57)。 |
| 5. 验证报告候选 | 只改漂移，保留原增益、障碍、控制通道、输入盒和零反馈。[逐点下界](../Tests/Counterexamples/HOCBFAllSolutions.lean#L147)为 $3t$，故所有状态在 $t\ge0$ 均通过。 |
| 6. 正则性、完备性与越界 | [闭环全局 Lipschitz 且前向完备](../Tests/Counterexamples/HOCBFAllSolutions.lean#L28)。在报告初值 $(3,-8)$ 与严格初值 $(3,-7)$ 之间，[一族半轴解](../Tests/Counterexamples/HOCBFAllSolutions.lean#L185)均在 $\tau=\pi/(2\sqrt3)$ 违反原始障碍约束。 |
| 7. 修正版适用范围 | [HOCBF-039](TheoremIndex.md#hocbf-039)定位同一条解上的符号分歧。新模型在起点不满足 [HOCBF-033](TheoremIndex.md#hocbf-033) 的比较前提，另证[某一正时刻 $R_2<0<P_2$](../Tests/Counterexamples/HOCBFAllSolutions.lean#L224)。原有条件版继续成立。 |
| 8. 入库 | 同步[数学推导](Assumptions.md#all-solutions-50)、[架构](Architecture.md#book-inputs-from)、[调用示例](LibraryUsage.md#book-inputs-from)、[索引](TheoremIndex.md#hocbf-038)、[编号历史](TheoremHistory.tsv)和[原书清单](BookMap.md#step-8)。 |

**本地复验 · 2026 年 12 月 17 日**　主库和 `Checks` 构建通过。分别对照 `1d8f763` 和 `v0.2.0` 运行全库测试，公理审查覆盖 177 个模块、3,692 个声明（含自动生成项）。341 条公开定理与引理通过索引、总入口及历史检查。主库 74 个模块（含总入口）、示例 27 个、测试 76 个全部通过 Lean 内核重放，清单与源码一致。独立下游工程构建、水箱模块重放及两个新增调用示例的主项目和下游严格编译均通过。核对 40 个原书编号对象、95 组定理索引双向引用、20 个本章反例及 16 个整改编号。路线检查与 13 项发布检查测试通过。

**结论边界**　这里采用原书固定时间的空间 Lie 导数读法。即使把式 (3.7) 的输入要求扩至所有合格起点解，遗漏的时间混合项仍会改变安全判定。加强反例不否定按全导数递推的安全定理，也没有断言每条解都会越界。

<a id="p2-03-evidence"></a>

### P2-03　物理输入界、双侧高阶初值和内部状态有界性　｜　已验收

**依据**　报告第 19 页，原书第 3.4 节印刷第 25–27 页（PDF 第 42–44 页）。原模型与 [反例 42](Chapter3Coverage.md#ce-42) 保留。新增[反例 51](Chapter3Coverage.md#ce-51)核查式 (3.18) 后关于辅助状态有界的表述。

| 核查项 | 结论与证据 |
| --- | --- |
| 1. 原书范围 | [式 (3.15)、(3.17)–(3.20) 和定理 3.3](Chapter3Coverage.md#auxiliary-boundedness)区分物理坐标、辅助块和原系统状态。式 (3.20) 的单积分器特例不含隐藏坐标。 |
| 2. 既有接口 | [`AuxiliaryBounds.box`](../ILeanSafeAutonomyCBF/HOCBF/AuxiliaryBounds.lean#L37) 表示的物理盒只检查所列坐标。反例 42 的轨迹、初值和反馈保持不变。 |
| 3. 两类有界性 | [`CoordinatesBoundedFrom`](../ILeanSafeAutonomyCBF/HOCBF/AuxiliaryBoundedness.lean#L32) 允许各通道分别取界。[`IsStateBoundedFrom`](../ILeanSafeAutonomyCBF/Dynamics/Boundedness.lean#L25) 约束整个状态范数。 |
| 4. 物理界 | 从既有闭盒保持得到[逐坐标有界](TheoremIndex.md#ihocbf-034)。[增广解上的推论](TheoremIndex.md#ihocbf-040)使用同一实际决策，要求主链和双侧辅助链的全部初值。 |
| 5. 高阶初值正例 | [原反馈下](../Tests/AuxiliaryInitial.lean#L104)，令 $(z_0,w_0)=(1,0)$，四项初始余量均为 1。对所有 $z_0,z_0+w_0\in[0,2]$，两侧交集保持，完整状态最大范数不超过 2。 |
| 6. 内部状态无界 | [报告模型](../Tests/Counterexamples/AuxiliaryUnbounded.lean#L32)前向完备，$z\in[1,2]$，下侧和上侧末级值分别为 1 和 2，$w=t$ 无界。[完整见证](../Tests/AuxiliaryBoundedness.lean#L121)同时核对了严格高阶初值。 |
| 7. 补充条件 | [配对增益与连续重构](TheoremIndex.md#ihocbf-039)及[有界次水平集](TheoremIndex.md#dyn-022)分别给出充分条件。[反例 51 的模型专属充要条件](../Tests/AuxiliaryBoundedness.lean#L91)说明输入系数逐点非零与统一正下界的区别。[反例 42 的能量估计](../Tests/StateBoundedness.lean#L50)还说明完整状态有界不保证指定物理盒保持。 |
| 8. 入库 | 新增两个主库模块和 13 条公开定理。同步[证明与反例](Assumptions.md#auxiliary-boundedness)、[架构](Architecture.md#auxiliary-boundedness)、[调用示例](LibraryUsage.md#auxiliary-boundedness)、[索引](TheoremIndex.md#dyn-019)、[编号历史](TheoremHistory.tsv)和[原书清单](BookMap.md#step-8)。 |

**本地复验 · 2026 年 12 月 17 日**　主库及 `Checks` 构建通过。分别对照 `1d8f763` 和 `v0.2.0` 运行全库测试。公理审查覆盖 183 个模块、3,834 个声明（含自动生成项），354 条公开定理与引理通过索引、总入口和编号历史核查。独立下游工程构建及水箱重放通过，两则调用示例在主项目和下游通过严格编译。

主库 76 个模块（含总入口）、示例 27 个模块、测试 80 个模块全部通过 Lean 内核重放，清单与源码一致。另对正例、反例和有界性判据等 7 项关键结论逐项检查，仅使用 `propext`、`Classical.choice`、`Quot.sound`。已核对 40 个原书编号对象、108 组定理索引双向引用、21 个本章反例及全部 16 个整改编号。路线检查与 13 项发布检查测试通过。

**结论边界**　式 (3.17) 约束的坐标与式 (3.15) 的全部状态可能不同。新增有界性条件用于已有轨迹，均未由定义 3.5 的上确界直接取得，也不声称被控对象状态有界。

<a id="p2-04-evidence"></a>

### P2-04　正阶输出提取与带时间覆盖的增广执行投影　｜　已验收

**依据**　报告第 13、24 页，原书式 (3.3)–(3.4)、定理 3.2–3.3 与第 3.5 节。保留原书的正阶语境，以及允许任意自然数阶的交集、递推函数和原逐点投影接口。

| 核查项 | 结论与证据 |
| --- | --- |
| 1. 原书与接口 | [逐式覆盖](Chapter3Coverage.md#covered-projection)区分高阶交集保持、输出非负和拼接值来自实际段三个结论。 |
| 2. 正阶提取 | [HOCBF-041](TheoremIndex.md#hocbf-041) 至 [HOCBF-043](TheoremIndex.md#hocbf-043) 用 $0<m$ 提取第零层，分别用于单点、任意时间集与不变交集上的已有半轴解。 |
| 3. 零阶 | [HOCBF-040](TheoremIndex.md#hocbf-040) 给出空指标交集为全空间。[反例 52](Assumptions.md#zero-order-52) 实际调用采样裕度定理，形式行恒为零但输出为负。加强版输出从 3 降至 $-1$。 |
| 4. 时间覆盖 | [SD-025 至 SD-028](TheoremIndex.md#sd-025) 证明覆盖等价于逐时存在唯一活动段，也等价于所有标量读数均与段外延拓无关。 |
| 5. 执行投影 | [HSD-012](TheoremIndex.md#hsd-012) 给出活动段上的两条方程。[HSD-014](TheoremIndex.md#hsd-014) 同时返回活动段、输出安全和原输入合法性。 |
| 6. 切换点 | [HSD-013](TheoremIndex.md#hsd-013) 证明切换时的状态与决策取值。[正例](../Tests/HeldProjection.lean#L45)在 $t=1$ 使用新决策 $(0,0)$ 与衔接状态，原输入为 $(0,1/2)$。 |
| 7. 有限累积 | [反例 53](Assumptions.md#accumulation-53) 的时钟 $1-2^{-n}$ 精确覆盖 $[0,1)$。相同真实段能在 $t=1$ 给出相反拼接读数。[固定正周期](../Tests/Counterexamples/AccumulatingSchedule.lean#L131)覆盖全半轴。 |
| 8. 入库 | 3 个专题模块，11 条公开定理。[架构](Architecture.md#covered-projection)、[调用示例](LibraryUsage.md#covered-projection)、[编号历史](TheoremHistory.tsv)及[路线](BookMap.md#step-8)已更新，联合复核见下。 |

**结论边界**　反例 52 的零阶参数不满足正阶证书。反例 53 未否定实际保持段上的安全性。已有 `project_safe` 由联合交集成员关系给出点态结论，新增 `project_safe_on` 将时钟覆盖和活动段归属明确列入执行投影。

<a id="p2-checkpoint"></a>

### P2-01 至 P2-04 联合验收

相对 [P1 检查点 `1d8f763`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/1d8f763fb7c92efeb53b51fb47c463738cf8beb2)新增 9 个专题模块、40 条公开定理与引理、2 个示例模块、12 个测试模块，登记反例 49–53。保留 `v0.2.0` 稳定基线、此前的 325 条公开声明和原始审查报告。

| 条目 | 已核对的边界 | 验证证据 |
| --- | --- | --- |
| [P2-01](#p2-01-evidence) | 有限段保持与指定初值的半轴解存在性分开检查 | [反例 49](Assumptions.md#finite-escape-49)与[延拓接口](LibraryUsage.md#continuation) |
| [P2-02](#p2-02-evidence) | 即使对所有合格起点解都满足印刷行，仍须核验递推行 | [反例 50](Assumptions.md#all-solutions-50)与[全称条件](LibraryUsage.md#book-inputs-from) |
| [P2-03](#p2-03-evidence) | 保持物理盒与完整辅助状态有界相互独立 | [初值对照](Assumptions.md#auxiliary-boundedness)、[反例 51](Assumptions.md#unbounded-51) |
| [P2-04](#p2-04-evidence) | 交集需包含第零层，目标时刻需落在实际执行段 | [反例 52](Assumptions.md#zero-order-52)、[反例 53](Assumptions.md#accumulation-53)与[周期切换正例](../Tests/HeldProjection.lean#L56) |

**本地联合验证 · 2026 年 12 月 17 日**　主库与 `Checks` 构建通过。分别对照 `1d8f763` 和 `v0.2.0` 运行全库测试。公理审查覆盖 189 个模块、3,941 个声明（含自动生成项），365 条公开定理及引理通过索引、总入口和编号历史核查。独立下游工程构建和水箱模块重放通过。四项整改的 8 个调用示例均在本项目与下游严格编译通过。路线检查及 13 项发布检查测试通过。

**内核与文档复核**　主库 79 个模块（含总入口）、示例 27 个、测试 83 个全部通过 Lean 内核重放，清单与源码逐项一致。对反例 49–53、加强版、切换与覆盖测试以及本项 11 条新定理共 20 条声明单独检查公理，只涉及 `propext`、`Classical.choice`、`Quot.sound`。核对 40 个原书编号对象、119 组双向索引引用、23 个本章反例、16 个整改编号及全部 78 个专题模块的直接依赖。未变更稳定版本、CI 工作流和原始审查报告。

**P2-01 至 P2-04 检查点**　[PR #22](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/22) 合并形成 [b5776f4](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/b5776f4706ca9c82f4c1718a9b2ae2f87730080c)。[分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50072947630)、[合并请求](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50073036385)及[主分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50074835039)的 `build` 与 `release-check-tests` 均通过。该记录只覆盖前四项 P2。

<a id="p2-05-evidence"></a>

### P2-05　同一最优控制律连续执行安全、采样保持越界　｜　已验收

**依据**　报告第 23 页，以 `b5776f4` 为基线。保留 [反例 44](Chapter3Coverage.md#ce-44) 的初态和全部证明，将新初态上的成对执行独立登记为 [反例 54](Chapter3Coverage.md#ce-54)。

| 核查项 | 结论与证据 |
| --- | --- |
| 1. 模型与接口 | 复用[原双积分器、输入盒、增益及 QP](../Tests/Counterexamples/HeldHOCBF.lean#L35)，两级增益均为 80，采样周期 $1/10$ 秒。 |
| 2. 旧初态的限制 | 由加速度上界两次比较，证明[任意合法经典解](../Tests/Counterexamples/HeldBraking.lean#L60)从原初态出发均满足 $q(1/20)\le-1/6400$，最大允许输入恰好取等。 |
| 3. 共同起点 | [两条执行](../Tests/Counterexamples/HeldComparison.lean#L57)均从 $(7/12800,-1/40)$ 出发，$\psi_1(0)=3/160$，起始命令均为 $1/2$。 |
| 4. 连续闭环 | [同一反馈律下的唯一解](../Tests/Counterexamples/HeldComparisonLaw.lean#L56)保持两层严格正和末级等式。[唯一输入峰值](../Tests/Counterexamples/HeldComparisonFlow.lean#L53)在 $t=1/120$ 处取得，等于 $\frac32e^{-2/3}<1$。 |
| 5. 逐时唯一最优 | [OPT-014](TheoremIndex.md#opt-014)、[OPT-015](TheoremIndex.md#opt-015) 给出投影最优性与正罚权唯一性。[连续最优性](../Tests/Counterexamples/HeldComparison.lean#L51)涵盖整个半轴。 |
| 6. 采样执行 | [同一控制律](../Tests/Counterexamples/HeldComparison.lean#L75)在[所有采样点](../Tests/Counterexamples/HeldComparison.lean#L78)给出唯一最优决策。两层均严格为正，但首段 $1/80$ 秒时 [QP 已不可行](../Tests/Counterexamples/HeldComparison.lean#L84)，$1/20$ 秒时位置降至 $-1/12800$。 |
| 7. 越界范围 | [精确越界区间](../Tests/Counterexamples/HeldComparisonSampled.lean#L126)为 $((4-\sqrt{2})/80,(4+\sqrt{2})/80)$，端点取零。[整域证书不成立](../Tests/Counterexamples/HeldBraking.lean#L120)。 |
| 8. 入库 | [反例 54 汇总命题](../Tests/Counterexamples/HeldComparison.lean#L96)对应[推导](Assumptions.md#held-comparison-54)、[覆盖表](Chapter3Coverage.md#held-comparison-54)、[架构](Architecture.md#scalar-projection)及[调用示例](LibraryUsage.md#scalar-projection)。主库增加 1 个模块和 2 条公开定理，新增 6 个测试模块。 |

**结论边界**　给定共同初态后，比较连续求值和采样保持的结果。此例不满足沿保持段的末级非负条件，也未证明其他周期或其他初态下的越界性质。

**本地复验 · 2026 年 12 月 17 日**　主库与 `Checks` 构建通过。分别以 `b5776f4` 与 `v0.2.0` 核对历史并运行全库测试。公理审查覆盖 196 个模块、4,095 个声明（含自动生成项）。367 条公开定理与引理通过索引、总入口与编号历史核查。单独检查新旧反例、投影定理与关键推论等 20 项声明，只涉及 `propext`、`Classical.choice`、`Quot.sound`。独立下游构建和水箱模块重放通过，两个新调用示例在主项目与下游均通过严格编译。路线检查与 13 项发布检查测试通过。

**内核与文档复核**　主库 80 个模块（含总入口）、示例 27 个、测试 89 个全部通过 Lean 内核重放，模块清单与源码一致。核对 40 个原书编号对象、121 组双向索引引用、24 个本章反例、全部 16 个整改编号及主库 79 个专题模块的直接依赖。原反例 44 的源码与 `b5776f4` 一致。P2-05 的本地验收与后续 GitHub 检查点分别记录。

<a id="p2-06-evidence"></a>

### P2-06　精确段能量最优决策与实际保持段硬约束　｜　已验收

**依据**　报告第 21 页。沿用 `b5776f4` 的[反例 45](Chapter3Coverage.md#ce-45)试验一及机器人模型，在保留 P2-05 成果的工作区独立登记[反例 55](Chapter3Coverage.md#ce-55)。

| 步骤 | 验收证据 |
| --- | --- |
| 1. 固定问题 | 复用[初始 QP 与中性软行](../Tests/Counterexamples/RobotObjective.lean#L23)、[三种目标对照](../Tests/Counterexamples/RobotObjective.lean#L62)，初始推力为 $1$ N，保持 $0.1$ 秒。 |
| 2. 核对最优决策 | 复用[原最优性证明](../Tests/Counterexamples/RobotObjective.lean#L51)并证[唯一性](../Tests/Counterexamples/RobotEffort.lean#L25)。初始最优 $(w,\nu,\delta)=(0,-2,0)$，沿解[运行能量](../Tests/Counterexamples/RobotEffort.lean#L32)为 $61/750$。 |
| 3. 验证动力学 | [解析轨迹与初态](../Tests/Counterexamples/RobotEffortFlow.lean#L23)、[增广方程](../Tests/Counterexamples/RobotEffortFlow.lean#L45)、[物理方程](../Tests/Counterexamples/RobotEffortFlow.lean#L54)及[积分恒等式](../Tests/Counterexamples/RobotEffortFlow.lean#L62)对任意实数常值变化率成立。 |
| 4. 验证物理界 | 由轨迹直接得到[速度、推力、角速度和一阶速度界](../Tests/Counterexamples/RobotEffortRows.lean#L57)。原最优决策使 $v=(t-t^2)/1650$ 在 $(0,0.1]$ 上[严格为正](../Tests/Counterexamples/RobotEffort.lean#L37)。 |
| 5. 逐项核对硬行 | [障碍链](../Tests/Counterexamples/RobotEffortRows.lean#L75)、[其余硬行](../Tests/Counterexamples/RobotEffortRows.lean#L90)和[硬输入集化简](../Tests/Counterexamples/RobotEffortFeasibility.lean#L22)共同定位失效行。 |
| 6. 验证反例 | [速度下界行](../Tests/Counterexamples/RobotEffort.lean#L44)仅在起点通过。[任意松弛量](../Tests/Counterexamples/RobotEffort.lean#L59)都不能修复旧决策，但原轨迹同一状态的[零变化率决策](../Tests/Counterexamples/RobotEffort.lean#L71)可行。 |
| 7. 给出补充条件 | 分别验证[速度下界](../Tests/Counterexamples/RobotEffortInterval.lean#L30)和[推力辅助上界](../Tests/Counterexamples/RobotEffortInterval.lean#L46)。[全段充要条件](../Tests/Counterexamples/RobotEffortFeasibility.lean#L72)为 $\nu\in[-420/241,49490/11]$。验证[上界对照](../Tests/Counterexamples/RobotEffortFeasibility.lean#L87)、[零变化率对照](../Tests/Counterexamples/RobotEffort.lean#L80)与[受限最优点](../Tests/Counterexamples/RobotEffortFeasibility.lean#L96)。 |
| 8. 登记与复验 | [独立汇总命题](../Tests/Counterexamples/RobotEffort.lean#L90)对应[推导](Assumptions.md#robot-effort-55)、[覆盖表](Chapter3Coverage.md#robot-effort-55)、[模块说明](Architecture.md#robot-effort-55)及[调用示例](LibraryUsage.md#robot-effort-55)。仅增加 5 个测试模块，未改变原反例 45、主库公开接口及编号历史。 |

**结论边界**　精确计算保持段运行能量并在起点取优，不能推出所选决策满足整段硬约束。区间及其左端点的最优性限于本例初态、增益、周期和直行常值决策。物理安全和段内 QP 可行性由不同证据支持，未处理多段控制或含终端罚项的最优性。

**本地复验 · 2026 年 12 月 17 日**　主库与 `Checks` 构建通过。分别以 `b5776f4` 和 `v0.2.0` 运行全库测试。公理审查覆盖 201 个模块、4,201 个声明（含自动生成项），367 条公开定理与引理通过索引、总入口及历史检查。单独复核反例 45 的 5 项声明与反例 55 的 30 条具名定理，均只涉及 `propext`、`Classical.choice`、`Quot.sound`。独立下游水箱工程构建与重放、仓库内调用片段的严格编译、路线检查及 13 项发布检查测试均通过。

**内核与文档复核**　首次按默认并发重放时，主库检查因无法打开一个 Mathlib 编译文件中断。按照[本地验证说明](../README.md#本地验证)将 `LEAN_NUM_THREADS` 设为 2 后，主库 80 个模块（含总入口）、示例 27 个、测试 94 个全部通过重放。源码、编译产物、重放清单一一对应。已核对原书 40 个编号对象、121 组双向索引引用、第 3 章反例 31–55、全部 16 个整改编号及主库依赖。当时只做本地验证，后续与 P2-05、P2-07 [联合验收](#p2-sampling-checkpoint)。

<a id="p2-07-evidence"></a>

### P2-07　机器人跨段对称性、目标不可达性与转向正例　｜　已验收

**依据**　报告第 22 页和原书第 3.5 节，印刷第 28–29 页，PDF 第 45–46 页。沿用 `b5776f4` 上的两套机器人 QP、零转向判据与时钟覆盖接口。保留 [P2-05](#p2-05-evidence)、[P2-06](#p2-06-evidence) 全部成果。

| 步骤 | 验收证据 |
| --- | --- |
| 1. 复核模型 | 沿用[原书数值与读图约定](Assumptions.md#hocbf-qp)。复核[静止边界点](../Tests/Robot.lean#L39)的整行退化和[切向运动](../Examples/RobotQP.lean#L136)的转向差异。障碍行中没有转向项本身不足以决定最优转向。 |
| 2. 形式化条件 | [对称状态](../Examples/RobotSymmetry.lean#L24)要求 $Y=\theta=\phi=0$。[逐次取优](../Examples/RobotSampled.lean#L29)检查每次实际决策、软行和代价，允许随时间变化。 |
| 3. 逐点零转向 | [普通模型](../Examples/RobotSymmetry.lean#L31)和[增广模型](../Examples/RobotSymmetry.lean#L37)都取 $w_n=0$。在对称轴上即使 $v\ne0$ 也有 $K=0$。 |
| 4. 单段保持 | 用真实动力学逐次证明角速度、航向角和横向偏移为零。[保持力](../Examples/RobotSymmetry.lean#L78)与[保持力变化率](../Examples/RobotSymmetry.lean#L86)都覆盖两端点。 |
| 5. 跨段归纳 | 按[共享端点](../Examples/RobotSampled.lean#L65)传递对称性。[普通](../Examples/RobotSampled.lean#L106)及[增广](../Examples/RobotSampled.lean#L115)执行在全部编号段保持对称。在[覆盖时间](../Examples/RobotSampled.lean#L50)上读取拼接信号。 |
| 6. 连续安全下的目标不可达性 | [连续前缀和介值性](../Examples/RobotReachability.lean#L28)排除穿过障碍物。[普通](../Examples/RobotSampled.lean#L125)和[增广](../Examples/RobotSampled.lean#L135)轨迹均有 $x\le35$ 且距目标至少 30 米。[左侧边界](../Examples/RobotReachability.lean#L68)给出几何等号。 |
| 7. 正例与边界 | 两套模型的[中性软行半轴执行](../Tests/RobotSampled.lean#L58)满足全部前提。改为 $w+\delta\ge0.2$ 后[初始最优角加速度为 $0.1$](../Tests/RobotTurn.lean#L52)。首段[原地旋转、物理合规](../Tests/RobotTurn.lean#L94)，且[沿段仍逐点最优](../Tests/RobotTurn.lean#L106)。另用[反例 55 的运动段](../Tests/RobotSampled.lean#L70)验证运动时的对称性。 |
| 8. 登记与复验 | [证明与假设](Assumptions.md#robot-symmetry)、[原书覆盖表](Chapter3Coverage.md#robot-symmetry)、[模块职责](Architecture.md#robot-symmetry)、[调用示例](LibraryUsage.md#robot-symmetry)已同步。新增 3 个示例模块和 2 个测试模块，项目主库接口与编号不变。 |

**范围**　全段净距非负是目标不可达定理的独立前提。覆盖条件限定可以读取轨迹的时刻。结论不包含无条件停车、绕行或成功到达，未把项目选择的软行当作书中仿真控制器。

<a id="p2-sampling-checkpoint"></a>

### P2-05 至 P2-07 联合验收

相对 [b5776f4](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/b5776f4706ca9c82f4c1718a9b2ae2f87730080c)，新增 1 个主库专题模块、2 条公开定理、3 个示例模块和 13 个测试模块。保留全部 365 条既有公开定理及引理、反例 44 和 45 的源码与 `v0.2.0` 稳定版本。版本号、工具链、CI 工作流及原始审查报告均未改动。

| 条目 | 关键区别 | 交叉验证 |
| --- | --- | --- |
| [P2-05](#p2-05-evidence) | 同一反馈的连续求值与零阶保持 | [反例 54](Chapter3Coverage.md#ce-54)连续安全，采样点均取优且安全，段内越界。 |
| [P2-06](#p2-06-evidence) | 保持决策失效与物理越界 | [反例 55](Chapter3Coverage.md#ce-55)物理速度合规，但初始最优决策在每个正时刻违反速度下界行。 |
| [P2-07](#p2-07-evidence) | 对称性、避障与可达性 | [运动对照](../Tests/RobotSampled.lean#L70)与[转向正例](../Tests/RobotSampled.lean#L83)分别验证对称性与非零转向，避免把直行等同于静止，或把旋转等同于绕行。 |

**2026 年 12 月 18 日 · 本地联合验收**　主库与 `Checks` 构建通过。分别对照 `b5776f4`、`v0.2.0` 运行全库测试，公理审查通过 206 个模块、4,296 个声明（含自动生成项），367 条公开定理与引理通过索引、总入口及编号历史核查。对新增模块及原有反例 44、45 中的 142 条具名定理单独检查公理，仅涉及 `propext`、`Classical.choice`、`Quot.sound`。独立下游构建、水箱重放和 13 项发布检查测试通过。

**内核与文档复核**　主库 80 个模块（含总入口）、示例 30 个模块、测试 96 个模块全部通过内核重放。已逐项比对源码、编译产物和重放清单。三项整改的调用片段均在仓库内通过严格编译，主库投影示例同时通过独立下游编译。路线检查通过，已核对 40 个原书编号对象、121 组双向索引引用、第 3 章反例 31–55、全部 16 项整改和 79 个主库专题模块的直接依赖。

**GitHub 检查点**　[PR #23](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/23) 合入 P2-05 至 P2-07，形成 [`933a0b4`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/933a0b485ef345a056e8b1532631cb5cdca88956)。[分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50099016074)、[合并请求](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50099112061)和[主分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50100746089)的 `build` 与 `release-check-tests` 均通过。这些运行只覆盖截至 P2-07 的提交。

<a id="p2-08-evidence"></a>

### P2-08　ACC 的严格正速度、联合可行性与越域反例　｜　已验收

**依据**　以 `933a0b4` 为基线，复核审查报告第 14 页。保留原有动力学、车距安全定理和反例 39、40。在案例层新增 2 个示例模块和 2 个测试模块，主库的公开接口及编号历史保持不变。

| 步骤 | 验收证据 |
| --- | --- |
| 1. 原书范围 | [例 2.1 的式 (2.8)](Chapter2Coverage.md#formulas)要求 $v>0,v_p>0$。例 3.1、例 3.2 和第 3.3 节给出[车距与输入条件](Chapter3Coverage.md#acc-inputs)。印刷第 9、19、22–23 页，对应 PDF 第 26、36、39–40 页。 |
| 2. 正速度域 | [开集](../Examples/ACCSpeed.lean#L24)单独约束自车速度。沿式 (2.8) 的[实际解](../Examples/ACCSpeed.lean#L29)有 $\dot v=u$。前车速度为正且恒定。 |
| 3. 充分条件 | $\kappa>0$、$v(a)>0$ 且实际输入在 $[a,t]$ 满足 $u\ge-\kappa v$ 时，[速度下界](../Examples/ACCSpeed.lean#L37)为 $e^{-\kappa(t-a)}v(a)>0$。另证[有限段](../Examples/ACCSpeed.lean#L51)、[半轴](../Examples/ACCSpeed.lean#L61)和[前向不变性](../Examples/ACCSpeed.lean#L72)。 |
| 4. 联合可行性 | 充要条件为 $\max(\ell,-\kappa v)\le\min(h,B)$。已分别验证[线性](../Examples/ACCSpeedFeasibility.lean#L39)、[二次](../Examples/ACCSpeedFeasibility.lean#L49)与[同时施加两种车距行](../Examples/ACCSpeedFeasibility.lean#L62)，并接入[第 2 章的联合可行性](../Examples/ACCSpeedFeasibility.lean#L29)。 |
| 5. 原参数正例 | 从 $(20,100)$ 出发，沿用项目反馈 $u=(13.89-v)/2$。取 $\kappa=1/2$，[同一输入满足所有行](../Tests/ACCSpeed.lean#L44)，[指数下界](../Tests/ACCSpeed.lean#L51)给出 $v(t)\ge20e^{-t/2}$，同时[保持车距](../Tests/ACCSpeed.lean#L59)。 |
| 6. 最大制动 | [显式解](../Tests/Counterexamples/ACCSpeed.lean#L38)满足 $u=-3.924$、$v=20-3.924t$、$z=100-6.11t+1.962t^2$。[首次停车](../Tests/Counterexamples/ACCSpeed.lean#L107)恰在 $5000/981$ 秒。延拓解满足 $v(6)=-3.544$。 |
| 7. 独立反例 | [反例 56](Chapter3Coverage.md#ce-56)给出 $b>85$、输入合规和[两种增益的全部车距条件](../Tests/Counterexamples/ACCSpeed.lean#L134)。对每个 $\kappa>0$，[停车前](../Tests/ACCSpeed.lean#L81)就有最大制动违反速度行而零加速度可行的时刻。 |
| 8. 入库与回归 | 已更新[假设与证明](Assumptions.md#acc-speed)、[反例说明](Assumptions.md#acc-speed-56)、[覆盖表](Chapter3Coverage.md#acc-speed)、[模块说明](Architecture.md#acc-speed)、[定理索引](TheoremIndex.md#acc-speed)与[调用示例](LibraryUsage.md#acc-speed)。 |

**适用范围**　速度行是沿解严格正性的充分条件。区间非空与加入速度行后的当前联合可行性等价，不能替代高阶初值、未来可行性或解存在性的证明。反例 56 在首次停车时已经越出原书的开域，之后的负速只表示环境方程的延拓。原车距结论仍然成立。

**2026 年 12 月 18 日 · 本地复验**　主库构建与 `Checks` 严格构建通过。分别对照 `933a0b4` 和 `v0.2.0` 验证，公理审查覆盖 210 个模块、4,380 个声明（含自动生成项），367 条公开定理与引理均通过索引、总入口及历史核对。另查 41 条新增具名定理及原有 ACC 轨迹和反例模块的 16 条具名定理，公理依赖仅为 `propext`、`Classical.choice` 和 `Quot.sound`。独立下游构建及水箱重放、13 项发布检查测试和新增调用片段的严格编译均通过。

**内核与文档复核**　主库 80 个模块（含总入口）、示例 32 个模块和测试 98 个模块均通过内核重放，清单与源码、编译产物逐一对应。路线检查通过，已核对原书 40 个编号对象、121 组双向索引引用、第 3 章反例 31–56、16 个整改编号和主库直接依赖。此处记录 P2-08 单项验收时的工作区。三项汇总见[联合验收](#p2-final-checkpoint)。

<a id="p2-09-evidence"></a>

### P2-09　三条定理的具体调用与独立下游复用　｜　已验收

**依据**　审查报告第 29 页。沿用 `933a0b4` 基线，保留 P2-08 的四个 Lean 文件及反例 56。原库中的三条定理均已有证明。本次验收逐条构造满足前提的系统，在库内和独立下游分别调用并检验结论。详见[六处调用对照](Chapter3Coverage.md#integral-witnesses)及[数学说明](Assumptions.md#integral-witnesses)。

| 步骤 | 验收证据 |
| --- | --- |
| 1. 核对已有覆盖 | [IHOCBF-008](TheoremIndex.md#ihocbf-008) 使用的是式 (3.19) 的状态依赖联合域。[IHOCBF-014](TheoremIndex.md#ihocbf-014) 要求覆盖指定反馈的全部安全起点解。[P2-04](#p2-04-evidence) 已间接使用 [HSD-008](TheoremIndex.md#hsd-008)，本次补充直接调用。 |
| 2. 构造紧域与证书 | 取 $\dot q=p^2+z-q,\ \dot p=n,\ \dot z=\nu$。[当前决策域](../Examples/CompactIntegral.lean#L132)为 $[-1,1]\times[-z,1-z]$。用 $(0,-z)$ 证明[固定证书](../Examples/CompactIntegral.lean#L152)，适用于整个主交集。 |
| 3. 联合最大值 | [调用 IHOCBF-008](../Examples/CompactIntegral.lean#L163)，对同一最大决策检查主行及两条辅助行。在 $(q,p,z)=(0,1,1/2)$ 取得[唯一最大点与行值](../Tests/CompactIntegral.lean#L45) $(1,1/2)$ 和 $4$。另测[不属于辅助初值域的主交集点](../Tests/CompactIntegral.lean#L57)。 |
| 4. 构造兼容提升 | 对任意 $c\in[0,1]$，固定原控制 $(0,c)$。每条原解取 $z=c$ 和决策 $(0,0)$，验证[输入重构](../Examples/CompactIntegral.lean#L178)、[增广方程](../Examples/CompactIntegral.lean#L183)、[联合初值](../Examples/CompactIntegral.lean#L194)和[全程输入条件](../Examples/CompactIntegral.lean#L209)。 |
| 5. 原系统安全 | [调用 IHOCBF-014](../Examples/CompactIntegral.lean#L217)得到前向不变性及原输入合法性。另给[任意安全初值的全局安全解](../Tests/CompactIntegral.lean#L94)，对照[反例 43](Chapter3Coverage.md#ce-43)中不具备兼容提升的初值。 |
| 6. 保持段投影 | [调用 HSD-008](../Tests/HeldEquations.lean#L28)取得两条投影方程。首段物理输入为 $(-1/2,t/2)$，下一段为 $(0,1/2)$。$t=1$ 时辅助状态的[左右导数](../Tests/HeldEquations.lean#L61)分别是 $1/2$ 与 $0$。 |
| 7. 独立下游复用 | [标量模型](../integration/Downstream/IntegralDemo/Model.lean#L27)取 $\dot x=z,\ \dot z=\nu$，重新证明[最大点](../integration/Downstream/IntegralDemo/Model.lean#L228)、[逐解提升](../integration/Downstream/IntegralDemo/Model.lean#L267)和[半开段动力学](../integration/Downstream/IntegralDemo/Held.lean#L72)。[下游默认构建](../integration/Downstream/lakefile.toml)及 [CI 重放](../.github/workflows/lean_action_ci.yml)均已纳入 `IntegralDemo`，保留 `Tank`。 |
| 8. 验证与登记 | [模块职责](Architecture.md#integral-witnesses)、[下游用法](LibraryUsage.md#integral-demo)、[定理索引](TheoremIndex.md#integral-witnesses)与[入库流程](TheoremAdmission.md#verify)同步。新增 1 个示例、2 个测试和 2 个下游模块，共 51 条具名定理。主库接口和编号历史不变，反例仍为 56 个。 |

**2026 年 12 月 18 日 · 本地复验**　主库和 `Checks` 构建通过。分别对照 `933a0b4` 与 `v0.2.0`，公理审查覆盖 213 个模块、4,468 个声明（含自动生成项）。367 条公开定理及引理均通过索引、总入口和历史检查。主库 80 个模块（含入口）、示例 33 个、测试 100 个逐一通过内核重放。独立下游另行严格构建并重放 `Tank` 与 `IntegralDemo` 的两个模块。

**调用与边界**　直接检查六个证明项的常量依赖，库内和下游各命中三条指定定理，独立下游没有导入上游示例或测试。另查新增的 51 条及关联旧例的 10 条具名定理，公理依赖仅为 `propext`、`Classical.choice` 和 `Quot.sound`。新增下游片段、原积分控制片段及 P2-08 调用示例通过严格编译，路线和 13 项发布检查测试通过。独立下游验证采用本地路径依赖。P2-09 单项验收未执行远端标签安装或 GitHub Actions。三项汇总见[联合验收](#p2-final-checkpoint)。

<a id="p2-10-evidence"></a>

### P2-10　指定初值的增益选择与严格交集保持　｜　已验收

**2026 年 12 月 18 日**　对照审查报告第 10–11 页，在 `933a0b4` 及 P2-08、P2-09 的本地成果上增加 [InitialGains](../ILeanSafeAutonomyCBF/HOCBF/InitialGains.lean) 和 [Strict](../ILeanSafeAutonomyCBF/HOCBF/Strict.lean)。记 $y_i(s)=\psi_i(s,x(s))$，用原书下标 $\alpha_{i+1}$，对应 Lean 的 `α i`。

| 步骤 | 条件、结论与证据 |
| --- | --- |
| 1. 复核原文 | 原书印刷第 20–21 页，PDF 第 37–38 页。[注 3.1](Chapter3Coverage.md#note-3-1)讨论起点。[定义 3.2](Chapter3Coverage.md#def-3-2)要求同一组增益在交集内满足式 (3.5)。[定理 3.1](Chapter3Coverage.md#thm-3-1)还涉及解的后续行为。 |
| 2. 严格初值 | [严格交集](../ILeanSafeAutonomyCBF/HOCBF/Strict.lean#L28)要求所有 $0\le i<m$ 的 $y_i(t)>0$。它[包含于非负交集](TheoremIndex.md#hobf-022)，不要求最高层 $y_m(t)>0$。 |
| 3. 任意层取零 | [前缀不变](TheoremIndex.md#hobf-016)保证改变当前及以后增益不会改变 $\psi_i$ 这个函数。若 $y_i=0$，则 $y_{i+1}=\dot y_i$。若导数为负且 $i+1<m$，则[排除交集](TheoremIndex.md#hobf-018)。[等号测试](../Tests/InitialGains.lean#L49)中 $y_1=0,y_2=-1$，二阶初值合格，三阶不合格。 |
| 4. 逐级选增益 | 固定初始点，$b>0$ 且任意正线性增益序列的所需前缀在该点可微。[精确阈值](TheoremIndex.md#hobf-019)为 $k_{i+1}>\max(0,-\dot y_i/y_i)$。[构造定理](TheoremIndex.md#hobf-021)逐层保持既有结果。[三层正例](../Tests/InitialGains.lean#L68)在 $\dot x=-1,b=x,x_0=1$ 时选 $2,3$，三个初值均为 1。 |
| 5. 反例 57 | [逐点可选与统一可选](Chapter3Coverage.md#ce-57)分开登记。$x_0>0$ 时取 $k=2/x_0$ 得 $\psi_1=1$。任给 $k>0$，取 $x_0=1/(2k)$ 得 $\psi_1=-1/2$。另证[任意固定 K 类增益](../Tests/Counterexamples/InitialGains.lean#L77)在零附近失效，以及 $x_0\ge\varepsilon>0$ 的[统一正例](../Tests/Counterexamples/InitialGains.lean#L38)。 |
| 6. 严格保持 | 给定相同增益的 HOBF 证书和解段。若存在首次非正时刻，连续性保证此前及该时刻每层非负。此时可以使用交集内的最高阶条件。从 $\dot y_i\ge -L_i y_i$ 得[指数下界](TheoremIndex.md#hobf-025) $y_i(s)\ge e^{-L_i(s-t)}y_i(t)>0$，排除首次触零。[射线版](TheoremIndex.md#hobf-026)只量化已有解。 |
| 7. 适用范围 | [移动带](../Tests/HOBFStrict.lean#L64)对两层均验证 $L_i=1$。[反例 34 的零层检验](../Tests/HOBFStrict.lean#L80) 说明从拓扑内点出发也可能有零层。[反例 35](../Tests/HOBFChain.lean#L65) 缺中间初值，见[该层复验](../Tests/HOBFStrict.lean#L95)。[反例 36 的零初值解](../Tests/HOBFStrict.lean#L129)可离开，同一增益的[正初值解](../Tests/HOBFStrict.lean#L113)仍保持。严格初值路线无需负侧符号，和[边界严格进入](TheoremIndex.md#hobf-014)是不同的充分条件。 |
| 8. 入库与复验 | 总入口导出 HOBF-016 至 HOBF-026。[编号历史](TheoremHistory.tsv)、[使用示例](LibraryUsage.md#strict-initial)和[适用假设](Assumptions.md#hobf-strict)同步更新。全库与下游结果见下。 |

**结论边界**　逐点构造只保证初值，仍须为选定增益验证 HOBF 证书。严格保持不把定理 3.1 推广到所有非负初值，也不保证无限时间的一致正下界、控制可行性或解的存在性。

<a id="p2-final-checkpoint"></a>

### P2-08 至 P2-10 联合验收

相对 [933a0b4](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/933a0b485ef345a056e8b1532631cb5cdca88956)，新增 2 个主库专题模块、11 条公开定理、3 个示例模块、7 个测试模块及 2 个独立下游模块。保留原有 367 条公开定理及引理的编号与签名，保留稳定版 `v0.2.0` 和工具链。P2-08 与 P2-09 的 9 个本地 Lean 文件逐字节保留。

| 整改 | 正向证据 | 限制与反向检验 |
| --- | --- | --- |
| [P2-08](#p2-08-evidence) | ACC 正速度充分条件、两种车距行与输入界的联合可行充要判据 | [反例 56](Chapter3Coverage.md#ce-56) 表明原有车距和加速度条件允许停车。 |
| [P2-09](#p2-09-evidence) | 库内与独立下游各有三条直接调用，覆盖 IHOCBF-008、IHOCBF-014、HSD-008 | 核查最大点、全体原解的兼容提升和半开段方程，未把某条提升推广到不兼容的原解。 |
| [P2-10](#p2-10-evidence) | 逐点选择正斜率，另在同一证书下得到严格保持与指数下界 | [反例 57](Chapter3Coverage.md#ce-57) 排除在任意靠近零的正初值上统一选择增益。 |

**本地验证**　主库（含入口）82 个模块、示例 33 个、测试 103 个，共 218 个模块。构建与内核重放逐项核对源码和产物。以 `933a0b4` 和 `v0.2.0` 为历史基线，4,526 个声明（含自动生成项）通过公理检查，378 条公开定理与引理通过索引、总入口和编号历史核查。抽查本组及相关旧例的 180 条具名定理，公理依赖均限于 `propext`、`Classical.choice` 和 `Quot.sound`。

**独立复用与工程检查**　独立下游通过路径依赖构建并重放 `Tank`、`IntegralDemo.Model` 和 `IntegralDemo.Held`，不导入上游示例或测试。四组文档调用片段通过严格编译。核对全书路线、40 个第 3 章编号对象、132 组双向索引引用、反例 31–57、16 个整改编号及 81 个主库专题模块的直接依赖。13 项发布检查测试通过。未发布新版本。

**GitHub 检查点**　[PR #24](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/24) 将 [`b084cb7`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/b084cb73224d23d3815c24fd3381d235814cdc9c) 合入 `master`，形成 [`71f6b9a`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/71f6b9abcc6c0a78d272da70fbab500bf4aa5b45)。[整改分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50118740121)、[合并请求](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50118797365)和[主分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50120601439)的 `build` 和 `release-check-tests` 均通过。上述运行仅覆盖至 P2-10。

<a id="p3"></a>

## P3 · 索引与说明

| 编号 | 状态 | 报告页 | 验收目标 |
| --- | --- | --- | --- |
| <a id="p3-01"></a>P3-01 | [已验收](#p3-01-evidence) | 24 | 核对 HSD-007 和 HSD-010 的签名，分列直接返回值和由裕度提取的中间事实。 |
| <a id="p3-02"></a>P3-02 | [已验收](#p3-02-evidence) | 10 | 补空方向族的量词说明，验证空族与非空族。 |
| <a id="p3-03"></a>P3-03 | [已验收](#p3-03-evidence) | 9 | 在原有例与注记说明中统一跨章引用、指数 CBF 等价范围和图示参数来源。 |

<a id="p3-01-evidence"></a>

### P3-01　采样安全定理的直接返回值与中间事实　｜　已验收

**2026 年 12 月 18 日 · 本地验收**　以 `71f6b9a` 为基线。保留主库源码、公开声明、编号历史、原有反例及原始审查报告。在 [HSD-007](TheoremIndex.md#hsd-007) 与 [HSD-010](TheoremIndex.md#hsd-010) 的索引中分列“数学结论”和“中间事实”。

| 步骤 | 核验结果与证据 |
| --- | --- |
| 1. 复核范围 | [审查报告](第3章_HOCBF理论库只读审查报告_763f844.pdf)第 24 页指出索引混列两类结论。原书印刷第 23、28 页（PDF 第 40、45 页）给出仿真步长。由逐段裕度证明[采样间安全](Chapter3Coverage.md#sampling)属于项目补充判据。 |
| 2. 核对签名 | [HSD-007 源码](../ILeanSafeAutonomyCBF/Synthesis/HeldSafety.lean#L113)分开接收下降率非负、初始裕度及下降界，直接返回 `∀ t ∈ I, τ.stitch x t ∈ S.hocbfRegion b α m t`。[HSD-010 源码](../ILeanSafeAutonomyCBF/Synthesis/HeldSafety.lean#L162)接收主行及各双侧辅助行的 `HasHoldMargin`，直接返回 `∀ t ∈ I, τ.stitch y t ∈ W.jointRegion g α m t`。 |
| 3. 追踪证明 | 在每个闭段 $[a,d]$，$r(t)\ge r(a)-L(t-a)\ge L(d-t)\ge0$。由 [HSD-002](TheoremIndex.md#hsd-002) 逐行提取非负性，再与执行输入域组装。两条安全定理分别使用 [HSD-006](TheoremIndex.md#hsd-006) 和 [HSD-009](TheoremIndex.md#hsd-009)，借助初值、逐段比较和时间覆盖得到拼接交集保持。 |
| 4. 修订索引 | 仅更改上述两个索引条目的假设、结论和中间事实说明。保留原有声明链接及适用限制，补充[入库核对示例](TheoremAdmission.md#verify)与[条件对照](Assumptions.md#margin-results)。 |
| 5. 直接返回值 | 对同一个二阶混合模型的保持执行，[主链交集](../Tests/HeldSafety.lean#L172)与[联合交集](../Tests/HeldSafety.lean#L179)分别直接调用两条裕度定理。 |
| 6. 中间事实 | 独立提取[主行](../Tests/HeldSafety.lean#L138)与[双侧辅助行](../Tests/HeldSafety.lean#L143)的非负性，结合 `run.inputs n` 分别得到[主链输入](../Tests/HeldSafety.lean#L149)和[联合输入](../Tests/HeldSafety.lean#L153)。[切换测试](../Tests/HeldSafety.lean#L159)在 $t=1$ 检查旧、新决策都合规，上界行分别为零与 $1/2$。 |
| 7. 独立复用 | [标量下游](../integration/Downstream/IntegralDemo/Margins.lean)取 $\dot x=z,\ \dot z=\nu$，主行 $\nu+2z+x$ 在各段上不减。分别验证[直接返回值](../integration/Downstream/IntegralDemo/Margins.lean#L112)、[逐行提取](../integration/Downstream/IntegralDemo/Margins.lean#L70)、[输入成员关系](../integration/Downstream/IntegralDemo/Margins.lean#L80)和[切换点](../integration/Downstream/IntegralDemo/Margins.lean#L90)。见[下游调用](LibraryUsage.md#margin-demo)。 |
| 8. 工程验收 | 主库、`Checks` 与下游默认目标构建通过。项目现有模块通配规则已覆盖新增的 `IntegralDemo.Margins`，无需更改工作流。 |

**证明依赖复核**　库内及下游分别检查 9 处直接调用关系。每组两条拼接结论直接使用 HSD-007、HSD-010，两条逐行非负结论直接使用 HSD-002。两条输入成员证明由执行和所需的非负性组装。下游通过路径依赖访问主库公开入口，复用下游自身模型的辅助行公式，未加载上游 `Tests` 或 `Examples`。两组各 16 条具名定理的公理依赖仅为 `propext`、`Classical.choice` 和 `Quot.sound`。

**全库复验**　分别对照 `71f6b9a` 和 `v0.2.0`，218 个模块、4,534 个声明（含自动生成项）通过公理审查。378 条公开定理与引理均通过索引、总入口和历史检查。主库 82 个模块（含入口）、示例 33 个、测试 103 个和独立下游 4 个均经内核重放，逐一比对源码和编译产物。5 组文档示例通过下游严格编译。核对路线、40 个原书编号对象、132 组双向索引引用、第 3 章反例 31–57 以及 16 个整改编号。13 项发布检查测试通过。

**同步记录**　P3-01 的原始验收保留在本节，三项整改统一见[联合验收](#p3-checkpoint)。

<a id="p3-02-evidence"></a>

### P3-02　空方向族与非空方向族的量词　｜　已验收

**2026 年 12 月 18 日 · 本地验收**　以 `71f6b9a` 及 P3-01 的本地成果为基础。保留 `HasRelativeDegreeSetOn` 对任意指标类型的定义，在实际需要指标时才使用非空假设或从极值条件取得见证。新增 RD-025 至 RD-027 和 IHOCBF-042，主库模块数不变。

| 步骤 | 核验结果与证据 |
| --- | --- |
| 1. 对照原文 | [审查报告](第3章_HOCBF理论库只读审查报告_763f844.pdf)第 10 页。原书印刷第 24–27 页（PDF 第 41–44 页）按控制分量给出[定义 3.4](Chapter3Coverage.md#def-3-4)，在式 (3.15) 前取最大阶并引入辅助系统，随后给出[定义 3.5](Chapter3Coverage.md#def-3-5)。空指标类型是项目允许的边界情形。 |
| 2. 空族全称条件 | [RD-025](TheoremIndex.md#rd-025) 对任意空指标类型及任意区域成立。另证[状态域为空时，方向族证书成立当且仅当指标类型为空](../Tests/ChannelFamily.lean#L63)。 |
| 3. 值域与极值 | 空函数的[阶数值域为空](../Tests/ChannelFamily.lean#L29)，没有 `IsLeast` 或 `IsGreatest` 的见证。空族的全称上界条件不能单独给出最大元。 |
| 4. 非空族 | [RD-026](TheoremIndex.md#rd-026) 由非空指标与族证书推出区域非空。[RD-027](TheoremIndex.md#rd-027) 由族证书与值域成员推出正阶。对任意指标取其像，即得[每一通道的阶为正](../Tests/ChannelFamily.lean#L58)。 |
| 5. RD-021 至 RD-024 | 唯一性适用于[空函数](../Tests/ChannelFamily.lean#L25)。空族在[非平凡空间](../Tests/ChannelFamily.lean#L37)不张成，在[平凡空间](../Tests/ChannelFamily.lean#L44)张成但无整行相对阶。双轴例取到[最小阶 1、最大阶 2、整行阶 1](../Tests/ChannelFamily.lean#L86)，[积分深度](../Tests/ChannelFamily.lean#L100)分别为 1、0。仅选第二轴时[张成假设失效](../Tests/ChannelFamily.lean#L105)。 |
| 6. 定义 3.5 | 最大元的成员见证已能[排除总指标为空](../Tests/ChannelMaximum.lean#L37)。再用阶差等式及辅助链的正阶条件，[IHOCBF-042](TheoremIndex.md#ihocbf-042) 给出最高阶直达方向。[只有积分通道](../Tests/ChannelMaximum.lean#L45)时两种原系统接口均不成立。[混合通道](../Tests/ChannelMaximum.lean#L59)与[重构丢列](../Tests/ChannelMaximum.lean#L66)说明达到最大阶与保留全部方向是不同要求。 |
| 7. 独立下游 | [下游模块](../integration/Downstream/IntegralDemo/ChannelFamily.lean)只导入本工程的 `IntegralDemo.Model`，用 `Empty`、`Unit`、`Empty ⊕ Unit` 验证三种情形。给定二阶扩展的证书可以成立，同时[两个原系统存在式均不成立](../integration/Downstream/IntegralDemo/ChannelFamily.lean#L76)。见[调用示例](LibraryUsage.md#channel-family-demo)。 |
| 8. 入库 | [定理索引](TheoremIndex.md#rd-025)、[编号历史](TheoremHistory.tsv)、[适用范围](Assumptions.md#channel-family)和[架构说明](Architecture.md#channel-family)同步更新。原有 378 条公开定理与引理的名称、类型和编号保留，57 个编号反例不变。 |

**证明与下游复核**　核对新增 4 条公开定理、18 条库内测试定理和 10 条独立下游定理。32 条具名定理的公理依赖均限于 `propext`、`Classical.choice` 和 `Quot.sound`。检查 22 处直接调用关系，涵盖 RD-021 至 RD-027、IHOCBF-042 和加强版到原接口的转换。独立下游不导入上游测试或示例，5 组文档代码通过严格编译，其中包括 P3-01 的两组调用。

**全库复验**　主库和 `Checks` 构建通过。分别对照 `71f6b9a` 和 `v0.2.0`，220 个模块、4,558 个声明（含自动生成项）通过公理审查，382 条公开定理与引理通过索引、总入口和编号历史核查。主库 82 个模块（含入口）、示例 33 个、测试 105 个和独立下游 5 个逐一通过内核重放。核对源码、编译产物、重放清单、路线、40 个原书编号对象、136 组双向索引引用和全部整改编号。13 项发布检查测试通过。

**同步记录**　P3-01 的库内测试和下游源码保持原样。三项整改统一见[联合验收](#p3-checkpoint)。

<a id="p3-03-evidence"></a>

### P3-03　原书交叉引用、等价范围与图示参数　｜　已验收

**2026 年 12 月 18 日 · 报告第 9 页**　[四个例与四条注记](Chapter3Coverage.md#examples)和[三幅图](Chapter3Coverage.md#figures)分别按原书编号查阅。下列页码为印刷页 / PDF 页。

| 步骤 | 核验结果与证据 |
| --- | --- |
| 1. 保留基线 | 以 `71f6b9a` 为基线，保留 P3-01、P3-02 的全部 7 份 Lean 源码、4 条新定理的编号历史和既有验收结果。 |
| 2. 逐项对照 | 例 3.1–3.2 和注 3.1–3.3 见 19–22 / 36–39。例 3.3–3.4 和注 3.4 见 24–25、27–28 / 41–42、44–45。图 3.1–3.3 见 23、29 / 40、46。注 3.1 的逐点增益选择及严格保持已由 [P2-10](#p2-10-evidence) 核验。 |
| 3. 引用与公式 | [式 (2.5)](Chapter3Coverage.md#source-context) 是通式。第 23、25 页分别代入车距 (3.1) 和避障 (3.12)。核对状态坐标次序、正速度域、[分列阶数](Chapter3Coverage.md#ex-3-3)及[三阶差项](Chapter3Coverage.md#ex-3-4)。 |
| 4. 注记范围 | 区分[时变输出与时变系统](Chapter3Coverage.md#note-3-2)、[线性递推与一般 ECBF 等价](Assumptions.md#ecbf-scope)、[增广解的分解与控制合成](Chapter3Coverage.md#note-3-4)。 |
| 5. 图示来源 | [图 3.1](Chapter3Coverage.md#fig-3-1) 区分单位平方增益、加权递推和项目另选反馈。[图 3.2](Chapter3Coverage.md#fig-3-2) 是轨迹，圆心为估读值。[图 3.3](Chapter3Coverage.md#fig-3-3) 是角加速度与线加速度，记录角速度下界的文字冲突、力与力变化率的单位。三幅图均未声称完整数值复现。 |
| 6. Lean 验证 | [交换斜率](../Tests/LinearGainOrder.lean#L18)保留末行及可行输入集。$q=1,v=-3/2$ 时，$(1,2)$ 与 $(2,1)$ 都允许 $u=5/2$，但只有后者满足初值条件。[具体见证](../Tests/LinearGainOrder.lean#L32)作为注 3.3 的边界测试保留。没有引入一般 ECBF 定义或改变公开接口。 |
| 7. 文档 | 更新[原书覆盖表](Chapter3Coverage.md#examples)、[定理索引](TheoremIndex.md#hocbf-013)、[假设](Assumptions.md#ecbf-scope)、[调用说明](LibraryUsage.md#hocbf)、[架构](Architecture.md#hocbf)、[路线](BookMap.md#step-8)和项目首页、变更记录。 |
| 8. 归并验收 | 回归 P3-01、P3-02 的直接调用及独立下游验证，核查新增边界测试。详见[联合验收](#p3-checkpoint)。 |

<a id="p3-checkpoint"></a>

### P3-01 至 P3-03 联合验收

**范围**　[基线 `71f6b9a`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/71f6b9abcc6c0a78d272da70fbab500bf4aa5b45)以来新增 4 条公开定理，均来自 P3-02。P3-01 核对两条安全定理的直接返回值，P3-03 补充 3 条测试定理。57 个编号反例均保留。本组完成第 3 章初审的全部 16 项整改。

| 检查 | 本地结果 |
| --- | --- |
| Lean 4 构建与内核重放 | 主库含入口 82 个模块、示例 33 个、测试 106 个，另有独立下游 5 个。逐一比对源文件、编译产物及重放清单。 |
| 公理、索引和历史 | 分别以 `71f6b9a` 和 `v0.2.0` 为基线。221 个模块、4,561 个声明（含自动生成项）通过公理审查。382 条公开定理与引理通过索引、入口可见性及编号历史检查。 |
| 专项复核 | 核查 67 条具名定理的公理依赖与 44 处直接调用。独立下游仅通过公开入口使用上游库，5 组文档调用通过严格编译。 |
| 文档与工程 | 40 个原书编号对象、140 组索引双向引用、反例 31–57 和 16 个整改编号逐项核对。全书路线仍为 8 / 15。13 项发布检查单元测试通过。 |

**远程验证**　[PR #25](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/25) 的[整改分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50133193957)、[合并请求](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50133281439)和[合并后的主分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50134859564)均通过 `build` 与 `release-check-tests`。主分支提交 [`a4645ac`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/a4645ac902df58bf9b321233ea7b6de544bf4aa8) 是最终复审的基线。

<a id="final-review"></a>

## 最终复审与 v0.3.0 正式发布

**2026 年 12 月 18 日**　[最终复审报告](第3章_最终复审与版本发布条件核查_a4645ac.pdf)按原审查范围给出有条件通过的结论。复审未发现 P0 或 P1。第 9–10 页的五项说明已对照 Lean 声明修订，保留全部定理类型、证明和反例编号。下表的 R 编号独立于初审的 16 项。

| 复审号 | 已修订的内容 | 复核依据 |
| --- | --- | --- |
| R-P2-01 | 从第 $i$ 层推到下一层使用原书 $\alpha_{i+1}$，对应 Lean 的 `α i`。两层线性增益斜率依次为 1、2 时，第 1 层的指数下界可用 $L=2$，不能用 $L=1$。 | [HOBF-016 至 018](TheoremIndex.md#hobf-016)、[HOBF-024](TheoremIndex.md#hobf-024)、[斜率条件](../ILeanSafeAutonomyCBF/HOCBF/Strict.lean#L126) |
| R-P3-01 | 每个受约束层的时空函数在闭段上每个轨迹点满足 `DifferentiableAt`。仅求复合路径的一元导数不够。 | [HOCBF-035 至 037](TheoremIndex.md#hocbf-035)、[HSD-004](TheoremIndex.md#hsd-004) |
| R-P3-02 | 分开说明增广解的分量方程、单解安全投影与全体原解的提升。每条提升还要全程满足实际决策属于联合允许集的条件。 | [DYN-008](TheoremIndex.md#dyn-008)、[DYN-010](TheoremIndex.md#dyn-010)、[IHOCBF-013](TheoremIndex.md#ihocbf-013)、[IHOCBF-014](TheoremIndex.md#ihocbf-014) |
| R-P3-03 | 双侧单位增益下，辅助单积分器要将区间 $[l-z,h-z]$ 与辅助输入域取交。示例使用全实数域。 | [辅助允许集](../ILeanSafeAutonomyCBF/HOCBF/AuxiliaryBounds.lean#L50)、[区间特例](../Examples/IntegralBounds.lean#L96) |
| R-P3-04 | 有限 QP 判据要求有限维实输入空间、固定域的有限仿射表示、有限条附加硬约束和至多二次的输入代价。 | [优化假设](Assumptions.md#hocbf-qp)、[HQP-013](TheoremIndex.md#hqp-013) |

报告第 18 页的两项版本缺口针对复审时的快照。V-01 已将 [Lake 顶层版本](../lakefile.toml)更新为 `0.3.0`，V-02 已整理[带日期的变更说明](../CHANGELOG.md)。[定理历史](TheoremHistory.tsv)保留 227 行 `v0.3.0-dev` 新增记录。[PR #26](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/26) 合并后，[`555f12d`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/555f12db485a0e396b8e9678a80b4ad92c444dc0) 通过了[主分支 CI](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50144736252)与[发布预检](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50146256225)。

**正式发布**　附注标签 [v0.3.0](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/releases/tag/v0.3.0) 指向同一提交。[标签 CI](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50148849852)和[独立下游验证](Release.md#v0-3-0)均已通过。复现方法见[使用指南](LibraryUsage.md#public-dependency)。

<a id="update"></a>

## 更新规则

1. 依报告编号把状态从“待处理”更新为“进行中”或“已验收”。按条记录变更、见证、验证结果和仍适用的限制。失效时恢复待处理并说明原因。
2. 纯文档项核对原书和实际声明。数学项按[入库流程](TheoremAdmission.md#verify)验证，给出声明、测试及反例链接。解析候选不计入已验证成果。
3. 同步更新本页汇总、[首页](../README.md#chapter3-review)和下一项。改变覆盖范围时一并维护[原书覆盖表](Chapter3Coverage.md#update)、索引和假设。保留原始 PDF 及检查点，整改不改变全书路线计数。

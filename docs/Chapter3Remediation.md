# 第 3 章审查整改清单

[项目首页](../README.md#chapter3-review) · [第 3 章覆盖表](Chapter3Coverage.md) · [路线第 8 项](BookMap.md#step-8) · [只读审查报告](第3章_HOCBF理论库只读审查报告_763f844.pdf) · [更新规则](#update)

**已验收 7 / 16 项。** 三项 P1、[P2-01](#p2-01-evidence)、[P2-02](#p2-02-evidence)、[P2-03](#p2-03-evidence) 和 [P2-04](#p2-04-evidence) 已完成，见[四项联合验收](#p2-checkpoint)。下一项为 [P2-05](#p2-05)。第 3 章路线 7 / 7 与整改分别计数。尚未进行本章最终复审或发布。

审查基线为 [763f844](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/tree/763f844e9426d3060e5c3f3fefa32f916e725ad7)。[PR #20](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/20) 仅归档报告，合并形成 [db7fa68](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/db7fa684e5d0d761002c8352e09929f13d1590b9)。[分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/49870374654)、[合并请求](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/49870449135)及[主分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/49871805373)的 `build` 和 `release-check-tests` 均通过。以上记录只覆盖报告检查点，后续整改单独复验。

| 等级 | 已验收 | 待处理 | 范围 |
| --- | ---: | ---: | --- |
| P0 | 0 | 0 | 本轮未发现阻断项 |
| [P1](#p1) | 3 | 0 | 原书覆盖、直达通道、增广系数 |
| [P2](#p2) | 4 | 6 | 量词、执行条件、应用及复用测试 |
| [P3](#p3) | 0 | 3 | 索引、空族与引用说明 |
| **合计** | **7** | **9** | 报告第 3–4 页的 16 项发现 |

以下页码指审查报告。原书页码见[逐项覆盖表](Chapter3Coverage.md#formulas)。报告第 16–17 页的丢列和直达系数候选已转为[反例 47](Chapter3Coverage.md#ce-47)和[反例 48](Chapter3Coverage.md#ce-48)。报告第 13 页的有限时间逃逸候选已转为[反例 49](Chapter3Coverage.md#ce-49)。第 12 页的全称条件候选已转为[反例 50](Chapter3Coverage.md#ce-50)。第 19 页的内部状态无界候选已转为[反例 51](Chapter3Coverage.md#ce-51)。第 13、24 页的零阶与有限累积候选已转为[反例 52](Chapter3Coverage.md#ce-52)、[反例 53](Chapter3Coverage.md#ce-53)。其余候选按条目单独验收。基线内的 16 个反例和后续新增的反例均不另计整改项。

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

**P1 检查点**　[PR #21](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/21) 合并形成 [1d8f763](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/1d8f763fb7c92efeb53b51fb47c463738cf8beb2)。[分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50045763991)、[合并请求](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50045825319)和[主分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50047109748)验证通过。该记录截至 P1，后续整改另行验证。

<a id="p2"></a>

## P2 · 可用条件与验证

| 编号 | 状态 | 报告页 | 验收目标 |
| --- | --- | --- | --- |
| <a id="p2-01"></a>P2-01 | [已验收](#p2-01-evidence) | 13 | 分开已有半轴解、有限段保持和解延拓。核对同一初值下的存在条件和有限逃逸负例。 |
| <a id="p2-02"></a>P2-02 | [已验收](#p2-02-evidence) | 12 | 保留[反例 37](Chapter3Coverage.md#ce-37) 的原量词，验证所有合格起点解全程通过印刷行的更强对照。 |
| <a id="p2-03"></a>P2-03 | [已验收](#p2-03-evidence) | 19 | 区分物理坐标与全部辅助状态有界，增加高阶初值正例及内部状态无界对照。 |
| <a id="p2-04"></a>P2-04 | [已验收](#p2-04-evidence) | 13、24 | 增补正阶输出提取及带时间覆盖的执行投影，测试零阶、切换点和有限累积时刻。 |
| <a id="p2-05"></a>P2-05 | 待处理 | 23 | 对[反例 44](Chapter3Coverage.md#ce-44)补同初态、同输入盒下连续安全而采样失败的对照。 |
| <a id="p2-06"></a>P2-06 | 待处理 | 21 | 将[反例 45](Chapter3Coverage.md#ce-45)的最优决策代回实际段，分别检查硬行与物理速度。 |
| <a id="p2-07"></a>P2-07 | 待处理 | 22 | 验证指定软行和对称初始条件下的跨段转向结论，保留打破对称的正例。 |
| <a id="p2-08"></a>P2-08 | 待处理 | 14 | 为 ACC 车速正值域提供沿解条件、原参数正例和越域反例。 |
| <a id="p2-09"></a>P2-09 | 待处理 | 29 | 用具体见证调用 [IHOCBF-008](TheoremIndex.md#ihocbf-008)、[IHOCBF-014](TheoremIndex.md#ihocbf-014)、[HSD-008](TheoremIndex.md#hsd-008)。 |
| <a id="p2-10"></a>P2-10 | 待处理 | 10–11 | 证明逐层严格正初值的有限段推论，核对零层障碍和逐级选择增益的适用条件。 |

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
| 2. 既有接口 | [`AuxiliaryBounds`](../ILeanSafeAutonomyCBF/HOCBF/AuxiliaryBounds.lean#L37) 的物理盒只检查所列坐标。反例 42 的轨迹、初值和反馈保持不变。 |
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

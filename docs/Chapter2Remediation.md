# 第 2 章审查整改清单

[项目首页](../README.md) · [原书覆盖表](Chapter2Coverage.md) · [形式化路线](BookMap.md#step-1) · [初审报告](第2章_CBF理论库只读审查报告_54b307b.pdf) · [最终复审报告](第2章_最终复审与版本发布条件核查_91edd49.pdf) · [更新规则](#update)

**当前进度为 15 / 15，P1 已完成 4 / 4 项，P2 已完成 8 / 8 项，P3 已完成 3 / 3 项。** 第 2 章已按既定范围通过[最终复审](#final-review)，原定路线的 19 项验收继续有效。[正式版 `v0.2.0`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/releases/tag/v0.2.0) 已发布。

原始报告以提交 [54b307b](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/tree/54b307b8b6274b375af181e296288e228df42267) 为基线，随 [PR #7](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/7) 纳入主分支。报告第 3–4 页列出 15 项发现，第 22 页给出复验顺序。以下页码均指审查报告。保留这份历史基线，后续进展写在本清单中。

| 优先级 | 已验收 | 待处理 | 影响范围 |
| --- | ---: | ---: | --- |
| P0 | 0 | 0 | 本轮未发现证明错误或验证流程失效等阻断项 |
| [P1](#p1) | 4 | 0 | 整章覆盖、边界判据、状态域、解的类型 |
| [P2](#p2) | 8 | 0 | 数学适用条件、调用测试、发布流程 |
| [P3](#p3) | 3 | 0 | 说明、索引定位及注释 |
| **合计** | **15** | **0** | 一项发现只计一次，顺序不按新增定理的数量计算 |

<a id="principles"></a>

## 整改实施原则

1. **保留已验证结果。** 先核对现有声明的类型和依赖。能用特化、组合或单独推论表达时，复用现有接口。若需更改公开命题，说明迁移方式并按[编号变更规则](TheoremIndex.md#history)记录。
2. **明确命题来源。** 分开记录原书陈述、补充假设后的版本和项目推论。逐一注明量词、时间域、实际输入、正则性与解存在条件。反例只否定写明的推断。
3. **按证据验收。** 文档项核对原文、源码与链接。数学项给出可编译的声明、调用测试及适用的反例。审查手算、标准输入临时检验和库内回归分开记录。测试私有结果不计入公开定理数。
4. **同步验证和登记。** 按[十项入库标准](TheoremAdmission.md#criteria)处理新增、修订的公开成果。同步维护索引、编号历史、假设与反例，并按[本地验证步骤](../README.md#本地验证)检查 Lean 和路线。提交后核对 CI。

<a id="p1"></a>

## P1 · 范围、判据和模型接口

<a id="p1-01"></a>

### P1-01　路线完成度与原书覆盖范围　｜　已验收

**问题与证据**　报告第 3、5–7 页。路线从定义 2.1 起组织，前两节的优化障碍、ACC 模型和后续的倒数型 CBF 缺少独立对应项。仅由路线勾选数无法判断这些内容是否已证明。

**处置与验收**　[逐项覆盖表](Chapter2Coverage.md)已定位 21 个编号公式、4 个定义、2 个定理、2 个例和 3 条注记，另列原 OCP 问题框及采样等讨论。逐项给出页码、用途、覆盖类别、证据或未纳入理由。对原文简写的反例单列。核心缺口转入 P1-02 至 P1-04，扩展与示例见[范围决定](Chapter2Coverage.md#decisions)。

**本地复验记录（2026-12-15）**　交付覆盖表、整改清单和首页进度。未新增 Lean 声明或反例，保留 19 个编号反例。

- 32 个编号对象的起始页与原书一致，覆盖类别与报告逐项相符。15 个整改编号齐全。相对链接、锚点及 `Roadmap.lean --check` 检查通过。
- `lake build`、`lake test` 通过。公理审查覆盖 1,008 个声明，124 条公开定理与引理通过索引、导出和编号历史检查。
- Lean 内核重放通过。主库含总入口 39 个模块、示例 2 个、测试 22 个，共 63 个。下游 Tank 单独构建并重放通过。本次重放在当前进程设置 `LEAN_NUM_THREADS=2`，项目配置未变。

<a id="p1-02"></a>

### P1-02　式 (2.6) 的正则性与必要性　｜　已验收

**问题与证据**　报告第 8 页。[INV-004](TheoremIndex.md#inv-004) 在每个零水平点要求存在使导数为正的方向，给出[正则边界上的充分性](../ILeanSafeAutonomyCBF/Invariance/RegularBoundary.lean#L135)。原书的双向表述还需区分必要性、起点可解性与退化表示。

**处置与验收**　保留 INV-004 的原声明与证明，在 [Invariance/Nagumo](../ILeanSafeAutonomyCBF/Invariance/Nagumo.lean) 新增六条定理。结果限于固定的光滑超水平集，详见[假设与证明说明](Assumptions.md#nagumo)。

- **必要性**　[单条解 INV-011](TheoremIndex.md#inv-011) 用右侧差商推出零水平点的导数非负。[闭区间 INV-012](TheoremIndex.md#inv-012) 和[半轴 INV-013](TheoremIndex.md#inv-013) 分别要求被检验的初值在对应时间域上有解。[单点区间](../Tests/Nagumo.lean#L44)和[反例十六的补充](../Tests/Interval.lean#L93)分别检验非平凡时间域与该点有解的要求。
- **充分性与等价性**　[INV-014](TheoremIndex.md#inv-014) 将正则边界充分性平移到任意起始时刻。补上零水平点的半轴解后，[时变场 INV-015](TheoremIndex.md#inv-015) 对每个起始时刻检验不变性，[自治场 INV-016](TheoremIndex.md#inv-016) 只需零时刻。[调用测试](../Tests/Nagumo.lean#L66)证明 $\dot x=c$ 时非负半轴不变当且仅当 $c\ge0$。
- **反例**　报告的退化例已纳入[反例二十](../Tests/Counterexamples/DegenerateBoundary.lean#L48)。$b(x)=x^3$ 在 $0$ 的导数为零，$\dot x=-1$ 仍会使状态离开安全集。[反例二十一](../Tests/Counterexamples/InitialTime.lean#L70) 另证时变场从零时刻安全仍可在 $3/4$ 时重启失守。两例均有全程解。

**本地复验记录（2026-12-15）**　`lake build` 和 `lake test` 通过，公理检查覆盖 1,043 个声明。130 条公开定理与引理通过索引、导出和编号历史检查，原 124 条的类型指纹不变。编号反例共 21 个。

- 主库含总入口 40 个模块、示例 2 个、测试 25 个，共 67 个模块通过 Lean 内核重放。下游 Tank 构建和重放通过。
- [使用文档示例](LibraryUsage.md#nagumo)独立编译通过。架构依赖、文档链接、整改计数和 `Roadmap.lean --check` 核对通过。

<a id="p1-03"></a>

### P1-03　式 (2.11) 的状态域与安全集　｜　已验收

**问题与证据**　报告第 9 页。[控制仿射系统](../ILeanSafeAutonomyCBF/Dynamics/ControlAffine.lean#L17)带闭输入集。保持 $C$ 只能直接保证 $x(t)\in C$，还需核对外部闭状态域 $X$。

**处置与验收**　保留定义在环境空间上的动力学，将闭状态域 $X$ 作为外部约束。模型的闭性要求和前向完备性另行核对。详见[式 (2.11) 的假设与反例](Assumptions.md#state-domain)及[调用示例](LibraryUsage.md#state-domain)。

- **包含关系**　新增 [INV-017](TheoremIndex.md#inv-017)。[`IsForwardInvariant.mem_of_subset`](../ILeanSafeAutonomyCBF/Invariance/Basic.lean#L32) 证明 $C$ 前向不变且 $C\subseteq X$ 时，从 $C$ 出发的每条半轴解在所有非负时刻都属于 $X$。对[有限时域的可行轨迹](../Tests/StateDomain.lean#L28)直接使用区间内的安全证据。
- **同一闭环下的交集**　复用 [INV-002](TheoremIndex.md#inv-002)。[有界域用例](../Tests/StateDomain.lean#L44)对 $u=-x$ 结合 CBF 的非负性与 CLF 的指数界，得到 $[0,\infty)\cap[-1,1]=[0,1]$ 不变。再用包含关系及前向完备性给出[留在较大区间内的解](../Tests/StateDomain.lean#L63)。
- **反例二十二**　[`safe_but_leaves_domain`](../Tests/Counterexamples/StateDomain.lean#L45) 验证 $U=\{1\}$ 时允许的输入满足 CBF 条件，$x(t)=t$ 保持非负，但对所有 $t>1$ 都越过 $X=[0,1]$。
- **反例二十三**　[`larger_domain_not_invariant`](../Tests/StateDomain.lean#L70) 验证 $[0,1]$ 不变仍不能保证 $[0,1]\cup\{4\}$ 不变。该例单独检验 INV-017 对初值范围的要求。

**本地复验记录（2026-12-15）**　`lake build`、`lake test` 通过，公理审查覆盖 1,071 个声明。131 条公开定理与引理通过索引、导出和编号历史检查，原 130 条的类型指纹不变。编号反例共 23 个。

- 主库含总入口 40 个模块、示例 2 个、测试 27 个，共 69 个模块通过 Lean 内核重放。独立下游 Tank 构建和重放通过。
- 两种调用示例独立编译通过。架构依赖、文档链接、整改计数和 `Roadmap.lean --check` 核对通过。

<a id="p1-04"></a>

### P1-04　分段执行与整段经典 OCP　｜　已验收

**问题与证据**　报告第 14–15 页。[OCP.Admissible](../ILeanSafeAutonomyCBF/OptimalControl/Problem.lean#L55) 要求整段经典解。[零阶保持](../ILeanSafeAutonomyCBF/SampledData/Schedule.lean#L127)允许切换点左右导数不同。[已有折点测试](../Tests/SampledData.lean#L93)证明连续拼接可在内部不可微。

**处置与验收**　保留 `OCP.Admissible` 等经典定义，新增独立的[有限分段执行](../ILeanSafeAutonomyCBF/OptimalControl/Piecewise.lean#L52)、[原问题分段可行性](../ILeanSafeAutonomyCBF/OptimalControl/Piecewise.lean#L63)与 [OCP-CBF 分段可行性](../ILeanSafeAutonomyCBF/OptimalControl/Piecewise.lean#L71)。见[完整条件与例子](Assumptions.md#piecewise)及[调用说明](LibraryUsage.md#piecewise)。

- **有限安全**　逐段使用闭区间方程、输入界和本段两行，要求初值、首末时刻以及内部状态衔接。实际控制和松弛在内部更新点取新值，在 $T$ 取末段值。[OCP-015](TheoremIndex.md#ocp-015) 用 CBF-006 和 SD-010 在初值安全、$\alpha$ 在负侧非正时传递安全性。无需下一段解或无界时钟。[末端测试](../Tests/Counterexamples/Piecewise.lean#L138)还检验了第三段数据无效的情况。
- **转回经典执行**　[OCP-018](TheoremIndex.md#ocp-018) 证明同一拼接满足经典解要求当且仅当每个内部切换点的左右状态速度相同。两种模型分别用 [OCP-019](TheoremIndex.md#ocp-019)、[OCP-021](TheoremIndex.md#ocp-021) 转换。调用测试涵盖[单段](../Tests/Piecewise.lean#L27)和[控制跳变但速度匹配](../Tests/Piecewise.lean#L102)。
- **代价**　[SD-023、024](TheoremIndex.md#sd-023) 处理有限积分。[OCP-022 至 025](TheoremIndex.md#ocp-022) 分别给出两种全程可积性与逐段可积性的等价及代价等式。[两段测试](../Tests/PiecewiseCost.lean#L101)验证 $J=2$，仅在 $T$ 计一次终端罚，$J_{\mathrm{CBF}}=21$，逐段计松弛罚。
- **反例二十四**　[`piecewise_not_classical`](../Tests/Counterexamples/Piecewise.lean#L171) 验证 $x(t)$ 先为 $2-t$，再恒为 $1$。两行及输入盒成立，[两种代价](../Tests/Counterexamples/Piecewise.lean#L192)均为 $1$，但 $t=1$ 处速度由 $-1$ 变为 $0$。对任意向量场，此轨迹均非整段经典解。另有[常值轨迹](../Tests/Counterexamples/Piecewise.lean#L104)证明两个经典问题各自可行。

**本地复验记录（2026-12-15）**　`lake build`、`lake test` 通过。新增 18 条公开定理，共 149 条通过索引、导出和编号历史检查，原 131 条类型指纹不变。公理审查覆盖 1,262 个声明，编号反例共 24 个。

- 主库含总入口 44 个模块、示例 2 个、测试 30 个，共 76 个模块通过 Lean 内核重放。独立下游 Tank 构建和重放通过。
- 分段接口的调用示例独立编译通过。架构依赖、文档链接、整改计数和 `Roadmap.lean --check` 核对通过。

<a id="p2"></a>

## P2 · 数学回归、复用与发布

依报告第 22 页的建议，优先核对了 P2-04 的时间前提。P2 的数学回归、调用验证、示例归属和发布流程均已完成本地验收。最后一列列出各项证据和复验范围。

| 编号与状态 | 问题与现有证据 | 整改及验收标准 | 新增成果与复验 |
| --- | --- | --- | --- |
| <a id="p2-01"></a>P2-01 已验收 | 第 8 页。[FND-003](TheoremIndex.md#fnd-003) 控制标量上界，未给距离估计。 | 复核 $b=-\eta e^{-\xi}$ 的分离例，区分违反量衰减、到集合距离趋零与有限时间进入。写清加强结论所需的比较条件。 | [违反量估计及两种比较条件](Assumptions.md#violation)、[反例二十六](Assumptions.md#violation-far)与[反例二十七](Assumptions.md#asymptotic-entry)已机证。见[复验记录](#violation-verification)。 |
| <a id="p2-02"></a>P2-02 已验收 | 第 9 页。[CBF 上确界](../ILeanSafeAutonomyCBF/CBF/Basic.lean#L47)和 [CLF 下确界](../ILeanSafeAutonomyCBF/CLF/Basic.lean#L33)未保证取到。 | 用闭非紧输入集复验极值不可达，并与 [QP-008](TheoremIndex.md#qp-008) 的紧盒取值条件对照。 | [反例二十八、二十九](Assumptions.md#unattained-cbf)、[紧输入集取值](../ILeanSafeAutonomyCBF/Constraints/Attainment.lean)和[紧盒对照](../Tests/Attainment.lean)已验证。见[复验记录](#attainment-verification)。 |
| <a id="p2-03"></a>P2-03 已验收 | 第 12 页。[QP-010](TheoremIndex.md#qp-010) 固定状态，[FB-002](TheoremIndex.md#fb-002) 要求反馈正则性。 | 将唯一最优选择仍不连续的例子加入回归。分别验证唯一性、跳变和调用 FB-002 所缺的前提。 | [反例三十](../Tests/Counterexamples/JumpingFeedback.lean#L255)已验证。见[复验记录](#jumping-feedback-verification)。 |
| <a id="p2-04"></a>P2-04 已验收 | 第 13 页。原索引中 [RCLF-003](TheoremIndex.md#rclf-003) 漏列 $a\le t$，[RCLF-006](TheoremIndex.md#rclf-006) 沿用该前提。 | 按[函数值估计](../ILeanSafeAutonomyCBF/CLF/Relaxed.lean#L55)与[跟踪估计](../ILeanSafeAutonomyCBF/CLF/Tracking.lean#L27)修订索引，检验反向区间，保留源码条件。 | 两条索引已分别列出时间次序、区间包含与松弛上界。[反例二十五](Assumptions.md#case-25)和[复验记录](#time-order-verification) |
| <a id="p2-05"></a>P2-05 已验收 | 第 13 页。[反例十五](../Tests/Counterexamples/OptimalRelaxation.lean#L249)原先只比较了初始时刻的代价。 | 在同一初值与时域下分别用式 (2.17)、(2.20) 比较两条可行轨迹，核对可积性、终端项和松弛项，标出手算及机证范围。 | [反例十五](Assumptions.md#case-15)的[全程比较](Assumptions.md#horizon-cost)已机证。两条轨迹在两个问题中均可行且代价可积，逐点最优策略在两个问题中均非全程最优。见[复验记录](#horizon-verification)。 |
| <a id="p2-06"></a>P2-06 已验收 | 第 18 页。报告基线中 [STAB-001](TheoremIndex.md#stab-001)、[CON-015](TheoremIndex.md#con-015)、[OPT-001](TheoremIndex.md#opt-001)、[OCP-010](TheoremIndex.md#ocp-010) 缺少直接具名调用证据。 | 为四个编号补有实参的调用测试，增加第 2.5 节的[独立下游](../integration/Downstream/Tank.lean)用例。构建并重放。 | [四项具名调用](#call-verification)和[采样水箱](LibraryUsage.md#tank-sampled)均已编译并通过内核重放。 |
| <a id="p2-07"></a>P2-07 已验收 | 第 18 页。报告基线中的 `safe_period_iff` 只在私有测试内。 | 明确保留为测试专例的理由，或迁至可导入示例并回归。区分零初值与全部非负初值，标明模型限制。 | 已迁入[可导入示例](../Examples/SampledIntegrator.lean#L180)。原测试改为直接调用，见[归属决定与复验](#sampled-integrator-verification)。 |
| <a id="p2-08"></a>P2-08 已验收 | 第 19 页。报告基线的自动发布工作流由工具链变更触发。 | 区分工具链与库版本，核对目标提交、版本记录和 CI。无写权限演练仅升级工具链时不会误发项目版本。 | 已改为[手动只读预检](../.github/workflows/release-check.yml)。见[发布流程](Release.md)及[无写权限演练](#release-verification)。 |

<a id="time-order-verification"></a>

### 松弛 CLF 估计的时间次序 · 本地复验记录（2026-12-15）

- **修订范围**　RCLF-003 与 RCLF-006 均明确要求 $a\le t$、$[a,t]\subseteq I$ 及逐点松弛上界，后者另需正的二次下界系数和终点比较。两条 Lean 声明本来就含 `ht : a ≤ t`。主库、定理编号和类型指纹均未修改。
- **正向和单点**　[沿解证书](../Tests/Counterexamples/ReversedInterval.lean#L24)在非负半轴成立。[两条原定理的调用](../Tests/Counterexamples/ReversedInterval.lean#L45)覆盖 $a=0,t=1$ 及 $a=t=1$。
- **反向检验**　[`ReversedInterval.reverse_fails`](../Tests/Counterexamples/ReversedInterval.lean#L63) 使用 $x(s)=e^{-s}$、$V(z)=z^2$、$c=c_1=1$、零目标和零松弛。令 $a=1,t=0$ 时，两端均在时间域内，但 `Icc 1 0` 为空。函数值与误差的实际值均为 $1$，删去次序假设后给出的上界分别为 $e^{-1}$ 和 $\sqrt{e^{-1}}$，两者都小于 $1$。
- **验证**　`lake build`、`lake test` 通过。公理审查覆盖 77 个模块、1,275 个声明，149 条公开定理与引理通过索引、导出及历史检查。编号反例共 25 个。主库含总入口 44 个模块、示例 2 个、测试 31 个均通过 Lean 内核重放。独立下游 `Tank` 构建和重放通过。文档链接、整改计数及 `Roadmap.lean --check` 核对通过。

<a id="violation-verification"></a>

### 障碍违反量与集合距离 · 本地复验记录（2026-12-15）

- **原书与可证范围**　原书印刷第 10 页、PDF 第 27 页。[CBF-007](TheoremIndex.md#cbf-007) 对 $-b\circ x$ 应用标量比较，再取正部。[CBF-008](TheoremIndex.md#cbf-008) 在 $c>0$ 时给出违反量趋零。条件覆盖给定轨迹的整个时间半轴，包括初值不安全的情形。
- **两种补充条件**　[CBF-009](TheoremIndex.md#cbf-009) 要求最终成立的统一误差界，解释为集合吸引时另查安全集非空。[CBF-010](TheoremIndex.md#cbf-010) 以轨迹最终留在紧集内和障碍函数在其上连续为条件，同时给出安全点存在与距离趋零。[总入口调用](../Tests/PublicAPI.lean#L60)和[过零点检验](../Tests/Counterexamples/AsymptoticEntry.lean#L78)均通过。
- **两个反例**　[反例二十六](../Tests/Counterexamples/BarrierDistance.lean#L90)形式化审查报告第 8 页的欧氏平面轨迹。违反量为 $e^{-t}$，到安全集和拓扑边界的距离均恒为 $1$。[反例二十七](../Tests/Counterexamples/AsymptoticEntry.lean#L65)中，$x(t)=-e^{-t}$ 到非负半轴的距离等于违反量，永远达不到零。此项没有证明分数次幂或有限进入时间界。
- **验证**　`lake build`、`lake test` 通过，公理审查覆盖 80 个模块、1,315 个声明。新增 4 条公开定理，全部 153 条公开定理与引理通过索引、总入口和历史核对。编号反例共 27 个。主库含总入口 45 个模块、示例 2 个、测试 33 个均通过 Lean 内核重放。独立下游 `Tank` 构建和重放通过。使用指南中的新增示例已独立编译，架构依赖、文档链接、整改进度及 `Roadmap.lean --check` 核对通过。

<a id="attainment-verification"></a>

### 输入极值与实际控制 · 本地复验记录（2026-12-15）

- **闭非紧输入集**　审查报告第 9 页的 $U=\{(a,c):a,c\ge0,\ ac\ge1\}$ [非空且闭](../Tests/Counterexamples/Unattained.lean#L25)，[不紧](../Tests/Counterexamples/Unattained.lean#L43)。已将 $\dot x=-x-a$ 代入[控制仿射系统](../Tests/Counterexamples/Unattained.lean#L49)，机证了两条行值公式和完整的定义 2.3、2.4 证书。
- **达到阈值的困难**　[反例二十八](../Tests/Counterexamples/Unattained.lean#L95)对每个安全点证明 CBF 上确界为零，安全输入集为空。[反例二十九](../Tests/Counterexamples/Unattained.lean#L119)在 $x<0$ 时证明 CLF 下确界为零，硬下降输入集为空。$x\ge0$ 时[全部允许输入满足 CLF 行](../Tests/Counterexamples/Unattained.lean#L127)。
- **紧集对照**　新增 [CBF-011](TheoremIndex.md#cbf-011) 和 [CLF-005](TheoremIndex.md#clf-005)。把允许输入改为 $a\in[0,1]$ 时，分别验证了[最大值](../Tests/Attainment.lean#L56)、[最小值](../Tests/Attainment.lean#L65)和[逐点可行性](../Tests/Attainment.lean#L100)。[QP-008](../ILeanSafeAutonomyCBF/Synthesis/CBFQP.lean#L113) 复用 CBF-011，保留原类型和紧盒假设。单行取值不保证两行联合可行或反馈正则。
- **验证**　`lake build`、`lake test` 通过。公理审查覆盖 83 个模块、1,377 个声明。全部 155 条公开定理与引理通过索引、总入口和编号历史检查。编号反例共 29 个。主库含总入口 46 个模块、示例 2 个、测试 35 个均通过 Lean 内核重放。独立下游 `Tank` 构建和重放通过。使用指南新增示例已独立编译，架构依赖、文档链接、整改计数及 `Roadmap.lean --check` 核对通过。

<a id="jumping-feedback-verification"></a>

### 逐点唯一性与反馈正则性 · 本地复验记录（2026-12-15）

- **模型与证书**　[反例三十](Assumptions.md#case-30)把报告第 12 页的例子接入 `OCP.CBFData`，使用二维欧氏输入盒，验证了[动力学与约束](../Tests/Counterexamples/JumpingFeedback.lean#L75)、[平方代价](../Tests/Counterexamples/JumpingFeedback.lean#L101)、[CBF 证书](../Tests/Counterexamples/JumpingFeedback.lean#L129)及[CLF 证书](../Tests/Counterexamples/JumpingFeedback.lean#L139)。
- **最优解**　对任意实状态 $y$，[显式选择](../Tests/Counterexamples/JumpingFeedback.lean#L184)满足两行，最优松弛为零。[QP-010 调用](../Tests/Counterexamples/JumpingFeedback.lean#L198)给出唯一性。$y<1$、$y=1$、$y>1$ 时的唯一最优输入依次为 $(1,-1)$、$(1,0)$、$(1,1)$。
- **跳变与安全性**　[FB-001 调用](../Tests/Counterexamples/JumpingFeedback.lean#L211)给出可行反馈。任何可行反馈都在安全内点 $y=1$ [不连续](../Tests/Counterexamples/JumpingFeedback.lean#L242)，缺少 FB-002 所需的局部 Lipschitz 性。对照[具有正则性证明的调用](../Tests/Counterexamples/OptimalRelaxation.lean#L249)。本例最优反馈的闭环速度化为 $-y$，[前向完备性和前向不变性](../Tests/Counterexamples/JumpingFeedback.lean#L271)可独立证明。
- **验证**　`lake build`、`lake test` 通过，公理审查覆盖 84 个模块、1,437 个声明。全部 155 条公开定理与引理通过索引、总入口和历史检查。该反例仅用于测试，主库接口不变，编号反例共 30 个。主库含总入口 46 个模块、示例 2 个、测试 36 个均通过 Lean 内核重放。独立下游 `Tank` 构建和重放通过。使用指南中的反馈调用示例已独立编译，文档链接、整改计数及 `Roadmap.lean --check` 核对通过。

<a id="horizon-verification"></a>

### 逐点最优与全程代价 · 本地复验记录（2026-12-15）

- **基线**　[P2-01 至 P2-04 检查点](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/666cdd37c00fa3e1db957a0ac7326b7f400af9a1)已通过 [PR #9](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/9) 合并。P2-05 在此基础上扩展反例十五，报告第 13 页的手算公式、严格上界和非最优性均已机证。
- **比较范围**　初值 $1$、目标 $0$、时域 $[0,1]$。沿[逐点最优反馈](../Tests/Counterexamples/OptimalRelaxation.lean#L278)和[零松弛反馈](../Tests/Counterexamples/OptimalRelaxation.lean#L282)分别验证两套可行性，再检查两种目标的可积性，见[恒定轨迹](../Tests/Counterexamples/OptimalRelaxation.lean#L285)与[衰减轨迹](../Tests/Counterexamples/OptimalRelaxation.lean#L338)。
- **代价**　[精确积分](../Tests/Counterexamples/OptimalRelaxation.lean#L305)得到对照轨迹的控制代价 $A$。[式 (2.17)](../Tests/Counterexamples/OptimalRelaxation.lean#L354) 包含终端项，$A+e^{-2}<37/6<17$。[式 (2.20)](../Tests/Counterexamples/OptimalRelaxation.lean#L360) 包含松弛项，$A<31/6<20$。[`pointwise_not_horizon_optimal`](../Tests/Counterexamples/OptimalRelaxation.lean#L366) 分别否定两个全程最优性命题。未求最优值或一般近似比。
- **复验**　`lake build` 和 `lake test` 通过，公理审查覆盖 84 个模块、1,465 个声明。主库含总入口 46 个模块、示例 2 个、测试 36 个均通过 Lean 内核重放。独立下游 `Tank` 构建和重放通过。155 条公开定理与引理通过索引、总入口及编号历史检查。新增证明位于私有测试，沿用原有 30 个反例编号。文档链接、整改计数和 `Roadmap.lean --check` 核对通过。

<a id="call-verification"></a>

### 具名调用与独立下游 · 本地复验记录（2026-12-15）

报告第 18 页以名称检索初筛公开接口。以下四个测试直接对编号所指的定理传入实参，并由 Lean 核对所得结论。总入口可见性仍由 `lake test` 单独检查。

| 编号 | 调用测试 | 验证范围 |
| --- | --- | --- |
| [STAB-001](TheoremIndex.md#stab-001) | [`zero_initial_solution`](../Tests/Chapter2.lean#L102) | 单积分器取 $u=-x$，由前向完备性取得零初值解，再用 `eq_zero` 证明其恒为零。 |
| [CON-015](TheoremIndex.md#con-015) | [`compact_flat_box`](../Tests/Pointwise.lean#L169) | `isCompact_euclidean` 证明 $[-1,1]\times\{0\}$ 紧。[反例三十](../Tests/Counterexamples/JumpingFeedback.lean#L198)另有最优解唯一性证明中的实际调用。 |
| [OPT-001](TheoremIndex.md#opt-001) | [`continuous_negative_weight`](../Tests/Pointwise.lean#L174) | `continuous_quadraticCost` 取二维输入、$p=-1$，检验连续性本身无需非负权。此权重不用于式 (2.21) 的优化实例。 |
| [OCP-010](TheoremIndex.md#ocp-010) | [`target_minimum`](../Tests/OptimalControl.lean#L109) | 非零目标 $1$ 上用 `V_eq_zero_iff` 和 `V_nonneg` 得到对任意 $z$ 都有 $V(1)\le V(z)$。 |

**独立下游**　[`Tank.Sampled`](LibraryUsage.md#tank-sampled) 只导入主库总入口。[逐点唯一性](../integration/Downstream/Tank.lean#L96)、[实际保持执行](../integration/Downstream/Tank.lean#L163)和[采样状态上的最优性](../integration/Downstream/Tank.lean#L208)使用同一个水箱模型。首段内部的 [CBF 行取负值](../integration/Downstream/Tank.lean#L199)，[水位非负](../integration/Downstream/Tank.lean#L187)由显式分段解与时钟覆盖证明。该结果限于初值和采样周期都为 $1$ 的执行。

**复验**　`lake build`、`lake test` 通过，公理审查覆盖 84 个模块、1,469 个声明。155 条公开定理与引理通过总入口、索引及历史检查。主库含总入口 46 个模块、示例 2 个和测试 36 个通过内核重放。独立下游 `Tank` 单独构建和重放通过。沿用原有 30 个反例编号。文档链接、整改计数和 `Roadmap.lean --check` 已核对。

<a id="sampled-integrator-verification"></a>

### 精确采样周期界的归属 · 本地复验记录（2026-12-15）

**归属决定**　将 [`Examples.SampledIntegrator`](../Examples/SampledIntegrator.lean) 作为可单独导入的示例。分段解、唯一性和周期判据可供其他文件复用，同时依赖 $\dot x=u$、$U=\mathbb R$、安全集 $[0,\infty)$、固定正周期 $T$ 与保持命令 $u_n=-x(nT)$。这些模型条件决定了阈值，故主库总入口及编号历史保持不变。[反例十七](../Tests/Counterexamples/SampledData.lean#L123)和[反例十八](../Tests/Counterexamples/SampledData.lean#L194)继续在测试中独立验证有界输入。

| 结论 | 机证与调用 |
| --- | --- |
| 每个初值都有执行，任意符合模型的执行都满足逐段仿射公式 | [`held`](../Examples/SampledIntegrator.lean#L64)、[`sampled`](../Examples/SampledIntegrator.lean#L74)、[`initial`](../Examples/SampledIntegrator.lean#L56) 和 [`formula`](../Examples/SampledIntegrator.lean#L97) |
| 固定初值 $z_0\ge0$，全程安全当且仅当 $z_0=0$ 或 $T\le1$ | [`safe_iff`](../Examples/SampledIntegrator.lean#L171) 与 [`zero_stays_zero`](../Examples/SampledIntegrator.lean#L130)。[长周期回归](../Tests/Counterexamples/SampledData.lean#L31)同时检验零解和统一保证失效。 |
| 对全部非负初值，精确条件为 $0<T\le1$ | [`safe_period_iff`](../Examples/SampledIntegrator.lean#L180) 显式要求 $T>0$。[首次更新](../Examples/SampledIntegrator.lean#L120)时 $x(T)=(1-T)z_0$。测试覆盖[短周期](../Tests/Counterexamples/SampledData.lean#L27)、[临界周期](../Tests/Counterexamples/SampledData.lean#L44)和[长周期正初值越界](../Tests/Counterexamples/SampledData.lean#L37)。 |

**复验**　[使用指南的调用代码](LibraryUsage.md#sampled-integrator)只导入新示例，已在本仓库与本地独立下游环境编译。另验仅导入主库时，通用采样判据可见，模型专用判据未导出。`lake build`、`lake test` 通过，公理审查覆盖 85 个模块、1,475 个声明。主库含总入口 46 个模块、示例 3 个、测试 36 个均通过 Lean 内核重放。独立下游 `Tank` 构建和重放通过。155 条公开定理与引理及 30 个编号反例保持不变。索引、编号历史、文档链接和路线计数均已核对。

<a id="release-verification"></a>

### 工具链升级与项目发布 · 本地复验记录（2026-12-15）

**处理决定**　移除监听 `lean-toolchain` 推送并启用写入的自动发布任务。替换为[手动只读预检](../.github/workflows/release-check.yml)，只申请源码及 Actions 的读取权限。按[发布说明](Release.md)将正式标签和 Release 留给经授权的维护者单独创建。预检本身没有发布步骤。

**版本核对**　[脚本](../.github/scripts/check_release.py)绑定默认分支完整提交号，核对 Lake 顶层版本、最新正式变更记录、上一正式标签、追加式定理历史和同一提交的主分支推送 CI。以 [`666cdd3`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/666cdd37c00fa3e1db957a0ac7326b7f400af9a1) 为本地复验基线，`v0.1.0` 仍指向 `b2a4970`，23 条历史保持原样，新增的 132 条 `v0.2.0-dev` 事件保留开发标记。Lake 仍为 `0.1.0`，预检拒绝将该提交作为 `v0.2.0` 发布。

**无写权限演练**　[13 项离线测试](../.github/scripts/test_release_check.py)通过。单独改变工具链不会触发发布预检，手动提供工具链版本、旧标签或不一致的项目版本也无法通过。演练覆盖正确候选、错误提交、非祖先标签、旧历史改写、未完成和失败的 CI。

**GitHub 复验（2026-12-15）**　[PR #9](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/9) 完成 P2-01 至 P2-04。[PR #10](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/10) 合入 P2-05 至 P2-08，形成 P2 检查点 [`5f10594`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/5f1059484325c9cfd6cbd50758763903ee080710)。[分支推送](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/49566471347)、[PR](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/49566559119) 和[主分支推送](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/49567630659)的 `build` 与 `release-check-tests` 均成功。[主分支测试日志](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/49567630659/job/152624122870)确认 13 项全部通过。

[手动负向测试](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/49568736726)在同一提交上使用已有标签 `v0.1.0`，日志明确给出 `Tag must be newer than v0.1.0`。该次运行按预期在版本检查处失败，验证了重复标签拦截。另在本地用预检脚本的 `check_ci` 读取 GitHub 实际数据。CI 运行期间，脚本拒绝放行。两项任务通过后，脚本接受了同一提交的成功记录。正式候选版本的完整预检仍需在准备新版本时运行。远端标签及 Release 均保持原样。

**回归**　主库构建、公理审查、155 条公开定理与引理的索引及历史检查通过。共 85 个模块、1,475 个声明通过审查，主库、示例、测试和独立下游 `Tank` 均通过内核重放。主库、工具链、项目版本及定理历史未因本项变动。

<a id="p3"></a>

## P3 · 文档与注释

| 编号与状态 | 问题与现有证据 | 整改及验收标准 | 新增成果与复验 |
| --- | --- | --- | --- |
| <a id="p3-01"></a>P3-01 已验收 | 第 19 页。审查时的使用说明将已公开的仓库写成私有仓库。 | 按公开读取和受限写入分别说明，验证公开依赖读取路径。 | 已修订[跨项目使用说明](LibraryUsage.md#public-dependency)，通过[两个版本的下游验证](#public-read-verification)。 |
| <a id="p3-02"></a>P3-02 已验收 | 第 19 页。审查基线中有 8 项只写了成果和文件，缺少显式声明名。 | 按审查基线补齐声明或编号，逐项检查定位。说明路线和索引检查各自覆盖的链接。 | 已完成[逐项复验](#roadmap-verification)，修订[清单更新方法](BookMap.md#evidence)及[本地验证说明](../README.md#本地验证)。 |
| <a id="p3-03"></a>P3-03 已验收 | 第 9 页。原注释遗漏了 $0\notin D$ 时仍须核对 $\alpha(0)=0$。 | 限定“区间外取值无关”的前提。用 $0\notin D$ 且两函数只在零点不同的情形复核注释。 | 已修正 [`ClassKOn` 注释](../ILeanSafeAutonomyCBF/Foundations/ClassK.lean#L16)，通过[两项 Lean 边界测试](#class-k-verification)。 |

<a id="public-read-verification"></a>

### P3-01 · 公开依赖读取复验（2026-12-15）

在临时下游 Lake 项目中使用空白 Git 用户配置，禁用系统配置、凭据助手和交互登录。先通过 HTTPS 匿名执行 `git ls-remote`，核对主分支、附注标签及其指向的提交。再按[版本选择表](LibraryUsage.md#public-dependency)运行 `lake update iLean_safeAutonomyCBF`，核对下游锁文件的 Git 地址、输入版本、解析提交与实际签出。

| 下游依赖 | 解析与签出 | Lean 4 验证 |
| --- | --- | --- |
| 首发标签 `v0.1.0` | [`b2a4970`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/b2a4970ccb94db99be8af383ce5040413f3b1093) | 构建主库，验证[三条定理查询](LibraryUsage.md#reuse)及[组合证明](../Examples/SafeAndConvergent.lean)。 |
| P2 完整提交号 | [`5f10594`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/5f1059484325c9cfd6cbd50758763903ee080710) | 在同一下游切换版本，重新构建主库，验证三条查询及[水箱示例](../integration/Downstream/Tank.lean)，含 [`Tank.Sampled`](LibraryUsage.md#tank-sampled)。 |

**验证范围**　两个版本均通过。CBF 源码来自公开 Git 依赖，未用本地主库的路径或编译产物。9 个第三方依赖的版本与锁文件一致，构建时复用本机 Mathlib 等依赖缓存。此次验证覆盖匿名获取本库和调用公开接口，未测试无缓存下载所有第三方依赖，也未尝试匿名写入。向上游推送仍需授权，合并遵循主分支保护规则。

<a id="roadmap-verification"></a>

### P3-02 · 路线清单的声明与链接复验（2026-12-15）

按报告第 19 页列出的[基线行号](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/blob/54b307b8b6274b375af181e296288e228df42267/docs/BookMap.md#L29-L92)，用各阶段内的勾选顺序对应现行任务。下表的行号固定指向 `54b307b`。第 2 章的路线清单仍有 19 个验收任务。

| 基线行 | 现行路线与任务 | 核对结果 |
| ---: | --- | --- |
| 29 | [第 1 项 · 恒等函数](BookMap.md#step-1) | `id_classKOn` 和 `id_extended` 分别用于[直接构造](../Tests/Chapter2.lean#L18)和[调用限制引理](../Tests/Chapter2.lean#L20)。两行均为匿名 `example`。 |
| 46 | [第 3 项 · 动力学](BookMap.md#step-3) | `ControlAffineSystem`、`closedLoop`、`lieF`、`lieG` 分别定位到定义。 |
| 57 | [第 4 项 · 边界与正则性](BookMap.md#step-4) | INV-004 为正则边界充分判据，DYN-001 给出闭环的局部 Lipschitz 性。 |
| 79 | [第 6 项 · 指数稳定性](BookMap.md#step-6) | 区分反馈版与时间输入版。STAB-001、STAB-002 讨论已有解，STAB-003 另需前向完备性。 |
| 89 | [第 7 项 · 式 (2.17)–(2.20)](BookMap.md#step-7) | OCP-007 保留同一状态与输入，OCP-008 给出问题层面的可行性蕴涵。 |
| 90 | [第 7 项 · 式 (2.21)](BookMap.md#step-7) | `PointProblem.Feasible` 与 `PointProblem.IsOptimal` 分开定位，QP-001 要求三项约束共用一个输入。 |
| 91 | [第 7 项 · 可行反馈](BookMap.md#step-7) | FB-002 给出安全性。FB-007 的跟踪结论还要求有限维、沿解松弛趋零等条件。 |
| 92 | [第 7 项 · 采样与保持](BookMap.md#step-7) | `safe_period_iff` 位于示例模块，`sampled_not_safe` 位于反例测试，二者的输入范围不同。 |

**复验方法**　用临时检查程序读取 Lean 编译结果中的声明名、模块及声明起始行，核对上述 8 项的 27 个具名源码链接。另查 2 个匿名测试的原文和实际调用，逐一沿 17 个定理编号核对索引锚点、声明全名及源码位置。其余 11 项勾选内容未变。

**检查范围实测**　在临时副本中分别引入错误。将清单中的 Lean 文件改为不存在的路径时，[路线脚本](../scripts/Roadmap.lean)报错。仅改错清单中的行号或定理编号时，路线检查仍通过。将定理索引中 [FND-001](TheoremIndex.md#fnd-001) 的“Lean 声明”链接改为错误行号时，[索引脚本](../scripts/CheckAxioms.lean)拒绝该条目，并指出正确位置为 [`ClassK.lean` 第 30 行](../ILeanSafeAutonomyCBF/Foundations/ClassK.lean#L30)。后续更新仍需按[链接复核方法](BookMap.md#evidence)检查清单与索引是否对应。

**回归**　实际工作区的路线同步、主库构建和 `lake test` 均通过。85 个模块、1,475 个声明通过公理审查，155 条公开定理与引理通过索引、总入口及编号历史检查。主库、示例、测试与独立下游 `Tank` 均通过 Lean 内核重放。

<a id="class-k-verification"></a>

### P3-03 · 一般集合上的零点条件（2026-12-15）

**修正范围**　[`ClassKOn α D`](../ILeanSafeAutonomyCBF/Foundations/ClassK.lean#L16) 的 Lipschitz 性和严格递增性只约束 $D$，第三个字段始终要求 $\alpha(0)=0$。主库仅修正注释，三个字段及其类型保持原样。

**正向验证**　[`classKOn_congr`](../Tests/Chapter2.lean#L111) 证明，若 $\alpha$ 与 $\beta$ 在 $D\cup\{0\}$ 上相等，则 `ClassKOn α D` 与 `ClassKOn β D` 等价。证明沿用相同的 Lipschitz 常数，逐点转移严格递增性，并单独核对零点。

**边界验证**　[`classKOn_zero_outside`](../Tests/Chapter2.lean#L125) 对任意 $0\notin D$ 成立。取 $\alpha(x)=x$，只把零点改为 $\beta(0)=1$，其余位置保持 $\beta(x)=x$。两函数在 $D$ 上相等，均严格递增且满足常数为 $1$ 的 Lipschitz 界。此时 `ClassKOn α D` 成立，`ClassKOn β D` 因零点取值而失败。

**适用范围**　定义 2.1 的普通类和扩展类所用区间均含零，原书结论不受这处注释修正影响。两项证明保存在测试模块中，验证项目的一般谓词，沿用 30 个编号反例和 155 条公开定理与引理。详见[数学假设清单](Assumptions.md#class-k-zero)。

**本地复验**　`lake build`、`lake test` 和路线同步检查通过。公理审查覆盖 85 个模块、1,477 个声明，新增两条均为测试模块私有定理。公开定理的索引、导出和编号历史检查通过。主库、示例、测试与独立下游 `Tank` 均通过 Lean 内核重放。此次验收完成了原报告列出的 15 项整改，整章复审和版本发布条件核对另行进行。

<a id="final-review"></a>

## 最终复审与正式发布

**复审基线**　[PR #11](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/11) 合并后，[主分支 CI](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/49578565128) 通过。[最终复审报告](第2章_最终复审与版本发布条件核查_91edd49.pdf)记录了 [`91edd49`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/91edd4980c509e8ee6bf5263a23c917f732d9078) 的数学、工程和版本核查结果。复审未发现新增 P0 至 P2 问题，未单独形式化的内容仍按[原书覆盖表](Chapter2Coverage.md#decisions)列示。

**补充文字建议**　复审报告第 2 页的 P3 建议已落实到[注 2.2](Chapter2Coverage.md#remarks)。根据 [`safeInputs`](../ILeanSafeAutonomyCBF/CBF/Basic.lean#L42)，当 $L_g b(x)=0$ 时，常数项的符号决定该行允许全部输入还是不允许任何输入。此处只讨论单条 CBF 约束。修订不改变 Lean 声明，也不另计入原审查的 15 项。

**正式发布**　报告第 9 页的两项缺口对应复审基线。[PR #12](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/12) 已对齐 [Lake 版本](../lakefile.toml)与 [`v0.2.0` 变更说明](../CHANGELOG.md)，保留[定理历史](TheoremHistory.tsv)的开发标记。合并提交 [`b9c2037`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/b9c20371d8313f1d5cbcdbe2fb20682b1b81d377) 通过主分支 CI 和发布预检后，已于 2026 年 12 月 16 日以 `v0.2.0` 发布。见[发布验证记录](Release.md#v0-2-0)。

<a id="update"></a>

## 进度更新规则

- 每项以报告编号为准，依次记录“待处理、进行中、已验收”。只有达到该行标准才计入已验收。若结论或测试失效，恢复待处理并说明原因。P0 无发现，不虚设已验收项。
- 验收时填入实际声明或测试名称、源码链接、验证结果和适用限制。纯文档项写明核对依据。若决定不实现某项扩展，记录理由与适用范围。涉及原书覆盖时同步修订[覆盖表](Chapter2Coverage.md)。
- 在同一次修改中更新本页顶部、[首页整改进度](../README.md#chapter2-review)及下一项。全书路线只统计 [BookMap](BookMap.md#update) 的原有验收任务。运行 `lean --run scripts/Roadmap.lean --check` 后，另行核对两处整改数字。
- 完成已列整改后，复审第 2 章并核对版本发布条件。发布和后续章节按独立任务处理。

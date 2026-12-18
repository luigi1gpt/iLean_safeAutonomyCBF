# 第 4 章审查整改清单

[项目首页](../README.md#chapter4-review) · [初审报告](第4章_可行性保证理论库只读审查报告_5d70dc5.pdf) · [第 4 章覆盖表](Chapter4Coverage.md) · [原书路线](BookMap.md#step-9) · [P1-01](#p1-01) · [P1-02](#p1-02) · [P1-03](#p1-03) · [P1 联合验收](#p1) · [P2-01](#p2-01) · [P2-02](#p2-02) · [P2-03](#p2-03) · [P2-04](#p2-04) · [P2-05](#p2-05) · [前五项 P2 联合验收](#p2-first)

**已验收 8 / 15 项。** 初审没有 P0 项。三项 P1、P2-01 至 P2-05 已分批联合验收，尚余 P2 四项、P3 三项。第 4 章原书路线 3/3 与整改分开计数。稳定版仍为 [v0.3.0](Release.md#v0-3-0)。

<a id="checkpoint"></a>

## 只读审查检查点

审查基线 [5d70dc5](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/tree/5d70dc5a2b032ad0a1d408b62b9462d3d2a946f1)。[PR #33](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/33) 仅新增 26 页中文报告，合并至 [836dd73](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/836dd73f6b57fe2d0796fceab14e8aaaa427bad1)。[分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50348138324)、[合并请求](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50348204768)和[主分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50350079086)的 `build` 与 `release-check-tests` 均通过。以下整改从该检查点开始，验证记录单列。

## 整改范围

编号及验收目标按初审报告第 3–4 页登记。只有证据齐备的项目计入完成数，候选反例经验证后再编号。

| 编号 | 核查目标 | 状态 |
| --- | --- | --- |
| [P1-01](#p1-01) | 区分代数候选与经典候选，验证实际导数和折点模型 | 已联合验收 |
| [P1-02](#p1-02) | 同一初值下逐点共同输入与整段轨迹存在，含有限逃逸检验 | 已联合验收 |
| [P1-03](#p1-03) | 表 4.1 五组增益下最优输入保持的多步可行性与安全性 | 已联合验收 |
| [P2-01](#p2-01) | 空域、非开域以及候选函数延拓的语义 | 已联合验收 |
| [P2-02](#p2-02) | 输入系数变号时的光滑可行下界 | 已联合验收 |
| [P2-03](#p2-03) | 保持时长、控制和实际轨迹的对应关系 | 已联合验收 |
| [P2-04](#p2-04) | 由保持条件独立推出终点可行性 | 已联合验收 |
| [P2-05](#p2-05) | 式 (4.27) 直接分支缩小控制区间与冲突的实例 | 已联合验收 |
| P2-06 | 保守辅助障碍的证书范围与边界行为 | 待处理 |
| P2-07 | 式 (4.37) 物理最优控制下有限步误差与目标触达 | 待处理 |
| P2-08 | 制动距离行的真实保持段与后继冲突 | 待处理 |
| P2-09 | 同初值、同时域下积分代价与逐点最优性 | 待处理 |
| P3-01 | 两秒算例的终点与下一段求解时刻 | 待处理 |
| P3-02 | 力、归一化加速度与图 4.8 读数 | 待处理 |
| P3-03 | 章节覆盖回链和架构比对的持续检查 | 待处理 |

<a id="p1-01"></a>

## P1-01 · 给候选函数补充经典导数条件

**验收结论。** 审查报告第 12 页的折点模型已验证为[反例 69](Assumptions.md#candidate-kink-69)。它说明即使原 CBF 和两项 K 类增益均合格，代数残差非负仍可能与实际导数计算矛盾。原有 [FEAS-010](TheoremIndex.md#feas-010) 和 [FEAS-011](TheoremIndex.md#feas-011) 各自的光滑性前提保持有效。

| 检查内容 | 证据与适用范围 |
| --- | --- |
| 保留原接口 | [`IsCandidateOn`](../ILeanSafeAutonomyCBF/Feasibility/Barrier.lean#L43) 继续表达代数恒等式和输入依赖分支，原有调用无需迁移。 |
| 构造经典证书 | [`IsClassicalCandidateOn`](../ILeanSafeAutonomyCBF/Feasibility/Barrier.lean#L105) 加入 $b$ 和 $B$ 的逐点环境可微性。[FEAS-059](TheoremIndex.md#feas-059) 给出从各组成项构造证书的充分条件。 |
| 还原实际导数 | [FEAS-060](TheoremIndex.md#feas-060) 对同一闭环解、同一时刻和输入证明两式。[FEAS-062](TheoremIndex.md#feas-062) 在非退化区间上把残差行等价地写成两个导数裕度的比较。 |
| 沿解安全性 | [FEAS-061](TheoremIndex.md#feas-061) 在两项初值、增益符号及实际行条件下保持两级非负，并返回原行的合法参考输入。 |
| 反向检验 | [折点模型](../Tests/Counterexamples/CandidateKink.lean#L152)在全空间通过代数检查，$x=1$ 处无法取得经典证书。输入 $1$ 通过原行和残差行，辅助行代数值 $3/2$，沿解右导数为 $-2$，代入后辅助行值 $-1/2$。 |
| 正向检验 | [直接候选](../Tests/ClassicalCandidate.lean#L28)的实际控制为 $1$，参考输入为 $-1$，在 $[0,1/2]$ 上两行相等且非负。[下游状态候选](../integration/Downstream/IntegralDemo/Feasibility.lean#L113)从总入口调用四条定理，独立验证式 (4.16)。 |

**适用边界。** 结果以给定闭环解为前提。实际输入属于物理输入集、单独的状态候选行以及解的存在性均须分别核查。退化区间可表达 `HasDerivWithinAt`，不能推出导数数值唯一。空域和函数延拓另列 P2-01。详见[数学推导](Chapter4Coverage.md#classical-candidate)与[调用步骤](LibraryUsage.md#classical-candidate)。

### 本地复验

- `lake --no-cache build` 和 `lake --no-cache build Checks` 均通过。以 `836dd73` 和 `v0.3.0` 分别作为历史基线运行 `lake --no-cache test`，均通过。公理审计覆盖 288 个模块、6,224 项声明（含自动生成项）。[索引](TheoremIndex.md#feas-059)、总入口和[编号历史](TheoremHistory.tsv)均为 487 条。新增编号沿用 `v0.4.0-dev`，项目版本未变。
- [独立下游](LibraryUsage.md#downstream-examples)按本地路径依赖构建通过。对四条主库定理、反例总声明、光滑正例三条声明及下游四条调用单独执行 `#print axioms`，仅见 `propext`、`Classical.choice`、`Quot.sound`。
- `leanchecker` 内核重放逐个核对源码清单。主库 102 个模块（含总入口）、示例 46 个、测试 140 个及独立下游 10 个全部通过，共 298 个模块。第 4 章 105 条公开定理与引理的索引来源和覆盖表同节回链逐项一致。
- [使用指南](LibraryUsage.md#classical-candidate)的单独导入示例以警告视作错误的设置通过编译。13 项离线发布检查测试通过。路线检查仍为 9/15，初审整改不推进原书路线。后续每项均应将数学依据、适用边界、正反例、公开接口及验证结果分别记录。

<a id="p1-02"></a>

## P1-02 · 共同输入与整段轨迹存在性

**结论。** 初审报告第 13 页的有限时间逃逸模型已独立登记为[反例 70](Assumptions.md#candidate-escape-70)。原始 OCP 可行、初始共同可行、逐点有共同反馈、辅助控制有全时域解，仍不足以推出式 (2.20) 或 (4.17) 可行。决定性要求是有控制能在同一条解上实现全部硬约束，并覆盖给定时域。

| 步骤 | 核查结果 |
| --- | --- |
| 1 · 基线 | 以 `836dd73` 为整改基线，保留 P1-01 原有声明、正例、反例 69、下游调用和编号历史。 |
| 2 · 量词 | 复核定理 4.2、4.3 及式 (2.20)、(4.17)。[FEAS-063](TheoremIndex.md#feas-063) 给出删行蕴含，[FEAS-064](TheoremIndex.md#feas-064) 给出存在整段解的精确判据。 |
| 3 · 模型 | [二维控制仿射系统](../Tests/Counterexamples/CandidateEscapeModel.lean#L38)具备局部 Lipschitz 动力学，原障碍、辅助障碍有 CBF 证书，候选满足经典可微性。 |
| 4 · 正向前提 | 同一初值 $(1,1)$ 下，[实际控制](../Tests/Counterexamples/CandidateEscapeAux.lean#L112)在整个非负半轴满足辅助行、候选行及输入界，原始 OCP 可行。初始原行成立，安全域内[每一点都有共同输入](../Tests/Counterexamples/CandidateEscape.lean#L93)。 |
| 5 · 排除全段解 | 假设任一合法输入在 $[0,1/2]$ 全程满足原行，则 $y\ge1$ 且 $1/y(1/2)\le-1/4$，见[解析证明](../Tests/Counterexamples/CandidateEscapeBound.lean#L59)和[总声明](../Tests/Counterexamples/CandidateEscape.lean#L185)。[FEAS-065](TheoremIndex.md#feas-065) 验证该例附加行冗余。 |
| 6 · 修正条件 | [共同反馈](../Tests/Counterexamples/CandidateEscape.lean#L135)不满足前向完备性，[顶点解](../Tests/Counterexamples/CandidateEscape.lean#L145)不满足整段留域存在性。零输入在 $1/48$ 逃逸，但在[所有更短的正时域](../Tests/Counterexamples/CandidateEscape.lean#L175)上可行。[FEAS-066](TheoremIndex.md#feas-066) 给出前向完备时的充分条件。 |
| 7 · 复用 | [独立下游](LibraryUsage.md#realized-input)在同一单积分器上对任意正时域调用 FEAS-022、023、063–066，分别验证共同反馈和指定顶点解。 |
| 8 · 工程验收 | 见下方记录。新增对象、数学范围及限制见[章节覆盖表](Chapter4Coverage.md#realized-input)。 |

**适用边界。** 零输入的发散时间只属于这条轨迹。整段不可能性证明针对 $T=1/2$ 的所有合法控制，不指定其他输入的逃逸时刻。前向完备是充分条件，在给定有限时域上可用已存在的留域解替代。未推导最优解存在性。

### P1-02 本地复验

- 主库与 `Checks` 构建通过。分别以 `836dd73`、`v0.3.0` 为历史基线执行 `lake --no-cache test`，公理审计均覆盖 292 个模块、6,362 项声明（含自动生成项）。索引、总入口、历史均通过 491 条公开定理与引理的检查。
- 独立下游按本地路径重新构建。单独核查新增四条主库定理、反例相关 12 项声明及六条下游调用的公理，只见 `propext`、`Classical.choice`、`Quot.sound`。[使用指南](LibraryUsage.md#realized-input)的最小调用单独编译通过。13 项离线发布检查测试通过。
- `leanchecker` 逐模块重放主库 102 个（含总入口）、示例 46 个、测试 144 个及独立下游 10 个，共 302 个模块，与各目录源码清单完全一致。第 4 章 109 条公开结果的索引来源与覆盖表同节回链逐项吻合。路线检查仍为 9/15，主库模块依赖图未变。
- P1-01 的 Lean 声明及证明正文与整改前保存的副本一致。既有 FEAS-059–062 编号和指纹未改。本轮为本地验收，三项 P1 完成后再统一同步 GitHub。

<a id="p1-03"></a>

## P1-03 · 最优采样的递归可行性与采样间安全性

**验收结论。** 表 4.1 的车辆与初始状态、修正力界并带候选行的物理 QP、固定增益和 0.1 秒零阶保持下，存在可无限逐步求解的执行。每一条这样的执行均在任意非负时刻满足车距、高阶安全条件、候选速度界和重新求解的可行性。见[证明过程与条件](Chapter4Coverage.md#optimal-holds)。

| 步骤 | 核查结果 |
| --- | --- |
| 1 · 基线 | 从 `836dd73` 开始，保留 P1-01、P1-02 的 Lean 文件、编号及验证材料。对照初审报告和图 4.5–4.8，区分一般充分条件、首步正例和最优执行。 |
| 2 · 反例 | [反例 71](Assumptions.md#hold-conservative-71)取 $(p_1,p_2)=(1,2)$、$(v,z)=(19.776,100)$。候选行取等号，恒力保持全程安全且唯一最优，任何速率界均不能通过 `HoldCheck`。 |
| 3 · 选择规则 | [物理 QP](../Examples/ACCOptimalForce.lean#L23)不加新的硬行。由最优性给出加速度上界与不制动条件，沿用原罚权。只保持力，每步重新选择完整决策。 |
| 4 · 实际动力学 | [恒力解](../Examples/ACCOptimalFlow.lean#L103)满足加速度保号和幅度估计，保留随车速变化的阻力。 |
| 5 · 速度域 | [段内速度](../Examples/ACCOptimalSpeed.lean#L27)保持在 $[6,24)$，候选值非负，目标速度误差至少为采样点误差的一半。 |
| 6 · 两层安全 | [距离估计](../Examples/ACCOptimalLevels.lean#L62)给出 $z\ge10$ 与 $\psi_1(t)\ge0.44\psi_1(t_n)$，包括两个端点。 |
| 7 · 重新求解 | [精确裕度](../Examples/ACCOptimalMargin.lean#L119)在闭段上非负，结合速度界和正松弛罚权，任意时刻若重新求解均有唯一最优决策。 |
| 8 · 后继与递推 | [后继存在](../Examples/ACCOptimalExecution.lean#L98)、[所有最优后继留域](../Examples/ACCOptimalExecution.lean#L92)及[定义 4.1](../Examples/ACCOptimalExecution.lean#L107)均已验证。 |
| 9 · 整条执行 | [SD-029](TheoremIndex.md#sd-029)构造首尾相接的实际分段解。用[执行存在性](../Examples/ACCOptimalExecution.lean#L138)、[逐步唯一决策](../Examples/ACCOptimalExecution.lean#L166)和[全时域安全性](../Examples/ACCOptimalExecution.lean#L174)区分存在与全称结论。 |
| 10 · 实例与回归 | [五组调用](../Tests/ACCOptimalExecution.lean#L63)均核对相同的首个最优对及各自同一执行的 30 秒、60 秒闭区间和端点。[反例对照](../Tests/ACCOptimalExecution.lean#L71)保留反例 68。[独立下游](LibraryUsage.md#optimal-holds)在单积分器上复用通用构造。 |

| 增益 $(p_1,p_2)$ | $[0,30]$ 及第 300 步 | $[0,60]$ 及第 600 步 | 所有 $t\ge0$ |
| --- | --- | --- | --- |
| $(1,1)$ | 通过 | 通过 | 通过 |
| $(1,2)$ | 通过 | 通过 | 通过 |
| $(2,2)$ | 通过 | 通过 | 通过 |
| $(4,4)$ | 通过 | 通过 | 通过 |
| $(1/2,1)$ | 通过 | 通过 | 通过 |

**边界。** 统一证明覆盖固定增益 $p_1\in[1/2,4]$、$p_2\in[1,4]$。反例 68 的 $(8,8)$ 不在该范围。结论不要求旧力在段内始终最优，也不涉及积分代价的全局最优性。图中其他约束组合、实际求解器误差和数值曲线未作复现。

<a id="p1"></a>

## 三项 P1 联合验收

以 [836dd73](#checkpoint) 为共同基线。新增 [FEAS-059–062](Chapter4Coverage.md#classical-candidate)、[FEAS-063–066](Chapter4Coverage.md#realized-input)、[SD-029](Chapter4Coverage.md#optimal-holds) 和反例 69–71。未改变项目版本、工具链、依赖或主库导入关系。

| 验收项 | 结果 |
| --- | --- |
| 构建与公理 | `lake --no-cache build`、`lake --no-cache build Checks` 均通过。分别以 `836dd73`、`v0.3.0` 为历史基线运行 `lake --no-cache test`，均通过 300 个模块、6,511 项声明（含自动生成项）的审计。 |
| 主库与历史 | 101 个专题模块、164 条直接依赖。492 条公开定理与引理的索引、总入口及编号历史一致。第 4 章 110 条公开结果逐项核对来源与同节回链。 |
| 内核与复用 | `leanchecker` 重放主库 102 个模块（含总入口）、示例 52 个、测试 146 个、独立下游 10 个，共 310 个。下游通过本地路径引用开发版，覆盖经典导数、整段可行及采样执行。另用 `#print axioms` 复核 SD-029、三个反例、关键估计、五组调用与下游等 22 项声明，只涉及 `propext`、`Classical.choice`、`Quot.sound`。 |
| 文档和工程 | 三项 P1 的调用片段按警告视为错误编译。原书路线仍为 9/15，初审整改 3/15。离线发布检查的 13 项测试通过。 |

**P1 检查点。** [PR #34](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/34) 已合并至 [`0aa3c6a`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/0aa3c6a4efb13cd264fcabe4dfec4a6b5d35ac5d)。[分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50365213965)、[合并请求](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50365252207)和[主分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50367193967)的 `build` 与 `release-check-tests` 均通过。该检查点不包含下列 P2 工作。

<a id="p2-01"></a>

## P2-01 · 候选函数的定义域与延拓

**结论。** 以 `0aa3c6a` 为整改基线。工作域上的同值关系足以比较残差数值。将残差写成状态函数后，用于式 (4.16) 的环境延拓必须明确。两种延拓在指定点同值时，候选仿射行完全相等的充要条件是漂移与输入两项 Lie 导数分别相等。见[逐项证明](Chapter4Coverage.md#candidate-domain)。

| 步骤 | 本地证据 |
| --- | --- |
| 1 · 核查原文与接口 | 复核原书第 40–41 页定义 4.3、式 (4.14)–(4.16) 和初审报告第 12 页。保留 [`IsCandidateOn`](../ILeanSafeAutonomyCBF/Feasibility/Barrier.lean#L43) 与 [`IsClassicalCandidateOn`](../ILeanSafeAutonomyCBF/Feasibility/Barrier.lean#L105) 的原有语义。 |
| 2 · 空域 | [FEAS-067](TheoremIndex.md#feas-067) 对照原直接分支的空真与新判据的非空要求。[测试](../Tests/CandidateDomain.lean#L27)还表明原经典证书的两个逐点可微条件不能排除空域。 |
| 3 · 三种相等 | 区分域内同值、点的环境邻域内同值和全空间相等。[FEAS-068–073](TheoremIndex.md#feas-068) 连接原判据、局部资格与指定状态延拓。 |
| 4 · 限制反例 65 | [闭半空间与开半空间](Assumptions.md#restricted-65)上的改写不满足原判据，却能指定同一状态延拓并取得局部资格，联合连续可微性已核验。沿用原模型编号。 |
| 5 · 反例 72 | [单点域](Assumptions.md#candidate-extension-72)上两种光滑延拓给出 $u\le1$ 与 $u\le1/2$，合法输入 $3/4$ 将二者区分。与原安全行相交后集合相同。 |
| 6 · 替换条件 | [FEAS-074–081](TheoremIndex.md#feas-074) 证明行相等判据、物理输入集一致、邻域、开域、唯一微分性、切向条件和定理 4.3 的状态条件转移。[坐标轴正例](../Tests/CandidateTangent.lean#L72)表明不必要求两个环境导数完全一致。 |
| 7 · 接口与下游 | [新模块](../ILeanSafeAutonomyCBF/Feasibility/CandidateDomain.lean)由总入口导出。[独立下游](../integration/Downstream/IntegralDemo/Feasibility.lean#L356)在闭半轴上验证边界替换。实际调用见[使用指南](LibraryUsage.md#candidate-domain)。 |
| 8 · 工程验收 | 见下方记录。 |

**本地验收。** 主库与 `Checks` 构建通过。以 `0aa3c6a`、`v0.3.0` 分别作为历史基线运行 `lake --no-cache test`，均通过 305 个模块、6,612 项声明（含自动生成项）的公理审计。507 条公开定理与引理均通过总入口、索引和历史检查。新增编号 FEAS-067–081。单独核查 15 条主库结果、15 条测试声明和 7 条下游声明的公理，仅见 `propext`、`Classical.choice` 和 `Quot.sound`。

`leanchecker` 重放主库 103 个模块（含总入口）、示例 52 个、测试 150 个与独立下游 10 个，共 315 个，与源码清单一致。使用指南的新增片段在库内和下游按警告视为错误编译。第 4 章 125 条公开结果均已核对索引来源与同节回链。13 项离线发布检查测试通过。原书路线仍为 9/15。

**同步范围。** 本项先在本地验收。本项纳入[前五项 P2 联合验收](#p2-first)。

<a id="p2-02"></a>

## P2-02 · 变号点处的光滑可行下界

**结论。** 在 [`0aa3c6a`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/0aa3c6a4efb13cd264fcabe4dfec4a6b5d35ac5d) 和 P2-01 本地成果上补充[九条公开结果](Chapter4Coverage.md#lower-bound)。逐点合法见证足以把下界非负转为原行可行。只有沿解传播下界时才需要用实际输入检查导数条件。输入系数变号时，既无需固定最大化输入，也无需对最大裕度求导。

| 步骤 | 本地证据 |
| --- | --- |
| 1 · 原文与缺口 | 复核原书第 43–45 页、式 (4.18)–(4.21) 与初审报告第 18 页。对称盒上的[精确裕度](TheoremIndex.md#con-033)可能有折点。原有统一极值输入接口仍然有效。 |
| 2 · 下界证书 | [`HasFeasibilityLowerBound`](../ILeanSafeAutonomyCBF/Feasibility/LowerBound.lean#L25) 要求非负缩放和逐点合法见证。[固定输入](TheoremIndex.md#feas-082)与[紧集最大值](TheoremIndex.md#feas-085)均可构造证书。 |
| 3 · 逐点推论 | [FEAS-087](TheoremIndex.md#feas-087) 从下界非负推出可行。另核对[零缩放](TheoremIndex.md#feas-084)、[负缩放和非法输入](../Tests/LowerBound.lean#L81)。 |
| 4 · 实际闭环解 | [FEAS-088](TheoremIndex.md#feas-088) 只在轨迹所经状态要求可微。[FEAS-089](TheoremIndex.md#feas-089) 给出连续可微下界的常用版本。 |
| 5 · 一阶与高阶 | [FEAS-086](TheoremIndex.md#feas-086) 与 [FEAS-090](TheoremIndex.md#feas-090) 复用自治末行。[FEAS-083](TheoremIndex.md#feas-083) 恢复原固定极值判据。[两条回归证明](../Tests/LowerBound.lean#L24)不调用原保持定理。 |
| 6 · 穿越变号点 | [反例 63](Assumptions.md#symmetric-63) 中，线性下界适用于所有 $t\ge0$，二次下界适用于 $[0,2]$。后者在同一段上[没有固定见证](../Tests/LowerBoundCrossing.lean#L82)，实际输入始终为 $(0,-1)$。 |
| 7 · 条件与下游 | [反例 73](Assumptions.md#lower-initial-73)验证保守下界初值的重要性，并检验只在初时比较、实际输入不满足原行两种情况。[独立下游](../integration/Downstream/IntegralDemo/Comparison.lean#L142)从总入口用严格次优见证 $-3/4$，核查一阶移动轨迹及二阶平衡解。 |
| 8 · 工程验收 | 更新[定理索引](TheoremIndex.md#feas-082)、[编号历史](TheoremHistory.tsv)、[架构](Architecture.md#modules)、[使用指南](LibraryUsage.md#lower-bound)和[入库标准](TheoremAdmission.md)。逐项复核原有及新增模块。 |

**本地验证。** 主库和 `Checks` 构建通过。分别用 `0aa3c6a` 和 `v0.3.0` 作为历史基线运行 `lake --no-cache test`，均通过 309 个模块、6,690 项声明的公理审计以及 516 条公开定理与引理的索引、总入口和编号历史检查。抽查新增的 9 条公开结果、32 条测试声明和 8 条下游声明，使用的公理限于 `propext`、`Classical.choice`、`Quot.sound`。

**内核重放与复用。** `leanchecker` 重放主库 104 个模块（含总入口）、示例 52 个、测试 153 个、独立下游 10 个，合计 319 个，与源码清单逐一相符。独立工程通过本地路径构建，使用指南的示例在两端均按警告视为错误编译。第 4 章 134 条公开结果的索引来源与覆盖表回链均已核对。全书路线保持 9/15，13 项离线发布检查测试通过。

**保留与同步。** P2-01 的专题模块、测试和独立下游源码保持不变，原定理编号和历史记录完整保留。项目版本仍为 `0.3.0`，本项纳入[前五项 P2 联合验收](#p2-first)。

<a id="p2-03"></a>

## P2-03 · 保持时长、控制与实际轨迹的一致性

**结论。** 以 `0aa3c6a` 为整改基线，保留 P2-01、P2-02 的本地成果。原端点证书足以用于既有的后继判据。要认证给定的执行过程，可以直接验证该段，或在已知实际解的前提下匹配局部证书的初态、常输入和保持时长。后者由解唯一性推出整段一致，终点也自动一致。详见[数学推导和 12 条公开结果](Chapter4Coverage.md#certified-hold)。

| 步骤 | 本地证据 |
| --- | --- |
| 1 · 核查原文与量词 | 对照原书第 34 页定义 4.1 和初审报告第 18 页。[旧定义](../ILeanSafeAutonomyCBF/Feasibility/Recursive.lean#L60)通过存在量词连接端点，保留原接口与已有调用。 |
| 2 · 指定保持段 | [`IsCertifiedHoldOn`](../ILeanSafeAutonomyCBF/Feasibility/CertifiedHold.lean#L25) 把起止时间、命令和解显式列出。分别检查正时长、物理合法性、解方程、留域和逐时辅助行。 |
| 3 · 推出原端点关系 | [DYN-023](TheoremIndex.md#dyn-023) 与 [FEAS-094–096](TheoremIndex.md#feas-094) 证明平移、忘掉执行数据及原存在量词的精确刻画。 |
| 4 · 沿段与终点 | [FEAS-091–092](TheoremIndex.md#feas-091) 在已核验留域的段上，从初值、可微性和增益条件推出每个时刻及终点的水平非负。 |
| 5 · 反例 74 | [两条真实解](../Tests/Counterexamples/RotationHold.lean#L118)在 $2\pi$ 后都回到 $(1,0)$，端点处辅助行均为 $1$，旋转段在 $\pi$ 时达到 $-1$。已[独立登记](Assumptions.md#rotation-hold-74)。 |
| 6 · 逆向推论与修正条件 | [DYN-024](TheoremIndex.md#dyn-024)、[FEAS-093](TheoremIndex.md#feas-093) 和 [FEAS-097](TheoremIndex.md#feas-097) 说明何时可恢复实际段证书。[固定输入的对照](../Tests/CertifiedHold.lean#L36)另证 $\pi/4$ 与 $9\pi/4$ 的终点相同而证书不同。 |
| 7 · 实际执行与复用 | [SD-030–032](TheoremIndex.md#sd-030) 处理闭段、实际半开信号和覆盖时域。[周期采样](../Tests/CertifiedHold.lean#L67)、[一阶与高阶 QP](../Tests/CertifiedHoldQP.lean)、[独立下游](../integration/Downstream/IntegralDemo/Held.lean#L224)均已调用。 |
| 8 · 工程验收 | 更新[索引](TheoremIndex.md#dyn-023)、[历史](TheoremHistory.tsv)、[架构与声明归属](Architecture.md#migration)、[使用示例](LibraryUsage.md#certified-hold)、[入库标准](TheoremAdmission.md)和原书路线。 |

**本地验证。** 主库和 `Checks` 构建通过。`0aa3c6a`、`v0.3.0` 双历史基线均通过 `lake --no-cache test`，覆盖 315 个模块和 6,792 项声明（含自动生成项）。528 条公开结果的索引、总入口和编号历史检查通过。逐条检查本次 12 条主库结果、27 条测试结果及 5 条下游结果的公理依赖，仅使用 `propext`、`Classical.choice`、`Quot.sound` 范围内的公理。

**内核重放与复用。** `leanchecker` 重放主库 107 个模块（含总入口）、示例 52 个、测试 156 个及独立下游 10 个，合计 325 个，与源码清单逐一相符。下游通过本地路径构建，使用指南的片段在两端按警告视为错误编译。第 4 章 146 条公开结果完成双向链接检查，架构表已覆盖 106 个专题模块，含补录的 `Feasibility.LowerBound`。全书路线为 9/15，13 项离线发布检查测试通过。

**保留与同步。** P2-01、P2-02 的原有专题、测试和独立下游源码保持不变。项目版本仍为 `0.3.0`。本项纳入[前五项 P2 联合验收](#p2-first)。

<a id="p2-04"></a>

## P2-04 · 只在切换前检查控制，独立推出终点可行性

**结论。** 已在 `0aa3c6a` 与 P2-01 至 P2-03 的本地成果上完成两条修正路线。可以从 $[a,d)$ 的执行条件证明 $d$ 时刻存在合法原行见证，证明不使用 $k(d)$ 的行值、成员关系或实际闭环在 $d$ 处的导数。余量、候选函数及实际保持的完整条件见[第 4 章覆盖表](Chapter4Coverage.md#hold-endpoint)。

| 步骤 | 验收内容与证据 |
| --- | --- |
| 1 · 核对原书与基线 | 对照原书第 45–46 页、式 (4.25)–(4.26)、定理 4.4–4.5 及初审报告第 19 页，同时检查定理 4.3 的一阶版本。保留旧定理。 |
| 2 · 分离代数结论 | [一阶与高阶的逐点推导](../Tests/Endpoint.lean#L18)只使用固定极大角点、域内状态和原行成员，得到 FEAS-015、036、039 中的余量非负。候选值的保持仍需额外证明。 |
| 3 · 路线 A | [FEAS-100–102](TheoremIndex.md#feas-100) 以数值行及残差非负代替控制成员关系。初始余量非负，参考输入只需合法，无须最大化。[二阶正例](../Tests/EndpointValues.lean#L70)证明新前提严格更弱。 |
| 4 · 状态候选与旧接口 | [FEAS-103–104](TheoremIndex.md#feas-103) 先证明候选值非负，再用残差等式比较余量。分别恢复 [FEAS-015](../Tests/Endpoint.lean#L40)、[FEAS-036](../Tests/Endpoint.lean#L60)、[FEAS-039](../Tests/Endpoint.lean#L75) 原结论。 |
| 5 · 路线 B | [CBF-012–013](TheoremIndex.md#cbf-012) 分离左极限和动态比较。[FEAS-098–099](TheoremIndex.md#feas-098) 在正时长、段内留域和固定极大角点条件下，只用切换前逐点可行及余量左连续性直接恢复终点见证。 |
| 6 · 正反检验 | [反例 75](Assumptions.md#endpoint-switch-75)证明终点 QP 可行且新指令违反原行。另验终点跳变、空半开段、[缺失初值](../Tests/EndpointValues.lean#L100)和[缺失残差](../Tests/EndpointValues.lean#L140)的不同后果。 |
| 7 · 实际执行与复用 | [SD-033–034](TheoremIndex.md#sd-033) 在活动半开段上只要求实际辅助行，接入[指定保持证书](../Tests/Endpoint.lean#L98)。[独立下游](../integration/Downstream/IntegralDemo/Comparison.lean#L210)检验二阶切换反馈、终点离域和两条证明路线。 |
| 8 · 工程验收 | 同步[索引](TheoremIndex.md#cbf-012)、[历史](TheoremHistory.tsv)、[架构](Architecture.md#migration)、[使用指南](LibraryUsage.md#hold-endpoint)、[入库标准](TheoremAdmission.md)和[路线](BookMap.md#step-9)。 |

**本地验证。** 主库、`Checks`、本地路径独立下游构建通过。以 `0aa3c6a` 和 `v0.3.0` 分别运行 `lake --no-cache test`，均覆盖 321 个模块、6,895 项声明（含生成项）。539 条公开结果的索引、总入口及编号历史通过审计。逐条检查新增 11 条公开定理、44 条测试结果和 12 条下游结果，公理依赖限于 `propext`、`Classical.choice`、`Quot.sound`。

**内核重放与文档。** `leanchecker` 逐模块重放主库 110 个（含入口）、示例 52 个、测试 159 个、下游 10 个，共 331 个。第 4 章 157 条公开结果与覆盖表双向对应。使用指南片段在主项目和独立下游均通过严格编译。原书路线维持 9/15，13 项离线发布检查测试通过。

**保留与同步。** 以开始前 30 个改动文件的校验副本为对照。既有 19 个 Lean 文件中，17 个逐字节不变，总入口只增加一条公开导入，下游 `Comparison.lean` 只追加新例。项目版本维持 `0.3.0`。本项纳入[前五项 P2 联合验收](#p2-first)。

<a id="p2-05"></a>

## P2-05 · 式 (4.27) 的直接残差与控制可行域

**结论。** 原行 $H$ 和辅助行 $H_F$ 共同非负时，附加残差仍要求 $H_F\ge H$。在本例中，$W=x+v$。直接分支存在合法输入当且仅当 $-1/2\le W\le1$，且 $W>1/4$ 恰好刻画相对原行及两行交集的严格收缩。完整推导见[第 4 章覆盖表](Chapter4Coverage.md#direct-residual)。

| 步骤 | 验收证据 |
| --- | --- |
| 1 · 对照原书 | 复核第 45–46 页式 (4.25)–(4.27) 与初审报告第 19 页。保留[输入盒内自动成立的直接行](../Tests/HighOrderFeasibility.lean#L24)及状态分支的最优解测试。 |
| 2 · 二阶系统 | 沿用反例 64 的系统，第二级增益改为三倍恒等函数。[结构链](../Tests/DirectPlant.lean#L67)、[原书与递推证书](../Tests/DirectPlant.lean#L104)、[经典候选](../Tests/DirectPlant.lean#L150)及[辅助 CBF](../Tests/DirectPlant.lean#L167)均已验证。 |
| 3 · 解析式 | [原行](../Tests/DirectPlant.lean#L86)为 $2W-u$，[余量、辅助行及残差](../Tests/DirectPlant.lean#L121)依次为 $2W+1$、$1-2u$、$1-2W-u$。 |
| 4 · 可行域 | [FEAS-108–110](TheoremIndex.md#feas-108) 给出标量判据。[二阶实例](../Tests/Counterexamples/DirectResidual.lean#L34)得到精确区间、非空和严格收缩的充要条件。 |
| 5 · 正例 | 初态 $(1/2,0)$ 的输入区间从 $[-1,1]$ 缩为 $[-1,0]$。[零输入解析解](../Tests/DirectTrajectory.lean#L161)保持输出安全，满足整段约束且代价可积。 |
| 6 · 反例 76 | 初态 $(2,0)$ 的直接行要求 $u\le-3$。[原问题及辅助行问题](../Tests/Counterexamples/DirectResidual.lean#L169)有相同的可行轨迹，但增广问题不存在逐点初始决策和整段可行解。已[独立登记](Assumptions.md#direct-residual-76)。 |
| 7 · 保守性与复用 | [FEAS-105–107](TheoremIndex.md#feas-105) 和 [FEAS-111–114](TheoremIndex.md#feas-111) 区分输入集包含、逐点判据和整段约束。本例另由恒定输入 $-1$ [证明有限代价轨迹存在的充要条件](../Tests/Counterexamples/DirectResidual.lean#L134)。[独立下游](../integration/Downstream/IntegralDemo/Direct.lean#L105)重建模型并检验边界与冲突。 |
| 8 · 入库 | 同步[定理索引](TheoremIndex.md#feas-105)、[历史](TheoremHistory.tsv)、[架构](Architecture.md#migration)、[下游示例](LibraryUsage.md#direct-residual)、[入库标准](TheoremAdmission.md)和[路线](BookMap.md#step-9)，完成下述联合验收。 |

**适用边界。** $-1/2\le W\le1$ 刻画本模型的直接分支输入与整段 `HighFeasible` 存在性。输出安全仍需完整初始交集。对初态 $(a,0)$ 固定零输入时，精确范围为 $0\le a\le1/2$。此处只证明可行性与代价可积，不推断达到最优值。

<a id="p2-first"></a>

## P2-01 至 P2-05 联合验收

共同基线为 [`0aa3c6a`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/0aa3c6a4efb13cd264fcabe4dfec4a6b5d35ac5d)。以下统计对应五项合并后的本地工作树，各分项的历史数字仅代表各自完成时的规模。

| 范围 | 本次联合验收结果 |
| --- | --- |
| 数学范围 | [延拓与域](#p2-01)、[光滑下界](#p2-02)、[指定保持段](#p2-03)、[终点可行性](#p2-04)、[直接残差](#p2-05)共增加 57 条公开结果及反例 72–76，保留反例 65 的限制版本与反例 63 的穿越检验。 |
| 构建与审计 | 主库、`Checks`、独立下游构建通过。分别以 `0aa3c6a` 和 `v0.3.0` 运行 `lake --no-cache test`，均验证 325 个模块、7,015 项声明（含生成项）。549 条公开结果的索引、总入口和历史审计通过。 |
| 内核与公理 | `leanchecker` 逐一重放主库 111 个模块（含入口）、示例 52 个、测试 162 个及独立下游 11 个，共 336 个。另对 57 条公开结果、167 条测试及 46 条下游结果逐条检查公理，只涉及 `propext`、`Classical.choice` 和 `Quot.sound`。 |
| 工程与文档 | 第 4 章 167 条公开结果与覆盖表双向对应。110 个已实现专题模块和 179 条项目内直接依赖与源码相符。五项调用片段均在主项目和独立下游以警告视为错误编译通过，原书路线仍为 9/15，13 项离线发布检查测试通过。 |
| 成果保留 | 开始 P2-05 前 36 个改动文件已逐项比对。既有 25 个 Lean 文件中 24 个逐字节不变，总入口只追加一条公开导入。定理历史保留原有记录。项目版本仍为 `0.3.0`，工具链和依赖不变。 |

GitHub 端的检查结果见对应[合并请求](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pulls?q=is%3Apr+head%3Acodex%2Fchapter-4-p2-01-to-05)与[主分支的 Lean Action CI](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/workflows/lean_action_ci.yml?query=branch%3Amaster)。

# 第 4 章审查整改清单

[项目首页](../README.md#chapter4-review) · [最终复审报告](第4章_最终复审与版本发布条件核查_6f3184f.pdf) · [复审修订](#final-review) · [初审报告](第4章_可行性保证理论库只读审查报告_5d70dc5.pdf) · [第 4 章覆盖表](Chapter4Coverage.md) · [原书路线](BookMap.md#step-9) · [P1-01](#p1-01) · [P1-02](#p1-02) · [P1-03](#p1-03) · [P1 联合验收](#p1) · [P2-01](#p2-01) · [P2-02](#p2-02) · [P2-03](#p2-03) · [P2-04](#p2-04) · [P2-05](#p2-05) · [前五项 P2 联合验收](#p2-first) · [P2-06](#p2-06) · [P2-07](#p2-07) · [P2-08](#p2-08) · [P2-09](#p2-09) · [后四项 P2 联合验收](#p2-final) · [P3-01](#p3-01) · [P3-02](#p3-02) · [P3-03](#p3-03) · [三项 P3 联合验收](#p3-final)

**已验收 15 / 15 项。** 初审没有 P0 项。三项 P1、九项 P2 和三项 P3 已分批联合验收。第 4 章原书路线 3/3 与整改分开计数。本章成果已随 [v0.4.0](Release.md#v0-4-0) 发布。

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
| [P2-06](#p2-06) | 保守辅助障碍的证书范围与边界行为 | 已联合验收 |
| [P2-07](#p2-07) | 式 (4.37) 物理最优控制下有限步误差与目标触达 | 已联合验收 |
| [P2-08](#p2-08) | 制动距离行的真实保持段与后继冲突 | 已联合验收 |
| [P2-09](#p2-09) | 同初值、同时域下积分代价与逐点最优性 | 已联合验收 |
| [P3-01](#p3-01) | 两秒算例的终点与下一段求解时刻 | 已联合验收 |
| [P3-02](#p3-02) | 力、归一化与图 4.8 读数 | 已联合验收 |
| [P3-03](#p3-03) | 章节覆盖回链和架构比对的持续检查 | 已联合验收 |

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
| 7 · 实际执行与复用 | [SD-033–034](TheoremIndex.md#sd-033) 在活动半开段上只要求实际辅助行，接入[指定保持证书](../Tests/Endpoint.lean#L98)。[独立下游](../integration/Downstream/IntegralDemo/Comparison.lean#L223)检验二阶切换反馈、终点离域和两条证明路线。 |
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

[PR #35](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/35) 合并至 [7b54fc6](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/7b54fc62ea4aba975549f912ccbcb4485ecf4626)。该检查点的[分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50394086257)、[合并请求](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50394098538)及[主分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50396078554)验证均通过。

<a id="p2-06"></a>

## P2-06 · 例 4.4 的受限证书和精确裕度退化

**本地整改基线为 `7b54fc6`。** 原书式 (4.30) 后的一阶性不足以直接建立全域 CBF 证书。对任意允许的正速度都包含全部车距时，两种辅助水平分别有受限证书的充要条件是每个允许速度满足 $r+\varphi\ge0$。详见[证明与使用范围](Chapter4Coverage.md#acc-certificate)。

| 步骤 | 证据与结论 |
| --- | --- |
| 1 · 核对对象 | 对照原书印刷第 46–47 页、初审第 20 页及式 (4.28)–(4.35)，以 $w=v_p-v$ 统一符号，区分 $B$、$B_c$、$L$ 以及候选 $\varphi$。 |
| 2 · 控制系数 | 在正速度邻域[保留阻力导数](../Examples/ACCExactDegree.lean#L40)。三个力系数依次为 $(r'-A)/M,-A/M,-1/M$。 |
| 3 · 相对阶及残差 | [精确裕度一阶](../Examples/ACCExactDegree.lean#L64)需要正速域非空且处处 $r'\ne A$。[原尺度残差与力无关](../Examples/ACCExactDegree.lean#L96)恰需 $r'-A=-1$。 |
| 4 · 反例 77 | 表 4.1 的单位增益车辆在 $(24,26.296)$ 原行可行，两条辅助行最大值仍严格负。[已独立登记](Assumptions.md#acc-boundary-77)，排除含此点的域上两种证书。 |
| 5 · 反例 78 | 测试车辆在 $(8,101)$ 取 $p_1=p_2=0.09$，精确裕度为正但输入系数为零。合法力 $1,0$ 的残差相差 $1$。[已独立登记](Assumptions.md#acc-degree-78)，不据内部点否定边界正则性。 |
| 6 · 修正与正例 | [指定速度集上的充要条件](../Examples/ACCRestricted.lean#L108)与[速度带证书](../Examples/ACCRestricted.lean#L146)均成立。在 $(21.738,21.772)$，[同一输入](../Tests/ACCRestricted.lean#L46)通过四行。速度 $22$ 的[扩域正例](../Tests/ACCRestricted.lean#L77)说明证书可在原速度带外成立。 |
| 7 · 复用 | [局部制动解](../Tests/ACCRestricted.lean#L59)复用已有轨迹定理。[独立下游](../integration/Downstream/IntegralDemo/Restricted.lean#L69)在另一系统上证明速度集判据与全域反证，不依赖 ACC 文件。 |
| 8 · 入库与回归 | [CBF-014–019](TheoremIndex.md#cbf-014)已登记至索引和历史表。原有模块保持不变，[总入口](../ILeanSafeAutonomyCBF.lean)只增加 `CBF.Restricted`。 |

### P2-06 本地复验

- 主库、`Checks` 及独立下游均构建通过。以 `7b54fc6` 和 `v0.3.0` 分别运行 `lake --no-cache test`，通过 331 个模块、7,138 项声明（含自动生成项）的公理审计，555 条公开结果的索引、入口可见性与编号历史一致。
- 对新增的 6 条主库、17 条示例、32 条测试及 8 条下游定理逐一检查公理，共 63 条，仅涉及 `propext`、`Classical.choice` 和 `Quot.sound`。
- [使用指南片段](LibraryUsage.md#acc-certificate)在主项目和独立下游以警告视为错误编译通过。全书路线仍为 9/15，13 项离线发布检查测试通过。
- `leanchecker` 内核重放覆盖主库 112 个模块（含入口）、示例 54 个、测试 165 个和独立下游 12 个，共 343 个。首次并行运行时构建尚未结束，示例和测试各有一项缺少编译产物。待 `Checks` 构建结束后，对这两组分别完整重放，均通过。
- 第 4 章 173 条公开结果与覆盖表逐项双向对应。111 个专题模块、180 条项目内直接依赖及总入口的 46 条公开导入与架构清单一致。
- 本节记录当时的本地验收。后续见[后四项 P2 联合验收](#p2-final)。正式版本保持 `v0.3.0`。

<a id="p2-07"></a>

## P2-07 · 允许目标速度与最优采样执行的有限时间误差

**基线与范围。** 以 `7b54fc6` 为开发基线，保留 P2-06 的本地成果。初审第 16 页提出的几何误差估计已在 P1-03 的完整执行上证明。本次先对任意正速最优有限前缀建立更细的估计，再复用整条执行的存在性。详见[证明过程](Chapter4Coverage.md#optimal-target)。

| 步骤 | 数学与工程证据 |
| --- | --- |
| 1 · 原文与基线 | 核对原书印刷第 48–49、51 页及图 4.8。保留表中初态、修正物理力界、两条硬行、软跟踪和 0.1 秒零阶保持。开始前为本地 19 个改动文件保存校验快照。 |
| 2 · 已有结果 | 复用 [P1-03](#p1-03) 的存在性、闭段解和安全性。[已有几何界](../Examples/ACCOptimalExecution.lean#L183)仍然有效。 |
| 3 · 有限前缀 | [`OptimalPrefix`](../Examples/ACCOptimalTarget.lean#L28)只要求段首最优，允许任意正增益、严格低于 24 的正初速。给定正速解段后，独立推出[几何界](../Examples/ACCOptimalTarget.lean#L91)。以[零段和单段](../Tests/ACCOptimalPrefix.lean)验证无需终点处的新决策。 |
| 4 · 强化估计 | [最优加速度](../Examples/ACCOptimalRate.lean#L37)满足 $a_i^*\le20e_i^3/(1+4e_i^2)$。[段内比较](../Examples/ACCOptimalRate.lean#L80)使用真实阻力和固定力，得到段内 $1/e(t_i+s)^2-1/e_i^2\le40s$。 |
| 5 · 采样间与闭端点 | 表中初态下，[逐时刻](../Examples/ACCOptimalTarget.lean#L133)有 $e(t)\ge1/\sqrt{1/324+40t}$，[前 $N$ 段](../Examples/ACCOptimalTarget.lean#L123)统一有 $e(t)\ge1/\sqrt{1/324+4N}$。 |
| 6 · 反例 79 | [独立登记](Assumptions.md#optimal-target-79)。增益 $(1/2,1)$ 的速度上限为 25.662 m/s，连续可行控制在 12 秒达到 24 m/s。物理最优采样执行存在，所有这类执行在任意有限时刻均严格低于 24 m/s。 |
| 7 · 对照检验 | [五组和临界增益](../Tests/ACCOptimalTarget.lean#L64)检验 12、30、60 秒闭区间的误差及长期安全极限。[容差检验](../Tests/ACCOptimalTarget.lean#L83)证明若采样误差已降至 0.01 m/s 或更低，则至少经过 2,500 段。没有保证届时达到目标或容差。 |
| 8 · 复用与入库 | [SD-035–040](TheoremIndex.md#sd-035)纳入定理索引和历史表，[下游单积分器](../integration/Downstream/IntegralDemo/TrackingError.lean#L64)验证独立的实际保持解、正误差与必要时间。 |

### P2-07 本地复验

- 主库、`Checks` 和独立下游构建通过。分别以 `7b54fc6` 和 `v0.3.0` 运行 `lake --no-cache test`，审计 337 个模块和 7,211 项声明（含自动生成项）。561 条公开结果的索引、入口可见性及历史记录均通过。
- 对本项新增的 6 条主库、16 条示例、17 条测试和 13 条下游定理逐一检查公理，共 52 条，仅涉及 `propext`、`Classical.choice` 和 `Quot.sound`。
- [使用指南片段](LibraryUsage.md#optimal-target)在主项目和独立下游以警告视为错误编译通过，原书路线为 9/15，13 项离线发布检查测试均通过。
- `leanchecker` 重放主库 113 个模块（含总入口）、示例 56 个、测试 168 个和独立下游 13 个，共 350 个。第 4 章 179 条公开结果均有同节双向链接。112 个已实现专题模块、181 条项目内直接依赖与架构清单一致。
- 合并新旧下界的[车辆调用片段](LibraryUsage.md#optimal-target)与比较时用到的整数判据已在主工程编译通过。表中初值下，逆平方估计在第 7 步起严格优于原有的几何下界。
- 已按快照核对 P2-06 的 19 个文件。其新增的 7 个 Lean 文件逐字节不变，总入口仅补入 `SampledData.TrackingError`。定理历史只在末尾增加本项 6 条记录，保留反例 77、78、证明与复验记录。
- 版本、依赖和工具链保持不变。本节记录当时的本地结果。后续见[后四项 P2 联合验收](#p2-final)。

<a id="p2-08"></a>

## P2-08 · 从制动距离集内部到下一次求解失败

**基线与结论。** 以 `7b54fc6` 为整改基线，完整保留 P2-06 和 P2-07。初审第 21 页的候选成立，已独立登记为[反例 80](Assumptions.md#stopping-hold-80)。起点可行性和最优性并不能保证保持后仍有解。这里考察表 4.1 的车辆和一个自选初态，完整推导见[第 4 章覆盖表](Chapter4Coverage.md#stopping-hold)。

| 步骤 | 数学与工程证据 |
| --- | --- |
| 1 · 确定模型 | 核对原书式 (4.38) 和报告中的替换方式。保留相对速度的完整平方，以 $w=v-v_p$ 表示闭合速度。物理力限幅和制动距离导数行是硬约束，跟踪可以松弛。 |
| 2 · 建立单独制动行的 QP | [`Stopping.qp`](../Examples/ACCStoppingQP.lean#L24) 不叠加 (4.6) 或速度候选行。证明可行力构成允许为空的闭区间、目标与约束具有二次规划表示、可行等价于存在唯一最优解。 |
| 3 · 核验起点 | 初态 $(13.90,10.025)$ 的净间距为 0.025 米。制动距离裕度为正，最大推进力下行值超过 0.03。直接比较任意可行力和松弛的代价，证明[唯一最优决策](../Examples/ACCStoppingQP.lean#L123)选取 $6474.6$ N。 |
| 4 · 核验实际转移 | [解存在](../Examples/ACCStoppingFlow.lean#L31)且任一解在 0.1 秒内均满足 $3.8\le a\le4$。保持的是力，阻力和加速度仍随速度变化。 |
| 5 · 区分两种距离 | [整段净间距](../Examples/ACCStoppingFlow.lean#L119)至少 0.004 米。终点闭合速度介于 0.39 与 0.41 m/s，净间距至多 0.005 米，[制动距离裕度](../Tests/Counterexamples/ACCStoppingHold.lean#L24)小于 $-0.014$ 米。 |
| 6 · 证明后继无解 | [`counterexample80`](../Tests/Counterexamples/ACCStoppingHold.lean#L59) 将起点、实际执行和后继冲突合并。每个合法力的行值均小于 $-0.019$，最大制动也失败。 |
| 7 · 检验修正条件 | [主库的全段界](../ILeanSafeAutonomyCBF/SampledData/StoppingMargin.lean#L71)转化为[正速度域上的后继保证](../Examples/ACCStoppingHold.lean#L40)。[两种正例](../Tests/ACCStoppingHold.lean#L24)分别缩短至 0.05 秒、改用抵消阻力的非最优力。若保留图 4.8 增益下的原高阶行，[起点](../Examples/ACCStoppingQP.lean#L128)即排除最大推进，零力仍合法。 |
| 8 · 入库与复用 | 登记 [SD-041–044](TheoremIndex.md#sd-041) 和编号历史。[独立下游](../integration/Downstream/IntegralDemo/StoppingMargin.lean#L43)验证双积分器的换力、后继无解、全轨迹安全的精确时长条件和初始远离时的保守性。 |

**结论边界。** 初始闭合速度非负时，间距条件对满足给定加速度界的全部标量运动是充要的。对固定车辆执行，一般只作充分条件。保持段内可以另选合法力，也不保证旧力始终满足导数行。本次没有将自选初态等同于图 4.8 的失效状态，亦没有把一步保证推广成无限步结论。

### P2-08 本地复验

- 主库、`Checks` 和独立下游构建通过。分别以 `7b54fc6` 和 `v0.3.0` 作为历史基线运行 `lake --no-cache test`。两次均通过公理审计、定理索引、总入口可见性及编号历史检查，共 343 个模块、7,281 项声明（含自动生成项）、565 条公开定理与引理。
- 对新增的 5 条主库定理（含 1 条私有引理）、26 条示例、14 条测试和 9 条独立下游定理逐条检查公理，54 条仅涉及 `propext`、`Classical.choice` 和 `Quot.sound`。
- `leanchecker` 内核重放覆盖主库 114 个模块（含入口）、示例 59 个、测试 170 个、独立下游 14 个，共 357 个。首次示例重放与构建并行，日志只列出 52 个模块。完整构建结束后重新运行，逐个比对全部五组模块名，均与源文件集合一致。
- [调用片段](LibraryUsage.md#stopping-hold)在主项目和独立下游均以警告视为错误编译通过。第 4 章 183 条公开结果均与覆盖表同节双向关联，原书路线保持 9/15。13 项离线发布检查测试通过。
- 按快照核对 P2-06、P2-07 的 26 个本地改动文件。此前新增的 14 个 Lean 文件逐字节不变，总入口只补入 `SampledData.StoppingMargin`。定理历史保留原有前缀并追加 4 条。项目版本、依赖和工具链均未调整。
- 本节记录当时的本地结果。后续见[后四项 P2 联合验收](#p2-final)。

<a id="p2-09"></a>

## P2-09 · 首步 QP 和整段纯加速度平方积分的最优力

**范围。** 以 `7b54fc6` 为整改基线，保留 P2-06 至 P2-08 的本地成果。初审第 21 页的候选成立，已登记为[反例 81](Assumptions.md#acc-cost-81)。完整推导和限制见[第 4 章覆盖表](Chapter4Coverage.md#acc-cost)。

| 步骤 | 数学与工程证据 |
| --- | --- |
| 1 · 核对问题 | 原书第 36、47–49 页。物理输入界取双侧限幅。在同一初值 $(6,100)$、$(p_1,p_2)=(1,2)$、同一闭区间 $[0,0.1]$ 下比较。跟踪行可松弛，未加入终端硬目标。 |
| 2 · 固定状态 | [OCP-026](TheoremIndex.md#ocp-026)和[车辆调用](../Examples/ACCCost.lean#L28)验证矩阵目标加上 $(F_r/M)^2$ 保持固定可行集上的最小点。 |
| 3 · 轨迹移项 | [积分比较](../ILeanSafeAutonomyCBF/OptimalControl/CostShift.lean#L32)给出两条轨迹的精确差值及候选保持最优的充要条件。两条实际车辆轨迹的[移项积分严格不同](../Examples/ACCCost.lean#L121)。 |
| 4 · 共同可行域 | 由[恒力界](../Examples/ACCCostFlow.lean#L53)证明任意合法恒力都有整段解，且每条解均满足正速度、安全及可行性。为同一控制构造[连续松弛](../Tests/ACCCost.lean#L30)。 |
| 5 · 恒速 | $39.1$ N 抵消初速下的阻力，全段加速度为零。对可行恒力，[纯平方积分最小当且仅当力为 $39.1$ N](../Examples/ACCCost.lean#L73)。 |
| 6 · 推进 | 既有唯一最优对的力为 $6474.6$ N。初始加速度 $12871/3300$，全段不低于 $3.89$。连续性保证平方可积，[积分至少为 $1.51321$](../Examples/ACCCost.lean#L92)。 |
| 7 · 反例和补充条件 | [`counterexample81`](../Tests/Counterexamples/ACCCost.lean#L42)合并存在性、两种严格排序和全称结论。比较整段运行代价时，[沿各自轨迹逐时刻支配](TheoremIndex.md#ocp-030)即可推出积分最优。纯积分不计松弛及终端费用。 |
| 8 · 复用与登记 | 登记 OCP-026–034、编号历史及[调用片段](LibraryUsage.md#acc-cost)。[独立下游](../integration/Downstream/IntegralDemo/CostComparison.lean#L108)验证平方积分最小点、状态移项导致严格逆序的实例和等平移积分的保序条件。 |

<a id="p2-final"></a>

## P2-06 至 P2-09 联合验收

| 验收项 | 结果 |
| --- | --- |
| 范围 | [受限域](#p2-06)、[目标触达](#p2-07)、[制动距离](#p2-08)、[积分比较](#p2-09)。共新增 5 个主库专题、25 条公开结果、反例 77–81。 |
| 变更保留 | P2-09 开始前按 `7b54fc6` 记录 33 个本地改动文件。此前新增的 21 个 Lean 文件逐字节保持不变。总入口只追加两个公开模块，编号历史保留原前缀并追加 9 条。 |
| 构建与审计 | 主库、`Checks` 及独立下游构建通过。分别以 `7b54fc6`、`v0.3.0` 为历史基线执行 `lake --no-cache test`，两次均审计 349 个模块和 7,381 项声明（含生成项），574 条公开结果的索引、总入口可见性和历史检查通过。 |
| 公理 | 对四项整改新增的 28 个 Lean 文件中 236 条手写定理及引理逐一核查，主项目 190 条、独立下游 46 条，均仅涉及 `propext`、`Classical.choice`、`Quot.sound`。其中 P2-09 共 67 条，含 9 条主库、30 条示例、12 条测试和 16 条独立下游结果。 |
| 调用 | 四个主库调用片段均在主项目及独立下游严格编译，另在主项目编译 P2-07 车辆示例。版本、依赖与工具链不变。 |
| 内核 | `leanchecker` 重放主库 116 个模块（含入口）、示例 61 个、测试 172 个、独立下游 15 个，共 364 个。各组重放清单与源码逐一匹配。 |
| 文档与结构 | 第 4 章 192 条公开结果与覆盖表同节双向关联。主库 115 个专题、182 条项目内直接依赖与架构表一致，50 个直接导入与总入口一致。原书路线保持 9/15，13 项离线发布检查测试均通过。 |

[PR #36](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/36) 合并至 [`44b7a71`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/44b7a7188d02296b1f0e306886be47244c671194)。[分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50421073251)、[合并请求](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50421111925)和[主分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50422556501)验证全部通过。

<a id="p3-01"></a>

## P3-01 · 终点检查与时域内的后继求解

**整改基线。** `44b7a71`。依据原书定义 4.1（印刷第 34 页）和初审报告第 22 页，保留原无时钟定义与原两秒算例，补充[带采样时钟的后继性质](Chapter4Coverage.md#finite-horizon)。不新增编号反例。

| 步骤 | 数学与工程证据 |
| --- | --- |
| 1 · 还原时间范围 | 原书将当前时刻限定在 $[0,T)$。本项目对下一输入段采用半开区间，末段在 $T$ 截断。终点条件可另设。 |
| 2 · 保留旧例 | [`sample_only`](../Tests/FeasibilityStep.lean#L155)直接复用。两秒时域内的[终点 QP 无解](../Tests/FeasibilityHorizon.lean#L91)与没有后续决策并存，原无时钟后继条件仍被否定。 |
| 3 · 表达下一次求解 | [`HasNextSolve`](../ILeanSafeAutonomyCBF/Feasibility/FiniteHorizon.lean#L25)要求 $0\le t_i$ 且 $t_{i+1}<T$。符合条件的索引保留后继存在性和对全部允许后继的可行性要求。 |
| 4 · 建立四秒算例 | 独立定义 [`P4` 和 `D4`](../Tests/FeasibilityHorizon.lean#L24)，仅将总时域延长至 4 秒。所有状态的点态 QP 均与原例相同。 |
| 5 · 验证初值和最优性 | 在 $x=1$ 证明[唯一最优决策](../Tests/FeasibilityHorizon.lean#L38)为 $(-1,1)$，输入合法且辅助行在起点取等号。 |
| 6 · 验证实际执行 | [首段解](../Tests/FeasibilityHorizon.lean#L45)为 $x(t)=1-t$，任一允许首段都有相同终点 $-1$。第二段 $[2,4)$ 非空，左端点所需的 $u\ge1$ 与 $u\le0$ 冲突，[不存在逐点可行的延续](../Tests/FeasibilityHorizon.lean#L115)。 |
| 7 · 核对量词 | [四秒时域的否证](../Tests/FeasibilityHorizon.lean#L134)有真实允许后继。对同一时钟与规则，[精确条件](../Tests/FeasibilityHorizon.lean#L150)是 $T\le2$。该条件只衡量后继求解义务，首段能重选输入的时刻另有[分界 $t\le1$](../Tests/FeasibilityHorizon.lean#L73)。 |
| 8 · 入库及复用 | 登记 [FEAS-115–119](TheoremIndex.md#feas-115)和历史记录。[独立下游](../integration/Downstream/IntegralDemo/FiniteHorizon.lean#L79)另验终点为 4 秒与 4.5 秒的差别、允许好坏分支、无允许分支以及始终取零的正例。 |

### P3-01 本地复验

- 主库、`Checks` 和独立下游构建通过。分别以 `44b7a71` 和 `v0.3.0` 为历史基线执行 `lake --no-cache test`，两次均审计 351 个模块、7,428 项声明（含生成项），579 条公开结果的索引、总入口与编号历史全部通过。
- 对 5 条主库、14 条测试及 15 条下游定理逐项核对公理，共 34 条，仅涉及 `propext`、`Classical.choice` 和 `Quot.sound`。
- [使用指南示例](LibraryUsage.md#finite-horizon)已在主项目和独立下游严格编译。原书路线保持 9/15，13 项离线发布检查测试通过。
- `leanchecker` 重放主库 117 个模块（含入口）、示例 61 个、测试 173 个和独立下游 16 个，共 367 个，逐项与源码清单一致。
- 第 4 章 197 条公开结果均与覆盖表对应章节双向关联。主库 116 个专题模块、184 条项目内直接依赖和总入口的 51 个直接导入均与文档一致。
- 原两秒算例及原无时钟模块保持不变。版本仍为 `0.3.0`，依赖和工具链未调整。后续验证见[三项 P3 联合验收](#p3-final)。

<a id="p3-02"></a>

## P3-02 · 物理力、两种归一化与图 4.8 的读数

**整改基线。** `44b7a71`，保留 P3-01 的本地成果。按[初审报告](第4章_可行性保证理论库只读审查报告_5d70dc5.pdf)第 22 页核查输入单位。图面读数与重力归一化的数值相符，图上仍标有 $c_a g$ 和 $-c_d g$。原始绘图变量待确认。项目已给出每种解读的精确预测及判断范围。

| 步骤 | 数学与工程证据 |
|---|---|
| 1 · 核对原书 | 核对式 (4.2)、(4.3)、(4.28)、(4.36)、表 4.1 及图 4.5、4.6、4.8。对照[式 (4.36) 的两个版本](Chapter4Coverage.md#acc-matrix)，换算以校正后的物理输入块为准。 |
| 2 · 区分物理量 | 沿用力输入 $u$ 与原模型的实际加速度，新增 [`forcePerMass` 和 `forceRatio`](../Examples/ACCUnits.lean#L22)，给出[反算关系](../Examples/ACCUnits.lean#L32)。 |
| 3 · 证明等价 | 对任意正质量与正重力加速度，复用 [`force_iff`](../Examples/ACCMargin.lean#L29)，证明[两种归一化判据等价](../Examples/ACCUnits.lean#L44)，再证明[净加速度的精确区间](../Examples/ACCUnits.lean#L96)。 |
| 4 · 验证精确界值 | 在[表 4.1](../Tests/ACCUnits.lean#L29)下，最大力 $6474.6$ N，对应 $3.924$ m/s² 和 $0.4$。初速 6 m/s 时扣除 $39.1$ N 阻力，最大净加速度为 $12871/3300$ m/s²。 |
| 5 · 检验误判 | [四个误判反例](Assumptions.md#acc-unit-checks)覆盖混用尺度和忽略阻力各自的误拒与误收。另核对[零力滑行及阻力补偿](../Tests/ACCUnitMismatch.lean#L57)。 |
| 6 · 核对图面 | [原始位图估读](Chapter4Coverage.md#acc-units)分列三图的刻度和虚线位置。用[首步最优决策](../Tests/ACCUnits.lean#L70)及[假设精确读数的反算](../Tests/ACCUnits.lean#L79)交叉核查，不从图中推定仿真程序或求解器的行为。 |
| 7 · 更新资料 | 车辆专用声明留在案例层。补充[查找入口](TheoremIndex.md#acc-units-guide)、[调用示例](LibraryUsage.md#acc-units)与[架构说明](Architecture.md)。四个算例用于检验错误的单位换算，编号反例仍为 81 个。 |
| 8 · 本地复验 | 对新增声明单独核对公理，并对主库、案例、测试和独立下游做全量回归。 |

### P3-02 本地复验

- 主库、`Checks` 和独立下游均构建通过。分别以 `44b7a71` 和 `v0.3.0` 为历史基线执行 `lake --no-cache test`。两次均通过 354 个模块、7,472 项声明（含生成项）的公理审计。579 条公开结果的索引、总入口及编号历史均通过。
- 新增 2 个定义和 24 条定理，其中 11 条换算定理、8 条表格及读数测试、5 条误判与补偿测试。逐项核对仅涉及 `propext`、`Classical.choice` 和 `Quot.sound`。
- [调用示例](LibraryUsage.md#acc-units)在主项目与本地路径依赖的下游环境均通过严格编译，显式导入已构建的示例模块。另以不对称制动与推进界验证两个端点及超限输入。车辆换算未加入主库总入口。
- `leanchecker` 内核重放覆盖主库 117 个模块（含入口）、示例 62 个、测试 175 个和独立下游 16 个，共 370 个。各组清单逐项与源码一致。
- 第 4 章 197 条公开结果与覆盖表同节双向对应。原书路线检查和 13 项离线发布检查测试通过。与本轮开始时的文件校验值对照，P3-01 的主库、测试和下游 Lean 文件、总入口及编号历史均保持不变。
- 版本仍为 `0.3.0`，原书路线保持 9/15。成果纳入[三项 P3 联合验收](#p3-final)。

<a id="p3-03"></a>

## P3-03 · 章节覆盖回链与模块依赖的持续检查

依据[初审报告](第4章_可行性保证理论库只读审查报告_5d70dc5.pdf)第 22 页。以 `44b7a71` 和两项已通过本地验证的 P3 成果为起点。保留 `lake test` 对完整 Lean 声明的核验，增加可在编译前单独运行的文档与架构检查。

| 步骤 | 实现与验收依据 |
|---|---|
| 1 · 保存基线 | 核对远端与本地提交，记录 P3-01 和 P3-02 的 18 个本地文件。对照两个阶段的源文件、总入口和编号历史。 |
| 2 · 核对回链 | 按[索引来源](TheoremIndex.md#maintenance)逐个核对章节锚点。第 2 章沿用清单，验证 53 个被引用编号。第 3 章 136 个编号有 140 条来源链接。第 4 章 197 个编号有 197 条来源链接。 |
| 3 · 核对源码 | [检查声明起始行和具名标签](../scripts/check_lean_source.py)，修订指向命名空间、字段赋值或证明正文的链接。文字标签另行复核含义。 |
| 4 · 核对架构 | [逐边比较](../scripts/check_architecture.py) 116 个主库专题模块与 184 条直接依赖，核对 51 个入口导入和公开可达性。22 个规划模块及其 43 条边单独计数。 |
| 5 · 提供本地入口 | 在仓库根目录运行 `python -B scripts/check_evidence.py`。诊断随问题给出文档位置、定理编号或模块名，发现错误即非零退出。 |
| 6 · 注入故障 | 运行 `python -B scripts/test_evidence.py -v`，在临时副本逐组修改、断言诊断、恢复并重跑。 |
| 7 · 纳入自动验证 | [Lean CI](../.github/workflows/lean_action_ci.yml) 的 `build` 在编译前运行上述两条命令。使用 Python 标准库。见[入库流程](TheoremAdmission.md#evidence-checks)。 |
| 8 · 联合验收 | 复核 P3-01 的时间量词、P3-02 的尺度及三项 P3 共同工作区的完整构建结果。 |

### 三组故障与恢复

| 在隔离副本中引入的单一改动 | 检查器应报告的差异 | 实测 |
|---|---|---|
| 从 `finite-horizon` 小节移除 FEAS-115 回链，保留文字 | FEAS-115 在指定来源小节缺失回链 | 检出，恢复后通过 |
| 把 FEAS-115 的声明行从第 29 行换到第 35 行 | 应为 `hasNextSolve_iff_nonempty`，实际指向 FEAS-116 的 `hasNextSolve_tick_iff` | 检出，恢复后通过 |
| 在附录中把 `Feasibility/FiniteHorizon` 的 `SampledData/Schedule` 改成 `SampledData/PrefixIntegral` | 前者只出现在源码，后者只出现在文档。边数未变 | 检出，恢复后通过 |

[测试程序](../scripts/test_evidence.py)还验证行注释、嵌套注释、字符串中的注释符、具名字段和越界行号。测试保留真实源码不变。数学含义、量词与原书的一致性仍由研究者审查。

<a id="p3-final"></a>

## 第 4 章三项 P3 联合验收

| 范围 | 验收证据 |
|---|---|
| [P3-01](#p3-01) | 保留两秒终点对照，四秒算例在必须再次求解时无解。FEAS-115–119 和独立下游复用均纳入全量验证。 |
| [P3-02](#p3-02) | 三种力界判据、净加速度区间、四个误判反例和阻力补偿正例均纳入全量验证。图 4.8 的实际绘图变量仍待原始资料确认。 |
| [P3-03](#p3-03) | 工作区一致性检查、三组故障及各自的恢复验证、源码注释与字段测试均通过。 |
| Lean 4 | 主库、`Checks` 和独立下游构建通过。以 `44b7a71` 和 `v0.3.0` 为历史基线分别运行 `lake --no-cache test`，审计 354 个模块、7,472 项声明（含生成项）。579 条公开结果的索引、导出和编号历史均通过。 |
| 内核 | `leanchecker` 重放 117 个主库模块（含入口）、62 个示例模块、175 个测试模块和 16 个独立下游模块，共 370 个。各组重放清单逐项与源码一致。 |
| 工程 | 15 份文档中的 8,446 个本地链接和 2,948 处 Lean 行号引用通过检查。原书路线检查与 13 项离线发布检查测试通过。 |

**检查点范围。** 初审共 15 项整改已联合验收。P3-01、P3-02 的 Lean 文件、总入口和编号历史与本轮开始时的文件校验值相同。保持 81 个编号反例、项目版本 `0.3.0` 与原书路线 9/15，不变更工具链和依赖。本记录对应第 4 章初审整改，后续核查见[最终复审与版本准备](#final-review)。

<a id="final-review"></a>

## 第 4 章最终复审与 v0.4.0 发布

[最终复审报告](第4章_最终复审与版本发布条件核查_6f3184f.pdf)以 [`6f3184f`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/6f3184f6f27cce64229952a45ec11fbfea114b98) 为基线，覆盖原书第 31–52 页、反例 58–81、主库与独立下游。15 项初审整改全部通过，没有新增 P0、P1、P2 问题。以下四项复审建议和两项版本准备单独登记，不改变初审和原书路线计数。报告保留当时的检查结果。

| 编号 | 修订与复核依据 |
| --- | --- |
| R-P3-01 | [架构阶段表](Architecture.md)改引本清单，避免再次维护过期进度。第 4 章路线 3/3、初审整改 15/15 和全书路线 9/15 分别计数。 |
| R-P3-02 | [高阶比较](Chapter4Coverage.md#acc-comparison)区分代数行值与沿解导数。FEAS-055/056 给出逐点见证与等价性，FEAS-057/058 分别使用连续可微和域内逐点可微条件。 |
| R-P3-03 | [图 4.4 的末段](Chapter4Coverage.md#figure-4-4)先更新索引，再检查下一段右端点。保留两秒和四秒算例，补充三秒截短末段的解释。 |
| R-P3-04 | [独立核对编号](TheoremAdmission.md#evidence-checks)时，第 4 章已审定批次的 197 个新增编号取自历史。[回归试验](../scripts/test_evidence.py)同时去掉 FEAS-115 的来源和回链，保留声明及文字，须准确报告该编号并在恢复后通过。 |
| V-01 | [Lake 顶层版本](../lakefile.toml)由 `0.3.0` 调整为 `0.4.0`。保留工具链、依赖锁、全部 Lean 源码与编号历史。 |
| V-02 | [版本记录](../CHANGELOG.md)增加唯一的 `v0.4.0 · 2026-12-19` 条目，按章节汇总新增结果、适用范围与复审修订。 |

**验证范围**　两份检查脚本覆盖四组故障、Lean 注释与字段、历史归属。主库、示例、测试共 354 个模块，独立下游 16 个模块。主分支 CI、只读发布预检与标签 CI 均通过。正式标签 `v0.4.0` 和独立下游锁文件均指向 [`2027c3f`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/2027c3f10c8523db4437c9fc71184c00d9484672)。详见[发布验证记录](Release.md#v0-4-0)。

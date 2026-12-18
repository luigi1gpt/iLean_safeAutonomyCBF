# 第 4 章审查整改清单

[项目首页](../README.md#chapter4-review) · [初审报告](第4章_可行性保证理论库只读审查报告_5d70dc5.pdf) · [第 4 章覆盖表](Chapter4Coverage.md) · [原书路线](BookMap.md#step-9) · [P1-01](#p1-01) · [P1-02](#p1-02) · [P1-03](#p1-03) · [P1 联合验收](#p1)

**已验收 3 / 15 项。** 初审没有 P0 项。三项 P1 已联合验收，尚余 P2 九项、P3 三项。第 4 章原书路线 3/3 与整改分开计数。稳定版仍为 [v0.3.0](Release.md#v0-3-0)。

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
| P2-01 | 空域、非开域以及候选函数延拓的语义 | 待处理 |
| P2-02 | 输入系数变号时的光滑可行下界 | 待处理 |
| P2-03 | 保持时长、控制和实际轨迹的对应关系 | 待处理 |
| P2-04 | 由保持条件独立推出终点可行性 | 待处理 |
| P2-05 | 式 (4.27) 直接分支缩小控制区间与冲突的实例 | 待处理 |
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

以上为本地验收范围。远端分支、合并请求和主分支的检查结果以 [GitHub Actions](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions) 对应提交为准。后续 P2、P3 继续单独跟踪。

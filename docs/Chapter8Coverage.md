# 第 8 章逐式核查 · 分层最优控制与安全恢复

[路线 12](BookMap.md#step-12) · [自由终时规划](#planning) · [归一化与反例 169](#normalization) · [参考执行](#execution) · [第 8.1 节下游用例](LibraryUsage.md#free-reference)

[第 8.2.1 节](#hamiltonian) · [充分条件与迁移](#transfer) · [终时变分](#variation) · [必要性与反例 170](#stationarity) · [饱和](#saturation) · [独立下游](LibraryUsage.md#free-extremal) · [验收](#verification821)

[式 (8.15)–(8.16)](#physical822) · [参考一致性](#feedback822) · [式 (8.23) 沿解导数](#moving822) · [误差界](#estimate822) · [应用条件](#soft822) · [验收](#verification822)

[三族硬约束](#hard8222) · [扰动传播](#disturbed8222) · [沿解安全](#safe8222) · [共同输入](#joint8222) · [验收](#verification8222)

[联合控制器](#rows8223) · [矩阵与可行性](#geometry8223) · [积分最优性](#cost8223) · [采样间安全](#hold8223) · [备注 8.1](#remark81) · [验收](#verification8223)

[式 (8.35)–(8.36)](#robust8231) · [首次到达](#deadline8231) · [式 (8.37)](#program8231) · [增长与取到性](#optimum8231) · [式 (8.38)](#cost8231) · [实际执行与切换](#executed8231) · [验收](#verification8231)

[正阶与定义 8.1](#degree8232) · [式 (8.39)–(8.40)](#rows8232) · [受限输入](#authority8232) · [固定阶段](#phase8232) · [多阶段与时间上界](#finite8232) · [验收](#verification8232)

本页覆盖第 8.1 节至第 8.2.3.2 节的式 (8.1)–(8.40)，原书印刷第 110–120 页（PDF 第 126–136 页）。沿用第 1 章式 (1.1)–(1.5) 对运行代价、终端代价和过程约束的区分，复用第 2.5 节的控制仿射系统与输入盒。稳定基线为 `v0.7.0`。七个阶段的开发基线依次为 `039bd7a`、`9f9dc97`、`7764a6c`、`fe042a9`、`efc51a8`、`4bfd0c0`、`8a89d1b`。高阶恢复按附条件的定理验收，项目版本仍为 `0.7.0`。

**为何要分两步检查？** 第一步同时选择终时、轨迹和控制。第二步固定参考及其终时，允许实际动力学有扰动，优化的是输入跟踪误差。两步的比较对象和代价都可能不同。即使第一步内部仅做归一化，若分母取决于终时，也需要重新验证最优性。

<a id="planning"></a>

## 式 (8.1)–(8.4) 自由终止时间的参考规划

[`Plan` 与 `FreeOCP`](../ILeanSafeAutonomyCBF/OptimalControl/Reference.lean#L22) 将过程写成 $p=(T,x,u)$。每个候选使用自己的闭区间 $[t_0,T]$，本次限定 $T>t_0$，采用该区间上的经典解。不同候选允许终时不同，区间外的函数值不参与比较。

| 原书位置 | 核查内容 | Lean 接口 |
|---|---|---|
| (8.1) | $I(p)=\int_{t_0}^T C(x(t),u(t),t)\,dt$，$J_\beta(p)=\beta(T-t_0)+I(p)$。$C\ge0$，书中取 $\beta\ge0$。 | `CostIntegrable`、`effort`、`cost` |
| (8.2) | 指定初值，硬目标为 $x(T)=x_f$。软目标改用 $w\lVert x(T)-x_f\rVert^2$ 作为附加代价。 | `Admissible.start`、`Feasible.terminal`、`softCost` |
| (8.3) | 在全段对每项安全约束要求 $b_j(x(t))\ge0$。每个 $b_j$ 为 $C^1$。 | `Admissible.safe` |
| (8.4) | $x(t)\in X$ 且逐分量满足 $x_{\min}\le x(t)\le x_{\max}$，状态能力限制和安全约束分开记录。 | `Admissible.domain`、`Admissible.state` |
| (2.11) 与 (2.19) | 标称动力学 $\dot x=f(x)+g(x)u$ 和输入盒 $u(t)\in U$。 | `Admissible.solution`、`Admissible.inputs` |

`Feasible` 汇集全部硬约束，`IsFeasible` 表示至少有一个这样的过程。这里以状态与控制信号为比较对象，未要求合成对所有初值都适用的反馈策略。书中要求严格遵守约束，按写出的非严格不等式允许盒边界和 $b_j=0$。约束在两个端点也要检查。

采用软目标时保留其余路径约束，按书意另取 $x_f\in X$ 和非负罚权，取 $w=1$ 对应书中所示平方罚项。硬终端可行时可由终点的域约束得出 $x_f\in X$。部分代数恒等式适用于更广的实参数。

- **积分与终端。** `Valid` 要求硬可行且运行代价可积，避免用 Lean 对不可积函数的积分默认值参与求优。硬可行时终端罚项消失。给定软问题的全局最优解，它也是硬问题最优解，当且仅当它命中目标。这个结论没有承诺有限罚权必能命中。
- **全局比较。** 同一终时只需比较运行积分，还须与所有其他终时的有效过程比较完整代价。`IsFeasible`、`IsOptimal` 和 `HasOptimum` 分开表述。非空有效域的可达代价集紧致足以保证取到最小值，单凭输入盒有界得不到这项假设。
- **必要条件。** `Necessary.optimal_iff` 先要求原问题取到最小值，且所有原最优解通过给定筛选。这样才可在全体有效且通过筛选的候选中比较。[回归测试](../Tests/FreePlanning.lean#L21)用已证的最早到达条件演示该逻辑，未预设任何极值原理。

[规划定理源码](../ILeanSafeAutonomyCBF/OptimalControl/FreePlanning.lean)

[FOC-001](TheoremIndex.md#foc-001) · [FOC-002](TheoremIndex.md#foc-002) · [FOC-003](TheoremIndex.md#foc-003) · [FOC-004](TheoremIndex.md#foc-004)

[FOC-005](TheoremIndex.md#foc-005) · [FOC-006](TheoremIndex.md#foc-006) · [FOC-007](TheoremIndex.md#foc-007)

<a id="normalization"></a>

## 式 (8.5)–(8.6) 自由终时下的代价归一化

设 $M_p=M(T_p)$，$\Delta_p=T_p-t_0$。按式 (8.5) 逐终时计算时，

$$
M(T)=\sup\{C(x,u,t)\mid x\in X,\ u\in U,\ t\in[t_0,T]\}.
$$

这里的 $x,u,t$ 在各自集合内独立取值，沿某一条轨迹求最大值可能低估尺度。`IsScale` 要求对每个有效终时有严格正的有限上确界。其存在等价于每个相应值集有上界且含正值。该尺度随终时单调不减，并控制沿程代价。$C\equiv0$ 且有有效过程时，[该尺度不存在](../Tests/FreePlanning.lean#L131)。此时仍可以证明[软硬目标同时取优及可达代价集紧致](../Tests/FreePlanning.lean#L108)。下文的正尺度比较公式也适用于外部指定的尺度，后者若要解释为原式，还须单独验证 `IsScale`。

[FOC-008](TheoremIndex.md#foc-008) · [FOC-009](TheoremIndex.md#foc-009) · [FOC-010](TheoremIndex.md#foc-010) · [FOC-011](TheoremIndex.md#foc-011)

### 固定权重与逐终时换权

在 $0\le\alpha<1$、$M_p>0$ 下定义

$$
\beta_p=\frac{\alpha M_p}{1-\alpha},\qquad
R_p=\beta_p\Delta_p+I(p),\qquad
N_p=\alpha\Delta_p+(1-\alpha)\frac{I(p)}{M_p}
    =(1-\alpha)\frac{R_p}{M_p}.
$$

若所有有效过程共用 $m>0$，固定 $\beta=\alpha m/(1-\alpha)$ 后，$N$ 是 $J_\beta$ 乘以同一正常数。于是所有成对排序、并列关系和最优解集一致，无须先假设最优解存在。反过来，给定 $\beta\ge0$，可取 $\alpha=\beta/(\beta+m)$。

当 $0<\alpha<1$ 时，两个终时按 (8.5) 换出同一个权重，当且仅当尺度相同。$\alpha=0$ 时直接取 $\beta=0$，共同正尺度下最小化运行积分。此时书中提到的乘数 $\alpha/\beta$ 是 $0/0$，应直接用 $(1-\alpha)/m$。$\alpha=1$ 时单独按 (8.6) 解释为在同一有效域内最小化终时，不能代入 (8.5) 计算有限权重。

[FOC-012](TheoremIndex.md#foc-012) · [FOC-013](TheoremIndex.md#foc-013) · [FOC-014](TheoremIndex.md#foc-014) · [FOC-015](TheoremIndex.md#foc-015) · [FOC-016](TheoremIndex.md#foc-016)

[FOC-017](TheoremIndex.md#foc-017) · [FOC-018](TheoremIndex.md#foc-018) · [FOC-020](TheoremIndex.md#foc-020)

### 变化尺度下，哪些最优解可以保留？

给定各候选的正尺度，$N_p\le N_q$ 当且仅当 $R_p M_q\le R_q M_p$。只需对每个有效 $q$ 验证这一不等式，就能判定有效的 $p$ 是否为归一化最优解。

更强的问题是两套最优解是否完全相同。以固定权重的 $J_\beta$ 或逐终时换权的 $R$ 为原目标 $J$，设其已有一个全局最优解 $p$。[`normalized_argmin_iff`](../ILeanSafeAutonomyCBF/OptimalControl/Normalization.lean) 给出充要条件。对所有有效 $q$ 同时要求

1. 若 $J(q)=J(p)$，则 $R_p M_q=R_q M_p$，所有原最优解继续并列。
2. 若 $J(q)>J(p)$，则 $R_p M_q<R_q M_p$，其余过程仍严格落后。

第一条防止丢失原有的并列最优解，第二条防止引入新的最优解或使原最优解落败。非最优解之间无需保持排序。这里需要原目标取到最小值，未覆盖两个最优解集都为空的情形。

[FOC-019](TheoremIndex.md#foc-019) · [FOC-021](TheoremIndex.md#foc-021) · [FOC-022](TheoremIndex.md#foc-022)

### 反例 169 与同模型对照

取 $\dot x=u$，$x(0)=0$，$x(T)=1$，$x,u\in[0,1]$，$b(x)=x$，$C=1+48\max(0,t-1)^2$。输入上界推出 $T\ge1$，反过来每个这样的 $T$ 都可由常输入 $1/T$ 实现。此时 $I=T+16(T-1)^3$，精确上确界 $M=1+48(T-1)^2$ 在终点达到。

固定 $\beta=1$ 并取 $\alpha=1/2$。表中的 $R$ 使用各自终时重算的 $\beta_p=M_p$。

| 过程 | $T$ | 常输入 | $I$ | $M$ | $J_1$ | $R$ | $N$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| A | 1 | 1 | 1 | 1 | 2 | 2 | 1 |
| B | 5/4 | 4/5 | 3/2 | 4 | 11/4 | 13/2 | 13/16 |

$J_1$ 和 $R$ 都严格偏好 A，$N$ 严格偏好 B。进一步，两个未归一化目标的最优解均恰为 $T=1$ 的有效过程，其归一化代价全为 1。B 排除了所有这些过程。$N$ 在 $[1,2]$ 上连续并取到最小值，$T>2$ 时仅时间项就大于 1。因此原问题与归一化问题都取到最小值，且最优解集不相交。B 用于证明严格改善，无须声称 B 是归一化全局最优解。

[反例 169 登记](Assumptions.md#free-normalization-169) · [反序及全局证据](../Tests/Counterexamples/FreeNormalization.lean#L189) · [归一化最小值存在](../Tests/Counterexamples/FreeNormalization.lean#L210)

保留同一模型和固定比较目标 $J_1$，只把归一化偏好改为 $\alpha=9/10$。令 $d=T-1\ge0$，则

$$
10M(T)(N-1)=d(10-48d+448d^2),\qquad
10-48d+448d^2=(2-12d)^2+6+304d^2>0 .
$$

故此时两套最优解都恰好在 $T=1$ 取得。[这个正例](../Tests/FreePlanning.lean#L80)说明即便无法逐终时换出同一固定权重，具体问题仍可能保留最优解集。

<a id="execution"></a>

## 式 (8.7)–(8.8) 执行约束与参考跟踪

原书印刷第 111–112 页（PDF 第 127–128 页）。[执行数据](../ILeanSafeAutonomyCBF/OptimalControl/ReferenceTracking.lean#L29)固定参考过程 $(x^\ast,u^\ast)$、正时长区间 $[t_0,t_f]$ 和扰动信号 $w$。每个候选都用自身状态计算参考输入，默认取 $u^\ast(t)$。参考可以来自简化模型，接口没有假设它天然满足原标称系统的动力学或最优性。

$$
\dot x=f(x)+g(x)u+w,\qquad
J_{\rm tr}=\int_{t_0}^{t_f}\lVert u(t)-h(u^\ast(t),x^\ast(t),x(t))\rVert^2\,dt .
$$

[执行可行性](../ILeanSafeAutonomyCBF/OptimalControl/ReferenceTracking.lean#L56)逐点检查状态域、状态盒、输入盒、各 HOCBF 行及可选 CLF 行，保留初值，不强制终端等式。`high` 和 `clf` 是待指定的输入允许集。取 `clf` 为全集表示未启用 CLF。仅给一组任意允许集并不能保证物理安全。

若沿解存在满足 $g(x)v_t(u)=g(x)u+w$ 的等效输入，且执行行的允许集经 $v_t$ 映入相应 HOCBF 输入集，就可在初始交集、沿解可微、低层输入系数消失和增益符号条件下[推出物理安全](../ILeanSafeAutonomyCBF/OptimalControl/ReferenceTracking.lean#L102)。

[精确跟踪](../ILeanSafeAutonomyCBF/OptimalControl/ReferenceTracking.lean#L149)可行时，零代价达到全局最小值。此时任何误差连续的最优执行都必须逐点跟踪。以 $\dot x=u+w$、$x(0)=0$、$x^\ast(t)=t$、$u^\ast=1$ 为例，取 $w=1$、$h=u^\ast-1+x^\ast-x$ 和移动参考 CLF $V=(x-t)^2$。[执行 $u=0$](../Tests/ReferenceTracking.lean#L114) 满足 $x(t)=t$，可由等效输入 $u+1$ [证明安全](../Tests/ReferenceTracking.lean#L137)，也达到跟踪最优。但同一状态和输入满足标称方程要求扰动在闭段上[处处为零](../ILeanSafeAutonomyCBF/OptimalControl/ReferenceTracking.lean#L75)。

**回到原规划。** 扰动为零后，还要逐个核对物理安全约束、终端等式及原运行代价的可积性。这些条件合起来恰好使可行执行[进入原规划的比较域](../ILeanSafeAutonomyCBF/OptimalControl/ReferenceTracking.lean#L87)。若参考已经在原规划中达到全局最优，同一时域的执行继承最优性还要求[运行代价积分相等](../ILeanSafeAutonomyCBF/OptimalControl/ReferenceTracking.lean#L125)，因为此时时间项相消。

在无扰动算例中，令 $u\in[0,2]$、$x\in[0,1]$、$b(x)=x$、$C=(u-1)^2$、目标 $x=1$。[直接回放](../Tests/ReferenceTracking.lean#L68)单位速度计划可达到零跟踪代价，在 $\beta=0$ 时也达到原规划最优。改取 $\beta=2$，单位速度执行一秒的规划代价为 $2$，速度 $2$ 执行半秒仅为 $3/2$。[后者可改善原规划，却不在本次跟踪的比较域中](../Tests/ReferenceTracking.lean#L100)。

[FOC-023](TheoremIndex.md#foc-023) · [FOC-024](TheoremIndex.md#foc-024) · [FOC-025](TheoremIndex.md#foc-025) · [FOC-026](TheoremIndex.md#foc-026)

[FOC-027](TheoremIndex.md#foc-027) · [FOC-028](TheoremIndex.md#foc-028) · [FOC-029](TheoremIndex.md#foc-029) · [FOC-030](TheoremIndex.md#foc-030) · [FOC-031](TheoremIndex.md#foc-031)

[独立下游算例](../integration/Downstream/IntegralDemo/FreeReference.lean)改用 $C=u^2$，固定目标 CLF 采用 $V=(x-1)^2$，参考输入由实际位置与移动参考共同决定。该例给出从跟踪最优回到全局规划最优的一组具体充分条件，详见[调用说明](LibraryUsage.md#free-reference)。

<a id="verification"></a>

## 第 8.1 节本地验收

开发基线 `039bd7a`，对照稳定版 `v0.7.0`。Lean 与 Mathlib 均为 `v4.37.0-rc2`。以下数字对应本节完成时的本地工作树，项目版本仍为 `0.7.0`。

| 检查 | 验收结果 |
|---|---|
| `lake --no-cache build`、`lake --no-cache build Checks`、`lake --no-cache test` | 通过。公理审计覆盖 844 个模块、22,099 个声明（含自动生成项）。总入口、索引、历史均为 1,623 条。 |
| 本节直接调用 | [规划与归一化](../Tests/FreePlanning.lean)及[参考执行](../Tests/ReferenceTracking.lean)的测试证明直接调用全部 31 条新增公开定理。另有[反例 169](../Tests/Counterexamples/FreeNormalization.lean#L237)的独立证明。 |
| `leanchecker --verbose` | 主库含总入口 274 个、示例 142 个、测试 428 个、下游 93 个，共 937 个模块。各组重放清单与源文件集合一致，补测后的 `Tests.FreePlanning` 另行重放通过。 |
| 独立下游 | 复制主库源码和依赖清单至独立路径，从新的 Lake 项目引用，复用锁定的 9 个第三方依赖检出目录。主库和下游各自重新构建，核对源码与编译产物清单，另行重放全部 93 个下游模块。 |
| 独立导入与证明依赖 | 从总入口检查全部公开声明，仅涉及 `propext`、`Classical.choice`、`Quot.sound` 三项标准公理。核对[下游算例](LibraryUsage.md#free-reference)中积分换算、归一化等价、执行有效性、安全及最优性等七项直接调用，并编译使用文档中的权重换算示例。 |

本次独立复用使用开发源码的本地路径依赖。稳定版标签不包含本节内容。当时尚未推导最优性必要条件。后续进展见[第 8.2.1 节](#hamiltonian)。

<a id="hamiltonian"></a>

## 第 8.2.1 节 · 最优轨迹规划

原书印刷第 112–113 页（PDF 第 128–129 页）。式 (8.9)–(8.14) 给出了线性动力学下的轨迹规划模型、哈密顿函数与非活跃弧上的极值方程。下表区分一般恒等式、真正从最优性推出的命题和单独用于验证全局最优的判据。

| 要判断的命题 | 本节结论 |
|---|---|
| 给定候选是否满足式 (8.12)–(8.14)？ | [`Extremal`](../ILeanSafeAutonomyCBF/OptimalControl/Hamiltonian.lean#L46) 表述经典方程及终端协态条件，可逐项验证。 |
| 最优过程为什么满足极值方程？ | 一般模型上证明沿双侧有效族的代价导数为零。对平方输入加时变代价的单积分器，进一步从最优性推导协态、驻值和横截方程。 |
| 方程成立就满足硬约束吗？ | [输入上界改为 $1/2$](../Tests/TripBoundary.lean#L21) 后，一秒匀速仍满足简化极值方程并命中终点，却违反输入盒。 |
| 满足硬约束就有极值协态吗？ | [下游对照](../integration/Downstream/IntegralDemo/FreeExtremal.lean#L117)给出可行过程，驻值和横截方程对同一终端协态给出冲突的值。 |
| 可行且满足极值方程与哈密顿函数逐时极小，能保证终时局部最优吗？ | [同一模型下改变时间权重](../Tests/Counterexamples/FreeStationarity.lean#L247)，构造任意近且代价更低的匀速过程。 |
| 终时局部最优、逐时极小能保证全局最优吗？ | [反例 170](Assumptions.md#stationarity-170)否定该推论。若补充固定终时取优及整个可达域的最优值凸性，则可使用[全局判据](#transfer)。 |

### 线性模型、乘子与极值方程

[式 (8.9)](../ILeanSafeAutonomyCBF/OptimalControl/Hamiltonian.lean#L62) 采用 $\dot x=Ax+Bu$。只有模型的漂移与输入映射确实等于 $Ax$ 和 $B$ 时，才用该式替代原规划动力学。协态 $\lambda(t)$ 取值于状态空间的连续对偶，$\lambda\circ A$ 和 $\lambda\circ B$ 对应有限维列向量记法中的 $A^\top\lambda$ 和 $B^\top\lambda$。

[式 (8.10)](../ILeanSafeAutonomyCBF/OptimalControl/HamiltonianRows.lean#L88) 将输入上下界、状态上下界和安全约束统一写成五组残差 $g\le0$。安全残差为 $-b_j(x)$，在增广哈密顿函数中贡献 $-\mu_{e,j}b_j(x)$。采用 $\mu\ge0$、$\mu g=0$。严格约束对应零乘子。对活跃行 $g=0$，仅靠互补性无法推出 $\mu>0$。

**点值与偏导。** 在互补点上，[增广与简化函数值相等](../ILeanSafeAutonomyCBF/OptimalControl/HamiltonianRows.lean#L98)。对固定乘子求导时，非零乘子仍会进入输入偏导和状态偏导。若各路径不等式全部严格，所有路径乘子均为零，[冻结当前乘子后可对任意试探状态和控制改用简化函数](../ILeanSafeAutonomyCBF/OptimalControl/HamiltonianRows.lean#L106)。

[式 (8.11)–(8.14)](../ILeanSafeAutonomyCBF/OptimalControl/Hamiltonian.lean#L84) 取正常乘子归一为 1，目标固定，无终端代价，保留运行代价的显式时间依赖。给定沿过程真实存在的偏导，经典极值方程可等价展开为

$$
H=C+\lambda(Ax+Bu)+\beta,\qquad H(T)=0,\qquad \lambda(T)=\nu,
$$

$$
\dot\lambda=-(C_x+\lambda\circ A),\qquad C_u+\lambda\circ B=0.
$$

硬目标残差 $x(T)-x_f$ 对状态的导数为恒等映射，故终端协态等于等式乘子 $\nu$。这些方程本身不含动力学可行性、严格路径约束或最优性。此处核对经典函数形式，未推导一般状态约束的测度乘子、弧段接合条件或异常极值原理。

### 活跃上界可以对应零乘子

取 $\dot x=u$，$x(0)=0$，$x(T)=1$，$-1\le u\le1$，$-2\le x\le2$，$b=x+1$，$C=u^2$。对每个 $\beta\ge1$，[单位速度执行一秒即达全局最优](../Tests/Hamiltonian.lean#L35)。事实上，任何可行过程都有 $T\ge1$，而 $J\ge\beta T+1/T$，右侧与 $\beta+1$ 的差为 $(T-1)(\beta T-1)/T\ge0$。

输入上界全程活跃，其余四类路径不等式严格。在终点，增广函数取零和对输入的驻值条件分别给出 $1+\lambda(T)+\beta=0$、$2+\lambda(T)+\mu_a(T)=0$，故[必有 $\mu_a(T)=\beta-1$](../Tests/Hamiltonian.lean#L71)。取 $\lambda(t)=\nu=-(1+\beta)$、$\mu_a(t)=\beta-1$，其余乘子全为零，得到[全段证书](../Tests/Hamiltonian.lean#L109)。

- [$\beta=1$](../Tests/Hamiltonian.lean#L121) 时，上界虽活跃，终点乘子必须为零，全段也可取零。若要求严格正乘子，将排除这个最优解。
- [$\beta=2$](../Tests/Hamiltonian.lean#L135) 时，同一过程的终点上界乘子为 1。增广函数满足驻值，简化函数对输入的偏导却为 $-1$。

原书式 (8.10) 后关于活跃乘子严格为正的叙述需要额外的严格互补假设。该退化情形在[乘子回归测试](../Tests/Hamiltonian.lean#L121)中单独验证。即使终点乘子被迫为零，一般也不能仅凭这个端点断言所有形式的弧段乘子处处为零。

**方程与偏导**

[FOC-032](TheoremIndex.md#foc-032) · [FOC-033](TheoremIndex.md#foc-033) · [FOC-034](TheoremIndex.md#foc-034) · [FOC-035](TheoremIndex.md#foc-035) · [FOC-036](TheoremIndex.md#foc-036)

**约束与乘子**

[FOC-037](TheoremIndex.md#foc-037) · [FOC-038](TheoremIndex.md#foc-038) · [FOC-039](TheoremIndex.md#foc-039) · [FOC-040](TheoremIndex.md#foc-040)

[FOC-041](TheoremIndex.md#foc-041) · [FOC-042](TheoremIndex.md#foc-042) · [FOC-043](TheoremIndex.md#foc-043)

<a id="transfer"></a>

## 简化规划与全局充分条件

### 从固定终时到全局比较

记 $S$ 为有效过程的终时集合。若每个 $T\in S$ 上都能取到最小总代价 $F(T)$，[`TimeProfile`](../ILeanSafeAutonomyCBF/OptimalControl/PlanningTransfer.lean#L80) 给出两项独立的检验。

1. 在候选自身的终时 $T_p$，它必须满足 $J_\beta(p)=F(T_p)$。
2. 对每个 $T\in S$，必须有 $F(T_p)\le F(T)$。

当 $p$ 有效时，两项合起来等价于全局最优。若 $T_p$ 为内点且 $F$ 可导，全局最优必推出 $F'(T_p)=0$。若 $F$ 在整个 $S$ 上凸，可用驻值条件代替第 2 项，仍须保留第 1 项。这里需要检验最优值随终时的变化，运行代价对输入的凸性无法单独提供该结论。

若其他终时的最小值是否取到尚不清楚，也可使用[凸下界判据](../ILeanSafeAutonomyCBF/OptimalControl/PlanningTransfer.lean#L108)。用一个凸函数从下方估计所有有效过程的总代价，在候选处取等号。只要它在该点的导数 $d$ 对所有有效 $q$ 都满足 $d(T_q-T_p)\ge0$，便能由割线斜率与导数的关系完成全局比较。

[边界测试](../Tests/PlanningTransfer.lean#L86)取 $\dot x=u$、$0\le u\le1$，从 0 到 1，代价仅为时间。任意变化的输入都受速度上界限制，故 $S=[1,\infty)$。在该域上 $F(T)=T$，最优终时 1 处的导数为 1，恰好符合上述方向条件。

### 简化规划返回原问题

在[只放松约束](../ILeanSafeAutonomyCBF/OptimalControl/PlanningTransfer.lean#L37)时，保持动力学、初时、端点及目标一致。放松问题的最优解已经具备原代价的可积性，若再满足原硬约束，就能胜过或追平每个原问题竞争者。将上例输入上界从 1 放宽到 2 后，[半秒到达的放松最优解](../Tests/PlanningTransfer.lean#L125)违反原输入上界。

改变动力学或权重后，可用[跨模型迁移定理](../ILeanSafeAutonomyCBF/OptimalControl/PlanningTransfer.lean#L27)。先确认候选在原模型有效，再给出把每个原有效过程送入简化模型有效域的映射，并证明原代价的严格次序在映射下仍严格。若候选的像已在简化模型最优，原模型中就不可能存在更优的竞争者。

[漂移变换正例](../Tests/PlanningTransfer.lean#L139)采用 $\dot x=-1+v$、$0\le v\le2$，以 $v=u+1$ 保持原轨迹和时间代价。[丢失严格排序的对照](../Tests/PlanningTransfer.lean#L162)将时间权重从 1 调成 0，且运行代价恒为 0。两秒到达的过程在简化目标下与一秒到达并列，返回原问题后却严格落后。

**模型迁移**

[FOC-044](TheoremIndex.md#foc-044) · [FOC-045](TheoremIndex.md#foc-045) · [FOC-046](TheoremIndex.md#foc-046)

**最优值与凸性**

[FOC-047](TheoremIndex.md#foc-047) · [FOC-048](TheoremIndex.md#foc-048) · [FOC-049](TheoremIndex.md#foc-049) · [FOC-050](TheoremIndex.md#foc-050)

<a id="variation"></a>

## 可行性、终时邻域与一般一阶变分

[`TimeLocal`](../ILeanSafeAutonomyCBF/OptimalControl/TimeVariation.lean#L25) 在第 8.1 节的有效域上定义。令 $\mathcal V$ 表示满足全部硬约束且运行代价可积的过程。要求 $p\in\mathcal V$ 且

$$
\exists\varepsilon>0,\quad \forall q\in\mathcal V,\quad
\lvert T_q-T_p\rvert<\varepsilon\ \Longrightarrow\ J_\beta(p)\le J_\beta(q).
$$

邻域约束只施加在终时上。即使某条路径离 $p$ 很远，只要终时足够近，它也参加比较。因此该性质蕴含同一终时上对全部有效过程最优。它不同于仅允许状态或控制小扰动的局部最优概念。

**双侧变分。** 取实参数族 $\gamma(s)$，要求中心 $s_0$ 的终时与代价同 $p$，邻域内都有效，且终时在中心连续。由连续性，足够小的参数变化保持终时位于上述邻域内。于是 $s\mapsto J_\beta(\gamma(s))$ 在 $s_0$ 有局部最小值。若沿该族的导数确实存在，[费马必要条件](../ILeanSafeAutonomyCBF/OptimalControl/TimeVariation.lean#L38)给出

$$
\left.\frac{d}{ds}J_\beta(\gamma(s))\right|_{s=s_0}=0.
$$

这一步适用于一般 `FreeOCP`。它不预设协态存在。要从中得到具体控制方程，仍须构造允许的变分并计算导数。以下在一类模型上完整执行这两步。

[FOC-051](TheoremIndex.md#foc-051) · [FOC-052](TheoremIndex.md#foc-052) · [FOC-053](TheoremIndex.md#foc-053)

<a id="stationarity"></a>

## 单位位移模型的最优性必要条件与反例 170

### 第一步 · 从全体控制得到最优值

[`QuadraticTrip.P`](../ILeanSafeAutonomyCBF/OptimalControl/QuadraticTrip.lean#L35) 固定 $x(0)=0$、$x(T)=1$、$\dot x=u$、$\lvert u\rvert\le c$、$\lvert x\rvert\le 2$、$b=x+1$，取 $C=u^2+r(t)$，其中 $r$ 非负连续。保持正时长、闭段经典解和硬终点。书中取 $\beta\ge0$，不依赖此符号的结论允许任意实权重。

1. 中值定理推出 $1/T\le c$。反向取匀速 $u=1/T$ 得到所有可达终时 $S=\{T>0:1/T\le c\}$。
2. 任取常数 $z$。将 $2zx-z^2t$ 的导数与 $u^2$ 比较，差为 $(u-z)^2\ge0$。由此在任意子区间 $[a,b]$ 得到

$$
2z(x(b)-x(a))-z^2(b-a)\le\int_a^b u^2\,dt .
$$

3. 取 $[a,b]=[0,T]$，$z=1/T$，得到 $J_\beta\ge F(T)$，等号可由匀速达到。这里

$$
F(T)=\beta T+1/T+\int_0^T r(t)\,dt.
$$

4. 若 $p$ 终时局部最优，则同终时比较迫使它取等号。令 $v=1/T$，在 $[0,t]$ 取 $z=v+y$，在 $[t,T]$ 取 $z=v$。相加后得到 $2y(x(t)-vt)\le y^2t$。取 $y=(x(t)-vt)/T$，由 $0\le t\le T$ 及 $T>0$ 推出 $y=0$。于是 $x(t)=vt$；区间内导数唯一性再给出 $u(t)=v$，包括两个端点。

[等号情形的 Lean 证明](../ILeanSafeAutonomyCBF/OptimalControl/QuadraticTrip.lean#L174)没有假定输入连续，也没有把“几乎处处相同”直接升级为“逐点相同”。

[FOC-054](TheoremIndex.md#foc-054) · [FOC-055](TheoremIndex.md#foc-055) · [FOC-056](TheoremIndex.md#foc-056) · [FOC-057](TheoremIndex.md#foc-057) · [FOC-058](TheoremIndex.md#foc-058)

### 第二步 · 从双侧变分得到式 (8.12)–(8.14)

当 $v<c$ 时，控制有严格裕量。终时在 $T$ 两侧小幅变化时，取 $u_s=1/s,\ x_s(t)=t/s$ 仍能命中目标并严格满足各路径不等式。对这个过程族的总代价应用上一节的一阶条件，结合微积分基本定理得

$$
F'(T)=\beta+r(T)-1/T^2=0.
$$

对原最优过程取 $\lambda(t)=\nu=-2v$。该模型 $A=0$、$B=1$，$C_x=0$、$C_u=2u$。由已证的全段匀速可知 $\dot\lambda=0$、$2u+\lambda=0$，且

$$
H(T)=v^2+r(T)-2v^2+\beta=F'(T)=0.
$$

[`timeLocal_extremal`](../ILeanSafeAutonomyCBF/OptimalControl/TripStationarity.lean#L107)从最优性得到原过程的方程。相比之下，[`extremal_trip`](../ILeanSafeAutonomyCBF/OptimalControl/TripStationarity.lean#L100)只将给定平衡等式转成方程。二者的前提不同。

全局最优当然也满足终时局部最优。因此[`necessary`](../ILeanSafeAutonomyCBF/OptimalControl/TripStationarity.lean#L115)给出一个包含饱和分支的必要判据。将它送入第 8.1 节的[筛选定理](../Tests/TripBoundary.lean#L66)后，还要提供最小值取到性并比较全部通过筛选的有效过程。

[FOC-059](TheoremIndex.md#foc-059) · [FOC-060](TheoremIndex.md#foc-060) · [FOC-061](TheoremIndex.md#foc-061) · [FOC-062](TheoremIndex.md#foc-062) · [FOC-063](TheoremIndex.md#foc-063)

[FOC-064](TheoremIndex.md#foc-064) · [FOC-065](TheoremIndex.md#foc-065) · [FOC-066](TheoremIndex.md#foc-066) · [FOC-067](TheoremIndex.md#foc-067)

### 第三步 · 检验逆命题

[反例 170 汇总](../Tests/Counterexamples/FreeStationarity.lean#L207)取 $c=2$、$\beta=1/8$、$r(t)=7(2-t)^2/8$。匀速一秒的过程 A 全段严格满足路径不等式，且

$$
H(t,u)=(u-1)^2+\tfrac78((2-t)^2-1).
$$

因此 $u=1$ 是每个时刻唯一的哈密顿极小点。沿 A 有 $H(1)=0$，而 $H(0)=21/8$。显含时间时不能由终点等式推断全段为零。因式分解得

$$
F(T)-F(1)=\frac{(T-1)^2\left[7(T-2)^2-4\right]}{24T}.
$$

凡 $0<\lvert T-1\rvert<1/5$，最优值严格更高。同终时并列者的状态与输入在闭段上必须和 A 一致。取两秒匀速的 B，代价却从 $19/6$ 降至 $37/12$。B 仅为改进见证，它自身的 $F'(2)=-1/8$，也不满足内点必要条件。原问题另有全局最优解，详见[反例 170 登记](Assumptions.md#stationarity-170)。

### 第四步 · 极值方程能否保证局部最优

保留前述模型和 $r(t)$，仅将时间权重改为 $\beta=65/288$。改记此时的固定终时最优值为 $G$。取 $T_*=3/2$、$u=2/3$、$\lambda=\nu=-4/3$。此时 $\beta+r(T_*)=4/9$，简化极值方程成立，且 $H(t,v)-H(t,2/3)=(v-2/3)^2$。然而[另一次因式分解](../Tests/Counterexamples/FreeStationarity.lean#L230)给出

$$
T\big(G(T)-G(3/2)\big)=
\frac{(T-3/2)^2\big(84(T-3/2)^2-61\big)}{288}.
$$

任给 $\varepsilon>0$，取 $d=\min(\varepsilon/2,1/2)$，令 $T=3/2+d$。右端严格为负，新的匀速过程有效，并在任意小的终时邻域内改善代价。[Lean 证明](../Tests/Counterexamples/FreeStationarity.lean#L247)表明，即使再要求每个时刻的哈密顿函数唯一取到最小值，仍不能从极值方程推出终时局部最优。这个对照和反例 170 共用动力学、约束与运行代价，时间权重不同。

<a id="saturation"></a>

## 单侧终时变分与输入饱和

在边界 $1/T=c$，缩短终时可能不可行。延长终时时匀速候选仍然有效，比较右侧差商并取极限得到 $F'(T)\ge0$。以 $v=1/T$ 定义

$$
\mu_a=T F'(T),\qquad \lambda(t)=\nu=-2v-\mu_a.
$$

其他四组乘子取零。内点时已证 $F'(T)=0$，饱和时 $v-c=0$。由此统一得到 $\mu_a\ge0$、$\mu_a(v-c)=0$。代回式 (8.10)，控制偏导为 $2v+\lambda+\mu_a=0$，状态偏导与常协态导数均为零，终端值为 $F'(T)-\mu_a v=0$。这给出[全段增广条件](../ILeanSafeAutonomyCBF/OptimalControl/TripBoundary.lean#L77)。

[边界回归](../Tests/TripBoundary.lean#L32)在 $c=1,\ \beta=2,\ r=0$ 下证明全局最优与右导数严格为正同时成立，没有任何协态能够补救被错误套用的简化方程。状态盒与安全约束在该单位位移模型中始终不活跃，没有据此处理一般状态边界弧。

[FOC-068](TheoremIndex.md#foc-068) · [FOC-069](TheoremIndex.md#foc-069) · [FOC-070](TheoremIndex.md#foc-070)

<a id="verification821"></a>

## 第 8.2.1 节本地验收

[独立下游算例](LibraryUsage.md#free-extremal)另取输入上界 3、时间权重 4 和 $r=0$。在 $[1/3,\infty)$ 上证明 $F(T)=4T+1/T$ 凸，得到 $T=1/2$、最小代价 4。对任意最优过程都能恢复整个闭段上的 $x=2t,\ u=2$，并给出协态 $-4$。一秒匀速过程虽然有效，代价为 5，无法满足全部极值方程。

开发基线 `9f9dc97`，稳定基线 `v0.7.0`。Lean 和 Mathlib 均为 `v4.37.0-rc2`。以下记录对应本次本地工作树，项目版本保持 `0.7.0`。

| 检查 | 验收结果 |
|---|---|
| 全库构建与审计 | `lake --no-cache build`、`lake --no-cache build Checks`、`lake --no-cache test` 均通过。公理审计覆盖 855 个模块和 22,407 个声明（含自动生成项）。总入口、索引和历史均为 1,662 条。 |
| `leanchecker --verbose` | 主库含总入口 281 个模块、示例 142 个、测试 432 个、项目下游 94 个，合计 949 个。独立源码快照下另重放 94 个下游模块。逐一核对模块名与数量，均与源码清单一致。补充时间权重对照后还单独重放了 `Tests.Counterexamples.FreeStationarity`。 |
| 直接调用 | 从[方程测试](../Tests/Hamiltonian.lean)、[最优性迁移测试](../Tests/PlanningTransfer.lean)、[边界测试](../Tests/TripBoundary.lean)与[反例 170](../Tests/Counterexamples/FreeStationarity.lean#L207)的证明项核对 35 条直接调用。独立下游另覆盖 FOC-061、062，使用指南的双侧变分示例另覆盖 FOC-052、053，合计覆盖全部 39 条新增公开定理与引理。 |
| 独立下游 | 另建仅以本地源码快照为路径依赖的消费者，复用已锁定的 9 个第三方依赖检出目录。比对源码、依赖修订及编译产物清单，在独立构建目录重建主库和下游。仅导入总入口逐条执行 `#check` 和 `#print axioms`，1,662 条均通过，依赖的公理限于 `propext`、`Classical.choice`、`Quot.sound`。 |
| 具体复用 | [FreeExtremal](../integration/Downstream/IntegralDemo/FreeExtremal.lean) 的编译后证明项直接引用 FOC-050、058、061、062、065、066。[只导入总入口的两段示例](LibraryUsage.md#free-extremal)也已在独立消费者环境编译。 |
| 路线及证据 | 路线与 README 一致。核对第 8 章 70 个编号和全库 170 个反例。证据检查器 27 项回归、发布脚本 13 项单元测试通过。本次未进行版本发布预检或发布。 |

本节将一般一阶变分、单积分器的必要性及带凸性假设的充分性分开验收。没有给一般模型添加未经证明的协态存在性公理。路线 12 第一项到此完成，后续在线控制和安全恢复仍单独计数。

<a id="physical822"></a>

## 式 (8.15)–(8.16) · 固定时域的物理跟踪

原书第 8.2.2 节引言从印刷第 113 页末开始。式 (8.15)–(8.19) 在第 114 页，第 8.2.2.1 节及式 (8.20)–(8.23) 在第 115 页（PDF 第 129–131 页）。以下固定计划 $(x^*,u^*,T)$ 和扰动信号 $w$，每条候选过程在共同区间 $[t_0,T]$ 上按自身实际状态求值。

$$
\dot x=f(x)+g(x)u+w,\qquad
u_{\rm ref}=F_U(u^*,x^*,x),\qquad
J=\int_{t_0}^T\lVert u(t)-u_{\rm ref}(t)\rVert^2\,dt .
$$

式 (8.15) 直接复用[第 8.1 节的积分与参考计算](../ILeanSafeAutonomyCBF/OptimalControl/ReferenceTracking.lean#L46)。即使两个候选使用相同计划，反馈参考也可能不同。与式 (8.8) 对照时，必须把允许的过程集合一并列出。

| 对象 | 要验证的条件 | 可用于什么结论 |
|---|---|---|
| [`Execution`](../ILeanSafeAutonomyCBF/OptimalControl/PhysicalTracking.lean#L25) | 终时、初值及式 (8.7) 的受扰解 | 配合沿解可微性与软行估计误差，无须预先假设状态盒或安全。 |
| [`Physical`](../ILeanSafeAutonomyCBF/OptimalControl/PhysicalTracking.lean#L31) | 执行另满足输入盒、模型域、状态盒及全部原始安全函数非负 | 作为式 (8.15) 物理竞争域。执行不附加规划层的硬终点。 |
| [`PhysicalOptimum`](../ILeanSafeAutonomyCBF/OptimalControl/PhysicalTracking.lean#L38) | 物理可行、代价可积，且代价不高于每个物理可行、代价可积的竞争者 | 固定时域的全局跟踪最优性。 |
| [`Tracking.Feasible`](../ILeanSafeAutonomyCBF/OptimalControl/ReferenceTracking.lean#L56) | 按式 (8.8) 检查给定行集合及已假设的状态和输入限制 | 可提取执行。要推出原始安全，须另证给定行能保证相应条件。 |

**两个方向的迁移。** 若行可行域包含在物理可行域中，且物理最优过程也通过各行，该过程在行域上最优。反过来，若某个物理最优过程通过各行，则对任意行最优解，只需再检查其物理可行性，即可确认物理最优。若存在物理可行、代价可积且代价为零的过程，则对物理可行、代价可积且输入误差连续的候选，物理最优等价于逐点精确跟踪反馈输入参考。检查见证的可积性可以排除 Lean 中不可积函数的积分默认取零的情形。

[零代价对照](../Tests/SoftTracking.lean#L57)取单位速度计划、实际速度 $\dot x=u-1$。输入始终等于 1，实际状态始终为 0，输入误差积分为零。该过程在两种竞争域内都最优，终点状态误差仍为 $-1$。测试中直接检查路径函数值，没有从微分约束推出硬安全。

[FOC-071](TheoremIndex.md#foc-071) · [FOC-072](TheoremIndex.md#foc-072) · [FOC-073](TheoremIndex.md#foc-073) · [FOC-074](TheoremIndex.md#foc-074) · [FOC-075](TheoremIndex.md#foc-075)

<a id="feedback822"></a>

## 式 (8.17)–(8.22) · 参考构造的一致性

以下 $J$ 是参与比较的有限坐标集合，$n$ 是其基数，$k\in J$，$z=x^*$。一致性检查指在 $x=z$ 时是否恢复 $u^*$ 或 $z_k$。函数为全定义的 Lean 表达式，解释原公式时须单独核实[正宽度](../ILeanSafeAutonomyCBF/OptimalControl/FeedbackReference.lean#L26)与[非零分母](../ILeanSafeAutonomyCBF/OptimalControl/FeedbackReference.lean#L29)。

| 原书 | 形式化及检查 | 一致点结论 |
|---|---|---|
| (8.17) | [指数输入](../ILeanSafeAutonomyCBF/OptimalControl/FeedbackReference.lean#L34)乘以 $\exp L$，$L=\sum_{j\in J}(z_j-x_j)/\sigma_j$，$\sigma_j>0$ | $L=0$，保留输入。 |
| (8.18) | [比值和输入](../ILeanSafeAutonomyCBF/OptimalControl/FeedbackReference.lean#L37)乘以 $\sum_{j\in J}z_j/x_j$，各 $x_j\ne0$ | 得到 $n u^*$。保留输入当且仅当 $n=1$ 或 $u^*=0$。 |
| (8.19) | [加性参考](../ILeanSafeAutonomyCBF/OptimalControl/FeedbackReference.lean#L41)给每个坐标配一个增益列，进行向量相加 | 偏差为零，保留输入。标量正增益是特例。 |
| (8.20) | [`stateTarget`](../ILeanSafeAutonomyCBF/OptimalControl/SoftTracking.lean#L30)按 $R(t,x)=F_X(z(t),x)$ 计算 | 任意 $F_X$ 不保证一致。须检验 $F_X(z,z)=z_k$。 |
| (8.21) | [指数状态参考](../ILeanSafeAutonomyCBF/OptimalControl/FeedbackReference.lean#L110)从指标族中去掉 $k$ 再缩放 $z_k$ | 保留 $z_k$，包括只跟踪一个分量的空和情形。 |
| (8.22) | [比值和状态参考](../ILeanSafeAutonomyCBF/OptimalControl/FeedbackReference.lean#L113)只要求剩余分母非零 | 得到 $(n-1)z_k$。保留分量当且仅当 $n=2$ 或 $z_k=0$。 |

**方向和一致性是两个不同的检查。** 对标量计划输入 $u^*$，式 (8.17) 严格减小控制恰在 $L<0$ 且 $u^*>0$，或 $L>0$ 且 $u^*<0$ 时发生。所有测量分量偏高只能推出非空族的 $L<0$。[同一偏差下的正、负、零输入](../Tests/FeedbackReference.lean#L29)分别减小、增大、保持。即使宽度按序递增，[混合偏差](../Tests/FeedbackReference.lean#L43) $(-1,3)$ 配 $(1,2)$ 仍有 $L=1/2>0$。因此不能只凭宽度顺序推出统一控制方向或误差消除。

**比值修正。** 两个 $3/4$ 相加得到 $3/2$，正输入被放大。[直接对照](../Tests/FeedbackReference.lean#L76)验证比值均值给出 $3/4$。[`meanControl`](../ILeanSafeAutonomyCBF/OptimalControl/FeedbackReference.lean#L46) 与 [`meanState`](../ILeanSafeAutonomyCBF/OptimalControl/FeedbackReference.lean#L116) 对非空族除以实际参与求和的项数，空集则回退至原信号。它们是另列的修正版。状态维数为 1 时，原比值空和为 0，修正后恢复 $z_k$。分母接近零仍会带来敏感性，[分母恰为零](../Tests/FeedbackReference.lean#L104)时不得用 Lean 的全定义除法代替适用条件。

[FOC-076](TheoremIndex.md#foc-076) · [FOC-077](TheoremIndex.md#foc-077) · [FOC-078](TheoremIndex.md#foc-078) · [FOC-079](TheoremIndex.md#foc-079) · [FOC-080](TheoremIndex.md#foc-080)

[FOC-081](TheoremIndex.md#foc-081) · [FOC-082](TheoremIndex.md#foc-082) · [FOC-083](TheoremIndex.md#foc-083) · [FOC-084](TheoremIndex.md#foc-084)

[FOC-085](TheoremIndex.md#foc-085) · [FOC-086](TheoremIndex.md#foc-086) · [FOC-087](TheoremIndex.md#foc-087) · [FOC-088](TheoremIndex.md#foc-088)

<a id="moving822"></a>

## 式 (8.23) · 实际误差的完整导数

令 $\ell$ 为选定状态的线性读出，$y=\ell x-R(t,x)$，$V=y^2$，$a=f(x)+g(x)u$。在参考可微且实际解存在时，记

$$
A=\ell-D_xR,\qquad
v=Aa-\partial_t R,\qquad d=Aw .
$$

[沿受扰解的链式法则](../ILeanSafeAutonomyCBF/OptimalControl/TrackingDerivative.lean#L97)给出

$$
\dot y=v+d,\qquad \dot V=2y(v+d).
$$

时间端点采用区间内导数。若 $R(t,x)=F_X(x^*(t),x)$，沿实际轨迹使用 $DF_X(\dot x^*,a+w)$，即在当前计划与实际状态的二元组处，将微分作用到两组速度上。若只跟踪随时间变化的 $r(t)$，则 $D_xR=0$ 而 $\partial_tR=\dot r$。[反例 171](Assumptions.md#frozen-target-171)给出删除该项的后果。以上区分对式 (8.23) 的两种理解很重要。若用已经包含参考运动的误差系统计算 Lie 导数，时间项已经计入。若只对冻结参考的状态函数求导，就需要修正。

**相对阶检查。** 某坐标满足 $\ell g\ne0$ 需要实际的输入作用，不能从 CLF 仅求一次导数推断。[第 3 章的标量例子](../Tests/Counterexamples/RelativeDegree.lean)中，$\dot x=1+xu$ 在原点失去输入作用。

即使排除零增益点，量词仍有区别。[变增益对照](../Tests/TrackingDerivative.lean#L148)取 $g(z)u=(z_1u,(1-z_1)u)$。在每个点总有一个分量的输入系数非零，但在 $z_1=0$ 第一分量失效，在 $z_1=1$ 第二分量失效。全域选定一个坐标时，须核查同一个 $k$ 在整个研究域内满足条件。

**再检查反馈参考的抵消。** 即使原坐标具有相对阶一，误差输入系数 $Ag$ 也可能为零。[二维状态空间的例子](../Tests/TrackingDerivative.lean#L52)中，$gu=(u,-u)$，计划状态为 $(1,1)$，取[式 (8.21) 的具体构造](../Tests/TrackingDerivative.lean#L119) $R=\exp(1-x_2)$。在 $(2,1)$，第一分量对输入的系数为 1，误差为 1，$Ag=0$。在 $u=0$、$w=(0,1)$ 的[实际轨迹](../Tests/TrackingDerivative.lean#L84)上，初始 $\dot y=1,\dot V=2$。该例检验局部控制系数与扰动传播，不假定计划与实际初值相同。此外，在 $y=0$ 处平方误差的控制系数 $2yAg$ 总为零。

[FOC-089](TheoremIndex.md#foc-089) · [FOC-090](TheoremIndex.md#foc-090) · [FOC-091](TheoremIndex.md#foc-091) · [FOC-092](TheoremIndex.md#foc-092) · [FOC-093](TheoremIndex.md#foc-093)

[FOC-094](TheoremIndex.md#foc-094) · [FOC-095](TheoremIndex.md#foc-095) · [FOC-096](TheoremIndex.md#foc-096)

<a id="estimate822"></a>

## 扰动和松弛下的跟踪误差估计

在 $[a,t]$ 上设 $\dot y=v+d$，$\epsilon>0$，$\delta(s)\le B$，$\lvert d(s)\rvert\le W$。沿解导数使用区间内导数。[统一指数上界](../ILeanSafeAutonomyCBF/CLF/MovingError.lean#L25)记作

$$
\mathcal E(z,c,M,h)=e^{-ch}z^2+\frac{M}{c}(1-e^{-ch}),\quad c>0 .
$$

### 只要求名义软行

若 $2yv+\epsilon y^2\le\delta$，任取 $0<\eta<\epsilon$，由 $(\eta y-d)^2\ge0$ 得

$$
2yd\le\eta y^2+\frac{d^2}{\eta},\qquad
\dot V+(\epsilon-\eta)V\le B+\frac{W^2}{\eta}.
$$

应用第 2 章标量比较估计即得[名义界](../ILeanSafeAutonomyCBF/CLF/MovingError.lean#L64)

$$
y(t)^2\le\mathcal E\big(y(a),\epsilon-\eta,B+W^2/\eta,t-a\big).
$$

[边界检验](../Tests/MovingError.lean#L17)取 $y=-1,v=1,d=-1,\epsilon=2,\eta=1,\delta=0,W=1$，误差平方与上界恒等于 1。名义行全程成立，未消逝的扰动仍可维持非零误差。

### 要求对整个扰动区间有效

固定 $y,v$，最不利的交叉项为 $2\lvert y\rvert W$。在 $W\ge0$ 时，[鲁棒行等价](../ILeanSafeAutonomyCBF/CLF/MovingError.lean#L30)为

$$
2yv+\epsilon y^2+2\lvert y\rvert W\le\delta
\quad\Longleftrightarrow\quad
\forall d\in[-W,W],\ 2y(v+d)+\epsilon y^2\le\delta .
$$

取实际 $d$，得到[鲁棒界](../ILeanSafeAutonomyCBF/CLF/MovingError.lean#L81)

$$
y(t)^2\le\mathcal E\big(y(a),\epsilon,B,t-a\big).
$$

精确性针对完整的标量扰动区间，物理可达扰动的投影可能更小。加入裕量后仍需核对原松弛上界是否能维持。[非零松弛对照](../Tests/MovingError.lean#L33)取 $y=1,v=-1,d=1,\epsilon=2,\delta=2,W=1$，鲁棒行成立且上界取等，误差并未趋零。[零误差时](../Tests/MovingError.lean#L44)交叉项消失，软行只要求当前松弛非负。

**何时能推出收敛。** [名义情形](../ILeanSafeAutonomyCBF/CLF/MovingError.lean#L105)在 $[a,\infty)$ 上有解、软行持续成立、扰动投影和松弛均趋零时推出 $y\to0$。[鲁棒情形](../ILeanSafeAutonomyCBF/CLF/MovingError.lean#L117)允许投影持续处于给定区间，但仍要求相应软行持续成立、松弛趋零。以上全时假设不能由式 (8.15) 的有限参考时域推出。

[FOC-097](TheoremIndex.md#foc-097) · [FOC-098](TheoremIndex.md#foc-098) · [FOC-099](TheoremIndex.md#foc-099) · [FOC-100](TheoremIndex.md#foc-100) · [FOC-101](TheoremIndex.md#foc-101)

<a id="soft822"></a>

## 将标量估计用于实际轨迹

1. 选定输出 $\ell$ 和可微状态参考 $R$。验证式 (8.7) 的受扰解。实际扰动若满足 $\lVert w\rVert\le M$，可用[投影估计](../ILeanSafeAutonomyCBF/OptimalControl/SoftTracking.lean#L51)检查 $\lVert\ell-D_xR\rVert M\le W$。一般不能直接取 $W=M$。
2. [`softInputs`](../ILeanSafeAutonomyCBF/OptimalControl/SoftTracking.lean#L35) 用 $2yv+\epsilon y^2+2\lvert y\rvert W$ 表示左端。名义行令行内的裕量参数为 0，外部仍保留实际扰动上界。鲁棒行用与实际扰动投影一致的预算。
3. 在 $[t_0,t]$ 上验证可微性、输入接受条件及松弛与扰动界，调用[名义估计](../ILeanSafeAutonomyCBF/OptimalControl/SoftTracking.lean#L57)或[鲁棒估计](../ILeanSafeAutonomyCBF/OptimalControl/SoftTracking.lean#L76)。初始误差按实际初值和反馈目标计算。仅有离散时刻的不等式不足以调用。
4. 若 $y(t)^2\le b$ 且 $\lvert R(t,x(t))-\ell x^*(t)\rvert\le r$，用[三角不等式](../ILeanSafeAutonomyCBF/OptimalControl/SoftTracking.lean#L94)得到 $\lvert\ell x(t)-\ell x^*(t)\rvert\le\sqrt b+r$。只有在反馈目标恰好等于计划分量时，才可直接去掉该偏差项。

这些定理只估计标量跟踪误差，不预设硬安全或输入最优性，亦不证明闭环解的存在。本次未处理下一节的硬安全约束。

[FOC-102](TheoremIndex.md#foc-102) · [FOC-103](TheoremIndex.md#foc-103) · [FOC-104](TheoremIndex.md#foc-104) · [FOC-105](TheoremIndex.md#foc-105) · [FOC-106](TheoremIndex.md#foc-106)

<a id="verification822"></a>

## 式 (8.15)–(8.23) 本地验收

稳定基线 `v0.7.0`，开发基线 `7764a6c`。前一阶段的 [PR #85](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/85) 与[主分支检查](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52972203099)已通过。本次新增 5 个专题模块、36 条公开定理与引理、5 个测试模块及 1 个独立下游模块，项目版本保持 `0.7.0`。

[反例 171](Assumptions.md#frozen-target-171)和[独立消费者](LibraryUsage.md#moving-reference)分别检验冻结参考造成的误判，以及参考依赖实际状态时的扰动投影。

| 本地检查 | 可核查结果 |
| --- | --- |
| 构建和公理审计 | Lean、Mathlib 均为 `v4.37.0-rc2`。`lake --no-cache build`、`lake --no-cache build Checks` 和 `lake --no-cache test` 通过。主库、示例与测试共 865 个模块、22,636 个声明（含自动生成项）。 |
| 索引及直接调用 | 主库 285 个专题模块，1,698 条公开定理与引理可从总入口访问，历史编号全部保留。检查测试模块的证明项，FOC-071 至 FOC-106 全部有直接调用。其中第 8 章累计 106 个编号。 |
| 独立下游 | 快照仅复制主库源码及构建配置，另建下游项目并通过路径依赖引用。9 个第三方依赖复用经修订号核实的检出目录。核对主库 286 个模块和下游 95 个模块的源码与编译产物清单。仅导入总入口逐条执行 `#check` 与 `#print axioms`，允许的公理为 `propext`、`Classical.choice`、`Quot.sound`。 |
| Lean 内核重放 | `leanchecker --verbose` 重放主库含总入口 286 个、示例 142 个、测试 437 个、项目下游 95 个，合计 960 个模块。独立源码快照另重放 95 个下游模块。按源码清单逐项比对模块名及数量，均一致。补充[固定分量对照](../Tests/TrackingDerivative.lean#L148)后还单独重放了 `Tests.TrackingDerivative`。 |
| 直接复用 | [下游算例](../integration/Downstream/IntegralDemo/MovingReference.lean)的编译后证明项直接调用 FOC-077、FOC-095、FOC-105 和 FOC-106。使用指南中将实际执行估计转换为规划分量误差界的完整片段也在独立环境编译通过。 |
| 文档与脚本 | 路线和 README 一致。核对 171 个反例、定理回链、声明行号及依赖图，27 项证据检查回归和 13 项发布脚本单元测试通过。本次只验收本地开发成果。 |

<a id="hard8222"></a>

## 第 8.2.2.2 节 · 三族硬约束如何接到式 (8.7)

印刷第 116 页（PDF 第 132 页）。稳定基线 `v0.7.0`，开发基线 `fe042a9`。[PR #86](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/86) 已合并，前一阶段的[主分支验证](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52988915523)已通过。本节检验连续时间中同一个真实输入同时满足全部硬约束的含义。

| 书式 | 选取的 [`hardBarrier`](../ILeanSafeAutonomyCBF/OptimalControl/HardRows.lean) | 指标与阶数 |
| --- | --- | --- |
| (8.24) | 原始安全函数 $b_j$ | `.inl j`，$m_j$ |
| (8.25) | $x_{i,\max}-\ell_i(x)$ | `.inr (.inl i)`，$m_i$ |
| (8.26) | $\ell_i(x)-x_{i,\min}$ | `.inr (.inr i)`，$m_i$ |
| (2.19) | $u\in U$，即原有输入盒 | 直接求交，不对输入界再做一次状态微分 |

$\ell_i$ 为状态盒的连续线性坐标。上下界共用指定阶数，增益与罚权可以不同。[`HardSpec`](../ILeanSafeAutonomyCBF/OptimalControl/HardRows.lean) 将三族索引合并，允许每一行逐层选择正罚权。取同一行内各层权重相同即可表示书中按约束选择的罚因子。书式 (8.24) 左侧用 $j$ 标记障碍，却将罚权下标写作 $i,safe$，这里按该行的安全指标 $j$ 绑定，避免出现游离的状态下标。

**展开与条件。** 固定一行 $b$ 和正阶 $m$，以下层数从零开始。设 $a_i=p_i\alpha_i$，$\psi_0=b$，$\psi_{i+1}=L_f\psi_i+a_i(\psi_i)$。`printedValue` 复用[式 (3.8) 展开](../ILeanSafeAutonomyCBF/HOCBF/Expansion.lean#L117)，其表达式为

$$
r_{\rm book}(x,u)=L_f^m b + L_gL_f^{m-1}b\,u
 +\sum_{i=0}^{m-2}L_f^{m-1-i}(a_i\circ\psi_i)
 +a_{m-1}(\psi_{m-1}).
$$

`hardValue` 直接计算 $r=\psi_m+L_g\psi_{m-1}u$。若各漂移项与增益项按所需阶数在全空间可微，且评价点的末层控制系数等于 $L_gL_f^{m-1}b$，则两种残差相等。记 $L=D_x\psi_{m-1}$，`hardInputs R M t x` 取输入盒与所有 $r_j\ge\lVert L_j\rVert M$ 的交集。取 $M=0$ 就在上述假设下回到原书三式。

**核查阶数与罚权。** 正整数仅指定计算层数。要声称具有相对阶，还须检验原始漂移迭代的可微性、低层消项和领先系数非零。安全比较另外检验递推低层的消项。单位线性一阶时 $r=Db(f+gu)+b$，$L=Db$。增益类别由原有 [Class K 正罚权判据](../ILeanSafeAutonomyCBF/Feasibility/Penalty.lean#L30) 传递。正罚权本身不提供负半轴符号条件或高阶可微性。`HardSpec` 还可计算未经认证的行，不能凭构造它就宣称获得定义 3.3 的证书。

[FOC-111](TheoremIndex.md#foc-111) · [FOC-112](TheoremIndex.md#foc-112) · [FOC-113](TheoremIndex.md#foc-113) · [FOC-114](TheoremIndex.md#foc-114) · [FOC-115](TheoremIndex.md#foc-115) · [FOC-116](TheoremIndex.md#foc-116) · [FOC-117](TheoremIndex.md#foc-117) · [FOC-118](TheoremIndex.md#foc-118)

<a id="disturbed8222"></a>

## 逐层扰动与比较

在 $\dot x=f(x)+g(x)u+w$ 的实际解上，[逐层求导](../ILeanSafeAutonomyCBF/HOCBF/Disturbed.lean#L59)得到

$$
\frac{d}{dt}\psi_i+a_i(\psi_i)
=\psi_{i+1}+L_g\psi_i\,u+D_x\psi_i\,w .
$$

因此即使 $L_g\psi_i=0$，扰动通道也未必同时消失。此方法对名义递推的每一层只求一次沿解导数，无需对未知扰动反复求导。

1. **已知实际扰动。** 最后一层要求 $r+Lw\ge0$。在各低层检查 $D_x\psi_i w\ge0$。结合初始全层非负、逐层可微、低层控制消去及 $s<0\Rightarrow a_i(s)\le0$，从最后一层向下逐次比较，所有层保持非负。正阶保证能提取原约束。
2. **闭球预算。** 若 $M\ge0$，则 $r\ge\lVert L\rVert M$ 恰好等价于 $\forall z,\ \lVert z\rVert\le M\Rightarrow r+Lz\ge0$。必要性使用对称球、缩放和算子范数的上界性质，不要求在某一方向取到范数。零半径单独处理。
3. **高阶限制。** 上一条等价仅针对末行。若要一个低层线性投影在正半径全方向球上恒非负，它必须为零。已知扰动通道受限时，只须核查允许方向，或直接核查给定执行上的符号。该充分判据不能反推为安全的必要条件。

[反例 172](Assumptions.md#hard-noise-172) 的标称残差全程为正，安全函数在 $t>1/2$ 为负。[反例 173](Assumptions.md#lower-noise-173) 进一步表明，即使二阶末行对整个球都成立，直接进入位置层的扰动仍可破坏安全。对应的[二阶实际投影](../Tests/DisturbedHOCBF.lean#L87)与[范数裕量正例](../Tests/DisturbedHOCBF.lean#L102)取扰动作用于速度层，允许末行取等。

[FOC-107](TheoremIndex.md#foc-107) · [FOC-108](TheoremIndex.md#foc-108) · [FOC-109](TheoremIndex.md#foc-109) · [FOC-110](TheoremIndex.md#foc-110)

<a id="safe8222"></a>

## 沿给定执行推出物理安全

证明的起点是 [`Tracking.Execution`](../ILeanSafeAutonomyCBF/OptimalControl/PhysicalTracking.lean#L25)，只含时域、初值及受扰解。`Tracking.Feasible` 已经要求状态盒全程成立，不能用它作为证明状态盒保持的唯一依据。

下表前四项均使用 `HardChainOn`。各行初始第零层至第 $m-1$ 层非负，沿给定解逐层可微，低层控制系数为零，使用的各层增益在负半轴非正。最后一项由初始物理条件自动构造一阶链证据。

| 已掌握的证据 | 可用接口与结论 |
| --- | --- |
| 低层实际投影非负，末行按实际扰动修正后非负 | [`bounds_of_projected`](../ILeanSafeAutonomyCBF/OptimalControl/HardSafety.lean#L103) 同时推出式 (8.3) 和 (8.4)。无需预设控制合法，便于随后由状态反推反馈幅值。 |
| 在上一行条件下再给出输入合法和模型域 | [`physical_of_projected`](../ILeanSafeAutonomyCBF/OptimalControl/HardSafety.lean#L118) 组装 `Physical`。 |
| 实际状态在模型域内，扰动满足范数界，低层投影非负，实际输入始终属于收紧集合 | [`physical_of_hardInputs`](../ILeanSafeAutonomyCBF/OptimalControl/HardSafety.lean#L128) 允许时变预算，收紧集合已包含输入盒。 |
| 无扰动，实际状态在模型域内，输入合法，满足展开假设和全部原书行 | [`physical_of_printed`](../ILeanSafeAutonomyCBF/OptimalControl/HardSafety.lean#L138) 由原书行回到实际安全。 |
| 单位线性一阶，初始安全且位于状态盒内 | [`physical_of_unitLinear`](../ILeanSafeAutonomyCBF/OptimalControl/HardSafety.lean#L154) 自动解决链的检查，结合模型域、扰动界和共同输入证据即可使用。 |

各结论针对已有闭段解。它们不保证全时解存在、任意初始安全状态满足高阶初值，或任选可行输入都能继续可行。若模型域本身包含待证约束，应先使用 `bounds_of_projected` 独立推导所需界。

[FOC-119](TheoremIndex.md#foc-119) · [FOC-120](TheoremIndex.md#foc-120) · [FOC-121](TheoremIndex.md#foc-121) · [FOC-122](TheoremIndex.md#foc-122) · [FOC-123](TheoremIndex.md#foc-123) · [FOC-124](TheoremIndex.md#foc-124) · [FOC-125](TheoremIndex.md#foc-125) · [FOC-126](TheoremIndex.md#foc-126) · [FOC-127](TheoremIndex.md#foc-127) · [FOC-128](TheoremIndex.md#foc-128)

<a id="joint8222"></a>

## 共同输入与精确预算

固定 $(t,x)$ 时要求先选同一个 $u\in U$，再对所有行、所有允许扰动验证不等式。[共同输入判据](../ILeanSafeAutonomyCBF/OptimalControl/HardSafety.lean#L29)中的全称量词可以交换，不能把存在量词移入行或扰动的全称量词。预算增大只会缩小集合。

标量输入 $u\in[l,h]$ 时，写 $a_i u+b_i\ge c_i M$，其中 $a_i$ 为末层控制系数作用于 1，$b_i$ 为零输入残差，$c_i$ 为扰动投影范数。记 $d_i=b_i-c_iM$。[消去共同输入](../ILeanSafeAutonomyCBF/OptimalControl/HardFeasibility.lean#L43)后，以下条件合取恰好等价于共同集合非空。

- $l\le h$，每条零斜率行满足 $d_i\ge0$。
- 正斜率行满足 $a_i h+d_i\ge0$，负斜率行满足 $a_i l+d_i\ge0$。
- 每对 $a_i>0>a_j$ 满足 $(a_i c_j-a_j c_i)M\le a_i b_j-a_j b_i$。

充分性取所有下界与 $l$ 的上确界。上界和异向条件保证这个数同时满足所有上界。结果允许[空族、退化行和无限族](../Tests/ScalarIntersection.lean)。一般向量输入仍采用共同集合，没有把标量判据外推到多输入系统。

**同一算例中的四个层次。** 取[反例 172](Assumptions.md#hard-noise-172)的模型，$0\le x\le2$，$M\ge0$。

| 问题 | Lean 结论 |
| --- | --- |
| 共同集合是否非空 | [当且仅当 $M\le1$](../Tests/Counterexamples/HardSafety.lean#L253)。将 $x+u\ge M$ 和 $2-x-u\ge M$ 相加得必要性，$u=1-x$ 给出充分性。 |
| 门槛上如何选取 | $M=1$ 时[唯一输入](../Tests/Counterexamples/HardSafety.lean#L264)是 $1-x$，两端点分别取 $1$ 和 $-1$。 |
| 逐行可行是否足够 | $M=5/4,\ x=1$ 时三行分别可取 $1,-1,0$，但[无共同输入](../Tests/Counterexamples/HardSafety.lean#L280)。 |
| 该反馈能否保持可行 | 对任意给定的 $u=1-x$ 闭环解和 $\lvert w\rvert\le1$，[先证状态再证输入](../Tests/HardRows.lean#L93)，全程保持 $0\le x\le2$ 与共同可行。$w=-1$ 时有[显式受扰解](../Tests/Counterexamples/HardSafety.lean#L231)。 |

最后一行是一条连续反馈的特定保持结论。联合优化问题、采样保持和离散重启需另行验证，尚未计入本阶段验收。

[FOC-129](TheoremIndex.md#foc-129) · [FOC-130](TheoremIndex.md#foc-130) · [FOC-131](TheoremIndex.md#foc-131) · [FOC-132](TheoremIndex.md#foc-132) · [FOC-133](TheoremIndex.md#foc-133)

<a id="verification8222"></a>

## 式 (8.24)–(8.26) 本地验收

- 主库新增 5 个专题模块，汇总 [FOC-107](TheoremIndex.md#foc-107) 至 [FOC-133](TheoremIndex.md#foc-133)。4 个测试模块分别核查[反例 172](../Tests/Counterexamples/HardSafety.lean)、[反例 173](../Tests/DisturbedHOCBF.lean)、[执行与物理条件](../Tests/HardRows.lean)和[标量量词](../Tests/ScalarIntersection.lean)。新增[独立下游示例](LibraryUsage.md#hard-limits)。
- Lean 和 Mathlib 均为 `v4.37.0-rc2`。在项目根目录运行 `lake --no-cache build`、`lake --no-cache build Checks`、`lake --no-cache test`。公理审计覆盖 874 个模块、22,882 个声明（含自动生成项），1,725 条公开定理及引理全部从总入口可见，历史编号与类型指纹检查通过。检查测试证明项，新增 27 个编号均有直接调用。
- 内核重放按源码逐项比对。主库含总入口 291 个、示例 142 个、测试 441 个、项目下游 96 个，共 970 个模块。另在仅复制主库源码和配置的路径依赖环境构建独立消费者，核实 9 个锁定依赖的检出版本，复核独立的 96 个下游模块及指南片段。独立消费者对全部 1,725 条执行 `#check`、`#print axioms`，公理集合限于 `propext`、`Classical.choice`、`Quot.sound`。
- 本次为开发工作区验收，项目版本仍为 `0.7.0`。本段不代表新的 GitHub Actions 记录。

<a id="rows8223"></a>

## 式 (8.27)–(8.34) 联合控制器

原书印刷第 116–117 页（PDF 第 132–133 页）。下列三个问题都惩罚输入偏差，但比较对象不同。原文也明确区分式 (8.28) 的点最优与式 (8.1) 的原始规划最优。这里另行检查 (8.28) 对 (8.27) 的求解含义。

| 式号 | 选择对象 | 可行性与比较范围 |
| --- | --- | --- |
| (8.15) | 给定同一扰动、初值及终时的状态和控制 | 原始物理限制，比较输入跟踪积分 $J_u$。 |
| (8.27) | 整个过程及松弛函数 | 受扰动力学 (8.7)、软行 (8.23)、硬行 (8.24)–(8.26) 和输入盒 (2.19)，比较 $J_u+\beta\int\delta^2$。 |
| (8.28) | 给定采样时刻 $t$ 和实测状态 $x$ 的一对 $(u,\delta)$ | 只比较当前同一状态下的可行决策。输出的物理输入可保持到下次求解，采样间的条件须另证。 |

[`OCBFSpec` 和 `Tracking.ocbf`](../ILeanSafeAutonomyCBF/Synthesis/OCBF.lean) 保留一个标量跟踪行、任意多条安全约束、状态上下界以及独立的输入坐标盒。令 $e=\ell x-R(t,x)$，$V=e^2$，输入参考为 $r(t,x)$。把标称误差导数写为 $a+Bu$，其中

$$
a=(\ell-D_xR)f(x)-\partial_t R,\qquad B=(\ell-D_xR)g(x).
$$

跟踪预算 $W$ 对应实际误差导数相对于标称值的偏差上界。$M$ 为加性状态扰动的范数上界。两者默认零，分别非零时是项目补充的收紧条件。记第 $j$ 条递推硬行为 $c_j+A_j u$，末级被微分的层为 $\psi_{j,m_j-1}$，$G_j$ 为其状态梯度。硬行的带符号裕量为 $c_j+A_j u-\lVert G_j\rVert M$。

- (8.28) 的目标为 $\lVert u-r(t,x)\rVert^2+\beta\delta^2$。此处 $\beta$ 为松弛罚权，与自由终时规划的时间权重分开。
- (8.29)–(8.31) 各块约束均作用于同一决策，禁止给不同硬行选用不同的输入。软行采用自由实数松弛。固定 $u$ 时只需取 $\delta\ge\rho(u)$，其中 $\rho(u)=2e(a+Bu)+\epsilon e^2+2|e|W$。
- 存在某对可行决策，当且仅当输入盒与全部硬行有共同输入。充分性直接取 $\delta=\max(0,\rho(u))$。这个结论无须松弛罚权严格为正。给松弛设上限时还须检验残差不超过上限。
- 向量输入按坐标分别施加界。标量时可直接复用[上一节的共同输入充要条件](#joint8222)。软目标的可微性与实际投影界仍由[沿解导数核查](#moving822)负责。

[FOC-134](TheoremIndex.md#foc-134) · [FOC-135](TheoremIndex.md#foc-135) · [FOC-136](TheoremIndex.md#foc-136) · [FOC-137](TheoremIndex.md#foc-137) · [FOC-138](TheoremIndex.md#foc-138) · [FOC-139](TheoremIndex.md#foc-139) · [FOC-140](TheoremIndex.md#foc-140)

<a id="geometry8223"></a>

## 式 (8.29)–(8.34) 矩阵、松弛与取到性

[矩阵接口](../ILeanSafeAutonomyCBF/Synthesis/OCBFGeometry.lean#L28) 使用上界约定。下表每一行写成 $A_u u + A_\delta\delta\le b$。

| 约束块 | $A_u$ | $A_\delta$ | $b$ |
| --- | --- | --- | --- |
| (8.29)、(8.32) 跟踪 | $2e B$ | $-1$ | $-2ea-\epsilon e^2-2\lvert e\rvert W$ |
| (8.30)、(8.33) 状态上界、下界 | $-A_j$ | $0$ | $c_j-\lVert G_j\rVert M$ |
| (8.30)、(8.33) 输入上界、下界 | $E_i,\ -E_i$ | $0$ | $u_{i,\max},\ -u_{i,\min}$ |
| (8.31)、(8.34) 安全 | $-A_j$ | $0$ | $c_j-\lVert G_j\rVert M$ |

这里 $E_i$ 为第 $i$ 个输入坐标泛函。若有 $q$ 个输入坐标、$n$ 个状态坐标和 $s$ 个安全行，合计 $2q+2n+s+1$ 行。各坐标是标准基时，输入块为正负单位阵。与原书对照需注意以下细节。

1. (8.32) 的漂移须计入时变参考的显式时间导数及状态导数，已证相应导数为零时可省略该项，固定参考即为一例。扰动预算属于额外条件。
2. (8.33) 的上下界分别来自 (8.25) 和 (8.26)。正文只提到 (8.25) 时仍须保留下界，标量的 $1,-1$ 不能直接作为所有多输入行。
3. (8.34) 使用当前安全行 $j$ 自己的阶数、增益和罚权。核对印刷页可见安全罚权是 $p_{j,\mathrm{safe}}$，与状态上下界所用的 $i$ 分开。硬预算为零且每行满足 `ExpansionAt` 时，[投影到输入的可行集](../ILeanSafeAutonomyCBF/Synthesis/OCBFGeometry.lean#L49)等于对应印刷行与输入盒的交集。

实内积输入空间有限维且行族有限时，这是一个二次规划。正罚权给出最优松弛 $\delta_*(u)=\max(0,\rho(u))$，原问题等价于在硬域上最小化 $\lVert u-r\rVert^2+\beta\delta_*(u)^2$。若允许输入集紧且可行，消元目标连续，故最小值取到。实内积输入空间和正罚权进一步给出整对唯一性。零罚权时任何最优松弛再加 1 仍最优。相关边界见[几何回归](../Tests/OCBF.lean)。

[FOC-141](TheoremIndex.md#foc-141) · [FOC-142](TheoremIndex.md#foc-142) · [FOC-143](TheoremIndex.md#foc-143) · [FOC-144](TheoremIndex.md#foc-144) · [FOC-145](TheoremIndex.md#foc-145) · [FOC-146](TheoremIndex.md#foc-146) · [FOC-147](TheoremIndex.md#foc-147) · [FOC-148](TheoremIndex.md#foc-148)

<a id="cost8223"></a>

## 式 (8.27) 联合积分与最优性迁移

[`Joint`](../ILeanSafeAutonomyCBF/Synthesis/OCBFContinuous.lean#L27) 从固定初值、固定参考终时、受扰解、模型定义域和全程联合行出发。`ValidJoint` 另要求输入偏差范数的平方与松弛的平方分别可积，在 $\beta=0$ 时也保留这一约定。状态界与安全性由 `Joint.physical` 在高阶初值、逐层正则性与比较条件、低层投影及扰动界下推出。没有把待证的安全性放入执行的定义。

记 $S(\delta)=\int_{t_0}^T\delta(t)^2\,dt$。对任意有效候选 $(p,\delta)$，联合全局最优当且仅当每个有效竞争者 $(q,\eta)$ 满足

$$
\beta\big(S(\delta)-S(\eta)\big)\le J_u(q)-J_u(p).
$$

由此得到三条可复用的充分条件。

- 逐时执行参考输入且零松弛满足全部联合行，联合积分为零，达到全局最小。
- 式 (8.15) 的物理最优解可用零松弛执行，并且所有联合竞争者均物理可行，则该解也满足式 (8.27) 的全局最优性。
- 已知候选沿自身轨迹逐时最优。若每个竞争者在每个时刻的决策都能在候选状态处找到代价不增的可行替代，先按点比较再对两条原始轨迹积分即可。这里无需把替代决策拼成另一条执行。

[反例 175](Assumptions.md#ocbf-cost-175) 的原控制既最小化式 (8.15)，又沿实际轨迹逐时唯一最优。仍存在另一条轨迹把联合代价从 $214/63$ 降到 $1$。需要比较的是不同实际状态下的目标和约束。单步平方目标的严格凸性只能解决给定状态下的唯一性。

[FOC-149](TheoremIndex.md#foc-149) · [FOC-150](TheoremIndex.md#foc-150) · [FOC-151](TheoremIndex.md#foc-151) · [FOC-152](TheoremIndex.md#foc-152) · [FOC-153](TheoremIndex.md#foc-153) · [FOC-154](TheoremIndex.md#foc-154) · [FOC-155](TheoremIndex.md#foc-155)

<a id="hold8223"></a>

## 采样保持、递归可行性及受扰安全

[反例 174](Assumptions.md#ocbf-hold-174) 的连续最优解有零代价，首点最优输入却只在前半秒满足硬行。即便沿保持轨迹各处都能重新找到可行输入，也可能在下次采样前越界。

设 $[a,d]$ 上固定物理命令 $u_k$。沿**实际状态和实际预算**计算每行收紧后的裕量 $r_j(t)$。选择 $L_j\ge0$，验证

$$
r_j(t)\ge r_j(a)-L_j(t-a),\qquad L_j(d-a)\le r_j(a).
$$

当 $L_j>0$ 时，允许的时长满足 $d-a\le r_j(a)/L_j$。$L_j=0$ 时只检查初始裕量非负及该损失估计。若仅有半开段估计，旧输入行在终点的左连续性足以补齐闭段。上述步长界对所选的线性损失证书精确，未将其当作物理安全的必要条件。

[`OCBFRun`](../ILeanSafeAutonomyCBF/Synthesis/OCBFHold.lean#L78) 记录有限个正长度保持段。原书等步长划分对应 `Schedule.periodic`，一般结论只要求严格递增的采样时刻及首尾对齐。真实输入在每个半开段取左端求解结果的输入分量，状态在每个闭段满足相应单侧微分方程。初始 QP 可行，再对所选执行要求两个条件。

1. 若当前问题可行，求解器给出的决策确实最优。
2. 若所给决策最优，其输入具备上述逐行保持裕量。

归纳步中，旧输入到达终点时仍满足全部硬行。用终点软残差的正部重选松弛，即得后继可行见证。由此证明直到第 $N$ 次重启均可行，不要求旧决策对仍然最优。[临界步长测试](../Tests/OCBFHold.lean#L120)中，$h=1/2$ 时旧松弛 0 已失效，重算为 $9/64$。

在上述结论上逐段应用[受扰高阶比较](#disturbed8222)，把前段终点的每一层传给下一段。在初始各层、正则性、低层消项与扰动投影、比较符号和末行预算假设下，整个闭时域上安全函数非负且状态界成立。切换点不要求双侧导数相等。给定解与条件式求解规则是前提，结论不覆盖任意步长、无限时域、任意最优解选择或全局解存在性。

[FOC-156](TheoremIndex.md#foc-156) · [FOC-157](TheoremIndex.md#foc-157) · [FOC-158](TheoremIndex.md#foc-158) · [FOC-159](TheoremIndex.md#foc-159) · [FOC-160](TheoremIndex.md#foc-160) · [FOC-161](TheoremIndex.md#foc-161) · [FOC-162](TheoremIndex.md#foc-162)

<a id="remark81"></a>

## 备注 8.1 的适用条件

**何时可以直接采用参考输入？** 先检查当前输入参考与零松弛联合可行。正罚权下它是唯一最优对，约束允许取等号。[独立下游](LibraryUsage.md#joint-controller)给出输入和安全边界均活跃的正例。只检查硬约束没有碰到边界，仍无法断言零松弛满足软行。免求一次 QP 也没有免除后续时刻或采样间的检查。

**降低罚权能否改善可行性？** 要区分松弛权重 $\beta$ 与硬行内的递推罚权。前者只改变目标。固定各行阶数、低层加权增益、末层原增益与扰动预算时，末层罚权由 $p$ 提至 $p'$，残差增加 $(p'-p)\alpha(\psi_{m-1})$。在当前原增益值非负时，[硬域单调性](../ILeanSafeAutonomyCBF/Synthesis/OCBFGeometry.lean#L83)表明原可行输入仍可用。

[标称检验](../Tests/OCBF.lean#L148)直接取 $\dot x=u$、$x(0)=1$、$u\in[-2,-3/2]$、状态盒 $[-2,2]$ 和安全函数 $b=x$，无扰动、无收紧。参考 $x^*=1-3t/2$ 在 $T=1/2$ 到达 $1/4$，对应计划的时间权重为零，运行成本 $(u+3/2)^2$。它是原规划的零代价全局最优解。初始时安全行要求 $u+p\ge0$。取 $p=2$ 时，联合最优对唯一，为 $(-3/2,0)$。仅把 $p$ 降到 1，安全行便要求 $u\ge-1$，与输入盒冲突。初始状态仍满足相同的一阶物理条件。故减小罚权可能改善某些模型的可行性，但不存在无条件的单调改善保证。

[鲁棒边界检验](../Tests/OCBF.lean#L65)取 $x=1$、$M=3/2$，上界硬行要求 $u\le-1/2$。安全行 $u+p x\ge M$ 在 $p=2$ 时允许 $u=-1/2$，在 $p=1$ 时却要求 $u\ge1/2$，两行冲突。这是增加鲁棒预算的检验。改变前级罚权还会改变高阶初始集合和导数项，不能据此推出所有罚权同向变化的结论。应用[第 4 章小正罚权结果](../ILeanSafeAutonomyCBF/Feasibility/Positive.lean)时还需复核严格裕量、连续性、共同输入和初始各层。

<a id="verification8223"></a>

## 式 (8.27)–(8.34) 本地验收

- [PR #87](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/87) 合并到 `efc51a8`，[主分支验证](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/53011699905)对应前一阶段。以下为本地开发工作区的验证。
- 新增 4 个专题模块、4 个测试模块及 1 个[下游模块](../integration/Downstream/IntegralDemo/JointController.lean)。[联合几何](../Tests/OCBF.lean)、[两段受扰正例](../Tests/OCBFHold.lean)、[反例 174](../Tests/Counterexamples/OCBFHold.lean)和[反例 175](../Tests/Counterexamples/OCBFCost.lean)直接调用全部 29 条新增定理。两个反例的汇总声明只用标准公理。
- `lake build`、`lake build Checks`、`lake test` 通过。公理审计覆盖 882 个模块、23,272 个声明（含自动生成项），定理索引、总入口及历史记录均通过。文档证据检查、27 项证据脚本测试和 13 项发布检查脚本测试通过。
- `leanchecker` 内核重放通过，按源码逐项比对清单。含总入口的主库 295 个模块、示例 142 个、测试 445 个和项目下游 97 个，共 979 个。补入标称调参检验后，重新构建测试集、单独重放 `Tests.OCBF` 并重跑公理审计。
- 独立路径依赖工程另行构建主库与消费者，逐字节核对源码及 9 个依赖的锁定版本，独立重放 97 个消费者模块。对 1754 条索引声明调用 `#check` 和 `#print axioms`，5 条无公理依赖，其余只涉及 `propext`、`Classical.choice`、`Quot.sound`。另核实 11 处直接调用和[指南示例](LibraryUsage.md#joint-controller)。

<a id="robust8231"></a>

## 第 8.2.3.1 节 · 已知扰动界下的式 (8.35)–(8.36)

原书印刷第 118–119 页（PDF 第 134–135 页）。本节讨论一阶行 $b(x)\ge0$。先区分两种初值。已经安全时，需要证明实际执行不会越界。若在 $a=t_1$ 已有 $b(x(a))<0$，需要证明何时能首次到零、何时能严格为正，以及切换后如何保持。初始就越界的时段不能宣称始终安全。

在 $\dot x=f(x)+g(x)u+w$ 中令 $L=Db(x)$、$n=L_f b(x)+L_g b(x)u$。沿给定可微解有 $\dot b=n+Lw$。对同一输入 $u$，[`RobustLower`](../ILeanSafeAutonomyCBF/Recovery/Robust.lean#L35) 要求每个允许的扰动都使实际导数至少为指定的 $r$。因此两种鲁棒行均可写成

$$
\forall w\in D,\quad n+Lw\ge r
\quad\Longleftrightarrow\quad n\ge r+M_D(L).
$$

| 对应式 | 扰动集合 | 精确裕量 |
| --- | --- | --- |
| [(8.35)](../ILeanSafeAutonomyCBF/Recovery/Robust.lean#L75) | 范数球 $\lVert w\rVert\le W$，$W\ge0$ | $\lVert L\rVert W$，使用状态范数对应的算子范数 |
| [(8.36)](../ILeanSafeAutonomyCBF/Recovery/Robust.lean#L145) | $w=\sum_i r_i v_i$，各系数独立满足 $\lvert r_i\rvert\le W_i$，$W_i\ge0$ | $\sum_i\lvert L v_i\rvert W_i$，取坐标方向即得逐分量版本 |

令 $r=-\alpha(b)$ 即得原书两式。对任意有限方向族，[最小投影](../ILeanSafeAutonomyCBF/Recovery/Robust.lean#L107)由与投影符号相反的盒角点达到。对整个扰动集，这些条件是充要的。若只关心一个样本则可能保守，例如 $n=0,L=1,w=1$ 实际增长为正，却无法对 $[-1,1]$ 保证非负。[保守性](../Tests/RecoveryRobust.lean#L49)、[零宽分量](../Tests/RecoveryRobust.lean#L57)与[混合符号最小投影为 $-8$](../Tests/RecoveryRobust.lean#L64)均有测试。

[沿解安全](../ILeanSafeAutonomyCBF/Recovery/Robust.lean#L55)另需给定实际解、沿程可微、初值非负、实际扰动在集合内及沿程鲁棒行。负半轴上的扩展增益满足 $y<0\Rightarrow\alpha(y)\le0$，因此假如安全值变负，导数必非负。这个比较论证避免预先假设轨迹从不越界。两类扰动集见[范数球](../Tests/RecoveryRobust.lean#L89)及[分量盒](../Tests/RecoveryRobust.lean#L95)正例。

[FOC-163](TheoremIndex.md#foc-163) · [FOC-164](TheoremIndex.md#foc-164) · [FOC-165](TheoremIndex.md#foc-165) · [FOC-166](TheoremIndex.md#foc-166) · [FOC-167](TheoremIndex.md#foc-167) · [FOC-168](TheoremIndex.md#foc-168) · [FOC-169](TheoremIndex.md#foc-169) · [FOC-170](TheoremIndex.md#foc-170) · [FOC-171](TheoremIndex.md#foc-171)

<a id="deadline8231"></a>

## 从负初值到首次恢复需要多长时间

令 $y(t)=b(x(t))$，初始缺口 $\Delta=-y(a)>0$。[`Evolves`](../ILeanSafeAutonomyCBF/Recovery/Deadline.lean#L25) 指明在给定闭区间 $[a,d]$ 上的实际导数，端点用区间内导数。以下结果独立于优化器。

1. **精确判据。** 若实际导数非负且可积，$t\in[a,d]$，则截至 $t$ 曾经达到 $y\ge0$ 当且仅当 $\int_a^t\dot y(s)\,ds\ge\Delta$。把两处不等号同时换成严格大于，就得到进入 $y>0$ 的充要条件。可积性用于微积分基本定理，非负性使终值能代表截至该时刻的最大值。
2. **累计下界。** 实际导数与下界 $r$ 均可积，且只在 $y<0$ 时要求 $\dot y\ge r$。若某个 $t\le d$ 满足 $\int_a^t r(s)\,ds\ge\Delta$，则必有首个零点 $s_*\in[a,t]$。否则至 $t$ 一直为负，积分即得矛盾。连续性和零点集的紧性给出首次到达。这个下界判据只保证充分性。
3. **统一净速率。** 若越界期间 $\dot y\ge\varepsilon>0$，且解覆盖下列期限，则[首次到达](../ILeanSafeAutonomyCBF/Recovery/Deadline.lean#L138)满足

$$
s_*\le a+\frac{\Delta}{\varepsilon}\le d,\qquad
y(s_*)=0,\qquad y(t)<0\quad(a\le t<s_*).
$$

第三条使用中值不等式，无须额外假设导数可积。若整段都保持统一净速率，则 $s_*<t\le d$ 时有 $y(t)>0$。要仅凭期限保证段内存在严格正值，应留出严格大于 $\Delta/\varepsilon$ 的执行时长。

| 边界检查 | 结果 |
| --- | --- |
| [$y=2t-5,\ a=1$](../Tests/RecoveryDeadline.lean#L30) | $\Delta=3,\varepsilon=2$，首次到零恰为 $5/2$。[到 2 仍未到达，到 $5/2$ 尚未严格为正](../Tests/RecoveryDeadline.lean#L39)。 |
| [$y=t^2-1$](../Tests/RecoveryDeadline.lean#L70) | 起始导数为零，没有全段统一正下界。到 1 的累计增长为 1，仍可恢复。 |
| [只在越界处控制导数](../Tests/RecoveryDeadline.lean#L91) | 进入安全集后可以减速。若在首次到达时立即[切换为零导数](../Tests/RecoveryDeadline.lean#L53)，可一直停在边界。 |

[FOC-172](TheoremIndex.md#foc-172) · [FOC-173](TheoremIndex.md#foc-173) · [FOC-174](TheoremIndex.md#foc-174) · [FOC-175](TheoremIndex.md#foc-175) · [FOC-176](TheoremIndex.md#foc-176) · [FOC-177](TheoremIndex.md#foc-177) · [FOC-178](TheoremIndex.md#foc-178) · [FOC-179](TheoremIndex.md#foc-179) · [FOC-180](TheoremIndex.md#foc-180)

<a id="program8231"></a>

## 式 (8.37) · 正的标称增长与保留约束

[`recoveryQP`](../ILeanSafeAutonomyCBF/Synthesis/RecoveryQP.lean#L65) 从原联合控制器中仅替换指定越界行 $j$。在固定时刻与实际状态，决策 $((u,\delta),c)$ 必须同时满足

$$
u\in U,\quad u\in H_i\ (i\ne j),\quad
R_{\rm soft}(u)\le\delta,\quad 0<c\le n_j(u).
$$

保留的安全行、状态上下界、跟踪软行沿用原有预算。式 (8.37) 本身只约束标称项 $n_j$。没有擅自将未知扰动改成零，也没有强加统一正下限。应用时选一阶安全函数，通用行的代数等式本身不检查相对阶。无上限松弛可取 $\max(0,R_{\rm soft}(u))$，故单点可行当且仅当保留硬集内有正标称增长输入。

若有限非空的多条越界行共用一个正速率，则[充要条件](../ILeanSafeAutonomyCBF/Synthesis/RecoveryOptimum.lean#L83)是同一保留硬可行输入使所有对应速率均严格为正，可取其最小值。[两行 $u,-u$](../Tests/RecoveryProgram.lean#L68) 逐行可行但没有共同输入，[两行 $1+u,1-u$](../Tests/RecoveryProgram.lean#L81) 可共享正速率。这里验证的是单点合取，后续执行定理针对选定的单行。

[FOC-181](TheoremIndex.md#foc-181) · [FOC-182](TheoremIndex.md#foc-182) · [FOC-183](TheoremIndex.md#foc-183)

<a id="optimum8231"></a>

## 增长奖励、最大速率及最优解是否取到

设 $J_0(u)$ 为取最小平方松弛后的基础代价。对于 $K>0$，最优决策若存在，必有 $c=n_j(u)$。当输入固定时，直接增大尚未饱和的 $c$ 就能降低代价。换输入后基础代价也改变，故候选规范决策最优的[精确判据](../ILeanSafeAutonomyCBF/Synthesis/RecoveryOptimum.lean#L61)为对每个可行正速率输入 $v$ 都有

$$
K\big(n_j(v)-n_j(u)\big)\le J_0(v)-J_0(u).
$$

- 紧输入集下，若严格恢复问题非空，保留硬集是紧集，连续标称率在其上[取得正的最大值](../ILeanSafeAutonomyCBF/Synthesis/RecoveryOptimum.lean#L122)。这与带跟踪代价的最优决策是两个问题。
- [反例 178](Assumptions.md#recovery-attainment-178) 中最大速率为 1，但 $0<K\le2$ 时严格正域内无最优解，$K=3$ 时唯一最优速率仅为 $1/2$。本例达到最快速率的阈值是 $K\ge4$。
- 单独加入 $c\ge\varepsilon>0$，紧输入集、正奖励和修正问题非空足以[保证最优解存在](../ILeanSafeAutonomyCBF/Synthesis/RecoveryOptimum.lean#L134)。约化后是紧集上的连续函数最小化。[固定 $c=\varepsilon$ 与正下限有相同的输入可行条件](LibraryUsage.md#first-order-recovery)，但前者的奖励是常数，两者目标可能选出不同输入。见[非零松弛正例](../Tests/RecoveryProgram.lean#L47)和[下限测试](../Tests/RecoveryProgram.lean#L58)。

[FOC-184](TheoremIndex.md#foc-184) · [FOC-185](TheoremIndex.md#foc-185) · [FOC-186](TheoremIndex.md#foc-186) · [FOC-187](TheoremIndex.md#foc-187) · [FOC-188](TheoremIndex.md#foc-188) · [FOC-189](TheoremIndex.md#foc-189) · [FOC-190](TheoremIndex.md#foc-190) · [FOC-191](TheoremIndex.md#foc-191) · [FOC-192](TheoremIndex.md#foc-192)

<a id="cost8231"></a>

## 式 (8.38) · 整段积分目标与反例 176

沿用原书的固定比较时域。越界时重启的做法是将新问题的初始时刻设为 $a=t_1$，只比较同一固定恢复段 $[a,d]$ 上的合格执行。若各竞争者在 $t_1$ 前完全相同，前缀代价在比较中相消。没有优化依赖于决策的首次到达时刻。

$$
J_{\rm rec}=\int_a^d\left(\beta\delta(t)^2+
\lVert u(t)-u_{\rm ref}(t,x(t))\rVert^2-Kc(t)\right)\,dt
=J_{\rm joint}-K\int_a^d c(t)\,dt .
$$

[`ValidRecovery`](../ILeanSafeAutonomyCBF/Synthesis/RecoveryCost.lean#L31) 要求同一受扰系统和初态的执行、时域与状态域、逐时联合行、跟踪代价、松弛平方、增长决策与标称增长可积。[积分等式](../ILeanSafeAutonomyCBF/Synthesis/RecoveryCost.lean#L48)在此基础上成立。全局最优要求任一合格竞争轨迹的额外增长奖励不超过其基础代价增量。特别地，零基础代价加上最大的累计增长决策已经足够。逐时比较只固定一个状态，整段比较需沿各自实际轨迹取参考。

**[反例 176](Assumptions.md#recovery-rate-176)** 同时满足逐时唯一最优、每时刻增长最快、整段积分最优及严格递增。取 $\dot x=-x-1+u,\ u\in[0,1],\ b=x,\ x(0)=-1$。无扰动时 $u=1$ 给出 $x=-e^{-t}$，$c=e^{-t}>0$，但任意有限 $T$ 上累计仅有 $1-e^{-T}<1$。由 $\dot x+x\le0$，其他允许执行也无法到零。原书从严格递增推到有限时刻重新为正的推理需要[定量增长和足够时域](#deadline8231)，加大奖励系数无法弥补可达性的缺口。

[FOC-193](TheoremIndex.md#foc-193) · [FOC-194](TheoremIndex.md#foc-194) · [FOC-195](TheoremIndex.md#foc-195) · [FOC-196](TheoremIndex.md#foc-196)

<a id="executed8231"></a>

## 从恢复决策到实际执行与切换

[实际导数桥接](../ILeanSafeAutonomyCBF/Synthesis/RecoveryExecution.lean#L37)给出 $\dot y=n_j+Db_j\,w\ge c+Db_j\,w$。若不知道完整扰动界，可直接验证有符号投影的下界并累计，或只在越界时验证 $c+Db_j\,w\ge\varepsilon>0$。若有范数界，则全段施加 $c\ge\varepsilon+\lVert Db_j\rVert W$ 并检查解覆盖期限，即可推出首次到零及其后的严格正性。分量盒可通过[精确导数下界](../ILeanSafeAutonomyCBF/Recovery/Robust.lean#L131)接入标量定理。

[反例 177](Assumptions.md#recovery-noise-177) 从安全的起点出发实际越界。整个执行共享一次 $Z\sim{\rm Unif}[-3,-2]$，$0\le u\le1$。虽然最优标称速率恒为 1，实际导数至多为 $-1$。在这个有界支持的具体模型上，恢复时域内失败的概率为 1。仅有分布支持有界的信息无法替代控制能力与投影下界。

[切换定理](../ILeanSafeAutonomyCBF/Synthesis/RecoveryExecution.lean#L90)要求恢复段持续净增长并覆盖期限，随后给出从末状态开始的第二段受扰解、扰动集合及普通鲁棒安全行，增益在负半轴非正。两段可有不同的单侧导数。结论是被恢复的行在后段非负，不假设自动存在下一段解或最优反馈。

[执行测试](../Tests/RecoveryExecution.lean#L84)取 $\dot x=u-1$，从 $-1$ 以 $u=c=2$ 恢复。[净速率](../Tests/RecoveryExecution.lean#L121)与[累计判据](../Tests/RecoveryExecution.lean#L129)均给出首次到零的期限 1。维持原输入至 2 则[严格穿越](../Tests/RecoveryExecution.lean#L139)，在 1 改用 $u=1$ 则[保持边界](../Tests/RecoveryExecution.lean#L151)。[独立下游](LibraryUsage.md#first-order-recovery)另验净速率 $3/4$、首次到达 $4/3$ 和普通控制器重新可行。

[FOC-197](TheoremIndex.md#foc-197) · [FOC-198](TheoremIndex.md#foc-198) · [FOC-199](TheoremIndex.md#foc-199) · [FOC-200](TheoremIndex.md#foc-200) · [FOC-201](TheoremIndex.md#foc-201) · [FOC-202](TheoremIndex.md#foc-202)

<a id="verification8231"></a>

## 式 (8.35)–(8.38) 本地验收

- 稳定基线 `v0.7.0`。开发基线为 [PR #88](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/88) 的合并提交 `4bfd0c0`，[主分支验证](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/53091359666)对应上一阶段。本次为本地检查。
- 新增 6 个专题模块、7 个测试模块和 1 个[独立下游案例](../integration/Downstream/IntegralDemo/FirstOrderRecovery.lean)。检查编译后的证明，40 条新增定理均被测试直接调用。反例 176–178 分别登记，汇总声明只用标准公理。
- `lake build`、`lake build Checks`、`lake test` 通过。公理审计覆盖 895 个模块、23,678 个声明（含自动生成项）。索引、公开接口及历史记录各核对 1794 条。
- 独立路径依赖工程逐字节比对 301 个主库源文件、98 个下游源文件，并核对构建产物清单与 9 个锁定依赖版本。在独立工程中对 1794 条声明运行 `#check` 和 `#print axioms`，5 条无公理依赖，其余只用 `propext`、`Classical.choice`、`Quot.sound`。核对 13 处直接调用，另行编译[指南中的首次到达与固定速率示例](LibraryUsage.md#first-order-recovery)。
- `leanchecker` 内核重放全部通过，逐项比对源文件清单。主库含总入口 301 个模块、示例 142 个、测试 452 个、项目下游 98 个，共 993 个。独立工程另行重放全部 98 个下游模块。
- 路线生成与一致性检查、文档链接与架构检查、27 项证据脚本测试及 13 项发布检查脚本测试均通过。项目版本和依赖锁文件未改动。

<a id="degree8232"></a>

## 定义 8.1 与式 (8.39) · 正阶

第 8.2.3.2 节，印刷第 119–120 页，PDF 第 135–136 页。设 $m>0$ 为相对阶，沿给定解记 $y_0(t)=b(x(t))$。[`JetOn`](../ILeanSafeAutonomyCBF/Recovery/PositiveDegree.lean) 要求 $y_i$ 在执行区间上的实际导数为 $y_{i+1}$，端点使用区间内导数。定义

$$
\rho(t)=\min\bigl(\{i\in\mathbb{N}:i<m,\ y_i(t)>0\}\cup\{m\}\bigr).
$$

- 若 $r<m$，则 $\rho(t)=r$ 当且仅当 $y_r(t)>0$，且所有更低层非正。特别地，$b=0$ 仍未达到正阶零。
- $\rho(t)=m$ 当且仅当 $m$ 以下各层均非正。此时没有关于 $y_m$ 符号的结论。正阶记录当前轨迹的符号，相对阶描述控制首次出现的阶次。
- 若关键层减去 $\varepsilon$，严格正要求原值严格大于 $\varepsilon$。等号只给出非负。[边界回归](../Tests/RecoveryPhase.lean#L44)覆盖临界值。

[FOC-203](TheoremIndex.md#foc-203) · [FOC-204](TheoremIndex.md#foc-204) · [FOC-205](TheoremIndex.md#foc-205) · [FOC-206](TheoremIndex.md#foc-206) · [FOC-207](TheoremIndex.md#foc-207) · [FOC-208](TheoremIndex.md#foc-208) · [FOC-209](TheoremIndex.md#foc-209) · [FOC-210](TheoremIndex.md#foc-210)

<a id="rows8232"></a>

## 式 (8.40) · 逐时选阶与固定阶段

令 $\psi_0=y_0$，以 $i=1,\ldots,m$ 编号，导数取自同一执行区间上的 $\psi_{i-1}$。原式的逐时解释取 $r=\rho(t)$，分段修正取 $r=\rho(a)$ 并保持到段末。两者均使用

$$
\psi_i =
\begin{cases}
\dot\psi_{i-1}, & i<r,\\
\dot\psi_{i-1}-\varepsilon, & i=r,\\
\dot\psi_{i-1}+\alpha_i(\psi_{i-1}), & i>r .
\end{cases}
$$

[`RecursionOn`](../ILeanSafeAutonomyCBF/Recovery/Recursion.lean) 把导数存在性写进条件。Lean 中 `gain (i-1)` 对应 $\alpha_i$。若区间上正阶恒定，逐时递推可以直接转为固定递推。对 $a<d$ 和 $1\le r\le m$，用导数唯一性逐层得到 $\psi_i=y_i$（$i<r$）及 $\psi_r=y_r-\varepsilon$。

原书写的是常数 $\varepsilon>0$ 与 $\mathcal K$ 类增益。逐时模型沿用同一个常数。分段修正允许在新段重新选择常数，并重验全部相关行。保持证明只用到了增益在实际负值处非正这一性质。若所选 $\mathcal K$ 类函数只定义在非负半轴，须说明其在负半轴上的延拓，或另证所需符号条件。仅有正阶不能推出上部初值同时满足。

**[反例 179](Assumptions.md#positive-degree-179)检验切换点。** [双积分器](../Tests/Counterexamples/PositiveDegree.lean#L179)取 $u=1\in[-1,1]$，$x=(t-1)^2/2-1$，$v=t-1$，$b=x$。在 $[0,2]$ 上 $x\le-1/2$，取 $\varepsilon=1$。到 $t=1$ 为止正阶为 2，之后为 1。因此第一行从 $t-1$ 变为 $t-2$。在 1 处取值 0，右极限为 $-1$。即使取恒等增益时切换点外的末行均非负，也[无法建立跨切换点的递推](../Tests/Counterexamples/PositiveDegree.lean#L160)，因为 `LiveRecursion` 要求整段的实际导数。在 $t=3/2$，$v=1/2>0$ 而新行仍为 $-1/2$。这同时说明降阶后要检查新行初值。该轨迹延长后能恢复，反例针对逐时拼接的推理。

[FOC-211](TheoremIndex.md#foc-211) · [FOC-212](TheoremIndex.md#foc-212) · [FOC-213](TheoremIndex.md#foc-213) · [FOC-214](TheoremIndex.md#foc-214) · [FOC-215](TheoremIndex.md#foc-215) · [FOC-216](TheoremIndex.md#foc-216)

<a id="authority8232"></a>

## 最高阶控制能力与扰动

**[反例 180](Assumptions.md#recovery-authority-180)检验恢复是否可行。** 对 $x'=v,\ v'=-1+u$，从 $(-1,0)$ 出发，$0\le u\le1$。输出 $x$ 的相对阶为 2，满输入给出全时静止解。对[每个合法输入和对应的已有解](../Tests/Counterexamples/RecoveryAuthority.lean#L141)，有 $v\le0$、$x\le-1$。即使控制系数非零，最高阶也可能没有严格正的可用增长量。

令 $q=L_f^{m-1}b$。复用[一阶扰动估计](#robust8231)，[`topRow`](../ILeanSafeAutonomyCBF/Recovery/Authority.lean) 在给定状态及输入的裕量为

$$
\sigma(x,u)= L_f q(x)+L_g q(x)u-\|Dq(x)\|\,W,\qquad W\ge0.
$$

对完整范数球，存在统一严格正的行下界当且仅当 $\sigma>0$。非空紧输入集上，存在这种输入当且仅当最大裕量严格为正。有限非空约束族需同一个输入使所有裕量严格为正，才可取其最小值。这些是逐状态判据，仍需沿实际选定输入核查整段统一下界。

**扰动补偿与净增长要分别记账。** 若约束施加在标称导数上，令标称要求为 $c$。由完整球判据，最坏情况下只能保证 $c-\|Dq\|W$。仅取 $c\ge\|Dq\|W$ 允许剩余量为零。要得到正速率 $\varepsilon$，可要求标称导数至少为 $\|Dq\|W+\varepsilon$。若已直接证明实际导数下界，则无需再次扣减。下文的 $\varepsilon$ 均指实际净增长下界。

要将该行解释为输出的第 $m$ 阶导数，给定解必须留在相对阶成立的域中。若对 $i+1<m$ 有 $D(L_f^i b)w=0$，则低层导数与漂移迭代一致，可沿解把时变扰动半径下的统一下界传给 $y_m$。只考虑满足这些投影约束的扰动时，完整球判据可能保守。这里给出的是一种充分条件。若低层投影非零，需要另行构造并证明实际导数链，仅有扰动幅值界无法自动给出高阶导数。对于反例 180 的输入上限改为 $U$ 的模型，[准确门槛](../Tests/RecoveryAuthority.lean#L37)为 $U>1+W$。$U=3,W=1$ 时取 $u=3,w=(0,-1)$，有 $x(2)=1$。$W=2$ 时最坏裕量为零。另验[低层投影不消失](../Tests/RecoveryAuthority.lean#L108)时不能直接沿用漂移导数。

[FOC-217](TheoremIndex.md#foc-217) · [FOC-218](TheoremIndex.md#foc-218) · [FOC-219](TheoremIndex.md#foc-219) · [FOC-220](TheoremIndex.md#foc-220) · [FOC-221](TheoremIndex.md#foc-221) · [FOC-222](TheoremIndex.md#foc-222)

<a id="phase8232"></a>

## 修正一 · 每段固定正阶并验证重启条件

在段首选定 $r=\rho(a)>0$ 和常数 $\varepsilon>0$。[`Phase`](../ILeanSafeAutonomyCBF/Recovery/Phase.lean) 要求实际导数链、固定递推、所有 $r\le i<m$ 的初值 $\psi_i(a)\ge0$、各该层在负值处增益非正、全段末行 $\psi_m\ge0$。$r=m$ 时初值条件为空，可用 `Phase.highest` 从最高阶下界直接构造。

只对从 $r$ 开始的上部链复用[高阶不变性](../ILeanSafeAutonomyCBF/HOCBF/Chain.lean)。由 $\psi_r\ge0$ 推出 $y_r\ge\varepsilon$，继而在非退化区间上得到

$$
y_{r-1}(t)\ge y_{r-1}(a)+\varepsilon(t-a).
$$

若 $y_{r-1}(a)<0$ 且解覆盖相应时限，则首次触零不晚于 $a-y_{r-1}(a)/\varepsilon$。在零点处仍可能没有降阶。初值等于零时，任意正的段内时长就使该层严格为正。统一选 $\theta>0$，让执行覆盖

$$
s=a+\frac{\theta-y_{r-1}(a)}{\varepsilon}.
$$

于是 $y_{r-1}(s)\ge\theta$ 且 $\rho(s)<r$，允许[跳过中间阶](../Tests/RecoveryPhase.lean#L141)。新阶段要按实际正阶重新验证余量、上部初值及可执行性。若下一阶恰为 $r-1>0$，取下一段净速率不超过 $\theta$ 可保证其关键行初值非负，其他行仍需检查。

[FOC-223](TheoremIndex.md#foc-223) · [FOC-224](TheoremIndex.md#foc-224) · [FOC-225](TheoremIndex.md#foc-225) · [FOC-226](TheoremIndex.md#foc-226) · [FOC-227](TheoremIndex.md#foc-227) · [FOC-228](TheoremIndex.md#foc-228) · [FOC-229](TheoremIndex.md#foc-229) · [FOC-230](TheoremIndex.md#foc-230) · [FOC-231](TheoremIndex.md#foc-231)

<a id="finite8232"></a>

## 修正二 · 高相对阶有限时间恢复及时间上界

[`Steps`](../ILeanSafeAutonomyCBF/Recovery/FiniteTime.lean) 把每段证明接到同一物理输出上。所有 $i<m$ 的物理量在各段与公共轨迹一致，允许输入和最高阶导数在段端有[不同的单侧值](../Tests/RecoveryPhase.lean#L162)。辅助行可在下一段重新定义。设第 $k$ 段从 $a_k$ 开始，$a_0=a$，$r_k=\rho(a_k)$。按正目标期限执行 $n$ 段，到达 $d$，则

$$
B=\sum_{k=0}^{n-1}\frac{\theta_k-y_{r_k-1}(a_k)}{\varepsilon_k},
\qquad d=a+B,\qquad \rho(d)+n\le\rho(a)\le m .
$$

**[有限时间恢复定理 FOC-240](TheoremIndex.md#foc-240)** 只要求局部可延续条件。给定 $m>0$、$L\ge0$、起点集 $S$ 和时域上限 $T$。若 $a\in S$、$a+\rho(a)L\le T$，且每个满足 $t\in S$、$r=\rho(t)>0$、$t+rL\le T$ 的重启点都能给出下一段证书，按正目标期限到达 $S$ 中的下一点，耗时至多 $L$，则存在

$$
n\le \rho(a),\qquad d=a+B\le a+\rho(a)L\le T,\qquad b(x(d))>0.
$$

证明对正阶作强归纳。正阶为零时立即结束。每完成一段，正阶至少下降 1，剩余的时间预算足以应用归纳假设。`CanAdvance` 无须预先提供完整段数或终点恢复结论。它对给定轨迹提出可执行性要求，单点 QP 可行或单点正裕量都不足以建立它。

若初始输出严格为负，连续性保证存在首次零点 $t_*\in[a,d)$，且此前输出严格为负。正目标期限给出的是严格恢复的上界。恢复后若要使用普通 HOCBF 保持安全，还须将新的第零层与物理量接合，验证高层初值、递推导数、增益符号与末行。[`Steps.safe_after`](TheoremIndex.md#foc-239) 在这些条件及段数足够时保证新链非负。

| 实际轨迹 | 阶段与重启 | 触零与严格恢复 |
| --- | --- | --- |
| [二阶独立下游](../integration/Downstream/IntegralDemo/HighRecovery.lean#L74)，沿用反例 179 | 在 $0,3/2,7/2$ 测得 $2\to1\to0$。两段净速率为 $1,1/2$，目标为 $1/2,1/8$。在 $5/4$ 重启太早，到 $3/2$ 有 $v=1/2$ 且 $x=-7/8$。 | [首次触零](../integration/Downstream/IntegralDemo/HighRecovery.lean#L210)为 $1+\sqrt{2}\le13/4$，此时正阶为 1。正目标总期限 $7/2$，取 $L=2$ 的统一界为 4。另证[恢复后保持](../integration/Downstream/IntegralDemo/HighRecovery.lean#L279)。 |
| [三阶积分器](../Tests/ThirdOrderRecovery.lean#L98)，$x=t^3/6-t-4$，$u=1$ | 在 $0,1,2,7$ 测得 $3\to2\to1\to0$。速率均为 1，目标为 $1,1/2,1/3$。第二段末需另验 $v(2)=1$ 才能按所选速率重启。 | [首次零点](../Tests/ThirdOrderRecovery.lean#L198)在 $(3,4)$，按计划 $x(7)=277/6$，取 $L=5$ 的[统一界](../Tests/ThirdOrderRecovery.lean#L284)为 15。 |

[FOC-232](TheoremIndex.md#foc-232) · [FOC-233](TheoremIndex.md#foc-233) · [FOC-234](TheoremIndex.md#foc-234) · [FOC-235](TheoremIndex.md#foc-235) · [FOC-236](TheoremIndex.md#foc-236) · [FOC-237](TheoremIndex.md#foc-237) · [FOC-238](TheoremIndex.md#foc-238) · [FOC-239](TheoremIndex.md#foc-239) · [FOC-240](TheoremIndex.md#foc-240)

<a id="verification8232"></a>

## 定义 8.1 与式 (8.39)–(8.40) 本地验收

- 稳定基线 `v0.7.0`。开发基线为 [PR #89](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/89) 的合并提交 `8a89d1b`，[主分支验证](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/53145220892)对应一阶恢复。
- 增加 5 个专题模块、5 个测试模块及 1 个[独立下游案例](LibraryUsage.md#high-recovery)。反例 179、180 分别登记。检查编译后证明的直接依赖，新增的 38 条公开定理与引理均有直接调用，两个反例的汇总声明仅使用标准公理。
- `lake build`、`lake build Checks`、`lake test` 通过。公理审计覆盖 905 个模块、24,070 个声明（含自动生成项）。定理索引、总入口和历史记录分别核对 1832 条。新增编号 [FOC-203](TheoremIndex.md#foc-203) 至 [FOC-240](TheoremIndex.md#foc-240)，既有条目与类型指纹保留。
- 项目下游构建通过。另建独立的本地路径依赖工程，逐字节比对 306 个主库源文件和 99 个下游源文件，并核对编译产物清单与 9 个锁定依赖。1832 条公开声明均经 `#check` 和 `#print axioms` 检查。5 条无公理依赖，其余仅使用 `propext`、`Classical.choice`、`Quot.sound`。核实二阶案例 16 处直接调用，并独立编译[使用指南](LibraryUsage.md#high-recovery)中的两个例子。
- `leanchecker` 内核回放通过，逐项核对模块名与源文件。主库含总入口 306 个模块、示例 142 个、测试 457 个、项目下游 99 个，共 1004 个。独立路径依赖工程另行回放全部 99 个下游模块。
- 路线生成与一致性检查、文档和架构证据检查、27 项证据脚本测试及 13 项发布检查脚本测试通过。项目版本仍为 `0.7.0`，工具链和依赖锁文件保持不变。

<a id="update"></a>

## 后续维护

按[入库标准](TheoremAdmission.md#chapter-membership)登记第 8 章的编号、假设、结论、证明及回链。增加结果时，分别注明比较域、终时、权重、尺度和取到性。[路线 12](BookMap.md#step-12) 三项均已完成。维护恢复结论时，应区分逐时选阶、分段执行、首次触零、严格进入及其后的安全保持。第 8 章系统性只读审查另行开展。

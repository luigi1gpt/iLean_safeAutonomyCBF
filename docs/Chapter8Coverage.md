# 第 8 章逐式核查 · 分层最优控制与安全恢复

[路线 12](BookMap.md#step-12) · [自由终时规划](#planning) · [归一化与反例 169](#normalization) · [参考执行](#execution) · [第 8.1 节下游用例](LibraryUsage.md#free-reference)

[第 8.2.1 节](#hamiltonian) · [充分条件与迁移](#transfer) · [终时变分](#variation) · [必要性与反例 170](#stationarity) · [饱和](#saturation) · [独立下游](LibraryUsage.md#free-extremal) · [验收](#verification821)

本页覆盖第 8.1 节与第 8.2.1 节的式 (8.1)–(8.14)，原书印刷第 110–113 页（PDF 第 126–129 页）。沿用第 1 章式 (1.1)–(1.5) 对运行代价、终端代价和过程约束的区分，复用第 2.5 节的控制仿射系统与输入盒。当前开发版以 `v0.7.0` 为稳定基线，第 8.1 节从 `039bd7a` 开始，第 8.2.1 节从 `9f9dc97` 开始。当前止于最优轨迹规划。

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

<a id="update"></a>

## 后续维护

按[入库标准](TheoremAdmission.md#chapter-membership)登记第 8 章的编号、假设、结论、证明及回链。增加结果时，分别注明比较域、终时、权重、尺度和取到性。按[路线 12](BookMap.md#step-12)的整项标准验收，第 8.1 节是第一项的阶段成果。

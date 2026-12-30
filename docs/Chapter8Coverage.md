# 第 8 章逐式核查 · 分层最优控制与安全恢复

[路线 12](BookMap.md#step-12) · [自由终时规划](#planning) · [归一化与反例 169](#normalization) · [参考执行](#execution) · [独立下游用例](LibraryUsage.md#free-reference)

本页覆盖第 8.1 节式 (8.1)–(8.8)，原书印刷第 110–112 页（PDF 第 126–128 页）。沿用第 1 章式 (1.1)–(1.5) 对运行代价、终端代价和过程约束的区分，复用第 2.5 节的控制仿射系统与输入盒。当前开发版以 `v0.7.0` 为稳定基线，从 `039bd7a` 继续。第 8.2.1 节尚未开始。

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

本次独立复用使用开发源码的本地路径依赖。稳定版标签不包含本节内容。路线 12 第一项还包含后续必要条件推导，本次未将它标为整项完成。

<a id="update"></a>

## 后续维护

按[入库标准](TheoremAdmission.md#chapter-membership)登记第 8 章的编号、假设、结论、证明及回链。增加结果时，分别注明比较域、终时、权重、尺度和取到性。按[路线 12](BookMap.md#step-12)的整项标准验收，第 8.1 节是第一项的阶段成果。

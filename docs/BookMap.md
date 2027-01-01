# 按原书推进的 Lean 4 形式化清单

[返回进度总表](../README.md#形式化路线) · [第 2 章整改](Chapter2Remediation.md) · [第 2 章覆盖](Chapter2Coverage.md) · [第 3 章整改](Chapter3Remediation.md) · [第 3 章覆盖](Chapter3Coverage.md) · [第 2 章](#step-1) · [第 3 章](#step-8) · [可行性](#step-9) · [参数学习](#step-9a) · [自适应控制](#step-10) · [未知动力学与事件触发](#step-11) · [第 7 章覆盖](Chapter7Coverage.md) · [第 7 章整改](Chapter7Remediation.md) · [第 6 章覆盖](Chapter6Coverage.md) · [最优控制与应用](#step-12) · [第 8 章覆盖](Chapter8Coverage.md) · [更新方法](#update)

按研究问题查找已证明的结果，请打开[定理索引](TheoremIndex.md)。本清单按原书推进，先完成第 2、3 章的核心理论，让一阶和高阶安全性证明都能单独复用。之后研究如何在输入受限、采样和模型不确定时保持安全，再把结果用于交通和机器人。

- **怎么读**　路线号按原书主题排列。架构阶段按[数学依赖](Architecture.md#modules)划分，一个架构阶段可以包含多项路线。第 5 章单列为 9a，以保持自适应与事件触发的编号。第 1 章的建模工作分别归入 7 和 12。
- **怎么计数**　每个复选框代表一项可核查的成果。全部勾选才算完成该行。定义、定理、整章的工作量不同，阶段数不折算为全书完成百分比。标为“项目检验”的例子由本项目设计。
- **怎么定位**　依据 Xiao、Cassandras、Belta 的 *Safe Autonomy with Control Barrier Functions: Theory and Applications*。本地参考文件为 `ref/1234978-3-031-27576-0.pdf`，共 228 页，封面计第 1 页。PDF 不随仓库分发。

## 第 2 章的基础库补充

第 2 章路线 1–7 的 19 项验收已完成，原审查的 15 项整改均已验收，并已通过[最终复审](Chapter2Remediation.md#final-review)。第 2 章核心成果已随 [`v0.2.0`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/releases/tag/v0.2.0) 发布。[`v0.3.0`](Release.md#v0-3-0) 收录了[第 3 章的七项验收](#step-8)，包括定义 3.1–3.5、定理 3.1–3.3 的条件版及对应反例、第 3.3 节 ACC、第 3.4 节积分型高阶控制障碍函数和第 3.5 节的逐点优化、采样与机器人案例。[`v0.4.0`](Release.md#v0-4-0) 收录[第 4 章的三项验收](#step-9)，涵盖罚权、可行性保证和 ACC 案例。[`v0.5.0`](Release.md#v0-5-0) 收录[第 5 章的四项验收](#step-9a)，涵盖参数搜索、学习分类与机器人控制案例。[`v0.6.0`](Release.md#v0-6-0) 收录[第 6 章的八项验收](#step-10)，涵盖 PACBF、RACBF、两者的比较及巡航控制案例。[`v0.7.0`](Release.md#v0-7-0) 收录[第 7 章的七项验收](#step-11)，涵盖未知动力学与事件触发控制。逐式范围与证明边界见[第 2 章](Chapter2Coverage.md#decisions)、[第 3 章](Chapter3Coverage.md#decisions)、[第 4 章](Chapter4Coverage.md)、[第 5 章](Chapter5Coverage.md)、[第 6 章](Chapter6Coverage.md)及[第 7 章](Chapter7Coverage.md)覆盖表。下列补充结果不另计路线项，具体条件与反例见[数学假设清单](Assumptions.md)。

* [组合示例](../Examples/SafeAndConvergent.lean)在同一解上证明安全与收敛。[单积分器](../Examples/SingleIntegrator.lean)给出具体系统，[第 2 章测试](../Tests/Chapter2.lean)核对两者的组合。
* [式 (2.6) 的正则边界判据](../ILeanSafeAutonomyCBF/Invariance/Nagumo.lean)分别给出[自治场](TheoremIndex.md#inv-016)和[时变场](TheoremIndex.md#inv-015)的充要条件。[调用测试](../Tests/Nagumo.lean)与[反例二十、二十一](Assumptions.md#case-20)检验正则性、可解性和起始时刻。
* [式 (2.9)–(2.10)](Assumptions.md#violation)从标量不等式得到[违反量的指数界](TheoremIndex.md#cbf-007)和[正衰减率下的极限](TheoremIndex.md#cbf-008)。由[误差界](TheoremIndex.md#cbf-009)或[紧集条件](TheoremIndex.md#cbf-010)可推出距离趋零。[反例二十六](Assumptions.md#violation-far)和[反例二十七](Assumptions.md#asymptotic-entry)区分违反量趋零、距离趋零和有限时间进入。
* [式 (2.11) 的状态约束](Assumptions.md#state-domain)有两种证明路径，可由 [INV-017](TheoremIndex.md#inv-017) 传递安全集的包含关系，也可由 [INV-002](TheoremIndex.md#inv-002) 合并同一闭环的两个不变集。[有界域检验](../Tests/StateDomain.lean)和[越界反例](../Tests/Counterexamples/StateDomain.lean#L45)覆盖不同的初值要求。
* [式 (2.13)、(2.16) 与实际输入](Assumptions.md#attainment)补充紧输入集上的 [CBF 最大值](TheoremIndex.md#cbf-011)和 [CLF 最小值](TheoremIndex.md#clf-005)。[反例二十八、二十九](../Tests/Counterexamples/Unattained.lean)和[紧盒对照](../Tests/Attainment.lean)说明闭性、确界和可行输入之间的关系。[QP-008](TheoremIndex.md#qp-008) 复用前一条定理。
* [有限分段 OCP](Assumptions.md#piecewise)衔接式 (2.17)–(2.20) 与采样执行。已验证[有限前缀安全](TheoremIndex.md#ocp-015)、[转换为经典解的充要条件](TheoremIndex.md#ocp-018)、[两种代价](../Tests/PiecewiseCost.lean#L101)与[折点反例](../Tests/Counterexamples/Piecewise.lean#L171)。
* [交集定理](../ILeanSafeAutonomyCBF/Invariance/Intersection.lean)适用于同一闭环下分别前向不变的集合。[调用测试](../Tests/Intersection.lean)覆盖二元交集和指标族。[交集反例](../Tests/Counterexamples/Intersection.lean)排除了只在交集上检查输入的弱化。
* [有界输入反例](../Tests/Counterexamples/BoundedCLF.lean)给出一个能满足放宽后的不等式、却无法满足指定下降条件的状态。
* 路线 7 已证明[松弛 CLF 估计与常目标跟踪](Architecture.md#relaxed)，覆盖给定有限时域轨迹和从时刻零出发的全局解。[任意起点的区间不变性](Architecture.md#interval)和[分段安全拼接](Architecture.md#sampled)已实现。

## 第 2 章 · 基础安全性、稳定性与优化

<a id="step-1"></a>

### 1 · K 类与扩展 K 类函数 · 定义 2.1

架构阶段 1 · §2.3 · 印刷第 11 页 · PDF 第 28 页

- [x] 用 [`ClassKOn`、`IsClassK`、`IsExtendedClassK`](../ILeanSafeAutonomyCBF/Foundations/ClassK.lean) 表示区间、严格单调性和零点条件，证明非负值域及附加 Lipschitz 条件下的限制引理。
- [x] 用 [`id_classKOn`](../Examples/SingleIntegrator.lean#L20) 和 [`id_extended`](../Examples/SingleIntegrator.lean#L23) 验证恒等函数的普通与扩展 K 类条件。两条测试分别[直接构造](../Tests/Chapter2.lean#L18) `IsClassK id 1` 和[补上 Lipschitz 条件后调用限制引理](../Tests/Chapter2.lean#L20) `IsExtendedClassK.restrict`（[FND-001](TheoremIndex.md#fnd-001)）。

**定义域说明**　[`ClassKOn`](../ILeanSafeAutonomyCBF/Foundations/ClassK.lean#L16) 对任意集合 $D$ 都要求 $\alpha(0)=0$。两函数在 $D$ 上相等时，若 $0\in D$，可直接互换。若 $0\notin D$，还要核对零点取值。见[边界测试与适用范围](Assumptions.md#class-k-zero)。

<a id="step-2"></a>

### 2 · 前向不变性 · 定义 2.2

架构阶段 1 · §2.3 · 印刷第 11 页 · PDF 第 28 页

- [x] 以 [`IsSolutionOn`、`IsSolutionFrom`、`IsSolution`](../ILeanSafeAutonomyCBF/Dynamics/Trajectory.lean) 区分时间域，单独表达前向完备性。
- [x] 定义 [`IsForwardInvariant` 与 `safeSet`](../ILeanSafeAutonomyCBF/Invariance/Basic.lean)，在前向完备性假设下证明每个安全初值都存在全局安全解。

<a id="step-3"></a>

### 3 · 控制障碍函数 CBF · 定义 2.3

架构阶段 1 · §2.3 · 印刷第 11 页 · PDF 第 28 页

- [x] 定义控制仿射系统 [`ControlAffineSystem`](../ILeanSafeAutonomyCBF/Dynamics/ControlAffine.lean#L17) 与闭环 [`ControlAffineSystem.closedLoop`](../ILeanSafeAutonomyCBF/Dynamics/ControlAffine.lean#L27)，用 [`lieF`](../ILeanSafeAutonomyCBF/Dynamics/LieDerivative.lean#L18) 和 [`lieG`](../ILeanSafeAutonomyCBF/Dynamics/LieDerivative.lean#L21) 分别表示漂移项与控制方向的 Lie 导数。
- [x] 用 [`IsCBFWith`、`IsCBF` 和 `safeInputs`](../ILeanSafeAutonomyCBF/CBF/Basic.lean) 区分式 (2.13) 的上确界条件、边界正则性和实际安全输入。

<a id="step-4"></a>

### 4 · CBF 前向不变性 · 定理 2.1

架构阶段 1 · §2.3 · 印刷第 13 页 · PDF 第 30 页

查阅[反馈版 CBF-001](TheoremIndex.md#cbf-001)、[时间输入版 CBF-002](TheoremIndex.md#cbf-002)或[边界判据 CBF-003](TheoremIndex.md#cbf-003)。

- [x] 证明正则零水平集上的充分判据 [`forwardInvariant_of_boundary`](../ILeanSafeAutonomyCBF/Invariance/RegularBoundary.lean#L135)（[INV-004](TheoremIndex.md#inv-004)），以及闭环向量场的局部 Lipschitz 性 [`locallyLipschitz_closedLoop`](../ILeanSafeAutonomyCBF/Dynamics/ClosedLoop.lean#L16)（[DYN-001](TheoremIndex.md#dyn-001)）。
- [x] 证明 [`IsCBFWith.forwardInvariant` 和 `forwardInvariant_input`](../ILeanSafeAutonomyCBF/CBF/ForwardInvariance.lean)。要求实际输入在每个非负时刻、每个安全状态上满足约束，分别明确反馈和时间输入的正则性。
- [x] 用 [`path_only_counterexample`](../Tests/Chapter2.lean) 验证量词限制。取 $u(t)=-2t$、$x(t)=-t^2$，仅在这条轨迹尚安全时检查约束，仍会越界。

<a id="step-5"></a>

### 5 · 控制 Lyapunov 函数 CLF · 定义 2.4

架构阶段 1 · §2.4 · 印刷第 13 页 · PDF 第 30 页

- [x] 定义 [`IsCLFWith`、`IsCLF` 和 `clfInputs`](../ILeanSafeAutonomyCBF/CLF/Basic.lean)，区分二次界、式 (2.16) 的下确界和实际下降约束。
- [x] 在 [`quadratic_clf`](../Examples/SingleIntegrator.lean) 中验证单积分器的 $V(x)=x^2$ 及参数 $(1,1,2)$。

<a id="step-6"></a>

### 6 · CLF 与指数稳定性 · 定理 2.2

架构阶段 1 · §2.4 · 印刷第 14 页 · PDF 第 31 页

查阅[反馈版 CLF-001](TheoremIndex.md#clf-001)、[时间输入版 CLF-002](TheoremIndex.md#clf-002)或[单条轨迹估计 CLF-003](TheoremIndex.md#clf-003)。

- [x] 从[标量指数估计](../ILeanSafeAutonomyCBF/Foundations/ExponentialBound.lean)推出 [`value_le_exp` 和 `norm_le_exp`](../ILeanSafeAutonomyCBF/CLF/ExponentialStability.lean)，实际输入沿给定解满足同一衰减率下的下降约束。
- [x] 用反馈版 [`IsCLFWith.exponentiallyStable`](../ILeanSafeAutonomyCBF/CLF/ExponentialStability.lean#L57) 和时间输入版 [`IsCLFWith.exponentiallyStable_input`](../ILeanSafeAutonomyCBF/CLF/ExponentialStability.lean#L66) 证明统一指数界。由此推出[零解保持 STAB-001](TheoremIndex.md#stab-001)和[收敛 STAB-002](TheoremIndex.md#stab-002)，加上前向完备性后得到[全局收敛解的存在性 STAB-003](TheoremIndex.md#stab-003)。
- [x] 用 [`neg_feedback_stable`](../Examples/SingleIntegrator.lean) 和 [`inf_only_counterexample`](../Tests/Chapter2.lean) 对照 $u=-x$ 与 $u=0$。后者允许非零常值解，说明下确界条件不能替代实际输入的下降条件。

<a id="step-7"></a>

### 7 · CBF–CLF–QP · 第 2.5 节

架构阶段 2 · 印刷第 14–18 页 · PDF 第 31–35 页 · 复用 3–6

- [x] 定义[仿射约束](../ILeanSafeAutonomyCBF/Constraints/Affine.lean)与[联合可行性](../ILeanSafeAutonomyCBF/Constraints/JointFeasibility.lean)，证明联合可行推出分别可行，并用 [`separate_not_joint`](../Tests/Counterexamples/JointFeasibility.lean) 证明两条约束各自有解时仍可能没有共同输入。
- [x] 形式化式 (2.17)–(2.20) 的 [`OCP`](../ILeanSafeAutonomyCBF/OptimalControl/Problem.lean#L25)、输入盒 [`InputBox`](../ILeanSafeAutonomyCBF/Constraints/InputBox.lean#L15)、两条仿射约束 [`cbfRow`](../ILeanSafeAutonomyCBF/Constraints/BarrierRows.lean#L19) 与 [`relaxedCLFRow`](../ILeanSafeAutonomyCBF/Constraints/BarrierRows.lean#L24)，以及含松弛的 [`OCP.CBFData`](../ILeanSafeAutonomyCBF/OptimalControl/CBF.lean#L26)。在初值安全且对所有 $r<0$ 有 $\alpha(r)\le0$ 的前提下，从 OCP-CBF 可行推出原 OCP 可行，分别验证[同一轨迹 OCP-007](TheoremIndex.md#ocp-007)和[问题层面的蕴涵 OCP-008](TheoremIndex.md#ocp-008)。
- [x] 用 [`OCP.CBFData.pointwise`](../ILeanSafeAutonomyCBF/Synthesis/CBFQP.lean#L27) 表示式 (2.21)，定义 [`PointProblem.Feasible`](../ILeanSafeAutonomyCBF/Optimization/QuadraticProgram.lean#L55) 和 [`PointProblem.IsOptimal`](../ILeanSafeAutonomyCBF/Optimization/QuadraticProgram.lean#L64)。由 [`pointwise_feasible_iff`](../ILeanSafeAutonomyCBF/Synthesis/CBFQP.lean#L35)（[QP-001](TheoremIndex.md#qp-001)）证明决策 $(u,\delta_r)$ 可行当且仅当同一个 $u$ 满足输入界、CBF 行和松弛 CLF 行。
- [x] 将 [`FeasibleFeedback`](../ILeanSafeAutonomyCBF/Synthesis/FeedbackSafety.lean#L25) 接入定理 2.1，证明[反馈安全性 FB-002](TheoremIndex.md#fb-002)、[有界松弛下的函数值估计 RCLF-003](TheoremIndex.md#rclf-003)、[零松弛指数界 RCLF-007](TheoremIndex.md#rclf-007)和[常目标跟踪 RCLF-010](TheoremIndex.md#rclf-010)。在有限维、反馈局部 Lipschitz、CBF 证书成立且沿解松弛趋零时，[`safe_and_tendsto`](../ILeanSafeAutonomyCBF/Synthesis/FeedbackTracking.lean#L54)（[FB-007](TheoremIndex.md#fb-007)）保证同一条初值安全的闭环解保持安全并收敛到目标。
- [x] 用 [`Schedule`](../ILeanSafeAutonomyCBF/SampledData/Schedule.lean#L20)、[`Schedule.hold`](../ILeanSafeAutonomyCBF/SampledData/Schedule.lean#L88)、[`IsExecution`](../ILeanSafeAutonomyCBF/SampledData/Schedule.lean#L120) 和 [`IsHeldExecution`](../ILeanSafeAutonomyCBF/SampledData/Schedule.lean#L127) 描述采样、零阶保持、分段解及保持输入下的执行。证明[半轴覆盖判据 SD-005](TheoremIndex.md#sd-005)、[逐段安全拼接 SD-015](TheoremIndex.md#sd-015)和[整段 CBF 安全判据 SD-019](TheoremIndex.md#sd-019)。用 [`safe_period_iff`](../Examples/SampledIntegrator.lean#L180) 验证无输入限幅单积分器的统一周期界，用 [`sampled_not_safe`](../Tests/Counterexamples/SampledData.lean#L123) 验证限幅输入下的两秒保持反例。

**已完成的点态检验**　原书第 2.5.2 节（印刷第 17 页，PDF 第 34 页）讨论了约束冲突。项目在 $u\in[-1,1]$ 上分别用 $u=1$ 和 $u=0$ 满足 $u\ge1$ 和 $u\le0$。共同输入会导致 $1\le0$。[反例五](Assumptions.md#case-5)解释量词差异，[调用测试](../Tests/JointFeasibility.lean)覆盖共同边界点、空指标族和空输入集。

**有限时域检验**　印刷第 14–15 页，PDF 第 31–32 页。在初值安全和负值处 $\alpha(r)\le0$ 的条件下，[OCP-009](TheoremIndex.md#ocp-009) 刻画了式 (2.20) 何时可行。[输入盒与仿射行测试](../Tests/BarrierRows.lean)和[两种代价的最优性示例](../Tests/OptimalControl.lean)检验具体调用。[反例六至九](Assumptions.md#case-6)分别考察初始输入冲突、有限时间逃逸、负值延拓和不安全初值。

**逐点优化检验**　印刷第 16 页，PDF 第 33 页。[QP-002](TheoremIndex.md#qp-002) 给出可行性充要条件，[OPT-010](TheoremIndex.md#opt-010) 给出正权重下的最优松弛公式。[输入盒几何](../ILeanSafeAutonomyCBF/Constraints/InputGeometry.lean)与[平方代价性质](../ILeanSafeAutonomyCBF/Optimization/QuadraticCost.lean)支撑存在唯一性证明。[单积分器](../Tests/Pointwise.lean)验证唯一最优决策 $(-4/5,2/5)$。[反例十至十二](Assumptions.md#case-10)检验硬约束冲突、零权重以及严格递增的跳跃代价。

**连续反馈检验**　[反馈回归测试](../Tests/FeedbackSafety.lean)检验安全集交集及零松弛下的定理 2.2 估计。[非零目标示例](../Tests/RelaxedCLF.lean)验证沿轨迹的松弛量趋零可推出跟踪。[反例十三至十五](Assumptions.md#case-13)说明即使存在零松弛的安全控制，逐点最优控制仍可能使误差持续存在。

**逐点与全程最优性**　[反例十五](Assumptions.md#case-15)在相同初值和时域下核对两条轨迹的可行性与可积性。[两组严格代价比较](../Tests/Counterexamples/OptimalRelaxation.lean#L366)证明式 (2.21) 的唯一最优反馈在式 (2.17) 和 (2.20) 下均非全程最优。

**唯一性与反馈正则性**　[反例三十](Assumptions.md#case-30)使用原书式 (2.21) 的数据接口。[QP-010](TheoremIndex.md#qp-010) 在每个状态给出唯一最优决策，[FB-001](TheoremIndex.md#fb-001) 给出可行性，但[所有可行反馈都会跳变](../Tests/Counterexamples/JumpingFeedback.lean#L242)。[FB-002](TheoremIndex.md#fb-002) 要求的正则性须另证。

**松弛估计的时间方向**　[函数值界](TheoremIndex.md#rclf-003)和[跟踪误差界](TheoremIndex.md#rclf-006)都须先证 $a\le t$。[正向与单点调用](../Tests/Counterexamples/ReversedInterval.lean#L45)覆盖 $a<t$ 与 $a=t$。[反例二十五](Assumptions.md#case-25)验证去掉该前提会使两条估计同时失效。

**区间与采样检验**　[区间不变性](../ILeanSafeAutonomyCBF/Invariance/Interval.lean)区分有限区间与半轴解。[反例十六](../Tests/Interval.lean)检验延拓假设。[标量保号引理](../ILeanSafeAutonomyCBF/Foundations/Nonnegative.lean)已推广到任意起点，[CBF-006](TheoremIndex.md#cbf-006) 由式 (2.20) 与保持控制共同使用。[切换与时钟测试](../Tests/SampledData.lean)验证状态连续、导数可跳变、行值裕度和有限时间聚积。

**独立下游验证**　[采样水箱](LibraryUsage.md#tank-sampled)只从总入口调用第 2.5 节的约束、优化与采样接口。[保持输入对应最近一次采样的最优解](../integration/Downstream/Tank.lean#L208)。首段内部的 CBF 行取负值，水位仍由[分段安全证明](../integration/Downstream/Tank.lean#L187)保证非负。

**验收边界**　式 (2.21) 的逐点存在唯一性、所选控制的正则性、解的存在性和采样间安全分别核对。已完成第 2.5 节五项验收。下一采样点仍可行归入 9，具体事件触发机制的时间覆盖归入 11。

**项目检验**　单积分器 $\dot x=u$ 取 $U=\mathbb R$、$b(x)=x$，周期采样并保持 $u_k=-x(t_k)$。对全部非负初值统一保证安全的[充要条件](../Examples/SampledIntegrator.lean#L180)是 $0<T\le1$。若只从零出发，任意正周期下[状态恒为零](../Examples/SampledIntegrator.lean#L130)。在 $U=[-1,1]$、$x(0)=1$、$T=2$ 时，首段在 $3/2$ 秒已经越界。更换障碍函数后，还可让每个采样状态安全且每次 CBF 行严格为正，段内仍越界。见[反例十七至十九与证明范围](Assumptions.md#case-17)。

## 第 3 章 · 高阶安全性

<a id="step-8"></a>

### 8 · 高阶控制障碍函数 HOCBF · 第 3 章

架构阶段 3 · PDF 第 36–46 页 · 先做连续时间的安全性，组合优化与采样时再用 7

- [x] 定义 3.1（印刷第 20 页，PDF 第 37 页）。形式化[时间全导数](../ILeanSafeAutonomyCBF/Dynamics/TotalDerivative.lean#L21)和[非空区域上的相对阶](../ILeanSafeAutonomyCBF/Dynamics/RelativeDegree.lean#L43)。证明[输入首次出现](TheoremIndex.md#rd-006)、[阶数唯一](TheoremIndex.md#rd-008)及[沿解的第 $m$ 阶导数公式](TheoremIndex.md#rd-012)。验证[单积分器状态一阶](../Tests/RelativeDegree.lean#L20)、[双积分器速度一阶](../Examples/DoubleIntegrator.lean#L53)和[位置二阶](../Examples/DoubleIntegrator.lean#L58)。
- [x] 定义 3.2、定理 3.1 的整段解版本（印刷第 20 页，PDF 第 37 页）。形式化[式 (3.3)–(3.5) 与 HOBF](../ILeanSafeAutonomyCBF/HOCBF/HOBF.lean#L46)、[时变前向不变性](../ILeanSafeAutonomyCBF/Invariance/TimeVarying.lean#L19)。以[标量比较](../ILeanSafeAutonomyCBF/Foundations/Comparison.lean#L25)和[逐层递推](../ILeanSafeAutonomyCBF/HOCBF/Chain.lean#L46)证明[带增益符号条件的沿解版本](TheoremIndex.md#hobf-010)。
- [x] 核查定理 3.1 的交集内版本。[反例三十四](../Tests/Counterexamples/HOBF.lean#L219)否定单凭式 (3.5) 推出交集不变。证明[切触充要判据](../ILeanSafeAutonomyCBF/HOCBF/HOBF.lean#L170)、[严格充分条件](TheoremIndex.md#hobf-014)和[邻域充分条件](TheoremIndex.md#hobf-015)。本项验收的是条件分析与反例。
- [x] 定义 3.3、定理 3.2（印刷第 21–22 页，PDF 第 38–39 页）。核对[时变相对阶](../ILeanSafeAutonomyCBF/Dynamics/TimeVaryingRelativeDegree.lean#L42)、[全导数递推](../ILeanSafeAutonomyCBF/HOCBF/Basic.lean#L50)、[印刷式定义](../ILeanSafeAutonomyCBF/HOCBF/Book.lean#L46)和式 (3.7) 的两种输入集。验证[一阶特例](TheoremIndex.md#hocbf-011)、[二阶混合项](TheoremIndex.md#hocbf-012)与[反例三十七](../Tests/Counterexamples/HOCBF.lean#L391)，证明[一般阶沿解版](TheoremIndex.md#hocbf-030)与[自治版](TheoremIndex.md#hocbf-034)。
- [x] 例 2.1、例 3.1、例 3.2 与第 3.3 节 ACC（PDF 第 26、36、39–40 页）。证明[距离约束的相对阶](../Examples/AdaptiveCruiseControl.lean#L101)，核对[式 (3.10)](../Examples/AdaptiveCruiseControl.lean#L241)和[原书初值](../Tests/ACC.lean#L43)。给出[线性](../Examples/ACCFeasibility.lean#L81)与[二次](../Examples/ACCFeasibility.lean#L105)有界输入联合可行性充要条件，验证[反例三十九](../Tests/Counterexamples/ACC.lean#L62)、[反例四十](../Tests/Counterexamples/ACC.lean#L89)及[沿解安全性](../Examples/ACCSafety.lean#L87)。
- [x] 定义 3.4–3.5、定理 3.3（印刷第 24–28 页，PDF 第 41–45 页）。[分通道相对阶](../ILeanSafeAutonomyCBF/Dynamics/ChannelDegree.lean#L45)、[增广系统](../ILeanSafeAutonomyCBF/Dynamics/Augmentation.lean#L55)、[辅助输入界](../ILeanSafeAutonomyCBF/HOCBF/AuxiliaryBounds.lean#L50)和[iHOCBF](../ILeanSafeAutonomyCBF/HOCBF/Integral.lean#L66)已形式化。证明[条件版安全投影](../ILeanSafeAutonomyCBF/HOCBF/IntegralSafety.lean#L78)及[覆盖全体原解的充分条件](TheoremIndex.md#ihocbf-014)，核对[例 3.3、3.4](../Examples/UnicycleIntegral.lean#L120)和注 3.4。
- [x] 第 3.5 节（印刷第 28–29 页，PDF 第 45–46 页）。组合 [HOCBF-QP 与 iHOCBF-QP](../ILeanSafeAutonomyCBF/Synthesis/HOCBFQP.lean)，验明[凸性和取优条件](../ILeanSafeAutonomyCBF/Synthesis/HOCBFQPGeometry.lean)与[保持期间安全判据](../ILeanSafeAutonomyCBF/Synthesis/HeldSafety.lean)，用 [ACC](../Examples/ACCHeldQP.lean)和[机器人](../Examples/RobotQP.lean)检验。

**定义 3.1 的验证范围**　[时变输出](../Tests/TotalDerivative.lean#L30)检验全导数与区间端点。[双积分器沿解公式](../Examples/DoubleIntegrator.lean#L76)和[具体轨迹](../Tests/RelativeDegree.lean#L75)检验实际的迭代导数。[反例三十一至三十三](Assumptions.md#no-finite-degree)区分有限阶的存在性、单点与区域条件、输入系数与受限输入的作用。以上结果可在 [`v0.3.0` 标签](LibraryUsage.md#public-dependency)中复现。

**定义 3.1 阶段复验 · 2026-12-16**　以 `v0.2.0` 为比较基线，`lake build` 与 `lake test` 均通过。公理审查覆盖 92 个模块、1,609 个声明（含自动生成项）。主库含总入口 48 个模块、示例 4 个、测试 40 个全部通过内核重放。170 条公开定理与引理通过总入口、索引和历史核对。独立下游工程通过水箱示例构建及重放，并编译通过[二阶导数调用示例](LibraryUsage.md#relative-degree)。

**定义 3.2 与定理 3.1 的验证范围**　[式 (3.5) 与补充条件](Assumptions.md#hobf)分开记录。[移动半直线](../Tests/HOBF.lean#L114)与[移动区间](../Tests/HOBF.lean#L164)分别检验允许切触和要求严格进入的情形。[注 3.1](../Tests/PublicAPI.lean#L75)、[反例三十五](../Tests/HOBFChain.lean#L65)检查中间层初值。[反例三十六](../Tests/HOBFChain.lean#L116)检查负值延拓。以上定理针对给定向量场及已有解。

**定义 3.2 阶段复验 · 2026-12-16**　以 `v0.2.0` 为比较基线。主库构建、测试与公理审查通过，共 100 个模块、1,770 个声明（含自动生成项），192 条公开定理与引理通过索引、总入口与历史核对。含入口的主库 52 个模块、示例 4 个和测试 44 个均通过内核重放。独立下游水箱示例通过构建与重放，[HOBF 调用示例](LibraryUsage.md#hobf)通过本地与下游编译。

**定义 3.3 与定理 3.2 的验证范围**　[展开与修正条件](Assumptions.md#hocbf)区分了三个问题。[单点例](../Tests/HOCBFExpansion.lean#L103)验证同一输入在印刷式下取零，在递推式下取 $-4$。[反例三十七](Assumptions.md#hocbf-exit)验证一条越界解全程满足印刷式。[反例五十](Assumptions.md#all-solutions-50)检验覆盖所有合格起点解的加强读法。[反例三十八](../Tests/Counterexamples/Unattained.lean#L174)检验上确界为零却没有允许输入的情形。[一阶自治证书](TheoremIndex.md#hocbf-025)回到定义 2.3。[双积分器的沿解结论](../Tests/HOCBFDoubleIntegrator.lean#L184)覆盖式 (3.8)–(3.9)。

**双积分器验收例（已完成）**　取 $\dot q=v,\ \dot v=u,\ b=q$，增益 $k_1,k_2>0$，输入集为实数轴。要求 $q(a)\ge0$ 和 $v(a)+k_1q(a)\ge0$。反馈 $u=-(k_1+k_2)v-k_1k_2q$ 使末级不等式处处取等号。[递推证明](../Tests/HOCBFDoubleIntegrator.lean#L169)和[自治展开证明](../Tests/HOCBFDoubleIntegrator.lean#L175)都得到交集前向不变。这里 $L_gb=0$，无法直接使用一阶边界正则性。若限制输入范围，须另查反馈可行性。

**定义 3.3 阶段复验 · 2026-12-16**　以 `v0.2.0` 为稳定基线。主库构建、全部测试及公理审查通过，共 110 个模块、2,089 个声明（含自动生成项）。235 条公开定理与引理通过索引、总入口及历史核查。含入口的主库 57 个模块、示例 4 个和测试 49 个全部通过内核重放。独立下游工程的水箱示例构建与重放通过，[HOCBF 调用示例](LibraryUsage.md#hocbf)在本地和下游均编译通过。

**ACC 验证范围**　从[例 2.1 的动力学](../Examples/AdaptiveCruiseControl.lean#L59)出发，验证[例 3.1 的一阶输入消失](../Examples/AdaptiveCruiseControl.lean#L90)及例 3.2 的二次递推。第 3.3 节的线性与二次权重分别取 1 和 0.02。[比较引理](TheoremIndex.md#fnd-017)与[一般阶沿解定理](TheoremIndex.md#hocbf-037)支持二次增益。[显式轨迹](../Tests/ACCTrajectory.lean#L117)给出了原书初值下同时满足两种约束的连续反馈。另核对[平方代价](../Examples/ACCTracking.lean#L111)与[速度极限上界](../Examples/ACCTracking.lean#L120)。第 3.5 节的[补充算例](../Examples/ACCHeldQP.lean#L136)另证首个 0.1 秒保持段的安全性，未复现[图 3.1](Chapter3Coverage.md#fig-3-1)的完整数值曲线。

**ACC 阶段复验 · 2026-12-16**　以 `v0.2.0` 为稳定基线，在已合并的 `5295440` 上增量验证。主库构建、全部测试和公理审查通过，覆盖 122 个模块、2,303 个声明（含自动生成项）。245 条公开定理与引理通过索引、总入口与历史核查。主库含入口 60 个模块、示例 8 个和测试 54 个全部通过内核重放。独立下游水箱工程通过构建及重放，[ACC 相关主库调用示例](LibraryUsage.md#acc)在本地和下游均通过严格编译。

**第 3.4 节的验证范围**　[独轮车通道阶数](../Examples/UnicycleDegree.lean#L144)为 $(3,2)$ 需要两个方向在指定区域均不退化。式 (3.14) 和 (3.20) 缺少同一项，[反例四十一](../Tests/Counterexamples/Unicycle.lean#L57)给出相反符号。[独轮车沿解证明](../Examples/UnicycleSafety.lean#L134)使用完整递推，验证距离与驱动力界。另用[混合阶次系统](../Tests/IntegralBarrier.lean#L57)给出全局证书，验证[高阶辅助初值](../Tests/Counterexamples/AuxiliaryBounds.lean#L251)和[原解覆盖](../Tests/Counterexamples/IntegralProjection.lean#L59)的限制。详见[公式及反例](Assumptions.md#ihocbf)。

**第 3.4 节阶段复验 · 2026-12-17**　以 `v0.2.0` 为稳定基线，从 `3a93199` 增量开发。公理审查覆盖 140 个模块、2,858 项声明（含自动生成项）。276 条公开定理与引理通过索引、总入口和编号历史核查。分别以稳定标签与开发起点为历史基线，两次全库测试均通过。主库含入口 65 个模块、示例 15 个、测试 60 个全部通过 Lean 内核重放。独立下游水箱工程通过构建和内核重放，[iHOCBF 调用示例](LibraryUsage.md#ihocbf)在本地及下游通过严格编译。

<a id="section-35"></a>

**第 3.5 节的十二项核验 · 2026-12-17**　以下各项是路线 8 的最后一项任务的细分。原书与项目补充条件、参数取舍和反例推导见[数学假设](Assumptions.md#hocbf-qp)。

| 序号 | 检查内容 | 证据和结论 |
| ---: | --- | --- |
| 1 | 原书数据与物理目标 | [机器人参数](../Examples/Robot.lean)及[有限时域代价](../Examples/RobotCost.lean#L28)。说明角速度下界冲突、图示圆心和可选初始力。 |
| 2 | 相对阶退化 | [静止起点](../Examples/Robot.lean#L68)仅转向通道退化。[另一边界点](../Tests/Robot.lean#L39)上两个整行都退化。 |
| 3 | HOCBF-QP | [普通逐点问题](TheoremIndex.md#hqp-005)组合实际末级行、额外硬行和可松弛行。 |
| 4 | iHOCBF-QP | [增广逐点问题](TheoremIndex.md#hqp-008)包括所有双侧辅助行。[反例四十六](../Tests/Counterexamples/HOCBFQP.lean#L23)说明遗漏上界会放行错误决策。 |
| 5 | QP 表示及最优性 | [通用接口测试](../Tests/HOCBFQP.lean)与[机器人紧性和严格凸性](../Examples/RobotAttainment.lean)检验最优解的存在和唯一性。 |
| 6 | 目标一致性 | [精确积分](../Examples/RobotCost.lean#L65)与[反例四十五](../Tests/Counterexamples/RobotObjective.lean#L62)比较三种输入代价，另证[终端罚项改变轨迹优劣](../Tests/Counterexamples/RobotObjective.lean#L191)。[反例五十五](Chapter3Coverage.md#ce-55)检验首点取优后的整段硬约束。 |
| 7 | 保持与投影 | [增广保持的原系统方程](TheoremIndex.md#hsd-008)使用实时辅助状态。力变化率恒定时，实际力为斜坡。 |
| 8 | 采样最优性的局限 | [反例四十四](../Tests/Counterexamples/HeldHOCBF.lean#L126)验证每个采样点均安全且取优，但首段中点越界。[反例五十四](../Tests/Counterexamples/HeldComparison.lean#L96)以同一初态、输入盒和反馈补足连续安全对照。 |
| 9 | 采样间安全 | [主行裕度](TheoremIndex.md#hsd-007)、[辅助行裕度](TheoremIndex.md#hsd-010)和[切换正例](../Tests/HeldSafety.lean#L159)。[P3-01](Chapter3Remediation.md#p3-01-evidence) 分别验证两条定理的直接返回值、逐段输入条件及[独立下游调用](LibraryUsage.md#margin-demo)。 |
| 10 | ACC 回归 | [两种增益的首个最优决策](../Examples/ACCHeldQP.lean#L129)相同，[全段安全](../Examples/ACCHeldQP.lean#L136)另证。 |
| 11 | 机器人比较 | [切向运动](../Examples/RobotQP.lean#L136)、[零转向条件](../Examples/RobotSteering.lean#L51)、[非零最优转向](../Tests/Robot.lean#L113)、[跨段对称性与不可达性](Chapter3Coverage.md#robot-symmetry)、[首段避障](../Examples/RobotHold.lean#L114)及[物理界](../Examples/RobotLimits.lean)。 |
| 12 | 工程验收 | [入库索引](TheoremIndex.md#hqp-001)、[声明历史](TheoremHistory.tsv)、[下游调用](LibraryUsage.md#hocbf-qp)及全库验证。 |

**第 3.5 节阶段复验**　以 `v0.2.0` 为稳定基线，从 `9400523` 增量开发。分别以这两个提交为历史基线，全库测试通过。公理审查覆盖 158 个模块、3,343 项声明（含自动生成项）。309 条公开定理与引理通过索引、总入口和编号历史核查。主库含入口 68 个模块、示例 23 个、测试 67 个全部通过 Lean 内核重放。独立下游水箱工程构建及重放通过，高阶 QP 调用示例在本地和下游通过严格编译。

**验收边界**　完成路线 8 的七项形式化任务。第 3.5 节验证了给定条件下的数学结论和解析轨迹。未证明原书仿真的全程到达、任意初值下的可行性或闭环全局最优性。章节复审与版本发布另计。

**第 3 章审查**　[初审报告](第3章_HOCBF理论库只读审查报告_763f844.pdf)的 16 项整改已验收。[最终复审报告](第3章_最终复审与版本发布条件核查_a4645ac.pdf)以 `a4645ac` 为基线，[五项说明修订](Chapter3Remediation.md#final-review)已随 [`v0.3.0`](Release.md#v0-3-0) 发布。见[逐式覆盖表](Chapter3Coverage.md)、[三条定理的适用范围](Chapter3Coverage.md#theorems)和[图示与数值复现边界](Chapter3Coverage.md#figures)。整改不追加路线复选框。

**定义 3.5 的补充验收 · P1-02**　[指定直达通道](Chapter3Coverage.md#direct-channels)登记 IHOCBF-015 至 IHOCBF-021。保留通用版，另证[标准嵌入](../Examples/DirectChannels.lean#L194)满足加强版。[反例 47](Assumptions.md#dropped-direct-channel)覆盖[丢列](../Tests/Counterexamples/DirectChannels.lean#L55)、[一维决策的严格性](../Tests/DirectChannels.lean#L18)和[直达域限制](../Tests/DirectChannels.lean#L98)。

**式 (3.16) 与 (3.19) 的补充验收 · P1-03**　[二阶直达系数](Chapter3Coverage.md#direct-coefficient)登记 IHOCBF-022 至 IHOCBF-030。对标量辅助状态证明混合项恒等式及独立余项判据。核实[常系数情形](../Tests/DirectCoefficient.lean#L67)与[反例 48](../Tests/Counterexamples/DirectCoefficient.lean#L75)，分别检验同一决策和[该状态的两个上确界](../Tests/Counterexamples/DirectCoefficient.lean#L110)。一般阶沿用实际递推。[三项 P1](Chapter3Remediation.md#p1) 已验收。

**定理 3.1–3.3 的补充验收 · P2-01**　[解存在与延拓](Chapter3Coverage.md#continuation)登记 DYN-013 至 DYN-018、INV-023 至 INV-028、IHOCBF-031 至 IHOCBF-032。对给定安全初值证明条件式全局存在，对给定有限段证明实际终点的延拓判据。[反例 49](Assumptions.md#finite-escape-49)验证有限时间逃逸和精确时长界。[正例](../Examples/CompleteChain.lean#L33)与[回归测试](../Tests/Continuation.lean)验证完备性与同一初值下的安全延拓。见[验收记录](Chapter3Remediation.md#p2-01-evidence)。

**式 (3.7) 与定理 3.2 的补充验收 · P2-02**　[全称条件](Chapter3Coverage.md#book-inputs-from)登记 HOCBF-038、HOCBF-039。[原系统](../Tests/Counterexamples/HOCBFOriginalScope.lean#L46)未满足加强前提。[新系统](../Tests/Counterexamples/HOCBFAllSolutions.lean#L242)只改漂移项，保持原安全交集和反馈，全状态通过印刷式，仍有从严格正初值出发的解越界。见[调用示例](LibraryUsage.md#book-inputs-from)和[验收记录](Chapter3Remediation.md#p2-02-evidence)。

**式 (3.15)、(3.17)–(3.19) 和定理 3.3 的补充验收 · P2-03**　[辅助状态有界性](Chapter3Coverage.md#auxiliary-boundedness)登记 DYN-019 至 DYN-022、IHOCBF-033 至 IHOCBF-041。验证[二阶初值正例](../Tests/AuxiliaryInitial.lean#L104)和[反例 51](Assumptions.md#unbounded-51)。分别给出[有界次水平集与闭盒连续重构](Assumptions.md#auxiliary-boundedness)的充分条件，并在[原增广解](../Tests/AuxiliaryBoundedness.lean#L142)上验证物理坐标和完整辅助状态的两条推论。见[验收记录](Chapter3Remediation.md#p2-03-evidence)。

**式 (3.3)–(3.4)、定理 3.2–3.3 与第 3.5 节的补充验收 · P2-04**　[正阶输出与执行投影](Chapter3Coverage.md#covered-projection)登记 HOCBF-040 至 HOCBF-043、SD-025 至 SD-028 和 HSD-012 至 HSD-014。证明[正阶交集的输出推论](../ILeanSafeAutonomyCBF/HOCBF/OutputSafety.lean#L39)、[时间覆盖的两个等价刻画](../ILeanSafeAutonomyCBF/SampledData/Coverage.lean#L39)及[带覆盖的增广投影](../ILeanSafeAutonomyCBF/Synthesis/HeldProjection.lean#L53)。核查[零阶反例 52](Assumptions.md#zero-order-52)、[有限时间累积反例 53](Assumptions.md#accumulation-53)及[切换点正例](../Tests/HeldProjection.lean#L45)。见[验收记录](Chapter3Remediation.md#p2-04-evidence)。

**第 3.5 节采样执行的补充验收 · P2-05**　[标量区间投影与连续更新对照](Chapter3Coverage.md#held-comparison-54)登记 OPT-014、OPT-015。保留反例 44，证明其[原初态不可安全制动](../Tests/Counterexamples/HeldBraking.lean#L60)。[反例 54](Assumptions.md#held-comparison-54)比较同一新初态下连续求值与零阶保持的结果，分别验证[连续闭环唯一性](../Tests/Counterexamples/HeldComparisonLaw.lean#L56)、[逐次决策最优性](../Tests/Counterexamples/HeldComparison.lean#L78)与[精确越界区间](../Tests/Counterexamples/HeldComparisonSampled.lean#L126)。见[验收记录](Chapter3Remediation.md#p2-05-evidence)。

**第 3.5 节机器人段代价的补充验收 · P2-06**　[反例 55](Assumptions.md#robot-effort-55)沿用反例 45 的初始推力 $1$ N 和中性软行。对同一段能量，初始 QP 唯一取 $\nu=-2$，要求整段直行保持满足全部硬约束时[唯一取 $\nu=-420/241$](../Tests/Counterexamples/RobotEffortFeasibility.lean#L96)。见[原书覆盖表](Chapter3Coverage.md#robot-effort-55)与[验收记录](Chapter3Remediation.md#p2-06-evidence)。

**第 3.5 节机器人转向的补充验收 · P2-07**　[对称性保持与目标不可达](Assumptions.md#robot-symmetry)将图 3.2–3.3 的相关判断限定到给定的目标、软行、初态及执行条件。核实[两套模型的采样保持](../Examples/RobotSampled.lean#L106)、[连续安全时的几何界](../Examples/RobotReachability.lean#L50)和[转向请求下的首段正例](../Tests/RobotTurn.lean#L106)。[三项联合验收](Chapter3Remediation.md#p2-sampling-checkpoint)不改变原书路线计数。

**例 2.1 与第 3.3 节 ACC 的补充验收 · P2-08**　[正速度域](Chapter3Coverage.md#acc-speed)对应例 2.1 的 $v>0$。已验证[连续反馈的指数下界](../Tests/ACCSpeed.lean#L51)和[速度、车距、输入界的联合可行性](../Examples/ACCSpeedFeasibility.lean#L62)。[反例 56](Assumptions.md#acc-speed-56)在原书初态下保持车距并于有限时间停车。见[八步验收记录](Chapter3Remediation.md#p2-08-evidence)。

**第 3.4–3.5 节定理调用补充验收 · P2-09**　对照式 (3.19)、定理 3.3 及采样执行，分别用[库内实例与独立下游实例](Chapter3Coverage.md#integral-witnesses)直接调用紧域取值、全体原解提升与保持段投影三条定理。验证[指定点的最大决策](../Tests/CompactIntegral.lean#L45)、[安全初值解的存在与提升](../Tests/CompactIntegral.lean#L94)和[切换点左右导数](../Tests/HeldEquations.lean#L61)。见[验收记录](Chapter3Remediation.md#p2-09-evidence)。

**第 3.1 节注 3.1 与定理 3.1 · P2-10**　[注 3.1 的逐级选择](Chapter3Coverage.md#note-3-1)只处理指定初始点。[反例 57](Chapter3Coverage.md#ce-57)说明增益不一定能统一选取。另给定同一组增益的 HOBF 证书和已有解，若所有 $i<m$ 的递推层在起点严格正，就能得到[逐层指数下界与严格交集保持](LibraryUsage.md#strict-initial)。这两个结论的假设分别列于[整改记录](Chapter3Remediation.md#p2-10-evidence)。

**第 3.4 节定义 3.4–3.5 · P3-02**　[空族和非空族](Assumptions.md#channel-family)区分通道全称条件、区域非空与极值存在性。[定义 3.5 的最大阶见证](TheoremIndex.md#ihocbf-042)来自原方向族中的直达通道。固定扩展证书的适用范围见[下游对照](LibraryUsage.md#channel-family-demo)。

**第 3 章例、注记与图示 · P3-03**　查阅[跨章引用](Chapter3Coverage.md#source-context)、[注 3.3 的等价范围](Assumptions.md#ecbf-scope)和[三幅图的参数与证据](Chapter3Coverage.md#figures)。[双积分器测试](../Tests/LinearGainOrder.lean#L32)说明交换斜率保留末行却可能改变初始交集。

## 第 4–7 章 · 可行性、学习与不确定性

<a id="step-9"></a>

### 9 · 可行性保证 · 第 4 章

架构阶段 4 · PDF 第 47–68 页 · 复用 7、8

- [x] 定理 4.1 [`exists_nonneg_penalty_of_extrema`](../ILeanSafeAutonomyCBF/Feasibility/Zero.lean#L65) 与推论 4.1 [`exists_nonneg_penalty_of_zero_input`](../ILeanSafeAutonomyCBF/Feasibility/Zero.lean#L77) 的非负罚权存在性。证明输入盒判据 [`feasible_euclidean_iff`](../ILeanSafeAutonomyCBF/Constraints/BoxSupport.lean#L90) 和严格正权充分条件 [`exists_positive_penalty`](../ILeanSafeAutonomyCBF/Feasibility/Positive.lean#L75)，验证[反例 58、59](../Tests/Counterexamples/Penalty.lean)及 [ACC 初值](../Tests/ACCPenalty.lean)。见[第 4.1 节逐项核查](Chapter4Coverage.md#penalty)。
- [x] 定义 4.1–4.3 的[采样后继](../ILeanSafeAutonomyCBF/Feasibility/Recursive.lean#L23)、[共同输入](../ILeanSafeAutonomyCBF/Constraints/ConflictFree.lean#L27)和[候选函数](../ILeanSafeAutonomyCBF/Feasibility/Barrier.lean#L43)。证明引理 4.1 的双向版本 [`safeInputs_nonempty_iff_slab`](../ILeanSafeAutonomyCBF/Feasibility/Invariant.lean#L32)、定理 4.2 的[沿解保持](../ILeanSafeAutonomyCBF/Feasibility/Invariant.lean#L67)和定理 4.3 的[固定顶点构造](../ILeanSafeAutonomyCBF/Feasibility/Candidate.lean#L126)。核对例 4.3、式 (4.2)–(4.21) 及[反例 60–63](Assumptions.md#units-60)，见[第 4.2 节引言和第 4.2.1 节逐项核查](Chapter4Coverage.md#first-order)。
- [x] 完成第 4.3 节的巡航控制案例。核对[式 (4.36) 的两种输入矩阵](../Examples/ACCMatrix.lean#L31)、[物理 QP 的最优性](../Examples/ACCInterval.lean#L74)、[式 (4.37)](../Examples/ACCGains.lean#L35) 与[式 (4.38)](../Examples/ACCStopping.lean#L28)。验证[首个保持段](../Tests/ACCFirstHold.lean#L41)、[递归可行条件](../Examples/ACCHoldExistence.lean#L74)及[反例 67–68](Assumptions.md#acc-matrix-67)。见[图表和证明范围](Chapter4Coverage.md#acc-case)。

**第 4.2.2 节一般理论已完成。** [式 (4.22)–(4.27) 与注 4.1](Chapter4Coverage.md#high-order)覆盖高阶末行、相对阶判据、定理 4.4 的[沿解保持](TheoremIndex.md#feas-035)、定理 4.5 的[固定顶点构造](TheoremIndex.md#feas-040)、[保持段后继](TheoremIndex.md#feas-051)及[多行联合可行](TheoremIndex.md#feas-046)。已验证[反例 64](Assumptions.md#high-degree-64)和[反例 65](Assumptions.md#high-candidate-65)。

**例 4.4 已完成。** [式 (4.28)–(4.35)](Chapter4Coverage.md#acc-example44)区分精确裕度、保守下界、归一化残差和速度条件。已证明[联合可行判据](TheoremIndex.md#feas-056)及[局部安全制动解存在性](../Examples/ACCComparison.lean#L192)，并用[反例 66 与两条正例](Assumptions.md#case-66)检验充分性、必要性和控制器量词。

**第 4 章路线完成 3/3 项。** 本轮覆盖至式 (4.38) 及第 52 页讨论。图 4.5–4.8 的检验区分最优采样执行、条件性推论与自选状态，未复现原书数值轨迹。[第 4 章初审整改](Chapter4Remediation.md)独立计数 15/15。[最终复审报告](第4章_最终复审与版本发布条件核查_6f3184f.pdf)以 `6f3184f` 为基线，[复审修订](Chapter4Remediation.md#final-review)已随 [v0.4.0](Release.md#v0-4-0) 发布。[P1-01](Chapter4Coverage.md#classical-candidate) 已补充定义 4.3 的经典导数条件并验证[反例 69](Assumptions.md#candidate-kink-69)。 [P1-02](Chapter4Coverage.md#realized-input) 已验证共同输入和整段可行解之间的区别及[反例 70](Assumptions.md#candidate-escape-70)。 [P1-03](Chapter4Coverage.md#optimal-holds) 已从表中初态证明五组增益的逐次最优执行存在、递归可行及采样间安全，并用[反例 71](Assumptions.md#hold-conservative-71)检验保守检查的必要性。[三项 P1 已联合验收](Chapter4Remediation.md#p1)。

**[P2-01](Chapter4Remediation.md#p2-01) 已联合验收。** [定义 4.3 的域条件](Chapter4Coverage.md#candidate-domain)补充空域检验、非空域上的表示替换、式 (4.16) 的行相等判据和定理 4.3 的证书转移。验证[反例 65 的限制版本](Assumptions.md#restricted-65)及[反例 72](Assumptions.md#candidate-extension-72)。本次沿用路线第 9 项，未新增全书路线条目。

**[P2-02](Chapter4Remediation.md#p2-02) 已联合验收。** 复核原书第 43–44 页式 (4.18)–(4.21)。[FEAS-082–090](Chapter4Coverage.md#lower-bound) 给出一阶与自治高阶末行的光滑下界判据、沿实际解的保持定理和适用限制。[反例 63](Assumptions.md#symmetric-63)跨越变号点时可行性保持，[反例 73](Assumptions.md#lower-initial-73)检验保守下界的初值条件。

**[P2-03](Chapter4Remediation.md#p2-03) 已联合验收。** 第 34 页定义 4.1 补充[指定保持段证书](Chapter4Coverage.md#certified-hold)及其与原端点证书的关系。DYN-023–024 证明常输入时间平移与唯一性，FEAS-091–097 验证沿段、终点和证书转移条件，SD-030–032 将其用于实际零阶保持。[反例 74](Assumptions.md#rotation-hold-74)检验同端点不同控制、同控制不同时长及反复采样。

**[P2-04](Chapter4Remediation.md#p2-04) 已联合验收。** 第 45–46 页式 (4.25)–(4.26) 与定理 4.4–4.5，以及定理 4.3 的对应结论，已按[行值比较与左极限](Chapter4Coverage.md#hold-endpoint)分别验证。CBF-012–013 给出半开区间比较，FEAS-098–104 恢复一阶与高阶合法见证，SD-033–034 接入实际采样执行。[反例 75](Assumptions.md#endpoint-switch-75)区分终点可行、切换后的新输入和下一段保持。

**[P2-05](Chapter4Remediation.md#p2-05) 已联合验收。** [式 (4.27) 直接分支](Chapter4Coverage.md#direct-residual)新增 FEAS-105–114。用[正例](../Tests/DirectTrajectory.lean#L161)验证可行区间严格缩小时的整段轨迹，用[反例 76](Assumptions.md#direct-residual-76)排除由原行和辅助行共同可行反推直接分支可行。初审的[前五项 P2](Chapter4Remediation.md#p2-first)已完成，不增加原书路线的计数。

**[P2-06](Chapter4Remediation.md#p2-06) 已联合验收。** [例 4.4 的受限证书](Chapter4Coverage.md#acc-certificate)新增 CBF-014–019。[反例 77](Assumptions.md#acc-boundary-77)检验辅助行的边界上界，[反例 78](Assumptions.md#acc-degree-78)检验精确裕度的相对阶与输入匹配。[正例](../Tests/ACCRestricted.lean#L46)在三项初值同时取零时验证同一制动力及局部安全解。

**[P2-07](Chapter4Remediation.md#p2-07) 已联合验收。** [式 (4.37) 与目标触达](Chapter4Coverage.md#optimal-target)新增 SD-035–040。先对有限个最优保持段建立定量误差下界，再接入 P1-03 的实际执行。[反例 79](Assumptions.md#optimal-target-79)说明严格满足速度上限条件仍不足以保证最优采样控制精确达到目标。另见[临界值与容差检验](../Tests/ACCOptimalTarget.lean#L75)。

**[P2-08](Chapter4Remediation.md#p2-08) 已联合验收。** [式 (4.38) 的保持段](Chapter4Coverage.md#stopping-hold)新增 SD-041–044。[反例 80](Assumptions.md#stopping-hold-80)在表 4.1 参数、自选初态和单独制动行下，验证真实最优保持后下一步无解。另验保留高阶行时起点的差别、缩短时长和阻力补偿。

**[P2-09](Chapter4Remediation.md#p2-09) 已联合验收。** [积分代价与逐点最优](Chapter4Coverage.md#acc-cost)新增 OCP-026–034，区分固定状态平移、轨迹上的平移积分与纯加速度平方积分。[反例 81](Assumptions.md#acc-cost-81)验证同一初态及 0.1 秒时域上的严格代价差。[P2-06 至 P2-09 联合验收](Chapter4Remediation.md#p2-final)覆盖反例 77–81。

**[P3-01](Chapter4Remediation.md#p3-01) 已联合验收。** [定义 4.1 的有限时域解释](Chapter4Coverage.md#finite-horizon)新增 FEAS-115–119。保留原两秒算例，另用四秒时域验证 $t=2$ 必须重算时 QP 无解。原书路线和编号反例数量不变。

**[P3-02](Chapter4Remediation.md#p3-02) 已联合验收。** 原书印刷第 35、46、48–51 页（PDF 第 51、62、64–67 页）。[力界换算](../Examples/ACCUnits.lean#L50)连接式 (4.3)、(4.28) 与式 (4.36) 的物理输入块。[表 4.1 及图 4.5、4.6、4.8](Chapter4Coverage.md#acc-units)分别记录精确值和图面估读。[误判反例](Assumptions.md#acc-unit-checks)检验归一化与阻力项。

**[P3-03](Chapter4Remediation.md#p3-03) 已联合验收。** [持续检查](TheoremAdmission.md#evidence-checks)覆盖文档链接、声明位置、来源回链和实际导入关系。第 4 章初审 15 项整改已完成，原书路线维持 9/15。

<a id="step-9a"></a>

### 9a · 学习与可行域认证 · 第 5 章

架构阶段 4 · PDF 第 69–88 页 · 复用 8、9 的联合可行性结论

- [x] §5.1。[SP1 在线执行](../ILeanSafeAutonomyCBF/Learning/Online.lean#L124)、[首次激活评分](../ILeanSafeAutonomyCBF/Learning/Activation.lean#L37)、[SP2 与方向 LP](../ILeanSafeAutonomyCBF/Learning/GuidedStep.lean#L39)、[算法 1 的双分支复核](../ILeanSafeAutonomyCBF/Learning/ParameterSearch.lean#L76)及 [`Online.run_safe`](../ILeanSafeAutonomyCBF/Learning/Replay.lean#L91)。[逐式核查](Chapter5Coverage.md)登记 LEARN-001–041、[反例 82–87](Assumptions.md#fit-82)及[独立下游](../integration/Downstream/IntegralDemo/ParameterSearch.lean#L75)。保持结论要求沿解正则性及逐段裕度，未证明训练准确率或全局寻优。
- [x] §5.2.1–5.2.3。[定义 5.1 与单步、多步标签](Chapter5Coverage.md#state-labels)、[定义 5.2](Chapter5Coverage.md#def52)、[式 (5.20)](Chapter5Coverage.md#score52)、[式 (5.21)](Chapter5Coverage.md#row52)和[定理 5.1 条件版](Chapter5Coverage.md#theorem51)。LEARN-042–069、[反例 88–91](Assumptions.md#initial-88)及[下游正例](../integration/Downstream/IntegralDemo/CertifiedRegion.lean#L65)。仅检查初始分数的高阶版本在固定时长重启解释下由反例 90 否定。已证版本区分给定初态与全部可行初态。
- [x] 式 (5.22) 与 §5.2.4–5.2.5。[共同输入与最优代价](Chapter5Coverage.md#augmented)、[图 5.5 与停止条件](Chapter5Coverage.md#training)、[实际 QP 回放](Chapter5Coverage.md#feedback-replay)、[有限覆盖](Chapter5Coverage.md#generalization)及[同类障碍迁移](Chapter5Coverage.md#translation)。LEARN-070–105、[反例 92–96](Assumptions.md#augmented-92)及[下游调用](../integration/Downstream/IntegralDemo/AugmentedQP.lean#L30)。学习器与抽样要求单列，无条件单调改进和全域泛化均未成立。
- [x] §5.2.6。[双圆盘与非规则性](Chapter5Coverage.md#composite)、[60 步边界](Chapter5Coverage.md#sixty)、[局部陷阱与安全绕行](Chapter5Coverage.md#trap)、[学习约束的保守性](Chapter5Coverage.md#learned-robot)和[图 5.6–5.8、表 5.3](Chapter5Coverage.md#table53)。[LEARN-106–116](TheoremIndex.md#learn-106)、[反例 97–101](Assumptions.md#horizon-97)及[下游调用](../integration/Downstream/IntegralDemo/Horizon.lean)。已验证具体最优保持轨迹和补充条件，未复现原书训练。

[第 5 章只读审查与整改](Chapter5Remediation.md)独立于上列四项计数。P1-01 核验[同一初态与多个最优选解](Chapter5Coverage.md#replay-choice)，对应 LEARN-117–130、[反例 102](Assumptions.md#choice-102)及[下游调用](../integration/Downstream/IntegralDemo/ReplayChoice.lean#L46)。 P1-02 核验[规则障碍的单步判定](Chapter5Coverage.md#regular-depth)，对应 LEARN-131–138、[反例 103](Assumptions.md#depth-103)及[下游两种可靠情形](LibraryUsage.md#regular-depth)。P1-03 核验[按调用与按样本的失败率](Chapter5Coverage.md#stopping-rate)，对应 LEARN-139–154、[反例 104](Assumptions.md#rate-104)及[独立下游](LibraryUsage.md#stopping-rate)。P1-04 核验[式 (5.22) 的增广最优保持](Chapter5Coverage.md#augmented-hold)，对应 LEARN-155–163、[反例 105](Assumptions.md#hold-105)及[独立下游](LibraryUsage.md#augmented-hold)。[P1 联合验收](Chapter5Remediation.md#joint-p1)已完成。P2-01 核验[网格跳跃与连续首触导数](Chapter5Coverage.md#score-derivative)，对应 LEARN-164–175、[反例 106](Assumptions.md#score-106)及[下游实测与代理目标](LibraryUsage.md#score-derivative)。P2-02 核验[算法 1 的停止与回退](Chapter5Coverage.md#search-priority)，对应 LEARN-176–199、[反例 107](Assumptions.md#priority-107)及[独立下游](LibraryUsage.md#search-priority)。P2-03 核验[式 (5.4)、(5.21) 的逐层正则性](Chapter5Coverage.md#power-regularity)，对应 LEARN-200–216、[反例 108](Assumptions.md#power-108)及[实际导数调用](LibraryUsage.md#power-regularity)。[前三项 P2 联合验收](Chapter5Remediation.md#joint-p2-01-03)后，P2-04 核验[全局解存在性与二阶重启](Chapter5Coverage.md#global-restarts)，对应 DYN-025–026、FEAS-120–121、LEARN-217–219、[反例 109](Assumptions.md#escape-109)及[下游直接调用](LibraryUsage.md#global-restarts)。P2-05 核验[式 (5.20) 的连续精确分类与式 (5.21) 的正则性要求](Chapter5Coverage.md#continuous-labels)，对应 LEARN-220–231、[反例 110](Assumptions.md#half-open-110)及[下游特征比较](LibraryUsage.md#continuous-labels)。P2-06 核验[式 (5.1) 与定义 5.2 的共同输入和固定时域重启](Chapter5Coverage.md#joint-restarts)，对应 OCP-035–037、FEAS-122–131、[反例 111](Assumptions.md#joint-111)及[双圆盘与二阶下游](LibraryUsage.md#joint-restarts)。P2-07 核验[图 5.5 两轮训练及首停](Chapter5Coverage.md#feedback-rounds)，对应 LEARN-232–242、[反例 112](Assumptions.md#feedback-112)和[独立复用](LibraryUsage.md#feedback-rounds)。P2-08 核验[第 5.2.5 节的增广决策和回放迁移](Chapter5Coverage.md#translated-replay)，对应 LEARN-243–260、[反例 113](Assumptions.md#translated-113)及[平移后的两轮训练](LibraryUsage.md#translated-replay)。P2-09 核验[第 5.2.6 节的双盘联合冲突与六秒物理制动](Chapter5Coverage.md#opposed-rows)，对应 [CON-034–043](TheoremIndex.md#con-034)、[反例 114](Assumptions.md#pair-114)及[下游一阶系统](LibraryUsage.md#opposed-rows)。P2-10 比较[两个完整 60 步窗口的行程](Chapter5Coverage.md#braking-loss)，对应 [SD-045–052](TheoremIndex.md#sd-045)、[反例 115](Assumptions.md#cap-115)和[独立下游](LibraryUsage.md#braking-loss)。[P2 已完成 10/10](Chapter5Remediation.md#joint-p2-07-10)，[P3-01](Chapter5Remediation.md#p3-01)已补齐第 5 章双向链接同时缺失的检测，[P3-02](Chapter5Remediation.md#p3-02)区分给定记录、逐点最优与真实回放，并限定式 (5.3) 的固定罚权。见 [LEARN-261 至 LEARN-269](Chapter5Coverage.md#score-evidence) 和[反例 116](Assumptions.md#score-116)。[P3-03](Chapter5Remediation.md#p3-03)核验表 5.1–5.3、[反例 117](Assumptions.md#table-117)和[失败数条件界](Chapter5Coverage.md#failure-counts)。[三项 P3 联合验收](Chapter5Remediation.md#joint-p3)后，第 5 章初审整改进度为 **17/17**。

[第 5 章最终复审](第5章_最终复审与版本发布条件核查_9a9d00c.pdf)确认原有 17 项整改均可关闭。复审的 [7 项 P3 和两项版本准备](Chapter5Remediation.md#final-review)已落实，随 [v0.5.0 正式发布](Release.md#v0-5-0)。本次没有增加原书路线的完成项。

<a id="step-10"></a>

### 10 · 自适应控制障碍函数 AdaCBF · 第 6 章

架构阶段 5 · PDF 第 89–110 页 · 复用 7、8，逐步可行性另用 9

- [x] 定义 6.1、定理 6.1。完成 [PACBF 定义](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L105)、[带权递推](../ILeanSafeAutonomyCBF/Adaptive/WeightedChain.lean#L36)、[条件版前向不变性](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L380)和[物理投影](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L352)。已检验[辅助初值反例 118](Assumptions.md#pacbf-118)、[式 (6.12)–(6.14)](Chapter6Coverage.md#rows)与[独立下游](../integration/Downstream/IntegralDemo/PACBF.lean#L120)。
- [x] 第 6.2.1 节、定理 6.2 与例 6.2。完成[严格保持](../ILeanSafeAutonomyCBF/Adaptive/Strict.lean#L77)、[选权条件](Chapter6Coverage.md#theorem62)与[式 (6.15) 的闭段等价式](../Examples/PACBFCruiseSelection.lean#L79)，登记[反例 119–121](Assumptions.md#pacbf-119)并验证[独立下游调用](LibraryUsage.md#pacbf-strict)。
- [x] 第 6.2.2 节、定理 6.3。形式化[式 (6.16)–(6.22)](Chapter6Coverage.md#objective63)，证明[逐点可行判据](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveQP.lean#L55)、[有限步递归](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveFeasibility.lean#L50)及[端点可行性](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveFeasibility.lean#L115)。核验[反例 122](Assumptions.md#pacbf-122)、[备注 6.3 与反例 123](Chapter6Coverage.md#remark63)和[独立下游调用](LibraryUsage.md#pacbf-qp)。
- [x] 第 6.2.3 节、ACC 与式 (6.23)（书页 83–87，PDF 第 99–103 页）。证明[整段力界](Chapter6Coverage.md#acc-force)、[恢复判据](Chapter6Coverage.md#acc-recovery)、[双扰动下的可行判据](Chapter6Coverage.md#acc-robust)和[指定反馈的递归可行性](../Examples/PACBFPolicy.lean#L95)。核查[300 步物理路径](../Tests/PACBFACC.lean#L34)与[采样间安全](Chapter6Coverage.md#acc-policy)。复用[反例 121](Assumptions.md#pacbf-121)，登记[反例 124](Assumptions.md#pacbf-124)。[独立下游](LibraryUsage.md#pacbf-acc)已检验。原书图 6.1–6.5 作为仿真证据单列。
- [x] 第 6.3 节，定义 6.2、定理 6.4 和备注 6.4（书页 87–89，PDF 第 103–105 页）。形式化[式 (6.24)–(6.30)](Chapter6Coverage.md#racbf-definition)。证明[主链交集不变性](../ILeanSafeAutonomyCBF/Adaptive/Relaxation.lean#L91)，补齐辅助链初值后证明[物理安全](Chapter6Coverage.md#racbf-safety)。验证[反例 125](Assumptions.md#racbf-125)及[严格内点版本](../Tests/Counterexamples/RACBFInitial.lean#L172)，复用反例 38 核查[上确界不实取](../Tests/RACBFSelection.lean#L155)。证明[辅助输入消元](Chapter6Coverage.md#racbf-adapt)并完成[独立下游调用](LibraryUsage.md#racbf)。
- [x] 第 6.3.1 节，RACBF 优化（书页 89–90，PDF 第 105–106 页）。核验[跟踪误差与退化](Chapter6Coverage.md#tracking631)，形式化[式 (6.33)](../ILeanSafeAutonomyCBF/Synthesis/RelaxationQP.lean#L71)，证明[逐点可行充要条件](../ILeanSafeAutonomyCBF/Synthesis/RelaxationQP.lean#L103)、[最优解实取](Chapter6Coverage.md#geometry631)和[有限步条件版](../ILeanSafeAutonomyCBF/Synthesis/RelaxationFeasibility.lean#L102)。登记[反例 126](Assumptions.md#racbf-126)，核查[参考值选择](Chapter6Coverage.md#target631)、[扰动预算](Chapter6Coverage.md#noise631)与[下游复用](LibraryUsage.md#racbf-qp)。
- [x] 第 6.3.2 节，PACBF 与 RACBF 的理论比较（书页 91，PDF 第 107 页）。验证[反例 127](Assumptions.md#adaptive-127)的[完整三分判据](../Tests/Counterexamples/AdaptiveComparison.lean#L151)，证明[输入投影](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveComparison.lean#L99)、[固定增益和连续罚权的轨迹判据](Chapter6Coverage.md#trajectory632)及[最优执行迁移](Chapter6Coverage.md#recursion632)。核对[决策维数与成本](Chapter6Coverage.md#dimension632)，探索[一阶混合模型](Chapter6Coverage.md#hybrid632)并验证[独立下游调用](LibraryUsage.md#adaptive-comparison)。
- [x] 第 6.3.3 节，使用 RACBF 的 ACC 案例（书页 91–94，PDF 第 107–110 页）。核对[车辆双链](../Examples/RACBFVehicle.lean#L211)与[代价](Chapter6Coverage.md#acc633)，验证[反例 128](Assumptions.md#racbf-128)，证明[投影及保守性](Chapter6Coverage.md#projection633)、[受扰安全](Chapter6Coverage.md#robust633)、[时变力界下的 300 步反馈](Chapter6Coverage.md#execution633)、[时变辅助状态](../Tests/RACBFMoving.lean#L86)及[最优递归条件](Chapter6Coverage.md#optimal633)。完成[独立下游调用](LibraryUsage.md#racbf-acc)。

第 6 章八项形式化均已完成。[只读审查报告](第6章_自适应控制障碍函数理论库只读审查报告_92558e0.pdf)已合入主分支，[整改](Chapter6Remediation.md)另计 **17 / 17**。[P1-01](Chapter6Remediation.md#p1-01) 对照定义 6.1 和例 6.2，补充[受限域证书与沿解安全](Chapter6Coverage.md#pacbf-safe-domain)及[反例 129](Assumptions.md#pacbf-129)。[P1-02](Chapter6Remediation.md#p1-02) 区分[两种激活](Chapter6Coverage.md#sampled-activation)，证明[递归可行的充要条件](Chapter6Coverage.md#sampled-recursion)并登记[反例 130](Assumptions.md#pacbf-130)。[P1-03](Chapter6Remediation.md#p1-03) 登记[反例 131](Assumptions.md#pacbf-131)，分别验证[保持裕量下的首段最优命令与备用反馈的多步安全](Chapter6Coverage.md#hold-margin)。[P1-04](Chapter6Remediation.md#p1-04) 验证[反例 132](Assumptions.md#racbf-132)及[两行联合保持](Chapter6Coverage.md#joint-hold)。[四项 P1 联合验收](Chapter6Remediation.md#p1-checkpoint)独立于路线计数。[P2-01](Chapter6Remediation.md#p2-01) 已证明[物理安全过程投影](Chapter6Coverage.md#pacbf-process)，以[反例 133](Assumptions.md#pacbf-133)和[二阶下游正例](LibraryUsage.md#pacbf-process)核对完整主链初值。[P2-02](Chapter6Remediation.md#p2-02) 核对定理 6.1 与 6.4 的[全时解存在条件](Chapter6Coverage.md#adaptive-existence)，以[反例 134](Assumptions.md#racbf-134)确定有限逃逸时间，并在[独立下游](LibraryUsage.md#adaptive-existence)验证四种调用。[P2-03](Chapter6Remediation.md#p2-03) 核查备注 6.3，以[反例 135](Assumptions.md#pacbf-135)检验持续最优饱和，证明[目标切换与共同域的等价性](Chapter6Coverage.md#pacbf-retarget)。见[三项联合验收](Chapter6Remediation.md#p2-checkpoint)。[P2-04](Chapter6Remediation.md#p2-04) 以[反例 136](Assumptions.md#pacbf-136)和[反例 137](Assumptions.md#racbf-137)核查两类跟踪软行，证明[沿解求导和四阶内部收敛](Chapter6Coverage.md#tracking-convergence)，并完成[独立下游检验](LibraryUsage.md#tracking-convergence)。[P2-05](Chapter6Remediation.md#p2-05) 以[反例 138](Assumptions.md#pacbf-138)核查辅助输入方向和线性罚项，证明[正权与零权下的最优解存在条件](Chapter6Coverage.md#pacbf-attainment)，在[独立下游](LibraryUsage.md#pacbf-attainment)求出零权实例的最优值。[P2-06](Chapter6Remediation.md#p2-06) 由[反例 139](Assumptions.md#racbf-139)说明逐点唯一仍可缺少局部 Lipschitz 反馈，并验证[单半空间投影的充分条件](Chapter6Coverage.md#racbf-feedback)及[下游切换正例](LibraryUsage.md#racbf-feedback)。参见[三项联合验收](Chapter6Remediation.md#p2-feedback-checkpoint)。[P2-07](Chapter6Remediation.md#p2-07) 验证[分支遗漏](Assumptions.md#pacbf-140)和[辅助输入改动](Assumptions.md#pacbf-141)，证明[真实执行覆盖与指令一致性](Chapter6Coverage.md#execution)，回归[两项 300 段保证](../Tests/PACBFCommand.lean#L115)并验证[独立下游复用](LibraryUsage.md#execution)。[P2-08](Chapter6Remediation.md#p2-08) 以[反例 142](Assumptions.md#adaptive-142)区分末罚权和辅助输入上限，证明[零斜率消元、三种包含关系与全盒条件](Chapter6Coverage.md#adaptive-boundary)，并完成[独立下游验证](LibraryUsage.md#adaptive-boundary)。[P2-09](Chapter6Remediation.md#p2-09) 验证[反例 143](Assumptions.md#racbf-143)，证明[两类合格域的全域冻结判据](Chapter6Coverage.md#racbf-threshold)，核对[三组制动门槛](../Tests/RACBFThreshold.lean#L50)与[独立下游复用](LibraryUsage.md#racbf-threshold)。[P2-10](Chapter6Remediation.md#p2-10) 用[反例 144](Assumptions.md#racbf-144)区分当前可行和后继可行，给出[可延续子域](Chapter6Coverage.md#racbf-exit)，完成[四项联合验收](Chapter6Remediation.md#p2-exit-checkpoint)。[P3-01](Chapter6Remediation.md#p3-01) 核对[道路图例与单位](Chapter6Coverage.md#pacbf-figures)、[辅助初值与噪声比较](Chapter6Coverage.md#racbf-figures)，增加[参数回归测试](../Tests/AdaptiveACCFigures.lean)。[P3-02](Chapter6Remediation.md#p3-02) 修复四个公式块，核清 [ADA-004 的前提](Chapter6Coverage.md#projection632)及[反例 127](Chapter6Coverage.md#adaptive-127)的调用，验证[下游相等分支](LibraryUsage.md#ada-004-call)。[P3-03](Chapter6Remediation.md#p3-03) 按反例登记核对链接显示编号，三项 P3 [联合验收](Chapter6Remediation.md#p3-checkpoint)。

**第 6 章最终复审**　[报告](第6章_最终复审与版本发布条件核查_271b703.pdf)确认上述 17 项达到初审验收目标。[复审的 7 项 P3 和两项版本准备](Chapter6Remediation.md#final-review)均已完成，随 [v0.6.0 正式发布](Release.md#v0-6-0)。路线 10 仍计 8 / 8。

<a id="step-11"></a>

### 11 · 未知动力学与事件触发 · 第 7 章

架构阶段 5 · PDF 第 111–124 页 · 复用 7、8，可与 10 并行

**进度 7 / 7**　已验收[模型匹配](Chapter7Coverage.md#matching)、[触发与重置](Chapter7Coverage.md#event721)、[一阶单段安全](Chapter7Coverage.md#robust721)、[高阶单段安全](Chapter7Coverage.md#high-hold)、[单智能体多段安全与时间覆盖](Chapter7Coverage.md#multi-hold)、[多智能体扩展](Chapter7Coverage.md#multi-agent)和[未知车辆动力学 ACC](Chapter7Coverage.md#acc73)。定理 7.1、7.2 按条件版计，多智能体结论按项目推广定理登记。[第 7 章只读审查报告](第7章_未知动力学与事件触发控制理论库只读审查报告_67cc49b.pdf)已归档。[审查整改](Chapter7Remediation.md)另计，完成 **18 / 18**，其中 P1 已完成 **4 / 4**，P2 已完成 **11 / 11**，P3 已完成 **3 / 3**，见 [PR #81](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/81)、合并提交 [`8838bfb`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/8838bfba1dafa26734e6f10ae37f4708d8a72ab6) 和[主分支 CI #258](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52579312963)。

[第 7 章最终复审报告](第7章_最终复审与版本发布条件核查_8838bfb.pdf)确认初审问题全部关闭。[复审新增的 9 项 P3](Chapter7Remediation.md#final-review) 单独计数，已通过 [PR #82](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/82) 合入，随 [v0.7.0 正式发布](Release.md#v0-7-0)。见[第 7 章按标签复验步骤](LibraryUsage.md#chapter7-snapshot)。

- [x] 假设 7.1 与式 (7.1)。验证[已知坐标表](../ILeanSafeAutonomyCBF/Dynamics/ModelMatching.lean#L26)、[共同输入](../ILeanSafeAutonomyCBF/Dynamics/ModelMatching.lean#L133)、[同阶判据](../ILeanSafeAutonomyCBF/Dynamics/ModelMatching.lean#L62)、[反例 145](Assumptions.md#coordinate-145)、[非仿射正例](../Examples/UnknownPlant.lean#L95)与[独立下游](../integration/Downstream/IntegralDemo/ModelMatching.lean#L125)。
- [x] 第 7.2.1 节基础部分。核对[误差导数和 CBF 展开](../ILeanSafeAutonomyCBF/EventDriven/Error.lean#L78)、[积分目标](../Tests/EventObjective.lean#L27)及[松弛行](../Tests/EventObjective.lean#L54)。验证[反例 146](Assumptions.md#vector-trigger-146)、[首次触界](../ILeanSafeAutonomyCBF/EventDriven/Trigger.lean#L111)、[无后继](../ILeanSafeAutonomyCBF/EventDriven/Trigger.lean#L177)、[重置充要条件](../ILeanSafeAutonomyCBF/EventDriven/Reset.lean#L81)、[整段误差界](../ILeanSafeAutonomyCBF/EventDriven/Hold.lean#L94)与[独立下游](../integration/Downstream/IntegralDemo/EventHold.lean#L92)。
- [x] 第 7.2.1 节式 (7.12)–(7.17) 与定理 7.1 单段条件版。核对[反例 147](Assumptions.md#robust-trigger-147)、[极值存在](Chapter7Coverage.md#extrema721)、[输入符号](Chapter7Coverage.md#sign721)和[事件求解](Chapter7Coverage.md#program721)。以[零点论证](Chapter7Coverage.md#boundary721)证明[单段安全](../ILeanSafeAutonomyCBF/EventDriven/Safety.lean#L77)，验证[备注 7.1](Chapter7Coverage.md#row721)与[独立下游](../integration/Downstream/IntegralDemo/RobustHold.lean#L96)。
- [x] 第 7.2.2 节式 (7.21)–(7.31) 与定理 7.2 单段条件版。验证[反例 148](Assumptions.md#mixed-evaluation-148)、[真实高阶递推](Chapter7Coverage.md#chain722)、[极值与输入列](Chapter7Coverage.md#row722)、[冻结优化](Chapter7Coverage.md#program722)和[首次触界](Chapter7Coverage.md#trigger722)。证明[高阶闭段安全](../ILeanSafeAutonomyCBF/EventDriven/HighSafety.lean#L106)，核验[独立下游](../integration/Downstream/IntegralDemo/HighHold.lean#L134)。
- [x] 证明[定理 7.1](../ILeanSafeAutonomyCBF/EventDriven/LowSequence.lean#L93)和[定理 7.2](../ILeanSafeAutonomyCBF/EventDriven/HighSequence.lean#L71)的单智能体多段条件版，处理闭前缀、[排除聚积的条件](Chapter7Coverage.md#dwell-multi)和永久保持，验证[反例 149](Assumptions.md#event-zeno-149)。
- [x] 第 7.2.3 节多智能体事件触发控制。核验[式 (7.32)](Chapter7Coverage.md#domain723)、[反例 150](Assumptions.md#sign-150)、[联合可行性](Chapter7Coverage.md#joint723)及[七类事件的时间覆盖](Chapter7Coverage.md#seven723)，证明[一阶](../ILeanSafeAutonomyCBF/EventDriven/MultiSafety.lean#L70)和[高阶](../ILeanSafeAutonomyCBF/EventDriven/MultiSafety.lean#L83)多段推广定理，用[独立下游](../integration/Downstream/IntegralDemo/MultiAgent.lean#L300)检验提前截断和同时触发。
- [x] 第 7.3 节未知车辆动力学下的 ACC。[真实模型与二阶相对阶](../Examples/UnknownACC.lean#L108)，核查[式 (7.36)](../Examples/ACCGapTrace.lean#L86)、[式 (7.37)](Chapter7Coverage.md#reset73)及[图 7.2](Chapter7Coverage.md#figure73)。验证[反例 151](Assumptions.md#acc-sampling-151)和[定理 7.2 的调用](../Examples/ACCEventHold.lean#L265)，证明 [Decision.feasible_iff](../ILeanSafeAutonomyCBF/EventDriven/GapProgram.lean#L136) 与 [Execution.recursive](../ILeanSafeAutonomyCBF/EventDriven/GapHold.lean#L124)，完成[独立下游验证](../integration/Downstream/IntegralDemo/UnknownACC.lean#L108)。

**[P1-01 · 一阶冻结决策与重启](Chapter7Remediation.md#p1-01)**　[反例 152](Assumptions.md#restart-conflict-152)验证冻结硬约束与重启条件可能互斥。[闭裕量判据](Chapter7Coverage.md#restart-program)在切换前检查新指令，再用[独立下游正例](../integration/Downstream/IntegralDemo/Restart.lean)检验从重启到首次触界的安全性。

**[P1-02 · 高阶递推一致性](Chapter7Remediation.md#p1-02)**　[反例 153](Assumptions.md#moving-search-153)检验补回混合项后搜索域对输入的依赖。以[监测盒上的统一条件](Chapter7Coverage.md#high-uniform)连接候选域上的递推与实际保持段。[非零模型误差的二阶正例](LibraryUsage.md#high-uniform)直接调用 [EVT-098](TheoremIndex.md#evt-098) 验证定理 7.2 的单段条件版。

**[P1-03 · 排除 Zeno 与全时执行](Chapter7Remediation.md#p1-03)**　[反例 154](Assumptions.md#optimal-zeno-154)和[反例 155](Assumptions.md#fixed-escape-155)分别检验有界状态下的事件聚积和固定模型下的有限时间逃逸。[EVT-219 至 EVT-236](TheoremIndex.md#full-execution)给出[时间覆盖与解的延拓条件](Chapter7Coverage.md#full-execution)。[独立下游](LibraryUsage.md#full-execution)验证一阶局部后继构造与二阶分段拼接。

**[P1-04 · 最优换力与递归可行性](Chapter7Remediation.md#p1-04)**　[反例 156](Assumptions.md#force-jump-156)说明两次冻结求解可行且唯一取优仍可能在第二次换力时越界。[EVT-237 至 EVT-253](TheoremIndex.md#gap-margin)给出[闭窗口与保持段预算](Chapter7Coverage.md#gap-margin)的充分条件。[独立下游](LibraryUsage.md#gap-margin)用 20 Hz 周期采样验证 30 秒安全。

**[P2-01 · 第 7.1 节的受限输入](Chapter7Remediation.md#p2-01)**　[反例 157](Assumptions.md#restricted-cubic-157)在相同相对阶和相同全空间速度像下分离边界可行性。[MDL-012 至 MDL-022](TheoremIndex.md#boundary-transfer)分别验证[改选输入与沿用原指令](Chapter7Coverage.md#boundary-transfer)的条件。[保守模型](LibraryUsage.md#boundary-transfer)给出从零初值出发的同输入联合解。

**[P2-02 · 第 7.2.1 节的模型 CLF](Chapter7Remediation.md#p2-02)**　[反例 158](Assumptions.md#max-norm-158)验证最大范数下式 (7.8) 的代数行可能低估起点所需松弛。[EVT-254 至 EVT-265](TheoremIndex.md#model-clf)区分[状态函数可微性与输入代价二次性](Chapter7Coverage.md#model-clf)。[下游模型](LibraryUsage.md#model-clf)在段内穿过目标，起点最小松弛为 1，整段最小常松弛为 5。

**[P2-03 · 第 7.2.1 节的最优性迁移](Chapter7Remediation.md#p2-03)**　[反例 159](Assumptions.md#objective-159)验证冻结点和原始 OCP 对两个全段可行决策给出相反排序。[EVT-266 至 EVT-276](TheoremIndex.md#objective-transfer)给出[排序与迁移条件](Chapter7Coverage.md#objective-transfer)。[下游正例](LibraryUsage.md#objective-transfer)通过终点和能量界覆盖时变竞争者。

**[P2-04 · 历史补偿与重启](Chapter7Remediation.md#p2-04)**　[反例 160](Assumptions.md#drift-160)验证最优指令不变时也会出现速差触界和越界。[EVT-277 至 EVT-289](TheoremIndex.md#drift-history)给出[三种更新的比较和重启判据](Chapter7Coverage.md#drift-history)。[独立下游](LibraryUsage.md#drift-history)核查切换指令。见[P2-01 至 P2-04 联合验收](Chapter7Remediation.md#p2-first)。

**[P2-05 · 事件 2 驻留时间](Chapter7Remediation.md#p2-05)**　[反例 161](Assumptions.md#rate-161)核实原书第 102 页算法 1 前的时间估计可能过大。[EVT-290 至 EVT-298](TheoremIndex.md#rate-dwell)从真实与模型两侧的变化界推出[逐坐标及三类事件共同下界](Chapter7Coverage.md#rate-dwell)。[独立下游](LibraryUsage.md#rate-dwell)处理非零初始速差。

**[P2-06 · 提前触发与采样间监测安全](Chapter7Remediation.md#p2-06)**　[反例 162](Assumptions.md#late-162)给出任意正时间容差下的迟检失安见证。[EVT-299 至 EVT-316](TheoremIndex.md#sample-guard)验证[提前触发判据、响应期覆盖与重启条件](Chapter7Coverage.md#sample-guard)，并在[独立下游](LibraryUsage.md#sample-guard)证明两类闭界同时取等时的一阶单段安全。

**[P2-07 · 规范递推与严格改善](Chapter7Remediation.md#p2-07)**　[反例 163](Assumptions.md#flat-163)排除一般层上仅有真实相对阶的弱化命题。[EVT-317 至 EVT-329](TheoremIndex.md#highest-tower)证明[规范层系数、局部相对阶判据及单段安全](Chapter7Coverage.md#highest-tower)，以[独立下游](LibraryUsage.md#highest-tower)核实零鲁棒行与非零模型误差。

**[P2-08 · 第七类事件首次触零后的重启](Chapter7Remediation.md#p2-08)**　[反例 164](Assumptions.md#restart-164)验证非零起步、触零与同步后无最早事件。[EVT-330 至 EVT-343](TheoremIndex.md#sign-restart)给出[选择性符号监测和迟滞监测](Chapter7Coverage.md#sign-restart)的安全条件，[独立下游](LibraryUsage.md#sign-restart)复用两种多段结论。

**[P2-09 · 高阶成对证书与共同自车](Chapter7Remediation.md#p2-09)**　[反例 165](Assumptions.md#projection-165)排除仅靠共同指令保证物理相容的推论。[EVT-344 至 EVT-361](TheoremIndex.md#shared-ego)给出[重构、输入方向及高阶安全](Chapter7Coverage.md#shared-ego)的判据。见[双邻车调用](LibraryUsage.md#shared-ego)与[P2-05 至 P2-09 联合验收](Chapter7Remediation.md#p2-second)。

**[P2-10 · 扰动路径与切换层传递](Chapter7Remediation.md#p2-10)**　[反例 166](Assumptions.md#flip-166)用均匀扰动取反验证第一层传递失效。[EVT-362 至 EVT-384](TheoremIndex.md#gap-jump)分别给出[连续路径与跳变修正](Chapter7Coverage.md#gap-jump)。[独立下游](LibraryUsage.md#gap-jump)在 600 段执行中检查扰动跳变、重采样、重选力及两侧安全。

**[P2-11 · 低速阻力与经典解](Chapter7Remediation.md#p2-11)**　[反例 167](Assumptions.md#speed-167)核验最小点，[反例 168](Assumptions.md#rest-168)核验静止起步。[EVT-385 至 EVT-414](TheoremIndex.md#speed-floor)覆盖[正速与下确界两种方案](Chapter7Coverage.md#speed-floor)。[独立下游](LibraryUsage.md#speed-floor)区分可求解与可执行。[第四批联合验收](Chapter7Remediation.md#p2-final)覆盖两项及原 600 段回归。

**[P3-01 · 索引假设与下游复用](Chapter7Remediation.md#p3-01)**　沿用 [PR #80](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/80) 的检查点 `ce0f30f`。[EVT-051](TheoremIndex.md#evt-051) 核对[三个域及端点指令](Chapter7Coverage.md#hold-domains)，[EVT-053](TheoremIndex.md#evt-053) 核对[事件点可行与沿解解释](Chapter7Coverage.md#program721)。下游分别验证[离开证书域的单段解](LibraryUsage.md#robust-hold)与[常松弛的精确区间](LibraryUsage.md#model-clf)。两条原编号保留。

**[P3-02 · 一次制动与永久末段](Chapter7Remediation.md#p3-02)**　[EVT-133](TheoremIndex.md#evt-133) 已完成[独立下游直接调用](LibraryUsage.md#brake-tail)。二阶正例覆盖首触、重新定中心、低层传递和无后继事件的半轴。对照[低层跳变](Chapter7Coverage.md#brake-tail)，区分一次事件与从起点永久保持。

**[P3-03 · 反例直链与联合验收](Chapter7Remediation.md#p3-03)**　[登记表](CounterexampleLinks.tsv)区分主声明、辅助证据和整文件导航。已核验两组原先漏报的错链、两组既有错误对照及一组合法辅助链接。[三项 P3 联合验收](Chapter7Remediation.md#p3-joint)完成第 7 章全部初审整改，当时的项目版本为 `0.6.0`。

## 第 8–10 章 · 最优控制与应用

<a id="step-12"></a>

### 12 · 分层最优控制与安全恢复 · 第 8 章

架构阶段 6 · PDF 第 125–136 页 · [第 8 章逐式核查](Chapter8Coverage.md) · 已验收 3 / 3

- [x] 承接第 1 章式 (1.1)–(1.5) 与第 8.1 节。建立[极值方程](../ILeanSafeAutonomyCBF/OptimalControl/Hamiltonian.lean)及[双侧变分](../ILeanSafeAutonomyCBF/OptimalControl/TimeVariation.lean)，在[单积分器模型](../ILeanSafeAutonomyCBF/OptimalControl/TripStationarity.lean)上推导自由终时必要条件，区分可行、终时局部最优及全局最优。
- [x] 在软跟踪与连续硬约束基础上，形式化 [OCBF 联合控制器](../ILeanSafeAutonomyCBF/Synthesis/OCBF.lean)和[采样保持](../ILeanSafeAutonomyCBF/Synthesis/OCBFHold.lean)，验证共同输入、最优性迁移及有条件的多段安全。
- [x] 越界后的有限时间恢复。完成[一阶首次到达](Chapter8Coverage.md#deadline8231)、[定义 8.1 与正阶递推](Chapter8Coverage.md#degree8232)和[高阶有限时间恢复条件版](../ILeanSafeAutonomyCBF/Recovery/FiniteTime.lean)，分别核查[重启条件、累计时限与恢复后安全](Chapter8Coverage.md#finite8232)。

**第 8.1 节 · 式 (8.1)–(8.8)**　以下记录第一项的阶段成果及[本地验收](Chapter8Coverage.md#verification)。两步法中的跟踪问题已建模，后续 OCBF 控制律和定义 8.1 的恢复结论仍各自保留验收项。

| 原书范围 | 本次核查 | Lean 证据 |
| --- | --- | --- |
| [式 (8.1)–(8.4) · OCP-F](Chapter8Coverage.md#planning) | 每个过程自带终止时间。分别核对硬终端等式、终端罚项和可积性。若仅比较通过必要条件的候选，还需证明该条件对所有最优解成立，并保证原问题取得最小值。 | [`FreeOCP`](../ILeanSafeAutonomyCBF/OptimalControl/Reference.lean#L29) · [跨时域比较](../ILeanSafeAutonomyCBF/OptimalControl/FreePlanning.lean#L49) · [必要条件的用途](../ILeanSafeAutonomyCBF/OptimalControl/FreePlanning.lean#L74) |
| [式 (8.5)–(8.6) · 归一化](Chapter8Coverage.md#normalization) | 若所有可比过程共用正尺度 $m$，且 $0\le\alpha<1$，取 $\beta=\alpha m/(1-\alpha)$ 后最优解集相同。逐个时域取上确界时，对照同一算例中 $\alpha=1/2$ 的反序与 $\alpha=9/10$ 的最优解集保持。 | [共同尺度](../ILeanSafeAutonomyCBF/OptimalControl/Normalization.lean#L95) · [一般判据](../ILeanSafeAutonomyCBF/OptimalControl/Normalization.lean#L149) · [反例 169](Assumptions.md#free-normalization-169) · [正例](../Tests/FreePlanning.lean#L80) |
| [式 (8.7)–(8.8) · 参考执行](Chapter8Coverage.md#execution) | 每个候选都用自身实际状态计算反馈参考。固定参考时域和扰动，比较输入误差平方的积分。把受扰执行用于安全证明时，另验扰动匹配、约束映射、初值及沿解条件。 | [`Tracking`](../ILeanSafeAutonomyCBF/OptimalControl/ReferenceTracking.lean#L29) · [沿解安全](../ILeanSafeAutonomyCBF/OptimalControl/ReferenceTracking.lean#L102) · [调用测试](../Tests/ReferenceTracking.lean) · [独立下游](../integration/Downstream/IntegralDemo/FreeReference.lean) |

**第 8.2.1 节 · 式 (8.9)–(8.14)**　以 [PR #84](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/84) 合并提交 `9f9dc97` 为开发基线。[第 8.1 节的主分支验证](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52882875528)已通过。第一项按已证明的模型范围验收。一般状态约束的接合条件与完整庞特里亚金极小值原理仍属扩展问题。

| 原书范围 | 本次核查 | Lean 证据 |
| --- | --- | --- |
| [式 (8.9)–(8.11)](Chapter8Coverage.md#hamiltonian) | 线性模型和五组路径乘子。区分互补点的函数值相同与偏导相同。活跃上界可对应零乘子。 | [乘子与偏导](../ILeanSafeAutonomyCBF/OptimalControl/HamiltonianRows.lean) · [退化与严格正乘子](../Tests/Hamiltonian.lean#L121) |
| [式 (8.12)–(8.14)](Chapter8Coverage.md#stationarity) | 对任意连续非负 $r(t)$，从单位位移、平方输入代价的终时局部最优性推导内点横截、协态和驻值条件。饱和时单独证明单侧变分与增广条件。 | [内点必要性](../ILeanSafeAutonomyCBF/OptimalControl/TripStationarity.lean#L107) · [饱和边界](../ILeanSafeAutonomyCBF/OptimalControl/TripBoundary.lean#L77) |
| [全局最优与简化规划](Chapter8Coverage.md#transfer) | [反例 170](Assumptions.md#stationarity-170)在路径约束全部严格时满足极值方程且终时局部最优，全局仍可改善。另证凸最优值判据和简化模型迁移条件。 | [反例 170](../Tests/Counterexamples/FreeStationarity.lean#L207) · [充分条件](../ILeanSafeAutonomyCBF/OptimalControl/PlanningTransfer.lean#L124) · [独立下游](LibraryUsage.md#free-extremal) |

[本地验收](Chapter8Coverage.md#verification821) · [PR #85](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/85) 已合并为 `7764a6c`，[主分支验证通过](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52972203099)。

**第 8.2.2 节引言及第 8.2.2.1 节 · 式 (8.15)–(8.23)**　以 `v0.7.0` 为稳定基线、`7764a6c` 为开发基线。路线第 12 项的第二步正在进行。下表记录已经完成的软跟踪部分。

| 原书范围 | 结果 | 核查入口 |
| --- | --- | --- |
| 式 (8.15)–(8.19) | 比较物理可行域和行约束域。核对指数方向、非零分母、比值求和的一致性与加性反馈。 | [物理最优](Chapter8Coverage.md#physical822) · [一致性](Chapter8Coverage.md#feedback822) |
| 式 (8.20)–(8.23) | 保留参考的总导数，检验控制系数抵消及冻结参考的影响。 | [反例 171](Assumptions.md#frozen-target-171) · [链式法则](Chapter8Coverage.md#moving822) |
| 实际跟踪误差 | 证明有限时域受扰估计及另加全时假设后的收敛。区分反馈目标与原规划分量。 | [理论界](Chapter8Coverage.md#estimate822) · [独立下游](LibraryUsage.md#moving-reference) · [验收](Chapter8Coverage.md#verification822) |

[PR #86](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/86) 已合并为 `fe042a9`，[主分支验证通过](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52988915523)。

**第 8.2.2.2 节 · 式 (8.24)–(8.26)**　稳定基线 `v0.7.0`，开发基线 `fe042a9`。已完成连续时间硬约束的[本地验收](Chapter8Coverage.md#verification8222)。

| 原书范围 | 结果 | Lean 证据 |
| --- | --- | --- |
| [安全行与状态上下界](Chapter8Coverage.md#hard8222) | 在展开条件下，三族印刷行与零预算递推行等价。 | [硬约束](../ILeanSafeAutonomyCBF/OptimalControl/HardRows.lean) · [标称越界反例 172](Assumptions.md#hard-noise-172) |
| [沿受扰解的安全性](Chapter8Coverage.md#safe8222) | 从执行和初始条件推出全部物理限制。高阶另验低层扰动。 | [实际投影与裕量](../ILeanSafeAutonomyCBF/HOCBF/Disturbed.lean) · [反例 173](Assumptions.md#lower-noise-173) · [下游](LibraryUsage.md#hard-limits) |
| [共同输入](Chapter8Coverage.md#joint8222) | 给出有界标量输入共同可行的充要条件，验证预算门槛、逐行冲突和特定反馈沿解保持。 | [标量消元](../ILeanSafeAutonomyCBF/OptimalControl/HardFeasibility.lean#L43) · [持续可行](../Tests/HardRows.lean#L93) |

[PR #87](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/87) 已合并为 `efc51a8`，[主分支验证通过](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/53011699905)。

**第 8.2.2.3 节 · 式 (8.27)–(8.34) 与备注 8.1**　稳定基线 `v0.7.0`，开发基线 `efc51a8`。第二项已完成[本地验收](Chapter8Coverage.md#verification8223)。

| 原书范围 | 结果 | Lean 证据 |
| --- | --- | --- |
| [(8.27) 联合积分](Chapter8Coverage.md#cost8223) | 划清物理跟踪最优、逐时最优与整段最优之间的条件。 | [代价差判据](../ILeanSafeAutonomyCBF/Synthesis/OCBFContinuous.lean#L80) · [反例 175](Assumptions.md#ocbf-cost-175) |
| [(8.28)–(8.34) 联合 QP](Chapter8Coverage.md#geometry8223) | 保留时变参考导数、共同输入和三族硬行，证明松弛消元与最优解存在唯一的充分条件。 | [矩阵与几何](../ILeanSafeAutonomyCBF/Synthesis/OCBFGeometry.lean) · [备注 8.1](Chapter8Coverage.md#remark81) |
| [采样与重启](Chapter8Coverage.md#hold8223) | 逐段核验真实保持裕量，从首点可行推出后继可行，在扰动和初始层等条件下推出闭时域安全。 | [反例 174](Assumptions.md#ocbf-hold-174) · [临界步长和受扰正例](../Tests/OCBFHold.lean) · [下游](LibraryUsage.md#joint-controller) |

**第 8.2.3.1 节 · 式 (8.35)–(8.38)**　稳定基线 `v0.7.0`，开发基线为 [PR #88](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/88) 的合并提交 `4bfd0c0`，[主分支验证](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/53091359666)通过。第三项已完成[一阶恢复部分](Chapter8Coverage.md#verification8231)，整项仍待验收。

| 原书范围 | 核查结论 | Lean 证据 |
| --- | --- | --- |
| [(8.35)–(8.36)](Chapter8Coverage.md#robust8231) | 范数球和分量盒分别有精确裕量，初值安全且沿程满足鲁棒行时可保持非负。 | [最坏投影](../Tests/RecoveryRobust.lean#L64) · [保守性](../Tests/RecoveryRobust.lean#L49) |
| [(8.37)](Chapter8Coverage.md#program8231) | 单点正标称速率需与保留行共用输入。严格递增仍可能永远达不到边界，噪声还可能使实际导数为负。 | [反例 176](Assumptions.md#recovery-rate-176) · [反例 177](Assumptions.md#recovery-noise-177) · [多行共同输入](../Tests/RecoveryProgram.lean#L81) |
| [(8.38)](Chapter8Coverage.md#cost8231) | 固定输入时用满增长率，跨输入仍需比较代价差。严格正约束可能导致最小值不取到。 | [反例 178](Assumptions.md#recovery-attainment-178) · [闭下限修正](Chapter8Coverage.md#optimum8231) |
| [有限时间恢复](Chapter8Coverage.md#deadline8231) | 越界期间实际导数至少为 $\varepsilon>0$ 且解时长足够时，首次到零所需时间不超过初始缺口除以 $\varepsilon$。另有累计判据及切换后安全条件。 | [临界期限](../Tests/RecoveryDeadline.lean#L30) · [受扰切换](../Tests/RecoveryExecution.lean#L151) · [独立下游](LibraryUsage.md#first-order-recovery) |

**第 8.2.3.2 节 · 定义 8.1 与式 (8.39)–(8.40)**　稳定基线 `v0.7.0`，开发基线为 [PR #89](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/89) 合并提交 `8a89d1b`。[主分支检查](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/53145220892)对应前一阶段。新增结果按[本地验收范围](Chapter8Coverage.md#verification8232)记录。

| 核查对象 | 结论 | 可复核证据 |
| --- | --- | --- |
| [正阶与递推](Chapter8Coverage.md#rows8232) | 低层均非正时取相对阶作为缺省值。逐时重算可能让关键辅助函数发生跳变。 | [反例 179](Assumptions.md#positive-degree-179) · [固定阶段](TheoremIndex.md#foc-214) |
| [受限输入](Chapter8Coverage.md#authority8232) | 非零控制系数不保证正增长。对紧输入集给出最高层正裕量的充要判据，并核对低层扰动投影。 | [反例 180](Assumptions.md#recovery-authority-180) · [鲁棒正例](../Tests/RecoveryAuthority.lean#L86) |
| [有限时间恢复](Chapter8Coverage.md#finite8232) | 在执行与重启条件下，每段正目标保证严格降阶。每段至多 $L$ 时，恢复耗时不超过初始正阶乘以 $L$。 | [主定理](TheoremIndex.md#foc-240) · [二阶下游](LibraryUsage.md#high-recovery) · [三阶正例](../Tests/ThirdOrderRecovery.lean#L249) |

本路线三项均已验收。第 8 章系统性只读审查另行安排。

<a id="step-13"></a>

### 13 · 交通网络与多车协调 · 第 9 章

架构阶段 7 · PDF 第 137–188 页 · 复用 8、12 及分段执行结论

- [ ] 定义跟车间距、排序和冲突对象选择，分别检验有无车头时距项时的相对阶。
- [ ] 在汇流、环岛和无信号交叉口案例中证明约束切换后的初值条件和分段安全性。

<a id="step-14"></a>

### 14 · 机器人与规则约束 · 第 10 章

架构阶段 7 · PDF 第 189–218 页 · 几何与规则可独立证明，控制案例按需复用 7、8、9a

- [ ] §10.1。以地面机器人检验障碍物模型、高阶约束和参数选择。
- [ ] 定义 10.1–10.4、算法 5。形式化 TORQ 规则优先级和轨迹比较，区分找到可行轨迹与不存在更优轨迹。
- [ ] 定理 10.1。证明圆盘覆盖与成对间距条件推出内部不重叠，检验相切边界。
- [ ] §10.3。核对四旋翼模型适用域及式 (10.40) 的球心坐标，再验证相对阶与安全结论。

<a id="update"></a>

## 如何更新进度

1. 完成一项时，在同一次修改中将对应的 `- [ ]` 改为 `- [x]`，写明 Lean 声明名，保留至少一个指向源码或测试的相对 `.lean` 链接，优先定位到声明所在行。匿名 `example` 标出实际测试行和所调用的具名声明。涉及主库公开定理或引理时，同步[登记或更新索引](TheoremIndex.md#maintenance)。证明若需强化假设，写清适用范围。只有手算、仿真或含占位证明时保留空框。
2. 按 [README 的本地验证步骤](../README.md#本地验证)构建库、运行测试、检查公理依赖并重放声明。新增测试和示例放入 `Tests/` 或 `Examples/`，本地和 CI 的 `lake test` 会递归发现它们。若证明失效，恢复相应空框并记录原因。
3. 在仓库根目录运行以下命令刷新总表，再用只读模式检查。提交时将清单和 README 一起纳入。

```powershell
lean --run scripts/Roadmap.lean
lean --run scripts/Roadmap.lean --check
```

脚本只更新 README 中两条路线标记之间的内容。“下一步”取全书路线中首个未勾选任务。审查期间的实际优先顺序由各章整改清单单独维护，见[第 2 章](Chapter2Remediation.md#update)和[第 3 章](Chapter3Remediation.md#update)。

<a id="evidence"></a>

**链接如何复核**

- **路线表**　[路线脚本](../scripts/Roadmap.lean)核对阶段结构、任务计数及 README 总表。每条已勾选项至少要有一个 `../` 开头的 Lean 源码链接。脚本逐个检查识别出的 `.lean` 文件是否存在，忽略 `#L` 行号。
- **定理索引**　[索引检查](../scripts/CheckAxioms.lean)随 `lake test` 运行，核对[定理索引](TheoremIndex.md)中主库公开具名定理和引理的编号锚点，以及“Lean 声明”栏的全名、文件和声明行号。
- **逐项复核**　更新清单时另行打开源码链接，核对目标行的声明或测试。若引用定理编号，沿编号进入索引，再核对声明及其数学假设。数学解释、量词及适用范围由研究者核对。
- **文档与依赖**　[持续检查](TheoremAdmission.md#evidence-checks)另外核查本页的本地链接和 Lean 声明起始行。第 2 章沿用本清单作为来源，第 3–8 章还要在索引来源栏与章节覆盖表间建立双向引用。

新增路线时，沿用 `### 编号 · 理论内容 · 对应原书` 三级标题，在其前放置对应的 `<a id="step-编号"></a>`。每个验收项写在一行。需要说明假设或记录障碍时，在该组下方另加段落。

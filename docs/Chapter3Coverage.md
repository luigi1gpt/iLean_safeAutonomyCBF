# 第 3 章原书覆盖表

[项目首页](../README.md#chapter3-review) · [整改清单](Chapter3Remediation.md) · [直达通道](#direct-channels) · [直达系数](#direct-coefficient) · [路线第 8 项](BookMap.md#step-8) · [定理索引](TheoremIndex.md) · [公式](#formulas) · [定义](#definitions) · [定理](#theorems) · [式 (3.7) 的全称条件](#book-inputs-from) · [存在与延拓](#continuation) · [辅助状态有界性](#auxiliary-boundedness) · [正阶输出与执行投影](#covered-projection) · [连续与采样对照](#held-comparison-54) · [机器人段能量与硬约束](#robot-effort-55) · [跨段转向与不可达性](#robot-symmetry) · [式 (3.19) 的量词](#quantifiers) · [例与注记](#examples) · [ACC 正速度域](#acc-speed) · [三项具体调用](#integral-witnesses) · [图示](#figures) · [反例](#limits)

**路线已完成 7 / 7 项。** 本表另按原书编号登记 21 个公式、5 个定义、3 个定理、4 个例、4 条注记和 3 幅图，共 40 个查阅入口。一个定义可以复用多条公式，一幅图也可能仅有局部数学证据。登记数不折算成证明完成率。

依据为 Xiao、Cassandras、Belta 所著 *Safe Autonomy with Control Barrier Functions* [第 3 章](https://doi.org/10.1007/978-3-031-27576-0_3)，印刷第 19–29 页，项目本地 `ref/1234978-3-031-27576-0.pdf` 第 36–46 页，封面计第 1 页。下表页码均为**印刷页 / PDF 页**。初审依据 [763f844](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/tree/763f844e9426d3060e5c3f3fefa32f916e725ad7)，[审查报告](第3章_HOCBF理论库只读审查报告_763f844.pdf)第 5–9 页给出当时的逐项对照。本章成果自 [`v0.3.0`](Release.md#v0-3-0) 起提供。以下相对链接随工作区更新，复现实验可使用[正式标签的覆盖表](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/blob/v0.3.0/docs/Chapter3Coverage.md)。

[最终复审报告](第3章_最终复审与版本发布条件核查_a4645ac.pdf)第 11–12 页核对上述 40 项，第 13–15 页核对反例 31–57。复审基线为 [`a4645ac`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/a4645ac902df58bf9b321233ea7b6de544bf4aa8)。发布准备期间对索引和假设的澄清见[复审修订记录](Chapter3Remediation.md#final-review)，覆盖分类保持不变。

<a id="decisions"></a>

## 范围与读法

沿用[第 2 章分类](Chapter2Coverage.md#decisions)。**A** 为直接对应的定义、恒等式或判据，**B** 为补充假设或收窄结论的版本，**C** 为通用接口可特化的情形。**D** 仅表示[特定推断已被反例否定](#limits)，**E** 为未单独形式化，**F** 为背景或范围外内容。每行的“核心、扩展、示例”说明用途。示例中的已证结果限于其参数和假设。

- **核心**包括相对阶、递推、沿解比较、增广及联合控制、逐点优化与保持执行。主库定理链接至稳定编号，定义与结构直接链接 Lean 源码。表中每个定理编号都可从索引“来源”栏反查原书行。
- **扩展**保留一般时变系统、非仿射控制合成、指数 CBF 完整等价及高阶有限时域优化的范围限制。仅有方程改写或逐点可行性不能解决这些独立问题。
- **示例**以 ACC、独轮车和机器人说明适用条件。`Examples` 与 `Tests` 的专例不另发主库编号。三幅图只核对其数学主张与参数，未复现原书数值曲线。
- **读法**记 $C(t)=\bigcap_{i=1}^m C_i(t)$，$P_m$ 是指定的印刷展开，$R_m$ 是完整递推末级值。下文“已有解”须定义在所称区间上。全称不变性不单独给出解的存在、唯一性或向前完备性。

<a id="formulas"></a>

## 逐式核对

### 从车距到时变控制条件

| 原书公式 | 页码 | 用途 · 类别 | 对应声明、计算与边界 |
| --- | --- | --- | --- |
| <a id="eq-3-1"></a>(3.1) | 19 / 36 | 示例 · A | [`mem_safeSet`](../Examples/AdaptiveCruiseControl.lean#L64) 将 $z\ge\delta$ 写成 $b=z-\delta\ge0$。这是逐点等价，整段保持见[图 3.1](#fig-3-1)。 |
| <a id="eq-3-2"></a>(3.2) | 19 / 36 | 示例 · A | 恒等增益下[一阶值](../Examples/AdaptiveCruiseControl.lean#L90)为 $v_p-v+b$。[输入行](../Examples/AdaptiveCruiseControl.lean#L73)恒零，改变当前输入不能改变这条行的值。 |
| <a id="eq-3-3"></a>(3.3) | 20 / 37 | 核心 · A | [`hobfPsi`](../ILeanSafeAutonomyCBF/HOCBF/HOBF.lean#L30) 从 $\psi_0=b$ 开始，书中 $\alpha_i$ 对应代码 `α (i - 1)`。[HOBF-004](TheoremIndex.md#hobf-004) 给递推，[HOBF-008](TheoremIndex.md#hobf-008) 在各层可微和已有解上给全导数解释。 |
| <a id="eq-3-4"></a>(3.4) | 20 / 37 | 核心 · A | [逐层集合](../ILeanSafeAutonomyCBF/HOCBF/HOBF.lean#L35)与 [HOBF-005](TheoremIndex.md#hobf-005) 检查 $0\le j<m$ 的全部 $\psi_j\ge0$。[HOBF-006](TheoremIndex.md#hobf-006) 由正阶交集提取 $b\ge0$。$\psi_m$ 是待检验行。 |
| <a id="eq-3-5"></a>(3.5) | 20 / 37 | 核心 · A | [`IsHOBFWith.top`](../ILeanSafeAutonomyCBF/HOCBF/HOBF.lean#L55) 在每个 $t\ge a$ 的交集内要求 $\psi_m\ge0$。交集外没有此保证，见[定理 3.1](#thm-3-1)。 |
| <a id="eq-3-6"></a>(3.6) | 21 / 38 | 核心 · B | [`bookValue`](../ILeanSafeAutonomyCBF/HOCBF/Expansion.lean#L32) 将 $O$ 中两类纯导数均纳入求和。[HOCBF-011](TheoremIndex.md#hocbf-011) 核对一阶。[HOCBF-012](TheoremIndex.md#hocbf-012) 在可微及控制行相等时给 $R_2-P_2=\partial_t L_f b+L_f\partial_t b$，一般时变情形没有无条件等价。 |
| <a id="eq-3-7"></a>(3.7) | 21 / 38 | 核心 · A | [HOCBF-018](TheoremIndex.md#hocbf-018) 检验 $u\in U$ 且 $P_m(u)\ge0$，[HOCBF-004](TheoremIndex.md#hocbf-004) 检验真实递推行。[HOCBF-021](TheoremIndex.md#hocbf-021) 给出两集合相等的充分条件。闭输入域仍可能不取到上确界，见[反例 38](#ce-38)。反馈的沿解要求见[全称条件](#book-inputs-from)。 |

### 自治展开与多输入算例

| 原书公式 | 页码 | 用途 · 类别 | 对应声明、计算与边界 |
| --- | --- | --- | --- |
| <a id="eq-3-8"></a>(3.8) | 22 / 39 | 核心 · B | [HOCBF-015](TheoremIndex.md#hocbf-015) 化简自治印刷式。[HOCBF-017](TheoremIndex.md#hocbf-017) 在正阶、各项可微和相应输入系数等条件下证明与递推值相等。[HOCBF-023](TheoremIndex.md#hocbf-023) 核对一阶回到式 (2.13)。 |
| <a id="eq-3-9"></a>(3.9) | 22 / 39 | 核心 · A | [HOCBF-013](TheoremIndex.md#hocbf-013) 对自治漂移给出 $\psi_i=L_f\psi_{i-1}+k_i\psi_{i-1}$。正斜率对应 K 类增益，末层控制项另按 [式 (3.8)](#eq-3-8) 核对。见[注 3.3](#note-3-3)。 |
| <a id="eq-3-10"></a>(3.10) | 22 / 39 | 示例 · A | [`equation_3_10`](../Examples/AdaptiveCruiseControl.lean#L241) 验证 $-u+2bD+(D+b^2)^2$，$D=v_p-v$。本例两级取单位平方增益，第 3.3 节另取 $p=0.02$。 |
| <a id="eq-3-11"></a>(3.11) | 24 / 41 | 示例 · A | [独轮车方程](../Examples/Unicycle.lean#L52)采用相对圆心坐标。$w=u_1$ 为角加速度，$s=u_2$ 为驱动力，$\dot v=s/M$，物理质量 $M>0$。输入盒由应用层另加。 |
| <a id="eq-3-12"></a>(3.12) | 24 / 41 | 示例 · A | [`margin`](../Examples/Unicycle.lean#L58) 取 $b=\rho-r$，$\rho$ 为相对位置到圆心的欧氏距离。[沿解求导](../Examples/Unicycle.lean#L170)要避开圆心。$\rho>0$ 还不足以保证各通道非退化。 |
| <a id="eq-3-13"></a>(3.13) | 25 / 42 | 示例 · B | [二阶 Lie 展开](../Examples/UnicycleIntegral.lean#L137)与[原系统二阶行](../Examples/UnicycleIntegral.lean#L231)采用单位线性增益。行系数为 $(0,N/M)$，$N$ 为航向在径向的投影，切向处可为零。 |
| <a id="eq-3-14"></a>(3.14) | 25 / 42 | 示例 · B | [印刷展开](../Examples/UnicycleIntegral.lean#L147)与[实际三阶导数](../Examples/UnicycleIntegral.lean#L204)分别计算。差项为 [$sL_{g_2}L_f^2 b$](../Examples/UnicycleIntegral.lean#L162)。见[反例 41](#ce-41)，不能无条件互换。 |

### 增广、辅助界与投影

| 原书公式 | 页码 | 用途 · 类别 | 对应声明、计算与边界 |
| --- | --- | --- | --- |
| <a id="eq-3-15"></a>(3.15) | 25–26 / 42–43 | 核心 · B | [增广动力学](../ILeanSafeAutonomyCBF/Dynamics/Augmentation.lean#L55)组合原系统和辅助系统，[DYN-008](TheoremIndex.md#dyn-008) 分解解方程。[RD-024](TheoremIndex.md#rd-024) 计算阶差，实际辅助链和增广阶数须另证。 |
| <a id="eq-3-16"></a>(3.16) | 26 / 43 | 核心 · B | [IHOCBF-006](TheoremIndex.md#ihocbf-006) 分解的是完整增广递推值，固定状态后对 $(n,\nu)$ 仿射。若余项不含直达决策，二阶标量辅助情形须检查[混合项与相等判据](#direct-coefficient)。[反例 48](#ce-48)给出同一决策的相反判定。一般阶保留实际递推。 |
| <a id="eq-3-17"></a>(3.17) | 26 / 43 | 核心 · A | [`box`](../ILeanSafeAutonomyCBF/HOCBF/AuxiliaryBounds.lean#L37) 为所列物理坐标的闭盒。[IHOCBF-001](TheoremIndex.md#ihocbf-001) 从正阶边界交集推出物理界，[IHOCBF-002](TheoremIndex.md#ihocbf-002) 只在各链一阶时给出集合相等。[反例 51](#ce-51)排除无条件推出完整辅助状态有界的读法。 |
| <a id="eq-3-18"></a>(3.18) | 26 / 43 | 核心 · B | [`inputs`](../ILeanSafeAutonomyCBF/HOCBF/AuxiliaryBounds.lean#L50) 要求同一个 $\nu$ 属于辅助输入域并通过每个通道两侧行。[IHOCBF-003](TheoremIndex.md#ihocbf-003)、[IHOCBF-004](TheoremIndex.md#ihocbf-004) 另用全层初值、比较条件和沿程选择。见[反例 42](#ce-42)。另见[高阶初值正例与内部无界对照](#auxiliary-boundedness)。 |
| <a id="eq-3-19"></a>(3.19) | 27 / 44 | 核心 · B | [固定证书](../ILeanSafeAutonomyCBF/HOCBF/Integral.lean#L66) 在每个主交集点对联合域取 $R_m$ 的上确界。[IHOCBF-007](TheoremIndex.md#ihocbf-007) 从逐点选择构造证书，[IHOCBF-008](TheoremIndex.md#ihocbf-008) 用当前域紧性取最大值。[具体最大点](#integral-witnesses)同时满足主约束与两条辅助约束。见[量词对照](#quantifiers)与[式 (3.16)](#eq-3-16)的系数限制。 |
| <a id="eq-3-20"></a>(3.20) | 27 / 44 | 示例 · B | 令 $\dot s=\nu$ 后，[完整增广行](../Examples/UnicycleIntegral.lean#L120)和印刷行仍差式 (3.14) 的同一项。[`value_eq_printed_iff`](../Examples/UnicycleIntegral.lean#L168) 给出相等条件，见[反例 41](#ce-41)。 |
| <a id="eq-3-21"></a>(3.21) | 28 / 45 | 扩展 · B | [非仿射扩展](../ILeanSafeAutonomyCBF/Dynamics/Augmentation.lean#L127)把 $u$ 并入状态。[DYN-012](TheoremIndex.md#dyn-012) 与[调用测试](../Tests/Augmentation.lean#L92)核对分量方程。相对阶、证书和安全控制合成须另给。 |

<a id="definitions"></a>

## 定义与证书

| 对象 | 页码 | 用途 · 类别 | Lean 对象及量化范围 |
| --- | --- | --- | --- |
| <a id="def-3-1"></a>定义 3.1 | 20 / 37 | 核心 · B | [`HasRelativeDegreeOn`](../ILeanSafeAutonomyCBF/Dynamics/RelativeDegree.lean#L43) 取非空区域、正阶，低于给定阶的输入行在区域上消失，给定阶的输入行逐点非零。[RD-006](TheoremIndex.md#rd-006)、[RD-008](TheoremIndex.md#rd-008) 刻画首次出现与唯一性。[RD-012](TheoremIndex.md#rd-012) 另需解留在区域内和时间集上的唯一微分等条件。结构阶数不刻画受限控制的可调范围。 |
| <a id="def-3-2"></a>定义 3.2 | 20 / 37 | 核心 · B | [`IsHOBFWith`](../ILeanSafeAutonomyCBF/HOCBF/HOBF.lean#L46) 明确各层可微性、增益定义域和交集内上层符号。[`IsHOBF`](../ILeanSafeAutonomyCBF/HOCBF/HOBF.lean#L59) 对增益取存在量词。应用时交集须使用同一组见证。 |
| <a id="def-3-3"></a>定义 3.3 | 21 / 38 | 核心 · B | [`IsBookHOCBFWith`](../ILeanSafeAutonomyCBF/HOCBF/Book.lean#L46) 检查纯导数与零水平上的印刷控制行。[`IsHOCBFWith`](../ILeanSafeAutonomyCBF/HOCBF/Basic.lean#L65) 使用全导数递推。两者均要求[公共链](../ILeanSafeAutonomyCBF/HOCBF/Basic.lean#L50)在起始半轴及全状态空间上具有统一相对阶和递推输入行条件。[HOCBF-020](TheoremIndex.md#hocbf-020)、[HOCBF-007](TheoremIndex.md#hocbf-007) 的最大值结论另需紧性。 |
| <a id="def-3-4"></a>定义 3.4 | 24 / 41 | 核心 · B | [`HasRelativeDegreeSetOn`](../ILeanSafeAutonomyCBF/Dynamics/ChannelDegree.lean#L45) 按标号方向登记每列阶数。[RD-025](TheoremIndex.md#rd-025) 说明空族的全称条件，[RD-026](TheoremIndex.md#rd-026) 从非空族证书得到区域非空，[RD-027](TheoremIndex.md#rd-027) 保证取到的阶为正。[RD-022](TheoremIndex.md#rd-022)、[RD-023](TheoremIndex.md#rd-023) 核对张成和有限非空条件下的整行阶与极值。选取部分方向时不可直接推到整行。见[空族与非空族对照](Assumptions.md#channel-family)。 |
| <a id="def-3-5"></a>定义 3.5 | 27 / 44 | 核心 · B | [`IsIHOCBF`](../ILeanSafeAutonomyCBF/HOCBF/Integral.lean#L132) 量化方向阶数、扩展与增益，核实原区域上的最大阶、阶差和重构关系。[IHOCBF-042](TheoremIndex.md#ihocbf-042) 用最大元见证及正辅助阶得到原系统最高阶直达通道。[固定证书](../ILeanSafeAutonomyCBF/HOCBF/Integral.lean#L66)保留实际系统。见[混合阶实例](../Tests/IntegralBarrier.lean#L57)。整行有效仍可能[丢列](#ce-47)。逐列使用时见[加强版](#direct-channels)。 |

<a id="theorems"></a>

## 三条定理可引用的版本

| 对象 | 页码 | 用途 · 类别 | 已证结论与原书读法的差异 |
| --- | --- | --- | --- |
| <a id="thm-3-1"></a>定理 3.1 | 20 / 37 | 核心 · B | [HOBF-009](TheoremIndex.md#hobf-009) 给有限段结论。对已有安全起点解，在增益负侧保号条件下，[HOBF-010](TheoremIndex.md#hobf-010)、[HOBF-011](TheoremIndex.md#hobf-011) 使用整条解上的末层符号。保留交集内条件时，[HOBF-013](TheoremIndex.md#hobf-013) 刻画双零接触后末个受约束层在右邻域非负的要求，[HOBF-014](TheoremIndex.md#hobf-014)、[HOBF-015](TheoremIndex.md#hobf-015) 给充分条件。[反例 34](#ce-34) 排除只用 (3.5) 的推断。另有[严格正初值推论](Assumptions.md#hobf-strict)，含[集合包含 HOBF-022](TheoremIndex.md#hobf-022)、[有限段保持 HOBF-023](TheoremIndex.md#hobf-023)、[指定斜率 HOBF-024](TheoremIndex.md#hobf-024)、[指数下界存在 HOBF-025](TheoremIndex.md#hobf-025) 和[射线保持 HOBF-026](TheoremIndex.md#hobf-026)。时间域见[存在与延拓](#continuation)。 |
| <a id="thm-3-2"></a>定理 3.2 | 22 / 39 | 核心 · B | 原书要求 Lipschitz 控制。[HOCBF-029](TheoremIndex.md#hocbf-029)、[HOCBF-030](TheoremIndex.md#hocbf-030) 对已有解使用实际递推行、初值和比较条件。[HOCBF-032](TheoremIndex.md#hocbf-032) 的等价结论另假设反馈在交集内合格。保留 (3.7) 时，[HOCBF-033](TheoremIndex.md#hocbf-033) 要求每条合格起点解全程满足印刷行且 $P_m\le R_m$，自治版见 [HOCBF-034](TheoremIndex.md#hocbf-034)。[反例 37](#ce-37) 的沿程证据针对一条解。[反例 50](#ce-50) 满足[所有合格起点解上的印刷式约束](#book-inputs-from)，仍有解越界。时间域见[存在与延拓](#continuation)。 |
| <a id="thm-3-3"></a>定理 3.3 | 27 / 44 | 核心 · B | 原书要求连续可微控制。[IHOCBF-010](TheoremIndex.md#ihocbf-010) 在主初值、增益保号、所有相应已有解全程实际决策合格时给主交集不变性。[IHOCBF-011](TheoremIndex.md#ihocbf-011)、[IHOCBF-012](TheoremIndex.md#ihocbf-012) 另加辅助全部初值和保号条件，分别给一条解和所有相应解的联合保持。投影见 [IHOCBF-013](TheoremIndex.md#ihocbf-013)，推广到全体原解须给 [IHOCBF-014](TheoremIndex.md#ihocbf-014) 的提升见证，见[逐解构造](#integral-witnesses)。时间域见[存在与延拓](#continuation)。完整辅助状态的范数界见[补充条件](#auxiliary-boundedness)。 |

<a id="book-inputs-from"></a>

### 式 (3.7) 与定理 3.2 · 所有合格起点解上的约束

原书[式 (3.6)](#eq-3-6)以固定时间下的空间 Lie 导数和纯时间导数展开。记相应左端括号为 $P_m$，实际全导数递推值为 $R_m$。[定理 3.2](#thm-3-2)要求沿 $x(t)$ 在所有 $t\ge t_0$ 选取[式 (3.7)](#eq-3-7)允许的控制。为检验更强的读法，固定同一反馈 $k$，用 [`SatisfiesBookInputsFrom`](../ILeanSafeAutonomyCBF/HOCBF/ForwardInvariance.lean#L167) 量化从初始交集出发的**每一条**已有半轴解。离开交集后仍须检查后续时刻。

| 已核实的命题 | 证据 |
| --- | --- |
| 在交集内处处通过，且有一条解始终通过，仍不足以覆盖每条合格起点解。 | [反例 37](#ce-37) 保留原结论。另从 $(1,-4)$ 出发，任意 $t>0$ 都[不满足印刷式](../Tests/Counterexamples/HOCBFOriginalScope.lean#L39)。 |
| 每个未来时刻、每个状态都通过，足以覆盖所有合格起点解。 | [HOCBF-038](TheoremIndex.md#hocbf-038) 给出推论。只改漂移项的[反例 50](#ce-50)有 $P_2(t,z,0)\ge3t$，闭环从任意时刻前向完备。 |
| 已有上述全称条件、印刷版证书和增益保号条件，若某条合格解在 $d$ 时越界，则在该解上能找到 $s\in[t_0,d]$ 使 $\psi_{m-1}<0$ 且 $R_m<0\le P_m$。 | [HOCBF-039](TheoremIndex.md#hocbf-039) 从有限段保持反推分歧。新模型另证[同一正时刻的严格分歧](../Tests/Counterexamples/HOCBFAllSolutions.lean#L224)。 |

以上检验不改变[定理 3.2 条件版](#thm-3-2)。保留印刷式时仍可用沿解比较 $P_m\le R_m$。本例在初始时刻已经违反该条件。见[详细推导](Assumptions.md#all-solutions-50)及[调用示例](LibraryUsage.md#book-inputs-from)。

<a id="continuation"></a>

### 定理 3.1–3.3 的时间域、存在与延拓

三个不变性结论都量化**已有的解**。要证明指定初值能安全运行到任意未来时刻，还要给出从该初值出发的半轴解。下表取 $a\le t\le d$，$a$ 是证书的起始时刻。有限段证明只在 $[t,d]$ 上使用实际轨迹。

| 原书 | 在给定有限段上检查什么 | Lean 验证 |
| --- | --- | --- |
| [定理 3.1](#thm-3-1) | `IsHOBFWith.mem_on` 用各层初值、增益在负侧的符号和整段末层非负。仅在交集内知道 (3.5) 不足以调用这一版本。 | [有限段保持与同初值存在合用](../Tests/Continuation.lean#L51) |
| [定理 3.2](#thm-3-2) | `HasHOCBFChain.mem_on` 使用实际闭环解、全部初值和逐层比较条件。只在最后一个受约束层为负时要求末级行非负。整段实际反馈合格是充分条件。 | [每段保持](../Examples/EscapeChain.lean#L143)与[半轴上对已有解的推论](../Tests/Continuation.lean#L65) |
| [定理 3.3](#thm-3-3) | 在同一增广解上检查联合初值、主链与辅助上下界的符号条件及实际决策。由 [IHOCBF-031](TheoremIndex.md#ihocbf-031) 保持辅助交集，[IHOCBF-032](TheoremIndex.md#ihocbf-032) 保持联合交集。 | [允许从证书起时之后开始](../Tests/Continuation.lean#L73) |

**有限段与半轴。** [DYN-014](TheoremIndex.md#dyn-014) 对同一条轨迹比较所有有限前缀与半轴。[INV-023](TheoremIndex.md#inv-023) 兼容固定集合。[INV-024](TheoremIndex.md#inv-024) 从每个有限段的不变性推出半轴不变性。反向可用 [INV-027](TheoremIndex.md#inv-027) 检查从安全初值出发的每条有限段的终点能否重启。若每个后续时刻对所有状态均完备，则 [INV-028](TheoremIndex.md#inv-028) 给出等价。

**指定初值与保留整段。** [DYN-013](TheoremIndex.md#dyn-013) 对接零时刻的前向完备性。[INV-025](TheoremIndex.md#inv-025) 把不变性与指定安全初值处的存在性合成安全解。[DYN-015](TheoremIndex.md#dyn-015) 拼接重叠处相等的解，[DYN-016](TheoremIndex.md#dyn-016) 证明延拓到整个半轴当且仅当实际终点有半轴解。[INV-026](TheoremIndex.md#inv-026) 再给出保留原段的安全延拓。

**存在性依据。** [DYN-017](TheoremIndex.md#dyn-017) 使用统一正步长。[DYN-018](TheoremIndex.md#dyn-018) 在完备空间上用完整闭环场的统一全局状态 Lipschitz 界和逐状态的时间连续性建立该步长。见[反例 49](#ce-49)、[仅替换第三个方程的正例](../Examples/CompleteChain.lean#L33)、[证明与限制](Assumptions.md#continuation)及[调用示例](LibraryUsage.md#continuation)。

<a id="auxiliary-boundedness"></a>

### 式 (3.15)、(3.17)–(3.18) 与定理 3.3 · 物理盒和完整辅助状态

原书印刷第 25–27 页（PDF 第 42–44 页）把每个辅助块的第一坐标用作原控制输入。式 (3.17) 的闭区间限制这些坐标，式 (3.18) 对上下界各建一条链。下表区分三种结论。

| 结论 | 可用依据 | 范围 |
| --- | --- | --- |
| 物理输入保持原上下界 | [反例 42](#ce-42)说明初始物理量严格在盒内仍可能缺少高阶初值。[正例](../Tests/AuxiliaryInitial.lean#L57)精确刻画双侧交集。完整初值、链与实际选择给出盒保持。 | 固定盒导出[逐坐标有界 IHOCBF-033](TheoremIndex.md#ihocbf-033)，[IHOCBF-034](TheoremIndex.md#ihocbf-034) 用于辅助解，[IHOCBF-040](TheoremIndex.md#ihocbf-040) 用于定理 3.3 的同一增广解。 |
| 完整辅助状态有界 | [DYN-019](TheoremIndex.md#dyn-019) 对接半轴像集有界。[DYN-020](TheoremIndex.md#dyn-020) 使用一个共同紧集。[DYN-021](TheoremIndex.md#dyn-021) 保持标量次水平集，[DYN-022](TheoremIndex.md#dyn-022) 另要求该集有界。 | 针对一条已有轨迹。反例 42 还给出[全状态有界却越出物理盒](../Tests/StateBoundedness.lean#L50)的情形。反方向见[反例 51](#ce-51)。 |
| 由各层值推得完整辅助状态有界 | 配对线性增益下，[IHOCBF-035](TheoremIndex.md#ihocbf-035) 给出上下两侧同层之和，[IHOCBF-036](TheoremIndex.md#ihocbf-036) 把交集写成闭盒的原像，[IHOCBF-037](TheoremIndex.md#ihocbf-037) 证明各层取值盒紧。 | 另给闭盒上的连续重构映射后，[IHOCBF-038](TheoremIndex.md#ihocbf-038) 用于留在交集内的轨迹，[IHOCBF-039](TheoremIndex.md#ihocbf-039) 由双侧链推出界，[IHOCBF-041](TheoremIndex.md#ihocbf-041) 适用于联合增广解的辅助部分。 |

[定义 3.5](#def-3-5)和[定理 3.3](#thm-3-3)的主链与联合保持条件不变。[式 (3.19)](#eq-3-19) 的上确界本身不给出实际决策或内部状态界。[式 (3.20)](#eq-3-20) 的单积分器特例没有额外的隐藏坐标，不能代表一般高阶辅助系统。见[证明与限制](Assumptions.md#auxiliary-boundedness)及[调用示例](LibraryUsage.md#auxiliary-boundedness)。

<a id="direct-channels"></a>

### 定义 3.5 的项目加强条件 · 保留指定直达通道

[整改 P1-02](Chapter3Remediation.md#p1-02) 保留原通用接口。若要让每个指定物理方向 $d_j$ 都能通过直达决策实现，在**同一个扩展**上给出[提升与逐列非退化证明](../ILeanSafeAutonomyCBF/HOCBF/DirectChannels.lean#L33)。[加强版](../ILeanSafeAutonomyCBF/HOCBF/DirectChannels.lean#L120)把这些证据和原定义的见证一起量化。这是对[定义 3.5](#def-3-5)的补充，未增加原书编号项。

| 要核实的结论 | 公开定理与边界 |
| --- | --- |
| 如何识别一个方向 | [IHOCBF-015](TheoremIndex.md#ihocbf-015) 在同一增广系统上对齐自治和时变输入行。[IHOCBF-016](TheoremIndex.md#ihocbf-016) 给出重构后的物理增量。 |
| 在哪一层首次出现 | [IHOCBF-017](TheoremIndex.md#ihocbf-017) 给出每列的增广相对阶。[IHOCBF-018](TheoremIndex.md#ihocbf-018) 给出递推行在该方向非零的充要条件。两者都需实际末级列非零的证据。 |
| 能否在允许域内改变末级值 | [IHOCBF-019](TheoremIndex.md#ihocbf-019) 区分不同扰动。[IHOCBF-020](TheoremIndex.md#ihocbf-020) 另需允许的非零步长，仍需单独检查主行。 |
| 与通用版是什么关系 | [IHOCBF-021](TheoremIndex.md#ihocbf-021) 从加强版返回通用版。反向见[反例 47](#ce-47)。同一系统的[标准嵌入](../Examples/DirectChannels.lean#L194)满足加强版。 |

上述结论均使用增广系统的实际递推。逐列非零与系数相等是两个问题，后者见[二阶核查](#direct-coefficient)。

<a id="direct-coefficient"></a>

### 式 (3.16) 与 (3.19) · 二阶直达系数

[整改 P1-03](Chapter3Remediation.md#p1-03) 核对一个标量辅助状态 $s$ 和二阶输出。对同一个实际扩展固定状态、时间和辅助输入，保留 $n=0$ 处的值，单独检验沿原漂移计算的系数能否还原实际主行。该比较不预设书中余项的具体实现。详见[推导与反例](Assumptions.md#direct-coefficient)。

| 核查问题 | 公开定理与边界 |
| --- | --- |
| 混合项从哪里来 | [IHOCBF-022](TheoremIndex.md#ihocbf-022) 展开增广漂移的一次作用。[IHOCBF-023](TheoremIndex.md#ihocbf-023) 沿直达方向求导，得到额外项 $s L_{g_n}L_{g_s}b$。 |
| 何时系数相同 | [IHOCBF-024](TheoremIndex.md#ihocbf-024) 区分零辅助状态与混合导数为零。[IHOCBF-025](TheoremIndex.md#ihocbf-025) 在含非零值的辅助集合上给出逐方向充要条件。 |
| 如何作用于同一决策 | [IHOCBF-026](TheoremIndex.md#ihocbf-026) 由二阶主链对齐递推直达行。[IHOCBF-027](TheoremIndex.md#ihocbf-027) 给出实际值与仅替换直达系数后的差。 |
| 能否把差值放入独立余项 | [IHOCBF-028](TheoremIndex.md#ihocbf-028) 要求修正项在给定非空决策集合上恒定。[IHOCBF-029](TheoremIndex.md#ihocbf-029) 在全空间等价于修正项逐方向为零。 |
| 常系数情形 | [IHOCBF-030](TheoremIndex.md#ihocbf-030) 证明短通道系数恒定足以使两值相等。[正例](../Tests/DirectCoefficient.lean#L67)还验证了联合判定一致。 |

若余项允许随 $n$ 改变，应将其中的直达贡献合并后再比较。[反例 48](#ce-48)不否定允许该依赖的读法。对一般阶，继续在[式 (3.16)](#eq-3-16)和[式 (3.19)](#eq-3-19)使用完整增广递推。

<a id="quantifiers"></a>

### 式 (3.19) 到定理 3.3 的量词核对

固定同一个扩展与增益，设增广状态 $y=(x,z)$、决策 $w=(n,\nu)$。令 $C(t)$ 为主交集，$B(t)$ 为辅助各上下界低层的交集，$J(t)=\{(x,z)\in C(t):z\in B(t)\}$。这里 $J(t)$ 仅表示联合交集。先取[决策域](../ILeanSafeAutonomyCBF/HOCBF/Integral.lean#L56) $W(t,y)$，其中含直达域和全部辅助输入条件，再用[实际主行](../ILeanSafeAutonomyCBF/HOCBF/Integral.lean#L60)筛选 $K(t,y)=\{w\in W(t,y):R_m(t,y,w)\ge0\}$。

| 问题 | 检验对象 | 结论的边界 |
| --- | --- | --- |
| 证书要求什么 | 对所有 $t\ge a$、所有 $y\in C(t)$，$\sup_{w\in W(t,y)}R_m(t,y,w)\ge0$。原方向的相对阶区域 $D$ 不限制这里的量词。 | 按主交集检查，不能只查 $J(t)$。扩展实数中空集上确界为负无穷。 |
| 有没有可行选择 | 给定 $t\ge a$ 及主交集点，当前联合域紧时可由证书得到某个 $w\in K(t,y)$ 并取到最大值。反向可在已有各链与阶数条件下由逐点见证建立证书。 | 零上确界一般可能不取到。存在一个可行决策也未指定实际控制器，参见[式 (3.19)](#eq-3-19)。 |
| 所用控制是否保持联合安全 | 对选定的增广解，从 $y(a)\in J(a)$ 出发，要求每个 $t\ge a$ 都有 $k(t,y(t))\in K(t,y(t))$，并给出主链和辅助链的比较前提。 | 这条解可用 `stays`。量化全部兼容起点解可用 `jointInvariant`。控制器光滑性不能替代实际行检查。 |
| 投影覆盖哪些原解 | `project` 投影这条联合解，给出原方程、输出安全和物理输入合法性。对固定原反馈，`forwardInvariant_of_lifts` 要求每条原安全起点解有相同状态、相同物理输入、初值兼容且全程合格的增广提升。 | [反例 43](#ce-43) 给出无法提升的初值。单条投影不推出整个原安全集前向不变。 |

这四步都不会自行产生全局解。若只有有限区间解，应引用有限段结论并单独检查延拓。报告第 16 页的丢列构造已验证，见[反例 47](#ce-47)。第 17 页的系数差异见[反例 48](#ce-48)。第 18 页的错误选择算例仍属解析复核。

<a id="integral-witnesses"></a>

### 三条定理的具体调用（P2-09）

[报告](第3章_HOCBF理论库只读审查报告_763f844.pdf)第 29 页要求用具体系统检验假设和返回值。下表的两个工程各自给出满足前提的模型。每列的三个入口都直接使用对应的公开定理。

| 对应原书 | 库内见证 | [独立下游见证](LibraryUsage.md#integral-demo) |
| --- | --- | --- |
| [式 (3.19)](#eq-3-19) | [取最大值](../Examples/CompactIntegral.lean#L163)后，从同一决策提取输入盒、主行和辅助行。[指定点](../Tests/CompactIntegral.lean#L45)的唯一最大决策为 $(1,1/2)$，主行值为 $4$。 | [取到上端点](../integration/Downstream/IntegralDemo/Model.lean#L228) $(0,1-z)$，主行值为 $1+z+x$。 |
| [定理 3.3](#thm-3-3) | [任一安全起点原解的提升](../Examples/CompactIntegral.lean#L217)并配有[显式解](../Tests/CompactIntegral.lean#L94)。[反例 43](#ce-43)中缺少这种提升。 | [固定原输入](../integration/Downstream/IntegralDemo/Model.lean#L267)为任意 $r\in[0,1]$，逐解取 $z=r$。 |
| [第 3.5 节采样执行](#sampling) | [两组投影方程](../Tests/HeldEquations.lean#L28)给出随时间变化的物理输入。切换时[辅助状态不可微](../Tests/HeldEquations.lean#L75)。 | [半开段](../integration/Downstream/IntegralDemo/Held.lean#L72)上 $\dot x=z$，首段 $z=t/2$，切换后 $\dot z=0$。 |

这些是[项目检验模型](Assumptions.md#integral-witnesses)。最大化的是障碍条件的末级值。原系统安全性的量词覆盖指定反馈下的每条安全初值解，采样段的导数则只在相应时间区间内使用。

<a id="examples"></a>

## 例与注记

| 对象 | 页码 | 用途 · 类别 | 对应证据与未覆盖范围 |
| --- | --- | --- | --- |
| <a id="ex-3-1"></a>例 3.1 | 19 / 36 | 示例 · A | 复用[例 2.1 的动力学](../Examples/AdaptiveCruiseControl.lean#L59)。[`not_cbf`](../Examples/AdaptiveCruiseControl.lean#L96)指出边界正则性失败，[`degree`](../Examples/AdaptiveCruiseControl.lean#L101)给出二阶。式 (3.2) 对输入无区分能力。常数项非负时全部允许输入都满足，负时无解。例 2.1 的[速度域](#acc-speed)单独验证。 |
| <a id="ex-3-2"></a>例 3.2 | 22 / 39 | 示例 · B | [二次初始交集](../Examples/ACCFeasibility.lean#L64)要求 $b\ge0$、$D+pb^2\ge0$，$p=1$ 时对应 (3.10)。[FND-017](TheoremIndex.md#fnd-017)、[HOCBF-037](TheoremIndex.md#hocbf-037) 给二次增益的比较路径，不假设平方函数在负侧非正。[反例 39](#ce-39)与[反例 40](#ce-40)分别检验线性和二次增益下的输入盒。 |
| <a id="ex-3-3"></a>例 3.3 | 24–25 / 41–42 | 示例 · B | [分列阶数](../Examples/UnicycleDegree.lean#L144)为 $(3,2)$ 要求正质量、非空区域避开圆心，并逐点核实 $vK\ne0$ 和 $N\ne0$，$K$ 为与航向正交的径向分量。[静止初态](../Examples/Robot.lean#L68)分列阶数退化，[整行阶数](../Examples/Robot.lean#L83)仍为 2。普通二阶行不含 $w$，不能由此断言最优控制必不转向。 |
| <a id="ex-3-4"></a>例 3.4 | 27 / 44 | 示例 · B | [积分化推力](../Examples/UnicycleIntegral.lean#L44)后保留实时 $s$，决策为 $(w,\nu)$。核对[增广阶数](../Examples/UnicycleLiftedDegree.lean#L119)和[沿解距离与推力界](../Examples/UnicycleSafety.lean#L134)，使用真实递推及辅助上下界。单位增益下，(3.14) 和 (3.20) 均须核查[差项](../Examples/UnicycleIntegral.lean#L168)，见[反例 41](#ce-41)。 |
| <a id="note-3-1"></a>注 3.1 | 20–21 / 37–38 | 核心 · B | [HOBF-007](TheoremIndex.md#hobf-007) 给增益零点。[HOBF-016](TheoremIndex.md#hobf-016)、[HOBF-017](TheoremIndex.md#hobf-017)、[HOBF-018](TheoremIndex.md#hobf-018) 把[首层障碍](../Tests/PublicAPI.lean#L75)推广到任意受约束的下一层。[HOBF-019](TheoremIndex.md#hobf-019)、[HOBF-020](TheoremIndex.md#hobf-020)、[HOBF-021](TheoremIndex.md#hobf-021) 在指定点 $b>0$ 且所需前缀可微时逐级选择正线性增益。[反例 57](#ce-57) 区分逐点与统一选择。固定同一组增益、另有 HOBF 证书与已给定解时，[HOBF-026](TheoremIndex.md#hobf-026) 才给出严格正交集的保持。 |
| <a id="note-3-2"></a>注 3.2 | 22 / 39 | 扩展 · B | [TDR-005](TheoremIndex.md#tdr-005) 连接自治相对阶。在[式 (3.8)](#eq-3-8) 的可微性及末行系数条件下，[HOCBF-017](TheoremIndex.md#hocbf-017) 核对自治递推与印刷值。时变输出配自治仿射系统的接口没有覆盖任意时变 $f(t,x),g(t,x)$ 的一般控制合成。 |
| <a id="note-3-3"></a>注 3.3 | 22 / 39 | 扩展 · B | 原文引用定义 3.2 的递推和文献 [43]。[HOCBF-013](TheoremIndex.md#hocbf-013) 给出正线性情形所用的代数等式。受控约束另见[定义 3.3](#def-3-3)。[双积分器](../Tests/HOCBFDoubleIntegrator.lean#L184)验证给定反馈和初值下的安全性。[交换增益](../Tests/LinearGainOrder.lean#L32)保留输入集，却可改变初值域。一般 ECBF 等价[尚未证明](Assumptions.md#ecbf-scope)。 |
| <a id="note-3-4"></a>注 3.4 | 28 / 45 | 扩展 · B | 式 (2.7) 经[式 (3.21)](#eq-3-21) 把原输入并入状态。给定局部 Lipschitz 原向量场和辅助仿射系统，[DYN-012](TheoremIndex.md#dyn-012) 给出同一区间上增广解与相容分量解的等价。还须另证解的存在、相对阶及可行安全反馈。 |

<a id="applications"></a>

## 应用目标与无编号主张

| 专题 | 页码 | 用途 · 类别 | 已有证据与范围决定 |
| --- | --- | --- | --- |
| <a id="ocp"></a>高阶 OCP | 22 / 39 | 扩展 · E | 例 3.2 后提出将 (2.20) 中的一阶行替换为 (3.8)。[一阶 OCP](../ILeanSafeAutonomyCBF/OptimalControl/CBF.lean#L26)及 [HQP-003](TheoremIndex.md#hqp-003)、[HQP-005](TheoremIndex.md#hqp-005) 的高阶逐点行可供复用。尚无一般高阶有限时域转换、全程可行性等价或最优性证明。 |
| <a id="acc-tracking"></a>ACC 跟踪 | 23 / 40 | 示例 · B | [平方输入积分](../Examples/ACCTracking.lean#L111)和[速度跟踪量](../Examples/ACCTracking.lean#L53)分别对应 $J=\int u^2dt$、$V=(v-24)^2$。$V$ 不约束整个状态。若半轴安全且速度有极限，[极限不超过前车速度](../Examples/ACCTracking.lean#L120)。未给原 OCP 最优解。 |
| <a id="acc-inputs"></a>ACC 输入 | 23 / 40 | 示例 · B | $v_p=13.89$，初态 $(v,z)=(20,100)$，$\delta=10$，输入盒 $[-3.924,3.924]$。[CON-016](TheoremIndex.md#con-016)、[CON-017](TheoremIndex.md#con-017)、[CON-018](TheoremIndex.md#con-018) 对应[线性](../Examples/ACCFeasibility.lean#L81)与[二次](../Examples/ACCFeasibility.lean#L105)上界。对 $u\le B$，存在可行输入当且仅当 $u_-\le\min(u_+,B)$。 |
| <a id="acc-speed"></a>ACC 正速度域 | 9、23 / 26、40 | 示例 · B | [P2-08](Chapter3Remediation.md#p2-08-evidence) 增设 $u\ge-\kappa v$。$\kappa>0$ 且初速为正时，[指数下界](../Examples/ACCSpeed.lean#L37)保证沿解严格正性。[联合可行判据](../Examples/ACCSpeedFeasibility.lean#L62)与[原参数正例](../Tests/ACCSpeed.lean#L59)同时检验两种车距行。见[反例 56](#ce-56)。 |
| <a id="robot-objective"></a>机器人目标 | 28 / 45 | 示例 · B | [实际目标](../Examples/RobotCost.lean#L28)为 $\int(w^2+s^2)dt+p\lVert x_p(t_f)-X\rVert_2$，书中 $p>0$，终端距离未平方。[精确段能量](../Examples/RobotCost.lean#L65)对变化中的推力积分。[反例 45](#ce-45) 否定若干目标的自动等价。[反例 55](#ce-55)将唯一段能量最优决策代回实际动力学。 |
| <a id="robot-limits"></a>机器人约束 | 28 / 45 | 示例 · B | [参数](../Examples/Robot.lean#L22)取 $M=1650$，$0\le v\le5$，$\lvert\phi\rvert\le0.6981$，$\lvert w\rvert\le0.3491$，$\lvert s\rvert\le3M$。核对[普通行](../Examples/RobotQP.lean#L72)、[积分行](../Examples/RobotQP.lean#L85)和[沿解物理界](../Examples/RobotLimits.lean#L82)。积分模型另需初始推力界及 $0\le v+s/M\le5$。 |
| <a id="qp"></a>逐点取优 | 28–29 / 45–46 | 核心 · B | [HQP-008](TheoremIndex.md#hqp-008) 保留辅助硬行。[HQP-013](TheoremIndex.md#hqp-013) 给 QP 表示条件。[HQP-017](TheoremIndex.md#hqp-017)、[HQP-021](TheoremIndex.md#hqp-021) 在非空紧硬可行集、连续代价等前提下处理取优，唯一性另需凸性、严格凸性与正罚权。未给反馈正则性或下一步可行性。 |
| <a id="sampling"></a>采样执行 | 23、28 / 40、45 | 核心 · B | 项目补充的 [HSD-007](TheoremIndex.md#hsd-007)、[HSD-010](TheoremIndex.md#hsd-010) 直接返回拼接状态在目标时域内分别属于主链交集、联合交集。[逐行非负](../ILeanSafeAutonomyCBF/Synthesis/HeldSafety.lean#L44)从每条裕度单独提取，结合基本输入约束后得到[逐段输入条件](LibraryUsage.md#margin-results)。见 [P3-01 两组调用](Chapter3Remediation.md#p3-01-evidence)。[HSD-008](TheoremIndex.md#hsd-008) 在半开段用实时辅助状态投影动力学，见[切换前后的两组导数](#integral-witnesses)。[HSD-011](TheoremIndex.md#hsd-011) 从正阶及联合交集提取输出安全和输入合法性。[带覆盖的投影](#covered-projection)同时确定执行段。逐采样点最优的限制见[反例 54](#held-comparison-54)。 |

<a id="source-context"></a>

### 跨章引用与记号

式 (2.5)（印刷第 8 页 / PDF 第 25 页）是通用安全约束 $b(x)\ge0$。下表保留原书的引用，列出两次使用时实际代入的函数。

| 原书位置（印刷页 / PDF 页） | 原引及具体化 | Lean 对照 |
| --- | --- | --- |
| 例 2.1、例 3.1、第 3.3 节（9、19、23 / 26、36、40） | 第 23 页的 (2.5) 取 $b=z-\delta$，得到 [(3.1)](#eq-3-1)。$\delta$ 对应例 2.1 的 $l_0$，前车常速 $v_0(t)$ 按 (2.8) 记作 $v_p$。 | [状态排列](Assumptions.md#acc)从 $(z,v)$ 换为 $(v,z)$。单位平方增益见 [(3.10)](#eq-3-10)，仿真权重见[图 3.1](#fig-3-1)。 |
| 例 3.3、例 3.4（24–25、27 / 41–42、44） | 第 25 页 (3.13) 前的 (2.5) 取 $b=\sqrt{(x-x_0)^2+(y-y_0)^2}-r$，得到 [(3.12)](#eq-3-12)。 | 在非圆心区域求导。[普通行](#eq-3-13)使用实时驱动力 $s=u_2$，[增广行](#eq-3-20)把 $s$ 作为状态，改用 $\nu=\dot s$ 决策。 |

图号、单位和角速度符号按[图示对照](#figures)与[机器人参数表](Assumptions.md#hocbf-qp)解释。

<a id="covered-projection"></a>

### 从交集成员关系到实际执行的输出安全

式 (3.3)–(3.4) 和定理 3.2–3.3 对应印刷第 20、22、27 页。第 3.5 节的仿真使用固定步长。下表把[审查报告](第3章_HOCBF理论库只读审查报告_763f844.pdf)第 13、24 页提出的边界问题作为项目补充，未增加原书编号。

| 需要的结论 | 主库入口 | 边界测试 |
| --- | --- | --- |
| 交集是否检查输出 | [HOCBF-040](TheoremIndex.md#hocbf-040) 在零阶得到全集。[HOCBF-041](TheoremIndex.md#hocbf-041)、[HOCBF-042](TheoremIndex.md#hocbf-042)、[HOCBF-043](TheoremIndex.md#hocbf-043) 在正阶分别给出逐点、任意时间集及不变交集上已有半轴解的输出不等式。 | [反例 52](#ce-52) 在覆盖半轴的时钟上调用采样裕度定理。 |
| 读数是否来自实际段 | [SD-025](TheoremIndex.md#sd-025) 给出活动段，[SD-026](TheoremIndex.md#sd-026) 证明闭段覆盖等价于逐时存在唯一半开段。[SD-027](TheoremIndex.md#sd-027) 排除段外延拓影响，[SD-028](TheoremIndex.md#sd-028) 给出标量情形的逆向判据。 | [反例 53](#ce-53) 精确覆盖 $[0,1)$，遗漏累积时刻。 |
| 怎样投影增广执行 | [HSD-012](TheoremIndex.md#hsd-012) 给出覆盖时刻所在段的两条方程，[HSD-013](TheoremIndex.md#hsd-013) 在切换时结合旧段末状态与新决策。[HSD-014](TheoremIndex.md#hsd-014) 同时返回活动段、输出安全和原输入合法性。 | [混合通道正例](../Tests/HeldProjection.lean#L39) 在整条半轴上投影，[切换检验](../Tests/HeldProjection.lean#L45)核对实时辅助状态。 |

<a id="held-comparison-54"></a>

### 采样执行补充 · 同一初态、输入盒与最优反馈

[审查报告](第3章_HOCBF理论库只读审查报告_763f844.pdf)第 23 页的候选对照已登记为[反例 54](#ce-54)。这是针对第 3.5 节采样实施的补充。双积分器沿用反例 44 的模型，原书的机器人模型另见[应用表](#applications)。

| 检验环节 | 数学条件与 Lean 证据 |
| --- | --- |
| 初态的选择 | [制动界](../Tests/Counterexamples/HeldBraking.lean#L34)排除原初态下的安全连续对照。将其两个分量减半，两种执行均从 $(7/12800,-1/40)$ 出发。 |
| 最优反馈的一致性 | [OPT-014](TheoremIndex.md#opt-014) 与 [OPT-015](TheoremIndex.md#opt-015) 分别给出标量区间上的投影最优性和正罚权唯一性。[同一 QP](../Tests/Counterexamples/HeldComparison.lean#L40) 可行时最优控制为 $\max(0,-160v-6400q)$，松弛量为零。 |
| 连续执行 | [唯一闭环解](../Tests/Counterexamples/HeldComparisonLaw.lean#L56)全程满足两层严格不等式与末级等式，控制输入[峰值](../Tests/Counterexamples/HeldComparisonFlow.lean#L47)为 $\frac32 e^{-2/3}<1$。 |
| 离散更新 | [同一反馈](../Tests/Counterexamples/HeldComparison.lean#L75)的所有采样决策均唯一最优。[段内可行性](../Tests/Counterexamples/HeldComparison.lean#L84)在 $1/80$ 秒已失效。最低位置和精确开区间见[详细推导](Assumptions.md#held-comparison-54)。 |
| 量词范围 | 该对照检验特定初态、增益和采样周期。交集内另有[末级最大值为负的状态](../Tests/Counterexamples/HeldBraking.lean#L96)，不足以宣称整域有界输入可行。 |

<a id="robot-effort-55"></a>

### 机器人首段的目标与约束（P2-06）

[审查报告](第3章_HOCBF理论库只读审查报告_763f844.pdf)第 21 页的候选已单独登记为[反例 55](#ce-55)。本试验使用第 3.5 节[机器人参数](#robot-limits)与反例 45 的第一个起点。初始推力 $1$ N、中性软行及直行保持是项目设定，未复现原书图示控制器。

| 核验 | 数学条件与 Lean 证据 |
| --- | --- |
| 初始 QP | [原可行域](../Tests/Counterexamples/RobotEffortFeasibility.lean#L45)对 $w=0$ 给出 $-2\le\nu\le4949$。精确运行能量加单位松弛平方罚的[唯一最优解](../Tests/Counterexamples/RobotEffort.lean#L25)为 $(0,-2,0)$。 |
| 实际保持 | [轨迹](../Tests/Counterexamples/RobotEffortFlow.lean#L23)满足增广和物理动力学。速度、转向、推力、障碍净距和低阶条件[独立验证](../Tests/Counterexamples/RobotEffortRows.lean#L29)。保持的决策在 $(0,1/10]$ 仅违反速度下界行。同一状态的[零变化率决策](../Tests/Counterexamples/RobotEffort.lean#L71)仍可行。 |
| 补充条件 | 对全部直行常值变化率，[整段硬约束](../Tests/Counterexamples/RobotEffortFeasibility.lean#L72)等价于 $-420/241\le\nu\le49490/11$。区间左端是同一段能量在该族上的[唯一最小点](../Tests/Counterexamples/RobotEffortFeasibility.lean#L96)。[推导和上界对照](Assumptions.md#robot-effort-55)说明单条速度判据的局限。 |

<a id="robot-symmetry"></a>

### 机器人跨段转向与目标不可达性（P2-07）

[审查报告](第3章_HOCBF理论库只读审查报告_763f844.pdf)第 22 页对应原书第 3.5 节的[机器人约束](#robot-limits)及[图 3.2–3.3](#figures)。以下条件版属于示例 B。它将原书对仿真结果的解释限定到可核验的条件，未添加原书定理编号。

| 环节 | 数学条件与 Lean 证据 |
| --- | --- |
| 采样点 | [对称状态](../Examples/RobotSymmetry.lean#L24)使增广转向系数 $vK$ 为零。状态避开圆心、软行与 $w$ 无关、非零转向严格增费且实际施加最优解时，两套 QP 都给出 $w=0$。 |
| 跨段 | [普通执行](../Examples/RobotSampled.lean#L106)保持驱动力，[增广执行](../Examples/RobotSampled.lean#L115)保持推力变化率。初始 $Y=\theta=\phi=0$ 时，全部闭段均保持该条件。拼接信号只在[时钟覆盖的时间](../Examples/RobotSampled.lean#L50)上读取。 |
| 几何界 | 从 $(5,15)$ 连续运动并在每一段避开圆障碍时，[两模型](../Examples/RobotSampled.lean#L125)均有 $x\le35$、目标距离至少 30 米。结论不要求也不推出最终停车。 |
| 非零转向正例 | [中性行和转向请求](../Tests/RobotTurn.lean#L52)给出不同的唯一最优解。第二种选择下，[首段原地旋转](../Tests/RobotSampled.lean#L83)安全且保持最优，但没有向目标前进。[数学推导](Assumptions.md#robot-symmetry)另列与反例 55 的联系。 |

<a id="figures"></a>

## 三幅图的可核验范围

图中数值曲线均属 **F**。下列证据只对应数学子问题。原书给出的求解器和采样步长不足以唯一确定控制器。[ACC 参数表](Assumptions.md#acc)与[机器人参数表](Assumptions.md#hocbf-qp)分列书中数值、按图估读值和项目选择。

印刷第 28 页末把轨迹指向图 3.3a–b。按第 29 页图题，平面轨迹见图 3.2，控制曲线见图 3.3。图 3.1 与图 3.3 的横轴分别显示至 30 秒和 20 秒，图示范围不用于推定终端条件。

| 图号 | 页码 | 读图对象 | 已证的局部结论及差异 |
| --- | --- | --- | --- |
| <a id="fig-3-1"></a>图 3.1 | 23 / 40 | ACC 上图 $b$、下图 $\psi_1$ | [初值核算](../Tests/ACC.lean#L26)给出 $b_0=90$，蓝线和红线的 $\psi_1$ 初值分别为 $83.89$ 和 $155.89$。[线性](../Examples/ACCSafety.lean#L51)和[二次](../Examples/ACCSafety.lean#L63)增益分别取 $1,0.02$。[显式反馈](../Tests/ACCTrajectory.lean#L117)为另选的连续解。[首点最优](../Examples/ACCHeldQP.lean#L129)与[首段安全](../Examples/ACCHeldQP.lean#L136)另取跟踪率和松弛罚权均为 1。该组结果只验证首个 0.1 秒段，未复现 MATLAB 曲线。 |
| <a id="fig-3-2"></a>图 3.2 | 29 / 46 | 绿色 iHOCBF、黑色 HOCBF 的平面轨迹 | [机器人设置](../Examples/Robot.lean#L33)将障碍中心按图估为 $(40,15)$，半径 5，另选初始推力 0。[首段净距](../Examples/RobotHold.lean#L114)针对给定运动。[对称性与连续避障](#robot-symmetry)给出条件不可达性，未证明全程绕行到达或普通方法必然停车。 |
| <a id="fig-3-3"></a>图 3.3 | 29 / 46 | (a) 角加速度与 (b) 线加速度 | [零转向条件](../Examples/RobotSteering.lean#L51)另需软行与转向无关、代价严格惩罚转向等条件。[另选软行](../Tests/RobotTurn.lean#L106)可在整个首段保持非零最优转向。[切向比较](../Examples/RobotQP.lean#L136)区分两种硬行。图 (a) 为 $w$（rad/s²）。图 (b) 轴标写作 $u_2(t)$，按单位与子图题读取 $s/M$（m/s²），与 $s$（N）、$\nu=\dot s$（N/s）分开。 |

<a id="limits"></a>

## D 类证据与反例的适用范围

反例 31–46 已在审查基线中验证。反例 47–51 分别为 P1-02、P1-03、P2-01、P2-02、P2-03 的新增证据。反例 52、53 对应 P2-04，反例 54 对应 P2-05，反例 55 对应 P2-06，反例 56 对应 P2-08，反例 57 对应 P2-10。第 3 章共 27 个编号反例。点击编号可直达声明，另见[假设与反例清单](Assumptions.md#relative-degree)。下表只否定中栏推断，保留右栏限定。

| 编号 | 被否定的推断 | 见证或限制 |
| --- | --- | --- |
| <a id="ce-31"></a>[反例 31](../Tests/Counterexamples/RelativeDegree.lean#L37) | 光滑输出都有有限阶 | $\dot x=1+xu$ 在零点各阶行消失。 |
| <a id="ce-32"></a>[反例 32](../Tests/Counterexamples/RelativeDegree.lean#L144) | 单点低层消失足以继续沿离域轨迹求导 | $b=x^2$ 的实际二阶导为 8，套用仿射式得到 4。 |
| <a id="ce-33"></a>[反例 33](../Tests/Counterexamples/RestrictedInputs.lean#L25) | 非零行保证允许输入能调节输出 | 输入域只含零。 |
| <a id="ce-34"></a>[反例 34](../Tests/Counterexamples/HOBF.lean#L219) | (3.5) 单独推出交集不变 | 起点为拓扑内点，仍在切触后离开。 |
| <a id="ce-35"></a>[反例 35](../Tests/HOBFChain.lean#L65) | 只检查原输出初值即可 | 中间层初值为负，末层恒零也会越界。 |
| <a id="ce-36"></a>[反例 36](../Tests/HOBFChain.lean#L116) | 任意负值延拓都支持逐层保号 | 在非负侧为恒等的增益，负侧可使 $y=-t^2$ 满足末级等式。 |
| <a id="ce-37"></a>[反例 37](../Tests/Counterexamples/HOCBF.lean#L391) | 时变印刷行通过即可保证该轨迹安全 | 交集内处处通过，且一条越界解全程通过。[原系统不满足全称条件](../Tests/Counterexamples/HOCBFOriginalScope.lean#L46)，加强版见[反例 50](#ce-50)。 |
| <a id="ce-38"></a>[反例 38](../Tests/Counterexamples/Unattained.lean#L174) | 闭输入域与非负上确界保证选择存在 | 非紧域上两种行的上确界都为零，均不取到。 |
| <a id="ce-39"></a>[反例 39](../Tests/Counterexamples/ACC.lean#L62) | 线性增益的两层初值保证输入盒内可行 | $(18.89,16)$ 处最大行值 $-0.076$。 |
| <a id="ce-40"></a>[反例 40](../Tests/Counterexamples/ACC.lean#L89) | 二次增益的两层初值保证输入盒内可行 | $(20.89,30)$ 处最大行值 $-1.656$。两个状态都不同于图 3.1 起点。 |
| <a id="ce-41"></a>[反例 41](../Tests/Counterexamples/Unicycle.lean#L57) | (3.14)、(3.20) 印刷行通过就能通过实际行 | 印刷值 $881/3125$，实际值 $-719/3125$。对应轨迹[净距至少为 1](../Tests/Counterexamples/Unicycle.lean#L158)。 |
| <a id="ce-42"></a>[反例 42](../Tests/Counterexamples/AuxiliaryBounds.lean#L251) | 物理输入严格在盒内足以初始化高阶辅助链 | 下界中间层初值失败，两侧末行通过仍越界。同一反馈的[正例](../Tests/AuxiliaryInitial.lean#L104)补齐全部初值。 |
| <a id="ce-43"></a>[反例 43](../Tests/Counterexamples/IntegralProjection.lean#L59) | 增广联合不变性自动覆盖全体原安全起点 | 有原安全起点不具备兼容增广初值。 |
| <a id="ce-44"></a>[反例 44](../Tests/Counterexamples/HeldHOCBF.lean#L126) | 每个采样点安全且最优足以保证段内安全 | 首段中点 $q=-1/6400$。该初态[无法连续避险](../Tests/Counterexamples/HeldBraking.lean#L60)，另见[反例 54](#ce-54)。 |
| <a id="ce-45"></a>[反例 45](../Tests/Counterexamples/RobotObjective.lean#L62) | 冻结推力、变化率与段能量给出相同决策 | 另有[轨迹对照](../Tests/Counterexamples/RobotObjective.lean#L191)否定从逐点最优推出带终端代价的整段最优。首段硬约束另见[反例 55](#ce-55)。 |
| <a id="ce-46"></a>[反例 46](../Tests/Counterexamples/HOCBFQP.lean#L23) | 增广主行可以替代辅助行 | $(0,2)$ 通过主行却违反辅助上界，软松弛无法修复。 |
| <a id="ce-47"></a>[反例 47](../Tests/Counterexamples/DirectChannels.lean#L55) | 通用重构和非零整行保证所有指定直达方向都保留 | [固定扩展](../Tests/Counterexamples/DirectChannels.lean#L35)的末级输入行为 $(1,0,1)$。一维直达决策下[任何扩展都无法同时提升两方向](../Tests/DirectChannels.lean#L18)。见[推导](Assumptions.md#dropped-direct-channel)。 |
| <a id="ce-48"></a>[反例 48](../Tests/Counterexamples/DirectCoefficient.lean#L75) | 余项独立于直达决策时，保留截距、改用原漂移系数必给出相同判定 | [系数](../Tests/Counterexamples/DirectCoefficient.lean#L43)为 $1$ 与 $3/2$，同一决策得到 $1/4$ 与 $-1/8$，两种[上确界](../Tests/Counterexamples/DirectCoefficient.lean#L110)在该点均为正无穷。 |
| <a id="ce-49"></a>[反例 49](../Tests/Counterexamples/HOCBFEscape.lean#L150) | 安全初值、处处合格的全局 Lipschitz 反馈和已有解的不变性足以保证全局安全解存在 | 每个逃逸前的[有限前缀](../Tests/Counterexamples/HOCBFEscape.lean#L121)均安全，但 $r'=1+r^2$ 使任意初值的[存在时长](../Tests/Counterexamples/HOCBFEscape.lean#L84)有严格上界。见[推导](Assumptions.md#finite-escape-49)。 |
| <a id="ce-50"></a>[反例 50](../Tests/Counterexamples/HOCBFAllSolutions.lean#L242) | 固定 Lipschitz 反馈沿所有合格起点解全程满足印刷式 (3.7) 就能保持交集 | 保留反例 37 的障碍、增益、输入盒和零反馈，只改漂移。[所有状态都通过](../Tests/Counterexamples/HOCBFAllSolutions.lean#L153)，但[一族半轴解](../Tests/Counterexamples/HOCBFAllSolutions.lean#L185)在同一时刻违反 $b\ge0$，含两层初值均严格为正的情形。见[推导](Assumptions.md#all-solutions-50)。 |
| <a id="ce-51"></a>[反例 51](../Tests/AuxiliaryBoundedness.lean#L121) | 高阶初值全部合格且物理盒与双侧末级约束全程满足，就能保证整个辅助状态有界 | [二阶系统](../Tests/Counterexamples/AuxiliaryUnbounded.lean#L32)中 $z=1+e^{-t}$、$w=t$。两侧各层均严格为正，物理量保持在 $[1,2]$，内部坐标无界。见[本例的充要条件](Assumptions.md#unbounded-51)。 |
| <a id="ce-52"></a>[反例 52](../Tests/Counterexamples/ZeroOrder.lean#L62) | 任意自然数阶的交集保持与末级形式行非负足以保证输出安全 | $m=0$ 时 $b=-1$ 而 $R_0=0$。[加强版](../Tests/Counterexamples/ZeroOrder.lean#L79)初始输出严格为正仍越界。两者都不满足正阶证书。 |
| <a id="ce-53"></a>[反例 53](../Tests/Counterexamples/AccumulatingSchedule.lean#L113) | 严格递增的无限时刻序列必然覆盖有限累积时刻，拼接值必然代表执行 | 时钟 $1-2^{-n}$ 的各有效闭段上状态恒为 1，$t=1$ 时可因段外延拓得到相反符号。未由此推出真实轨迹越界。 |
| <a id="ce-54"></a>[反例 54](../Tests/Counterexamples/HeldComparison.lean#L96) | 若连续最优反馈从指定初态安全，且同一反馈的每个采样点安全且最优，则零阶保持全程安全 | [同一初态对照](#held-comparison-54)中连续解严格安全，采样解在 $((4-\sqrt2)/80,(4+\sqrt2)/80)$ 上越界。未满足整段末级约束。 |
| <a id="ce-55"></a>[反例 55](../Tests/Counterexamples/RobotEffort.lean#L90) | 用精确段能量在初始 QP 取优即可保证所选决策全段满足硬约束 | [首段直行试验](#robot-effort-55)中 $\nu=-2$ 唯一最优，速度下界行在所有正时刻失效，物理速度合规，当前 QP 仍可行。 |
| <a id="ce-56"></a>[反例 56](../Tests/Counterexamples/ACCSpeed.lean#L142) | ACC 加速度合规且两种车距约束全程成立就能保持 $v>0$ | [最大制动](Assumptions.md#acc-speed-56)从 $(20,100)$ 出发，车距余量始终大于 85 米，$5000/981$ 秒时首次停车。新增速度行在[停车前](../Tests/ACCSpeed.lean#L81)就能排除该制动输入。 |
| <a id="ce-57"></a>[反例 57](../Tests/Counterexamples/InitialGains.lean#L93) | 每个正初值能选增益，就有一个正斜率使所有正初值都满足二阶非负初值条件 | [固定斜率的失效点](Assumptions.md#initial-gains-57)为 $x_0=1/(2k)$，$\psi_1=-1/2$。任意固定的 [K 类增益](../Tests/Counterexamples/InitialGains.lean#L77)也会在零附近失效。若 $x_0\ge\varepsilon>0$ 则有[统一正例](../Tests/Counterexamples/InitialGains.lean#L38)。 |

<a id="update"></a>

## 维护与验收

1. 按书页核对 40 个编号入口，保留各行锚点。增加无编号主张时列在[应用表](#applications)，不改变编号对象数、路线分母或整改分母。
2. 公开定理使用[稳定编号](TheoremIndex.md#maintenance)，并在其“来源”栏链接回本表对应行。定义、示例、测试直接指向声明。从索引页首可反查没有定理编号的[例与注记](#examples)、[图示](#figures)和[反例](#limits)。
3. 分别核查原命题、条件版、否定读法、解析候选和未复现部分。新增证明时记录实际量词、初值与时间域，更新[整改证据](Chapter3Remediation.md#update)和[入库记录](TheoremAdmission.md#verify)，保留初审 PDF。
4. 运行 `lake test` 和 `lean --run scripts/Roadmap.lean --check`。另运行[文档与架构检查](TheoremAdmission.md#evidence-checks)核对索引来源回链、声明位置和导入关系，逐行复核结论与适用范围。

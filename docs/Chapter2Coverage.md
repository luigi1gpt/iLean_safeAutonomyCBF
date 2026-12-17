# 第 2 章原书覆盖表

[项目首页](../README.md#chapter2-review) · [整改清单 P1-01](Chapter2Remediation.md#p1-01) · [范围决定](#decisions) · [公式](#formulas) · [定义与定理](#theorems) · [例、注记与专题](#remarks) · [反例与推论](#limits)

**第 2 章既定路线 19 项已验收。原书仍有尚未单独形式化的内容。** 本表核对了全部 21 个编号公式、4 个定义、2 个定理、2 个例和 3 条注记。公式与定义有重叠，按对象分别查找，不把行数换算成章完成百分比。

依据为 Xiao、Cassandras、Belta 所著 *Safe Autonomy with Control Barrier Functions* [第 2 章](https://doi.org/10.1007/978-3-031-27576-0_2)，印刷第 7–18 页，对应本地 `ref/1234978-3-031-27576-0.pdf` 第 24–35 页，封面计第 1 页。表中页码为**印刷页 / PDF 页**。首次核对使用 [54b307b](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/tree/54b307b8b6274b375af181e296288e228df42267) 的 Lean 声明和[审查报告第 5–7 页](第2章_CBF理论库只读审查报告_54b307b.pdf)。相对链接指向当前项目，历史定位见报告附录。

<a id="decisions"></a>

## 哪些内容纳入核心库

| 用途 | 范围决定 | 后续处理 |
| --- | --- | --- |
| 核心理论 | 安全集、解与不变性、标量比较、CBF 与 CLF、约束可行性、有限时域与逐点优化、给定采样执行的安全性。它们构成从系统假设到沿解结论的共同依赖。 | [P1-02](Chapter2Remediation.md#p1-02) 已补齐正则边界判据的必要性及充要条件。[P1-03](Chapter2Remediation.md#p1-03) 已补齐状态域的沿解保证。[P1-04](Chapter2Remediation.md#p1-04) 已给出有限分段执行、经典解的转换条件和两种目标的分段加和。 |
| 扩展理论 | 一般非仿射控制模型、倒数型 CBF、违反量到距离的比较、跨时刻可行性与具体事件触发保证。它们需要额外的模型、定义域或比较假设。 | 不作为现有核心定理的默认结论。[P2-01](Chapter2Remediation.md#p2-01) 已验证[误差界与紧集两种条件](Assumptions.md#violation)下的距离收敛。其余待专项立项，保留可复用的中间结果。 |
| 应用示例 | 例 2.1、2.2 的自适应巡航控制（ACC）。具体车距、速度和输入界属于实例参数。 | 第 2 章发布时两例均未单独实现。第 3 章已核对[例 2.1 的定距模型](Chapter3Coverage.md#ex-3-1)。例 2.2 采用速度相关车距，仍待单独验证。 |
| 研究背景 | 式 (2.1)–(2.3) 的优化障碍引例、随机系统的背景介绍、模型范围说明与 MPC 比较。 | 本阶段只解释其动机和限制。扩展实值优化、障碍法极限和数值求解性能需要独立的理论或实验依据，本章核心证明链没有这些依赖。 |

**覆盖类别**沿用审查报告，与用途独立。A 表示定义或命题直接对应，B 表示明确条件或收窄范围后已有对应，C 表示现有通用接口可以特化。D 只标记被反例否定的特定读法，见[下表](#limits)。E 表示缺少专门形式化，F 表示背景或当前范围外的讨论。B、C 行只承认所列条件下的成果，E 行依用途区分待实现与本阶段排除。

<a id="formulas"></a>

## 逐式核对

### §2.1–2.2　优化障碍、安全与标量比较

| 原书公式 | 页码 | 用途 · 类别 | 现有证据、假设与未覆盖部分 |
| --- | --- | --- | --- |
| (2.1) | 7 / 24 | 背景 · E | 标量约束 $x\le a$ 下最小化 $h(x)$。未建立该优化引例。式 (2.21) 的逐点问题有特定决策结构，不能直接计作本例。 |
| (2.2) | 7 / 24 | 背景 · E | 约束外的罚项为 $+\infty$，需允许扩展实值并区分最优值与最小点。当前[实值目标](../ILeanSafeAutonomyCBF/Optimization/QuadraticProgram.lean#L52)未证明这种改写等价。 |
| (2.3) | 8 / 25 | 背景 · E | 对数和倒数障碍限于 $x<a$。参数趋零时的逼近及最小点存在性均未证明，不能由固定正参数的目标代替原问题。 |
| (2.4) | 8 / 25 | 核心 · C | [`IsSolutionOn`](../ILeanSafeAutonomyCBF/Dynamics/Trajectory.lean#L20) 取 $F(t,x)=f(x)$ 即得自治情形。这里只表达解方程，未由局部 Lipschitz 性推出全局存在。 |
| (2.5) | 8 / 25 | 核心 · A | [`safeSet`](../ILeanSafeAutonomyCBF/Invariance/Basic.lean#L27) 表达 $b(x)\ge0$。光滑性在使用导数的判据中另给。 |
| (2.6) | 8 / 25 | 核心 · B | [单条解的必要性](TheoremIndex.md#inv-011)要求零水平点可微、解在右邻域安全。局部 Lipschitz 向量场、$C^1$ 障碍及严格上升方向下，边界导数非负给出[充分性](TheoremIndex.md#inv-004)。补上零水平点的半轴解后得到[自治场充要条件](TheoremIndex.md#inv-016)，[时变场](TheoremIndex.md#inv-015)还须对每个起始时刻量化。[假设与反例](Assumptions.md#nagumo)说明此处的 B 类限制。 |
| (2.7) | 9 / 26 | 扩展 · B | 已给定反馈时可把 $F(t,x)=f(x,k(t,x))$ 代入[轨迹接口](../ILeanSafeAutonomyCBF/Dynamics/Trajectory.lean#L20)。专用控制接口限于仿射系统，未提供一般非仿射的输入选择理论。 |
| (2.8) | 9 / 26 | 示例 · B | 第 3 章的 [ACC 动力学](../Examples/AdaptiveCruiseControl.lean#L59)取状态 $(v,z)$，对应 $\dot z=v_p-v,\ \dot v=u$。例 2.1 要求 $v_p,v>0$。恒正前车速度下，[P2-08](Chapter3Remediation.md#p2-08-evidence)已给出[自车速度正性充分条件](Assumptions.md#acc-speed)和[反例 56](Chapter3Coverage.md#ce-56)。 |
| (2.9) | 10 / 27 | 核心 · C | 令 $\varepsilon>0$、$\alpha(r)=\varepsilon r$。安全起点、给定闭区间解、$C^1$ 障碍和整段实际行成立时可用 [CBF-006](TheoremIndex.md#cbf-006)。标量保号见 [FND-011](TheoremIndex.md#fnd-011)。集外起点的半轴估计需在集外也验证式 (2.9)，见 [CBF-007](TheoremIndex.md#cbf-007)。 |
| (2.10) | 10 / 27 | 核心 · B | 代入 $V=-b$ 后，[FND-003](TheoremIndex.md#fnd-003) 给半轴上的标量指数上界。取正部后，[CBF-008](TheoremIndex.md#cbf-008) 给出正衰减率下违反量趋零。[误差界](TheoremIndex.md#cbf-009)或[紧集条件](TheoremIndex.md#cbf-010)可推出安全集距离趋零。分数次幂与有限进入时间界未机证。 |

### §2.3–2.4　控制仿射系统、CBF 与 CLF

| 原书公式 | 页码 | 用途 · 类别 | 现有证据、假设与未覆盖部分 |
| --- | --- | --- | --- |
| (2.11) | 11 / 28 | 核心 · B | [`ControlAffineSystem`](../ILeanSafeAutonomyCBF/Dynamics/ControlAffine.lean#L17) 给出 $f,g$ 的局部 Lipschitz 性和闭输入集 $U$。闭状态域 $X$ 作为[外部约束](Assumptions.md#state-domain)。若 $C\subseteq X$，用 [INV-017](TheoremIndex.md#inv-017) 约束从 $C$ 出发的解。若两者分别对同一闭环不变，用 [INV-002](TheoremIndex.md#inv-002) 处理交集初值。[`IsForwardComplete`](../ILeanSafeAutonomyCBF/Dynamics/Trajectory.lean#L41) 另行假设从零时刻出发的全局解存在。 |
| (2.12) | 11 / 28 | 核心 · A | [`safeSet b`](../ILeanSafeAutonomyCBF/Invariance/Basic.lean#L27) 给出 $C=\{x\mid b(x)\ge0\}$。若应用另有状态约束，参见[有界域检验](../Tests/StateDomain.lean#L54)。 |
| (2.13) | 11 / 28 | 核心 · C | [`cbfValue` 与 `safeInputs`](../ILeanSafeAutonomyCBF/CBF/Basic.lean#L38) 表达给定输入的行值与成员条件。[`IsCBFWith`](../ILeanSafeAutonomyCBF/CBF/Basic.lean#L47) 以 `EReal` 表达上确界。在安全点，[CBF-011](TheoremIndex.md#cbf-011) 从紧输入集取得最大值，[QP-008](TheoremIndex.md#qp-008) 将其用于紧盒。闭性不足，见[反例二十八](Assumptions.md#unattained-cbf)。 |
| (2.14) | 12 / 29 | 扩展 · E | 对 $b>0$ 取 $B=1/b$，考察 $\dot B-\gamma/B\le0$。可复用 [Lie 导数](../ILeanSafeAutonomyCBF/Dynamics/LieDerivative.lean#L18)，正域上的倒数求导和不等式尚未专证。 |
| (2.15) | 12 / 29 | 扩展 · E | 在正域乘以 $b^2$ 可手算出 $\dot b+\gamma b^3\ge0$。待证该等价及其适用域。$\gamma>0$ 时立方函数在整个非负半轴上不满足统一 Lipschitz 界，不能直接套用半轴上的 [`IsClassKFor`](../ILeanSafeAutonomyCBF/CBF/Basic.lean#L24)。 |
| (2.16) | 13 / 30 | 核心 · C | [`clfValue` 与 `clfInputs`](../ILeanSafeAutonomyCBF/CLF/Basic.lean#L24) 检查实际输入。[`IsCLFWith`](../ILeanSafeAutonomyCBF/CLF/Basic.lean#L33) 用 `EReal` 下确界。[CLF-005](TheoremIndex.md#clf-005) 在紧输入集上取得最小值。一般闭集上可能没有满足指定下降率的输入，见[反例二十九](Assumptions.md#unattained-clf)。 |

### §2.5　最优控制与逐点决策

| 原书公式 | 页码 | 用途 · 类别 | 现有证据、假设与未覆盖部分 |
| --- | --- | --- | --- |
| (2.17) | 14 / 31 | 核心 · B | [`OCP.cost`](../ILeanSafeAutonomyCBF/OptimalControl/Problem.lean#L47) 为运行代价积分加终端距离平方罚项。固定初值与 $T>0$，终端不强制等于目标。经典最优性只在可积可行域上比较。[反例十五](../Tests/Counterexamples/OptimalRelaxation.lean#L354)给出包含终端项的严格代价差。[分段加和](TheoremIndex.md#ocp-023)只计一次终端项，转换为经典执行须[匹配速度](TheoremIndex.md#ocp-018)。 |
| (2.18) | 14 / 31 | 核心 · A | [`OCP.Feasible`](../ILeanSafeAutonomyCBF/OptimalControl/Problem.lean#L61) 对整个 $[0,T]$ 要求安全，含两个端点。原问题可行必有安全初值，见 [OCP-002](TheoremIndex.md#ocp-002)。[有限分段版本](TheoremIndex.md#ocp-015)复用 SD-010 将安全性传到终点。 |
| (2.19) | 14 / 31 | 核心 · C | [`InputBox`](../ILeanSafeAutonomyCBF/Constraints/InputBox.lean#L15) 用连续线性泛函表示分量界。[`euclidean`](../ILeanSafeAutonomyCBF/Constraints/InputBox.lean#L46) 恢复有限维欧氏输入盒，[CON-015](TheoremIndex.md#con-015) 给出紧性。一般坐标未必分离点。 |
| (2.20) | 15 / 32 | 核心 · B | [`OCP.CBFData`](../ILeanSafeAutonomyCBF/OptimalControl/CBF.lean#L26) 给出 K 类见证与正定目标二次型。代价用松弛平方积分替换终端罚项，同一输入满足硬 CBF 行和软 CLF 行。完整 CBF、硬 CLF 证书另验。[反例十五](../Tests/Counterexamples/OptimalRelaxation.lean#L360)给出含松弛罚项的严格代价差。[OCP-006](TheoremIndex.md#ocp-006) 只消去自由松弛。分段接口分别检查[活动段两行](TheoremIndex.md#ocp-020)、[代价可积性](TheoremIndex.md#ocp-024)和[加和](TheoremIndex.md#ocp-025)。 |
| (2.21) | 16 / 33 | 核心 · C | [`pointwise`](../ILeanSafeAutonomyCBF/Synthesis/CBFQP.lean#L27) 实例化 [`PointProblem`](../ILeanSafeAutonomyCBF/Optimization/QuadraticProgram.lean#L40)。[QP-006](TheoremIndex.md#qp-006) 证明可行域凸。[QP-007](TheoremIndex.md#qp-007) 的二次规划表示还需有限维、有限坐标及二次目标。最小点存在、唯一及反馈正则性分别核对。[反例十五](../Tests/Counterexamples/OptimalRelaxation.lean#L366)否定逐点唯一最优必然推出任一有限时域问题的全程最优。[反例三十](Assumptions.md#jumping-feedback)在每个状态满足 QP-010，但不满足 FB-002 的控制律正则性前提。 |

<a id="theorems"></a>

## 定义与定理的实际版本

| 原书对象 | 页码 | 用途 · 类别 | 已有 Lean 版本与调用边界 |
| --- | --- | --- | --- |
| 定义 2.1 | 11 / 28 | 核心 · A | [`IsClassK`](../ILeanSafeAutonomyCBF/Foundations/ClassK.lean#L22) 与 [`IsExtendedClassK`](../ILeanSafeAutonomyCBF/Foundations/ClassK.lean#L27) 均使用含零区间。普通类在 $[0,a)$ 上 Lipschitz、严格递增且零点取零。扩展类在 $[-b,a)$ 上严格递增且零点取零。[FND-001](TheoremIndex.md#fnd-001) 限制为普通类时另需 Lipschitz 界。一般集合上的 `ClassKOn` 见[零点条件](Assumptions.md#class-k-zero)。 |
| 定义 2.2 | 11 / 28 | 核心 · B | [`IsForwardInvariant`](../ILeanSafeAutonomyCBF/Invariance/Basic.lean#L16) 对固定向量场的每条已有全局解量化。安全初值有全局安全解还需完备性，见 [INV-001](TheoremIndex.md#inv-001)。有限区间解另用 [`IsForwardInvariantOn`](../ILeanSafeAutonomyCBF/Invariance/Interval.lean#L22)。 |
| 定义 2.3 | 11 / 28 | 核心 · C | [`IsCBFWith`、`IsCBF`](../ILeanSafeAutonomyCBF/CBF/Basic.lean#L47) 区分固定与存在量化的 $\alpha$。要求 $b$ 为 $C^1$、K 类定义域覆盖安全值域、式 (2.13) 在安全集成立及零水平点 $L_gb\ne0$。可使用非负半轴。完整证书和安全输入集为空可以同时成立，见[证书测试](../Tests/Counterexamples/Unattained.lean#L95)。 |
| 定理 2.1 | 13 / 30 | 核心 · B | [CBF-001](TheoremIndex.md#cbf-001) 要求时间与状态联合局部 Lipschitz 的反馈，[CBF-002](TheoremIndex.md#cbf-002) 要求非负半轴上 Lipschitz 的时间输入。二者均在每个非负时刻、每个安全状态检查实际输入属于允许集并满足行约束。 |
| 定义 2.4 | 13 / 30 | 核心 · C | [`IsCLFWith`、`IsCLF`](../ILeanSafeAutonomyCBF/CLF/Basic.lean#L33) 保留原点目标、三个正常数、全状态二次界和式 (2.16) 的下确界条件。推广至实赋范空间。见[全状态证书与负状态不可行](../Tests/Counterexamples/Unattained.lean#L119)及[常目标松弛跟踪](#limits)。 |
| 定理 2.2 | 14 / 31 | 核心 · B | 给定解用 [CLF-003](TheoremIndex.md#clf-003)、[CLF-004](TheoremIndex.md#clf-004)，对 $t\ge t_0$ 得到增益 $\sqrt{c_2/c_1}$、速率 $c_3/2$ 的范数界。[CLF-001](TheoremIndex.md#clf-001) 要求实际反馈在所有状态满足硬下降行，[CLF-002](TheoremIndex.md#clf-002) 要求时间输入沿每条解满足。估计不产生解。 |

<a id="remarks"></a>

## 例、注记与第 2.5 节专题

| 原书对象 | 页码 | 用途 · 类别 | 现有证据、验收目标或保留理由 |
| --- | --- | --- | --- |
| 例 2.1 | 9–10 / 26–27 | 示例 · B | [定距输出沿解求导](../Examples/AdaptiveCruiseControl.lean#L128)得到 $v_p-v$。[一阶输入行](../Examples/AdaptiveCruiseControl.lean#L73)在边界也为零。第 3 章以 $\delta=\ell_0$ 复用这一实例，见[式 (3.1)](Chapter3Coverage.md#eq-3-1)。 |
| 注 2.1 | 12 / 29 | 核心 · B | [`IsCBFWith` 与 `IsCBF`](../ILeanSafeAutonomyCBF/CBF/Basic.lean#L47) 区分给定见证与存在某个见证。仅给出候选函数 $b$ 不提供任一证书。自动寻找 $\alpha$ 和扰动鲁棒性留作扩展。 |
| 例 2.2 | 12–13 / 29–30 | 示例 · E | 速度相关车距 $b=z-1.8v-\ell_0$ 的待验收行是 $v_p-v-1.8u+\alpha(b)\ge0$。除推导行以外，还应区分无界输入解与加入输入盒后的可行性。 |
| 原 OCP 问题框 | 14 / 31 | 核心 · B | [`OCP.IsOptimal`](../ILeanSafeAutonomyCBF/OptimalControl/Problem.lean#L68) 给出在可积可行域内取到最小值的定义。[具体见证](../Tests/OptimalControl.lean)只说明特例，不提供一般存在性。 |
| 注 2.2 | 15 / 32 | 背景 · F | 固定时域、运行代价只依赖控制的范数、仿射系统等限制由 [`OCP`](../ILeanSafeAutonomyCBF/OptimalControl/Problem.lean#L25) 体现。若 $L_g b(x)=0$，该点的[一阶 CBF 约束](../ILeanSafeAutonomyCBF/CBF/Basic.lean#L42)与输入 $u$ 无关。当 $L_f b(x)+\alpha(b(x))\ge 0$ 时，所有允许输入均满足这一约束，否则没有允许输入满足它。暂不推广到自由终止时间。 |
| §2.5.1 的可行性推论 | 15–16 / 32–33 | 核心 · B | 假设初值安全，且对所有 $r<0$ 有 $\alpha(r)\le0$。[OCP-007](TheoremIndex.md#ocp-007) 将式 (2.20) 的可行轨迹转为原问题的同一可行轨迹。[OCP-008](TheoremIndex.md#ocp-008) 给出问题层面的蕴涵。[OCP-009](TheoremIndex.md#ocp-009) 刻画逆向所需的额外条件，即至少一条原可行轨迹满足全程 CBF 行。 |
| 注 2.3 | 16–17 / 33–34 | 背景 · F | 对 MPC 的视野、复杂度、可行性与计算量的比较依赖问题和求解器。未验证一般性能排序、数值误差或近优界。 |
| §2.5.2 | 17 / 34 | 核心 · B | [CON-002](TheoremIndex.md#con-002) 核对共同输入。[SD-019](TheoremIndex.md#sd-019)、[SD-020](TheoremIndex.md#sd-020) 以给定保持执行和时间覆盖为前提，另需整段行，或段首裕度与下降界。未证明下一次求解必可行。 |
| §2.5.3 | 17–18 / 34–35 | 扩展 · B | [SD-001](TheoremIndex.md#sd-001)、[SD-005](TheoremIndex.md#sd-005) 已覆盖正周期发散、一般时刻列的半轴覆盖与发散等价。[SD-018](TheoremIndex.md#sd-018) 给出半开段的实际保持方程。由具体事件规则导出时间覆盖或正驻留时间尚待专证。 |

<a id="limits"></a>

## 反例否定的读法与项目推论

D 类用于下列**具体推断**。表中编号来自[项目反例清单](Assumptions.md)。原书第 17 页本就提示采样间风险。项目反例与这项提醒一致。

| 被排除的推断 | 项目证据 | 可用的结论 |
| --- | --- | --- |
| 仅在某条轨迹尚安全时检查即可保安全，或只要 CLF 下确界合格就能对任意输入保证下降 | [反例一](Assumptions.md#thm21)、[反例二](Assumptions.md#thm22) | 按定理 2.1、2.2 的不同量词检查实际输入。 |
| 只在交集上检查两行就能保持交集，或松弛可行就有硬下降证书 | [反例三](Assumptions.md#intersection)、[反例四](Assumptions.md#relaxation) | [INV-002](TheoremIndex.md#inv-002) 要求同一闭环分别保持两个集合。松弛与硬下降分开验证。 |
| 各行分别可行即有共同输入，或原问题与式 (2.20) 的可行性无条件等价 | [反例五](Assumptions.md#joint)、[反例六至九](Assumptions.md#ocp) | 分开核对初值、负侧延拓、全程行和解能否延拓。反例七具备 CBF 证书，但缺少前向完备性。 |
| 松弛可修复硬行冲突，或严格递增的代价足以确保唯一最小点 | [反例十至十二](Assumptions.md#pointwise) | [QP-009](TheoremIndex.md#qp-009) 需可行、紧输入盒和连续控制代价。[QP-010](TheoremIndex.md#qp-010) 在实内积空间平方代价、正罚权等条件下给出唯一性。 |
| 有界松弛或逐点唯一最优足以推出渐近跟踪 | [反例十三至十五](Assumptions.md#feedback) | [FB-002](TheoremIndex.md#fb-002) 的安全结论另需 CBF 证书与局部 Lipschitz 反馈。给定安全初值和全局解，[FB-006](TheoremIndex.md#fb-006) 在二次下界和松弛上界下给误差上极限，[FB-007](TheoremIndex.md#fb-007) 在有限维且沿解松弛趋零时给渐近跟踪。有限区间估计须有 $a\le t$，见 [P2-04](Chapter2Remediation.md#p2-04)。 |
| 全局解安全就覆盖所有有限解，检查每个样本就有段内安全，或严格递增时刻列必覆盖半轴 | [反例十六至十九](Assumptions.md#sampled) | 需要分别检查延拓、整段证据和时间覆盖。[SD-010](TheoremIndex.md#sd-010) 只需有限前缀证据，SD-019、020 则对所有段量化。 |
| 任意光滑表示的边界导数非负都足以保安全，或从零时刻安全即可推出时变场在所有时刻的边界条件 | [退化表示](../Tests/Counterexamples/DegenerateBoundary.lean#L48)、[时变重启](../Tests/Counterexamples/InitialTime.lean#L70) | 充分性检查正则性。必要性检查相应时刻、相应初值的解是否存在，见[反例十六的补充](../Tests/Interval.lean#L93)。 |
| 合规输入保持 $C$ 即可保证 $X$，或 $C\subseteq X$ 且 $C$ 不变就能推出 $X$ 不变 | [反例二十二](../Tests/Counterexamples/StateDomain.lean#L45)、[反例二十三](../Tests/StateDomain.lean#L70) | 额外核对集合关系和初值。即使存在不变子集，仍须分别分析从 $X\setminus C$ 出发的状态。 |
| 分段满足两行与输入盒、全程安全连续且代价可积，就能把同一轨迹用作经典解 | [反例二十四](../Tests/Counterexamples/Piecewise.lean#L171) | 逐个检查[内部切换速度](TheoremIndex.md#ocp-018)。另一条轨迹仍可能使两种经典问题可行。 |
| 只要 $[a,t]$ 包含于解的时间域且松弛有上界，就可沿任意方向使用函数值界和跟踪误差界 | [反例二十五](../Tests/Counterexamples/ReversedInterval.lean#L63) | [RCLF-003](TheoremIndex.md#rclf-003) 与 [RCLF-006](TheoremIndex.md#rclf-006) 均要求 $a\le t$。当 $t<a$ 时，`Icc a t` 为空集。 |
| 式 (2.9) 的线性衰减使集外轨迹到安全集或其边界的距离趋零 | [反例二十六](../Tests/Counterexamples/BarrierDistance.lean#L90) | 两个欧氏距离均恒为一。由违反量衰减进一步推得集合吸引可用 [CBF-009](TheoremIndex.md#cbf-009) 或 [CBF-010](TheoremIndex.md#cbf-010)。 |
| 距离指数趋零保证有限时间进入 | [反例二十七](../Tests/Counterexamples/AsymptoticEntry.lean#L65) | 即使违反量等于距离且轨迹留在紧集内，也可能在每个有限时刻都不安全。另见[更强的导数条件](Assumptions.md#asymptotic-entry)。 |
| 闭输入集上，定义 2.3 的上确界条件保证存在安全输入 | [反例二十八](../Tests/Counterexamples/Unattained.lean#L95) | 即使边界正则，上确界零也可能不可达。在紧输入集上可用 [CBF-011](TheoremIndex.md#cbf-011)。 |
| 闭输入集上，定义 2.4 的下确界条件保证每个状态都有硬 CLF 输入 | [反例二十九](../Tests/Counterexamples/Unattained.lean#L119) | 负状态的所有行值都严格为正。紧集取值见 [CLF-005](TheoremIndex.md#clf-005)，两行联合可行性另证。 |
| 紧输入盒、严格凸代价和逐点唯一最优性足以保证最优反馈连续 | [反例三十](../Tests/Counterexamples/JumpingFeedback.lean#L255) | 每个可行反馈都在安全集内跳变。[FB-001](TheoremIndex.md#fb-001) 只给可行性。[FB-002](TheoremIndex.md#fb-002) 另需局部 Lipschitz 条件。此例的[实际闭环仍安全](../Tests/Counterexamples/JumpingFeedback.lean#L271)。 |

**证据边界**　[单积分器精确周期界](../Examples/SampledIntegrator.lean#L180)已迁入可导入示例。它只适用于无输入限幅、单位负反馈增益的周期采样模型，见[量词与限制](Assumptions.md#sampled-integrator)。报告基线有 19 个编号反例。第 21 页临时检验中的退化边界例已转为反例二十。项目另增时变重启反例二十一。第 9 页的状态域推导已转为反例二十二，另增检验初值范围的反例二十三。第 14 页折点推导与不可微性检验已纳入反例二十四。第 13 页反向时间例已纳入反例二十五。第 8 页关于集合吸引和进入时刻的两段手算已转为反例二十六、二十七。第 9 页的闭非紧输入集、系统代入与两条证书已纳入反例二十八、二十九。第 12 页的跳变例已通过控制仿射系统和完整的式 (2.21) 接口验证，见反例三十。第 13 页的积分手算已在[反例十五](Assumptions.md#horizon-cost)中机证。其余未入库的临时检验不计入覆盖。以后新增对应证明时，依[整改更新规则](Chapter2Remediation.md#update)补上正式声明、前提与可复现证据，同时保留原始报告。

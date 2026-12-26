# 第 6 章逐式核查 · 自适应控制障碍函数

[v0.6.0 发布验证](Release.md#v0-6-0) · [最终复审](Chapter6Remediation.md#final-review) · [路线 10](BookMap.md#step-10) · [审查整改](Chapter6Remediation.md) · [图 6.2–6.3](#pacbf-figures) · [图 6.8–6.10](#racbf-figures) · [两种检验域](#pacbf-safe-domain) · [反例 129](Assumptions.md#pacbf-129) · [两种激活](#sampled-activation) · [反例 130](Assumptions.md#pacbf-130) · [递归条件](#sampled-recursion) · [保持裕量](#hold-margin) · [反例 131](Assumptions.md#pacbf-131) · [PACBF 定义](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean) · [反例 118](Assumptions.md#pacbf-118) · [使用指南](LibraryUsage.md#pacbf) · [编号登记](TheoremChapters.tsv) · [定理 6.2](#theorem62) · [例 6.2 与式 (6.15)](#sacc62) · [定理 6.3](#theorem63) · [备注 6.3](#remark63) · [定义 6.2](#racbf-definition) · [定理 6.4](#racbf-safety) · [反例 125](#racbf-125) · [备注 6.4](#racbf-adapt) · [第 6.3.1 节](#tracking631) · [逐点判据](#program631) · [反例 126](#racbf-126) · [备注 6.5](#target631) · [备注 6.6](#noise631) · [第 6.3.2 节](#projection632) · [反例 127](#adaptive-127) · [轨迹](#trajectory632) · [递归迁移](#recursion632) · [维数](#dimension632) · [混合模型](#hybrid632) · [第 6.3.3 节](#acc633) · [反例 128](Assumptions.md#racbf-128) · [300 步](#execution633) · [最优递归](#optimal633) · [两行联合保持](#joint-hold) · [反例 132](Assumptions.md#racbf-132) · [物理安全投影](#pacbf-process) · [反例 133](Assumptions.md#pacbf-133) · [全时安全解](#adaptive-existence) · [反例 134](Assumptions.md#racbf-134) · [持续饱和与切换](#pacbf-retarget) · [反例 135](Assumptions.md#pacbf-135) · [内部收敛](#tracking-convergence) · [反例 136](Assumptions.md#pacbf-136) · [反例 137](Assumptions.md#racbf-137) · [冻结最优解存在](#pacbf-attainment) · [反例 138](Assumptions.md#pacbf-138) · [反馈正则性](#racbf-feedback) · [反例 139](Assumptions.md#racbf-139) · [实际执行与指令](#execution) · [反例 140](Assumptions.md#pacbf-140) · [反例 141](Assumptions.md#pacbf-141) · [高阶边界](#adaptive-boundary) · [反例 142](Assumptions.md#adaptive-142) · [全域冻结门槛](#racbf-threshold) · [反例 143](Assumptions.md#racbf-143) · [后继可行性](#racbf-exit) · [反例 144](Assumptions.md#racbf-144)

**定理 6.1**　定理 6.1 的条件版已通过 Lean 4。给定一条增广解，主链与辅助链初值齐全、递推确实表示沿解导数、负侧增益符号正确，并且同一对控制逐时满足真实约束且末权重非负时，原障碍和全部受约束层保持非负。末权重可以取零。对原书展开式另须核对余项和输入系数，或证明执行行沿实际解不超过真实末行。

**定理 6.2**　物理严格安全、所有受约束层的严格正性、存在可行罚权和给定罚权可行是不同命题。本节给出[四种条件版](#theorem62)和[反例 119–121](Assumptions.md#pacbf-119)，并在[例 6.2](#sacc62)中构造一条满足辅助动力学的罚权轨迹。

**定理 6.3**　冻结程序有精确的[可行判据](#program63)。对执行行激活的采样读法，[反例 122](Assumptions.md#pacbf-122) 否定仅凭提前激活保证后继可行的推论。[反例 130](Assumptions.md#pacbf-130) 进一步覆盖同一采样点的两种激活。给出[定理 6.3 的有限步条件版](#theorem63)并用[反例 123](Assumptions.md#pacbf-123)检查目标调小后的后继。[反例 135](Assumptions.md#pacbf-135) 补足持续最优饱和的情形，并分别核对实际保持与连续重求解。

**第 6.2.3 节**　[式 (6.23) 与反例 124](#acc-force)区分采样点与整段的输入合法性。复用反例 121 给出[有限时间恢复判据](#acc-recovery)，再验证[双通道扰动](#acc-robust)下[300 个保持段的实际执行](#acc-policy)。[反例 141](Assumptions.md#pacbf-141)说明换用其他辅助输入时为何要重验。

**第 6.3 节**　[定义 6.2](#racbf-definition)区分联合上确界和实际执行条件。[定理 6.4](#racbf-safety)分别证明主链交集不变与物理安全的条件版。[反例 125](#racbf-125)检验辅助高阶初值，[备注 6.4](#racbf-adapt)给出消去辅助控制后的物理输入判据。

**第 6.3.1 节**　[跟踪误差](#tracking631)、[式 (6.33)](#program631)、[最优解实取](#geometry631)和[保持段的递归条件](#recursion631)分开验收。[反例 126](#racbf-126)检验逐点最优无法延续的边界。[反例 139](Assumptions.md#racbf-139)与[投影正例](#racbf-feedback)检验最优决策随状态的变化。

**第 6.3.2 节**　区分[物理输入投影](#projection632)、[轨迹接受](#trajectory632)和[递归可行性](#recursion632)，另核对[维数与计算成本](#dimension632)。[一阶混合模型](#hybrid632)为项目扩展。[反例 140](Assumptions.md#pacbf-140)检验端点递归到[实际执行](#execution)的条件。[反例 142](Assumptions.md#adaptive-142)检验末权系数为零时的[辅助输入上限](#adaptive-boundary)。

**第 6.3.3 节**　[物理力投影](#projection633)区分双链可行和物理安全。[全域冻结判据](#racbf-threshold)说明制动力界能否覆盖全部双链合格状态。[后继检验](#racbf-exit)跟踪一次保持后重新选取输入的能力。全幅扰动下给出[两条初值门槛](#robust633)、[修正反馈](#execution633)和[最优执行条件](#optimal633)。

八批均以 `v0.5.0` 为稳定基线。定义 6.1 与定理 6.1 从 `6ac98b7` 开始，第 6.2.1 节从 `f09dd16` 开始，第 6.2.2 节从 `821b394` 开始，第 6.2.3 节从 `312be37` 开始，第 6.3 节从 `369d497` 开始，第 6.3.1 节从 `24847d5` 开始，第 6.3.2 节从 `e521d4a` 开始，第 6.3.3 节从 `182e6e7` 开始，止于 RACBF 的 ACC 案例。按参考书 PDF 页序计数，封面为第 1 页。传统参数估计仅作背景。

| 书页 | PDF 页 | 对象 | 本批证据 |
| --- | --- | --- | --- |
| 73–75 | 89–91 | 引言、例 6.1、式 (6.1)–(6.5) | [简化 ACC 与常数罚权](#acc) |
| 75 | 91 | 式 (6.6) | [非负时变权重的比较](#weights) |
| 75–76 | 91–92 | 式 (6.7)–(6.11) | [增广、辅助高阶初值与共同决策](#initial) |
| 76–77 | 92–93 | 定义 6.1、式 (6.12) | [证书、上确界与实取](#selection) |
| 77 | 93 | 式 (6.12)–(6.14) | [漂移余项、输入行与末层权重](#rows) |
| 77–78 | 93–94 | 定理 6.1、证明及备注 | [有限区间、前向不变性与投影](#safety)、[全时解存在](#adaptive-existence) |
| 78–79 | 94–95 | 第 6.2.1 节、定理 6.2 | [严格保持、必要性和选权](#theorem62) |
| 80 | 96 | 例 6.2、式 (6.15) | [联合输入判据与动态辅助轨迹](#sacc62) |
| 80 | 96 | 式 (6.16)–(6.17) | [物理积分问题与时变输入盒](#objective63) |
| 81 | 97 | 式 (6.18)–(6.20) | [辅助行、跟踪与松弛](#tracking63) · [内部收敛](#tracking-convergence) · [通道方向](#pacbf-attainment) |
| 82 | 98 | 式 (6.21)–(6.22) | [归一化和最优性](#objective63)、[冻结程序](#program63)、[物理安全过程投影](#pacbf-process)、[最小值实取](#pacbf-attainment) |
| 82–83 | 98–99 | 定理 6.3、备注 6.3 | [递归可行性](#theorem63)、[目标与噪声](#remark63)、[持续饱和与切换](#pacbf-retarget) |
| 83–84 | 99–100 | ACC、式 (6.23)、图 6.1 | [物理力、增广模型与归一化](#acc-force) |
| 85–86 | 101–102 | 图 6.2–6.5 | [道路图例与坐标](#pacbf-figures)、[双通道扰动与逐点可行性](#acc-robust)、[30 秒执行](#acc-policy) |
| 87 | 103 | 一级负值后的恢复 | [反例 121 的复用与精确条件](#acc-recovery) |
| 87–89 | 103–105 | 式 (6.24)–(6.30)、定义 6.2 | [双链与输入选择](#racbf-definition) |
| 89 | 105 | 定理 6.4 | [前向不变性](#racbf-safety)、[物理安全与反例 125](#racbf-125)、[全时执行](#adaptive-existence) |
| 89 | 105 | 备注 6.4 | [辅助输入消元与增益比较](#racbf-adapt) |
| 89–90 | 105–106 | 辅助正规形与式 (6.31)–(6.32) | [误差、退化和收敛](#tracking631) · [沿解求导](#tracking-convergence) |
| 90 | 106 | 备注 6.5 | [参考值与后继可行性](#target631) |
| 90 | 106 | 式 (6.33) | [时域与冻结问题](#program631)、[二次形式和最优解](#geometry631)、[反例 126](#racbf-126) |
| 90 | 106 | 备注 6.6 | [正预留量及扰动损失](#noise631) |
| 91 | 107 | 第 6.3.2 节 | [两种自适应方法的理论比较](#projection632)、[反例 127](#adaptive-127)与[混合约束](#hybrid632) |
| 91–94 | 107–110 | 第 6.3.3 节 | [RACBF-ACC](#acc633)、[图 6.6–6.10](#execution633)、[实验参数对照](#racbf-figures)、[反例 128](Assumptions.md#racbf-128)与[最优递归](#optimal633) |

<a id="acc"></a>

## 例 6.1 · 罚权和初值回答不同问题

[模型](../Examples/PACBFCruise.lean#L27)取 $b=z-l_p$、$v_r=v_p-v$，于是 $\dot b=v_r$、$\dot v_r=-u$。输入盒为 $[u_{\min},u_{\max}]$。[式 (6.4)](../Examples/PACBFCruise.lean#L35) 的残差为 $-u+2v_r+b$。[式 (6.5)](../Examples/PACBFCruise.lean#L42) 把两个增益都乘同一常数 $p$，得到 $-u+2pv_r+p^2b$。

对给定 $b\ge0$、$u_{\min}<0$、$u_{\min}\le u_{\max}$，[小罚权定理](../Examples/PACBFCruise.lean#L51)取 $\varepsilon=-u_{\min}/(2(|v_r|+1))$。任意 $0<p\le\varepsilon$ 均可用 $u=u_{\min}$ 满足该点末行。但在 [$(v,z)=(2,2)$ 的样例](../Tests/PACBFCruise.lean#L16) 中，$v_p=l_p=1$、$p=1/4$ 时 $\psi_1=-3/4$。这一步不保证新交集的初值，更不保证未来每个采样点都有解。

<a id="weights"></a>

## 式 (6.6) · 零权与切换

书中 $p_{j+1},\alpha_{j+1}$ 在 Lean 内用下标 `j` 表示，$\psi_0=b$。沿解有

$$
y_{j+1}=\dot y_j+p_{j+1}(t)\alpha_{j+1}(y_j).
$$

若 $y_{j+1}\ge0$ 且 $y_j<0$，非负罚权和增益在负侧的非正延拓给出 $\dot y_j\ge0$。[PACBF-001](TheoremIndex.md#pacbf-001) 应用[闭段标量比较引理](../ILeanSafeAutonomyCBF/Foundations/Nonnegative.lean#L18)，结合初值排除负值。[PACBF-002](TheoremIndex.md#pacbf-002) 从第 $m$ 层倒推至第 0 层。整个论证无须除以罚权，也不把一条轨迹强行分成“始终严格正”和“恒为零”两种。

[脉冲样例](../Tests/PACBFWeights.lean#L54)验证末权重零、正、零之间的切换。标量层只使用逐点符号，更低阶的动态罚权若进入下一次求导，仍需满足[递推正则性](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L137)。普通 Class K 只约束非负侧，[负侧条件](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L142)单列为充分假设。

<a id="initial"></a>

## 式 (6.7)–(6.11) · 增广状态与辅助初值

[数据](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L27)将原系统记为 $S$，全部辅助块组成 $A$，联合状态为 $y=(x,\Pi)$。书中第 $i$ 块有 $m-i$ 个状态和一个输入，$i=1,\ldots,m-1$。标准实现可取这些块的积空间，共 $m(m-1)/2$ 个辅助坐标。Lean 允许一般实赋范空间，用各输出及其相对阶证书表达所需性质，不从坐标数量推断相对阶。[联合系统](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L41)复用已有增广接口，直通映射取恒等、回注映射取零。末权重 $r=p_m$ 是单独传入的非负参数，不求它的导数。

- [主链交集](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L51)将 $C_1$ 拉回增广空间，同时测试 $\psi_0,\ldots,\psi_{m-1}$。上确界沿用这个定义域。
- [辅助交集](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L54)对每个相对阶 $m-i$ 的辅助输出要求第 $0$ 至 $m-i-1$ 层非负。定理的安全起点 `safe` 是两者交集。[PACBF-007](TheoremIndex.md#pacbf-007) 提取物理安全和动态罚权非负。
- [式 (6.11)](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L62)对同一个 $\nu$ 检查全部辅助 HOCBF。复现原书无界辅助输入时取 `A.inputs = Set.univ`，额外受限时再收紧。用联合解的第二投影和第 3 章的[闭段保持定理](../ILeanSafeAutonomyCBF/HOCBF/ForwardInvariance.lean#L63)，[PACBF-008](TheoremIndex.md#pacbf-008) 给出辅助交集保持。

**初始化审查。** [反例 118](Assumptions.md#pacbf-118) 否定书页 76 上仅限制初始罚权的任意初始化读法。对相对阶二的辅助输出，$p(0)>0$ 不保证第一递推量非负。若使用者已独立证明全程 $p_i\ge0$，主链定理也可直接接受该事实。不能把辅助初值的充分修正说成所有系统和反馈的必要条件。

<a id="selection"></a>

## 定义 6.1 · 一个上确界与一对实际控制

[固定见证的行证书](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L105)要求原输出具有正相对阶 $m$，每个辅助输出具有指定阶的 HOCBF 证书，主增益在非负射线上满足项目 Class K 条件，前 $m-1$ 个增益另有相应阶的连续可微性。这里选用统一的全空间相对阶与非负射线增益域，是便于复用的具体版本。原书未展开的余项由[原书行接口](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L128)明确传入。[存在式定义](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L132)对主、辅助两族增益取存在量词，采用递归末行。固定见证与存在式证书都不自动包含 `Regular` 和 `Signs`。在验证递推的导数解释前，术语“真实末行”仅标识要核对的联合导数表达式。

对每个 $t\ge a$、主链交集中的每个增广状态和每个 $r\ge0$，定义要求联合决策域上的扩展实数上确界非负。空域的上确界为负无穷。增益见证固定在这些量词之外，决策可以随时刻、状态和 $r$ 改变。[执行输入集](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L99)只检查共同决策和末行，调用定理时须另给 $r(t)\ge0$。上确界条件不会自动约束执行时采用的参数。

| 条件 | 能推出的结论 |
| --- | --- |
| 给定实际决策通过末行 | [PACBF-005](TheoremIndex.md#pacbf-005) 给出该点上确界非负 |
| 决策域紧且行连续，并有上确界证书 | [PACBF-006](TheoremIndex.md#pacbf-006) 给出达到最大值的一对输入，未构造 Lipschitz 反馈 |
| 主链交集内、末增益非负、决策域不随 $r$ 改变 | [PACBF-013](TheoremIndex.md#pacbf-013) 证明真实行对所有 $r\ge0$ 的上确界条件等价于 $r=0$ 的条件 |

最后一行利用 $r\alpha_m(\psi_{m-1})\ge0$ 逐决策比较，未交换上确界和实际选择。[闭非紧输入样例](../Tests/PACBFSelection.lean#L149)给出 $U=\{(a,c)\mid a,c\ge0,\ ac\ge1\}$、$\dot x=-a$、$b=x$。一阶末行为 $-a+rx$，[上确界](../Tests/PACBFSelection.lean#L95)等于 $rx$，每个输入都严格低于它。[决策存在](../Tests/PACBFSelection.lean#L136)当且仅当 $rx>0$。在 $x=0$ 处定义的上确界检验通过，而式 (6.14) 为空。这检验了已有不取到现象在本章的适用性，不违反要求实际控制器的定理。

<a id="pacbf-safe-domain"></a>

## 定义 6.1 的两种检验域与例 6.2 的证书

[第 6 章审查 P1-01](Chapter6Remediation.md#p1-01) 针对书页 75–77、80（PDF 第 91–93、96 页）。原书把动态罚权作为非负量使用。式 (6.7) 列出的主链交集本身未必约束罚权的符号。为检验这两种读法，保留原接口并另设受限域接口。

| 固定相同的增益、辅助系统与末行 | 每个 $t\ge a$、每个 $r\ge0$ 检验上确界的状态 |
| --- | --- |
| [IsPACBFWith](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L105) | 主链交集 $C=\mathrm{region}$，按式 (6.7) 直接量化。 |
| [IsPACBFOnSafeWith](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L117) | $K(t)=C\cap\{(x,z):z\in\mathrm{auxRegion}(t)\}$，包含每个辅助块的全部低层条件。 |

[PACBF-082](TheoremIndex.md#pacbf-082) 把宽域证书限制到 $K(t)$。[PACBF-083](TheoremIndex.md#pacbf-083) 说明在已有受限证书时，扩展到宽域恰须补齐 $C\setminus K(t)$ 上的检查。两者均保留同一联合决策域，均不保证上确界实取。[一阶情形](../Tests/PACBFSafeDomain.lean)没有动态罚权，两个域相同。

**沿解安全。** [PACBF-084](TheoremIndex.md#pacbf-084) 单列实际执行足以保证安全的条件。从完整初值和辅助 HOCBF 证书出发，先沿实际解保持辅助链，再通过真实末行下界与带权比较保持主链。无需主行上确界假设。实际控制必须在整个所论区间满足联合约束，不能预先假设轨迹未离开 $K(t)$。对受限域证书，[PACBF-085](TheoremIndex.md#pacbf-085)、[PACBF-086](TheoremIndex.md#pacbf-086)、[PACBF-087](TheoremIndex.md#pacbf-087) 分别给出闭段安全、给定全时解的前向不变性和带辅助历史的物理解投影。

**例 6.2 的真实二阶系统。** 使用原有 SACC 动力学 $\dot v=u,\ \dot z=v_p-v,\ \dot p=\nu$。设 $b=z-\delta$，$s=v_p-v$，$h=s+pb$，$u\in[\ell,h_u]$。恒等增益下，[$C$](../Examples/PACBFSACCDomain.lean#L110) 要求 $b,h\ge0$，[$K$](../Examples/PACBFSACCDomain.lean#L123) 再要求 $p\ge0$。[联合 Lie 导数构成的实际末行](../Examples/PACBFSACCDomain.lean#L153)与[原书展开式](../Examples/PACBFSACCDomain.lean#L178)对所有决策相等。取 $r=1$ 后正是[式 (6.15)](../Examples/PACBFSACCDomain.lean#L161)。辅助行与主行为

$$
\nu+p\ge0,\qquad V=-u+b\nu+ps+rh\ge0 .
$$

- **受限域。** [充要条件](../Examples/PACBFSACCDomain.lean#L269)为 $\ell\le h_u$ 且 $\ell\le0$。必要性在 $b=s=p=r=0$ 处检验。充分性取[同一对决策](../Examples/PACBFSACCDomain.lean#L243) $(u,\nu)=(\ell,p^2)$，得到 $V=-\ell+(p+r)h\ge0$ 和 $p^2+p\ge0$。这个逐点见证不提供全时解。
- **主链域。** 当 $b=0$ 且输入盒非空，[上确界](../Examples/PACBFSACCDomain.lean#L213)恰为 $(p+r)s-\ell$。对任意有限输入盒，取 $s=1,p=\ell-1,r=0$ 即失败，见[固定恒等增益的否定结论](../Examples/PACBFSACCDomain.lean#L285)和[反例 129](Assumptions.md#pacbf-129)。
- **允许改选增益。** 若只将第一主增益改为全局 $C^1$、在非负半轴为项目 Class K 的 $g$，在 $\ell\le h_u$ 且 $\ell\le0$ 时，[宽域固定增益证书成立当且仅当 $g'(0)=0$](../Examples/PACBFSACCAlternative.lean#L115)。在边界必须消除 $p g'(0)s$ 对任意负罚权的依赖，内部可通过无上限的 $\nu$ 调节。取 $g(x)=2x^3/(1+x^2)$ 即得同一系统的[存在型证书](../Examples/PACBFSACCAlternative.lean#L137)。换增益也会改变主链交集。
- **真实执行。** 在 [SACC 正例](../Examples/PACBFSACCDomain.lean#L318) 中取 $v_p=2,\delta=1$，用 $(u,\nu)=(0,1)$ 实现 $(v,z,p)=(1,1+t,t)$。任意非负末权均可通过实际行。另有[独立下游调用](LibraryUsage.md#pacbf-safe-domain)使用不同的二阶系统和有限物理输入盒。

<a id="rows"></a>

## 式 (6.12)–(6.14) · 什么被合并进余项

设 $h=\psi_{m-1}$。令 $F,G$ 是整个增广系统的漂移与输入映射，$w=(u,\nu)$。沿实际解的[真实末行](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L67)为

$$
V(y,r,w)=L_F h(y)+L_G h(y)w+r\alpha_m(h(y)).
$$

[展开行](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L89)为 $D(y)+B(y,w)+O(y)+r\alpha_m(h(y))$。这里的 $D$ 是原书显式写出的[高阶漂移项](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L72)，$B$ 是[物理控制项及辅助控制项](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L78)之和。$O$ 表示其余漂移项，不是渐近估计。

**式 (6.12) 和式 (6.14)** [PACBF-003](TheoremIndex.md#pacbf-003) 精确刻画全输入域上的相等。将 $w=0$ 代入，得到 $O=L_Fh-D$，再消去相同项，得到 $B(y,w)=L_Gh(y)w$。反方向直接相加。零输入仅用于比较环境空间中的两个表达式，不要求它是允许输入。该判据给出任意阶的核对办法，未假定任意辅助动力学都有原书显示的系数分解。

仅用增广状态写式 (6.13) 时还须核对维数。式 (6.10) 的 $G$ 作用于 $(u,\nu)$，所以 $L_G L_F^{m-1} b$ 是联合输入空间上的线性泛函。如果式 (6.13) 中的 $u$ 仅表示物理控制，需明确取物理列或将其嵌入 $(u,0)$。辅助项若已计入 $O(b,p,\nu)$，不应再计入别处。为消除歧义，Lean 中的 `printed` 始终把辅助控制项显式写在 $B$ 里，余项 $O(y)$ 与决策无关。

具体地，令 $d_i=m-i$，书中的独立块按各自坐标注入 $A$。以第 $i$ 个块的状态和控制记其 Lie 导数，则显式部分为

$$
\begin{aligned}
D &= L_f^m b+\sum_{i=1}^{m-1} L_{F_i}^{d_i}p_i\,\alpha_i(\psi_{i-1}),\\
B &= (L_g L_f^{m-1} b)u+
\sum_{i=1}^{m-1}(L_{G_i}L_{F_i}^{d_i-1}p_i)\nu_i\,\alpha_i(\psi_{i-1}).
\end{aligned}
$$

对一般辅助系统，代码直接使用 $A$ 上相应输出的整行与同一个 $\nu$，不预设它只读取一个分量。式 (6.12) 比较上确界，式 (6.14) 要求具体输入满足同一行。两者的量词差异见[选择条件](#selection)。

**式 (6.13)** 原书允许更换增益，并把辅助决策项合并。若固定下层递推、余项和同一末增益，在其余项已对齐时把 $r$ 换成 1，残差差值为 $(1-r)\alpha_m(h)$。[PACBF-004](TheoremIndex.md#pacbf-004) 证明两值相等当且仅当 $r=1$ 或 $\alpha_m(h)=0$。正的常数权重可吸收到末增益中。零倍函数一般不再严格递增。对时变权重若重新定义增益，还要重新检查参数依赖和求导。这里没有否定原书允许不同增益时所有可能的改写。

**二阶检查。** 在 $\dot x=v,\ \dot v=u,\ \dot z=\nu$、$p_1=z$、恒等增益下，

$$
\psi_1=v+zx,\qquad V=u+\nu x+zv+r(v+zx).
$$

[直接导数](../Tests/PACBFDouble.lean#L110)和[独立展开](../Tests/PACBFDouble.lean#L138)得到同一结果，余项为 $zv$。在 ACC 记号下，[乘积求导](../Examples/PACBFCruise.lean#L92)得到 $-u+\nu b+p_1v_r+r\psi_1$。令 $b=p_1=\nu=1$、$v_r=0$。[漏掉乘积项](../Tests/PACBFCruise.lean#L24) $\nu b$ 会在 $(r,u)=(0,1)$ 时将零残差变为 $-1$。[同增益试验](../Tests/PACBFCruise.lean#L33)中，$(r,u)=(0,2)$ 改为单位末权重会误接纳，$(2,3)$ 则会误拒绝。

**三阶检查。** 取 $\dot b=v,\ \dot v=a,\ \dot a=u$，辅助状态满足 $\dot p=q,\ \dot q=\nu,\ \dot s=\mu$，末权重为 $r$。恒等增益下，[沿轨迹两次乘积求导](../Tests/PACBFThird.lean#L29)得到

$$
\begin{aligned}
\psi_1 &=v+pb,\\
\psi_2 &=a+qb+pv+s\psi_1,\\
\dot\psi_2+r\psi_2 &=u+b\nu+\psi_1\mu+
  \underbrace{2qv+pa+s(a+qb+pv)}_{O}+r\psi_2.
\end{aligned}
$$

在 $b=v=p=s=1,\ a=u=\nu=\mu=r=0$ 时，$q=-1/2$ 与 $q=1/2$ 的主链初值和辅助不等式均合格，末行却分别为 $-1/2$ 与 $5/2$。负斜率情形若漏掉 $2qv$，余量变成 $1/2$。见[斜率检验](../Tests/PACBFThird.lean#L59)。这说明 $\psi_i(x,p)$ 的记号在高阶时须携带相应的辅助状态或等价信息。这里检验的是瞬时导数，原书未列出的 $O$ 完全可能包含该项。

<a id="safety"></a>

## 定理 6.1 · 从联合解到物理安全

1. 取任意闭段上的增广解。用同一实际反馈的两部分投影到原系统和辅助系统。辅助控制须在整段满足式 (6.11)，从完整辅助初值推出所有动态罚权非负。
2. 对每个低阶状态输出，沿解求导得到 $L_F\psi_j+L_G\psi_j\,w$。当前 `Regular` 要求各 $j<m$ 的 $\psi_j$ 在整个增广状态空间可微，且 $j+1<m$ 时 $L_G\psi_j$ 在全空间为零。末层保留实际控制。[PACBF-009](TheoremIndex.md#pacbf-009) 对主链应用带权倒推。
3. 用实际行时，[PACBF-011](TheoremIndex.md#pacbf-011) 给出闭段联合保持。用另一执行行时，[PACBF-010](TheoremIndex.md#pacbf-010) 要求该行沿所用决策不超过真实末行。执行行非负即可推出真实末行非负。
4. 将射线解限制到任意有限终点，分别由 [PACBF-012](TheoremIndex.md#pacbf-012) 和 [PACBF-015](TheoremIndex.md#pacbf-015) 得到递归行与下界版本的前向不变性。[PACBF-016](TheoremIndex.md#pacbf-016) 把展开一致性用于式 (6.14)，给出原书行的条件版。
5. [PACBF-014](TheoremIndex.md#pacbf-014) 同时返回第一分量的物理闭环解、$b(x(t))\ge0$ 与动态罚权非负。物理反馈沿同一条辅助历史取值。结论只覆盖满足全套联合初值的轨迹，不从任意 $x(0)\in C_1$ 推出存在合格的增广初值。

**证明边界。** 原书控制器的 Lipschitz 性可保留，但本证明沿给定解求导，不需要对控制器求导。全时结论量化已存在的全时解，未证明任意控制器都有全局解。实际执行条件覆盖整个解区间，不能只在仍处于安全集时或只在采样时检查。备注 6.2 的离散实现和步长问题不在本批结论中。

| 可执行证据 | 实际核验内容 |
| --- | --- |
| [一阶独立下游](../integration/Downstream/IntegralDemo/PACBF.lean#L57) | 无辅助块，$u=1,\ r=0,\ x=t+1$，从总入口直接调用全时和闭段接口 |
| [二阶增广系统](../Tests/PACBFDouble.lean#L159) | 真行与书式证书、显式联合决策、[书式前向不变性](../Tests/PACBFDouble.lean#L209) |
| [零权及触零](../Tests/PACBFDouble.lean#L246) | 两权为零、末权重 $(t-1)^2$ 的实际解 |
| [指数衰减](../Tests/PACBFDouble.lean#L257) | 动态罚权 $z=e^{-t}$ 的全时解与物理投影 |
| [ACC 闭段](../Examples/PACBFCruise.lean#L100) | 直接检验输入盒、实际导数、辅助非负及原安全条件，含[两权均取 t](../Tests/PACBFCruise.lean#L43)的例子 |

<a id="theorem62"></a>

## 定理 6.2 · 严格安全与执行约束的等价范围

定理位于书页 79（PDF 第 95 页）。原书在 $b(x(0))>0$ 下主张 PACBF 条件与原障碍全程严格为正等价。定理框中使用严格不等式，后文又提及非负安全。两者在首次触零时不同。**本库没有将不附加条件的双向命题作为定理入库。** 下表按固定的数据、可选择的量与时间域给出已验证的版本。

| 固定什么 | 允许选择什么 | 已证明的结论 |
| --- | --- | --- |
| 一条初值正、导数连续的标量轨迹与项目 Class K 增益 | 一个连续非负乘子 | [整条射线上严格正的充要条件](#weight-choice) |
| 给定全局 $C^m$ 的标量轨迹、恒等增益与一个闭段 | 每层一个正常数 | [有限闭段高阶等价式](#constant-chain)，没有指定辅助动力学 |
| 一条增广解、动态罚权、实际控制与增益 | 只选择连续的末层罚权 | [主链各受约束层严格正的充要条件](#joint-strict)，须有完整初值及相应正则性 |
| 标称 SACC 物理解、实际物理输入、闭段和 $p_2=1$ | $p_1(a)$ 与一条满足 $\dot p_1=\nu$ 的辅助轨迹 | [例 6.2 全段严格车距的充要条件](#sacc62) |

### 原书证明中的量词

1. 式 (6.12) 在定义里对每个非负末罚权检查联合决策的上确界。上确界非负并不约束当前实际输入。这里的安全结论要求沿同一条解执行式 (6.14) 或已核对的真实末行。例子是 $b=x,\ \dot x=u,\ U=[-2,2]$，零输入可见证定义。在 $x=1$、末罚权为零时，实际 $u=-2$ 仍会使该行取负值。参见[反例 120 的逐点判断](../Tests/Counterexamples/PACBFRatio.lean#L88)，其中 $t=1$ 时零权重同样不通过实际行。
2. 给定增益和已执行罚权时，不能在证明途中重新选取另一组增益或罚权再宣称原控制满足同一个约束。若允许选参，应写明是逐点选择、全段一个常数、全时连续函数还是满足辅助方程的轨迹。换掉动态罚权会同时改变更高阶的递推量和初始交集。
3. 从定理 6.1 的非负性到严格正性还需排除首次触零。[反例 119](Assumptions.md#pacbf-119)保持非负却发生触零。[反例 121](Assumptions.md#pacbf-121)显示只看物理初值会漏掉主链高阶初值。
4. 正轨迹可能无限接近零。[反例 120](Assumptions.md#pacbf-120)说明即使状态和输入都落在紧区间内，也不能仅由这些集合的闭性推出比值全时有界。局部选权与统一有界选权的结论应分别表述。

<a id="strict-comparison"></a>

## 带权严格比较

对于 $y(a)>0$ 和实际微分不等式 $\dot y+p(t)\alpha(y)\ge0$，假设一段时间内 $0\le p\le M$，且非负侧 $\alpha(x)\le Lx$，其中 $M,L>0$。项目 Class K 的 Lipschitz 条件和 $\alpha(0)=0$ 给出这样的 $L$。在 $y\ge0$ 的区间上有 $\dot y+MLy\ge0$。对 $-y$ 复用常数强迫项为零的比较估计，得到

$$
y(t)\ \ge\ y(a)\exp\bigl(-ML(t-a)\bigr).
$$

若存在非正值，连续性给出第一个零点。在到达该点的闭段上 $y\ge0$，上式右端却严格为正，矛盾。证明只在非负侧使用增益，可允许罚权不连续甚至取零。每个有限前缀可以分别选取 $M$，无需同一全时上界。这里证明的是一组充分条件，不声称局部有界是避免触零的必要条件。

- [PACBF-017](TheoremIndex.md#pacbf-017) 从连续性取得有限前缀上界。
- [PACBF-018](TheoremIndex.md#pacbf-018) 在非负段给出带指定常数的指数下界。
- [PACBF-019](TheoremIndex.md#pacbf-019) 排除首次触零，去掉事先假定全段非负的要求。

<a id="weight-choice"></a>

## 单层最小罚权、连续选择与一致上界

给定实际导数 $v$ 和当前水平 $x>0$，严格递增与零归一化给出 $\alpha(x)>0$。解不等式 $v+c\alpha(x)\ge0,\ c\ge0$ 得

$$
c_{\min}(x,v)=\max\!\left(0,\frac{-v}{\alpha(x)}\right).
$$

[门槛等价式 PACBF-020](TheoremIndex.md#pacbf-020)保留了等号，未把末行改成严格不等式。$x=0$ 时参数项消失，恰须 $v\ge0$，见 [PACBF-021](TheoremIndex.md#pacbf-021)。在给定正轨迹上，存在值域落在 $[0,M]$ 的可行选择等价于各点门槛均不超过 $M$，此时常数 $M$ 本身也可用，见 [PACBF-022](TheoremIndex.md#pacbf-022)。

若水平和导数连续，门槛在正轨迹上连续，见 [PACBF-023](TheoremIndex.md#pacbf-023)。由紧性取其上界再加严格余量，得到[整段通用的正常数 PACBF-024](TheoremIndex.md#pacbf-024)。闭射线上没有这样的紧性时，仍可直接使用门槛函数。联合上一节的首次接触论证，[PACBF-025](TheoremIndex.md#pacbf-025) 证明对给定 $y(a)>0$、有连续相对导数的标量轨迹，

$$
\bigl(\forall t\ge a,\ y(t)>0\bigr)
\iff
\exists p\in C([a,\infty)),\quad
\forall t\ge a,\quad p(t)\ge0\ \land\ \dot y(t)+p(t)\alpha(y(t))\ge0.
$$

同一公式在单积分器中给出[可执行时变权重](../Tests/Counterexamples/PACBFRatio.lean#L104)，但不能据此推出任意高阶系统都能生成此权重及其各阶导数。

<a id="constant-chain"></a>

## 恒等增益与高阶常数选权

给定 $m>0$、$a\le d$ 和全局 $C^m$ 标量轨迹 $y$。取 $Y_0=y$，定义 $Y_{j+1}=\dot Y_j+c_jY_j$，其中各 $c_j$ 是与时间无关的常数。Lean 使用全局光滑性来解释端点处的普通导数，严格正性仅在 $[a,d]$ 上要求。

- 若 $y$ 在闭段严格正，选择 $c_0>0$ 使 $Y_1>0$。$Y_1$ 仍为 $C^{m-1}$，于是可以对 $Y_1$ 归纳。每次追加的常数都不改变先前选好的层。[PACBF-026](TheoremIndex.md#pacbf-026) 构造全段各层直至 $Y_m$ 都严格正的见证。
- 反方向允许 $c_j=0$。若 $Y_j(a)>0$ 对所有 $j<m$ 成立且 $Y_m\ge0$，则从 $m-1$ 到 0 反复应用严格比较即可，见 [PACBF-027](TheoremIndex.md#pacbf-027)。
- [PACBF-028](TheoremIndex.md#pacbf-028) 合并两方向。全段 $y>0$ 等价于存在一组正常数，低阶量可微、各低阶初值严格为正且末行非负。[任意正阶的指数轨迹](../Tests/PACBFStrict.lean#L74)检验了该接口。

这个命题没有把时间递推自动识别为某个增广解，常数也可以依赖整段轨迹。在具体模型中还要证明可实现性。

<a id="joint-strict"></a>

## 增广轨迹上的定理 6.2 条件版

固定定义 6.1 的增益见证、真实联合解和同一实际输入。沿用[定理 6.1 的初值和符号条件](#safety)，先得到整段非负保持，再选择一个起点严格正的主链受约束层 $\psi_j$。

| 对象 | 需要的罚权控制 | 证明 |
| --- | --- | --- |
| 动态罚权 $p_{j+1}$，$j+1<m$ | 沿辅助解可微，因而在闭段连续、有界 | [PACBF-029](TheoremIndex.md#pacbf-029) |
| 指定的 $\psi_j$ | 若 $j+1=m$，才需另给末罚权的闭段上界。允许经核验的执行行低估真实行 | [PACBF-030](TheoremIndex.md#pacbf-030) |
| 物理输出 $\psi_0=b$ | $m=1$ 时需末罚权在各有限前缀有界。$m\ge2$ 时第一罚权为动态状态，无需额外限制末罚权上界 | [PACBF-031](TheoremIndex.md#pacbf-031) |
| 主链各受约束层同时严格正 | 固定动态罚权及决策，各受约束层初值严格正，辅助初值合格，最后受约束层的实际导数连续 | [PACBF-032](TheoremIndex.md#pacbf-032) |

最后一行的结论是全时等价式。左侧要求所有 $j<m$ 的 $\psi_j(t)>0$，右侧要求存在一条连续非负的末罚权使同一实际决策全时通过真实行。正向只为 $\psi_{m-1}$ 构造末罚权，反向对每个受约束层调用严格比较。高阶时左侧比单独的 $b>0$ 强。[二阶零水平测试](../Tests/PACBFStrict.lean#L28)中 $b=1$ 而 $\psi_1=0$，仍可单独保持物理严格安全。[衰减辅助轨迹](../Tests/PACBFStrict.lean#L55)检验了整条主链的双向接口。

<a id="sacc62"></a>

## 例 6.2 与式 (6.15) · 辅助输入能改变什么

书页 80（PDF 第 96 页）延续例 6.1 的简化巡航模型。令 $b=z-l_p$、$v_r=v_p-v$，标称模型满足 $\dot b=v_r,\ \dot v_r=-u$。按原书取 $p=p_1,\ \dot p=\nu,\ p_2=1$，主、辅助增益取恒等函数。第一层 $\psi_1=v_r+pb$，由[实际乘积求导](../Examples/PACBFCruise.lean#L92)和[式 (6.15) 的代数恒等式](../Examples/PACBFAdaptivity.lean#L28)得到

$$
\dot\psi_1+\psi_1=-u+b\nu+p v_r+v_r+p b
=-u+(p+1)v_r+(\nu+p)b.
$$

同一对 $(u,\nu)$ 还须满足 $u\in[\ell,h]$ 与 $\nu+p\ge0$。不能用末行替代初始 $\psi_1\ge0$。从这条约束回到定义 6.1 时，还要确定是否要求 $p\ge0$。见[两种检验域的证书判据](#pacbf-safe-domain)和[反例 129](Assumptions.md#pacbf-129)。

### 时变输入范围与指定噪声模型

为检验原书关于适应性的讨论，另取 $\dot v_r=-u+e$、$-\rho\le e\le\rho$、$\rho\ge0$。控制先于扰动取值，要求同一对输入对区间内所有 $e$ 可行。[最坏扰动](../Examples/PACBFAdaptivity.lean#L52)为 $-\rho$，令 $\rho=0$ [恢复标称约束](../Examples/PACBFAdaptivity.lean#L40)。以下逐点结论都允许当前输入盒随时刻重新给出。

| 条件 | 精确判据与适用范围 |
| --- | --- |
| $b>0$，指定允许的 $u$ | [辅助输入下界](../Examples/PACBFAdaptivity.lean#L67)为 $\nu\ge\max\{-p,(u+\rho-(p+1)v_r)/b-p\}$。无上限时总能取到。取 $u=h$ 的门槛可供[整个物理输入盒](../Examples/PACBFAdaptivity.lean#L80)共用 |
| $b=0$，指定允许的 $u$ | [有解当且仅当](../Examples/PACBFAdaptivity.lean#L88) $u+\rho\le(p+1)v_r$。改变 $\nu$ 无法恢复主行权限 |
| $b\ge0$，另有 $\nu\le N$ | [存在一对联合输入当且仅当](../Examples/PACBFAdaptivity.lean#L96) $\ell\le h$、$-p\le N$、$\ell+\rho\le(p+1)v_r+(N+p)b$ 同时成立。可直接取 $(\ell,N)$ |
| 边界上 $(p+1)v_r<\ell+\rho$，输入盒非空 | [对任意有限 $N$](../Examples/PACBFAdaptivity.lean#L110)，存在任意靠近边界的正间距使受限行无解，而无上限时仍可行 |

[具体核验](../Tests/PACBFAdaptivity.lean#L18)取 $b=1,v_r=-1,p=1,[\ell,h]=[-1,2],\rho=1$。$\nu=4$ 对整个盒有效。取 $u=2$ 时，$\nu=3$ 通过标称行却未通过最坏扰动。若只求存在一对输入，[上限恰须 $N\ge1$](../Tests/PACBFAdaptivity.lean#L33)。这两个数字对应不同的控制量词。

对给定闭段解，若 $p(a)\ge0,\ b(a)>0,\ \psi_1(a)\ge0$，且实际导数、时变输入盒和上述抗扰条件在整段有效，则[罚权与第一层保持非负，间距保持严格正](../Examples/PACBFAdaptivity.lean#L134)。另有[标称实解](../Tests/PACBFAdaptivity.lean#L64)和[时变输入盒实解](../Tests/PACBFAdaptivity.lean#L91)。这里的扰动位于相对加速度，未覆盖一般测量误差，亦未由单点可行推断未来存在一条可执行轨迹。

### 给定标称物理解的闭段等价式

设 $a\le d$，给定标称 SACC 闭段解及整段入盒的同一实际物理控制，初始车距严格高于阈值。[充要条件](../Examples/PACBFCruiseSelection.lean#L79)为

$$
\begin{aligned}
&\forall t\in[a,d],\quad b(t)>0\\
\iff\ &\exists p,\nu,\quad p(a)\ge0,\quad\psi_1(a)\ge0,\quad
\forall t\in[a,d],\\
&\hspace{2em}\dot p=\nu,\qquad \nu+p\ge0,\qquad -u+(p+1)v_r+(\nu+p)b\ge0 .
\end{aligned}
$$

从严格间距构造[动态罚权见证](../Examples/PACBFCruiseSelection.lean#L37)。由紧性选 $L>0$ 使整段 $Lb+v_r>1$。令 $K=\max(L,h+1)$，取 $p(t)=K e^{L(t-a)}$ 和 $\nu=Lp$。于是 $p\ge K$，$\psi_1>1$，辅助约束严格成立。主行为 $-u+p(Lb+v_r)+\psi_1>0$。这里的常数 1 是构造严格余量的方便选择。反向由[标称严格保持](../Examples/PACBFAdaptivity.lean#L166)证明，允许起点第一层和执行行取等。

例如 $v_p=1,\ v=2,\ z=3-t,\ l_p=1,\ u=0$，则 $b=2-t$。对 $d\ge0$，在 $[0,d]$ 上[存在辅助见证恰好等价于 $d<2$](../Tests/PACBFCruiseSelection.lean#L31)。构造允许重新选取辅助初值，常数依赖整个闭段。未证明给定固定辅助初值、额外输入上限或无限时域时仍有相同等价关系。

<a id="objective63"></a>

## 式 (6.16)–(6.17) 与 (6.21)–(6.22)　从轨迹代价到冻结目标

在时域 $[0,T]$ 上，[物理问题和增广问题](../ILeanSafeAutonomyCBF/Adaptive/Objective.lean#L221)共享初始物理状态与系统。[时变盒](../ILeanSafeAutonomyCBF/Adaptive/Objective.lean#L25)逐坐标要求上下端点 Lipschitz，实际允许输入还须属于系统静态输入集。恢复书中欧氏范数时使用实内积空间和标准坐标。端点的正则性不保证上下限顺序。

| 原书位置 | Lean 对象 | 核查结果 |
| --- | --- | --- |
| (6.16) | `TimedProblem.OriginalFeasible`、`effortCost`、`OriginalOptimal` | 要求从指定初态出发的实际解、逐时输入与物理安全。比较可积的能耗，省去终端项。 |
| (6.17) | `TimedBox.atTime` | 每个时刻取同一组坐标、不同时变边界。检查整段时不能只看采样起点。 |
| (6.21) | `Objective.raw`、`TimedProblem.AugmentedFeasible` | 同一增广解满足物理及辅助动力学、末权重非负和所有执行行。补全初值与证书后可直接调用[物理安全投影](#pacbf-process)。 |
| (6.22) | `Objective.normalized`、`Design.horizon` | 仅换代价函数，保持同一组约束。`Design.point` 取实际状态处的一次决策。 |

记 $r=p_m$，$n=m-1$。第 82 页两式中的两项求和都到 $m-1$。$q$ 维物理输入、两组 $n$ 维辅助量和一个标量 $r$ 合计 $q+2m-1$ 个实数。库中决策顺序为 $((u,\nu),r,\delta)$。令 $L=u_{\rm lim}$、$a_i=\nu_{i,\max}$、$s_i=\delta_{i,\max}$、$R=p_{m,\max}$。两种被积函数为

$$
\begin{aligned}
J&=C(\|u\|)+\sum_i W_i\nu_i+\sum_i P_i\delta_i^2+Q(r-r^*)^2,\\
J_N&=c_0\,C(\|u\|)/L+\sum_i W'_i\nu_i/a_i+\sum_i P'_i\delta_i^2/s_i^2+Q'(r-r^*)^2/R^2.
\end{aligned}
$$

归一化参数要求正尺度，物理成本的上确界还须单独核准。$W_i,P_i>0$，$Q\ge0$。库的 `Valid` 取 $c_0>0$，这是为保留物理代价而选择的加强条件。归一化的权重和为 1，辅助变量仍可超过参考尺度，线性项还可能为负。物理项上界见 [PACBF-039](TheoremIndex.md#pacbf-039)。

**何时保留最优解**　取
$M=L+\sum_i W_i a_i+\sum_i P_i s_i^2+QR^2$，令
$(c_0,W'_i,P'_i,Q')=(L,W_i a_i,P_i s_i^2,QR^2)/M$。
得到 $J_N=J/M$，见 [PACBF-033](TheoremIndex.md#pacbf-033)、[PACBF-034](TheoremIndex.md#pacbf-034)、[PACBF-038](TheoremIndex.md#pacbf-038)。在全程采用固定正比例时，[积分问题](../ILeanSafeAutonomyCBF/Adaptive/Objective.lean#L287)的可积性与最优性也对应，见 [PACBF-040](TheoremIndex.md#pacbf-040)、[PACBF-041](TheoremIndex.md#pacbf-041)。逐时改变比例可能改变不同时间段的相对权重。

**数值核查**　[逐点测试](../Tests/PACBFObjective.lean#L52)取目标 1、单位尺度、$c_0=W=P=Q=1/4$，同一凸域 $0\le r\le u\le1,\ \nu\ge0$。取 $\delta=\nu=0$ 后，原目标在 $u=r=1/5$ 极小，直接归一化后在 $u=r=1/2$ 极小，两个候选点的优劣严格反转。[有限时域测试](../Tests/PACBFObjective.lean#L123)还用真实积分器和时变输入盒，对所有可积竞争过程验证了这一区别及补偿后的最优性。

**QP 的范围**　严格递增允许 $C(s)=s$，实线上的 $|u|$ 没有二次表示。若物理代价有二次表示，则两种冻结目标都有二次表示，见 [PACBF-035](TheoremIndex.md#pacbf-035)、[PACBF-036](TheoremIndex.md#pacbf-036)、[PACBF-037](TheoremIndex.md#pacbf-037)。称为凸 QP 还须验证半正定性、有限维变量和允许集的有限仿射表示。任意 `Program` 没有这些默认保证。本节不从决策维数推断求解时延。

<a id="tracking63"></a>

## 式 (6.18)–(6.20)　辅助输入与跟踪

**(6.18)**　用 $d$ 表示含漂移、余项和末增益的标量，$g$ 表示最高阶输入系数。对 $d+g\nu\ge0$，$g>0$ 时为下界 $\nu\ge-d/g$，$g<0$ 时为上界 $\nu\le-d/g$，$g=0$ 时仅检查 $d\ge0$。[PACBF-042](TheoremIndex.md#pacbf-042)、[PACBF-043](TheoremIndex.md#pacbf-043)、[PACBF-044](TheoremIndex.md#pacbf-044) 从实际 HOCBF 递推提取该系数，证明无界的单一非退化标量通道可以取等。多个约束共享一组输入时须另找共同见证。

**(6.19)**　每个辅助块取阶数 $d=m-i$。$d=1$ 直接跟踪 $p_i^*$，$d=2$ 取 $-k_1(p_i-p_i^*)$，更高阶时再减去 $\sum_{j=2}^{d-1} k_j p_{i,j}$。$m=1$ 时辅助块为空。[误差](../ILeanSafeAutonomyCBF/Adaptive/Tracking.lean#L89)采用末坐标减目标，[PACBF-045](TheoremIndex.md#pacbf-045) 允许对整个状态反馈求导。书中各 $k_j>0$，库的恒等式允许任意固定系数。正系数允许[内部持续振荡](Assumptions.md#pacbf-136)，一组充分条件见[四阶分解](#tracking-convergence)。

**(6.20)**　令 $V=e^2$。在误差可微时，执行行是 $2e(L_F e+L_G e\,\nu)+\epsilon e^2\le\delta$。[PACBF-046](TheoremIndex.md#pacbf-046)、[PACBF-047](TheoremIndex.md#pacbf-047)、[PACBF-048](TheoremIndex.md#pacbf-048) 核对移动目标导数和沿解导数。精确跟踪时 $L_G V=0$，即使 $L_G e\ne0$，也不能在该点直接以 $L_G V$ 作除数。给定残差 $a$，自由松弛的最小平方为 $\max(0,a)^2$，见 [PACBF-049](TheoremIndex.md#pacbf-049)。[三个阶次与移动目标测试](../Tests/PACBFTracking.lean)还验证了调小目标时所需松弛代价可能先降后升。

<a id="program63"></a>

## 式 (6.22) 的逐点程序

固定时刻和状态。令 $W$ 为静态输入、当前物理盒及全部辅助行的共同准入集合，令 $A(w)$ 为 $r=0$ 时的真实末行，$B=\alpha_m(\psi_{m-1})$。[冻结构造](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveQP.lean#L110)与实际执行行等价，见 [PACBF-054](TheoremIndex.md#pacbf-054)。在 $r\ge0$ 无上限且所有松弛量只有独立下界时，[PACBF-050](TheoremIndex.md#pacbf-050) 给出

$$
\exists w\in W,\ r\ge0,\ \delta,\quad A(w)+rB\ge0,\quad e_i(w)\le\delta_i\quad(\forall i)
\iff
\exists w\in W,\quad A(w)\ge0\ \lor\ B>0 .
$$

若 $A(w)\ge0$ 可取 $r=0$。若 $B>0$ 可取 $r=\max(0,-A(w)/B)$。若 $B\le0$，增大 $r$ 无法补救负常数项。两支都可直接令 $\delta_i=e_i(w)$。特别地，$B>0$ 也不能补救空的 $W$。

- **从证书到见证**　[PACBF-055](TheoremIndex.md#pacbf-055) 使用主链区域、原联合决策集紧性和当前物理盒包含静态输入集，从零末权重处的上确界提取见证。时变盒缩小时须重新检验。无界域可像[反例 122 的证书](../Examples/PACBFActivation.lean#L249)那样直接构造。
- **从可行到最优**　[PACBF-052](TheoremIndex.md#pacbf-052) 只要求某一非空可行子水平集紧，代价在其上连续。[边界测试](../Tests/AdaptiveFeasibility.lean)验证负方向无界的线性成本可以导致有解却无最优解。此测试用于一般程序，未把无约束通道附加给原书。[反例 138](Assumptions.md#pacbf-138) 已在带辅助 HOCBF 的真实二阶模型上核验负通道扩展。关于原书正方向的充分条件，见[冻结最优解存在](#pacbf-attainment)。
- **从轨迹到单点**　[PACBF-056](TheoremIndex.md#pacbf-056)、[PACBF-057](TheoremIndex.md#pacbf-057) 将 `Design.horizon` 的增广可行过程投影到同一状态，并给出冻结代价的二次性条件。若将书式 (6.12) 作为执行行，还需核对与真实行的[展开关系](#rows)。逐点极小不自动推出积分最优。

<a id="pacbf-process"></a>

## 式 (6.16)–(6.22) · 从给定增广过程到原问题的物理安全

[审查报告第 13 页](第6章_自适应控制障碍函数理论库只读审查报告_92558e0.pdf#page=13)指出，检验某时刻的决策只能说明该时刻的约束成立。原问题还要求整个闭区间上的安全。这里把[定理 6.1 的沿解论证](#safety)用于书页 80–82 的同一条过程。与 [RACBF-036](TheoremIndex.md#racbf-036) 一样，先给出执行证据，再提取安全结论。

令 $T>0$，$P=B.\mathrm{horizon}(y_0,T)$。状态和决策分别写成 $y(t)=(x(t),z(t))$、$w(t)=((u(t),\nu(t)),r(t),\delta(t))$。要求 $P$ 的硬约束来自同一设计 $B$，采用联合系统的实际递归末行。若直接用展开式 (6.14)，先核对[等式或沿解下界](#rows)。单独的上确界检验 (6.12) 没有指定实际执行的输入。

**投影定理**　设设计有受限域真实行证书，递推满足 `Regular` 与 `Signs`，初态属于主链与全部辅助链安全集的交。全域证书可通过 `onSafe` 限制。则

$$
P.\mathrm{AugmentedFeasible}(y,w)
\ \Longrightarrow\
P.\mathrm{OriginalFeasible}(x,u).
$$

1. [PACBF-102](TheoremIndex.md#pacbf-102) 把实际输入信号写成 $k(t,\cdot)=(u(t),\nu(t))$。由两路微分方程及[增广解等价式](../ILeanSafeAutonomyCBF/Dynamics/Augmentation.lean#L95)合成同一 $[0,T]$ 上的联合解。此步不要求硬约束的具体形式。
2. [PACBF-103](TheoremIndex.md#pacbf-103) 对时刻 $t$ 取出[当前决策](TheoremIndex.md#pacbf-056)，按[冻结行等价式](TheoremIndex.md#pacbf-054)提取实际输入对。每条辅助行与主行使用同一个 $\nu(t)$，末权 $r(t)$ 来自该决策且非负。
3. [PACBF-104](TheoremIndex.md#pacbf-104) 用两个起点等式得到 $y(0)=y_0$，再调用[定理 6.1 的沿解证明](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L289)。先由辅助链推出各动态罚权非负，再对主链逐层比较，得到 $y(t)$ 全段留在联合安全集。已知实际过程时，这一步只使用证书中的辅助 HOCBF 条件，无需主行上确界。
4. [PACBF-105](TheoremIndex.md#pacbf-105) 复用[物理初值、实际解与两类输入约束](../ILeanSafeAutonomyCBF/Adaptive/Objective.lean#L239)，补上 $b(x(t))\ge0$，得到原问题的[完整可行性](../ILeanSafeAutonomyCBF/Adaptive/Objective.lean#L245)。物理状态、控制及时间区间均不改变。

**检验与限制**　[反例 133](Assumptions.md#pacbf-133)删去主链一级初值后，增广过程仍可行，物理输出在 $t=1$ 触零、随后为负。[独立二阶正例](LibraryUsage.md#pacbf-process)在相同输入盒和目标下验证完整初值。这里不构造全时解，也不从逐点有解推出存在可行过程。物理代价、原增广代价及归一化代价的可积性分别核实。投影只传递可行性，不含最优性结论。前述[固定比例标定](#objective63)比较的是同一增广可行域上的两个目标。

<a id="theorem63"></a>

## 定理 6.3　从提前激活到逐步可行

### 先固定量词

1. **起点**　“初态不在边界”允许初态位于外部。对原问题还需初态可行。反例 122 取安全集内部，且主链、辅助链初值均合格。
2. **激活**　书中 (6.12) 写上确界，激活段落又指定一对控制使 (6.11) 和 (6.12) 同时取等。[执行行激活](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveQP.lean#L48)要求同一可行决策使主行和每条辅助行同时取等。[首次激活](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveFeasibility.lean#L25)要求最早时刻实际取得，允许 $t_a=0$。上确界为零是另一种读法。
3. **最后可行时刻**　[物理可行前缀](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveFeasibility.lean#L21)取固定实验区间 $[0,T]$ 上、从原初态出发存在可行控制的最大前缀长度。若只有上确界且端点不可行，不能直接使用这个谓词。它也不同于从当前实际状态出发的剩余时域可行性。
4. **所保证的对象**　区分每个冻结程序非空、每步能选到最优解、每个最优选择执行后仍可继续、整段满足真实约束以及全程积分最优。

### 原证明的两处推理

第 83 页先将[定理 6.2](#theorem62)用于非严格安全与控制行的等价性。严格正性与非负性有差别，允许重新选取罚权也不保证给定辅助初值及既定反馈能够实现。即使已知某条控制律在激活后仍可行，还需证明实际优化器选择的每个后继都处于可行域。若优化器指定了择优规则，应把转移限制为该规则可达的后继。

**采样读法的否定结果**　[反例 122 总命题](../Tests/Counterexamples/PACBFActivation.lean#L168)取 $T=t_{\rm fea}=2$，两条执行行在 $t_a=0$ 同时取等，首步最优解唯一，保持 1 秒后主行至多为 $-1$。[同一模型的书式上确界](../Tests/Counterexamples/PACBFActivation.lean#L123)在 $x>0$ 时是 $+\infty$。[辅助行](../Tests/Counterexamples/PACBFActivation.lean#L141)在任意正保持时刻已经失效。因而只否定按采样点施加约束、用实际行取等定义激活的推论，不能据此否定字面上确界取等或逐时执行的版本。见[计算过程与全部核查点](Assumptions.md#pacbf-122)。

### 可证明的替代条件

取包含采样时刻信息的集合族 $K_k$。从 $y_k\in K_k$ 出发，验证以下四项。

| 前提 | 如何落实 |
| --- | --- |
| 每个节点有硬行见证，包含末节点 | 用[逐点消元](#program63)，或给定当前盒内的显式输入。 |
| 非末节点的最小值实取 | 可用紧子水平集条件，或直接证明最优决策。 |
| 每个最优决策有实际后继 | 给出动力学解或经过核验的采样更新。不能因无后继而让全称命题空真。 |
| 每个这样的后继属于 $K_{k+1}$ | 验证保持段与域的不变性，必要时将集合缩至可继续执行的子域。 |

[PACBF-059](TheoremIndex.md#pacbf-059) 按剩余步数归纳。零步时只检验当前节点的可行性。归纳步先取到最优解，再对任意最优分支的每个实际后继应用归纳假设。故 $N$ 次转移覆盖 $N+1$ 个可行节点。[PACBF-060](TheoremIndex.md#pacbf-060) 给出否定全称单步保证所需的一条失败分支。这套条件足以保证递归可行，未声称每项对特定控制器都必要。

[PACBF-061](TheoremIndex.md#pacbf-061) 利用定理 6.1 验证一条具体保持段。假设 $a<d$，固定 $(u,\nu,r)$，实际解在 $[a,d)$ 满足两类硬行与时变输入盒，且这些测试在 $[a,d]$ 内的通过时刻集合闭。由 $[a,d)$ 的闭包得到端点通过，在整个闭段获得增广安全。终点可以沿用原硬决策，按新软行重选松弛量。无需原 CLF 松弛值在整段保持有效。若输入盒边界和各行余量沿保持解连续，可通过闭集的连续原像验证上述闭性。若下一段使用不同的硬约束，须另行核验。该结论不从一个采样时刻的取等自动推出整段执行。

[独立下游正例](../integration/Downstream/IntegralDemo/AdaptiveQP.lean#L60)在积分器上构造归一化程序，用输入盒 $[1,1]$、末权重目标 1 和非负半轴验证任意有限步，另有 60 步调用。[连续保持正例](../integration/Downstream/IntegralDemo/AdaptiveQP.lean#L74)对实际解 $x(t)=1+t$ 验证任意正长度闭段及更换目标后的端点可行性。

<a id="sampled-activation"></a>

### P1-02 · 两种激活与两种时间

[审查报告第 10 页的整改记录](Chapter6Remediation.md#p1-02)对应书页 82–83（PDF 第 98–99 页）。固定同一组增益、状态、时刻和末权 $r$。记冻结程序主行为 $F(w,r)$，原证书中的联合决策域为 $B$。实际执行时还可能叠加更窄的时变输入盒。

| 事件 | 要求 |
| --- | --- |
| [执行行激活](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveQP.lean#L48) | 实际决策可行，所选 $w$ 使 $F(w,r)=0$，同时每条辅助行取等。 |
| [上确界激活](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveFeasibility.lean#L157) | 同一决策可行、每条辅助行取等，且 $\sup_{v\in B} F(v,r)=0$。固定 $r$，不对末权再求上确界。 |

实际硬决策域包含于 $B$ 时，[PACBF-090](TheoremIndex.md#pacbf-090) 证明上确界激活等价于执行行激活并且所有 $v\in B$ 都满足 $F(v,r)\le0$。因此[PACBF-091](TheoremIndex.md#pacbf-091) 给出上确界激活推出执行行激活，反向需要排除严格正的竞争行。实际输入已经提供可行见证，这一步无需紧性。把冻结行换成书式 (6.12) 时，[PACBF-092](TheoremIndex.md#pacbf-092) 要求逐决策核对展开式。只在实际执行输入上相等不足以转移上确界。

[首次采样激活](TheoremIndex.md#pacbf-088)要求该序号激活且所有更早序号均未激活。[PACBF-089](TheoremIndex.md#pacbf-089) 将序号映射到非负单调时钟上的网格事件。连续时间取等可能早于首次采样取等。[反例 130](Assumptions.md#pacbf-130) 的实际行在 $1/4$ 秒首次为零，随后至第 1 秒前严格为负。上确界在第 1 秒首次为零。两者在一秒网格上均于第 1 秒首次取等。

**两条证据的分工。** 反例 122 有非空辅助块，但所用上确界为正无穷。反例 130 使用相对阶一和空辅助族，同时检验了两种激活。它否定由提前激活直接推出每个采样 QP 都可行的推论，范围限于采样处施加硬约束、物理输入零阶保持的读法。若额外要求非空辅助块且两种激活同时成立，这两个反例均未证明该加强命题为假。

<a id="sampled-recursion"></a>

### 哪些条件能保证递归可行

**一步。** [PACBF-093](TheoremIndex.md#pacbf-093) 给出充要条件。当前程序存在最优决策，每个最优决策至少有一次真实运行，且每个实际后继都能通过下一程序的硬约束判据。下一节点重选控制、末罚权及松弛。程序的硬约束判据已经消去了自由软松弛和非负末权。当前取等不包含上述后继信息。

**有限多步。** 对固定终点 $T=k+N$，[PACBF-094](TheoremIndex.md#pacbf-094) 给出 [PACBF-059](TheoremIndex.md#pacbf-059) 的逆向构造。递归可行等价于存在一族[集合](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveFeasibility.lean#L198) $K_j$，包含当前起点，各节点有硬约束见证，非终点有最优决策，每个最优决策有运行且所有后继均落入 $K_{j+1}$。必要性取从第 $j$ 步起仍能递归执行 $T-j$ 步的状态集合。该刻画不强求一个与时域无关的共同不变集。

**实际保持段。** [PACBF-095](TheoremIndex.md#pacbf-095) 将 [P1-01 的沿解安全](TheoremIndex.md#pacbf-084) 接到终点可行性。若半开段逐时通过真实硬行与物理输入盒，且通过时刻集合在闭段上为闭集，检查可延伸至端点。保留硬决策并重选终点软松弛即可给出后继见证。这不依赖主行上确界。[PACBF-096](TheoremIndex.md#pacbf-096) 再取 $K_j$ 为双链安全且当前程序可行的状态。在严格递增时钟、正则与符号、每段辅助证书、最优解存在和每个最优决策均有保持解的前提下，对全部真实保持解验证上述段内条件即可归纳。转移关系 [holdStep](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveFeasibility.lean#L267) 直接使用动力学，不事先排除不安全解。

**在反例 130 上应用。** 从激活状态出发的每个可行指令都有保持解。后继可行当且仅当 $u_2=-1$。只在第 1 秒的该状态加入这一条件，后续每个边界点的原约束就[自动强制同一物理输入](../Examples/PACBFSampledContinuation.lean#L32)。在单位采样时钟上，按最优解唯一性和真实解唯一性归纳，得到[从原初态任意有限步递归可行](../Examples/PACBFSampledContinuation.lean#L97)。这里直接检验实际后继，无需假设第一个保持段逐时通过主行。

**反向检验。** [积分器正例](../Tests/PACBFSampledHold.lean#L121) 证明任意严格递增时钟下的任意有限步递归可行。严格正初值下，唯一最优零输入让状态恒定，主行严格为正，两种激活均不发生。因此提前激活也非该采样语义下的必要条件。该结论不提供无限时间覆盖或全局解存在的一般保证。另见[含非空辅助行的下游调用](LibraryUsage.md#pacbf-sampled)。

<a id="remark63"></a>

## 备注 6.3　目标顺序和有界扰动

**固定当前状态**　改变 $p_i^*$ 只改软行和目标函数、保持硬域及主行时，[PACBF-051](TheoremIndex.md#pacbf-051) 证明可行性双向保持，与目标是否减小无关。若把目标直接设为当前状态或对 $r$ 增加上限，适用条件已改变。$p_m^*$ 进入末项代价，$p_i^*$ 在 $i<m$ 时通过跟踪误差进入软行。

**比较两条执行**　[PACBF-058](TheoremIndex.md#pacbf-058) 需要一个跨轨迹事实，例如在较大目标首次激活时，较小目标对应的执行也激活。仅有参数大小关系不能提供这一事实。[反例 123](../Tests/PACBFRemark.lean#L280)给出两个采样节点上的差异，两次均从 $t_a=0$ 开始激活。从目标 1 改到 $1/2$ 后，下一节点从可行变为不可行。见[整族公式及读法限制](Assumptions.md#pacbf-123)。[持续饱和加强版](#pacbf-retarget)核查较大目标始终取边界的情形。

**有界噪声**　[PACBF-053](TheoremIndex.md#pacbf-053) 对固定决策验证
$\forall e\in[-\rho,\rho],\ A(w)+e+rB\ge0\iff A(w)-\rho+rB\ge0$，其中 $\rho\ge0$。量词顺序为先选决策、后容许扰动。[余量测试](../Tests/AdaptiveFeasibility.lean)给出标称取等及增加单位余量的对照。若误差经负系数进入、作用于状态测量、改变输入域或影响后续轨迹，须先构造统一有效的行下界，并对所有允许扰动的实际后继核查留域。只试一个正端点不能提供这类保证。

<a id="pacbf-retarget"></a>

### 备注 6.3 · 持续饱和与改变目标后的递归可行性

原书第 83 页（PDF 第 99 页），[审查报告第 15 页](第6章_自适应控制障碍函数理论库只读审查报告_92558e0.pdf#page=15)。在固定状态只改软行或目标，仍可沿用原来的硬约束见证。跨采样节点时，最优输入会改变下一次求解的状态。仅比较目标大小无法比较两个实际后继。

**反例与适用范围**　[反例 135](Assumptions.md#pacbf-135) 加强反例 123。两次最优执行的主行均在起点取等。大目标的唯一最优控制对任意未来时刻持续取下界，且[每个有限采样前缀都递归可行](../Tests/PACBFSaturationRecursive.lean#L55)。小目标的唯一首步最优决策保持一秒后，[后继对任何目标均不可行](../Examples/PACBFSaturation.lean#L301)。

| 读法 | 结论 |
| --- | --- |
| 逐时最优控制持续取边界，执行行在起点激活 | 上述模型满足两个前提，调小目标的采样递归推论失败。 |
| 可行性要求所有输入都取边界 | [实际有内部可行输入](../Examples/PACBFSaturation.lean#L275)。若要求同一联合输入由可行性唯一确定，可用下文更强条件。 |
| 式 (6.12) 的上确界取等 | 两个首步取值均[不满足该条件](../Tests/PACBFSaturationScope.lean#L262)。不能据此判定这一读法。 |
| 只要求存在某个可行策略 | 改变目标后原大目标策略仍[全时可行](../Tests/PACBFSaturationScope.lean#L279)，无需保持新目标下的最优性。 |
| 每个时刻都重新求解并实际执行新最优输入 | 小目标下[存在短时解](../Tests/PACBFSaturationScope.lean#L227)，任一这样的经典闭段解都满足 [$T<2$](../Tests/PACBFSaturationScope.lean#L131)。上界来自新闭环的状态估计，精确时长待定。 |

**一步判据**　记 $Q$ 为原目标，$R$ 为新目标。两个程序共用转移关系 `step`。在第 $i$ 个节点、状态 $x$ 处，`CanAdvance` 表示至少存在一个最优解，且每个最优解至少对应一次实际转移。`Next` 汇集所有最优解的全部后继，保留其中不可行的状态。令 $C_Q^N(i)$ 为可继续 $N$ 步的状态集，$C_Q^0(i)$ 为冻结可行集。[PACBF-108](TheoremIndex.md#pacbf-108) 给出
$$
x\in C_Q^{N+1}(i)\quad\Longleftrightarrow\quad
\mathrm{CanAdvance}_Q(i,x)\ \land\
\mathrm{Next}_Q(i,x)\subseteq C_Q^N(i+1).
$$
只检验包含关系会漏掉没有最优解或某个最优解无实际后继的情形。

**三种补充条件**

1. **共同可延续域。** 已有参考程序的域族 $K_i$，在其中验证新程序可推进、所有新后继留在 $K_{i+1}$，并验证终端可行性迁移。[PACBF-109](TheoremIndex.md#pacbf-109) 得到新程序的同一域族。
2. **后继包含。** 终端可行性可迁移，且在参考程序可推进处，新程序也可推进并满足 $\mathrm{Next}_R(i,x)\subseteq\mathrm{Next}_Q(i,x)$。[PACBF-110](TheoremIndex.md#pacbf-110) 对剩余步数归纳。包含方向保证新目标没有未经参考程序检验的后继。该条件充分，[独立下游正例](LibraryUsage.md#pacbf-retarget)证明它并非必要。
3. **可行性唯一确定联合输入。** 仅更换软行和代价，且新目标最优值可取。把新决策的软松弛改成参考软行的值，即得到同输入的参考可行决策。若所有参考可行决策都使用同一实际联合输入，且转移只依赖当前节点、状态和此输入，则 [PACBF-111](TheoremIndex.md#pacbf-111) 给出迁移。只固定物理输入而允许辅助输入改变状态时，还需验证后继覆盖。

**何时共同域也是必要的**　[允许逐节点任意切换](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveRetarget.lean#L34)要求每次可任选 $Q$ 或 $R$，并对所选目标的每个最优解及其全部实际后继继续验证，末节点两个程序均可行。[PACBF-112](TheoremIndex.md#pacbf-112) 证明，对固定起点及有限终点 $T$，该性质等价于存在包含起点、对两程序都保持的同一域族。必要性取第 $i$ 个域为还能任意切换 $T-i$ 步的全部状态，充分性对剩余步数归纳。[PACBF-113](TheoremIndex.md#pacbf-113) 取两个常值目标序列，得到分别递归可行。

这些条件不要求目标有大小顺序。按节点作出的结论不包含采样间安全性。使用实际保持段时，应独立检查保持期间的状态或执行行，参见[保持裕量](#hold-margin)。

<a id="acc-force"></a>

## 第 6.2.3 节与式 (6.23)　物理力、采样与制动能力

**结论的范围**　原书讨论两种变化。制动能力下降会收缩输入区间，噪声会改变实际轨迹。即便起点的完整决策可行，零阶保持也可能立即越过力界。[反例 124](Assumptions.md#pacbf-124)量化这一差距。另有[一条显式策略](#acc-policy)可以在指定的两类道路和扰动下安全执行 30 秒。该策略给出可行性见证。下文[单独比较首段最优命令与备用反馈](#hold-margin)。

### 模型和量纲

复用[第 4 章车辆参数](../Examples/ACCTable.lean)，在[本节初态](../Examples/PACBFForce.lean#L24)单独指定 $x=(v,z)=(20,100)$，不沿用第 4 章的初速 $6$。前车速度 $v_p=13.89$，跟踪目标 $v_d=24$，速度范围 $[0,30]$，单位均为 m/s。质量 $M=1650$ kg，重力加速度 $g=9.81$ m/s²，最小车距 $l_p=10$ m，采样间隔 $\Delta=0.1$ s，跟踪系数为 10。记

$$
b=z-l_p,\qquad s=v_p-v,\qquad a(v,u)=\frac{u-F_R(v)}{M},\qquad
F_R(v)=0.1+5v+0.25v^2\quad(v>0).
$$

在正速度区，$\dot z=s,\ \dot v=a(v,u)$。[动力学桥接](../Examples/PACBFVehicle.lean#L51)明确使用 $v>0$，从而可以用光滑延拓计算 Lie 导数。实际 300 段证明使用含阻力的物理模型，并证明解不离开正速度区。

$$
\ell(t)=-c_d(t)Mg\ \le u(t)\le\ h(t)=c_a(t)Mg. \tag{6.23}
$$

[时变力界](../ILeanSafeAutonomyCBF/Adaptive/TimedForce.lean#L24)允许两个系数独立变化。原式要求系数严格正。为接入式 (6.17) 的时变盒，此接口另假设全局 Lipschitz 性。实验取 $c_a=0.4$。[PACBF-062](TheoremIndex.md#pacbf-062)、[PACBF-063](TheoremIndex.md#pacbf-063)、[PACBF-064](TheoremIndex.md#pacbf-064)、[PACBF-065](TheoremIndex.md#pacbf-065) 给出两侧正则性、成员等价和零力见证。[除以质量](../Examples/PACBFForce.lean#L74)得到 $[-c_dg,c_ag]$，[净加速度](../Examples/PACBFForce.lean#L81)还要两端同时减去 $F_R(v)/M$。图中的 $u/M$ 与 $\dot v$ 数值可以不同。

### 增广与执行行

[二阶模型](../Examples/PACBFVehicle.lean#L44)采用恒等增益，$p=p_1$ 是辅助状态，$\dot p=\nu$，$r=p_2$ 是当次末权。[物理相对阶为二](../Examples/PACBFVehicle.lean#L55)，[辅助相对阶为一](../Examples/PACBFVehicle.lean#L68)。辅助约束为 $\nu+p\ge0$，末权要求 $r\ge0$。按乘积法则，

$$
\psi_1=s+pb,\qquad
\dot\psi_1+r\psi_1=-a(v,u)+(p+r)s+(\nu+rp)b.
$$

[实际行](../Examples/PACBFVehicle.lean#L167)与[核对余项后的展开式](../Examples/PACBFVehicle.lean#L240)一致，项 $\nu b$ 不能遗漏。[增广初值](../Examples/PACBFVehicle.lean#L187)同时检查 $b,\psi_1,p$。[定义 6.1 证书](../Examples/PACBFVehicle.lean#L260)及[展开证书](../Examples/PACBFVehicle.lean#L272)针对尚未施加时变力盒的系统。力盒内的实际共同决策另用[冻结程序等价式](../Examples/PACBFACC.lean#L62)验证。这样可以把“求上确界时有足够的力”和“这条道路能提供所需的力”分开。

### 整段允许的恒力

同一 $u$ 在 $[a,d]$ 合法当且仅当

$$
\max_{t\in[a,d]}\ell(t)\le u\le\min_{t\in[a,d]}h(t).
$$

[PACBF-066](TheoremIndex.md#pacbf-066) 给出两个可独立选取的极值时刻。若制动和驱动系数在这段均不增，[PACBF-067](TheoremIndex.md#pacbf-067) 将检查化为末端一次。只知道力界的 Lipschitz 常数 $L_\ell,L_h$ 时，[PACBF-068](TheoremIndex.md#pacbf-068) 给出充分条件 $\ell(a)+L_\ell(d-a)\le u\le h(a)-L_h(d-a)$。所有界均以 N 计。力盒包含零不保证通过障碍行。

**压力测试**　图 6.1 提供了制动能力下降的场景。检验选取一个采样周期作为下降时长，把本地起点设为 $0$，并将系数在两端作常数延拓。该时长与本节起点的组合由本库选定，未从图线反推激活时刻或最优控制。

$$
c_d(t)=\max\{0.20,\ 0.37-1.7\max(t,0)\}.
$$

在 $[0,0.1]$，下界从 $-5989.005$ N 上升到 $-3237.3$ N。[反例 124](../Tests/Counterexamples/PACBFForce.lean#L43)证明旧下界 $u_0$ 在所有正时刻都不合法。段内超限量为 [每秒 27517.05 N 乘以已过秒数](../Tests/Counterexamples/PACBFForce.lean#L22)，末端为 $2751.705$ N。[变化率裕量](../Tests/Counterexamples/PACBFForce.lean#L59)恰好给出最小可保持力 $-3237.3$ N。[加强检验](../Tests/PACBFSample.lean#L51)在同一初态用完整鲁棒程序验证两组决策均可行。保持 $u_0$ 后，[任意状态和松弛](../Tests/PACBFSample.lean#L39)均无法修复违法的物理力。修正力在此处只解决整段力界，轨迹安全另证。

### 归一化与图 6.1–6.5

第 84 页的 $u_{\rm lim}=(c_ag)^2=15.397776$ 是 $(u/M)^2$ 在本例力盒上的上确界。一般情形的[充要条件](../Tests/PACBFCalibration.lean#L39)是同一时刻 $c_d\le c_a$。[数值检验](../Tests/PACBFCalibration.lean#L71)使用精确有理数。若改用净加速度平方，即使 $c_d=c_a=0.4$，在 $v=20$ 的最大制动端也会[超过该尺度](../Tests/PACBFCalibration.lean#L79)。

取 $\eta=e^{-12}$。原例 $c_0=\eta,\ W_1=2\eta,\ P_1=Q=1/2$ 的和为 $1+3\eta$，再加 $p_{\rm acc}=\eta$ 则为 $1+4\eta$。[两种计数](../Tests/PACBFCalibration.lean#L23)都不等于 1，不能直接套用[权重和为一的接口](../Tests/PACBFCalibration.lean#L29)。若要标准化，在固定同一目标的全部项后可统一除以总和。正比例缩放不改变同一可行集上的优劣次序。

第 84 页的末项尺度写作 $p_{1,\max}^2$，式 (6.22) 惩罚的是末权偏差。本例将同一数值尺度用于 $p_2$ 的偏差。[本库冻结目标](../Examples/PACBFACC.lean#L34)取

$$
\frac{\eta(u/M)^2+2\eta\nu+\tfrac12\delta_1^2+\eta\delta_{\rm acc}^2+\tfrac12(r-1)^2}{u_{\rm lim}} .
$$

[二次表示](../Examples/PACBFACC.lean#L47)与权重和条件分别核验。两个跟踪目标为 $p_1^*=0.1,\ v_d=24$，[软行](../Examples/PACBFACC.lean#L38)松弛可自由选取。上述参考尺度不充当 $\nu$、末权或松弛的硬上限。目标自身也不能强制实际反馈保持可行。

| 图与书页 | 可从图文得到的证据 | 本库的验证边界 |
| --- | --- | --- |
| 6.1，第 84 页 | 以车距余量为横坐标，随接近前车从右往左读。制动界在激活后收缩，图中标记了 HOCBF 算例的失效。 | 核查归一化和恒力保持。[固定第一权重](../Examples/PACBFVehicle.lean#L180)时执行行与第 4 章 HOCBF 行相同。 |
| 6.2，第 85 页 | 横轴为净间距 $b(x(t))$（m），纵轴为 $u(t)/M$（m/s²）。时间沿箭头大体从右往左，虚线标出驱动上界和各制动下界。 | [五种固定路面与打滑情形](#pacbf-figures)分别辨认。图中没有独立的速度轨迹。 |
| 6.3，第 85 页 | 三幅子图共用时间横轴（s），自上而下为 $u(t)/M$、$p_1(t)$、$p_2(t)$。中图图例适用于三幅子图。 | 图示罚权变化依赖所选目标和轨迹，不能推出所有较弱制动能力下均无安全策略。 |
| 6.4、6.5，第 86–87 页 | 固定 $c_d=0.23$，比较一倍和两倍噪声。图中两倍噪声 HOCBF 的失效标记约为 6.9 s。 | 检查两组初值裕量。一倍幅值下给出逐路径证明。图示时刻与随机轨迹未作为 Lean 结论。 |

<a id="pacbf-figures"></a>

#### P3-01 · 图 6.2–6.3 的道路编号和纵轴

书页 84–85（PDF 第 100–101 页）。第 84 页给出 $T=30$ s、$p_1(0)=p_1^*=0.1$、$p_2^*=1$ 以及上文的 $e^{-12}$ 权重。$p_2^*$ 是目标，实际末罚权可变化。按两图图例分别转录后，均得到以下前五条曲线。最后一列对照[图 6.8](#racbf-figures)，同一颜色在两组图中可对应不同的制动能力。

| $c_d$ | 图 6.2、6.3 的曲线 | $-c_d g$（m/s²） | $-c_d M g$（N） | 图 6.8 的曲线 |
| --- | --- | ---: | ---: | --- |
| 0.40 | road 1 蓝 | −3.924 | −6474.6 | 无此固定路面 |
| 0.35 | road 2 橙 | −3.4335 | −5665.275 | road 1 蓝 |
| 0.30 | road 3 黄 | −2.943 | −4855.95 | road 2 橙 |
| 0.26 | road 4 紫 | −2.5506 | −4208.49 | road 3 黄 |
| 0.23 | road 5 绿 | −2.2563 | −3722.895 | road 4 紫 |
| 随时间下降 | slipping 浅蓝 | 随时间变化 | 随时间变化 | slipping 绿 |

**单位换算**　$u$ 是纵向控制力（N）。各图绘制的控制量为单位质量控制力 $u/M$，上界 $c_a g=3.924$ m/s²。以图 6.2 的 road 2 为例，$M=1650$ kg，$v=20$ m/s 处阻力为 $200.1$ N。取制动力下界时，[Lean 核验](../Tests/AdaptiveACCFigures.lean#L41)得到 $u/M=-3.4335$ m/s²。按[物理方程](../Examples/ACCUnits.lean#L78)扣除阻力后，$a=u/M-667/5500\approx-3.55477$ m/s²。速度方程含扰动时还需加上 $e$ 才得到 $\dot v$。图 6.3 未另标罚权单位。按本库恒等增益模型 $\psi_1=s+p_1 b$ 和 $\dot\psi_1+p_2\psi_1$ 做量纲分析，$p_1,p_2$ 均有时间倒数的量纲。

**证据范围**　图例和坐标轴来自人工逐图核对。[转录列表检查](../Tests/AdaptiveACCFigures.lean#L33)区分两套道路编号。图 6.2、6.3 的 road 2 为 $0.35$，先前误列的 $0.33$ 与这里的制动系数无关。打滑曲线只表示 $c_d(t)$ 下降，图 6.1 的端点及本库自定的单段压力测试时长另见[式 (6.23)](#acc-force)。以五个固定力盒分别调用[指定 PACBF 反馈](../Tests/AdaptiveACCFigures.lean#L54)，在库内半幅预算 $(2,0.45)$ 下均有 300 步保证。半幅预算和该反馈用于补充检验，图示曲线不提供重放原控制器所需的逐点决策和松弛数据。

**固定增益的对照**　对 $0<v\le30$ 且 $s+0.1b\ge0$ 的状态，取 $\nu=0,\ p=0.1,\ r=1$。[名义共同见证](../Tests/PACBFSample.lean#L66)证明 $u=-3237.3$ N 在上述变化界内满足完整名义程序，也属于第 4 章固定输入盒下的 HOCBF 输入集。因而仅凭约束激活，不能推出这些前提下的逐点无解。该结论不假设下一采样点仍满足一级条件，也未证明仿真中选择的控制器采用这一见证。

<a id="acc-recovery"></a>

## 第 87 页　负值何时能恢复

原书以线性扩展增益讨论 $\psi_1<0$ 时的恢复，正文中的式号写作 (8.9)。这里直接核查所展示的不等式。令 $y=\psi_1,\ r=p_2$，实际残差为 $q=\dot y+ry$。若 $q\ge0,\ r>0$，负值处有 $\dot y\ge-ry>0$。这一步只控制增长方向。若一级曾经为负，就已失去该层从初始时刻起始终非负的性质，后续过零也不会改变这段历史。

**复用[反例 121](Assumptions.md#pacbf-121)**　沿同一条已验证闭环轨迹，$y(t)=-e^{-t}$，导数 $e^{-t}>0$。取 $r=1$ 时，[实际末行恒为零](../Tests/PACBFRecovery.lean#L36)，任意有限正时间仍有 $y<0$。保持物理及辅助轨迹不变，将末权换为 $1/2$，[实际输入仍合法且末行严格正](../Tests/PACBFRecovery.lean#L54)，$q=e^{-t}/2$。但从 0 到 $t$ 的[累计加权残差仍小于 1](../Tests/PACBFRecovery.lean#L73)，恰好还差 $e^{-t/2}$。这个例子针对标量恢复推理，并非对图 6.5 的数值复现。

**精确条件**　[恢复接口](../ILeanSafeAutonomyCBF/Adaptive/Recovery.lean#L25)给定闭段 $[a,d]$ 上的真实导数，要求导数和权重连续。设

$$
E(t)=\exp\!\left(\int_a^t r(u)\,du\right),\qquad
J(t)=\int_a^t E(u)q(u)\,du .
$$

[PACBF-069](TheoremIndex.md#pacbf-069) 证明 $E(t)y(t)=y(a)+J(t)$。当 $q\ge0$ 时，$J$ 单调不减。对 $a\le t\le d$，

| 截至 $t$ 的目标 | 充要条件 | 证明 |
| --- | --- | --- |
| 存在 $s\in[a,t]$ 使 $y(s)\ge0$ | $J(t)\ge-y(a)$ | [PACBF-070](TheoremIndex.md#pacbf-070) |
| 存在 $s\in[a,t]$ 使 $y(s)>0$ | $J(t)>-y(a)$ | [PACBF-071](TheoremIndex.md#pacbf-071) |

**可计算的时限**　若 $y(a)<0,\ r\ge0$ 且 $q\ge\varepsilon>0$，[PACBF-072](TheoremIndex.md#pacbf-072) 给出 $J(t)\ge\varepsilon(t-a)$。只要区间覆盖 $a-y(a)/\varepsilon$，[PACBF-073](TheoremIndex.md#pacbf-073) 保证有唯一过零时刻 $s\le a-y(a)/\varepsilon$，此前严格负，之后至段末严格正。到时限可能刚好为零。取 $y(t)=t-1,\ r(t)=(1+t)/2$，在 $[0,3]$ 上可选 $\varepsilon=1/2$，[时限为 2](../Tests/PACBFRecovery.lean#L100)，[时刻 1 刚好补足缺口](../Tests/PACBFRecovery.lean#L108)。

恢复前的物理间距安全要单独核查。此证明要求实际导数成立，不能将扰动跳变处的差分直接代入，也不从仿真中的短暂回升推导必然恢复。若使用其他增益，要重新检查负半轴的符号及比较估计。

<a id="acc-robust"></a>

## 两个噪声通道与逐点可行性

将速度噪声按其对相对速度的贡献记为 $w$，若原始误差加在自车速度上便取其相反数，对称区间不变。加速度噪声记为 $e$。沿每个实际解要求

$$
\dot b=s+w,\quad \dot s=-a(v,u)-e,\quad \dot p=\nu,\quad
|w|\le\rho,\quad |e|\le\sigma .
$$

这里假定实际状态可用，阻力按实际速度计算。测量误差若还进入反馈或阻力函数，须另行估计其影响。本模型不假设独立采样、等概率或某个特定随机种子。

**先选输入，再量化扰动**　令 $H=s-\rho+pb$。[PACBF-074](TheoremIndex.md#pacbf-074) 证明 $H\ge0$ 等价于对每个 $w$ 都有 $s+w+pb\ge0$。以 $H$ 作为可微的一级量，无需对 $w$ 求导。若 $p\ge0$，同一组 $(u,\nu,r)$ 对所有允许的 $w,e$ 均使 $\dot H+rH\ge0$，当且仅当

$$
R(u,\nu,r)=-a(v,u)-\sigma+\nu b+p(s-\rho)+rH\ge0 .
$$

[PACBF-075](TheoremIndex.md#pacbf-075)、[PACBF-076](TheoremIndex.md#pacbf-076) 表明该行对名义行的收紧量恰为 $\sigma+(p+r)\rho$。这里的等价性对应收紧后的 $H$，没有将含时变 $w$ 的瞬时一级直接微分。当初始 $b,p,H$ 非负，段内始终满足 $\nu+p\ge0,\ r\ge0,\ R\ge0$ 时，[PACBF-077](TheoremIndex.md#pacbf-077) 依次保持 $p,H,b$ 非负，并给出实际一级非负。只在采样点检查 $R$ 不满足这一定理的前提。

**消去决策**　[PACBF-078](TheoremIndex.md#pacbf-078) 检查力盒、辅助行、末权、收紧行与两类软行。加速度关于力单调不减，$\nu\ge-p,\ r\ge0$ 均无额外上限，松弛自由时，[PACBF-079](TheoremIndex.md#pacbf-079) 和[车辆实例](../Examples/PACBFACC.lean#L73)给出

$$
\mathrm{Feasible}\ \Longleftrightarrow\
\ell(t)\le h(t)\ \land\ \big(b>0\ \lor\ H>0\ \lor\ R(\ell(t),-p,0)\ge0\big).
$$

间距正时可提高 $\nu$，收紧一级正时可提高 $r$。两者均非正时，从下端制动、最小辅助输入和零末权得到最大行值。式 (6.23) 自动给出 $\ell\le h$。若 $b=H=0$，[边界条件](../Examples/PACBFACC.lean#L86)精确化为 $a(v,\ell(t))\le-\sigma$，此时提高任一个权重都不能补回制动力。逐点存在不蕴含后继存在。

| 本节初态 $b=90,\ s=-6.11,\ p=0.1$ | $(\rho,\sigma)$ | [一级初始余量](../Tests/PACBFSample.lean#L25) | 可得结论 |
| --- | --- | --- | --- |
| 无噪声 | $(0,0)$ | $2.89$ | 名义一级合格 |
| 一倍 | $(2,0.45)$ | $0.89$ | 下述构造在所有允许路径上有效 |
| 两倍 | $(4,0.9)$ | $-1.11$ | 最坏的初始一级已为负，无法应用本证书。虽 $b>0$ 仍有冻结可行解，不能据此推断碰撞或全程安全。 |

<a id="acc-policy"></a>

## 300 个保持段的物理执行

**道路和策略**　以下是为验证存在性构造的反馈。假设道路的[时变输入盒](../Examples/PACBFTube.lean#L28)始终包含 $[-2475,1650]$ N。这项充分条件同时覆盖[反例 124 的时变道路](../Examples/PACBFTube.lean#L31)和[制动系数 0.23 的道路](../Examples/PACBFTube.lean#L44)。保持 $p=0.1,\ \nu=0,\ r=1$。第 $k$ 个节点读取 $v_k$ 后选择[恒力](../Examples/PACBFTube.lean#L48)，不预知下一段扰动。

| 采样条件 | 保持力 | 速度估计的用途 |
| --- | ---: | --- |
| 前 80 段 | $-2475$ N | 每段降速至少 0.10 m/s，至多 0.21 m/s |
| 此后 $v_k\le6$ | $1650$ N | 保证低速时回升，段内不超过 6.2 m/s |
| 此后 $v_k>6$ | $-1650$ N | 使速度保持在后续允许区间内 |

**闭段证明**　每段的[两个扰动](../Examples/PACBFNoiseFlow.lean#L31)各自连续，在 $[0,0.1]$ 上满足一倍幅值，段与段之间可以切换。[局部物理解](../Examples/PACBFNoiseFlow.lean#L39)以采样点为初值。证明分四步。

1. [解的存在性](../Examples/PACBFNoiseFlow.lean#L120)先将速度限制在 $[1,21]$ 以得到全局 Lipschitz 的辅助动力学，再用[所有解的速度界](../Examples/PACBFNoiseFlow.lean#L110)去掉截断。若初速在 $[3,20]$，则对每个 $0\le\tau\le0.1$，有
   $v_k+(u/1650-0.6)\tau\le v(\tau)\le v_k+(u/1650+0.5)\tau$。
2. 在 $k<80$ 取 $20-0.21k\le v_k\le20-0.10k$，从第 80 个节点起取 $3\le v_k\le12$。[段内速度](../Examples/PACBFTube.lean#L88)始终在 $[3,20]$，[末端速度](../Examples/PACBFTube.lean#L101)满足下一节点要求。
3. 制动时先用[比较增益零的行](../Examples/PACBFTube.lean#L132)控制 $H$，避免预设整个区间 $H\ge0$。驱动时由 $v\le6.2$ 得 $\dot b\ge13.89-6.2-2>0$，先保证 $b\ge0$ 再使用[驱动行](../Examples/PACBFTube.lean#L140)。[闭段比较](../Examples/PACBFPolicy.lean#L26)保持 $b,H$，[实际末权为 1 的行](../Examples/PACBFTube.lean#L147)继而全段成立。实际保持量为 $u,\nu,r$，软行松弛可由当前状态重新见证。此处固定策略满足 $\nu=0,r=1$。[逐段一致性证明](../Tests/PACBFCommand.lean#L86)仅对指定策略应用固定重建。复用到其他决策前须[重新核对硬指令](#execution)。
4. [段内性质](../Examples/PACBFPolicy.lean#L88)用绝对时刻 $k/10+\tau$ 检查输入。[PACBF-080](TheoremIndex.md#pacbf-080) 将策略可行、每种扰动有解、每个解全段安全并进入下一状态集，合成为[任意有限步递归可行性](../Examples/PACBFPolicy.lean#L95)。[PACBF-081](TheoremIndex.md#pacbf-081) 从任意给定的扰动序列中提取相互衔接的实际路径。

**可执行验收**　[变化界](../Tests/PACBFACC.lean#L22)与[固定制动系数](../Tests/PACBFACC.lean#L27)均按 $\eta=e^{-12}$ 实例化。[300 段物理路径](../Tests/PACBFACC.lean#L34)给出每段起点的完整可行指令、实际微分方程、端点拼接、全段 $z\ge10$ m、速度与输入界，以及 $t=30$ s 仍有可行决策。这条策略速度始终不超过 20 m/s，因而不会达到 24 m/s 的跟踪目标。它验证安全与可行性，未断言最优解都会选它、复现原图或具备同样的后继性质。对最优选解的量词请见[定理 6.3 条件版](#theorem63)。

[独立下游调用](LibraryUsage.md#pacbf-acc)只导入总入口，改用另一套无阻力模型，分别检查[过零时限](../integration/Downstream/IntegralDemo/AdaptiveCruise.lean#L38)、[扰动行](../integration/Downstream/IntegralDemo/AdaptiveCruise.lean#L73)、[有限步执行](../integration/Downstream/IntegralDemo/AdaptiveCruise.lean#L106)和[路径提取](../integration/Downstream/IntegralDemo/AdaptiveCruise.lean#L116)，再核对[真实段导数](../integration/Downstream/IntegralDemo/AdaptiveCruise.lean#L128)。

<a id="hold-margin"></a>

## P1-03 · 首段最优命令与备用反馈的保证范围

[反例 131 的推导](Assumptions.md#pacbf-131)使用图 6.4 的一倍扰动幅值和固定制动系数。在首段保持 $u,\nu,r$，第一罚权按 $p(t)=p_0+\nu t$ 演化。扰动按路径量化，不对随机采样给概率结论。记 $R=-a-\sigma+\nu b+p(s-\rho)+rH$，$H=s-\rho+pb$。原鲁棒收紧已在当前时刻扣除扰动影响，仍需考虑随后状态的变化。

| 决策 | 在给定初态能证明什么 | 时间范围 |
| --- | --- | --- |
| [原冻结最优解](../Tests/Counterexamples/PACBFHold.lean#L34) | 唯一最优且 $R(0)=0$。在允许的常值扰动下，充分小的正时刻均有 $R<0$。整段间距仍安全，重选决策仍可行。 | 首个 0.1 s |
| [预留 $1/4$ 的唯一最优解](../Tests/PACBFHoldReserve.lean#L43) | 原主行 $R(t)\ge71/3600$，物理力未变，辅助速率增加 $1/360$。 | 首个 0.1 s，含终点 |
| [备用反馈](../Examples/PACBFHoldBackup.lean#L121) | 任意允许扰动均有解，每个解上均有 $R(t)\ge3963/11000$，各段安全且末端仍可行。首次决策可行但非最优。 | 任意有限步，含 [300 步](../Examples/PACBFHoldBackup.lean#L141) |

### 如何确定首段裕量

[PACBF-097](TheoremIndex.md#pacbf-097) 说明对 $m\ge0$，只减小程序主行的截距 $m$ 等价于保留全部原约束并要求 $R(0)\ge m$。设 $t$ 为采样后的局部时间，$\Delta$ 表示相对采样值的增量。[PACBF-098](TheoremIndex.md#pacbf-098) 给出精确恒等式

$$
R(t)-R(0)=-\Delta a+(p_0+r)\Delta s+(\nu+rp_0)\Delta b
             +\nu t\big(s(t)-\rho+r b(t)\big).
$$

最后一项使用当前状态。设 $p_0,\nu,r\ge0$，整段有 $\Delta a\le At,\ \Delta s\ge-St,\ \Delta b\ge-Bt,\ s-\rho+rb\ge L$。由 [PACBF-099](TheoremIndex.md#pacbf-099) 和 [PACBF-100](TheoremIndex.md#pacbf-100) 得

$$
K=A+(p_0+r)S+(\nu+rp_0)B-\nu L,\qquad R(t)\ge R(0)-Kt.
$$

若 $R(0)\ge \max(0,K)d$，则 $[0,d]$ 上 $R\ge0$。对实际受扰解，再核验初值、两条导数关系和扰动界，[PACBF-101](TheoremIndex.md#pacbf-101) 推出 $b,p,H$ 和实际一级均非负。证书只覆盖给定解，解存在及物理力界另验。五项接口均有[独立下游调用](LibraryUsage.md#pacbf-hold)。

**代入车辆数据**　[速度](../Examples/PACBFHoldFlow.lean#L90)满足 $20\le v(t)\le20+4.3t$，[车距](../Examples/PACBFHoldFlow.lean#L96)至少为 $100-9t$。阻力随正速度增加，[名义加速度不超过初值](../Examples/PACBFHoldFlow.lean#L111)。故可取 $(A,S,B,L)=(0,4.3,9,80)$。在 $m\ge0$ 的[最优解族](../Examples/PACBFHoldOptimum.lean#L143)中，$\nu_m=\nu_0+m/90$，保留 $-\nu L$ 项得到[统一下界](../Examples/PACBFHoldReserve.lean#L70)

$$
R_m(t)\ge m-\left(\frac52-\frac{71m}{90}\right)t .
$$

对整段 $0\le t\le0.1$，[取 $m\ge225/971$ 即充分](../Tests/PACBFHoldReserve.lean#L26)，未主张必要。取便于复核的 $1/4$，则[每对扰动的实际行非负](../Examples/PACBFHoldReserve.lean#L92)，最优代价增加 $\eta/(180D)$，其中 $D=(0.4g)^2$。保持期间保证的是**原主行**，没有要求残差始终不低于初始裕量。软行松弛允许随当前状态重选。

### 首段的最小裕量

对于这个初态和这族收紧 QP，所有 $m\ge0$ 的最优力均相同。因而在给定扰动下可以用同一物理轨迹 $f$ 比较不同裕量，只改变辅助速率和罚权。由[精确平移式](../Examples/PACBFHoldThreshold.lean#L29)及[系数严格为正](../Examples/PACBFHoldThreshold.lean#L36)，

$$
C_f(t)=b(t)+t\big(s(t)-2+r_*b(t)\big)>0,\qquad
R_m(f,t)=R_0(f,t)+\frac{m}{90}C_f(t).
$$

对所有一倍允许扰动、对应的实际解和 $0\le t\le0.1$，取

$$
m_*=\sup_{\omega,f,t}\frac{-90 R_0(f,t)}{C_f(t)}.
$$

[反例 131](Assumptions.md#pacbf-131) 给出严格正的单点需求，上述单侧估计给出统一上界。因此 [$0<m_*\le225/971$](../Examples/PACBFHoldThreshold.lean#L88)。对任意 $m\ge0$，[首段全程可行当且仅当 $m\ge m_*$](../Examples/PACBFHoldThreshold.lean#L93)。这里检验的是固定最优力、辅助速率和末权后，每个时刻能重选两项松弛满足原程序。上确界本身是所有需求的上界，故[最小裕量可以取到](../Examples/PACBFHoldThreshold.lean#L98)，无需假设某条路径达到上确界。[取 $m_*/2$ 仍失败](../Tests/PACBFHoldReserve.lean#L34)。该刻画未计算 $m_*$ 的精确数值。

### 备用反馈的精确统一界

沿用[原策略](#acc-policy)，在 $c_d=0.23$ 道路上从给定初态直接启用。首次 $u=-2475$ N，$\nu=0,\ r=1$，[首次可行](../Examples/PACBFHoldBackup.lean#L34)当且仅当 $m\le13753/11000$。若要求整个状态管内每个节点都可行，则对 $m\ge0$ 的[充要条件](../Examples/PACBFHoldBackup.lean#L97)为 $m\le3963/11000$。达到下界的状态 $(20,91.1)$ 属于第零步状态管，未证明它从指定初态可达。测试以 $m=1/2$ 区分初始可行和[全管保证](../Tests/PACBFHoldReserve.lean#L63)。

[多步证明](../Examples/PACBFHoldBackup.lean#L121)先在每段选定命令，再对所有允许扰动和所有解验证速度、力界、间距、一级与收紧行，并证明后继回到状态管。备用反馈[在初态非最优](../Examples/PACBFHoldBackup.lean#L46)。该证明从原初态执行备用反馈，未证明首段最优后可直接切换，也未证明重复求解收紧 QP 的最优反馈可执行 300 步。

<a id="racbf-definition"></a>

## 第 6.3 节 · 定义 6.2 与式 (6.24)–(6.30)

**结论**　RACBF 用动态下界 $r$ 改变主链需要维持的余量。定理 6.4 有两个不同的结论。在实际执行条件下，原书所列的初值可用于证明主链交集不变。要从这里推出物理安全，还需要保证下界本身不会变负。[反例 125](#racbf-125)定位了这一步。本批从开发提交 `369d497` 开始，止于备注 6.4。

### 对象与量词

物理状态、控制记作 $x,u$，辅助状态、控制记作 $R,\nu$，增广状态 $y=(x,R)$。[固定数据](../ILeanSafeAutonomyCBF/Adaptive/RACBF.lean#L23)统一给定阶数 $m>0$、两个输出以及两组增益。原书写 $R=(r_1,\ldots,r_m)$ 且 $r=r_1$。在库中用输出映射 $r(R)$ 读取该分量，也允许具有相同相对阶的其他输出。主链和辅助链的增益分别写作 $\alpha,\beta$，取同一族时令 $\beta=\alpha$。Lean 下标从 0 开始。

| 式号 | 数学对象 | Lean 核查 |
| --- | --- | --- |
| (6.24) | $\psi_0=b(x)-r(R)$ | [主链余量](../ILeanSafeAutonomyCBF/Adaptive/RACBF.lean#L37)。当 $r\ge0$ 时，$\psi_0\ge0$ 要求 $b\ge r$，并未放宽原物理安全集。 |
| (6.25) | $\dot R=f_0(R)+g_0(R)\nu$ | 使用控制仿射系统 $A$，并核查 $r$ 是阶数 $m$ 的辅助 HOCBF。[二阶证书](../Examples/RACBFSecondOrder.lean#L169)使用双积分器。 |
| (6.26) | $\dot y=F(y)+G(y)(u,\nu)$ | [增广系统](../ILeanSafeAutonomyCBF/Adaptive/RACBF.lean#L40)由[既有增广算子](../ILeanSafeAutonomyCBF/Dynamics/Augmentation.lean#L55)构造，$F=(f,f_0)$，$G$ 为两个输入映射的直和。物理通道不读取辅助输入。 |
| (6.27) | $U_0(t,R)$ | [辅助允许输入](../ILeanSafeAutonomyCBF/Adaptive/RACBF.lean#L44)为满足辅助末行的 $\nu$，同时遵守该系统的输入域。原书的自由标量辅助控制对应原始域 $\mathbb R$。 |
| (6.28) | $\psi_i=\dot\psi_{i-1}+\alpha_i(\psi_{i-1})$ | [递推](../ILeanSafeAutonomyCBF/Adaptive/RACBF.lean#L48)的低阶项沿增广漂移计算，证明低阶输入系数消失。达到阶数 $m$ 时用[带控制的真实末行](../ILeanSafeAutonomyCBF/Adaptive/RACBF.lean#L63)。 |
| (6.29) | $C=\bigcap_{i=1}^m C_i$ | [主链交集](../ILeanSafeAutonomyCBF/Adaptive/RACBF.lean#L51)只检查 $\psi_0,\ldots,\psi_{m-1}$。[辅助交集](../ILeanSafeAutonomyCBF/Adaptive/RACBF.lean#L54)检查 $\phi_0=r,\ldots,\phi_{m-1}$。 |
| (6.30) | 先在 $U\times U_0(t,R)$ 上取主行上确界 | [候选域](../ILeanSafeAutonomyCBF/Adaptive/RACBF.lean#L60)与[实际执行集](../ILeanSafeAutonomyCBF/Adaptive/RACBF.lean#L66)分开。上确界对每个 $y\in C$ 核查，包括没有通过辅助初值检验的点。 |

[固定增益定义](../ILeanSafeAutonomyCBF/Adaptive/RACBF.lean#L71)显式要求物理相对阶、辅助 HOCBF、增广余量的高阶链和相应增益的光滑性。[存在增益版本](../ILeanSafeAutonomyCBF/Adaptive/RACBF.lean#L80)对两组增益作存在量化。两者均以扩展实数表示上确界，保留候选集为空或目标无界的情形。本库使用第 3 章的可微递推、统一相对阶和输入系数检查，增益正则性沿用该接口。这些是所证版本的明确假设，未尝试证明每项正则性均为最弱条件。

令 $P(t,y,u,\nu)$ 为主链真实末行，$Q(t,R,\nu)$ 为辅助链真实末行。[RACBF-001](TheoremIndex.md#racbf-001) 要求在两处使用同一对控制。[RACBF-002](TheoremIndex.md#racbf-002) 从实际输入得到式 (6.30)，[RACBF-003](TheoremIndex.md#racbf-003) 在候选域紧时给出取到最大值的联合输入。[RACBF-004](TheoremIndex.md#racbf-004) 从定义证书得到增广余量的普通 HOCBF 证书。反向直接忽略辅助行会扩大输入域。

### 书面展开与实际控制

对自治输出 $c$ 和增益 $\gamma$，令 $q_0=c,\ q_{i+1}=L_f q_i+\gamma_i(q_i)$。库中按零起始下标把原式的低阶余项写成

$$
O_c=\sum_{i=0}^{m-2} L_f^{m-1-i}(\gamma_i\circ q_i).
$$

在[各低阶组合可逐项微分](../ILeanSafeAutonomyCBF/Adaptive/RACBF.lean#L125)时，[RACBF-005](TheoremIndex.md#racbf-005) 证明真实末行等于
$L_f^m c+L_g L_f^{m-1}c\,u+O_c+\gamma_{m-1}(q_{m-1})$。
分别代入两套系统，[RACBF-006](TheoremIndex.md#racbf-006) 给出两条书面展开不等式和实际执行集的等价关系。[二阶实例](../Examples/RACBFSecondOrder.lean#L261)逐项验证这一对应，见[反例轨迹的展开行取等](../Tests/Counterexamples/RACBFInitial.lean#L127)。

**式 (6.30) 的两种用法**　定义检查上确界。定理中的“满足 (6.30)”按实际控制对满足括号内不等式并属于候选域处理。若只把上确界条件重复一遍，就不能推出当前反馈的实际行值非负。

- 复用[反例 38](Assumptions.md#hocbf-unattained)中的闭非紧集合 $U=\{(u_1,u_2):u_1,u_2\ge0,\ u_1u_2\ge1\}$，取 $\dot x=-x-u_1,\ \dot r=\nu$，两个输出和增益均取恒等映射。则 $Q=\nu+r\ge0$，$P=-u_1-Q<0$。取 $u=(s,1/s),\ \nu=-r$ 并令 $s\downarrow0$，[上确界为零](../Tests/RACBFSelection.lean#L138)。Lean 验证了[定义 6.2 成立且执行集处处为空](../Tests/RACBFSelection.lean#L155)。此例复用编号 38，用于检验从定义到选择的推理，未提供违反安全性的可执行反馈。
- 在[独立下游](../integration/Downstream/IntegralDemo/RACBF.lean#L114)中，两个标量积分器的物理控制不受限。提高 $u$ 可以严格提高主行值，虽然没有最大元，依然可以给出合格的实际输入。[另一个候选输入](../integration/Downstream/IntegralDemo/RACBF.lean#L125)违反主行。可行输入、最大值点和任意候选输入各自需要不同的证据。

<a id="racbf-safety"></a>

## 定理 6.4 · 从集合不变性到物理安全

记 $D=\bigcap_{j=0}^{m-1}\{\phi_j\ge0\}$，其中 $\phi_0=r$，其余层由辅助 HOCBF 递推。库中的[加强初始集合](../ILeanSafeAutonomyCBF/Adaptive/RACBF.lean#L57)为

$$
K=\{(x,R)\in C:\ R\in D\}.
$$

原书第 88 页的初值说明只明确要求 $r(0)>0$。第 89 页的定理给出主链初值，证明中又使用辅助输出全程非负。关键在于“$r$ 是 HOCBF”是函数及其输入域的证书，不会把任意给定辅助初态变成合格初态。

### 分步证明

在给定闭段 $[a,d]$ 上，要求增广轨迹满足真实微分方程，两行使用相同的实际控制对，并在整个区间执行。对需要作非负比较的链，要求其增益在负半轴取非正值。此条件由[负侧符号接口](../ILeanSafeAutonomyCBF/Adaptive/RACBF.lean#L84)单独给出，不能从只在非负半轴定义的 Class K 条件读出。

1. 对余量使用第 3 章的[逐层保持定理](../ILeanSafeAutonomyCBF/HOCBF/ForwardInvariance.lean#L63)。从 $y(a)\in C$ 和主行非负推出 $y(t)\in C$，从而 $b(x(t))\ge r(R(t))$。这一步用 [RACBF-008](TheoremIndex.md#racbf-008)，不要求辅助初值。
2. 从同一增广解提取辅助分量，保留反馈中对物理轨迹的依赖。若 $R(a)\in D$，由式 (6.27) 和 [RACBF-009](TheoremIndex.md#racbf-009) 保持辅助交集，特别有 $r(R(t))\ge0$。
3. [RACBF-010](TheoremIndex.md#racbf-010) 合并两条链，[RACBF-007](TheoremIndex.md#racbf-007) 读出各自零阶不等式，[RACBF-012](TheoremIndex.md#racbf-012) 在给出物理投影满足式 (2.11) 的同时证明 $0\le r(R(t))\le b(x(t))$。
4. 若有独立证据保证 $r(R(t))\ge0$，[RACBF-011](TheoremIndex.md#racbf-011) 可直接与第一步合用。无需证明辅助高阶交集保持。这解释了为什么完整辅助初值是一般充分修正，不能宣称对任意控制器都必要。

### 全时量词

| 给定条件 | 结论 | 证据 |
| --- | --- | --- |
| 对所有从 $C$ 出发的全时解，沿解执行两行，主链增益扩展合格 | 原文式 (6.29) 的主链交集前向不变 | [RACBF-013](TheoremIndex.md#racbf-013) |
| 对所有从 $K$ 出发的全时解，沿解执行两行，两组增益扩展合格 | 双链交集前向不变 | [RACBF-014](TheoremIndex.md#racbf-014) |
| 给定反馈在所有时刻、所有状态执行两行，两组增益扩展合格 | 从双链初值出发保持 $K$ | [RACBF-015](TheoremIndex.md#racbf-015) |
| 给定从 $K$ 出发、实际选择合格的全时解，两组增益扩展合格 | 所有后续时刻均有 $b(x(t))\ge0$ | [RACBF-016](TheoremIndex.md#racbf-016) |

保持定理直接假设相应时间范围上的解，因此无须靠反馈正则性推导存在性。要声称某个初态有可执行的全时轨迹，还须单独给出全时解或前向完备性。反例已同时核查这两点，且控制器满足原书的 Lipschitz 要求。

<a id="racbf-125"></a>

## 反例 125 · 主链安全时物理输出仍会变负

[反例登记](Assumptions.md#racbf-125)与[Lean 汇总命题](../Tests/Counterexamples/RACBFInitial.lean#L137)核查的是没有将 $r(t)\ge0$ 单列为全程假设，也没有要求辅助链完整初值的读法。取 $x$ 表示物理位置、$v=\dot x$，辅助状态为 $(r,q)$。令

$$
\dot x=v,\quad \dot v=-2v-x+u,\quad u\in[-1,1],\qquad
\dot r=q,\quad \dot q=\nu,\quad \nu\in\mathbb R.
$$

物理输出为 $b=x$，两链均为二阶，增益全部取恒等映射。[完整证书](../Examples/RACBFSecondOrder.lean#L257)在整个主链交集上成立。令 $Q=\nu+2q+r$。直接计算有

$$
\phi_1=q+r,\qquad \psi_0=x-r,\qquad \psi_1=v-q+x-r,
\qquad P=u-Q.
$$

从而[实际联合约束](../Examples/RACBFSecondOrder.lean#L280)为 $-1\le u\le1$ 且 $0\le Q\le u$。在任意状态，选择 $u=1,\ \nu=-2q-r$ 都能[达到上确界 1](../Examples/RACBFSecondOrder.lean#L332)。本例实际反馈为 $u=0,\ \nu=-2q-r$，使 $Q=P=0$，[在所有状态执行合格](../Examples/RACBFSecondOrder.lean#L250)。因此失效与无解、上确界不取到或任意选择错误输入无关。

### 同一控制器，三组初值

| 初态 $(x,v)$ 与 $(r,q)$ | 主链 | 辅助一级与物理输出 |
| --- | --- | --- |
| $(1,-3)$ 与 $(1,-3)$ | $\psi_0=\psi_1=0$ | $\phi_1(0)=-2$。复用反例 118 的辅助解 $x(t)=r(t)=(1-2t)e^{-t}$，[恰在半秒后为负](../Tests/Counterexamples/RACBFInitial.lean#L94)。 |
| $(2,-3)$ 与 $(1,-3)$ | $\psi_0=(1+t)e^{-t}>0,\ \psi_1=e^{-t}>0$ | $\phi_1(0)=-2$。[严格内点加强版](../Tests/Counterexamples/RACBFInitial.lean#L172)中 $x(t)=(2-t)e^{-t}$，故 $x(3)=-e^{-3}<0$。 |
| $(2,-2)$ 与 $(1,-1)$ | $\psi_0=e^{-t}>0,\ \psi_1=0$ | $\phi_1(0)=0$。[双链正例](../Tests/Counterexamples/RACBFInitial.lean#L217)给出 $0<r(t)=e^{-t}<x(t)=2e^{-t}$。 |

反馈是全局 Lipschitz 的线性映射，[所有初值均有全时解](../Tests/Counterexamples/RACBFInitial.lean#L60)。首例沿解的[时间控制信号](../Tests/Counterexamples/RACBFInitial.lean#L99)为 $(0,(5-2t)e^{-t})$，在非负时间轴上有 Lipschitz 常数 7。对首例，[反例 118](Assumptions.md#pacbf-118)提供了辅助分量的失效机制，新增部分把它嵌入满足定义 6.2 的真实增广系统，并且验证了式 (6.29) 的交集对该反馈确实前向不变。

**何时也是必要条件**　限定为上述系统、反馈和对角初值 $(x(0),v(0))=(r(0),q(0))=(a,c)$，[精确判据](../Tests/Counterexamples/RACBFInitial.lean#L192)为

$$
\text{从该初态出发的每条全时解均满足 }x(t)\ge0\quad(t\ge0)
\quad\Longleftrightarrow\quad a\ge0\ \land\ a+c\ge0 .
$$

充分性使用定理 6.4 条件版。必要性来自显式解 $x(t)=(a+(a+c)t)e^{-t}$。若 $a<0$，初始时刻就失效。若 $a\ge0$ 但 $a+c<0$，括号内的线性项最终为负。这个等价式只针对上述初态族，不作为一般 RACBF 额外公理。

**对原文的判断**　若把第 87 页“要求 $r(t)\ge0$”读作全程已知的独立前提，则主链结论已经足够推出物理安全，反例不满足这一前提。若要按原证明从辅助 HOCBF 证书推出该前提，第 88 页的 $r(0)>0$ 加上第 89 页的主链初值并不够。此时应补充辅助高阶初值及实际执行条件。这个缺口不否定式 (6.29) 本身的前向不变性。

<a id="racbf-adapt"></a>

## 备注 6.4 · 物理控制究竟能放宽多少

**同一决策的两行之和**　 令 $H(u)=P(t,y,u,0)+Q(t,R,0)$。这里以零为代入值，无需声称零是合法辅助输入。由增广系统的分块形式，[RACBF-017](TheoremIndex.md#racbf-017) 对未加入增益的漂移迭代证明

$$
L_F^j(b-r)(x,R)=L_f^j b(x)-L_{f_0}^j r(R),\qquad 0\le j\le m .
$$

再用相对阶和两条递推链的末层系数条件，[RACBF-018](TheoremIndex.md#racbf-018) 得到主行中辅助输入的系数是辅助行系数的相反数。[RACBF-019](TheoremIndex.md#racbf-019) 于是给出

$$
P(t,y,u,\nu)+Q(t,R,\nu)=H(u).
$$

这一步没有将非线性增益分配到差的两项上，也没有要求两组增益相同。

| 控制域 | 精确结论 |
| --- | --- |
| 辅助输入有任意原始限制 $V$ | [RACBF-020](TheoremIndex.md#racbf-020) 给出 $(u,\nu)$ 联合可行恰当且仅当 $u\in U,\ \nu\in V$，且 $0\le Q(t,R,\nu)\le H(u)$。若 $H(u)\ge0$，还需检验这个区间可达。 |
| 原书的自由辅助输入 | 由辅助相对阶，末层输入线性映射非零。[RACBF-021](TheoremIndex.md#racbf-021) 可令 $Q=0$。[RACBF-022](TheoremIndex.md#racbf-022) 因而证明 $\exists\nu$ 配对可行等价于 $u\in U$ 且 $H(u)\ge0$。 |
| 辅助输入自由且物理域紧 | [RACBF-023](TheoremIndex.md#racbf-023) 先将 $Q$ 固定为零，再在紧物理域上取最大值。联合候选域即使无界，仍可在主链交集上实取式 (6.30) 的最大值。[二阶实例](../Tests/RACBFSelection.lean#L172)直接调用该结论。 |

**固定增益和可变增益的对照**　反例 125 的[物理可行集](../Examples/RACBFSecondOrder.lean#L291)恰为 $[0,1]$，而物理输入盒为 $[-1,1]$。自由调整 $\nu$ 仍无法接受任何负物理输入。[该点的候选域不紧](../Examples/RACBFSecondOrder.lean#L302)，不妨碍最大值实取。

再看一阶积分器 $\dot x=u,\ \dot r=\nu$，固定主增益为恒等映射，辅助增益为 $r\mapsto k r$，$k>0$。[对每个正增益的定义证书](../Tests/RACBFSelection.lean#L97)与[投影判据](../Tests/RACBFSelection.lean#L110)给出

$$
u+x+(k-1)r\ge0 .
$$

在同一初态 $x=2,r=1$，普通 CBF 要求 $u\ge-2$。[三组增益检验](../Tests/RACBFSelection.lean#L121)分别得到

| 辅助斜率 $k$ | 物理输入条件 | 相对普通 CBF |
| --- | --- | --- |
| $2$ | $u\ge-3$ | 扩大 |
| $1$ | $u\ge-2$ | 相同 |
| $1/2$ | $u\ge-3/2$ | 缩小 |

允许两组增益独立选择时，这三种结果都能出现。若规定两组增益必须完全相同，本表只有中间一行对应这种取法。备注所述的输入耦合确实存在，但不能仅凭耦合断言物理可行集必然扩大，更不能直接推出时变输入界或噪声下所有后续时刻均可行。

**独立下游**　[使用指南](LibraryUsage.md#racbf)中的项目只导入总入口，重新构造[一阶证书](../integration/Downstream/IntegralDemo/RACBF.lean#L100)。从 $(2,1)$ 出发，反馈 $(t+3-x,t+2-r)$ 沿[实际解](../integration/Downstream/IntegralDemo/RACBF.lean#L145) $(t+2,t+1)$ 恒取 $(1,1)$。下游分别验证了[双链不变性](../integration/Downstream/IntegralDemo/RACBF.lean#L161)、[闭段物理投影](../integration/Downstream/IntegralDemo/RACBF.lean#L166)和[全时安全](../integration/Downstream/IntegralDemo/RACBF.lean#L176)。

<a id="tracking631"></a>

## 第 6.3.1 节 · 式 (6.31)–(6.32) 的辅助跟踪

**核查范围**　原书第 89–90 页，PDF 第 105–106 页。下文把最优控制中的状态记为 $y=(x,R)$，物理控制为 $u$，辅助实际输入为 $\nu$，自由松弛为 $\delta_r$。参考值 $r^\ast$、安全下界 $r_a$ 和动态输出 $r$ 分别扮演不同角色。

### 辅助方程与反馈

书页 90 提到的式 (5.9) 在书页 58 描述参数 $(p,q)$ 的搜索动力学，本节前后文使用的是式 (6.25)。此处按后者建模，并将交叉引用记为疑点。线性化后采用 $r_1=r$、$\dot r_j=r_{j+1}$、$\dot r_m=\nu$ 的[正规形](../ILeanSafeAutonomyCBF/Adaptive/RelaxationTracking.lean#L50)。若控制坐标有变换，需要同步变换输入界、允许集合和代价。

若 $R$ 恒为零，原始坐标中只得到 $f_0(0)+g_0(0)\nu=0$。零漂移和输入映射单射足以推出[原输入为零](../Tests/RACBFScope.lean#L61)。对 $\dot r=1+\nu$，[辅助 HOCBF 证书](../Tests/RACBFScope.lean#L35)与[零轨迹](../Tests/RACBFScope.lean#L47)同时成立，此时原输入为 $-1$，正规形输入为零。这项检验限于式 (6.25)、(6.27) 的推论，零状态本身不满足严格正初值。

当 $m=1$，取 $e=r-r^\ast$。当 $m\ge2$，按 (6.31) 对第一个低阶坐标减去参考值，其余坐标直接乘增益。由 $e=r_m-\hat r_m$ 得

$$
e=r_m+k_1(r-r^\ast)+\sum_{j=2}^{m-1}k_jr_j,
\qquad
\dot e=\nu+\sum_{j=1}^{m-1} k_jr_{j+1}.
$$

两种阶数共用一套[误差定义](../ILeanSafeAutonomyCBF/Adaptive/RelaxationTracking.lean#L32)。$V=e^2$ 的真实约束为 $2e\dot e+\epsilon e^2\le\delta_r$。漏掉期望状态导数会改变这条约束。[二阶检验](../Tests/RACBFTracking.lean#L74)在 $r=r_2=k_1=r^\ast=\epsilon=1,\ \nu=0$ 时得到残差 3。对应证明为 [RACBF-024](TheoremIndex.md#racbf-024)、[RACBF-025](TheoremIndex.md#racbf-025)、[RACBF-026](TheoremIndex.md#racbf-026)、[RACBF-027](TheoremIndex.md#racbf-027)。

### 退化与收敛

在正规形中，$\nu$ 的系数为 $2e$。所以原书关于 $V$ 具有相对阶一的说法须限定到非零误差域。零误差点的 CLF 行变为 $0\le\delta_r$，仍然可执行。给定解上，正衰减率和 $\delta_r(t)\to0$ 足以推出 $e(t)\to0$。二阶情形还可用 $k_1>0$ 推出 $r(t)\to r^\ast$。高阶时，若低阶误差动力学可分解为正速率的一阶级联，则可逐层回推。证明见 [RACBF-028](TheoremIndex.md#racbf-028)、[RACBF-029](TheoremIndex.md#racbf-029)、[RACBF-030](TheoremIndex.md#racbf-030)、[RACBF-031](TheoremIndex.md#racbf-031)。

| 检验 | 结果与范围 |
| --- | --- |
| [持续松弛](../Tests/RACBFTracking.lean#L50) | $r=1,\ r^\ast=2,\ \nu=0,\ \epsilon=\delta_r=1$ 满足辅助行及 (6.32)，仍无位置跟踪。 |
| [四阶周期解](../Tests/RACBFTracking.lean#L169) | $k=(1,1,1)$，$r=5+\cos t,\ r^\ast=5$。低阶多项式为 $(s+1)(s^2+1)$，误差和松弛均为零，位置始终为正且不收敛。该检验不假设这条路径由最优决策产生。 |
| [四阶稳定增益](../Tests/RACBFTracking.lean#L197) | $k=(1,3,3)$ 给出 $(s+1)^3$。在同一积分器上，实际解满足松弛 CLF 条件且松弛趋零时，位置收敛到 5。 |

<a id="program631"></a>

## 式 (6.33) · 完整过程与逐点可行性

取 $T>0$，标量罚权 $P_r>0$。在原书的欧氏输入空间和非负半轴严格递增的 $\mathcal C$ 下，求

$$
\min \int_0^T \bigl[\mathcal C(\lVert u(t)\rVert)+P_r\nu(t)^2+P_r\delta_r(t)^2\bigr]\,dt.
$$

[设计数据](../ILeanSafeAutonomyCBF/Synthesis/RelaxationQP.lean#L29)把误差函数、物理努力代价和两套动力学分开参数化。库中允许更一般的范数和代价，在定理中逐项要求所需正则性。书中的参考值应取正，调用 (6.31) 时需核实坐标数与相对阶一致。式 (6.17) 沿用 Lipschitz 上下界，并与静态物理输入域取交。式 (6.33) 的两个罚项共用同一个权重，未将辅助输入改为线性项，也未按未知最大值重新标定。

| 对象 | 量词与用途 |
| --- | --- |
| [逐点程序](../ILeanSafeAutonomyCBF/Synthesis/RelaxationQP.lean#L47) | 固定时间和状态，同时选择 $((u,\nu),\delta_r)$，执行式 (6.17)、(6.27)、(6.30) 的实际行及 (6.32)。 |
| [可行过程](../ILeanSafeAutonomyCBF/Synthesis/RelaxationQP.lean#L56) | 从同一初态出发，满足两套真实方程及闭区间内每个时刻的执行条件。分段保持另按段验证。 |
| [可积竞争者](../ILeanSafeAutonomyCBF/Synthesis/RelaxationQP.lean#L62)与[积分最优](../ILeanSafeAutonomyCBF/Synthesis/RelaxationQP.lean#L71) | 在正时域上与所有满足动力学、约束和可积性的竞争过程比较。只验证逐点最优不足以给出这个结论。 |

设 $P$、$Q$ 为主行和辅助行，$P+Q=H(u)$ 由[备注 6.4](#racbf-adapt)给出。$\delta_r$ 无上界，故对同一对硬可行输入，总可取 $\delta_r=\max(0,L_{f_0}V+L_{g_0}V\nu+\epsilon V)$。正权重时这是[固定输入的最优松弛](../ILeanSafeAutonomyCBF/Optimization/QuadraticProgram.lean#L126)。松弛不能补救两条硬行的冲突。

当辅助输入自由且定义 6.2 的证书成立，先令 $Q=0$ 即可消去 $\nu$。记 $U_s$ 为静态物理域，得到

$$
\text{逐点可行}\quad\Longleftrightarrow\quad
\exists u\in U_s\cap U(t),\ H(t,y,u)\ge 0 .
$$

若辅助输入受限，需另验 $Q(\nu)\in[0,H(u)]$ 可达。这里的证书针对原静态域，不能假定其中的见证会被当前输入盒保留。目标只进入软行时，固定点的可行性与目标无关。上述结论见 [RACBF-032](TheoremIndex.md#racbf-032)、[RACBF-033](TheoremIndex.md#racbf-033)、[RACBF-034](TheoremIndex.md#racbf-034)、[RACBF-035](TheoremIndex.md#racbf-035)。若存在真实可行过程且双链初值、负侧符号合格，[RACBF-036](TheoremIndex.md#racbf-036) 沿用定理 6.4 得到整段 $b\ge r\ge0$，不要求代价最优。

<a id="geometry631"></a>

## 什么时候得到 QP 和唯一最优决策

1. [仿射行构造](../ILeanSafeAutonomyCBF/Synthesis/RelaxationGeometry.lean#L39)将每个时变盒坐标写成两条不等式，再加入两条屏障行和一条松弛 CLF 行。有限维、有限坐标且静态输入均自由时，完整程序是该行类型的 QP 当且仅当 $u\mapsto\mathcal C(\lVert u\rVert)$ 为至多二次目标。必要性由限制到 $(u,0,0)$ 得到。$\mathcal C(s)=s$ 严格递增，却给出[绝对值代价](../integration/Downstream/IntegralDemo/RelaxationQP.lean#L46)。有其他静态限制时还需提供其仿射表示。
2. 物理输入维数为 $q$ 时，联合决策维数是 $q+2$。仅对照本节末尾的算术式，$q+2<q+2m-1$ 需要 $m\ge2$。当 $m=1$ 时不成立。[维数检验](../Tests/RACBFScope.lean#L67)没有证明求解器复杂度或评估高阶导数所需时间。上述结论见 [RACBF-037](TheoremIndex.md#racbf-037)、[RACBF-038](TheoremIndex.md#racbf-038)、[RACBF-039](TheoremIndex.md#racbf-039)、[RACBF-040](TheoremIndex.md#racbf-040)。
3. 若当前物理域紧，则连续的 $H$ 有上界。当定义 6.2 的证书在 $t\ge a$ 有效时，辅助链的相对阶条件与末层系数等式保证 (6.25) 的标量行 $Q=c+L\nu$ 满足 $L\ne0$。于是 $0\le Q\le H(u)$ 给出 $\nu$ 的有界范围。将紧集上的 $(u,Q)$ 连续映回 $(u,\nu)$，再用硬域闭性，得到[联合硬域紧](../ILeanSafeAutonomyCBF/Synthesis/RelaxationGeometry.lean#L113)。此处允许辅助静态域无界。
4. 先消去自由松弛，物理努力代价连续时，每个可行点都有最优解。若物理努力在静态域上严格凸、辅助静态域凸，正的两项平方罚权使整个决策唯一。证明见 [RACBF-041](TheoremIndex.md#racbf-041)、[RACBF-042](TheoremIndex.md#racbf-042)、[RACBF-043](TheoremIndex.md#racbf-043)。这不提供随状态连续的选择，也没有给出一般积分问题的实取定理。随状态的局部 Lipschitz 性见[单半空间充分条件](#racbf-feedback)。[独立下游](LibraryUsage.md#racbf-qp)另给出了一个同时达到逐点与时域最优的实例。

<a id="target631"></a>

## 备注 6.5 · 参考值与可延续性

[同一冻结状态的判据](#program631)不随参考值改变。若初次最优控制已执行，两次实验进入的状态可能不同。下面取 $\dot x=u,\ \dot r=\nu$，主增益为恒等函数，辅助增益为 $r/2$，两种参考值共用初态 $(2,1)$ 和时变输入盒
$[-2,\min(0,140(1-t))]$，考察 $0\le t\le1.01$。两个罚项及衰减率均取 1，代价为三项平方和。

| $r^\ast$ | 初次唯一最优 $(u,\nu,\delta_r)$ | 保持到 $t=1$ 的状态 | 新段 $[1,1.01]$ |
| --- | --- | --- | --- |
| 1 | $(0,0,0)$ | $(2,1)$ | [可取](../Tests/RACBFTarget.lean#L166) $(-7/5,-9/20,1)$。若同一控制对沿用旧松弛 0，[末端软行失效](../Tests/RACBFTarget.lean#L183)。 |
| 2 | $(0,2/5,1/5)$ | $(2,7/5)$ | [任意延续都失败](../Tests/RACBFTarget.lean#L196)。主行保持与输入界给出 $r\le x\le2$，故 $\nu\ge-r/2\ge-1$，末端 $r\ge1.39$，与 $u+x-r/2\ge0$ 冲突。 |

[完整比较](../Tests/RACBFTarget.lean#L246)对两组初始最优决策均核验整个首段。切换时只要求状态连续，后段可重新决策。该例排除了无条件的目标单调性。原书还提到首次激活、最坏工况与噪声。应用时需给出这些条件下共同可达域和控制选择的证据。此处没有将算例当作对所有附加假设的反驳。

<a id="recursion631"></a>

## 逐点最优的保持与有限步递归

对严格递增采样时刻 $\tau_j$，在每个非终端节点选择最优三元组，将 $(u,\nu)$ 保持到下一节点。[递归谓词](../ILeanSafeAutonomyCBF/Synthesis/RelaxationFeasibility.lean#L91)要求所有最优选择都有实际解。对每条这样的解，整段物理输出须非负，硬约束须成立，后继须继续满足剩余步数的要求。零步只要求当前程序可行。松弛用于采样点的优化，段内若要执行 (6.32) 可以再选松弛。此谓词不要求采样时选出的同一个松弛在全段有效。

令 $M_i$ 表示每条硬行的右端减左端。对实际解 $y$ 和保持段 $[s,d]$，逐行检验

$$
M_i(s)-M_i(t)\le L_i(t-s),\qquad
M_i(s)\ge L_i(d-s),\qquad L_i\ge0.
$$

由[单侧损失预算](../ILeanSafeAutonomyCBF/Synthesis/RelaxationFeasibility.lean#L39)得 $M_i(t)\ge0$，整段含右端点。对两条真实链应用逐层比较，即得双链保持、物理安全及终点可行。

具体地，取从非负时刻开始的网格，给定从零起有效的定义 6.2 证书、两族增益的负侧符号条件和每个采样点的状态域 $K_j$。首点可行，状态同时属于 $K_k$ 与双链初始集合。每个非终端点的物理域紧且努力代价连续，因而只要可行就能取得最小值。对 $K_j$ 与双链安全集合交中的任一状态，每个最优决策都须有保持解，每条这样的解都须满足损失预算，且段末状态属于 $K_{j+1}$。沿段要求双链和硬约束，只有节点才检验 $K_j$。以终点的同一控制对重选松弛，即得下一点的可行见证，归纳可得有限步结论。证明见 [RACBF-044](TheoremIndex.md#racbf-044)、[RACBF-045](TheoremIndex.md#racbf-045)、[RACBF-046](TheoremIndex.md#racbf-046)、[RACBF-047](TheoremIndex.md#racbf-047)。不从有限步直接推出无限时间覆盖。

<a id="racbf-126"></a>

### 反例 126 · 有可行过程仍无法持续逐点最优

[反例登记与推导](Assumptions.md#racbf-126)给出两条路径。[完整反例](../Tests/Counterexamples/RACBFHorizon.lean#L316)验证每个可行点的最优解唯一，另一条全时域轨迹成本可积。任意能延续到 $1$ 的可行过程，在 $[0,3/4]$ 至少有一个时刻没有选取逐点最优决策。

对该例从零开始的任意严格递增网格，还有更精确的[采样判据](../Tests/RACBFRecursion.lean#L130)。

$$
\mathrm{Recursive}(\tau,N,0,(1,1))\quad\Longleftrightarrow\quad\tau_N\le3/4.
$$

四行余量分别是 $0,1,3,6-8t$，前三行不损失，末行的损失率是 8。[三段正例](../Tests/RACBFRecursion.lean#L136)每段长 $1/4$，可达临界点。[两段失效例](../Tests/RACBFRecursion.lean#L144)在 $0,3/4,1$ 采样，第二段持零输入从左端之后立即违反时变上界。即使允许改用其他物理输入，也无法从该前缀延续至终点。这两个结论分别检验保持策略和任意延续。

<a id="noise631"></a>

## 备注 6.6 · 正预留量与有界扰动

**输出读数误差**　若报告值至少为 $r_a$，且报告值与实际输出的绝对差至多为 $\eta\ge0$，则对所有允许读数保证真值非负当且仅当 $\eta\le r_a$。见 [RACBF-048](TheoremIndex.md#racbf-048)。这里的误差与输出同量纲。

**动力学扰动**　物理通道加入速度扰动 $w(t)$，辅助动力学保持不变。主链仍从 $b-r$ 递推，辅助链改从 $r-r_a$ 递推。必须核验平移后的辅助初始化及末行，不能直接搬用原可行域。第 $i$ 层的扰动项为 $D_x\psi_i\,w$，沿实际轨迹若算子范数至多为 $L_i$ 且 $\lVert w\rVert\le\varepsilon$，可取 $\rho_i=L_i\varepsilon$ 为该层导数损失界。证明见 [RACBF-049](TheoremIndex.md#racbf-049)、[RACBF-050](TheoremIndex.md#racbf-050)、[RACBF-051](TheoremIndex.md#racbf-051)。

设末级损失预算 $B_m=0$。对线性主增益 $\alpha_i(s)=c_i s$，可从上向下选非负预算满足

$$
c_i B_i\ge\rho_i+B_{i+1},\qquad B_0\le r_a .
$$

这里 $i$ 从零开始。给定主链合格初值和实际执行的标称末行，每层在 $\psi_i<-B_i$ 时均有非负导数。沿真实受扰解逐层得到 $\psi_i\ge-B_i$。辅助链另给出 $r\ge r_a$，因此 $b\ge r_a-B_0\ge0$。一般增益的[覆盖条件](../ILeanSafeAutonomyCBF/Adaptive/RelaxationNoise.lean#L53)及证明见 [RACBF-052](TheoremIndex.md#racbf-052)、[RACBF-053](TheoremIndex.md#racbf-053)。该结论不要求扰动可微，也不替代对受扰轨迹和控制存在性的验证。

**一阶边界检验**　令 $\dot x=u+w,\ \dot r=\nu$，取 $u=r_a-x,\ \nu=r_a-r$，初值 $x=r=r_a>0$。两条标称行均取等号。在这一反馈和单位增益下，对所有 $|w|\le\rho$ 的给定解保证安全[恰好要求](../Tests/RACBFNoise.lean#L150) $\rho\le r_a$。最坏常扰动给出 $x(t)=r_a-\rho+\rho e^{-t}$。[临界情形](../Tests/RACBFNoise.lean#L160)取两者为 1，任意有限时刻均严格安全。[超界情形](../Tests/RACBFNoise.lean#L165)取 $r_a=1,\rho=2$，则 $x(1)=-1+2/e<0$。这项必要性只适用于给定系统和反馈。

<a id="projection632"></a>

## 第 6.3.2 节 · 适应性和保守性如何比较

原书第 91 页（PDF 第 107 页）给出一段定性比较，没有新编号定理。下述判据和算例均按项目命题登记。先固定物理系统、障碍函数、时刻和状态、允许输入及要比较的时间范围。辅助变量可不同。每次比较都要声明哪些参数预先固定、哪些可以按轨迹或按时刻选择。

| 研究对象 | 本节采用的判据 | 需要额外核验的内容 |
| --- | --- | --- |
| 逐点适应性 | 消去辅助决策，比较可接受的物理输入集合。若 $U_R\subseteq U_P$，称 P 在该点相对 R 不更保守 | 两个增广状态是否对应同一个物理问题，辅助初值和当前硬域是否合格 |
| 整段保守性 | 固定同一条物理路径及实际速度，比较可由一条合格辅助轨迹实现的路径集合 | 严格正与非负、可选初值、增益上界和时间域 |
| 递归可行性 | 比较存在一条成功的最优执行与所有最优执行均成功 | 最优值实取、真实保持、同一输入下的后继匹配、终点可行 |
| 计算成本 | 分开计算未消元的变量数和有成本模型支持的工作量 | 数据规模、约束行、导数求值、数值条件及算法 |

### 物理输入的精确投影

令 $D=U_s\cap U(t)$。`penaltyCommands` 只投影满足[式 (6.22) 的冻结程序](#program63)的决策，末罚权还可另限于集合 $G$。`relaxationCommands` 投影[式 (6.33)](#program631)的两个硬行及软 CLF 行。主库对每个候选物理输入 $u$ 先固定它，再消去辅助量。自由松弛只消去软行。令 $W$ 为 PACBF 的硬域，$A(u,\nu)$ 为零末罚权偏置，$B$ 为末罚权系数。记自由末罚权和带上界 $M\ge0$ 的投影分别为 $U_P$ 和 $U_P(M)$。

$$
\begin{aligned}
u\in U_P &\iff \exists\nu,\ (u,\nu)\in W \land \bigl(A(u,\nu)\ge0 \lor B>0\bigr),\\
u\in U_P(M) &\iff \exists\nu,\ (u,\nu)\in W \land A(u,\nu)+M\max(B,0)\ge0 .
\end{aligned}
$$

第一式允许任意非负末罚权。第二式另加硬上界，$B\le0$ 时选零即可。若 $B>0$ 且原程序的 $W$ 非空，其辅助硬行与物理输入分离，故 $U_P=D$。辅助输入仍必须同时满足所有辅助行。[空域、零斜率与负斜率测试](../Tests/AdaptiveComparison.lean#L19)覆盖三处边界。参见 [ADA-001](TheoremIndex.md#ada-001)、[ADA-002](TheoremIndex.md#ada-002)、[ADA-003](TheoremIndex.md#ada-003)。

#### 两种投影的包含与相等

[ADA-004](TheoremIndex.md#ada-004)固定同一时刻 $t$ 和物理状态 $x$。两侧辅助状态可以不同。下表按 [Lean 声明](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveComparison.lean#L99)列出其余七个显式前提。

| 输入 | 在证明中的作用 |
| --- | --- |
| `hS`、`hb` | 两侧的 `plant` 相等，`bounds` 也相等。后者是整套时变输入界的等式。某一时刻恰好得到相同区间，单凭这一点无法提供 `hb`。 |
| `hs`、`ha` | PACBF 末罚权系数严格为正，物理输入与辅助输入的联合硬域非空。末罚权本身非负且无额外上界。[全覆盖定理](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveComparison.lean#L85)据此给出 $U_P=D$。 |
| `h`、`ht`、`hf` | RACBF 提供从 $a$ 开始的 `IsRACBFWith` 证书，$a\le t$，辅助输入集合为全空间。[两行消元](#racbf-adapt)给出 $U_R=\{u\in D:H(u)\ge0\}$。 |

因此 $U_R\subseteq U_P$。真包含等价于存在 $u\in D$ 使 $H(u)<0$，相等等价于整个 $D$ 上 $H\ge0$。这是对冻结程序可行输入的比较。若要解释同一安全任务的保守性，还须核对物理障碍与阶数。定理无需完整的 `IsPACBFWith` 证书，结论也不保证沿轨迹安全。

对标量盒 $[\ell,h]$ 和门槛 $a$ 定义 $C(a)=[\max(\ell,a),h]$。以截断后的下界比较，并单独考虑空区间。$C(a)\subsetneq C(b)$ 恰当且仅当 $\max(\ell,b)\le h$ 且 $\max(\ell,b)<\max(\ell,a)$。下界相同或两者皆空时投影相等。见 [ADA-005](TheoremIndex.md#ada-005)、[ADA-006](TheoremIndex.md#ada-006)、[ADA-007](TheoremIndex.md#ada-007)。

<a id="adaptive-127"></a>

### 反例 127 · 额外的罚权预算改变包含方向

[独立登记及推导](Assumptions.md#adaptive-127)使用同一积分器、当前输入盒 $[-4,0]$ 和两套完整增广初值。[实际程序](../Tests/Counterexamples/AdaptiveComparison.lean#L164)给出 $U_P=[-4,0]$，$U_R=[-2,0]$。若额外限制 $p\le M$，则 $U_P(M)=[\max(-4,-2M),0]$。对所有 $M\ge0$，[比较结果](../Tests/Counterexamples/AdaptiveComparison.lean#L151)在 $M=1$ 处分界，小于 1 时严格缩小，等于 1 时相同，大于 1 时严格扩大，均相对于 $U_R$。无上限的算例支持原书的一个具体比较。反转只针对忽略参数权限的推广，不能当作对原书自由罚权设定的直接反驳。

**两份证书与一次调用**　[原例](../Tests/Counterexamples/AdaptiveComparison.lean#L74)将两侧证书和两项初值证明打包为 `certificates`。[反例本体](../Tests/Counterexamples/AdaptiveComparison.lean#L164)由区间计算得出。另一个[调用示例](../Tests/Counterexamples/AdaptiveComparison.lean#L179)在 $t=0,\ x=2$ 取联合硬域见证 $(0,0)$ 和正斜率 $2$。其中 `certificates.2.1` 取出 RACBF 证书，分别传给 `comparison` 和 `command_iff`。示例再用已知的分离输入 $-3$ 和 `h.2.1.mpr` 得出真包含。证明引用了合取声明，传入定理的证书只有其中一项。

**独立核对**　[新增测试](../Tests/AdaptiveComparisonPremises.lean#L30)直接算得 $H(-3)=-1$。在本例的一阶设计中，改变末增益 $g$ 不影响联合硬域见证 $(-3,0)$。当 $g(2)>0$ 时，`free_iff` 给出 $-3\in U_P$。用独立的[标量 RACBF 证书](../Tests/RACBFSelection.lean#L97)和 ADA-004 得到 $U_R\subsetneq U_P$，[取恒等增益](../Tests/AdaptiveComparisonPremises.lean#L50)即恢复原例。整个检验无须使用 `certificates` 或 `counterexample127` 的结论。

[常数增益检验](../Tests/AdaptiveComparisonPremises.lean#L54)取 $g\equiv2$。因为 $g(0)\ne0$，它违反 Class $\mathcal K$ 的零点条件，任何起始时间都无法获得该设计的完整 PACBF 证书。此时上述真包含仍成立。这个变体只检验定理的前提，不能作为满足定义 6.1 的安全控制器。相等分支见[独立下游调用](LibraryUsage.md#ada-004-call)。

<a id="adaptive-boundary"></a>

### P2-08 · 高阶边界上的末权消元与辅助限幅

原书第 91 页（PDF 第 107 页）比较 PACBF 与 RACBF 的适应性。[初审第 20 页](第6章_自适应控制障碍函数理论库只读审查报告_92558e0.pdf#page=20)提出在共同的二阶系统上检验这个比较。固定物理状态、时刻及输入盒，分别消去两侧的辅助决策。使用原书的自由辅助输入设定时，不把式 (6.22) 的归一化分母解释为上限。

**末权系数为零时**　记联合域为 $W$，主行为 $A(u,\nu)+pB\ge0$，其中 $p$ 是非负末罚权。允许额外指定 $p\in G$。当 $B=0$ 时有

$$
u\in U_P(G)\ \Longleftrightarrow\
(\exists p\in G,\ p\ge0)\ \land\
(\exists\nu,\ (u,\nu)\in W\ \land\ A(u,\nu)\ge0).
$$

- [ADA-037](TheoremIndex.md#ada-037) 从完整冻结决策提取同一个辅助输入，反向取软行下界作松弛。不要求 $G$ 为区间。
- [ADA-038](TheoremIndex.md#ada-038) 给出投影不变性。只要保留某个非负末权，换成单点集、带上界的集合或严格正区间都不改变物理投影。若没有允许的非负值，投影为空。

**动态辅助输入另受限时**　[`auxCap`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveBoundary.lean#L52)只在联合域中增加 $\nu\le M$，保持原来的主行、软行和目标。由 [ADA-039](TheoremIndex.md#ada-039)，放宽上限可保留所有可行见证。若原域要求 $\nu\ge L$，则 $M<L$ 时由 [ADA-040](TheoremIndex.md#ada-040) 得空投影。这两条结论均不依赖 $B=0$。

以下取 $B=0,\ W=[l,h]\times[L,+\infty)$，$A(u,\nu)=u-a+c\nu$，且至少允许一个非负末权。

| 定理 | 精确条件与证明要点 |
| --- | --- |
| [ADA-041](TheoremIndex.md#ada-041) | 若 $c>0$，辅助输入无上界，则每个盒内 $u$ 可取 $\nu=\max(L,(a-u)/c)$。即使末权系数为零，投影仍可能覆盖全盒。 |
| [ADA-042](TheoremIndex.md#ada-042) | 若 $c\ge0,\ M\ge L$，任何可行输入必有 $u\ge a-cM$。反向取 $\nu=M$，故 $U_P(M)=[\max(l,a-cM),h]$。下端大于上端时为空。 |
| [ADA-043](TheoremIndex.md#ada-043) | 已证 $U_P(M)=[\max(l,a-cM),h]$ 和 $R=[b,h]$，且 $l<b\le h,\ c>0$。比较两区间左端即得 $U_P(M)\subsetneq R$、$U_P(M)=R$、$R\subsetneq U_P(M)$ 分别当且仅当 $M$ 小于、等于、大于 $(a-b)/c$。 |
| [ADA-044](TheoremIndex.md#ada-044) | 已证 $U_P(M)=[\max(l,a-cM),h]$，且 $l\le h,\ c>0$。投影等于全盒当且仅当 $M\ge(a-l)/c$。当 $b=l$ 时应使用这条判据。 |

**先检查辅助输入区间**　在本模型中，$M\ge L$ 是用 ADA-042 建立投影等式的前提。ADA-043 和 ADA-044 直接接收这个等式。若 $M<L$，应先用 ADA-040 得到空集。例如取 $[l,h]=[0,2]$、$b=a=c=1$、$L=2$、$M=1$。没有 $\nu$ 能满足 $2\le\nu\le1$，所以 $U_P(1)=\varnothing\subsetneq[1,2]$。跳过区间检查而直接代入 $[\max(l,a-cM),h]$ 会误得全盒 $[0,2]$，连包含方向也会颠倒。

**反例 142 的实际程序**　[共同二阶积分器](../Tests/Counterexamples/AdaptiveBoundary.lean#L30)取 $(x,v)=(1,-2)$，盒为 $[-4,4]$。PACBF 的[低层初值](../Tests/PACBFBoundary.lean#L38)使 $v+p_1x=0$，而 $p_1'=\nu_P$ 仍出现在[主行](../Tests/PACBFBoundary.lean#L75)中。RACBF 的[两链初值](../Tests/RACBFBoundary.lean#L158)均为 $(1/2,1)$，两行相加得到[合并行](../Tests/RACBFBoundary.lean#L196) $u+8v+16x=u$。

| 设计 | 冻结约束及目标核验 | 物理投影 |
| --- | --- | --- |
| PACBF | $\nu_P\ge-2,\ u-4+\nu_P\ge0,\ p_2\ge0,\ \delta_P\ge2\nu_P+1$。验证[尺度](../Tests/PACBFBoundary.lean#L58)、[二次代价](../Tests/PACBFBoundary.lean#L114)和[超过单位尺度的完整见证](../Tests/PACBFBoundary.lean#L125)。 | [只限末权](../Tests/Counterexamples/AdaptiveBoundary.lean#L49)仍为 $[-4,4]$。另限 $\nu_P\le M,\ M\ge0$ 时为 $[\max(-4,4-M),4]$。 |
| RACBF | $0\le\nu_R\le u$。式 (6.31) 取 $k_1=1,\ r^\ast=1/2$，跟踪误差 $q+r-1/2=-1$，故[式 (6.32)](../Tests/RACBFBoundary.lean#L225)为 $\delta_R\ge3-2\nu_R$。 | [两行消元](../Tests/RACBFBoundary.lean#L202)得 $[0,4]$，其左端有[完整可行决策](../Tests/RACBFBoundary.lean#L242) $(u,\nu_R,\delta_R)=(0,0,3)$。 |

[反例 142](Assumptions.md#adaptive-142) 的比较门槛为 $4$，全盒门槛为 $8$。在 $M=2$ 时即使放开末权，$u=0$ 仍不可行。在 $M=6$ 时即使末权为零，$u=-2$ 仍可行。前一个例子排除了无视辅助限幅的单向包含论断。原自由输入设定下，这个算例支持 PACBF 投影更大。[独立下游](LibraryUsage.md#adaptive-boundary)更换了系数、输入盒和末权集合，检验两个门槛以及空投影。

<a id="trajectory632"></a>

## 从一个输入到一条物理轨迹

这里 $x$ 表示一阶标量安全输出，$u$ 表示它的实际导数。固定时间集和给定路径，不替换物理控制。`PenaltyTrace` 要求存在一个连续非负乘子 $p$，满足 $u+px\ge0$。`RelaxationTrace` 要求存在一条满足 $\dot r=\nu$ 的轨迹，使 $0\le r\le x$、$u-\nu+\alpha(x-r)\ge0$ 和 $\nu+\beta(r)\ge0$ 同时成立。允许选择合格辅助初值，$\nu$ 无额外限制。两侧都核对相对导数。

1. 两个增益同为 $kz$ 时，两行相加消去 $\nu$。反向可取 $r=x/2,\ \nu=u/2$。因此在非负路径上所需的行恰为 $u+kx\ge0$。若两组增益不同，但都满足项目在非负射线上的 Lipschitz 型 Class K 条件，则取两个 Lipschitz 上界的较大值或更大的正常数，即可得到一条覆盖同一路径的恒定罚权行。见 [ADA-008](TheoremIndex.md#ada-008)、[ADA-009](TheoremIndex.md#ada-009)、[ADA-010](TheoremIndex.md#ada-010)。
2. 在给定的非负路径及实际导数上，**存在合格的固定双增益松弛提升，等价于存在某个统一有界的非负罚权满足执行行**。必要性由上一步给出。充分性把上界扩大到至少 1，取为两个线性增益。这个方向甚至不要求原罚权连续，构造得到的常数连续。见 [ADA-011](TheoremIndex.md#ada-011)。
3. 对正初值和连续实际速度，闭射线上允许连续但无统一上限的罚权，恰好接受全时严格正的路径。在有限闭段上，严格正的连续输出有正下界，可以按整段选择一个足够大的常数。此时两种设计的接受范围相同，见 [ADA-012](TheoremIndex.md#ada-012)、[ADA-013](TheoremIndex.md#ada-013)。这给出[定理 6.2 条件版](#theorem62)的一阶比较。若预先锁定增益或辅助初值，要求高阶罚权由指定动力学生成，或允许物理路径触零，则必须重新核查。尤其不能从严格正路径的等价式推出对所有非负路径的无保守性。

**复用反例 120。** 对 $x(t)=e^{-t^2}$，实际输入 $u(t)=-2tx(t)$ 落在 $[-2,2]$。PACBF 可取 $p(t)=2t$。[线性增益证书](../Tests/AdaptiveTrajectory.lean#L53)与[真实联合解](../Tests/AdaptiveTrajectory.lean#L69)验证半分轨迹。在 $[0,T]$ 上，给定 $k>0$，共同斜率可行[当且仅当 $k\ge2T$](../Tests/AdaptiveTrajectory.lean#L84)。每个有限前缀都可单独选参，闭射线上 $2t$ 却无统一上界，故[任意两条固定项目 Class K 增益](../Tests/AdaptiveTrajectory.lean#L110)都无法覆盖该路径。[实际反馈版本](../Tests/AdaptiveTrajectory.lean#L134)结合定理 6.4 的初值和符号条件排除了其他辅助解。RACBF 证书使用自由静态域，沿路径另验相同物理盒。这里比较的是给定轨迹的可接受性，并未证明某个在线优化器会自动生成这些参数。

<a id="recursion632"></a>

## 最优执行与递归可行性

`Sampled` 用同一物理状态和输入类型，分别记录辅助状态、决策、实际执行及有效性检查。零步都要求当前程序非空。`SomeRun` 要求存在一条合格最优分支，`AllRuns` 要求最优解存在、每个最优解都有执行、每条执行均合格且后继递归可行。后者推出前者。关联状态必须有相同物理分量。见 [ADA-014](TheoremIndex.md#ada-014)、[ADA-015](TheoremIndex.md#ada-015)、[ADA-016](TheoremIndex.md#ada-016)。

| 迁移目标 | 每一步核查的方向 | 共同要求 |
| --- | --- | --- |
| 一条成功分支 | 对源方法的合格最优执行，在目标方法找到同一物理输入的合格最优执行 | 后继仍关联，终点非空可迁移 |
| 全部最优执行 | 目标端最优值实取，对每个目标最优决策和每条执行反向找源端匹配，核实执行存在和有效性 | 同一物理输入、后继关联及终点可行 |

[ADA-017](TheoremIndex.md#ada-017)、[ADA-018](TheoremIndex.md#ada-018) 分别接回两套递归接口。PACBF 的 `step` 在此只登记端点。要推断采样间安全，须保留全部真实轨迹，将守卫与执行关系[分开检验](#execution)。RACBF 沿用原来的所有保持解与全闭段硬行。测试[复用反例 122](../Tests/AdaptiveSimulation.lean#L32)和[复用反例 126](../Tests/AdaptiveSimulation.lean#L43)分别核对两端语义，再把两个程序放在同一个例子中。

**同一收缩盒的四步检验。** 取 $\dot x=u,\ x(0)=1,\ U(t)=[-3,6-8t]$，RACBF 辅助初值为 1。PACBF 目标为 $u^2+(p-1)^2$，RACBF 沿用反例 126 的目标。按 $t_i=i/4$ 采样。第四步失败已经排除了任意更长的成功前缀，证明无需使用 $t>1$ 时的输入界。

- 在固定的静止状态上，对 $0\le t\le1$，PACBF 投影均[严格更大](../Tests/AdaptiveSimulation.lean#L81)，例如可接受 $u=-3,\ p=3$。这是对该状态的逐点比较。
- 前三步两种方法的最优物理输入均为零。Lean 验证[真实段解](../Tests/AdaptiveSimulation.lean#L130)、[全称保证的迁移](../Tests/AdaptiveSimulation.lean#L171)及[反向迁移一条分支](../Tests/AdaptiveSimulation.lean#L189)。第四步开始时，最优保持的零输入无法继续满足收缩盒。[任意步数的精确判据](../Tests/AdaptiveSimulation.lean#L243)表明，对每个自然数 $N$，两种方法都满足同一判据。无论要求存在一条成功的最优执行（`SomeRun`），还是要求所有最优执行均成功（`AllRuns`），充要条件都是 $N\le 3$。证明在每一步利用唯一的静止最优决策锁定实际后继，再由保持段终点的盒上界推出步数限制。
- 若仅在最后一段允许次优控制，PACBF 可取 $(u,p)=(-2,4)$，全段保持合格，$x(1)=1/2$ 且终点可行。RACBF 从同一静止前缀出发需要 $u\ge-1$，末端盒却要求 $u\le-2$，因此即使放弃最优性也找不到满足这两个要求的常值命令。见[末段对照](../Tests/AdaptiveSimulation.lean#L326)。该结论限于这条前缀及保持方式。
- [并列最优检验](../Tests/AdaptiveSimulation.lean#L303)另取盒 $[-3,-1]$，代价只计物理努力。两项最优选择均取 $u=-1$。$p=2$ 可保持至 $1/4$，$p=1$ 的行却在出发后失效。因而一条最优分支成功不能替代对所有最优选择的保证。

<a id="dimension632"></a>

## 决策维数与计算成本

[式 (6.22)](#objective63)和[式 (6.33)](#program631)按未消元的联合决策比较。对有限维实物理输入空间 $U$，设 $q=\dim U$，正相对阶为 $m$。PACBF 有 $m-1$ 个辅助控制、一个末罚权和 $m-1$ 个松弛量，RACBF 有一个辅助控制和一个松弛量。Lean 直接计算两种乘积类型的 `Module.finrank`，得到

$$
\begin{aligned}
d_P &= q+2m-1,\qquad d_R=q+2,\\
d_R < d_P &\iff m\ge2,\\
d_P < d_R &\iff m=1 .
\end{aligned}
$$

见 [ADA-019](TheoremIndex.md#ada-019)、[ADA-020](TheoremIndex.md#ada-020)。若采用相同的严格递增维数成本函数 $f$，上述次序才直接传递给该模型。另有附加工作量 $e_P,e_R$ 时，RACBF 总成本较低恰当且仅当 $e_R-e_P<f(d_P)-f(d_R)$。见 [ADA-021](TheoremIndex.md#ada-021)、[ADA-022](TheoremIndex.md#ada-022)。[模型检验](../Tests/AdaptiveComparison.lean)取 $q=1,m=2,f(d)=d^3$，维数差带来的节省为 $64-27=37$，额外工作多 37 时打平，多 38 时次序反转。这是合成成本，未测量运行时间，也没有从两个多项式上界推出求解器快慢或无条件的方法选择建议。

<a id="hybrid632"></a>

## 一阶混合模型 · 项目扩展

原书提出同时引入松弛量和部分罚权的方向，没有指定唯一的混合方程。本项目选择在物理间隙行使用非负罚权 $p$，在辅助行保留固定增益 $k\ge0$。令 $\dot r=\nu$，沿同一物理执行要求

$$
\dot b-\nu+p(b-r)\ge0,\qquad \nu+kr\ge0 .
$$

- 辅助输入自由时，固定 $p\ge0$ 后投影恰为 $\dot b+kr+p(b-r)\ge0$。可取 $\nu=-kr$。令 $p=k$ 恢复同斜率松弛行的投影，固定 $r=\nu=0$ 恢复一阶罚权行。见 [ADA-023](TheoremIndex.md#ada-023)、[ADA-024](TheoremIndex.md#ada-024)、[ADA-025](TheoremIndex.md#ada-025) 和[实际 RACBF 输入](../Tests/AdaptiveHybrid.lean#L28)、[实际 PACBF 输入](../Tests/AdaptiveHybrid.lean#L70)。
- 若 $r\le b$，自由罚权可行恰好要求 $r<b$ 或 $\dot b+kr\ge0$。当 $r=b$ 时，调节 $p$ 不再起作用。[零间隙测试](../Tests/AdaptiveHybrid.lean#L88)中纯 PACBF 可行而混合行无解。若 $0\le p\le M$，检验 $p=M$ 即可。对 $0\le r\le b$，在**所有实数速率**上，混合行覆盖同上界的纯罚权行当且仅当 $r=0$ 或 $M\le k$。必要性用 $\dot b=-Mb$，对具体受限输入系统应先确认该速率可达。见 [ADA-026](TheoremIndex.md#ada-026)、[ADA-027](TheoremIndex.md#ada-027)、[ADA-028](TheoremIndex.md#ada-028)。
- 同一段上的实际相对导数和两行成立且 $0\le r(a)\le b(a)$ 时，分别对 $r$ 和 $b-r$ 作非负比较，得到 $0\le r(t)\le b(t)$。若 $b(a)>0$，则正的预留初值足以保持严格正，预留初值为零时可补充该段罚权有界。见 [ADA-029](TheoremIndex.md#ada-029)、[ADA-030](TheoremIndex.md#ada-030)、[正预留执行](../Tests/AdaptiveHybrid.lean#L46)及[反例 119 的触零复验](../Tests/AdaptiveHybrid.lean#L77)。结论没有涉及高阶混合链的递归最优控制。

[调用与复验](LibraryUsage.md#adaptive-comparison)给出从总入口导入后可直接运行的例子。

<a id="acc633"></a>

## 第 6.3.3 节 · RACBF 巡航控制

**研究范围**　书页 91–94，PDF 第 107–110 页，图 6.6–6.10。以 `v0.5.0` 为稳定基线，开发基线为 `182e6e7`。本节没有新增编号定理。下文区分原书实验、按明确假设得到的判据，以及项目构造的反馈和反例。

### 车辆、双链与目标

沿用[第 6.2.3 节的车辆](#acc-force)，$x=(v,z)$，$b=z-10$，$s=13.89-v$，$a=(u-F_R(v))/1650$。初态 $(20,100)$，目标速度 24，保持周期 0.1 秒。图 6.6–6.9 中的控制量 $u/M$ 与含阻力的净加速度 $a$ 不同。图 6.10 另画 $b$ 和 $\psi_1$。以 $r'=q,\ q'=\nu$ 表示辅助双积分器，取 $(r,q)=(3,0)$，预留量 $r_a=1$ 米。

为使主链从 $b-r$ 起步、辅助链从 $r-r_a$ 起步，[定义 6.2 的数据](../Examples/RACBFVehicle.lean#L36)使用同时平移的两个输出 $b-r_a$ 和 $r-r_a$。两链采用常线性增益，主链为 $(k_1,k_2)$，辅助链为 $(j_1,j_2)$。先取二者均为 $(0.1,1)$。这是便于比较的明确设定，原书没有逐项给出两链全部实现细节。[无力盒证书](../Examples/RACBFVehicle.lean#L233)适用于光滑延拓和无限制的物理力。加入 (6.23) 后，须核对[真实正速度上的 Lie 导数行](../Examples/RACBFVehicle.lean#L211)、[双链初值](../Examples/RACBFVehicle.lean#L221)和[与力盒的交集](../Tests/RACBFExecution.lean#L24)。

在 (6.33) 上增加 ACC 速度跟踪松弛。采用如下[冻结目标](../Examples/RACBFACC.lean#L29)，其中 $L=(0.4g)^2=15.397776$。

$$
J=\frac{\eta(u/M)^2+P_r\nu^2+P_r\delta_r^2+\eta\delta_{\rm acc}^2}{L}.
$$

| 实验 | $\eta=c_0=p_{\rm acc}$ | $P_r$ | 硬约束与代价的关系 |
|---|---|---|---|
| 图 6.6–6.8 | $e^{-4}$ | $1/2$ | [第一组权重](../Examples/RACBFACC.lean#L58)中两个辅助项各计一次 |
| 图 6.9–6.10 | $0.005$ | $0.495$ | [第二组权重](../Examples/RACBFACC.lean#L61)之和为 1 |

两项软约束分别稳定 $q+\kappa(r-r^*)$ 和 $v-24$。算例取 $r^*=3,\ \kappa=0.1$，两项 CLF 衰减率均取 10。目标值、预留量和当前辅助状态分别建模。归一化尺度作为分母使用，不对辅助输入或松弛施加硬上界。[二次性](../Examples/RACBFACC.lean#L84)与[硬域紧性](../Examples/RACBFOptimal.lean#L22)分别证明。复用 `Program` 时将非负标量位用于 $\delta_r$。非负成本权重下，两项松弛各取相应残差的正部，可将任何[允许带符号松弛的解](../Examples/RACBFOptimal.lean#L66)转换为同一对控制且代价不增的解。因此本例[冻结可行等价于存在最优解](../Examples/RACBFOptimal.lean#L90)。速度范围沿解证明，没有再给该程序加入硬速度导数行。

<a id="robust633"></a>

### 有界扰动与实际解

沿用[双通道约定](#acc-robust)。令 $\dot b=s+w,\ \dot s=-a-e$，每一时刻 $|w|\le\rho,\ |e|\le\sigma$。先选控制，再对误差矩形中的全部取值验证。一级下界和两条末行为

$$
\begin{aligned}
H&=s-\rho-q+k_1(b-r),\\
M&=-a-\sigma-\nu+(k_1+k_2)(s-\rho-q)+k_1k_2(b-r),\\
A&=\nu+(j_1+j_2)q+j_1j_2(r-r_a).
\end{aligned}
$$

[一级判据 RACBF-054](TheoremIndex.md#racbf-054)和[末行判据 RACBF-055](TheoremIndex.md#racbf-055)使用误差角点 $(-\rho,\sigma)$。微分对象是状态函数 $H$，因此不要求 $w$ 可微。对给定实际解，若增益、扰动半径非负，初始 $b\ge r,\ H\ge0,\ r\ge r_a,\ q+j_1(r-r_a)\ge0$，整个闭段上 $M,A\ge0$，则四个条件保持，实际一级非负且 $b\ge r\ge r_a$，见 [RACBF-056](TheoremIndex.md#racbf-056)。可测状态、动力学扰动及其幅值是建模前提。若误差同时进入测量反馈或阻力估计，需要重新推导。

**按正文设定的初态**　取 $(v,z,r,q)=(20,100,3,0)$，此时 $b=90,\ s=-6.11$。取 $c_d=0.23$，同增益下，[联合可行的充要条件](../Tests/RACBFACCNoise.lean#L42)为

$$
\sigma+1.1\rho\ \le\ 501223/110000.
$$

| 误差半径 $(\rho,\sigma)$ | 主一级下界 | 最大制动下的联合余量 | 结论 |
|---|---:|---:|---|
| $(0,0)$ | 2.59 | 约 4.55657 | 名义程序有最优解 |
| $(2,0.45)$ | 0.59 | 约 1.90657 | 允许下文的半幅反馈 |
| $(4,0.9)$ | −1.41 | $-81777/110000$ | 同增益收紧程序初始无解 |

[精确核算](../Tests/RACBFACCNoise.lean#L47)针对这里定义的鲁棒程序。它不排除原书的随机样本安全，也不排除其他证书。固定其余三项增益和初始 $(3,0)$，只调主增益 $k_1$，[两条门槛](../Tests/RACBFACCNoise.lean#L58)分别为

- 全幅收紧 QP 初始可行当且仅当 $k_1\ge309189/2819300\approx0.109669$。
- 主链一级初值合格当且仅当 $k_1\ge337/2900\approx0.116207$。

取 $0.11$ 已有最优解，一级初值仍不合格。取 $0.12$ 时初始 $H=0.33$，递归性质另证。

<a id="projection633"></a>

### 物理输入投影与保守性

对固定 $u$，两条末行为 $\nu$ 给出下界和上界。若还要求 $\nu\in[l,h]$，需将两下界的最大值与两上界的最小值比较，见 [RACBF-057](TheoremIndex.md#racbf-057)。当 $\nu$ 自由时可选使 $A=0$ 的下端点，因此 $M+A\ge0$ 既必要又充分。等价的净加速度上界为

$$
\begin{aligned}
a\le C={}&(k_1+k_2)(s-\rho)+k_1k_2b-\sigma-j_1j_2r_a\\
 &+(j_1+j_2-k_1-k_2)q+(j_1j_2-k_1k_2)r.
\end{aligned}
$$

见 [RACBF-058](TheoremIndex.md#racbf-058) 和[带两条 CLF 松弛的车辆程序](../Examples/RACBFProjection.lean#L22)。物理力区间非空且净加速度关于力单调不减时，只需检查最大制动端 $a(v,\ell(t))\le C$，见 [RACBF-059](TheoremIndex.md#racbf-059) 和[完整程序等价式](../Examples/RACBFProjection.lean#L43)。[反例 128](Assumptions.md#racbf-128)给出了物理轨迹安全而该判据失败的情形。[反例 143](Assumptions.md#racbf-143)进一步检验双链低层严格为正的情形。

主辅增益分别相同时，$r,q$ 抵消，$C=(k_1+k_2)(s-\rho)+k_1k_2(b-r_a)-\sigma$。相对于同增益名义 HOCBF，损失恰为 $k_1k_2r_a+\sigma+(k_1+k_2)\rho$，见 [RACBF-060](TheoremIndex.md#racbf-060)、[RACBF-061](TheoremIndex.md#racbf-061)。在同一扰动预算下，零预留给出相同投影；非负增益和预留给出[包含关系 RACBF-062](TheoremIndex.md#racbf-062)。严格包含还要求存在物理命令落在被删去的左开右闭加速度区间，见 [RACBF-063](TheoremIndex.md#racbf-063)。

**同状态比较**　在 $v=13.89,\ z=14,\ r=3,\ q=0$，$c_d=0.23$ 且无噪声时，[各初值层严格合格](../Tests/RACBFConservatism.lean#L42)。固定物理力盒，RACBF 要求 $a\le0.3$，HOCBF 要求 $a\le0.4$，PACBF 允许整个盒。取净加速度 $0.35$ 和 $0.5$，按实际阻力[换算力并检验](../Tests/RACBFConservatism.lean#L93)，得到[两个真包含](../Tests/RACBFConservatism.lean#L105)。PACBF 的末罚权可以自由选择。额外上限会改变比较，见[反例 127](Assumptions.md#adaptive-127)。本结论不对不同状态上的最优轨迹排序。

<a id="racbf-threshold"></a>

### P2-09 · 双链低层合格时的全域冻结可行性

原书第 6.3.3 节（书页 91–94，PDF 第 107–110 页）给出巡航控制案例。以下是对[初审第 21 页](第6章_自适应控制障碍函数理论库只读审查报告_92558e0.pdf#page=21)候选判据的形式化。固定时刻、力盒、两链增益及扰动预算，问的是每个合格状态能否分别选出一个完整可行决策。没有要求同一输入同时适用于全部状态。

#### 低层合格域和精确余量

两条链分别采用相同的一级增益 $k>0$、末级增益 $j>0$。设净间距为 $b$，预留量为 $r_a$，辅助状态为 $(r,q)$，速度为 $v$，前车速度为 $v_p$，扰动预算为 $\rho,\sigma\ge0$。定义

$$
d=v_p-v-\rho,\qquad H=d-q+k(b-r),\qquad J=q+k(r-r_a).
$$

[`Qualified`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationThreshold.lean#L23) 要求 $b\ge r\ge r_a,\ H\ge0,\ J\ge0$。[`StrictQualified`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationThreshold.lean#L27) 将这四项都改为严格不等式。速度域单独指定。由 [RACBF-080](TheoremIndex.md#racbf-080)，严格合格蕴含合格。两者均不含主行、辅助行的同时可行性。[`Ready`](../Examples/RACBFOptimalRun.lean#L41) 还要求联合余量非负，用它定义本题的前提会预设结论。

辅助输入没有额外上限，两项软约束分别允许选择松弛。复用 [RACBF-058](TheoremIndex.md#racbf-058)、[RACBF-059](TheoremIndex.md#racbf-059) 和[实际冻结程序的逐点判据](../Examples/RACBFThreshold.lean#L44)，可行性恰好等价于联合余量 $m=C-a_{\min}(v)\ge0$。由 [RACBF-060](TheoremIndex.md#racbf-060) 的同增益消元，

$$
C=(k+j)d+kj(b-r_a)-\sigma,\qquad
m=\underbrace{kd-\sigma-a_{\min}(v)}_{g(v)}+j(H+J).
$$

| 定理 | 从逐点到全域的证明 |
| --- | --- |
| [RACBF-081](TheoremIndex.md#racbf-081) | 精确分解 $m=g(v)+j(H+J)$，保留两个一级值。 |
| [RACBF-082](TheoremIndex.md#racbf-082) | 在合格域上 $m\ge g(v)$。 |
| [RACBF-083](TheoremIndex.md#racbf-083) | $j>0$ 时，$m=g(v)$ 当且仅当 $H=J=0$。 |
| [RACBF-084](TheoremIndex.md#racbf-084) | 若 $d(V)\le0$，取 $r=r_a,\ q=0,\ b=r_a-d(V)/k$，即可在速度 $V$ 实取下界。 |
| [RACBF-085](TheoremIndex.md#racbf-085) | 若 $V$ 属于速度域且使 $g$ 最小，结合上一步的见证，$g(V)$ 就是所有合格状态的联合余量最小值。 |
| [RACBF-086](TheoremIndex.md#racbf-086) | 当 $g(V)<0$，设 $\varepsilon=-g(V)/(4j)$，取 $r=r_a+\varepsilon/k,\ q=0,\ b=r+(\varepsilon-d(V))/k$。此时四个低层值严格为正，$H=J=\varepsilon$，仍有 $m=g(V)/2<0$。 |
| [RACBF-087](TheoremIndex.md#racbf-087) | 全部合格状态逐点可行当且仅当 $g(V)\ge0$。必要性使用实取下界的状态，充分性使用统一下界。 |
| [RACBF-088](TheoremIndex.md#racbf-088) | 限于严格合格状态的充要条件相同。若门槛不满足，上述严格见证必然失效。严格域不必包含达到最小值的点。 |

#### 实际车辆的最坏速度和制动门槛

取 $k=1/10,\ j=1,\ r_a=1,\ v_p=13.89$，速度域 $(0,30]$。固定时刻的力下界为 $-1650\times9.81c_d$，力盒满足项目的正制动系数假设。速度严格为正决定了阻力中符号项的取值。由[真实车辆模型](../Examples/RACBFBraking.lean#L49)可得

$$
a_{\min}(v)=-9.81c_d-\frac{F(v)}{1650},\qquad
F(v)=0.1+5v+0.25v^2 .
$$

对 $0<v<w\le30$，[两点相减](../Examples/RACBFBraking.lean#L59)给出

$$
g(v)-g(w)=\frac{(w-v)(640-v-w)}{6600}>0.
$$

因此最坏速度为 $V=30$。此处 $d(V)=-16.11-\rho<0$。[等号状态](../Examples/RACBFThreshold.lean#L69)为 $r=1,\ q=0,\ b=162.1+10\rho$，传给车辆程序的实际间距为 $z=b+10=172.1+10\rho$。[实际最小值](../Examples/RACBFThreshold.lean#L60)为 $g(30)$。由于 $F(30)=375.1$，[合格域](../Examples/RACBFThreshold.lean#L105)和[严格合格域](../Examples/RACBFThreshold.lean#L109)都得到同一充要条件

$$
9.81c_d+\frac{375.1}{1650}\ \ge\ 1.611+0.1\rho+\sigma .
$$

| 扰动预算 $(\rho,\sigma)$ | 精确最小制动系数 | 近似值 | $c_d=0.23$ 是否覆盖全域 |
| --- | --- | --- | --- |
| 名义 $(0,0)$ | $4151/29430$ | $0.141047$ | 是 |
| 半幅 $(2,0.45)$ | $6101/29430$ | $0.207305$ | 是 |
| 全幅 $(4,0.9)$ | $8051/29430$ | $0.273564$ | 否 |

[三组有理数](../Tests/RACBFThreshold.lean#L19)在 Lean 中精确比较。[三组临界力盒](../Tests/RACBFThreshold.lean#L42)均实际构造，等号时[最大制动力和零辅助加速度可行](../Examples/RACBFThreshold.lean#L115)。在该边界状态，任何可行决策的[两个硬输入均被唯一确定](../Examples/RACBFThreshold.lean#L131)，软行松弛仍可变化。该结论不主张完整决策唯一。

**失败与正对照**　取 $c_d=0.23$ 时，[全幅最小余量](../Tests/RACBFThreshold.lean#L66)为 $-12821/30000$。[反例 143](Assumptions.md#racbf-143) 改用四个低层值全部严格为正的状态，余量为 $-10121/30000$。改成半幅预算，同一状态可取零物理力与零辅助加速度。[反例 128](Assumptions.md#racbf-128) 的 30 秒物理安全过程使用另一初态。[独立下游](LibraryUsage.md#racbf-threshold)检验不同模型和速度范围。

**适用边界**　冻结时比较使用同一力盒。若力盒随时间变化，判据按时刻使用。额外施加辅助输入界、松弛上限或新的硬行后，必须重新核对逐点等价式。结论不保证给定命令在保持段内持续可行，也不声称后继状态满足任何递归条件。

<a id="racbf-exit"></a>

### P2-10 · 起点合格与下一采样时刻的重新求解

原书第 6.3.3 节（书页 91–94，PDF 第 107–110 页）。[初审第 22 页](第6章_自适应控制障碍函数理论库只读审查报告_92558e0.pdf#page=22)提出了一步失效候选。本节针对库内的全幅扰动 ACC 程序。第一主增益取修正值 $0.12$，其余三个依次取 $1,0.1,1$。两条链的增益有差异，不能直接套用 [P2-09](#racbf-threshold) 的同增益消元。

#### 重新求解时允许换掉哪些量？

`Ready` 含速度域、四个低层条件和当前联合余量非负。[`CanRestart`](../Examples/RACBFContinuation.lean#L26)先选一个起点可行决策，再对每种允许扰动要求存在保持解，并要求每条实际解的终点都能重选物理力、辅助加速度及两个松弛量。此项检验甚至没有要求原控制在段内始终合格。任意正步数的[策略递归](../Examples/RACBFContinuation.lean#L40)和[最优执行递归](../Examples/RACBFContinuation.lean#L52)均蕴含它。

| 一般定理 | 在实际保持解上的用法 |
| --- | --- |
| [RACBF-089](TheoremIndex.md#racbf-089) | 沿路径求 $m=C-a_{\min}$ 的导数。四个增益、扰动预算和预留量固定，保留 $r,q$ 及最小加速度的变化。 |
| [RACBF-090](TheoremIndex.md#racbf-090) | 若 $m'\le c$，则 $m(t)\le m(0)+ct$，包括终点。 |
| [RACBF-091](TheoremIndex.md#racbf-091) | 若 $m'\ge c$，则 $m(t)\ge m(0)+ct$，包括终点。 |
| [RACBF-092](TheoremIndex.md#racbf-092) | 有逐点可行判据时，上界 $m(0)+cT<0$ 排除终点重求解。 |
| [RACBF-093](TheoremIndex.md#racbf-093) | 同样的逐点判据下，下界 $m(0)+cT\ge0$ 足以保证终点有解，允许等号。 |

上下界分别使用闭区间上的相对导数。时变输入界有跳变时先分段，并另行检查切换后的力盒。下一次可行本身不保证同一保持指令全段有效。

#### [反例 144](Assumptions.md#racbf-144) 的统一估计

取独立初态 $(v,z,r,q)=(25,139.65,3,0)$，制动系数 $0.23$，预算 $(4,0.9)$。固定[同一扰动](../Examples/RACBFExitFlow.lean#L31) $(w,e)=(-4,0.9)$。将起点的物理力 $u$ 与辅助加速度 $\nu$ 保持 $T=0.1$ 秒。记 $b=z-10,\ d=9.89-v$，阻力 $F(v)=0.1+5v+v^2/4$。消去辅助输入得到

$$
C=1.12d+0.12b-1-0.02(r+q),\qquad
m=C+2.2563+F(v)/1650.
$$

[起点](../Examples/RACBFExitData.lean#L39)满足 $H=d-q+0.12(b-r)=0.088$、$J=q+0.1(r-1)=0.2$，$m(0)=533/330000>0$。[最优解存在](../Examples/RACBFExitData.lean#L59)。不需要指定它，直接用[两条硬约束与力盒](../Examples/RACBFExitData.lean#L64)得到所有可行决策的必要界

$$
-3722.895\le u\le-3720.23,\quad
-0.2\le\nu\le-0.2+533/330000,\quad
-800849/330000\le a(0)\le-2.4252.
$$

1. [物理解存在性](../Examples/RACBFExitFlow.lean#L100)使用截断场及速度比较。结合辅助运动方程，得到[每个可行决策都有四维保持解](../Examples/RACBFExitData.lean#L76)。对[每条实际解](../Examples/RACBFExitFlow.lean#L132)，在闭保持段上 $24.84\le v\le25,\ -1.527\le v'\le-1.52,\ b\ge128$。$a(0)$ 未计入扰动，$v'$ 已包含 $e$。
2. [辅助状态界](../Examples/RACBFExitData.lean#L80)给出 $-0.02\le q\le0,\ 2.998\le r\le3$。因此 $H'=-v'-\nu+0.12(d-q)\ge-0.0952$。[全段](../Examples/RACBFExit.lean#L57)有 $H\ge0.07848$、$J>0$、$b>r>1$，速度及物理安全间距均合格。
3. [沿实际速度求导](../Examples/RACBFExit.lean#L91)，利用 $F'(v)v'\le0$ 和 $d\le-14.95$，有

$$
m'=-1.12v'+0.12d-0.02(\nu+q)+\frac{(5+v/2)v'}{1650}
\le 1.12(1.527)-0.12(14.95)+0.0044=-0.07936.
$$

4. [终点余量](../Examples/RACBFExit.lean#L117)满足 $m(T)\le533/330000-0.007936<-0.00632$。即使[改变目标和软行参数](../Examples/RACBFExit.lean#L127)，终点也没有联合可行输入。[汇总定理](../Tests/Counterexamples/RACBFExit.lean#L46)同时保证存在性和全称结论，从而排除[最优递归](../Tests/Counterexamples/RACBFExit.lean#L34)及[任意策略在全部扰动下的正步数保证](../Tests/Counterexamples/RACBFExit.lean#L39)。

这里的量词为一个固定扰动击败全部起点可行决策。没有声称每种扰动都会导致失败，也没有证明从原书初态最优可达此点。反例 132 的原保持输入会失效但仍能重选，反例 143 在起点已无解。

#### 一个可以持续执行的充分条件

若只要求下一次重新求解，可以对每条实际解证明 $m'\ge-L$，并在起点保留 $m(0)\ge LT$。若还要求递归执行，需保证存在可执行策略、每种扰动都有解，且所有实际后继重新落入可延续集合。对本例，复用[力盒条件](../Examples/RACBFFullPolicy.lean#L31)，要求每一时刻均容许 $-3237.3$ N 和 $1650$ N。取[备用反馈子域](../Examples/RACBFHoldBackup.lean#L31)

$$
3\le v\le20,\quad b\ge3,\quad 9.89-v+0.1163(b-3)\ge0,\quad (r,q)=(3,0).
$$

在固定噪声路况力盒下，该集合是 `Ready` 的[非空真子集](../Tests/RACBFContinuation.lean#L34)。取 $\nu=0$，$v\le6$ 时用 $1650$ N，否则用 $-3237.3$ N，软松弛可随当前状态重算。[每种扰动都有解，所有解全段安全](../Examples/RACBFContinuation.lean#L90)，硬行成立且余量至少 $1/5$。后继仍在该集合，从而对任意域内初态、起始采样编号和[任意有限步](../Examples/RACBFContinuation.lean#L104)成立。已回归[原初态](../Tests/RACBFContinuation.lean#L40)和[驱动分支](../Tests/RACBFContinuation.lean#L50)的 300 步检验。这个集合只提供充分条件，未证明最大性或原最优控制也能保持它。

另见[独立下游的两个初始余量](LibraryUsage.md#racbf-exit)及[联合验收](Chapter6Remediation.md#p2-exit-checkpoint)。

<a id="racbf-figures"></a>

### P3-01 · 图 6.8–6.10 的初态、权重和扰动

书页 91–94（PDF 第 107–110 页）。以下按原书正文、图面读数和 Lean 模型分别记录。图 6.8 沿用第一组权重。图 6.9、6.10 均在第 93 页（PDF 第 109 页），比较实验的讨论延续至第 94 页。

#### 图 6.8 的初值怎样读取？

| 证据 | 核查结果 |
| --- | --- |
| 第 91 页正文 | 初始辅助状态向量为 $(3,0)$，预留量 $r_a=1$ m，时域 30 s，$c_0=p_{\rm acc}=e^{-4}$，$P_r=1/2$。本页写作 $p_1=0.1,\ p_2=1$。第 93 页比较实验写作 $k_1=0.1,\ k_2=1$。 |
| 第 92 页图 6.8 | 自上而下为 $u(t)/M$、$r(t)$、$r_2(t)$，横轴均为时间（s）。[图例](#pacbf-figures)列四种固定路面及打滑。中图在 $t=0$ 附近能辨认约 3、4、6 三组高度，底图在零附近起步。曲线重叠，缺少逐路面初值表和原始序列，不能把这些读数当成精确输入。 |
| 库内解释 | 双积分器中 $r$ 为位移（m），$q=r_2=\dot r$（m/s），$\nu=\dot q$（m/s²）。按正文取初态 $(3,0)$。另选跟踪目标 $r^*=3$ 和 $\kappa=0.1$，其中 $r^*$ 与初值数值相等，作用不同。$r_a$ 决定硬下界。 |
| 独立试算 | 采用第一组权重、名义预算 $(0,0)$、$q=0$ 和车辆初态 $(20,100)$。对四种固定路面及所有 $3\le r\le6$，取 $u=\nu=0$ 并选择松弛可满足[完整起点程序](../Tests/AdaptiveACCFigures.lean#L84)。这只验证起点可行性，不确定各条曲线的初值或最优指令。 |

**图 6.8 的起始控制量**　第一幅子图在 $t=0$ 附近的 $u/M$ 读数约为 $3.9$ m/s²，与图 6.7 右端相近。这个值接近力盒上界 $c_a g=3.924$ m/s²，还需核对两条障碍约束允许的上界。

固定库内[车辆初态](../Tests/AdaptiveACCFigures.lean#L69)和名义预算 $(\rho,\sigma)=(0,0)$，取 $b=90$ m、$s=-6.11$ m/s、$r_a=1$ m。主辅两链均取增益 $(0.1,1)$，辅助输入自由，两条软行允许分别选取松弛。由[物理力投影](../Examples/RACBFProjection.lean#L22)和[同增益消元](../ILeanSafeAutonomyCBF/Adaptive/RelaxationProjection.lean#L68)，力盒内的 $u$ 能配成一个可行决策，当且仅当净加速度 $a$ 不超过下式的上界。代入[阻力与质量](../Tests/AdaptiveACCFigures.lean#L41)可换算为图中纵坐标。

$$
\begin{aligned}
a &\le 1.1(-6.11)+0.1(90-1)=2.179\ \mathrm{m/s^2},\\
u &\le 1650\times 2.179+200.1=3795.45\ \mathrm{N},\\
u/M &\le 3795.45/1650\approx 2.30027\ \mathrm{m/s^2}.
\end{aligned}
$$

下列 Lean 例子可在仓库内复验力盒中的精确上界 $75909/20$ N。图上约 $3.9$ m/s² 的读数超出该模型的上界。同增益使 $r,q$ 在两行之和中抵消，目标权重也不进入硬约束。仅改变辅助初值或目标权重无法解释差异。原书没有完整说明两条链各自的实现，也未提供起点控制序列，不能据此判定原仿真有误。

```lean
import Examples.RACBFProjection
import Examples.RACBFBraking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open SafeAutonomyCBF SafeAutonomyCBF.PACBF Examples
open Examples.ACC (gap rel)
open Examples.ACCResistance (table Model)
open Examples.PACBFForce (start)

example (η P target κ r q u : ℝ) (B : ForceBounds) :
    (∃ z, (RACBFACC.gained (1/10) η P target κ B 0 0 0 start r q).Feasible z ∧
      z.1.1 = u) ↔ u ∈ (B.box.atTime 0).inputs ∧ u ≤ 75909/20 := by
  rw [RACBFACC.projected_iff, RACBF.Gap.matched]
  refine and_congr_right fun _ ↦ ?_
  norm_num [start, gap, rel, table, Model.acceleration, Model.resistance, Real.sign_of_pos]
  constructor <;> intro h <;> linarith
```

#### 图 6.9、6.10 比较了什么？

| 图 | 轴与图例 | 读图限制 |
| --- | --- | --- |
| 6.9 | 横轴 $b(x(t))$（m），纵轴 $u(t)/M$（m/s²）。红线为 PACBF，绿线为 RACBF。沿箭头从右往左读，虚线为 $c_a g$ 和 $-c_d g$。 | 图内标注了该次 RACBF 未利用的间距范围。两者的目标权重、辅助状态和可行约束不同。图上所见的激活先后不能推出一般的集合包含关系。 |
| 6.10 | 横轴为时间（s），上图是 $b(x(t))$（m），下图是一级量 $\psi_1$（库内线性增益模型中为 m/s）。红线为 PACBF，绿线为 RACBF，另有蓝色 HOCBF。 | 按各方法的定义解释一级量。$b\ge0$ 是物理间距条件，不能代替终端行或下一步 QP 的可行性检验，见[反例 128](Assumptions.md#racbf-128)和[反例 144](Assumptions.md#racbf-144)。 |

第 93 页固定 $c_d=0.23$，两通道的随机取值范围为 $[-4,4]$ m/s 与 $[-0.9,0.9]$ m/s²。正文描述逐时等概率取值，未给出可逐点复验的噪声序列。库内采用 $\dot b=s+w,\ \dot v=a+e$ 的[有界扰动约定](#acc-robust)，对每段连续且落在指定矩形内的路径量化，段间允许跳变。无需独立性假设，未验证概率或声称复原作者样本。

| 组别 | 代价与参考量 | 一级增益及扰动处理 |
| --- | --- | --- |
| PACBF，图 6.2–6.3 与第 93 页比较 | $c_0=p_{\rm acc}=e^{-12}$，$W_1=2e^{-12}$，$P_1=Q=0.5$，$p_1^*=0.1,\ p_2^*=1$。 | 第 84 页还给出 $p_1(0)=0.1$。固定该值时，库内半幅和全幅预算下的[一级下界](../Tests/PACBFSample.lean#L25)分别为 $0.89$、$-1.11$。半幅 300 步结果不外推到全幅。 |
| RACBF，图 6.8 | [第一组](../Examples/RACBFACC.lean#L58)使用 $e^{-4}$ 和 $0.5$。 | 库内按常数主增益 $(0.1,1)$ 建模。图 6.3 展示的 PACBF 时变罚权另计。名义试算与下方半幅反馈分别检验。 |
| RACBF，图 6.9–6.10 | [第二组](../Examples/RACBFACC.lean#L61)使用 $c_0=p_{\rm acc}=0.005,\ P_r=0.495,\ r_a=1$ m。 | 第 93 页给出 $(k_1,k_2)=(0.1,1)$。若在库内对完整矩形收紧，起点 $H=-1.41$，且[冻结程序无解](../Tests/RACBFACCNoise.lean#L47)。 |
| 库内全幅备用反馈 | 保留第二组权重。 | 第一主增益改为 $0.12$，其余三项为 $1,0.1,1$。用 $(4,0.9)$ 路径界，固定 $r=3,\ q=\nu=0$。另用 $0.1163$ 作证明中的比较增益。 |

[Lean 参数检查](../Tests/AdaptiveACCFigures.lean#L69)核对车辆初态、时域和两组代价。[程序对照](../Tests/AdaptiveACCFigures.lean#L112)验证在任意采样点固定状态、输入盒及扰动预算后，仅更换 RACBF 目标权重保持硬域不变，并核对半幅与全幅反馈实际调用的增益。第 84、92 页分别报告单步用时小于 $0.01$ s，第 92 页还注明 MATLAB 和处理器型号。该实测值与采样间隔 $0.1$ s 含义不同，也不保证其他平台的求解时限。

**改变辅助初值的影响**　只作库内灵敏度检验。固定 $b=90,\ s=-6.11,\ q=0$，取全幅预算和修正增益 $0.12$。由 [Lean 精确计算](../Tests/AdaptiveACCFigures.lean#L102) 得

$$
H(0)=0.69-0.12r(0),\qquad H(0)\ge0 \iff r(0)\le 23/4 .
$$

试取 $r(0)=3,4,6$，分别得到 $0.33,0.21,-0.03$。此处的 $0.33$ 是一级下界，单位 m/s。取 6 只说明在这组条件下一级初值不合格，不能据此认定图 6.8 使用该参数或出现碰撞。

<a id="execution633"></a>

### 300 步反馈与采样间安全

时间采用 $t_i=i/10$。每步观察当前状态，先发出 $(u,\nu)$，再量化该段扰动及其所有实际解。力与辅助加速度保持常值，软松弛按查询时的状态重新选取。每段必须存在实际解，整个闭段都要安全、合法，末端进入下一步，300 段后仍需有可行决策。

| 场景 | 验证结果及边界 |
|---|---|
| 图 6.6，制动能力下降 | 复用[反例 124 的局部压力测试](#acc-force)。本项目让系数在一个 0.1 秒段内从 0.37 降到 0.20，未从图中推断真实激活时刻。旧制动力在左端[通过名义 QP 却不能保持整段](../Tests/RACBFExecution.lean#L81)。 |
| 图 6.7–6.8，四种路面 | [四路面 300 步检验](../Tests/RACBFExecution.lean#L71)沿用这些图的四个固定 $c_d$，实际调用[第二组权重、全幅预算与修正增益](../Examples/RACBFFullPolicy.lean#L152)。辅助状态恒为 $(3,0)$，未复现图 6.8 的时变曲线。第一组权重另见[实验参数核查](#racbf-figures)。 |
| 图 6.9，保守性 | [同点投影检验](../Tests/RACBFConservatism.lean#L93)独立于图中轨迹。原书比较使用不同目标，激活先后还受控制选择影响。 |
| 图 6.10，噪声与安全 | 区分随机样本、路径上的 $b\ge0$、每步可行和对全部允许扰动的保证。原书 MATLAB 单步用时、随机样本和曲线均未作为 Lean 性能定理或精确回放。 |

**半幅扰动**　采用原主增益 $(0.1,1)$、半幅预算 $(2,0.45)$，取 $q=\nu=0$。用 $z-r$ 平移距离，[保持真实导数](../Examples/RACBFPolicy.lean#L39)，得到[初值合格恰为 $1\le r\le8.9$](../Examples/RACBFPolicy.lean#L59)。在始终覆盖 $[-2475,1650]$ N 的时变盒内，[任意有限步可延续](../Examples/RACBFPolicy.lean#L110)。令 $r=3$，复用第 6.2.3 节反馈得到[300 个实际保持段](../Examples/RACBFPolicy.lean#L133)。

**全幅扰动**　取 $(\rho,\sigma)=(4,0.9)$，将第一主增益改为 $0.12$，其余三项仍为 $1,0.1,1$。使用图 6.9 的第二组权重，初态按第 91 页正文设为 $(20,100,3,0)$。两个扰动在段内连续，段间可以跳变，允许任意依赖关系。保持 $r=3,\ q=\nu=0$，给出[显式反馈](../Examples/RACBFFullFlow.lean#L42)

$$
u_i=\begin{cases}
1650\ {\rm N}, & v_i\le 6,\\
-3237.3\ {\rm N}, & v_i>6 .
\end{cases}
$$

1. 整段力界覆盖这两条命令即足够。固定驱动系数 0.4 时，该覆盖条件[等价于 $c_d\ge0.20$](../Tests/RACBFExecution.lean#L37)，不要求已知未来激活时刻。
2. 在 $[3,20]$ 内使用光滑阻力，通过截断延拓[构造实际解](../Examples/RACBFFullFlow.lean#L146)。对每个实际解，[制动时速度处于 $[6-4t,20]$，驱动时处于 $[3,6+2t]$](../Examples/RACBFFullFlow.lean#L137)，$t$ 为段内时间。
3. 归纳时加强一级条件，使用比较增益 $0.1163$ 和 $b\ge3$，初始收紧值为 $0.0081$。制动时由阻力二次项的切线下界控制一级导数，驱动时 $v\le6.2$ 使最坏间距变化仍为正。用[比较条件向实际末行的传递](../Examples/RACBFFullPolicy.lean#L86)及[整段保持](../Examples/RACBFFullPolicy.lean#L101)得到实际 $0.12$ 增益的两条硬约束。
4. [任意步递归](../Examples/RACBFFullPolicy.lean#L181)覆盖每一步的所有允许解。取 300 步，在[固定 0.23 路面](../Examples/RACBFFullPolicy.lean#L205)和[下降场景](../Examples/RACBFFullPolicy.lean#L210)中，$3\le v\le20$ 且 $b\ge3$，即车距至少 13 米。[路径提取](../Tests/RACBFExecution.lean#L50)还验证沿途各状态及终点存在冻结最优解。

**非零辅助输入**　为核验 $r$ 与 $r_2$ 真正随时间变化的情形，在同一组全幅扰动和相同的物理反馈上选取

$$
r(t)=3-t^2/1000,\qquad q(t)=-t/500,\qquad \nu=-1/500,\quad 0\le t\le30.
$$

[两条实际导数](../Tests/RACBFMoving.lean#L37)使用绝对时间，辅助状态在换段时连续。由 $2.1\le r\le3$ 和 $-0.06\le q\le0$ 得[辅助末行至少为 $0.042$](../Tests/RACBFMoving.lean#L47)。相对常值方案，$r,q,\nu$ 的变化均不减小主链余量，[原物理力可继续使用](../Tests/RACBFMoving.lean#L58)。给定每段允许的扰动，[拼接 300 段增广实际解](../Tests/RACBFMoving.lean#L86)，车距至少 13 米，终点 $(r,q)=(2.1,-0.06)$ 且有冻结最优解。该轨迹由本项目构造，证明范围到 30 秒为止。

<a id="optimal633"></a>

### 最优执行需要的补充条件

在 $c_d=0.23$ 的修正程序起点，反馈给出 $-3237.3$ N，保持 $\nu=0$ 改用 $-3000$ N 并重算松弛，仍可行且[代价严格更低](../Tests/RACBFExecution.lean#L101)。因此上面的反馈确实没有执行该时刻的最优解。

[四维增广状态](../Examples/RACBFOptimalRun.lean#L41)包括实际 $r,q$。对每个最优前缀可达且合格的状态，若每个冻结最优命令面对每种扰动均有物理解，并且每个实际保持解全段速度在 $(0,30]$、力合法、两末行非负，则[所有最优执行均可递归延续](../Examples/RACBFOptimalRun.lean#L139)。证明用[双积分器的显式轨迹](../Examples/RACBFOptimalRun.lean#L69)和[逐段重建合格状态](../Examples/RACBFOptimalRun.lean#L87)，末端也有最优解。

一个[可用采样余量检验的充分条件](../Examples/RACBFOptimalRun.lean#L177)是给出段内净加速度增量、速度增量、间距损失以及辅助状态绝对变化的上界 $d_a,d_v,d_b,d_r,d_q$，令初始两行分别至少为

$$
d_a+(k_1+1)(d_v+d_q)+k_1(d_b+d_r),\qquad 1.1d_q+0.1d_r .
$$

还要保证解存在和整段速度、力界。此处没有证明原书具体优化器在所有可达状态满足这些前提。公共接口的代码示例见[独立下游调用](LibraryUsage.md#racbf-acc)。

<a id="joint-hold"></a>

## P1-04 · RACBF 辅助输入的整段联合可行性

[反例 132](Assumptions.md#racbf-132)检验修正主增益 $k_1=0.12$ 下的[全幅扰动程序](../Examples/RACBFOptimalRun.lean#L38)。保持段长为 $0.1$ s，实际保持力 $u$ 和辅助加速度 $\nu$，两项软松弛可按当前状态重选。第 93 页的原增益 $0.1$ 未用于此处优化。结果适用于库内模型。

| 首个采样点的选择 | $(u,\nu)$，力以 N 计 | 保持后的结论 |
| --- | --- | --- |
| [原冻结 QP 的唯一最优解](../Tests/Counterexamples/RACBFHold.lean#L40) | $(-2412.18,-0.2)$ | 所有允许扰动下，辅助行在 $(0,0.1]$ 上为负。车辆仍安全，各时刻重选两个输入时有最优解。 |
| [只给辅助行加 $0.02$](../Tests/RACBFHoldReserve.lean#L23) | $(-2445.18,-0.18)$ | 辅助行全段合格。取 $(w,e)=(-4,0.9)$ 时主行在起点右侧为负。 |
| [辅助行加 $0.02$、主行加 $0.07$](../Tests/RACBFHoldReserve.lean#L45) | $(-2560.68,-0.18)$ | 两行原约束在首段均合格，主行至少为 $0.001$。段末可重选最优解。 |
| [备用反馈](../Tests/RACBFHoldReserve.lean#L58) | 首次 $(-3237.3,0)$ | 首次可行且非最优。该反馈从给定初态开始，对固定和时变制动界均能安全运行任意有限步。 |

### 两条末行给出的区间

固定物理力，局部时间 $0\le t\le d$。记 $(r_0,q_0)$ 为辅助初态。一般代数判据使用恒定辅助加速度下的位置与速度表达式。对本例的 $(3,0)$ 和 $d=0.1$，另已[证明所有实际四维解都满足这组等式](../Examples/RACBFHoldFlow.lean#L57)。
$$
r(t)=r_0+q_0t+\nu t^2/2,\qquad q(t)=q_0+\nu t.
$$
记 $A$ 为辅助末行，$B$ 为鲁棒主末行。对非负增益 $c_1,c_2$，[RACBF-064](TheoremIndex.md#racbf-064) 给出
$$
P_c(t)=1+(c_1+c_2)t+c_1c_2t^2/2>0 .
$$
以 $A_0(t)$ 和 $B_{0,i}(t)$ 表示把辅助输入置零后沿对应的匀速辅助轨迹计算的两行。其中物理轨迹 $i$ 与保持的物理力一致，且不依赖辅助输入。于是 $A=A_0+P_j\nu$，$B_i=B_{0,i}-P_k\nu$。由 [RACBF-065](TheoremIndex.md#racbf-065)、[RACBF-066](TheoremIndex.md#racbf-066)，两链分别要求
$$
L(t)=-A_0(t)/P_j(t)\le\nu,\qquad \nu\le U_i(t)=B_{0,i}(t)/P_k(t).
$$
[RACBF-069](TheoremIndex.md#racbf-069) 对同一命令同时检查两界和物理输入。对固定的非空路径族，若辅助输入没有额外限幅，[RACBF-070](TheoremIndex.md#racbf-070) 消去共同辅助输入。存在整段共用的常数 $\nu$ 当且仅当
$$
\left(\forall t\in[0,d],\ u\in\mathcal U(t)\right)
\quad\land\quad
\left(\forall t,\tau\in[0,d],\ \forall i,\ L(t)\le U_i(\tau)\right).
$$
证明取所有下界的上确界。两个时间变量可以不同。[独立下游](LibraryUsage.md#racbf-hold)给出逐时比较成立却没有共同输入的正反对照。轨迹存在和速度范围仍须另证。

**辅助初速度为零时**　若 $r_0\ge r_a$，则 [RACBF-067](TheoremIndex.md#racbf-067) 证明 $L(t)$ 单调不减，[RACBF-068](TheoremIndex.md#racbf-068) 将辅助行整段合格化归到一个终点下界。[RACBF-071](TheoremIndex.md#racbf-071) 进一步指出，存在共同输入当且仅当直接选 $\nu=L(d)$ 即可满足整段联合约束。对本例，
$$
A(t)=1/5+\nu(1+1.1t+0.05t^2),\qquad L(0.1)=-400/2221.
$$
[车辆上的等价判据](../Examples/RACBFHoldJoint.lean#L61)还逐时检验速度、力盒与主行上界。单独提高 $\nu$ 会使主行的允许范围更紧。

### 如何给两条约束选择裕量

给辅助行和主行分别预留 $\beta,m\ge0$。保留原完整目标、软行和输入盒。由[起点消元](../Examples/RACBFHoldOptimum.lean#L89)，冻结程序可行当且仅当
$$
-0.23Mg\le -2412.18-1650(\beta+m).
$$
[唯一最优输入](../Examples/RACBFHoldOptimum.lean#L178)为 $u=-2412.18-1650(\beta+m)$、$\nu=-0.2+\beta$。这一步没有保证保持期间的约束。

**一组可核验的充分条件**　对这个最优解族，令
$$
221/11105\le\beta\le1/5,\qquad m\ge0.07,\qquad
-3237.3\le -2412.18-1650(\beta+m).
$$
最后一项把力限定在已证明的受扰解估计范围。第一项下界恰使 $\nu\ge-400/2221$，上界保证 $\nu\le0$。[实际速度](../Examples/RACBFHoldFlow.lean#L154)在 $[20-3t,20-t/2]$ 内，[车距](../Examples/RACBFHoldFlow.lean#L161)不低于 $100-10.11t$。正速度下的阻力变化给出 $a(t)-a(0)\le3t/110$。由于辅助位置和速度均不增加，得到[主行下界](../Examples/RACBFHoldReserve.lean#L43)
$$
B(t)\ge B(0)-0.69t\ge0.001 .
$$
[双裕量定理](../Examples/RACBFHoldReserve.lean#L74)从解存在出发，对所有允许扰动的每个实际解保证整个首段的 `Held`、`Good` 及各时刻重选最优解存在。这里检验原两行，未要求始终留足起点的裕量。$0.07$ 是充分值，未证明最小性，也未证明重复求解收紧 QP 的多步安全。

### 备用反馈与最优反馈的区别

[备用策略](../Examples/RACBFHoldBackup.lean#L29)在物理状态上沿用已有反馈，取 $\nu=0$。从 $r=3,q=0$ 出发，[所有实际辅助解](../Examples/RACBFHoldBackup.lean#L55)保持该状态。把物理段证书和辅助轨迹合并，[全段结论](../Examples/RACBFHoldBackup.lean#L115)给出两硬行、速度与输入界、物理安全、投影可行裕量至少 $1/5$ 及后继留域。[任意有限步](../Examples/RACBFHoldBackup.lean#L124)与[指定扰动序列的四维拼接轨迹](../Examples/RACBFHoldBackup.lean#L142)都从原初态直接执行备用反馈。固定与时变道路各有 300 步实例。没有假设首段采用最优输入后可以无条件切入此策略。

<a id="adaptive-existence"></a>

## 定理 6.1 与 6.4 · 从指定初态得到全时安全解

书页 77–78、89（PDF 第 93–94、105 页）。[审查报告第 14 页](第6章_自适应控制障碍函数理论库只读审查报告_92558e0.pdf#page=14)要求核实全时执行的存在性。原有 [PACBF](#safety) 和 [RACBF](#racbf-safety) 接口回答每条已给定的解是否安全。这里保留这些结论，另补从指定状态出发的存在见证。

令 $F$ 为选定反馈下的**完整增广闭环向量场**，$C(t)$ 为主链与辅助链安全集的交，$z\in C(a)$。将从时刻 $a$ 起的全时解记作 $\mathrm{Sol}_a(F,y)$，新增结论为

$$
\exists y,\quad \mathrm{Sol}_a(F,y)\ \land\ y(a)=z\ \land\
\forall t\ge a,\quad y(t)\in C(t)\ \land\ b(x(t))\ge0 .
$$

**怎样得到这条解**　若已有同一 $F,a,z$ 的 `HasSolutionFrom` 见证，[PACBF-106](TheoremIndex.md#pacbf-106) 与 [RACBF-072](TheoremIndex.md#racbf-072) 分别将它接入定理 6.1 和 6.4。先对合格初态的所有实际解证明执行条件并调用前向不变性，再对选出的解提取物理输出。PACBF 要求真实递归行的受限域证书、`Regular`、`Signs` 和非负末权。RACBF 要求双链证书、`Signs` 及同一控制对的联合执行。初值包含所有受约束层。两条定理都保留指定初值和联合状态，避免只得到某个其他初态的解。

### 三种充分条件及其区别

| 路线 | 需要核对的条件 | 如何得到存在见证 |
| --- | --- | --- |
| A · 一致状态 Lipschitz | 两个状态空间完备。$F$ 对各固定状态时间连续，对状态有与未来时刻无关的全局 Lipschitz 常数。 | 复用[统一 Lipschitz 界下的前向完备定理](../ILeanSafeAutonomyCBF/Dynamics/GlobalExistence.lean#L29)得到全时解。若相应的执行约束在每个未来时刻和每个状态成立，可直接调用 [PACBF-107](TheoremIndex.md#pacbf-107) 或 [RACBF-073](TheoremIndex.md#racbf-073)。 |
| B · 线性增长 | 增广状态空间的闭球紧，$F$ 关于时间与状态联合局部 Lipschitz。每个 $b\ge a$ 存在 $c_b\ge0$，对 $s\in[b,b+2]$ 及所有 $y$ 有 $\|F(s,y)\|\le c_b(1+\|y\|)$。 | [DYN-028](TheoremIndex.md#dyn-028)给出每个初态的全时解。$c_b$ 可随时间窗变化。 |
| C · 紧集内延拓 | 同样要求闭球紧及联合局部 Lipschitz。初态在紧集 $K$ 内。从任一未来时刻、任一 $K$ 内状态重启的每条**有限段**解都留在 $K$ 内。 | [DYN-029](TheoremIndex.md#dyn-029)只要求给定起点在 $K$ 内，无需全空间线性增长界。 |

路线 B、C 的闭球紧条件在有限维实赋范状态空间中成立。它们的存在结论可直接作为两类 `exists_safe` 的输入。逐状态执行比沿安全起点的解执行更强，[下游对比](LibraryUsage.md#adaptive-existence)检验了两者的区别。三条路线均为充分条件。

### 延拓论证

1. [DYN-027](TheoremIndex.md#dyn-027) 允许每个 $[b,b+1]$ 有自己的正步长 $\delta_b$。在区间内从域内任一状态均可向前解至少 $\delta_b$ 时，依次拼接到 $\min(b+n\delta_b,b+1)$。有限段保持保证下一步可以重启。有限次后到达 $b+1$，再用[统一步长拼接](../ILeanSafeAutonomyCBF/Dynamics/Continuation.lean#L99)覆盖整个半轴。此步不假设唯一性。
2. [局部构造](../ILeanSafeAutonomyCBF/Dynamics/LocalGrowth.lean#L74)在时间与状态的紧柱体上取得一个 Lipschitz 常数。若半径 $R$ 的球上速度至多为 $MR$，则步长 $1/(M+1)$ 至多为 1，且速度上界乘该步长不超过 $R$。这满足 Picard–Lindelöf 存在定理所需的半径条件。
3. 在线性增长情形，以当前状态 $x$ 为中心取 $R=1+\|x\|$。球内 $1+\|y\|\le2R$，故 $M=2c_b$ 可独立于该状态选取。从 $[b,b+1]$ 内起步至多前进 1，正好由 $[b,b+2]$ 上的估计覆盖。
4. 在紧集情形，取包住 $K$ 的闭球并把半径增加 1。在该球与 $[b,b+2]$ 的乘积上取得速度上界。每次重启使用以当前状态为中心的单位闭球。由有限段保持反复使用这个上界，不假定待证的全时解已经存在。

### 正例与适用边界

- [PACBF 增长正例](../Tests/PACBFGrowth.lean#L74)取标量积分器和 $u(t,x)=\min(\max(tx,0),1)$，末权取零。速度有界，却[不存在统一状态 Lipschitz 常数](../Tests/PACBFGrowth.lean#L47)。对候选常数 $K$ 取 $t=K+1$，比较 $x=0$ 与 $1/t$ 即可。路线 B 给出[前向完备](../Tests/PACBFGrowth.lean#L58)。
- [反例 134](Assumptions.md#racbf-134)中反馈是线性的，联合场含二次项。完整双链初域为 $0\le r_0\le x_0$。在此域内，存在全时安全解当且仅当 $x_0\le1$。在[紧三角形](../Tests/RACBFEscapeCompact.lean#L29)上另行证明[所有有限重启解留域](../Tests/RACBFEscapeCompact.lean#L92)，由路线 C 得到[全时安全解](../Tests/RACBFEscapeCompact.lean#L116)。
- [独立下游](LibraryUsage.md#adaptive-existence)保留同一控制律、输入盒和 $(2,1)$，只去掉物理漂移的二次项，路线 A 即能证明全时安全。由此可定位逃逸的来源。若问题已单独假定闭环前向完备，反例不满足该前提。它检验的是能否仅由反馈正则性与障碍约束推得全时执行，未否定给定解上的安全保证。

<a id="tracking-convergence"></a>

## P2-04 · 从实际跟踪约束到内部状态收敛

原书第 81、89–90 页的[式 (6.19)–(6.20)](#tracking63)与[式 (6.31)–(6.32)](#tracking631)共用末坐标减移动目标这一误差。要判断首坐标是否趋于常数目标，先后需要三个推论。

### 1. 在访问点对平方求导

给定实际辅助解 $x$、输入 $\nu$ 和误差 $e$，记 $V=e^2$。若 $V$ 在 $x(t)$ 处可微，链式法则将同一决策的代数软行转成

$$
D_I(V\circ x)(t)+\epsilon V(x(t))\le\delta(t).
$$

这里 $I=[0,T]$，端点处按区间取导。[PACBF-114](TheoremIndex.md#pacbf-114) 从增广可行过程提取任意一个实际通道，[RACBF-074](TheoremIndex.md#racbf-074) 从联合可行过程提取辅助解。两者都无需最优性。若还想把导数展开成 $2e\,De$，则需要误差本身可微。对 $e(r)=|r-1|$，只对平方使用链式法则就够了。

[反例 137](Assumptions.md#racbf-137) 检验通用设计允许的 $e(r)=1+|r-1|$。在初点，平方也不可微，代数残差为 1，真实右导残差为 3。该例限制了向任意误差函数的推广。原正规形的光滑坐标可通过[移动误差可微性](TheoremIndex.md#pacbf-045)提供所需条件。

### 2. 从全时执行推出误差衰减

[PACBF-115](TheoremIndex.md#pacbf-115) 允许任意输入空间。给定 $[t_0,\infty)$ 上的解，若每个访问点的平方可微、实际输入始终执行软行、$\epsilon>0$ 且 $\delta(t)\to0$，则由 $V\ge0$ 和松弛微分不等式得到 $V\to0$，进而 $e\to0$。这一步单独要求全时解和松弛极限。有限时域的可行性、对松弛的代价惩罚均不能替代这些前提。

### 3. 从误差衰减恢复四个坐标

取四阶辅助块 $(p,p',p'',p''')$，记 $z=p-p^\ast$。式 (6.19) 中的增益均为正时，[反例 136](Assumptions.md#pacbf-136) 仍可有 $e\equiv0$ 且 $p=5+\cos t$。为排除这种情形，选 $a,b,c>0$，用 [`fourthGains`](../ILeanSafeAutonomyCBF/Adaptive/TrackingConvergence.lean#L45) 按原书次序取

$$
(k_1,k_2,k_3)=(abc,ab+ac+bc,a+b+c).
$$

[PACBF-116](TheoremIndex.md#pacbf-116) 展开 $e=z'''+k_3z''+k_2z'+k_1z$。写 $u=z$、$v=z'+az$、$w=z''+(a+b)z'+abz$，则

$$
w'=e-cw,\qquad v'=w-bv,\qquad u'=v-au.
$$

[PACBF-117](TheoremIndex.md#pacbf-117) 只需沿轨迹的三条坐标导数恒等式和 $e\to0$。连续应用三次[一阶滤波收敛](../ILeanSafeAutonomyCBF/Adaptive/RelaxationTracking.lean#L113)，依次得到 $w,v,u\to0$，再由定义解出 $p\to p^\ast$、$p',p'',p'''\to0$。[PACBF-118](TheoremIndex.md#pacbf-118) 从四阶标量正规形和全时执行的软行直接给出这四个极限。该分解只提供一族充分条件。它允许重根，未覆盖所有稳定多项式，也未约束四个坐标以外的内部变量。

**正例**　令 $E=\exp(-t/2)$，$p=5+E$，$\nu=E/16$，取 $(a,b,c)=(1,1,1)$，即 $k=(1,3,3)$。[真实解](../Tests/PACBFTrackingStable.lean#L39)的[各级硬约束](../Tests/PACBFTrackingStable.lean#L66)均成立。误差为 $E/8$，取 $\epsilon=2$，[软行恰好取等](../Tests/PACBFTrackingStable.lean#L85)，$\delta=V=E^2/64$ [始终严格为正并趋零](../Tests/PACBFTrackingStable.lean#L97)。[定理调用](../Tests/PACBFTrackingStable.lean#L114)得到极限 $(5,0,0,0)$。另见[独立下游的相异速率与两类最小松弛](LibraryUsage.md#tracking-convergence)。

<a id="pacbf-attainment"></a>

## P2-05 · 辅助输入方向与冻结最优解存在

**原式的适用域**　书页 81 的式 (6.18) 在标量通道系数 $g>0$ 时把辅助约束写成下界。若 $d+g\nu\ge0$，则 $g<0$ 时得到上界，$g=0$ 时只能检验 $d\ge0$。书页 82 的式 (6.21) 与 (6.22) 都按带符号的辅助输入线性计费。归一化的正尺度不会产生输入限幅。以下结论针对给定时刻、给定状态下的决策，积分问题另需核查动力学和可积性。

### 1. 用相同物理系统检验方向

[反例 138](Assumptions.md#pacbf-138) 采用 $p'=g\nu$，在 $(x,v,p)=(1,0,1)$ 处两式的共同可行条件为

$$
-1\le u\le1,\quad 1+g\nu\ge0,\quad r\ge0,\quad u+g\nu+r\ge0,\quad\delta\ge0.
$$

在[这组尺度与权重](../Examples/PACBFOrientation.lean#L268)下，[原始与归一化目标](../Examples/PACBFOrientation.lean#L338)分别为

$$
J_{21}=u^2+\frac{\nu+\delta^2+(r-1)^2}{4},\qquad
J_{22}=\frac{u^2+\nu+\delta^2+(r-1)^2}{4}.
$$

- $g=-1$ 时，$u=\delta=0,r=1,\nu=-N$ 对每个 $N\ge0$ 可行，两代价均为 $-N/4$。[PACBF-122](TheoremIndex.md#pacbf-122) 从可行代价无下界排除最优决策。
- $g>0$ 时，[辅助行直接给出](../Tests/PACBFAttainment.lean#L23) $\nu\ge-1/g$。两种目标的其余项非负，故[最优决策](../Tests/PACBFAttainment.lean#L53)可取 $(0,-1/g,1,0)$，最优值均为 $-1/(4g)$。正通道的[一般存在定理调用](../Tests/PACBFAttainment.lean#L42)与显式解一致。
- [方向判据](../Tests/PACBFAttainment.lean#L92)给出此模型、此冻结状态下的充要条件，两种程序各自存在最优解当且仅当 $g>0$。$g=0$ 只用于检验代数程序，缺少辅助相对阶证书。其他模型可能通过别的约束提供下界，不能把该判据推广到任意 PACBF。

以 $g>0$ 为例，若原辅助通道为 $-g$，取 $\mu=-\nu$ 后，[联合动力学](../Tests/PACBFAttainment.lean#L105)不变，[可行决策](../Tests/PACBFAttainment.lean#L110)一一对应。此时线性项应变成 $-\mu/4$。[代价集合相等](../Tests/PACBFAttainment.lean#L123)说明仅换坐标无法恢复最优解。用 $+\mu/4$ 则在同一可行集上[改变了最小值的存在性](../Tests/PACBFAttainment.lean#L135)。

### 2. 可检查的充分条件

对任意阶 `Design.point`，设物理输入与当前时变盒的交集 $K$ 紧，归一化参数满足 `Objective.Valid`，努力函数 $C$ 在非负实轴上连续。对每个通道，存在一个对所有可行决策通用的实数下界 $L_i\le\nu_i$。这些下界可由约束导出，允许为负，也可依赖冻结时刻和状态。假定至少有一个联合可行决策。

[PACBF-119](TheoremIndex.md#pacbf-119) 给出目标的连续性。[PACBF-124](TheoremIndex.md#pacbf-124) 直接从输入集闭性和冻结后的仿射约束证明可行集闭。这里对决策变量取极限，无需沿状态求导。对任意子水平 $J_{22}\le M$，先减去

$$
m_0=c_0\frac{C(0)}{u_{\rm lim}}+
\sum_i W_i\frac{L_i}{\nu_{i,\max}}.
$$

这使每项增量均非负。于是[每个增量都不超过 $M-m_0$](../ILeanSafeAutonomyCBF/Adaptive/ObjectiveSublevel.lean#L45)，故 $\nu_i$ 同时有上下界，$\delta_i$ 的绝对值有界。额外给出紧的末权范围时，[PACBF-120](TheoremIndex.md#pacbf-120) 已能得到紧性。接下来按原书允许的两种末项权重分别处理。

| 条件 | 证明方法 |
| --- | --- |
| $Q>0$ | 二次项还控制 $r$ 与目标的距离。[PACBF-121](TheoremIndex.md#pacbf-121) 给出代价子水平集在上述输入限制下的紧性，[PACBF-125](TheoremIndex.md#pacbf-125) 与实际闭可行集相交得到可行子水平集紧性。取可行点的代价为 $M$，调用 [PACBF-052](TheoremIndex.md#pacbf-052)。 |
| $Q=0$ | 末权不影响代价。固定联合控制 $w=(u,\nu)$ 和松弛，只保留最小可行末权。[PACBF-123](TheoremIndex.md#pacbf-123) 确认该选择可行且最小，[PACBF-126](TheoremIndex.md#pacbf-126) 证明选取后的可行子水平集紧。 |

具体地，对主行 $A(w)+rB\ge0$，若已有可行末权，令

$$
r_{\min}(w)=
\begin{cases}
\max(0,-A(w)/B),&B>0,\\
0,&B\le0.
\end{cases}
$$

固定时刻和状态后 $B$ 是常数，故选择映射对 $w$ 连续。当 $Q=0$ 时，先把末权暂存为零以获得紧的参数集，再映射到 $r_{\min}(w)$，与真实可行条件相交。这里没有假设暂存的零末权能执行主行。每个原可行点在截面上都有同代价代表，故在截面上取到的最小值也是原问题最小值。

**结论**　[PACBF-127](TheoremIndex.md#pacbf-127) 对两种权重统一给出原冻结程序最优解存在性。[独立下游](LibraryUsage.md#pacbf-attainment)还给出了 $Q=0$ 时原问题的每个非空可行子水平集都不紧而能取到最小值的实例。该结果未断言最优解唯一、跨时刻可连续选取或可沿给定轨迹执行。

<a id="racbf-feedback"></a>

## P2-06 · 从逐点最优到局部 Lipschitz 反馈

**原书接口**　书页 89–90 的[定理 6.4](#racbf-safety)对控制器有 Lipschitz 要求。[式 (6.33)](#program631)是时域积分问题，以下讨论固定时间和状态后用于逐次求解的 `Design.point`。[RACBF-042](TheoremIndex.md#racbf-042) 和 [RACBF-043](TheoremIndex.md#racbf-043) 回答同一点有没有最优决策以及是否唯一。局部 Lipschitz 需要同时比较邻域内不同点的解。

### 为何逐点唯一仍然不够

[反例 139](Assumptions.md#racbf-139) 采用 $\dot x=u-1,\ \dot r=\nu$。对一阶障碍 $B$，记 $a=B'(x)\ge1$，增益均取恒等函数。主行和辅助行分别为

$$
a(u-1)-\nu+B(x)-r\ge0,\qquad \nu+r\ge0.
$$

[全域证书](../Examples/RACBFMoving.lean#L114)在定义 6.2 的静态输入域用 $(1-B(x)/a,-r)$ 使两行恰好取等。冻结 QP 另有物理盒 $[-2,2]$。此时对 $0\le r\le B(x)$ 改用 $(1,0)$ 作硬行见证，软行可增加松弛。[全域唯一性](../Tests/Counterexamples/RACBFFeedback.lean#L53)没有将静态配平输入假定为盒内输入。

令 $B(x)=2+x+\frac23\max(x,0)^{3/2}$。在 $(s^2,1)$，$0\le s\le1/4$，软行变为 $\delta\ge0$。令 $a=1+s,\ d=s-s^2-\frac23s^3$。投影满足其余约束，[最优三元组](../Examples/RACBFMoving.lean#L262)为 $(ad,-d,0)/(1+a^2)$。用 $d\ge s/2$ 和 $1+a^2\le3$ 得到[两个输入变化量均至少为 $s/6$](../Tests/Counterexamples/RACBFFeedback.lean#L80)。状态变化只有 $s^2$，所以任给相对邻域和有限常数，都能[构造违反估计的点](../Tests/Counterexamples/RACBFFeedback.lean#L102)。[反例总定理](../Tests/Counterexamples/RACBFFeedback.lean#L190)允许反馈只在该严格内点附近逐点最优，松弛量可以逐点另选。

### 单半空间下的充分条件

取参数 $y$，可以是状态、时间与状态的组合，或某个切片的坐标。两个实输入的代价为 $u^2+\nu^2$，松弛项为 $P(y)\delta^2$，$P(y)>0$。设所有可行决策满足同一主行 $a(y)u+c(y)\nu\ge d(y)$。省略参数，记 $N=a^2+c^2>0$、$d_+=\max(0,d)$，定义

$$
p=(u_p,\nu_p,0)=\left(\frac{a d_+}{N},\frac{c d_+}{N},0\right).
$$

| 结论 | 推导和适用条件 |
| --- | --- |
| [RACBF-075](TheoremIndex.md#racbf-075) | 主行左侧为 $d_+$。阈值为负时，投影为零且主行不活跃。 |
| [RACBF-076](TheoremIndex.md#racbf-076) | 对任何满足主行的 $z=(u,\nu,\delta)$，有 $J(z)-J(p)\ge(u-u_p)^2+(\nu-\nu_p)^2+P\delta^2$。展开后余项为 $2d_+(au+c\nu-d_+)/N$。当 $d\le0$ 时余项为零，否则由主行知其非负。 |
| [RACBF-077](TheoremIndex.md#racbf-077) | 核对 $p$ 同时满足输入域、其余硬行和零松弛软行后，上式给出最优性。若代价相同，三项偏差均为零，故最优决策唯一。其他行可以取等。 |
| [RACBF-078](TheoremIndex.md#racbf-078) | 若 $a,c,d$ 在参数域上局部 Lipschitz，取正部仍保持该性质。映射 $(a,c,d_+)\mapsto p$ 在 $N>0$ 处连续可微。逐点非零由连续性给出局部正下界，无需在无界域上预设统一下界。 |
| [RACBF-079](TheoremIndex.md#racbf-079) | 若上述条件在同一参数域成立，任一最优选择在域内与 $p$ 逐点相等，因而相对于该域局部 Lipschitz。 |

**正例**　只将障碍函数改成 $B(x)=2+x+\max(x,0)^2$。此时 $a=1+2\max(x,0)$，$d=a+1-B(x)$ 在 $r=1$ 时与 $a$ 一样局部 Lipschitz。在 $|x|\le1/4$ 上，[真实冻结问题](../Tests/RACBFFeedback.lean#L99)对所有时间和最优选择共享一个 Lipschitz 常数。[与零点的比较](../Tests/RACBFFeedback.lean#L124)另有显式界 $\operatorname{dist}(k(x),k(0))\le |x|/2$，其中使用乘积最大范数。该式只比较一个端点固定为零的情形。

**联合状态正例**　同一设计可以让两个状态一起变化。取 $R=[-1/4,1/4]\times[1,5/4]$，$(0,9/8)$ 是[内点](../Tests/RACBFFeedback.lean#L155)。两条初始裕量在 $R$ 上[严格为正](../Tests/RACBFFeedback.lean#L159)。记 $e=r-1$，主行阈值变为 $D=a+r-B(x)$。跟踪误差一般不为零，[软行](../Tests/RACBFFeedback.lean#L202)为 $2e\nu+e^2\le\delta$。

在该矩形，[阈值估计](../Tests/RACBFFeedback.lean#L173)给出 $0\le D\le1/2$ 及 $e(a^2+1)\le2D$。因此投影的辅助输入 $\nu_p=-D/(a^2+1)\le-e/2$。由 $e\ge0$ 得 $2e\nu_p+e^2\le0$，所以[零松弛可行](../Tests/RACBFFeedback.lean#L233)。[唯一解](../Tests/RACBFFeedback.lean#L259)为 $(aD,-D,0)/(a^2+1)$。在整个紧矩形上，[一个常数同时适用于任意时刻和任意最优选择](../Tests/RACBFFeedback.lean#L284)。这里检验初值和反馈正则性，未断言该矩形前向不变。

**适用界限**　这里的二次输入代价取等权，且须逐点检查投影在完整约束下可行。若软行需要正松弛或另一硬行排除投影，必须另行求解。状态域上的局部 Lipschitz、沿解输入随时间的 Lipschitz 和全时解存在分别需要证明。定理 6.4 的安全结论仍须核验执行条件及初值。见[独立下游的主行切换](LibraryUsage.md#racbf-feedback)及[全时解条件](#adaptive-existence)。

<a id="execution"></a>

## P2-07 · 从端点递归到实际执行

对应原书第 82–86、91 页，参见[第 6 章审查第 19 页](第6章_自适应控制障碍函数理论库只读审查报告_92558e0.pdf#page=19)。[旧适配器](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveSimulation.lean#L117)在传入的端点关系上令 `valid` 恒真。[ADA-017](TheoremIndex.md#ada-017) 精确说明它与 `Program.Recursive` 的等价性。该结论没有对被省略的扰动或段内状态作出断言。

### 每个扰动有解，每条解通过

固定允许扰动类型 $\Omega\ne\varnothing$。令 $F(i,x,z,\omega,h)$ 表示从状态 $x$ 施加决策 $z$ 后，$h$ 是扰动 $\omega$ 下的实际解，$e_i(h)$ 是下一采样点的**完整状态**，$G$ 是关于这条解的检查。用 [`penaltyRuns`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveExecution.lean#L29) 把 $(\omega,h)$ 放入执行见证，将 $G$ 单独放入 `valid`。若存在多解，$F$ 必须包含每一条解。若先施加 $G$ 再定义 $F$，后续证明无法恢复已删除的路径。

记 $O_i(x)$ 为全部最优决策。零步 $B_0(i,x)$ 只要求当前程序可行。余下 $n+1$ 步时先要求 $O_i(x)\ne\varnothing$，再要求

$$
\forall z\in O_i(x),\ \forall\omega\in\Omega,\quad
(\exists h,\ F(i,x,z,\omega,h))\ \land\
\forall h,\ F(i,x,z,\omega,h)\Rightarrow
\bigl(G(i,x,z,\omega,h)\land B_n(i+1,e_i(h))\bigr).
$$

这就是 `RobustOptimal`。定义 $E(i,x,z,y)\iff\exists\omega,h,\ F(i,x,z,\omega,h)\land e_i(h)=y$。下表中的前缀均从指定初态出发，取所有最优决策和所有实际解，无论此前检查是否成功。

| 定理 | 数学内容 |
| --- | --- |
| [ADA-031](TheoremIndex.md#ada-031) | `Along` 把非终端节点的局部义务沿实际前缀传播。只需证明义务在各步集合内成立，实际后继仍在下一集合。 |
| [ADA-032](TheoremIndex.md#ada-032) | `AllRuns` 等价于精确端点 $E$ 上的递归可行性与 `AllValid`。后者要求每一条实际解通过 $G$，包括终点相同的不同路径。 |
| [ADA-033](TheoremIndex.md#ada-033) | $B_n$ 等价于 `AllRuns` 与 `Realizable`。后者逐最优决策、逐扰动要求存在解。只证明某对 $(\omega,h)$ 存在并不够。 |
| [ADA-034](TheoremIndex.md#ada-034) | 从 $B_n$ 提取原模型的 `AllRuns` 结论，无需改变决策或丢弃轨迹。 |
| [ADA-035](TheoremIndex.md#ada-035) | 对任一端点关系 $S$，若其上递归可行，且实际前缀满足 `Covers`、`AllValid`、`Realizable`，则 $B_n$ 成立。覆盖方向为 $F\Rightarrow S(i,x,z,e_i(h))$。 |
| [ADA-036](TheoremIndex.md#ada-036) | 若 $G$ 包含正确起点及闭段逐时守卫，$e_i(h)=h(\Delta)$，并在每个实际非终端节点选定最优策略，则得到该策略的 `Program.RobustRun`。选择先于扰动。 |

精确端点时，前两个等价式给出充要条件。采用更大的 $S$ 可以复用现有的端点证明，但可能引入不可行的虚构后继，因此给出的是充分条件。若 $F$ 本身遗漏部分解，即使每种扰动都还保留一条解，`Realizable` 也不能代替模型完整性。[反例 140](Assumptions.md#pacbf-140)区分了终端可行、存在安全分支、所有分支通过和每个扰动有解。

### 只重选松弛时的实际指令

设 $z=((u,\nu),r,\delta)$。保持 $u,\nu,r$，允许在每个时刻重新选择代数松弛 $\delta'$。下式使用当前实际时刻和状态对应的程序 $P$，而非采样起点的程序。

$$
\exists\delta',\ P.\mathrm{Feasible}((u,\nu),r,\delta')
\iff (u,\nu)\in P.\mathrm{domain}\ \land\ r\ge0\ \land\
P.\mathrm{offset}(u,\nu)+rP.\mathrm{slope}\ge0.
$$

| 定理 | 数学内容 |
| --- | --- |
| [PACBF-128](TheoremIndex.md#pacbf-128) | 上式的充要性。充分性直接选取当前各软行的下界。 |
| [PACBF-129](TheoremIndex.md#pacbf-129) | `SameHard` 要求联合输入和末权分别相等。重建决策可行时可沿用其松弛。 |
| [PACBF-130](TheoremIndex.md#pacbf-130) | `Checked` 同时检查原守卫、硬指令一致及重建可行，从而保证实际硬指令可行。 |
| [PACBF-131](TheoremIndex.md#pacbf-131) | 若在同一策略的每种扰动、每条解、每个段内时刻，旧守卫蕴含新守卫，则鲁棒执行证明可以转移。 |
| [PACBF-132](TheoremIndex.md#pacbf-132) | 当策略逐段满足一致性和重建可行性时，加上 `Checked` 前后的鲁棒执行等价。 |
| [PACBF-133](TheoremIndex.md#pacbf-133) | 由带检查的鲁棒执行得到原守卫与实际硬指令可行性在每个闭段同时成立。 |

在[本章巡航重建](../Tests/PACBFCommand.lean#L31)中，一致性等价于 $\nu=0,r=1$。这只是复用该固定重建的条件。实际辅助状态满足 $p(t)=1/10+\nu t$，[增广轨迹](../Tests/PACBFCommand.lean#L55)核对了初值与导数。若使用其他指令，应携带实际 $p$ 至后继，不能无条件重置。[反例 141](Assumptions.md#pacbf-141)中预设的重建指令通过检查，但实际指令的主行立即变负。

[原策略](../Tests/PACBFCommand.lean#L93)及[预留裕量策略](../Tests/PACBFCommand.lean#L108)直接使用可行策略的鲁棒执行证明，无须最优性。二者都已验证任意有限步，后者适用 $0\le m\le3963/11000$。[300 段回归](../Tests/PACBFCommand.lean#L115)取步长 $1/10$ 秒及预留量 $m=1/4$。[独立下游](LibraryUsage.md#execution)另行检验非零辅助速率、两条同端点路径与逐时松弛。

<a id="update"></a>

## 维护与复验

按[入库流程](TheoremAdmission.md#chapter-membership)登记主库编号与来源。前两批各新增 16 条公开结论，第 6.2.2 节新增 29 条，第 6.2.3 节新增 20 条，第 6.3 节新增 23 条，第 6.3.1 节和第 6.3.2 节各新增 30 条，第 6.3.3 节新增 10 条，初审时第 6 章累计 174 条。[P1-01](Chapter6Remediation.md#p1-01) 新增 PACBF-082–087，[P1-02](Chapter6Remediation.md#p1-02) 新增 PACBF-088–096，[P1-03](Chapter6Remediation.md#p1-03) 新增 PACBF-097–101，[P1-04](Chapter6Remediation.md#p1-04) 新增 RACBF-064–071，[P2-01](Chapter6Remediation.md#p2-01) 新增 PACBF-102–105。[P2-02](Chapter6Remediation.md#p2-02) 新增 DYN-027–029、PACBF-106–107 与 RACBF-072–073。[P2-03](Chapter6Remediation.md#p2-03) 新增 PACBF-108–113。[P2-04](Chapter6Remediation.md#p2-04) 新增 PACBF-114–118 与 RACBF-074。[P2-05](Chapter6Remediation.md#p2-05) 新增 PACBF-119–127。[P2-06](Chapter6Remediation.md#p2-06) 新增 RACBF-075–079，[P2-07](Chapter6Remediation.md#p2-07) 新增 PACBF-128–133、ADA-031–036，[P2-08](Chapter6Remediation.md#p2-08) 新增 ADA-037–044，[P2-09](Chapter6Remediation.md#p2-09) 新增 RACBF-080–088，[P2-10](Chapter6Remediation.md#p2-10) 新增 RACBF-089–093，累计 273 条。[车辆间距的下游调用](LibraryUsage.md#racbf-acc)直接核验临界加速度和实际受扰解。[比较接口的下游调用](LibraryUsage.md#adaptive-comparison)同时核对一条物理路径和一个混合实现。[式 (6.33) 的下游调用](LibraryUsage.md#racbf-qp)独立证明了逐点最优与积分最优。[定理 6.3 的下游调用](LibraryUsage.md#pacbf-qp)同时检查任意有限步和保持段端点。定理 6.2 的[下游项目](../integration/Downstream/IntegralDemo/PACBFStrict.lean#L23)直接验证真实轨迹、等价式的两个方向及指数估计，历史中的 `v0.6.0-dev` 仅标识开发批次。本章随 [v0.6.0](Release.md#v0-6-0) 正式发布，跨项目复用请[按标签引用](LibraryUsage.md#chapter6-snapshot)。按[本地验证](../README.md#本地验证)和[使用说明](LibraryUsage.md#pacbf)复验。

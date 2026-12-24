# 第 5 章逐式核查 · 参数学习与状态可行性

[第 5 章审查整改](Chapter5Remediation.md) · [P1-01 回放与选解](#replay-choice) · [反例 102](Assumptions.md#choice-102) · [P1-02 单步可靠性](#regular-depth) · [反例 103](Assumptions.md#depth-103) · [P1-03 停止与失败率](#stopping-rate) · [反例 104](Assumptions.md#rate-104) · [P1-04 增广最优保持](#augmented-hold) · [反例 105](Assumptions.md#hold-105) · [P2-01 首触评分](#score-derivative) · [反例 106](Assumptions.md#score-106) · [P2-02 算法 1](#search-priority) · [反例 107](Assumptions.md#priority-107) · [P2-03 逐层正则性](#power-regularity) · [反例 108](Assumptions.md#power-108) · [P2-04 全局重启](#global-restarts) · [反例 109](Assumptions.md#escape-109) · [P2-05 连续分类](#continuous-labels) · [反例 110](Assumptions.md#half-open-110) · [P2-06 多行计划](#joint-restarts) · [反例 111](Assumptions.md#joint-111) · [P2-07 两轮反馈](#feedback-rounds) · [反例 112](Assumptions.md#feedback-112) · [P2-08 增广回放平移](#translated-replay) · [反例 113](Assumptions.md#translated-113) · [P2-09 双盘共同输入](#opposed-rows) · [反例 114](Assumptions.md#pair-114) · [P2-10 六秒进展](#braking-loss) · [反例 115](Assumptions.md#cap-115) · [P3-02 评分与罚权](#score-evidence) · [反例 116](Assumptions.md#score-116) · [P3-03 实验与复杂度](#experiment-evidence) · [反例 117](Assumptions.md#table-117) · [失败数条件界](#failure-counts)

[最终复审](第5章_最终复审与版本发布条件核查_9a9d00c.pdf) · [复审修订](Chapter5Remediation.md#final-review) · [v0.5.0 发布验证](Release.md#v0-5-0) · [路线 9a](BookMap.md#step-9a) · [反例 82–87](Assumptions.md#fit-82) · [调用方法](LibraryUsage.md#learning) · [定理索引](TheoremIndex.md#learn-001)

第 5 章的四项验收均已收入 [`v0.5.0`](Release.md#v0-5-0)。下文各批次的版本号、模块数与测试结果记录当时的验证范围。

[状态标签与定义 5.1](#state-labels) · [定义 5.2](#def52) · [式 (5.20)](#score52) · [式 (5.21)](#row52) · [定理 5.1 条件版](#theorem51)

[式 (5.22)](#augmented) · [图 5.5](#training) · [真实标签](#feedback-replay) · [有限覆盖](#generalization) · [平移复用](#translation) · [反例 92–96](Assumptions.md#augmented-92)

[双圆盘](#composite) · [60 步与第 61 次判定](#sixty) · [局部陷阱](#trap) · [学习约束](#learned-robot) · [图 5.6–5.8 与表 5.3](#table53) · [反例 97–101](Assumptions.md#horizon-97)

## 第 5.1 节 · 参数学习

稳定基线为 [v0.4.0](Release.md#v0-4-0)，开发基线为 [586fab9](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/586fab9ea41e51f323ee8dc07a007c1cdf4f1cf2)。第 5.1 节正文覆盖印刷第 53–64 页（PDF 第 69–80 页）。图 5.3 和表 5.2 排在印刷第 65 页（PDF 第 81 页）第 5.2 节标题之前，归入第 5.1 节的实验材料。LEARN-001–041 是项目证明的性质及补充条件。原书本节没有编号定理。

**核心结论**　分类器接受、方向 LP 有解、实际 SP1 完成和闭时域安全是四个不同的判断。用已验证的初始记录启动搜索，要求 FGO 和 GD 返回点都重新通过同一 SP1 且实际评分不升，可以保住前一轮的可行性。要进一步证明采样间安全，仍需验证施加在物理系统上的输入。

<a id="online"></a>

## 在线问题 SP1 与参数化

| 原书位置 | Lean 证据与验证范围 |
| --- | --- |
| (5.1)，印刷 53 / PDF 69 | [闭时域安全](../ILeanSafeAutonomyCBF/Learning/Online.lean#L135)对每个时刻及每个障碍要求非负。同类型复用参数，每个障碍保留自己的输出和行。另见[多行物理可行域及重启](#joint-restarts)。 |
| (5.3)，55–56 / 71–72 | [在线问题](../ILeanSafeAutonomyCBF/Learning/Online.lean#L108)共用一个输入和一个 CLF 松弛量，代价为径向控制代价加松弛平方罚。原书写 $p_t$。本库同一 `Online` 实例采用[固定非负罚权](#score-evidence) $w$。有限障碍、有限输入盒及二次目标时有 QP 表示。紧输入集、连续代价时，存在共同输入即可取得最小值。 |
| (5.4)，56 / 72 | [幂增益](../ILeanSafeAutonomyCBF/Learning/Online.lean#L27)取正系数和至少为 1 的实指数。非负层按原式，负层采用奇延拓。已证有界正半区间 K 类性质及右导数。[沿解逐层检查](#power-regularity)给出剩余求导次数与幂次之间的条件。 |
| 算法 1 第 2–3 步，60 / 76 | [高阶初值筛选](../ILeanSafeAutonomyCBF/Learning/Online.lean#L114)检查每个障碍第 0 至 m−1 层。[完整执行](../ILeanSafeAutonomyCBF/Learning/Online.lean#L124)固定初态，每个采样点求最优解，各段按同一状态函数和实际保持命令解 ODE。末端不额外求解。 |

原书等周期情形取 `Schedule.periodic 0 Δ hΔ`。库也允许严格递增的有限非均匀网格。固定回放是否满足上述要求、是否存在某条完整最优回放、是否到达终端容差集分别由 `Solves`、`Feasible`、`Reaches` 表达。

**索引**　[LEARN-001](TheoremIndex.md#learn-001) · [LEARN-002](TheoremIndex.md#learn-002) · [LEARN-003](TheoremIndex.md#learn-003) · [LEARN-004](TheoremIndex.md#learn-004) · [LEARN-005](TheoremIndex.md#learn-005) · [LEARN-006](TheoremIndex.md#learn-006) · [LEARN-007](TheoremIndex.md#learn-007) · [LEARN-008](TheoremIndex.md#learn-008) · [LEARN-009](TheoremIndex.md#learn-009) · [LEARN-010](TheoremIndex.md#learn-010) · [LEARN-011](TheoremIndex.md#learn-011)

<a id="score"></a>

## 首次激活与评分

式 (5.2)、(5.5)–(5.6)，印刷 54–56 / PDF 70–72。固定障碍、环境、初始状态、求解器选解及观测窗口。令 R 为 HOCBF 行左端，b 为原始障碍裕度。取等号的对象是 R。

$$
t_a=\min\{t\in I:R(t)=0\},\qquad D=b(x(t_a)).
$$

[首次激活](../ILeanSafeAutonomyCBF/Learning/Activation.lean#L33)用最小元，[评分](../ILeanSafeAutonomyCBF/Learning/Activation.lean#L37)用偏函数的图表达。存在等号时，在有限网格或行连续的紧时窗中取得首次时刻。无等号时没有评分。控制切换时行可能跳跃，连续性条件须另核对。参数确定后沿固定执行取值，不能自由挑一个更小的后续裕度。

图 5.1 说明几何动机。评分大小不能单独排序未来可选控制集，[反例 82](Assumptions.md#fit-82)给出较低评分后无可选输入的情形。[测试](../Tests/Offline.lean#L43)排除了未激活时补零。

**索引**　[LEARN-012](TheoremIndex.md#learn-012) · [LEARN-013](TheoremIndex.md#learn-013) · [LEARN-014](TheoremIndex.md#learn-014) · [LEARN-015](TheoremIndex.md#learn-015) · [LEARN-016](TheoremIndex.md#learn-016)

<a id="classifier"></a>

## 离线问题 SP2 与分类约束

式 (5.6)–(5.8)，印刷 56–58 / PDF 72–74。参数可取实向量或有固定分量的切片。给定 [离线实验](../ILeanSafeAutonomyCBF/Learning/Activation.lean#L82)，筛选域外不贴标签，域内按选定执行判据给出 ±1。指定执行被判为负例还可能源于目标未达、记录不完整或选择了不同的最优解。要排除全部合法的 SP1 回放，须证明任意选解都失败。[平衡样本](../ILeanSafeAutonomyCBF/Learning/ParameterSearch.lean#L46)记录两种标签的等量索引族，[样本拟合](../ILeanSafeAutonomyCBF/Learning/Activation.lean#L97)只比较给定点的正负号。检验 (5.10) 时明确要求 H 在所用参数处可微。

固定可评分点，令 F 表示实际成功，参数筛选域为 B，E 为评分的定义域。则所有预测入选记录均有效的充要条件为

$$
 B\cap E\cap\{H\ge0\}\subseteq F.
$$

要把预测问题的全局最优解转移到真实问题，还可要求分类器保留至少一个真实最优点，并在筛选域排除假阳性。该结论需要取得最优值的证据。若有整段执行的认证裕度 M，可通过损失界和覆盖证明可靠性。例如对每个接受点 p，找到样本 s 满足

$$
 M(s)-M(p)\le L\,d(p,s)\le M(s),\qquad M(p)\ge0\Rightarrow p\in F.
$$

[覆盖正例](../Tests/Offline.lean#L25)在域 [0,3] 上由样本 2 认证接受区间 [3/2,3]，仍保留了[真实最优点](../Tests/Offline.lean#L46)。[反例 82](Assumptions.md#fit-82)检验缺少此类依据时的假阳性。

**索引**　[LEARN-017](TheoremIndex.md#learn-017) · [LEARN-018](TheoremIndex.md#learn-018) · [LEARN-019](TheoremIndex.md#learn-019) · [LEARN-020](TheoremIndex.md#learn-020) · [LEARN-021](TheoremIndex.md#learn-021)

<a id="directions"></a>

## 辅助动力学与方向线性规划

| 原书位置 | Lean 证据与范围 |
| --- | --- |
| (5.9)–(5.10)，印刷 58 / PDF 74 | [辅助参数流](../ILeanSafeAutonomyCBF/Learning/GuidedStep.lean#L101)使用搜索时间。沿程施加 [方向约束](../ILeanSafeAutonomyCBF/Learning/GuidedStep.lean#L30)，初始被接受且满足扩展 K 类和下界条件时，保持 H 非负。 |
| (5.11)，58 / 74 | [链式法则](../ILeanSafeAutonomyCBF/Learning/GuidedStep.lean#L107)要求目标在所用参数处可微。实值函数 D 必须在使用范围代表实际评分。首次等号、唯一评分或有限差分均不自动提供可微性。详见 [P2-01](#score-derivative)。 |
| (5.12)，59 / 75 | [最优方向](../ILeanSafeAutonomyCBF/Learning/GuidedStep.lean#L35)最小化给定线性代价。已接受、方向盒含零且增益范围合格时，零方向可行，紧盒确保取优。任意点可用最大可达分类器斜率判定可行。斜率非正允许停滞。 |
| 连续与离散 | 逐时满足精确 LP 的给定参数流可以保持接受且目标不增。起点一次 LP 不足以控制有限步，见[反例 84](Assumptions.md#overshoot-84) 与[反例 85](Assumptions.md#empty-85)。[短步定理](../ILeanSafeAutonomyCBF/Learning/GuidedStep.lean#L145)要求真实斜率严格负，且在内部或边界严格向内。[估计误差版本](../Tests/GuidedStep.lean#L122)还核对单侧误差。 |

(5.12) 是方向 LP，(5.3) 在相应二次性条件下是在线 QP。没有由“所有变量均为输入”推断处处梯度非零。连续执行的结论须先给出参数流的存在性。

**索引**　[LEARN-022](TheoremIndex.md#learn-022) · [LEARN-023](TheoremIndex.md#learn-023) · [LEARN-024](TheoremIndex.md#learn-024) · [LEARN-025](TheoremIndex.md#learn-025) · [LEARN-026](TheoremIndex.md#learn-026) · [LEARN-027](TheoremIndex.md#learn-027) · [LEARN-028](TheoremIndex.md#learn-028) · [LEARN-029](TheoremIndex.md#learn-029) · [LEARN-030](TheoremIndex.md#learn-030) · [LEARN-031](TheoremIndex.md#learn-031) · [LEARN-032](TheoremIndex.md#learn-032)

<a id="search"></a>

## 算法 1 的验收规则

印刷 59–61 / PDF 75–77。训练过程交给外部提供样本、分类器及扰动。用[方向差商](../ILeanSafeAutonomyCBF/Learning/ParameterSearch.lean#L27)和[坐标检验](../ILeanSafeAutonomyCBF/Learning/ParameterSearch.lean#L52)说明全失败时没有估计、部分失败时相应分量填零。有限轮不变量允许任意估计，因而也适用于已检验的差商。

1. 初值必须有筛选域内的完整成功记录且取得评分。没有合格初值时，返回值保证不可调用。
2. [FGO 提案](../ILeanSafeAutonomyCBF/Learning/ParameterSearch.lean#L61)来自带分类器行的 LP。候选未过筛选或实际求解失败时，允许从当前点重新解去掉分类器行的盒 LP，即书中 GD 分支。
3. 原伪代码在 GD 分支写了重解 SP1，赋值前只列评分比较。若失败时根本不产生可比较的 D，需明确这一约定。若保留失败前缀的数值，[反例 83](Assumptions.md#retry-83)说明直接比较会出错。
4. [原受检版本](../ILeanSafeAutonomyCBF/Learning/ParameterSearch.lean#L76)将两分支的验收统一为域内、实际成功、有真实评分且评分不增。无可用提案时跳过一轮，零估计允许停机，候选未通过验收时保留原记录并停止。预算耗尽返回当前记录。并列最优方向可有不同运行。[P2-02 严格规则](#search-priority)另行要求每轮提供测量，并在估计存在且为零时优先停机。

[跳过与停机](../Tests/Offline.lean#L91)和[缩步正例](../Tests/Counterexamples/ParameterSearch.lean#L338)均已验证。证明范围是有限轮返回记录的有效性和评分不增，未推断全局收敛、唯一最优参数或训练成功率。

**索引**　[LEARN-033](TheoremIndex.md#learn-033) · [LEARN-034](TheoremIndex.md#learn-034) · [LEARN-035](TheoremIndex.md#learn-035) · [LEARN-036](TheoremIndex.md#learn-036) · [LEARN-037](TheoremIndex.md#learn-037)

<a id="replay"></a>

## 回到同一条实际轨迹

[在线到离线接口](../ILeanSafeAutonomyCBF/Learning/Replay.lean#L42)为每个参数指定候选试验、记录段数、目标集和评分方式。观测长度取记录段数与计划步数的较小值。采样模式只读这些段的起点，切换点读新指令。物理模式在非空窗口的最终右端点读取最后一条旧命令。失败前缀可保留观测值，不能借此构造完整执行。对失败前缀的物理真实性需另行核验，如[两段有效前缀](../Tests/Counterexamples/ParameterSearch.lean#L209)。

[返回点定理](../ILeanSafeAutonomyCBF/Learning/Replay.lean#L81)要求同一实验的初始验证记录。目标为全空间时不附加到达要求。再提供正则性和各保持段的逐行损失界即可得到 [闭时域安全](../ILeanSafeAutonomyCBF/Learning/Replay.lean#L91)。[独立下游](../integration/Downstream/IntegralDemo/ParameterSearch.lean#L75)在积分器边界调用上述接口。[反例 87](Assumptions.md#hold-87)给出执行成功但采样间不安全的算例。

**索引**　[LEARN-038](TheoremIndex.md#learn-038) · [LEARN-039](TheoremIndex.md#learn-039) · [LEARN-040](TheoremIndex.md#learn-040) · [LEARN-041](TheoremIndex.md#learn-041)

<a id="score-evidence"></a>

## P3-02 · 一条评分能说明什么

原书 §5.1.2–5.1.3（印刷 55–56 页，PDF 71–72 页）先按式 (5.3) 求解，再在式 (5.5) 对首次激活时的障碍函数取值。项目允许先检查任意记录，便于诊断不完整或错误的回放。下表沿用同一试验 $r$，始终取该试验记录的决策，不从另一个最优解借用取等条件。

设 $t_k$ 为网格时刻，$R_k$ 为[该时刻状态与记录输入的指定行值](../ILeanSafeAutonomyCBF/Learning/ScoreEvidence.lean#L26)。对给定 $d$，采样评分的精确判据为

$$
\exists k<n,\quad R_k=0,\quad (\forall i<k,\ R_i\ne 0),\quad b_j(t_k,x(t_k))=d.
$$

行取等只确定激活时刻。分数读取障碍函数，数值不必为零。$n=0$ 时无评分，终点 $t_n$ 不额外增加决策。连续窗口可能在两次采样之间先取等。

| 要使用的结论 | 所需证据及能取出的信息 |
| --- | --- |
| [LEARN-261](TheoremIndex.md#learn-261) · 指定分数 | 给定试验即可得到上述充要条件。原有存在性判据只需某个行值为零。 |
| [LEARN-262](TheoremIndex.md#learn-262) · 点上求解 | 对每个 $k<n$ 证明记录的控制与松弛为该点全局最优决策。此时有评分等价于其中某个最优决策使指定行取等。尚未检查相邻状态。 |
| [LEARN-263](TheoremIndex.md#learn-263) · 真实执行前缀 | `LegalPrefix` 另含初筛、正确起点、长度界和各保持段的解。若指定行 $j$ 在第 $k$ 拍首次取等，则对每个 $i<k$，该行在第 $i$ 拍可行且未取等，故残差严格为正。[见证](../ILeanSafeAutonomyCBF/Learning/ScoreEvidence.lean#L31)同时给出该步的最优性、半开区间保持及闭区间 ODE。 |
| [LEARN-264](TheoremIndex.md#learn-264) · 完整试验的前缀 | `Solves` 和 $n\leq\mathrm{steps}$ 足以应用前述结论。无须另证终点到达。 |
| [LEARN-265](TheoremIndex.md#learn-265) · 离线接受 | 在采样模式下，`Verified` 等价于参数有效、长度等于计划步数、完整最优回放、通过终端检查且有对应的首次取等的最优保持段见证。 |

这里的执行指符合模型的数学轨迹。`ScoredHold` 记录指定行在更早各拍的严格正性，以及首次取等时的障碍值、最优决策和该段保持与解。其他行在更早各拍仍可取等，此前各段的合法性需由 `LegalPrefix` 另证。以上各级均未自动给出采样间安全。[两步正例](../Tests/ScoreEvidence.lean#L66)的指定行值先为 2 后为 0，第二步得到分数 1。[反例 116](Assumptions.md#score-116)表明即使能安全执行并取得评分，最优回放也可能全部没有评分。[下游对照](../integration/Downstream/IntegralDemo/ScoreEvidence.lean#L56)则保留最优决策与首尾状态，单独改变中间轨迹，仍有评分却不满足合法前缀。

### 式 (5.3) 的固定罚权

原式 $C(\lVert u\rVert)+p_t\delta_r^2$ 中的下标允许依时取值，未要求必须变化。[`Online.weight`](../ILeanSafeAutonomyCBF/Learning/Online.lean#L87) 在一个实例内固定为 $w\ge 0$，对应 $p_t\equiv w$。这与式 (5.4) 中作用于各递推层的 $p_i$ 不同。给定另一非负常数 $w'$，用 [`reweight`](../ILeanSafeAutonomyCBF/Learning/ScoreEvidence.lean#L115) 构造另一个固定实例。

- [LEARN-266](TheoremIndex.md#learn-266) 与 [LEARN-267](TheoremIndex.md#learn-267) 分别保持同一时刻、同一状态下的可行集和同一记录上的采样观测。
- [LEARN-268](TheoremIndex.md#learn-268) 给出同一决策 $z=(u,\delta)$ 的代价差 $J_{w'}(z)-J_w(z)=(w'-w)\delta^2$。
- [LEARN-269](TheoremIndex.md#learn-269) 比较同一点的两个最优决策。把 $J_w(z)\le J_w(z')$ 和 $J_{w'}(z')\le J_{w'}(z)$ 相加得 $(w'-w)(\delta'^2-\delta^2)\le 0$。若 $w'>w$，则 $\delta'^2\le\delta^2$，无须唯一性。

[零权与单位权的对照](../Tests/ScoreEvidence.lean#L107)说明，可行集相同仍可能选出不同控制。把某一时刻的 $p_t$ 代入点问题可以逐点比较，不能据此把整个 `Solves` 回放改成时变罚权，也不能直接比较分叉后的不同状态。见[调用方法](LibraryUsage.md#score-evidence)和[本地验收](Chapter5Remediation.md#p3-02)。

<a id="robot"></a>

## 第 5.1.5 节机器人与证据边界

| 印刷页 / PDF 页 | 对应内容 | 验证范围 |
| --- | --- | --- |
| 61 / 77 | (5.13)–(5.14) | [四维动力学](../Examples/RobotLearning.lean#L40)、[能量积分和终端位置罚](../Examples/RobotLearning.lean#L59)，取书中终端权重 1。 |
| 62 / 78 | (5.15)–(5.18) | [目标左侧的参考匹配](../Examples/RobotLearning.lean#L64)、[圆形障碍距离](../Examples/RobotLearning.lean#L77)、速度及输入界。[直线校准](../Examples/RobotLearning.lean#L88)检验给定解。未从参考匹配断言全局到达。 |
| 62–63 / 78–79 | 实验参数、(5.19) | [书中学习参数](../Examples/RobotLearning.lean#L136)满足实验采样域，第二指数小于 1。[七次多项式核](../Examples/RobotLearning.lean#L145)在数学上光滑。`kernel_smooth` 在 Lean 中证明了固定第二个参数 $z$ 后，$y\mapsto K(y,z)$ 属于 $C^1$。已核实[零点的 Lipschitz 问题](../Examples/RobotLearning.lean#L157)及正下界修正。 |
| 62–63 / 78–79 | 训练场景与换初态 | 沿用原训练初态，另取目标偏移 0 和跟踪函数 $θ^2+(v-2)^2$，证明[一步 0.1 秒的可行最优控制和安全](../Tests/RobotLearning.lean#L44)。同一组参数换初态即可能失效，见[反例 86](Assumptions.md#robot-86)。 |

在机器人算例中，速度界作为轨迹的状态约束核对。输入类型为实数对，Lean 的乘积范数为最大范数。一步结果适用于在零处取最小值的径向代价。(5.14) 的欧氏能量积分单独计算，一步最优不推出积分最优。

<a id="experiment-evidence"></a>

## P3-03 · 实验读数与可证明的结论

下列复核把原书报告的数字、在明确假设下可推导的关系和运行结果分开记录。Lean 检查录入数字之间的关系，原始训练、MATLAB 仿真、求解器计时和现场测量均未重跑。表 5.3 另见[失败次数的条件界](#failure-counts)。

### 注 5.1 与图 5.2　一次求解和整次搜索

| 原书位置（印刷页 / PDF 页） | 原书记载 | 本次复核的范围 |
| --- | --- | --- |
| 注 5.1，61 / 77 | SP1 在 $d=q+1$ 个决策变量下，给出单次 QP 的 $O(d^3)$ 估计。 | 这里 $q$ 是控制维数，多出的一个变量为松弛量。原书估计没有在本库中证明为一般 QP 求解器的运行上界。 |
| 注 5.1，61 / 77 | SP2 给出的 LP 估计为 $O((d+c)^{1.5}dL)$，其中 $d,c$ 分别为变量数和约束数，$L$ 为给定参数。 | 这里的 $d$ 属于方向 LP。固定其余参数时多一条约束的阶数比较，不给出同一运行时间或常数。 |
| 图 5.2，64 / 80 | 展示 FGO 和 GD 在两种参数平面及带目标值的三维图中的一组搜索路径。 | 一组路径不能证明从任意起点收敛到全局最优解。 |

完整搜索还需记录每个候选的回放长度、QP 和 LP 的调用次数、失败位置、回退次数及训练开销。若要从算术复杂度推断实际耗时，还需固定算法、约束规模、精度、硬件和终止条件。当前库可检查给定的决策、回放和停止证据，没有求解器运行时间模型。

<a id="table51"></a>

### 表 5.1　准确率更高时，FGO 优于 GD 的比例是否更高

原书 §5.1.5（印刷 62–63 页，PDF 78–79 页）报告不同训练量 $M$ 下的测试结果，测试集规模为 1000。下表按原列转录，比例沿用小数表示。优于或劣于 GD 指测试点上目标值的比较。GD 的最小距离为 4.6 米，表头另列的样本最小值为 5.0 米。

| $M$ | 分类准确率 | 优于 GD | 劣于 GD | FGO 最小距离（米） |
| ---: | ---: | ---: | ---: | ---: |
| 500 | 0.879 | 0.210 | 0.270 | 4.6 |
| 1000 | 0.927 | 0.248 | 0.190 | 4.6 |
| 1500 | 0.939 | 0.254 | 0.232 | 4.6 |
| 2000 | 0.953 | 0.252 | 0.204 | 4.8 |
| 2500 | 0.960 | 0.244 | 0.218 | 4.6 |
| 3000 | 0.963 | 0.282 | 0.218 | 4.6 |
| 3500 | 0.966 | 0.288 | 0.240 | 4.6 |
| 4000 | 0.970 | 0.266 | 0.240 | 4.6 |

[录入方式](../Tests/Counterexamples/TrainingTable.lean#L25)使用千分位整数和十分之一米。[逐列检查](../Tests/Counterexamples/TrainingTable.lean#L39)核对数值范围与距离例外。[准确率严格上升](../Tests/Counterexamples/TrainingTable.lean#L44)，但[两种指标的最高值](../Tests/Counterexamples/TrainingTable.lean#L50)出现在不同列。[反例 117](Assumptions.md#table-117)给出两个明确的反向比较，并核查半个末位单位误差下的稳定性。未假设各列共用相同测试点或随机种子，不能据此判断因果关系、泛化误差或过拟合。原书对两种算法的耗时及组合改进另有数值描述，未据其建立复杂度或统一改进保证。

<a id="table52"></a>

### 图 5.3 与表 5.2　在线计时和总成本

原书印刷 63–65 页（PDF 79–81 页）。图 5.3(a) 展示训练场景中的左右绕行与平衡点，(b) 展示三种方法在同一图中的路径。下表保留原表各栏的口径。

| 方法 | 在线计算时间（秒） | 表列安全保证 | 表列环境知识要求 | 预训练 |
| --- | ---: | --- | --- | --- |
| CBF | < 0.01 | 有 | 不要求 | 需要 |
| A* | 1.3 | 无 | 需要 | 不需要 |
| RRT | 0.3 | 无 | 需要 | 不需要 |

[在线时间排序](../Tests/ExperimentTiming.lean#L20)保留严格上界，不能把 CBF 时间等同于 0.01 秒。原书提到预训练可能耗时数小时，并区分在线感知和全局地图。表列安全性也只按原实验描述，不能据此断定任意实现是否安全。

若额外假定三者可比较、每次成本固定、CBF 的一次性开销为 $P$、对照方法无一次性开销，则 $n$ 次运行中 CBF 总成本严格较低的[充要条件](../Tests/ExperimentTiming.lean#L26)为 $P<n(t_{\rm alt}-t_{\rm CBF})$。[对任意正整数 $n$](../Tests/ExperimentTiming.lean#L32)，固定同一组在线时间，在不同非负开销下，CBF 总成本可以低于 RRT，也可以高于 A*。该模型没有估计原实验的实际训练时间，不能直接推广到动态重规划场景。

## 第 5.2.1–5.2.3 节 · 学习可行性约束

稳定基线为 [v0.4.0](Release.md#v0-4-0)，开发基线为 [a5aa4f5](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/a5aa4f5f1909edd69419d77811f80a1479faad60)。范围为印刷第 65–68 页（PDF 第 81–84 页），止于定理 5.1 及证明后的精度讨论。LEARN-042–069 覆盖这一部分。增广优化问题和反馈训练另见[式 (5.22)](#augmented)。

**结论**　对所有可行初态的前向不变性，需要说明这些初态如何进入保持性证明。只检查分类分数非负在二阶时可能失效，即使分类完全准确、控制器全局 Lipschitz 且每个初态都有全局解。[反例 90](Assumptions.md#ocp-90)把真实有限时域 OCP 的可行性与准确分类逐点对齐，并证明一次完整执行结束时仍可能无法重启。

<a id="state-labels"></a>

### 定义 5.1、状态采样和标签

| 原书位置（印刷 / PDF） | 形式化解释与检验 |
| --- | --- |
| §5.2.1、定义 5.1、图 5.4（65–66 / 81–82） | [不安全集](../ILeanSafeAutonomyCBF/Learning/StateLabels.lean#L66)由原输出严格为负定义。固定动力学、代价、参数、采样时钟和正的决策数，逐一[隔离障碍](../ILeanSafeAutonomyCBF/Learning/StateLabels.lean#L69)。在非空的 OCP 可行初态比较域上，成功路径的存在性恒定即[规则](../ILeanSafeAutonomyCBF/Learning/StateLabels.lean#L108)，真值不同的两个起点见证[非规则](../ILeanSafeAutonomyCBF/Learning/StateLabels.lean#L113)。图中形状是动机，形状本身不能完成证明。 |
| §5.2.2（66–67 / 82–83） | 每个时域分别定义可行状态集。比较域由调用者指定并另证属于原 OCP 可行域，例如[时域为 1/2 的见证](../Tests/Counterexamples/StateLabels.lean#L70)。规则性允许常假。推广正结论要有至少一个成功起点。 |
| §5.2.3、注记 5.2（67–68 / 83–84） | [采样深度](../ILeanSafeAutonomyCBF/Learning/StateLabels.lean#L119)对规则障碍取一次，对非规则障碍取大于一次的有限窗口。判断规则性时的比较时域先固定，避免循环定义。一次判定能否替代整个窗口，需另验[单步可靠性](#regular-depth)。[相对坐标](../ILeanSafeAutonomyCBF/Learning/StateLabels.lean#L23)保留其他状态分量。同特征须有同一标签才能被任意确定性函数精确表示。 |

[回放前缀](../ILeanSafeAutonomyCBF/Learning/StateLabels.lean#L88)要求此前每次决策最优且实际保持段满足 ODE。[正标签](../ILeanSafeAutonomyCBF/Learning/StateLabels.lean#L132)检查 $n>0$ 次 QP 和连接它们的 $n-1$ 个状态转移，末次只检查可行性。[负标签](../ILeanSafeAutonomyCBF/Learning/StateLabels.lean#L146)须有实际到达的无解决策。缺轨迹、求解器报错或最优值未取到均不能自行标负。给定记录上的两种标签互斥。`HasQPPath` 则量化存在某种选解成功，单条失败记录不能排除其他选解。

[正例与边界测试](../Tests/StateLabels.lean)检查单步、前缀、空域、空窗口和丢失特征。[反例 89](Assumptions.md#labels-89)还给出 OCP 可行、单步可行、两步不可行的同一初态。

**索引**　[LEARN-042](TheoremIndex.md#learn-042) · [LEARN-043](TheoremIndex.md#learn-043) · [LEARN-044](TheoremIndex.md#learn-044) · [LEARN-045](TheoremIndex.md#learn-045) · [LEARN-046](TheoremIndex.md#learn-046) · [LEARN-047](TheoremIndex.md#learn-047) · [LEARN-048](TheoremIndex.md#learn-048) · [LEARN-049](TheoremIndex.md#learn-049) · [LEARN-050](TheoremIndex.md#learn-050) · [LEARN-051](TheoremIndex.md#learn-051) · [LEARN-052](TheoremIndex.md#learn-052) · [LEARN-053](TheoremIndex.md#learn-053)

<a id="def52"></a>

### 定义 5.2 · 可行性前向不变

印刷 68 / PDF 84。固定闭环向量场 $F$ 与真实可行初态集 $D$。[定义 5.2](../ILeanSafeAutonomyCBF/Feasibility/Forward.lean#L25)量化所有从零时刻出发的全局解。对每条解，若 $x(0)\in D$，则每个 $t\ge0$ 都有 $x(t)\in D$。若还要保证任一初态都有这样的解，另给[前向完备性](../ILeanSafeAutonomyCBF/Feasibility/Forward.lean#L39)。

本库用 [OCP.feasibleStarts](../ILeanSafeAutonomyCBF/Feasibility/Forward.lean#L47)固定模型、约束和时长 $T$，只把初态换成当前状态。每次重启均要有覆盖新时域的可行控制和轨迹，可以使用不同见证。若把原终止时刻固定并只问剩余区间，已知可行轨迹的尾段属于另一问题。[量词对照](../Tests/CertifiedRegion.lean#L34)核验了这一固定时长解释。

**索引**　[LEARN-054](TheoremIndex.md#learn-054) · [LEARN-055](TheoremIndex.md#learn-055) · [LEARN-056](TheoremIndex.md#learn-056)

<a id="score52"></a>

### 式 (5.20) · 区分单项分类与联合可行域

印刷 68 / PDF 84。每个约束实例 $j$ 可将同类型分类器与自己的相对坐标映射复合，得到[物理状态上的实值分数](../ILeanSafeAutonomyCBF/Learning/CertifiedRegion.lean#L27)。令 $A=\bigcap_j\{x:H_j(z_j(x))\ge0\}$。分类边界计入接受域。设 $D$ 为正在研究的联合可行域。

- [有限样本一致](../ILeanSafeAutonomyCBF/Learning/StateLabels.lean#L35)只量化样本。即便恰好全对，也可能在样本之间误收。
- [无假阳性](../ILeanSafeAutonomyCBF/Learning/CertifiedRegion.lean#L40)要求 $A\subseteq D$。[全域精确](../ILeanSafeAutonomyCBF/Learning/CertifiedRegion.lean#L43)再要求 $D\subseteq A$。
- 若每个分数精确判定各自的孤立标签，则 $A$ 是各孤立可行域的交集。要推出联合可靠仍需[证明交集包含于目标域](../ILeanSafeAutonomyCBF/Learning/CertifiedRegion.lean#L61)。[反例 91](Assumptions.md#joint-91)说明单项见证可以互相矛盾。即便只有一个障碍，从有限步 QP 转到原 OCP 也需要独立依据。

**索引**　[LEARN-057](TheoremIndex.md#learn-057) · [LEARN-058](TheoremIndex.md#learn-058) · [LEARN-059](TheoremIndex.md#learn-059)

<a id="row52"></a>

### 式 (5.21) · 学习约束的输入集

印刷 68 / PDF 84。对每个复合输出 $h_j(x)=H_j(z_j(x))$，按其自身正相对阶 $m_j$ 和增益递推 $\psi_{j,0}=h_j$，$\psi_{j,i+1}=L_f\psi_{j,i}+\alpha_{j,i}(\psi_{j,i})$，增益从零编号。在真实物理状态上求导。若障碍运动，须把其状态与动力学纳入系统再检验自治条件。

[书式输入集](../ILeanSafeAutonomyCBF/Learning/CertifiedRegion.lean#L81)用自治 Lie 展开保留增益导数和。先化为第 3 章的自治书式，再由[正则性证书](../ILeanSafeAutonomyCBF/Learning/CertifiedRegion.lean#L111)中的相对阶、低阶输入消去、末行系数、各增益项可微性和符号条件得到递推版本

$$
K_j(x)=\{u\in U:\psi_{j,m_j}(x)+L_g\psi_{j,m_j-1}(x)u\ge0\}.
$$

[共同输入](../ILeanSafeAutonomyCBF/Learning/CertifiedRegion.lean#L85)要求同一实际控制满足所有这些约束。即使指标族为空也保留输入域。[完整初值域](../ILeanSafeAutonomyCBF/Learning/CertifiedRegion.lean#L75)为 $B=\bigcap_j\bigcap_{0\le i<m_j}\{\psi_{j,i}\ge0\}$，明确排除零阶。`StateClassifier.Regular` 是微分条件，`Online.IsRegularObstacle` 是定义 5.1 的初态无关性，二者含义不同。

**索引**　[LEARN-060](TheoremIndex.md#learn-060) · [LEARN-061](TheoremIndex.md#learn-061) · [LEARN-062](TheoremIndex.md#learn-062) · [LEARN-063](TheoremIndex.md#learn-063)

<a id="theorem51"></a>

### 定理 5.1 · 已证明的条件版本与原文缺口

印刷 68 / PDF 84。原书从初始分数非负援引定理 3.2。高阶情形还要把初态放入递推交集 $B$。[反例 88](Assumptions.md#initial-88)检验这一推理及点态 QP，[反例 90](Assumptions.md#ocp-90)进一步检验原 OCP 的重新可行性。两例的原安全输出为一阶，学习输出为二阶，按式 (5.21) 中学习输出自身的相对阶计算。

| 可以推出的结论 | 需要的证据 |
| --- | --- |
| [闭区间上保持全部层](../ILeanSafeAutonomyCBF/Learning/CertifiedRegion.lean#L136) | 指定区间解从 $B$ 出发，同一控制在区间内逐时满足式 (5.21)。逐项使用递推输入集等式与第 3 章区间定理。仅在采样点检查不能调用。 |
| [给定解全程可行](../ILeanSafeAutonomyCBF/Learning/CertifiedRegion.lean#L159) | 从 $B$ 出发，逐时共同控制及 $B\subseteq A\subseteq D$。不要求零假阴性。此时也可直接[取得 OCP 重启见证](../ILeanSafeAutonomyCBF/Learning/CertifiedRegion.lean#L219)。 |
| [所有可行初态都保持可行](../ILeanSafeAutonomyCBF/Learning/CertifiedRegion.lean#L197) | $A=D$，每个可行起点满足其余各层初值，每条相应解上共同控制始终合格。也可直接验证 $D=B$，或对同一闭环用多个不变子集覆盖 $D$。 |
| [一阶情形](../ILeanSafeAutonomyCBF/Learning/CertifiedRegion.lean#L207) | 各阶为 1 时 $A=B$，全域精确及逐时选控即可恢复初始分数判据。仍需正则性证书。 |
| [从指定起点得到一条实际可重启的轨迹](#global-restarts) | 在全称不变性外补上可行域内有解。也可从核心内、逐段满足学习行的等长解段构造一条全局解。 |
| [精确分数的存在性](#continuous-labels) | 在恒等特征下，全域连续精确分数存在当且仅当目标闭。若只在给定域上比较，使用相对闭性。 |
| [从一个可行状态取得多行物理计划](#joint-restarts) | 每次从当前状态重新规划原时长。一次计划中所有行共用同一轨迹和输入。 |

证明对已有解使用链式法则，无须对控制器求导。Lipschitz 控制器如满足其余条件也在适用范围内。控制器的存在、每个起点的全局延拓和最优性都不能从集合包含关系推出。完整初值是此证法的充分条件，两项二阶反例还分别证明了模型内的必要性，未主张任意系统都必需这些条件。

[下游一阶 OCP](../integration/Downstream/IntegralDemo/CertifiedRegion.lean#L65)用零输入给出重启见证，实际控制取 1。[二阶下游](../integration/Downstream/IntegralDemo/CertifiedRegion.lean#L94)对一条非恒定解验证两层同时保持。[调用指南](LibraryUsage.md#certified-region)给出选择定理的顺序。

**索引**　[LEARN-064](TheoremIndex.md#learn-064) · [LEARN-065](TheoremIndex.md#learn-065) · [LEARN-066](TheoremIndex.md#learn-066) · [LEARN-067](TheoremIndex.md#learn-067) · [LEARN-068](TheoremIndex.md#learn-068) · [LEARN-069](TheoremIndex.md#learn-069)

### 本地验收记录

在开发基线 `a5aa4f5` 上，本阶段新增 28 条公开结果和反例 88–91。按[入库标准](TheoremAdmission.md#verify)执行 `lake build`、`lake test` 和逐模块内核重放。通过公理审计的 374 个模块含主库及总入口 125 个、示例 63 个、测试 186 个。共检查 8,326 个声明（含自动生成项）。648 条公开定理与引理均可从总入口调用，编号历史与类型指纹核对通过。

独立下游按本地路径依赖构建并重放 18 个模块。路线、源码定位、双向索引、模块依赖和六项文档检查程序测试均通过。本记录限于本地验收。

## 式 (5.22) 与第 5.2.4–5.2.5 节 · 增广 QP、反馈训练与泛化

稳定基线 [v0.4.0](Release.md#v0-4-0)，开发基线 [ca675b1](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/ca675b1f8b0cead806ed687bebeba524fbbd2aeb)。本阶段核对印刷第 69–70 页（PDF 第 85–86 页），包括图 5.5 和注 5.3，止于第 5.2.5 节。该段没有新增的编号定理。以下结果均为项目对原文的形式化、反例或补充条件。

**核心结论**　精确识别一个可行域并不保证加入学习约束后仍有解。相同分类也可能给出不同控制要求。先检查共同输入，再区分一次实际执行、一个训练批次和目标域上所有起点的保证。

<a id="augmented"></a>

### 式 (5.22) · 增广问题是否可行

| 对照项 | 形式化与核查 |
| --- | --- |
| 采样点与变量 | 和式 (5.3) 共用 `Online`。周期网格取 $t_k=k\Delta t$，决策下标严格小于步数。每个采样点只有一个输入 $u$ 和一个松弛 $\delta_r$。 |
| 目标与输入 | [构造](../ILeanSafeAutonomyCBF/Learning/AugmentedQP.lean#L55)保留 $\mathcal C(\lVert u\rVert)+p_t\delta_r^2$、原输入域和原 CLF 行。有限维、有限障碍与盒约束、二次努力项时才调用二次规划定理。一般代价下仍能讨论可行性。 |
| 原障碍行 | 按式 (5.3) 使用 HOCBF 递推。对于自治输出，在链正则且时间非负时，[逐式等价](../ILeanSafeAutonomyCBF/Learning/AugmentedQP.lean#L87)给出印刷的 Lie 展开。 |
| 学习行 | [学习仿射行](../ILeanSafeAutonomyCBF/Learning/AugmentedQP.lean#L25)直接表示式 (5.21)。将它解释为真实高阶导数时另用 `StateClassifier.Regular`，核验相对阶、可微性和递推展开。 |
| 编号与阶数 | 式中 $S$ 逐个枚举约束实例，$S_t$ 标识类型。[按类型复用](../ILeanSafeAutonomyCBF/Learning/AugmentedQP.lean#L48)在各实例的相对特征上计算同一个函数，求导作用于复合函数。两组行均印作 $m$，库允许原输出和学习输出各取实际阶数，并覆盖两者相等的读法。 |
| 软约束 | 只有 CLF 行可用无上界松弛。给定通过硬行的输入，可取 CLF 残差为松弛证明非空。求最小值时需另行优化松弛。 |

令 $U_b(t,x)$ 为全部原硬行在允许输入中的交集，$U_H(x)$ 为共同学习输入集。[消去自由松弛](../ILeanSafeAutonomyCBF/Learning/AugmentedQP.lean#L109)得到

$$
(5.22)\ \text{可行}\quad\Longleftrightarrow\quad
U_b(t,x)\cap U_H(x)\ne\varnothing .
$$

两边各有元素还不够。对同一点，增广可行对集合包含于原集合。同一决策的目标值不变，若两边均有最优解，则 $J^*_{5.3}\le J^*_{5.22}$，等号成立当且仅当至少一个原最优解通过学习行。此处没有对不同闭环轨迹的累积代价排序。

**反例与修正。** [反例 92](Assumptions.md#augmented-92)给出混合阶数与同阶两套证据。前者的原单步可行域为 $q\ge0$，学习核心域为 $q\ge e^v$，增广可行域为 $q\ge\kappa e^v$。在 $(3/2,0)$ 前两项严格合格而第三项失败。后者两组输出均为一阶，失去整条开带。两例都使用真正的控制仿射动力学和原 OCP。

**递归可行。** [一般单步定理](../ILeanSafeAutonomyCBF/Learning/AugmentedQP.lean#L165)假定实际保持解、初值属于学习核心域、学习链正则、整段保持输入通过全部学习行，且在下一采样时刻核心域内各点存在共同输入。先用定理 5.1 的核心域保持结论，再为终点选择下一控制。需要重复核验这些条件和解的存在性才能迭代。反例 92a 的核心域过大，改在较小的精确阈值域内用[显式解与唯一性](../Tests/Counterexamples/AugmentedQP.lean#L232)直接证明递归可行、采样间安全和原 OCP 持续可重启。一般增广问题的有限步延拓见 [P1-04](#augmented-hold)。

[LEARN-070](TheoremIndex.md#learn-070) · [LEARN-071](TheoremIndex.md#learn-071) · [LEARN-072](TheoremIndex.md#learn-072) · [LEARN-073](TheoremIndex.md#learn-073) · [LEARN-074](TheoremIndex.md#learn-074) · [LEARN-075](TheoremIndex.md#learn-075) · [LEARN-076](TheoremIndex.md#learn-076) · [LEARN-077](TheoremIndex.md#learn-077) · [LEARN-078](TheoremIndex.md#learn-078) · [LEARN-079](TheoremIndex.md#learn-079) · [LEARN-080](TheoremIndex.md#learn-080) · [LEARN-081](TheoremIndex.md#learn-081)

<a id="training"></a>

### 第 5.2.4 节 · 图 5.5 的筛选、训练和停止

[反馈训练协议](../ILeanSafeAutonomyCBF/Learning/FeedbackTraining.lean#L130)以编号保留重复抽样。`pool` 记录原始抽样，`rows` 记录保留编号。`Recorded` 同时要求不漏记通过初筛的样本，每个保留项也必须能追溯到通过初筛的原始抽样与实际标签。

1. 每轮检查初始安全。首轮无曲面，用式 (5.3)。后续轮再检查当前式 (5.20) 非负，零分保留，通过后用式 (5.22)。被丢弃的点不记为负类。图中只检查分数，若要引用高阶保持定理还应检查全部初始层。
2. 在有效批次上先检验停止，再决定是否划分训练集与测试集。两个集合均非空、编号互斥且来自保留集。学习器只接收训练记录。抽样无偏性作为外部要求单列，编号互斥无法排除相同特征重复或跨轮泄漏。
3. 未停止时，用本轮学习输出替换原模型。`Run` 从无模型起步并记录首次达标的轮次，终止轮无需再训练。抽样机制和学习器由使用者提供，未指定 SVM、神经网络优化算法或概率分布。

原书印刷第 70 页将不可行率定义为失败样本数除以 QP 求解总次数。在保留集 $I$ 中，$q_i$ 是实际求解次数，包含首次失败的那次。准确率另在固定非空评估集 $T$ 上按预测正确的样本数计算。

$$
r=\frac{\#\{i\in I:\ell_i=-1\}}{\sum_{i\in I}q_i},
\qquad
A_T=\frac{\#\{i\in T:\widehat\ell_i=\ell_i\}}{\#T}.
$$

分母为零时不定义比率。图 5.5 的停止条件是 $r<\varepsilon$，相等时继续。[计数测试](../Tests/FeedbackTraining.lean#L47)中两条保留样本共三次求解，一条失败，故 $1/3<2/5<1/2$，误用样本数作分母会改变决策。若 $0<\varepsilon\sum q_i\le1$，达标等价于本批零失败。多步回放的两种分母、精确换算和模型存在条件见[整改 P1-03](#stopping-rate)。从空模型到首停的完整构造见[整改 P2-07](#feedback-rounds)。

[反例 93](Assumptions.md#accuracy-93)否定仅凭训练拟合推出固定测试准确率逐轮改善和预测不可行域逐轮缩小。[反例 94](Assumptions.md#stopping-94)分别展示初筛造成零失败和永不停止。它们使用抽象标签，检验流程的逻辑后果。若每一未停轮的正失败数严格下降，则首停所需替换次数不超过首轮失败数。这个充分条件不随模型更新自动成立。

[LEARN-082](TheoremIndex.md#learn-082) · [LEARN-083](TheoremIndex.md#learn-083) · [LEARN-084](TheoremIndex.md#learn-084) · [LEARN-085](TheoremIndex.md#learn-085) · [LEARN-086](TheoremIndex.md#learn-086) · [LEARN-087](TheoremIndex.md#learn-087) · [LEARN-088](TheoremIndex.md#learn-088) · [LEARN-089](TheoremIndex.md#learn-089) · [LEARN-090](TheoremIndex.md#learn-090) · [LEARN-091](TheoremIndex.md#learn-091)

<a id="feedback-replay"></a>

### 从图 5.5 的抽象标签到实际 QP

[具体协议](../ILeanSafeAutonomyCBF/Learning/FeedbackReplay.lean#L43)对单个障碍训练，可从 `O.isolated j` 构造。深度 1 严格按图在初态求解一次。深度大于 1 时采用前一节非规则障碍的多步解释。每个中间决策必须是当时问题的最优解，每段有实际常输入解，下一次求解使用该段终点。正标签要求全部决策可行，负标签必须在已执行前缀后遇到真实不可行的点。最小值未取到、缺少轨迹或求解器超时都不足以判为负类。

无模型时，忘掉调用次数就恢复原 `QPLabel`。有模型时，正标签可以推出这条轨迹各采样点的原问题可行。原问题重新寻优可能走另一条轨迹。[任意正深度与提前失败](../Tests/AugmentedQP.lean#L70)分别在反例 92a 的两个起点验证。[同阶替换测试](../Tests/AugmentedQP.lean#L46)显示整个分数接受域不变，真实的增广标签仍能反转。保持旧的共同学习输入集是保证增广可行对不丢失的一种充分条件。

[LEARN-092](TheoremIndex.md#learn-092) · [LEARN-093](TheoremIndex.md#learn-093) · [LEARN-094](TheoremIndex.md#learn-094) · [LEARN-095](TheoremIndex.md#learn-095) · [LEARN-096](TheoremIndex.md#learn-096)

<a id="generalization"></a>

### 第 5.2.5 节 · 未采样区域与参数对称性

[反例 95](Assumptions.md#distant-95)说明任意有限训练集上的完美拟合加全局 Lipschitz 界仍可能拒绝距墙足够远的所有 $p>R$ 的可行状态。原文对远处可行性的判断依赖具体模型。若要给出可验证的充分条件，可用有限个闭球覆盖指定目标域。

- **保证接受。** 每个半径 $\rho$ 的球上分数满足 Lipschitz 界 $L$，中心 $s$ 满足 $H(s)\ge L\rho$，则覆盖域内分数均非负。
- **保证接受点单步可行。** 每个球要么满足 $H(s)+L\rho<0$，要么存在同一个允许输入，使每条物理硬行在中心的裕量都不小于该行的 Lipschitz 界乘半径。于是被接受者的式 (5.3) 有解。[两球测试](../Tests/Generalization.lean#L30)同时检验严格拒绝与真实物理见证。这不保证式 (5.22) 或多步可行。
- **参数与函数。** [同步置换隐层单元及对应输出权重](../Tests/Generalization.lean#L125)可以得到不同参数和完全相同的分数函数。参数对称本身不能证明最优分类边界不同。反例 95 则给出可以在样本外改变判定的另一种延拓。

[LEARN-097](TheoremIndex.md#learn-097) · [LEARN-098](TheoremIndex.md#learn-098) · [LEARN-099](TheoremIndex.md#learn-099) · [LEARN-100](TheoremIndex.md#learn-100)

<a id="translation"></a>

### 同类障碍的平移复用与注 5.3

相对坐标不变可以保持分数。要迁移物理标签，另查[物理对称性](../ILeanSafeAutonomyCBF/Learning/Generalization.lean#L104)。给定平移 $d$，要求时钟一致、平移后向量场一致且每个对应点的整个式 (5.3) 问题相同，包含 CLF 和代价。在状态轨迹上加 $d$、保留控制和松弛，逐段导数与最优前缀对应。逆平移给出双向标签和成功路径存在性的等价。完整 SP1 重放还要核对步数、起点和目标初值层。

[反例 96](Assumptions.md#transfer-96)同步平移障碍和初始绝对位置，保持相对特征及动力学参考点不变，得到相反的真实标签。[正例](../Tests/Generalization.lean#L52)同步平移动力学中的参考位置，连同[完整执行](../Tests/Generalization.lean#L120)一起迁移。这是充分条件。仅迁移单步标签时未必需要完整点问题相等。新增其他障碍或学习行时，必须再次核对共同输入与相应模型。增广判据和具体回放见 [P2-08](#translated-replay)。

**注 5.3 的界限。** 参数搜索固定增益后仍要检查具体初值和执行。采样学习可以改变判定深度，代价是新硬行可能排除原有最优解，甚至排除全部控制。这里用[反例 92 的严格代价上升](../Tests/Counterexamples/AugmentedQP.lean#L208)量化这种保守性。未把注中的经验判断提升为普遍性能排序，也未实现神经网络训练或可微求解器。

[LEARN-101](TheoremIndex.md#learn-101) · [LEARN-102](TheoremIndex.md#learn-102) · [LEARN-103](TheoremIndex.md#learn-103) · [LEARN-104](TheoremIndex.md#learn-104) · [LEARN-105](TheoremIndex.md#learn-105)

### 本阶段验收

相对 `ca675b1`，本阶段增加四个主库模块、七个测试模块和一个独立下游模块。新增 LEARN-070–105 及反例 92–96。主库和总入口 129 个模块、示例 63 个、测试 193 个，共 385 个模块、8,674 个声明（含生成项）通过公理审计。684 条公开定理与引理通过索引、总入口与历史指纹核查。

`lake build`、`lake build Checks` 和 `lake test` 通过。核对开发提交、稳定标签和只追加的索引历史。[独立下游](../integration/Downstream/IntegralDemo/AugmentedQP.lean)通过本地路径依赖构建。`leanchecker` 重放主工程 385 个模块和下游 19 个模块，逐一核对源码路径，无遗漏或陈旧模块。路线、双向索引与模块图纳入本地文档验收。

该批次完成本地验证时，项目版本配置仍为 `0.4.0`。新增接口已随 [`v0.5.0`](Release.md#v0-5-0) 发布。

<a id="composite"></a>

## 第 5.2.6 节 · 双圆盘机器人控制

以 [v0.4.0](Release.md#v0-4-0) 为稳定基线，以 [a055996](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/a05599693117dc3c9390362e512c87a08ff35d30) 为开发基线。原书印刷第 71–72 页（PDF 第 87–88 页），参数回查第 5.1.5 节印刷第 61–63 页（PDF 第 77–79 页）。本节没有新增编号定理。下文的充要条件、反例与补充假设由项目提出。另见[对称起点的首次联合冲突](#opposed-rows)。

**先看区别。** 在相同的四维动力学、双圆盘、增益和代价下，仅改变初始横坐标和速度，可得到四种不同的执行结果。下表固定 $y=28$、$\theta=0$。一次判定从 $t=0$ 开始计数。

| 初态 $(x,v)$ | 原始 QP 判定 | 真实保持段与物理结论 |
| --- | --- | --- |
| $(1,1.5)$ | 60 次均成功 | [匀速巡航](../Tests/Counterexamples/RobotHorizon.lean#L223)至 $x=10$。六秒安全，尚未到达目标。 |
| $(12.5,1.5)$ | 第 2 次无解 | 首段与[六秒物理可行轨迹](../Examples/RobotDiskOCP.lean#L182)完全相同。第 2 次的最大硬行残差为 $-19/400$。 |
| $(3.9,1.5)$ | 正深度 $n$ 可行当且仅当 $n\le60$ | [60 段连续安全](../Tests/Counterexamples/RobotDeadline.lean#L115)，第 61 次无解。 |
| $(15,0)$ | 任意正深度均成功 | [全部最优执行静止](../Tests/Counterexamples/RobotStationary.lean#L42)，有另一条物理安全路线到达目标。 |

### 几何、约束与比较域

1. **重新核算重叠。** 圆心 $c_1=(22,28)$、$c_2=(31,19)$ 的距离为 $\sqrt{162}$ 米，[严格介于 12 与 14 之间](../Examples/RobotDiskGeometry.lean#L26)。沿用第 5.1.5 节的半径参数，半径 6 的两个[实体闭圆盘不相交](../Examples/RobotDiskGeometry.lean#L35)，半径 7 的两个[开禁入区相交](../Examples/RobotDiskGeometry.lean#L43)。中点到每个圆心的距离平方为 $40.5$，介于 $36$ 与 $49$ 之间。原文所说的重叠可以按安全距离理解。若专指实体，则与这组继承参数不符。边界距离 7 允许取等。安全位置是两禁入区并集的补集，使用[两条独立的距离约束](../Examples/RobotDiskGeometry.lean#L56)，避免对两距离的最小值在交界处求导。
2. **对齐动力学与输入代价。** [式 (5.13)](../Examples/RobotDisks.lean#L46)使用 $(x,y,\theta,v)$ 和 $(\omega,a)$，导数为 $(v\cos\theta,v\sin\theta,\omega,a)$。[输入界](../Examples/RobotDisks.lean#L49)是 $|\omega|\le0.2$、$|a|\le0.5$。速度 $0\le v\le2$ 在真实轨迹上另验，未额外加入两条速度 CBF 行。[输入平方范数](../Examples/RobotDisks.lean#L56)采用欧氏范数，使最优转向的唯一性可以由 $\omega^2+a^2+\delta^2$ 推出。若沿用实数对的最大范数，固定加速度可能掩盖转向代价。保持周期为 $0.1$ 秒，$p_0=1$、$\epsilon=10$。
3. **单列模型选择。** 原文采用线性 K 类函数和 SVM。这里两层增益均选恒等函数，目标点自选 $(45,28)$，参考速度取 $1.5$，用 $V=\theta^2+(v-1.5)^2$ 研究朝向目标的水平接近线。[跟踪行](../Examples/RobotDisks.lean#L108)在该线上恰为 $2(v-1.5)a+10(v-1.5)^2\le\delta$。离轴绕行单独检查物理条件。没有把固定参考航向推广到任意位置的式 (5.15)。本案例在评估时使用给定圆心，没有建模在线感知或圆心估计误差。
4. **计算两盘二阶行。** 对每个圆心记相对位置 $(X,Y)$、半径 $\rho$、$b=\rho-7$，令 $N=(X\cos\theta+Y\sin\theta)/\rho$、$K=(Y\cos\theta-X\sin\theta)/\rho$。在 $\rho\ne0$ 上，[一阶初值](../Examples/RobotDiskRows.lean#L61)为 $vN+b$，末级行由[实际导数展开](../Examples/RobotDiskRows.lean#L85)为

$$
R=\frac{v^2(1-N^2)}{\rho}+vK\omega+Na+2vN+b.
$$

   [反例 98](Assumptions.md#tangent-98)中，静止且朝向与圆相切时输入行消失。全域二阶相对阶需要排除每个圆盘对应的退化点。直接沿给定解检查硬行和距离仍有意义。
5. **确定非规则性的量词。** [物理比较域](../Examples/RobotDisks.lean#L74)按六秒输入界、速度界、两个距离约束和真实动力学解定义。式 (5.14) 的终端距离进入代价，未强制六秒内到达。把两条行始终作为一个障碍共同检查，固定参数、时钟和判定深度，要求域内每个起点物理可行，并有一个起点存在完整正回放，另一个起点没有任何正回放。由[两个起点与全物理域上的证据](../Tests/RobotComposite.lean#L28)得复合障碍非规则。[只保留近端圆盘](../Tests/RobotComposite.lean#L44)还满足原定义 5.1 的单障碍判据。几何重叠本身无法推出这种性质。

**主库结果**　[LEARN-106](TheoremIndex.md#learn-106) · [LEARN-107](TheoremIndex.md#learn-107)

<a id="sixty"></a>

### 60 次求解、60 个保持段与第 61 次求解

6. **明确时域。** 取 $H_t=60$。[正标签](../ILeanSafeAutonomyCBF/Learning/StateLabels.lean#L96)检验 $t_0,\ldots,t_{59}$ 的 60 次判定，前 59 次必须实际选择最优解并按常输入演化，末次只要求可行。最后一次判定时刻为 $5.9$ 秒。[完整窗口](../ILeanSafeAutonomyCBF/Learning/Horizon.lean#L34)还要求该次也选到最优解，并有最后一段解延至 $t_{60}=6$ 秒。只有加上第 61 次检查，才会核对该终点能否再次求解。正标签不自带初筛、约束沿段成立或目标进展。
7. **检验失败前缀和延长窗口。** [反例 97](Assumptions.md#horizon-97)使用 $z=(12.5,28,0,1.5)$，唯一最优首控是 $(0,-0.5)$。最大制动保持到 $0.1$ 秒后，近端硬行连最优的允许输入也无法满足。对照的物理制动在 $3.5$ 秒停车，最小净空 $11/48$ 米。[加强版](../Tests/Counterexamples/RobotDeadline.lean#L138)更换初态为 $(3.9,28,0,1.5)$。前 55 个零输入保持段和后 5 个制动段按[分段最优性](../Examples/RobotDiskPolicy.lean)、[精确解](../Examples/RobotDiskHold.lean)和[闭段拼接](../Examples/RobotDiskPrefix.lean)逐一验证。第 61 次最大余量为 $-0.02519894246828125$。要得到持续的递归可行性，还需证明全部执行后继仍在相应的可行域内，并给出下一段最优解和轨迹的存在性。

**主库结果**　[LEARN-108](TheoremIndex.md#learn-108) · [LEARN-109](TheoremIndex.md#learn-109) · [LEARN-111](TheoremIndex.md#learn-111)

<a id="trap"></a>

### 局部陷阱、安全绕行与目标进展

8. **把局部陷阱表述为可检验的命题。** [反例 100](Assumptions.md#stationary-100)中，起点在近端圆盘的安全边界，零速度、航向正对圆心。任一时刻唯一最优决策均为 $(0,0,22.5)$。向量场为零，逐段利用常输入解唯一性，所有最优保持轨迹在每个实数时刻都停在原地。这里证明了一个静止点，没有主张其邻域内所有轨迹都会被吸引。
9. **独立构造可达见证。** [分段物理路线](../Examples/RobotDiskDetour.lean#L124)包含原地转向和三段直线上的加速、匀速、制动。经 $y=40$ 绕行，耗时 $39+15\pi/2$ 秒。起始转向在原 QP 中可行，但多付 $1/25$。[对照窗口](../Tests/Counterexamples/RobotStationary.lean#L64)至少覆盖相同时间。若完整最优窗口存在，终端预算非负，命中前每步预算至少下降 $\delta>0$ 且初始预算除以 $\delta$ 小于步数，则必有一次采样命中。匀速正例以 $x\ge9$ 为子目标，[在采样编号 54（5.4 秒）首次命中](../Tests/RobotComposite.lean#L133)。目标 $x=45$ 未在这六秒内到达。

**主库结果**　[LEARN-113](TheoremIndex.md#learn-113) · [LEARN-114](TheoremIndex.md#learn-114) · [LEARN-115](TheoremIndex.md#learn-115) · [LEARN-116](TheoremIndex.md#learn-116)

<a id="learned-robot"></a>

### 学习约束的保守性

10. **在同一状态比较两个问题。** 选取[构造分数](../Examples/RobotDiskLearning.lean#L23) $H_k=1.5-v-k(x-1)$，两盘索引共享同一约束，重复要求等价于[单条学习行](../Examples/RobotDiskLearning.lean#L52) $-a-kv\cos\theta+H_k\ge0$。该输出[处处相对阶为 1](../Examples/RobotDiskLearning.lean#L38)。在 $(1,28,0,1.5)$ 处，$H_k=0$。固定 $k\ge0$ 后，首步增广 QP 可行当且仅当 $k\le1/3$，可行时[最优决策](../Examples/RobotDiskLearning.lean#L99)可以取 $(0,-1.5k,0)$，代价为 $(1.5k)^2$。[反例 101](Assumptions.md#conservative-101)展示拟合正确而代价严格增加、甚至无解的两种情形。[P2-10](#braking-loss)补齐 $k=1/4$ 的完整六秒比较。
11. **再比较整条执行。** 对固定的原最优窗口，保持这一条轨迹及其决策为增广最优解，等价于每个实际选择的输入都通过学习行。[原巡航完整保留当且仅当 $k=0$](../Tests/Counterexamples/RobotLearning.lean#L64)（限 $k\ge0$）。对停车点，若学习行保留原平衡输入，所有新增广最优解仍强制使用该输入。取 $k=1/10$ 可[同时分对三个起点并保留陷阱](../Tests/Counterexamples/RobotLearning.lean#L88)。要保证脱困，至少应消除强制静止的机制，还要给出可行延拓和进展证据。

**主库结果**　[LEARN-110](TheoremIndex.md#learn-110) · [LEARN-112](TheoremIndex.md#learn-112)

<a id="table53"></a>

### 图 5.6–5.8 与表 5.3

12. **核对图表和可复现范围。** 图 5.6 展示四维状态在平面上的投影。[反例 99](Assumptions.md#projection-99)证明相同位置甚至相同航向也可能有相反的首步标签。图 5.6(a) 标式 (5.3)，后两幅标式 (5.22)，表 5.3 表头统一写式 (5.22)。[三个报告值对](../Tests/RobotDiskTable.lean#L44)一致，第一轮按图注明原始求解，后两轮按增广求解理解。

| 轮次 | 不可行率 | 分类准确率 | 训练 | 测试（保留原表括号） |
| --- | ---: | ---: | ---: | ---: |
| 1 | 0.0811 | 0.8280 | 5000 | 1000 (36668) |
| 2 | 0.0109 | 0.8400 | 1200 | 800 (89656) |
| 3 | 0.0021 | 0.9250 | 1000 | 200 (269051) |
| 测试 | 0.0004 | 未列 | — | 100000 |
| 泛化 | 0 | 1.0000 | — | 100000 |

Lean 核对了[三轮报告值的严格升降](../Tests/RobotDiskTable.lean#L48)和[测试与泛化两行](../Tests/RobotDiskTable.lean#L62)。不可行率按实际 QP 调用总数计。若另有证据说明调用总数恰为 100000 且 0.0004 为精确值，才可[推出 40 次失败](../Tests/RobotDiskTable.lean#L70)。同一分母若采用四舍五入保留四位小数，[相容范围为 35–44 次](../Tests/RobotDiskTable.lean#L83)。没有把括号内数字直接当作分母。样本零失败不足以证明全域可行。

图 5.7 记录两组成功到达的轨迹，图 5.8 比较采样法实线与参数法虚线，展示可能的过度约束与停车。原书未在本节给出逐步决策序列、训练样本和完整 SVM 曲面参数。此处通过构造模型分析这些现象的逻辑条件，没有从图片恢复控制器，也未证明两类学习法在所有场景中存在固定优劣顺序。

<a id="failure-counts"></a>

#### 表 5.3 的测试行能确定多少次失败

原书 §5.2.4–5.2.6（印刷 69–72 页，PDF 85–88 页）定义的不可行率为 $r=F/Q$。$F$ 是失败样本数，$Q$ 是实际 QP 调用总数。另记 $N$ 为通过筛选后保留的样本数。表中出现的 100000 没有单独说明实际调用次数。

| 额外假设 | 能推出的失败次数 | Lean 复核 |
| --- | ---: | --- |
| $Q=100000$，且比率恰为 0.0004 | 40 | [精确值](../Tests/RobotDiskTable.lean#L70) |
| $Q=100000$，四舍五入至小数点后四位，半数向上 | 35 至 44 | [半开舍入区间](../Tests/RobotDiskTable.lean#L83) |
| $N=100000$，统一深度 60，满足逐行调用规则，且比率恰为 0.0004 | 2345 至 2400 | [批次条件界](../Tests/ExperimentCounts.lean#L55) |

**第三行的推导。** [`Batch.AtDepth`](../ILeanSafeAutonomyCBF/Learning/StoppingRate.lean#L31) 要求每个保留样本至少调用一次且至多 60 次，成功样本调用满 60 次。按实际反馈标签计数时，失败的那次调用也计入总数。可由[逐行回放](../ILeanSafeAutonomyCBF/Learning/StoppingRate.lean#L40)取得这些条件。[LEARN-140](TheoremIndex.md#learn-140) 给出

$$
60(N-F)+F\le Q\le60N.
$$

正分母下，[精确比率等价于](../Tests/ExperimentCounts.lean#L22) $Q=2500F$。代入并整理得

$$
6000000\le2559F,\qquad 2500F\le6000000.
$$

因为 $2559\times2344=5998296<6000000$，而 $2559\times2345=6000855$，对整数 $F$ 有

$$
\boxed{2345\le F\le2400}.
$$

**界为何不能再缩小。** [合成计数构造](../Tests/ExperimentCounts.lean#L63)先按每行 60 次计算，再将 $S=6000000-2500F$ 次节省量分给 $F$ 个失败样本。每行至多节省 59 次。恰好在上式区间中，$0\le S\le59F$。[充要条件](../Tests/ExperimentCounts.lean#L104)覆盖区间内全部 56 个整数，[两个端点](../Tests/ExperimentCounts.lean#L122)对应 $Q=5862500$ 和 $Q=6000000$。这些构造只证明计数相容性，未声称有具体机器人或 QP 序列生成这些数据。若原表只给舍入值或 100000 含退样，第三行的前提就需要重新核查。

**图示的证据范围。** 图 5.6 只给四维样本的二维投影。依据图 5.5 的训练顺序及图 5.6 各子图标注，首轮和后两轮求解的问题不同。三组率和准确率的变化仅描述报告值。测试准确率栏为空，不能填为 0 或 1。泛化行的零失败只能说明该行的报告结果。图 5.7–5.8 的轨迹展示了到达、绕行与停滞现象。原书未给出可独立回放的全部控制序列和学习曲面。[双盘冲突](#opposed-rows)与[六秒进展](#braking-loss)的证明均针对文中列出的模型与假设。

### 本节验收

新增一个主库模块、十个示例模块、六个测试模块和一个[独立下游模块](../integration/Downstream/IntegralDemo/Horizon.lean)。[使用说明](LibraryUsage.md#composite)与[架构](Architecture.md#composite)给出入口。共新增 LEARN-106–116 和反例 97–101。下游以零状态积分器验证原始与增广的 60 次判定、全窗口静止和进展假设失效。

`lake build`、`lake build Checks`、`lake test` 通过。主库含总入口 130 个模块，示例 73 个，测试 199 个。402 个模块合计 9,126 个声明（含生成项）通过公理审计。695 条公开定理与引理通过索引、总入口可见性及编号历史检查。独立下游采用本地路径依赖。`leanchecker` 已逐一重放主工程 402 个模块及独立下游 20 个模块，并按源码路径核对清单。项目版本保持 `0.4.0`，此次只做本地验证。

<a id="replay-choice"></a>

## P1-01 · 同一初态的判定依据

原书 §5.2.3–5.2.4（印刷 67–70 / PDF 83–86）从一组 QP 的执行结果生成标签。以下是项目对回放量词的补充。原有 [QPLabel](../ILeanSafeAutonomyCBF/Learning/StateLabels.lean#L96)、[feedbackLabel](../ILeanSafeAutonomyCBF/Learning/FeedbackReplay.lean#L32) 和原始训练协议保持不变。问题见以 `7fd4b10` 为基线的[初审报告](第5章_机器学习与可行性理论库只读审查报告_7fd4b10.pdf)第 9 页。报告归档提交 [6fa3d86](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/6fa3d86f4652a66379472cb326b371ef4b4c758f) 是本次整改的基线。

| 要回答的问题 | 可用的证据 | 不足的证据 |
| --- | --- | --- |
| 一条选定试验能否同时为正和负？ | [同一试验互斥](TheoremIndex.md#learn-047)。 | 仅说起点相同。 |
| 至少有一条正路径吗？ | `HasQPPath`，给出任一最优前缀及末次可行见证。 | 仅观察到另一条负记录。 |
| 一套确定规则会得到什么？ | `ReplayLabel` 取 `useInput pick`，所有样本共用一个由编号和状态决定的函数。 | 每条记录分别能找到一个选择器。 |
| 所有已有记录都成功吗？ | 记录非空且每条都为正。物理输入唯一时与存在正路径等价。 | 在没有任何记录时只写全称命题。 |

**选择器与输入。** [回放模块](../ILeanSafeAutonomyCBF/Learning/ReplayChoice.lean)只筛选原目标下的最优决策。终次仍在原来的点问题或增广问题上查可行性，绝不把选择器排除的输入伪装成硬约束冲突。固定规则可以随采样编号和状态变化。`anyInput` 允许所有最优决策。[LEARN-117](TheoremIndex.md#learn-117) · [LEARN-118](TheoremIndex.md#learn-118) · [LEARN-119](TheoremIndex.md#learn-119) · [LEARN-129](TheoremIndex.md#learn-129)

**同一记录值的证明。** 在所有遵守规则的可达前缀上，若还有后续调用，要求允许的最优物理输入唯一。两条回放在首时刻相等。假设第 i 个时刻相等，输入由上述条件确定，利用[常输入解唯一性](../ILeanSafeAutonomyCBF/Dynamics/ConstantInput.lean#L41)得到整个共同保持段相等。较短记录若提前停止，就会在同一点同时出现空可行集和另一条记录的最优见证，矛盾。故调用数相同，终次真值确定符号。同一批次中不同标识的相同状态也适用，前提是它们共用该规则。[LEARN-120](TheoremIndex.md#learn-120) · [LEARN-121](TheoremIndex.md#learn-121) · [LEARN-122](TheoremIndex.md#learn-122) · [LEARN-123](TheoremIndex.md#learn-123) · [LEARN-124](TheoremIndex.md#learn-124)

**能否取得判定。** 对深度 $n>0$，`CanAdvance` 在每条符合规则的可达前缀上，若 $i+1<n$ 且点问题可行，就要求存在一个满足规则的最优决策和对应的整段解。逐段拼接至首个无解点或末次查询，连接处两边各自按所在闭段求导。在 `anyInput` 下，输入集紧且代价连续时可由 LEARN-125 复用取优定理，该接口要求每个可达非末步的每个最优输入都有整段解。固定选择器时须另证它选到最优输入且该输入可执行。正记录不需要末次最优解，更不要求末次保持段安全。[LEARN-125](TheoremIndex.md#learn-125) · [LEARN-126](TheoremIndex.md#learn-126) · [LEARN-127](TheoremIndex.md#learn-127) · [LEARN-128](TheoremIndex.md#learn-128) · [LEARN-130](TheoremIndex.md#learn-130)

**验收。** [反例 102](Assumptions.md#choice-102)与[固定选择器](../Tests/ReplayChoice.lean#L32)对照。另验[有限逃逸](../Tests/ReplayMissing.lean#L61)、[最优值未取到](../Tests/ReplayMissing.lean#L155)、[非唯一松弛](../Tests/ReplayChoice.lean#L95)和[独立下游](../integration/Downstream/IntegralDemo/ReplayChoice.lean#L46)。[整改台账](Chapter5Remediation.md#p1-01)单列验证结果。

<a id="regular-depth"></a>

## P1-02 · 规则障碍何时可以只检查一次

**原书与项目的分界。** 定义 5.1（印刷 66 / PDF 82）假设 OCP 可行，逐一比较障碍。§5.2.3 和注记 5.2（印刷 67–68 / PDF 83–84）对规则障碍在初态解一次式 (5.3)，对非规则障碍取 $H_t>1$ 次。原有 [LabelDepth](../ILeanSafeAutonomyCBF/Learning/StateLabels.lean#L119) 保持该采样方案。本项研究用短标签预测完整窗口这个额外推断。

**比较口径。** 固定参数 $\theta$、时钟、同一个孤立障碍 $j$ 和完整查询数 $N$。调用者另证 $D$ 中各点物理 OCP 可行。记 $P_n(x)$ 为 `(O.isolated j).HasQPPath θ n x`，即存在一条正回放。通过 $n$ 次判定需 $n-1$ 个实际最优保持段，末次只查可行性。这里的[规则性](../ILeanSafeAutonomyCBF/Learning/StateLabels.lean#L108)要求 $D$ 非空、$N>0$ 且 $P_N$ 在 $D$ 上为常值，允许恒假。[单步可靠性](../ILeanSafeAutonomyCBF/Learning/RegularDepth.lean#L26)则逐点比较两个深度的真值。

**充要条件。** 在上述规则性假设下，

$$
\bigl[\forall x\in D,\; P_1(x)\iff P_N(x)\bigr]
\quad\Longleftrightarrow\quad
\bigl[\exists x\in D,\;P_N(x)\bigr]\;\lor\;
\bigl[\forall x\in D,\;\neg P_1(x)\bigr].
$$

1. **前缀。** 从一条完整正回放取同一试验的第一个判定，得 $P_N(x)\Rightarrow P_1(x)$。这一步只用 $N>0$。单步只可能误收。
2. **必要性。** 假设两种判定逐点等价。若不存在完整正见证，任何首步通过点都会经等价式产生矛盾，故首步全域失败。
3. **充分性。** 有一个完整正见证时，规则性将其传递到每个起点，前缀性质再给出首步全真。若首步全假，由前缀的逆否命题可知完整判定也全假。
4. **实用检验。** 已证规则且找到某个首步通过点 $x_0$ 时，只需在该点核验 $P_N(x_0)$。若它失败，规则性排除所有完整正见证。若只测到一个首步失败点，不能据此断言全域首步失败。

| 公开结果 | 验证内容 |
| --- | --- |
| [LEARN-131](TheoremIndex.md#learn-131) · [LEARN-132](TheoremIndex.md#learn-132) · [LEARN-133](TheoremIndex.md#learn-133) | 允许单步的判据、任意正深度的前缀、无假阳性等价式。 |
| [LEARN-134](TheoremIndex.md#learn-134) · [LEARN-135](TheoremIndex.md#learn-135) | 完整正见证的充分性与覆盖两种情形的充要条件。 |
| [LEARN-136](TheoremIndex.md#learn-136) · [LEARN-137](TheoremIndex.md#learn-137) | 失效条件与首步通过点上的检验。 |
| [LEARN-138](TheoremIndex.md#learn-138) | 域内单步可靠、可延拓且物理输入唯一时，存在真实负记录等价于首个 QP 不可行。 |

**回归。** 在反例 89 的同一物理可行比较域 $[1/2,2]$ 中，假阳性带[恰为](../Tests/RegularDepth.lean#L73) $[1,4/3)$。以下各子域非空且规则，均使用相同的最优控制问题。

| 比较域 | 首步 | 两步 | 单步可靠性 |
| --- | --- | --- | --- |
| $[4/3,2]$ | 全真 | 全真 | [可靠](../Tests/RegularDepth.lean#L29)，左端点提供完整正见证。 |
| $[1/2,3/4]$ | 全假 | 全假 | [可靠](../Tests/RegularDepth.lean#L45)，无完整正见证，有[真实负记录](../Tests/RegularDepth.lean#L54)。 |
| $[1,5/4]$ | 全真 | 全假 | [反例 103](Assumptions.md#depth-103)，每点被误收，任意最优首段均在第二次失败。 |

在[完整比较域](../Tests/RegularDepth.lean#L78)中存在正见证，但该域非规则，不能用它推出全域可靠。[空域和零深度](../Tests/RegularDepth.lean#L87)均不满足单步采样条件。$N=1$ 时[两判定按定义相同](../Tests/RegularDepth.lean#L94)。参见[独立下游](LibraryUsage.md#regular-depth)与[整改验收](Chapter5Remediation.md#p1-02)。

**结论边界。** 上式处理存在性，不保证指定选解器成功。若要把“不存在正路径”读成“已观察到负记录”，还需实际负见证或[回放延拓和唯一性条件](#replay-choice)。该式不将有限次查询扩展到末次保持段、无限时域或多障碍联合可行性。

<a id="stopping-rate"></a>

## P1-03 · 达到停止阈值时，有多少保留样本失败

**统计对象。** 图 5.5 与 §5.2.4（印刷 69–70 / PDF 85–86）采用失败样本数除以式 (5.3) 或 (5.22) 的求解总次数。项目保留 [HasRate 和 Stops](../ILeanSafeAutonomyCBF/Learning/FeedbackTraining.lean#L62)，另定义[样本失败率](../ILeanSafeAutonomyCBF/Learning/StoppingRate.lean#L26)。一次调用同时检查多个障碍行仍只计一次。按抽样编号计数，重复状态不合并。取保留样本数 $N>0$、失败样本数 $F$、调用总数 $Q=\sum_i q_i$，记

$$
r=F/Q,\qquad f=F/N.
$$

退样不计入 $N$ 或 $F$。若一个通过筛选的编号没有合法回放判定，批次无法满足 `Recorded`。缺失的判定不能按退样处理。对于统一深度 $H>0$，[真实反馈记录](../ILeanSafeAutonomyCBF/Learning/FeedbackReplay.lean#L68)满足 $1\le q_i\le H$，成功记录有 $q_i=H$，失败记录计入首次无解的调用。这些条件足以证明以下界，无需最优解唯一。

**调用数。** 成功的 $N-F$ 行各花费 $H$ 次，每个失败行至少耗费一次，至多耗费 $H$ 次。逐项求和得到

$$
HN-(H-1)F\le Q\le HN.
$$

Lean 将左侧写成 $HN\le Q+(H-1)F$。下界取等当且仅当每个失败行都在第一次失败，上界取等当且仅当每个失败行都在最后一次失败。若没有失败行，这两个全称命题都成立。

**比例换算。** 把 $F=rQ=fN$ 代入左侧，得到 $HN\le Q(1+(H-1)r)$。由 $HrN\le F(1+(H-1)r)$ 以及分母严格为正可得下界。从 $Q\le HN$ 得 $F=rQ\le HrN$，再用 $F\le N$ 得到

$$
\boxed{\frac{Hr}{1+(H-1)r}\le f\le\min(1,Hr)}.
$$

| 等式 | 充要条件 |
| --- | --- |
| $f=Hr/(1+(H-1)r)$ | 所有失败都在第一次发生。 |
| $f=Hr$ | 所有失败都在第 $H$ 次发生。 |
| $f=\min(1,Hr)$ | 全部保留样本都失败，或所有失败均在第 $H$ 次发生。 |
| $r=f$ | $F=0$ 或 $Q=N$。在上述调用条件下，后者等价于每条记录只调用一次。 |

**严格停止与修正。** 目标为 $f<\delta$，其中 $\delta>0$。若事先指定统一深度，可将固定阈值取为 $\delta/H$ 或更小。此时 $r<\delta/H$ 推出 $f\le Hr<\delta$。这个充分条件[可能偏保守](../Tests/StoppingRate.lean#L41)。完成计数之后，可用当批的 $N,Q$ 做[精确判定](TheoremIndex.md#learn-150)，

$$
r<\delta N/Q\quad\Longleftrightarrow\quad f<\delta.
$$

精确换算只要求两分母为正，可用于不同深度的记录。当批计数决定的阈值不能直接当作预先固定的协议参数。[等号处](../Tests/StoppingRate.lean#L51)两种严格测试都不停止。

**模型是否存在。** 首次停止前已替换 $n$ 次，`Run` 保证当前模型存在当且仅当 $n>0$。在 $n=0$ 时当前值为 `none`。在 $n=k+1$ 时第 $k$ 轮未停，训练更新给出 `model (k+1) = some C`。若调用方既要模型又要求保留样本失败率达标，一组充分条件是已有替换、末批满足统一深度且协议阈值不大于 $\delta/H$。其中固定阈值的限制并非必要条件。这项结论对已经停止的运行成立，不保证最终一定停止。

| 索引 | 对应结果 |
| --- | --- |
| [LEARN-139](TheoremIndex.md#learn-139) · [LEARN-140](TheoremIndex.md#learn-140) · [LEARN-141](TheoremIndex.md#learn-141) · [LEARN-142](TheoremIndex.md#learn-142) | 真实回放的调用条件、总次数界及两端取等。 |
| [LEARN-143](TheoremIndex.md#learn-143) · [LEARN-144](TheoremIndex.md#learn-144) | 分母相等与两种失败率相等。 |
| [LEARN-145](TheoremIndex.md#learn-145) · [LEARN-146](TheoremIndex.md#learn-146) · [LEARN-147](TheoremIndex.md#learn-147) · [LEARN-148](TheoremIndex.md#learn-148) | 两侧精确界及各自的取等条件，区分上界截断前后。 |
| [LEARN-149](TheoremIndex.md#learn-149) · [LEARN-150](TheoremIndex.md#learn-150) | 固定深度下的充分条件和按实际计数的充要条件。 |
| [LEARN-151](TheoremIndex.md#learn-151) · [LEARN-152](TheoremIndex.md#learn-152) | 退样的筛选含义与八项统计报告。 |
| [LEARN-153](TheoremIndex.md#learn-153) · [LEARN-154](TheoremIndex.md#learn-154) | 模型存在的充要条件及模型与样本目标的联合保证。 |

**检验范围。** [反例 104](Assumptions.md#rate-104)首轮停止且全批失败。[下游混合批次](../integration/Downstream/IntegralDemo/StoppingRate.lean#L106)在 $H=60$ 时达到下界。[全部样本首次调用即失败](../Tests/StoppingRate.lean#L61)说明截断上界的额外取等情形。另验[空批、零深度与无效调用数](../Tests/StoppingRate.lean#L77)和[发生一次替换的正例](../Tests/StoppingRate.lean#L125)。结论只涉及保留批次的观测失败率。分类准确率、未筛选总体风险、泛化和闭环安全需要各自的证据。参见[复用接口](LibraryUsage.md#stopping-rate)与[验收台账](Chapter5Remediation.md#p1-03)。

<a id="augmented-hold"></a>

## P1-04 · 式 (5.22) 的有限多步递归可行性与采样间安全

**审查对象。** 印刷第 69 页（PDF 第 85 页）的[增广问题](#augmented)在 $t_i$ 处给出最优决策。原有单步结论要求学习行沿实际解成立。新结果保留原始代价、松弛变量和两组硬约束，说明怎样从采样证据推出闭段结论。[反例 105](Assumptions.md#hold-105)排除了仅凭当前最优性和静态共同输入作此推断的可能。

### 分别控制两组残差的下降

固定第 $i$ 段实际最优输入 $u_i$，令 $a=t_i$，$d=t_{i+1}$，$\Delta_i=d-a$。对每个障碍分别取物理递推末行和学习递推末行，均采用非负为可行的符号约定。把其中任意一行写成 $R(t,x)$，设闭段上

$$
\lVert x(t)-x(a)\rVert\le V(t-a),\qquad
R(a,x(a))-R(t,x(t))\le A(t-a)+B\lVert x(t)-x(a)\rVert .
$$

若 $A,B,V\ge0$，采样残差 $R(a,x(a))\ge(A+BV)\Delta_i$，则整段 $R(t,x(t))\ge(A+BV)(d-t)\ge0$。各行常数可不同。自治学习行可取 $A=0$，也可绕过速度估计，直接给出沿解的单侧损失界。这里的裕量是对原最优解的检查，未给原问题添加新约束。

### 两条证明路径

1. **已有实际窗口。** 起始时间非负，每个物理障碍均须为正阶，初态须满足全部物理高阶初值并属于学习核心。给定增广最优执行及物理、学习两链的正则性。利用每段的两组裕量，学习链由定理 5.1 的条件版保持核心，物理链用高阶不变性保持各物理层。对相邻闭段归纳，得到含两端点的物理安全和核心隶属。另需 `CoreWitness` 假设，即对每个 $i\le N$ 和每个核心状态，都有一个同时满足全部物理行与学习行的允许输入。CLF 可松弛，故能重新求解。输入集紧且努力代价函数连续时，已有的取优定理给出最优值可达。
2. **尚无完整窗口。** 给定时变状态域 $D_i$ 且 $x_0\in D_0$。每个 $i<N$、每个在 $D_i$ 与学习核心交集内的状态、每个增广最优决策，都应存在一段实际常输入解，满足两组裕量且段末进入 $D_{i+1}$。这只要求一段局部延拓。常输入解唯一性使该证据适用于所有实际最优前缀。再由核心见证和最优值可达性排除空最优集，复用 P1-01 的回放拼接定理，构造一条完整窗口。物理正则性在每条完整窗口上给出。

**步数与终点。** 对 $N$ 段保持使用 $N+1$ 次查询预算，最后一次查询在终点进行。每个可达前缀的末端均可行，故无法以不可行分支提前结束。$N=0$ 时仅检验初态和初始决策。证书不承诺第 $N+1$ 段可执行，也不推出无限时域安全、物理 OCP 可行或反馈训练的泛化能力。

| 公开结果 | 检验内容 |
| --- | --- |
| [LEARN-155](TheoremIndex.md#learn-155) | 从位移界与行损失界计算起点裕量。 |
| [LEARN-156](TheoremIndex.md#learn-156) · [LEARN-157](TheoremIndex.md#learn-157) | 学习行全段有效，物理高阶集合保持。 |
| [LEARN-158](TheoremIndex.md#learn-158) · [LEARN-159](TheoremIndex.md#learn-159) | 单步后继可行，给定实际最优窗口的连续安全与各采样点最优值可达性。 |
| [LEARN-160](TheoremIndex.md#learn-160) · [LEARN-161](TheoremIndex.md#learn-161) | 任意最优前缀的末端条件，以及任意完整最优窗口的安全证书。 |
| [LEARN-162](TheoremIndex.md#learn-162) · [LEARN-163](TheoremIndex.md#learn-163) | 局部延拓给出逐步进展，构造一条有安全证书的完整执行。 |

**非静止正例与保守性。** 沿用反例 105 的模型，改用 $x_0=0.08$、$\Delta=0.02$。[三次最优决策](../Tests/AugmentedHold.lean#L42)依次为 $(-1,6),(-1,3),(-1,1)$。速度界为 1，灵敏度为 25，每段需储备 $0.5$。前两段的起点残差分别为 1 和 $0.5$，第二段恰好取等。[直接验算](../Tests/AugmentedHold.lean#L158)与[时变域延拓](../Tests/AugmentedHold.lean#L172)均通过。若再保持一段，起点残差为 0，[两行随即为负](../Tests/AugmentedHold.lean#L199)，但状态仍为正且可逐点重新求解。由此可见，缺少裕量不能直接判定已经失去安全性。另有[独立下游 60 段算例](LibraryUsage.md#augmented-hold)。

<a id="score-derivative"></a>

## P2-01 · 首次激活评分何时可微

**核对范围。** 原书第 5.1 节，式 (5.2)（印刷 54 / PDF 70）、式 (5.5)–(5.6)（56 / 72）、式 (5.11)–(5.12)（58–59 / 74–75）。前两组公式用首次激活时刻的障碍余量评价指定试验，后两式把关于参数的导数用于搜索方向。以下是项目对这一步推导的补充条件。实际试验需要固定求解器选解、保持输入、窗口和观测方式。

### 从偏函数到可微目标

令 $R(p,t)$ 为实际保持输入下的硬约束残差，$M(p,t)$ 为障碍余量，$W_p$ 为观测窗口。[首触与评分](#score)给出

$$
\tau(p)=\min\{t\in W_p:R(p,t)=0\},\qquad D(p)=M(p,\tau(p)).
$$

只有最小元存在时才有评分。`Offline.RealizesNear D p` 要求参数 $p$ 的某个邻域内，每个 $q$ 都有真实评分 $D(q)$。由评分唯一性，任意两个这样的函数在邻域内相同，因而可微性和导数一致。若缺少局部关联，给定函数的导数只对应该函数。即使候选代理量在参考点取值正确，也可能给出不同的搜索方向。

### 网格观测

固定严格递增的有限采样网格，设第 $k$ 次决策在整个参数邻域中持续取等。只要每个更早的残差在参考点非零且关于参数连续，有限多个邻域的交集就能同时排除所有更早的等号。因此在此邻域内首触索引为 $k$，只须再验证 $q\mapsto M(q,t_k)$ 在参考点可微。仅有残差连续不保证第 $k$ 行会持续取等。

[反例 106](Assumptions.md#score-106)中，$1/2<p<3/4$ 时首触索引稳定为 1，评分局部恒为 1。$p=1/2$ 时第 0 行取等，增加参数立刻改变首触索引。右差商为 $-1/h$。即使每步最优解唯一且状态关于参数连续，评分也可能跳跃。首触索引局部固定是充分条件之一，索引变化时还可以单独比较各分支的值和导数。

### 连续观测与横截条件

连续观测能在保持段内部检测事件，不能据此预设残差跨切换点连续。以下通用定理取单个实参数 $p$ 和参考时刻 $t_*$。

1. $R(p,t_*)=0$，且在 $(p,t_*)$ 的某个开邻域内，所有 $(q,s)$ 均满足 $s\in W_q$。
2. 残差关于参数和时间在该点联合严格可微，时间偏导 $R_t\ne0$。积空间隐函数定理给出局部唯一零点分支。
3. 对每个固定的 $b<t_*$，参数充分接近 $p$ 时，在各自窗口中截至 $b$ 的时刻均无零点。允许邻域依赖 $b$。若已知基准首触、窗口有共同下界 $a$、基准窗口包含 $[a,t_*)$，且残差沿这段前缀联合连续，则在 $[a,b]$ 上用紧性即可验证此项。
4. 隐函数只保证事件点附近根的唯一性。从其唯一性邻域内选一个较早截点，结合第 3 项覆盖整个更早窗口，才得到真实首触。若 $M$ 在事件点也可微，链式法则给出

$$
\tau'(p)=-\frac{R_p}{R_t},\qquad D'(p)=M_p-M_t\frac{R_p}{R_t}.
$$

所有偏导都在 $(p,t_*)$ 求值。结论给出基准参数处的导数，不承诺在整个邻域处处可微。对端点、相切或切换事件须另证。

在反例 106 的[实际第一段](../Tests/TransverseEvent.lean#L73)，$R=-1+p(2-t)$，$M=2-t$。区间内点的首触严格早于第一次切换，$R_t=-p$。[首触时刻导数](../Tests/TransverseEvent.lean#L112)为 $1/p^2$，[评分导数](../Tests/TransverseEvent.lean#L122)为 $-1/p^2$。左端点首触落在时间窗口起点，直接利用闭区间上的显式公式证明[右导数](../Tests/ActivationScore.lean#L100)为 $-4$。

### 与参数搜索的连接

对一般实赋范参数空间，已证明两个真实局部实现之间可以传递 Fréchet 导数。沿参数流应用式 (5.11)，给定速度 $\nu$，所得斜率为 $D'(p)[\nu]$。式 (5.12) 的精确最优性与选择哪个真实局部实现无关。单独读取 Lean 的 `fderiv` 值不构成导数存在证明。网格跳跃点没有适用的真实可微目标。[下游案例](LibraryUsage.md#score-derivative)同时检验代理量和无评分两种情况。

| 入库结果 | 作用 |
| --- | --- |
| [LEARN-164](TheoremIndex.md#learn-164) · [LEARN-165](TheoremIndex.md#learn-165) | 无评分排除局部实现，真实局部实现彼此一致。 |
| [LEARN-166](TheoremIndex.md#learn-166) · [LEARN-167](TheoremIndex.md#learn-167) · [LEARN-168](TheoremIndex.md#learn-168) | 可微性等价、导数算子相等与导数证据传递。 |
| [LEARN-169](TheoremIndex.md#learn-169) · [LEARN-170](TheoremIndex.md#learn-170) | 精确方向最优化及沿搜索流求导。 |
| [LEARN-171](TheoremIndex.md#learn-171) · [LEARN-172](TheoremIndex.md#learn-172) | 网格首次索引与实际评分分支。 |
| [LEARN-173](TheoremIndex.md#learn-173) · [LEARN-174](TheoremIndex.md#learn-174) · [LEARN-175](TheoremIndex.md#learn-175) | 排除更早事件、横截首触分支与评分导数。 |

**解释边界。** 对任意 $1/2\le p<q\le 3/4$，沿各自的最优轨迹，时刻 2 的可行输入集都随连续评分降低而[严格缩小](../Tests/ActivationScore.lean#L177)。[两端点](../Tests/Counterexamples/ActivationScore.lean#L299)的网格评分也严格下降。不能从评分优劣直接推断每个未来时刻的输入集合包含关系。导数给出局部信息，有限步更新仍需核验实际试验。

<a id="search-priority"></a>

## P2-02 · 算法 1 怎样停止，何时允许回退

**原文与本库的取舍。** 印刷第 59 页（PDF 75）把各计算分量全零列为一种终止情形，并提及终止后可尝试一步 GD。第 60 页（PDF 76）的算法框明确给出全缺跳过、部分缺失补零以及引导求解失败后的 GD，却未单列零向量优先级。本库选择在有估计时先判零，回退限于引导候选未通过筛选或完整回放。缺评分、方向问题无可用解等边界按下表补全。该约定是可验证的实现方案，原文未唯一指定这些优先级。

### 本轮实际测到了什么

记当前已验点为 $x=(p,D)$，剩余预算 $k>0$。记录轴 $e_i$ 和本轮扰动 $h_i=\mathrm{perturb}(k,p,i)$。一个有效分量必须有 $h_i\ne0$，扰动点 $p+h_i e_i$ 有已验评分 $d_i$，差商为 $(d_i-D)/h_i$。当离线模型取自 `Online.offline` 时，[扰动与完整带分回放等价](TheoremIndex.md#learn-187)。保持同一试验、长度函数、目标与观测约定。

- [全缺判据](TheoremIndex.md#learn-188)将 `none` 与所有轴都无可用割线对应。估计存在时，[至少一轴实测](TheoremIndex.md#learn-189)，其余缺失分量才可置零。[二维算例](../Tests/SearchPriority.lean#L71)中水平差商为 1，竖直扰动越域。
- `some 0` 指返回零线性泛函。若坐标轴上的值足以唯一确定泛函，则这是[所有可用差商均为零](TheoremIndex.md#learn-190)的充要条件。轴族不具备这种性质时，不得仅凭坐标值宣布零泛函。差商与精确导数的关系另见 [P2-01](#score-derivative)。
- [反例 107](Assumptions.md#priority-107)固定所有数据，得到两条不同的旧运行。严格规则只保留停在 $(3,1)$ 的运行，即使 $(2,0)$ 可取且严格改善。该规则决定此处的行为，未保证最优性。

### 严格有限运行

[`Search.StrictRun`](../ILeanSafeAutonomyCBF/Learning/SearchPriority.lean#L120)按剩余预算索引。本轮数据只需对实际访问的点成立。任意非零估计下若有多个最优方向，允许按见证选择。

| 顺序 | 本轮条件 | 后续动作 |
| --- | --- | --- |
| 1 | 预算耗尽 | 返回当前参数与评分 |
| 2 | 估计缺失 | 保持当前点并扣一轮，下轮可重取扰动 |
| 3 | 估计存在且为零 | 立即返回，不能通过跳过绕开停机 |
| 4 | 非零估计，执行引导 LP | 按式 (5.12) 选最优方向，检查引导候选的域和实际回放 |
| 5 | 引导候选未通过这两项检查 | 从同一当前点去掉式 (5.10)，至多再解一次盒 LP，复验新点 |
| 6 | 非零估计，所有合法选择均无法给出提案 | `blocked` 扣一轮。某个方向失败不足以证明所有提案都不存在 |
| 7 | 最终候选在域内、回放成功、评分存在且不增 | 更新，用余下预算继续。[同分也可换参数](../Tests/SearchPriority.lean#L108) |
| 8 | 最终候选越域、回放失败、成功无分或新评分更大 | 停止并保留当前点。成功后的[无分与变差](../Tests/SearchPriority.lean#L128)均不触发 GD |

给定估计泛函 $g$、步长 $\eta$ 和盒 $B$，引导解在 $B$ 与分类器行的交集上最小化 $g(v)$。回退重新取 $w\in\arg\min_{w\in B}g(w)$，候选为 $p+\eta w$。GD 在这里沿用原书用语，不要求 $w$ 等于负梯度。两分支只生成待复验的提案，回退后的失败不再递归回退。

### 怎样区分失败原因

[`Online.Diagnosis`](../ILeanSafeAutonomyCBF/Learning/ReplayDiagnosis.lean#L59)按固定记录判定。先看参数域和初态，再看长度和已执行段。只有合法短前缀才检查下一次必要 QP，完整长度时改查终点和评分。以下九种标签均有[具体实例](../Tests/ReplayDiagnosis.lean)。

| 分支 | 判据 | 对引导候选的处理 |
| --- | --- | --- |
| `outside` | 参数无效或高阶初值未通过 | 允许回退 |
| `wrongStart`、`overrun`、`invalidTrace` | 初态错、记录超长或前缀不合法 | 回放失败，允许回退 |
| `qpInfeasible`、`truncated` | 合法短前缀之后，下一必要 QP 分别为无解、可行 | 均允许回退，只有前者证实数学不可行 |
| `missedTarget` | 已完整求解，未达到指定终端目标 | 按项目的成功条件允许回退 |
| `noScore` | 筛选与完整回放均通过，按当前观测无评分 | 停止，不触发回退 |
| `scored d` | 通过完整检查且评分为 $d$ | 只需与当前分数比较 |

例如 [`O 4` 的错误起点](../Tests/ReplayDiagnosis.lean#L40)能产生数值 1，真实问题却有完整解。改用正确记录后可[成功而没有网格激活](../Tests/ReplayDiagnosis.lean#L64)，若改目标为 $\{0\}$ 又会[终点不达](../Tests/ReplayDiagnosis.lean#L77)。[另一条两段试验](../Tests/ReplayDiagnosis.lean#L115)才有合法首段后下一次 QP 无解的证据。这排除该记录的完整求解，其他最优前缀仍需单独检查。诊断按数学可行性分类，未把数值求解器的超时解释为不可行。

### 回退与保证的边界

[成功回退](../Tests/SearchRetry.lean#L75)从 $(1,1)$ 出发，实测斜率 $-1$。带分类器行的唯一最优方向 $1/2$ 到达不成功的 $3/2$。去掉该行后唯一盒最优方向为 1，得到 $(2,0)$，尽管分类器值为负，完整验证仍通过。[失败回退](../Tests/SearchRetry.lean#L124)复用[反例 83](Assumptions.md#retry-83)，两次均落到 1。前缀评分从 2 降到 1，却不能完成原 SP1，故保留 $(1/2,2)$。

`Search.AlgorithmOne` 还要求训练组与测试组各自有正负平衡标签，并提供已验起点。其记录不包含训练、抽样分布、组间独立性或泛化的证明。严格运行可投影到旧 `Run`，继承复验、评分不增和全局最优值保持。若每个正预算的估计在所有已验点都符合扰动记录，则任意有限预算都有结果。该存在性证明允许方向问题无解，也不声称一般结果唯一。[独立下游积分器](LibraryUsage.md#search-priority)另行证明其特定模型的唯一性。

| 定理索引 | 结论 |
| --- | --- |
| [LEARN-176](TheoremIndex.md#learn-176) · [LEARN-177](TheoremIndex.md#learn-177) · [LEARN-178](TheoremIndex.md#learn-178) | 合法前缀、排除本次完整求解、无共同输入 |
| [LEARN-179](TheoremIndex.md#learn-179) · [LEARN-180](TheoremIndex.md#learn-180) · [LEARN-181](TheoremIndex.md#learn-181) | 诊断存在、唯一与 QP 无解的充要条件 |
| [LEARN-182](TheoremIndex.md#learn-182) · [LEARN-183](TheoremIndex.md#learn-183) · [LEARN-184](TheoremIndex.md#learn-184) · [LEARN-185](TheoremIndex.md#learn-185) | 带分、无分以及筛选内的成败分类 |
| [LEARN-186](TheoremIndex.md#learn-186) · [LEARN-187](TheoremIndex.md#learn-187) | 回退条件及割线绑定带分回放 |
| [LEARN-188](TheoremIndex.md#learn-188) · [LEARN-189](TheoremIndex.md#learn-189) · [LEARN-190](TheoremIndex.md#learn-190) | 全缺、有效分量与零估计的判据 |
| [LEARN-191](TheoremIndex.md#learn-191) · [LEARN-192](TheoremIndex.md#learn-192) · [LEARN-193](TheoremIndex.md#learn-193) | 拒绝等价、提案等价与严格运行投影 |
| [LEARN-194](TheoremIndex.md#learn-194) · [LEARN-195](TheoremIndex.md#learn-195) | 零估计强制停机和估计缺失时扣一轮 |
| [LEARN-196](TheoremIndex.md#learn-196) · [LEARN-197](TheoremIndex.md#learn-197) · [LEARN-198](TheoremIndex.md#learn-198) · [LEARN-199](TheoremIndex.md#learn-199) | 复验、最优值保持、运行存在及带样本的返回值保证 |

<a id="power-regularity"></a>

## P2-03 · 式 (5.4) 与式 (5.21) 何时能作真实求导

原书印刷第 56、62、68 页（PDF 72、78、84）。式 (5.4) 给出幂次和尺度范围。机器人实验允许较小的指数。式 (5.21) 使用学习输出的相对阶及展开 Lie 导数。三处分别涉及参数范围、实际递推层和导数展开。使用时要明确当前论证需要哪一项。

### 1. 参数合法性能够推出什么

令 $a_{p,q}(s)=p\,\operatorname{sgn}(s)|s|^q$，取 $q>0$。这与库中的带符号延拓相同。在非零点该函数局部光滑。若 $p\ne0$，则

$$
a_{p,q}\text{ 在 }0\text{ 可微}\quad\Longleftrightarrow\quad q\ge1.
$$

必要性可看正侧差商 $p\,s^{q-1}$，当 $0<q<1$ 时没有有限极限。充分性包括 $q=1$ 的线性情况。由此 `Online.Valid` 确保每个记录的增益至少全局 $C^1$。从二阶递推到三阶时，早期增益可能需要再次求导。[反例 108](Assumptions.md#power-108)给出了实际相对阶为 3、初值合格且有最优安全回放的失效点。

### 2. 沿递推层分配求导次数

考虑 $m>0$，记 $y=(t,z)$，在 Lean 中增益从 $i=0$ 开始编号，数学符号 $\alpha_{i+1}$ 对应 `gain θ j i`。递推为

$$
\psi_{i+1}(y)=D\psi_i(y)(1,f(z))+\alpha_{i+1}(\psi_i(y)).
$$

对给定时空点，以下是一组可组合的充分条件。

1. 输出 $b$ 在该点为 $C^m$，时空漂移映射为 $C^{m-1}$。
2. 每个 $0\le i<m-1$，令 $k=m-i-1$，要求 $\alpha_{i+1}$ 在实际层值 $\psi_i(y)$ 处为 $C^k$。
3. 从基例 $\psi_0=b$ 开始。若 $\psi_i$ 为 $C^{m-i}$，则其 Fréchet 导数为 $C^k$。代入漂移方向后仍为 $C^k$，增益复合项也为 $C^k$，故 $\psi_{i+1}$ 为 $C^k$。由[归纳定理](../ILeanSafeAutonomyCBF/Learning/PowerChain.lean#L32)可得所有 $i<m$ 的层至少可微。

对带符号幂，[`Online.PowerCondition`](../ILeanSafeAutonomyCBF/Learning/PowerChain.lean#L59)逐层接受下列任一证据，$\psi_i(y)\ne0$、$q_{i+1}>k$ 或 $q_{i+1}$ 为奇自然数。非零点允许一般实指数，奇自然幂的延拓与普通多项式相等。$q>k$ 的证明将增益写成两个截断幂之差，逐次降幂并在零点拼接。一般复合函数可能有抵消，不能把这组充分条件倒过来当作必要条件。

| 阶数 | 需要求导的增益 | 额外核查 |
| --- | --- | --- |
| 1 | 无 | 首层输出能求导。最后增益只取值 |
| 2 | $\alpha_1$ 需一阶 | 合法指数对该项足够 |
| 3 | $\alpha_1$ 需二阶，$\alpha_2$ 需一阶 | 零层上的 $q_1=3/2$ 可能失效。在线性或奇自然幂时可穿过零点 |

对每段轨迹还要检查非负尺度及各低阶输入系数消失。由[沿图像的构造](../ILeanSafeAutonomyCBF/Learning/PowerChain.lean#L88)得到原 `Online.Regular`。若另外有 `Valid` 且所有阶数至多为二，只需提供输出、漂移和低阶输入条件。这里不从 `Valid` 推断相对阶、解的存在性、初值或整段安全。

### 3. 从代数末行到真实导数

若 $m>0$，沿真实闭环解在指定点有 $\psi_{m-1}$ 可微，则递推末行减去最后增益给出了 $\psi_{m-1}$ 沿解的时间导数。在时间集内导数唯一时可写成

$$
R_m(t,x(t),u(t))=\frac{d}{dt}\psi_{m-1}(t,x(t))+
\alpha_m\bigl(\psi_{m-1}(t,x(t))\bigr).
$$

[保持段定理](../ILeanSafeAutonomyCBF/Learning/RowDerivative.lean#L64)使用该段闭区间上的 `HasDerivWithinAt`，切换处各自取本段输入。式 (5.21) 还需核对展开式与递推式相等。`StateClassifier.Regular` 提供相对阶、分项求导、递推层与末行输入系数等条件。[实际变化率判据](../ILeanSafeAutonomyCBF/Learning/RowDerivative.lean#L89)在非负时刻把成员关系改写成控制允许且变化率加增益非负。该判据只解释当前行。要应用定理 5.1，还需原有初始核心、共同控制、目标包含和执行条件。

### 4. 三阶奇点、正阶与零阶对照

- 在[三阶反例](../Tests/Counterexamples/PowerRegularity.lean#L318)中，$q_1=3/2$。当且仅当 $x\ne0$ 时，[逐层幂次测试](../Tests/PowerChain.lean#L49)通过。在起点 $x=0$，时间右差商发散。代数递推与分项展开各自返回 $1$ 和 $1+u$，故 $u=-2$ 是两种测试的区分见证。实际最优保持采用 $u=0$。
- [同一三阶系统](../Tests/PowerChain.lean#L109)改用 $q_1=1$，实际保持末行为 $t+3+u$，从 `Regular` 和整段行条件[推出安全](../Tests/PowerChain.lean#L167)。这说明关键差别来自奇异的求导层。
- [零阶边界](../Tests/RowDerivative.lean#L29)取 $\dot x=-1+u,\ b=x$，在 $x=u=0$ 时，空的幂次检查为真，样本 QP 可行，裸 `jointInputs` 也接受该控制。但 `InitialOK`、`core` 及分类器 `Regular` 分别阻止零阶用法。恢复一阶后[仅 $u=1$ 通过](../Tests/RowDerivative.lean#L50)，从 $x=1$ 保持 $u=0$ 至 $t=1$，[真实导数为 $-1$](../Tests/RowDerivative.lean#L72)。这是辅助边界检查，不另占反例编号。

### 5. 机器人实验中的亚线性幂

保留[原实验参数](../Examples/RobotLearning.lean#L136) $(0.7426,1.9745,1.9148,0.7024)$。最后增益只参与二阶末行的求值。若还要对该增益或末行求导，必须核对其自变量。即使物理净空为 1，在原接近场景的 $v=0.7426$ 处也有 $\psi_1=0$，[整个末行对速度不可微](../Tests/RobotPower.lean#L43)。在净空严格为正且 $\psi_1\ne0$ 的点，固定时间和控制后，[末行关于状态局部光滑](../Tests/RobotPower.lean#L108)。

在实际零输入最优保持 $0\le t\le0.1$ 上，已证明[净空在 19 与 20 之间、$\psi_1\ge145$ 且末行严格为正](../Tests/RobotPower.lean#L125)。因此该段具有实际所需的正则性。在努力代价于非负半轴上以 0 取最小值的条件下，得到[完整一段求解和安全](../Tests/RobotPower.lean#L220)。由于 $q_2<1$，无论选择何种目标或观测模式，该参数都未通过式 (5.4) 的统一筛选，不能作为当前算法 1 的已验参数。上述界只覆盖给定的一段。

### 公开结果与复用

[独立下游](LibraryUsage.md#power-regularity)分别验证一阶静止解与二阶运动解，覆盖闭段端点。

| 索引 | 内容 |
| --- | --- |
| [LEARN-200](TheoremIndex.md#learn-200) · [LEARN-201](TheoremIndex.md#learn-201) · [LEARN-202](TheoremIndex.md#learn-202) · [LEARN-203](TheoremIndex.md#learn-203) | 非零点、奇自然幂、严格高于阶数的幂及局部条件 |
| [LEARN-204](TheoremIndex.md#learn-204) · [LEARN-205](TheoremIndex.md#learn-205) | 合法参数的一阶光滑性与零点可微的充要条件 |
| [LEARN-206](TheoremIndex.md#learn-206) · [LEARN-207](TheoremIndex.md#learn-207) · [LEARN-208](TheoremIndex.md#learn-208) | 一般层递推、实例化、二阶以内的幂次条件 |
| [LEARN-209](TheoremIndex.md#learn-209) · [LEARN-210](TheoremIndex.md#learn-210) | 沿回放的正则证书与低阶推论 |
| [LEARN-211](TheoremIndex.md#learn-211) · [LEARN-212](TheoremIndex.md#learn-212) · [LEARN-213](TheoremIndex.md#learn-213) | 沿实际解求导、导数唯一时的等式与保持段应用 |
| [LEARN-214](TheoremIndex.md#learn-214) · [LEARN-215](TheoremIndex.md#learn-215) · [LEARN-216](TheoremIndex.md#learn-216) | 分类器正阶、零阶排除与式 (5.21) 的实际判据 |

<a id="global-restarts"></a>

## P2-04 · 定义 5.2 的有解条件与定理 5.1 的二阶重启

原书 §5.2.3、印刷第 68 页（PDF 第 84 页）。沿用[定理 5.1 的集合及量词](#theorem51)。固定物理 OCP $P$、时长 $T>0$、反馈 $k$。记 $F$ 为闭环，$D=P.\mathrm{feasibleStarts}$，$B$ 为高阶核心。令 $\mathcal S_F(x)$ 表示 $x$ 是整个 $[0,\infty)$ 上的解。

**从全称保持到实际执行。** [LEARN-067](TheoremIndex.md#learn-067)在正则、联合精确、每个起点高阶初值合格及沿所有对应全局解共同学习行成立时，给出

$$
\forall x,\quad \mathcal S_F(x)\land x(0)\in D\ \Longrightarrow\
\forall t\ge0,\ x(t)\in D.
$$

在这项全称性质下，下列两项等价。

1. 每个 $z\in D$ 都有一条从 $z$ 出发的全局解。这是 [`IsForwardCompleteOn`](../ILeanSafeAutonomyCBF/Dynamics/Continuation.lean#L178) 的完整要求，对后续状态未作限制。
2. 每个 $z\in D$ 都有一条从 $z$ 出发的全局解 $x$，使 $\forall t\ge0,\ \exists y,u,\ P[x(t)].\mathrm{Feasible}(y,u)$。这里 $P[x(t)]$ 只换初态，计划的局部时钟重新从零计起。外层的 $x$ 必须固定，内层 $y,u$ 允许随 $t$ 变化。

正向把不变性应用于选出的全局解，反向只保留轨迹与初值。见 [FEAS-120](TheoremIndex.md#feas-120) 与 [FEAS-121](TheoremIndex.md#feas-121)。即使 $D$ 非空也不能省略有解条件，见[反例 109](Assumptions.md#escape-109)。[DYN-026](TheoremIndex.md#dyn-026)允许由全空间前向完备提供该条件。其逆不成立。对 $\dot x=-x^2$、$D=[0,\infty)$，用 $x(t)=z/(1+zt)$ 证明[域内有解](../Tests/DomainExistence.lean#L24)，用负值段的倒数导数排除负初态的全局解。[直接提取](../Tests/DomainExistence.lean#L65)只需域内证据。

**两种证明路线。**

| 路线 | 独立给出的证据 | Lean 结论 |
| --- | --- | --- |
| 所有解上的学习行 | 证明精确分类与高阶初值，由 [LEARN-217](TheoremIndex.md#learn-217) 得 $B=D$。再分别证明域内有解和全称学习行。 | [LEARN-218](TheoremIndex.md#learn-218) 将定理 5.1 和重启等价式用于同一条解，保留每时刻的高阶核心、共同输入和物理计划。 |
| 从闭段构造一条解 | 只要求接受集包含于 $D$，从 $B$ 中起步。所有 $a\ge0$、$z\in B$ 上都能选出一条 $[a,a+\delta]$ 的闭环解段，逐时满足学习行，$\delta>0$ 统一。 | [LEARN-219](TheoremIndex.md#learn-219) 先用 `core_on` 推出整段含终点仍在 $B$，再由 [DYN-025](TheoremIndex.md#dyn-025) 拼接并保留逐时学习行。无需先假设终点可重启，也不推出非唯一系统的每条解均合格。 |

拼接在同一向量场上进行。前后段在接点状态相同，因此单侧导数相同。归纳保留旧前缀，利用 $\delta>0$ 覆盖任一有限时域。拼接步长与计划时长相互独立。两条路线均只推出可行计划存在，不涉及最优性。

**二阶下游验证。** 取 $\dot q=e^v-q,\ \dot v=u$，$u\in[0,1]$，$b=H=q$，两级恒等增益。$L_g H=0$，$L_g L_f H=e^v>0$，故[相对阶为 2](../integration/Downstream/IntegralDemo/PositivePlant.lean#L73)。$\psi_1=e^v>0$，[末行](../integration/Downstream/IntegralDemo/PositivePlant.lean#L142)为 $e^v(1+u)>0$。对 $k=0$，直接验证

$$
v(t)=v_0,\qquad q(t)=q_0e^{-t}+e^{v_0}(1-e^{-t}).
$$

[显式解](../integration/Downstream/IntegralDemo/PositivePlant.lean#L173)对所有初态全局存在。$q_0\ge0$ 时，截取前 $T$ 秒即可得到物理计划。反向用初始安全条件，独立证明[任意正时长的可行域](../integration/Downstream/IntegralDemo/SecondOrderRestarts.lean#L45)恰为 $\{q\ge0\}$。共同输入在整个平面成立，因此检验学习行时没有提前使用未来可行性。下游分别[调用一般二阶定理](../integration/Downstream/IntegralDemo/SecondOrderRestarts.lean#L59)、[提取新计划](../integration/Downstream/IntegralDemo/SecondOrderRestarts.lean#L65)及[从局部段构造运行](../integration/Downstream/IntegralDemo/SecondOrderRestarts.lean#L114)。两条路线共用同一显式公式的求导证明。拼接时仅取[局部时间段](../integration/Downstream/IntegralDemo/SecondOrderRestarts.lean#L104)，不使用全局解存在结论。参见[使用说明](LibraryUsage.md#global-restarts)。

<a id="continuous-labels"></a>

## P2-05 · 式 (5.20) 的精确标签何时允许连续分数

对应印刷 66–68 页 / PDF 82–84 页。定义 5.1 比较采样 QP 对障碍的判定深度，定义 5.2 讨论实际解上的可行性保持。这里单独检验从可行性标签到式 (5.20) 分数的数学条件。下列等价式属于项目补充。选定标签 $F$ 后再讨论分类，不能仅凭分类结论替换标签来源。

### 恒等特征的全域与受限域判据

在伪度量状态空间 $E$ 上固定目标 $D$ 与比较域 $\Omega$。判定时接受零分。Lean 证明

$$
\bigl[\exists H\in C(E,\mathbb R),\ \forall x\in\Omega,\ (H(x)\ge0 \iff x\in D)\bigr]
\quad\Longleftrightarrow\quad
D\cap\Omega\ \text{在 }\Omega\text{ 中相对闭}.
$$

必要性只需复合分数在比较域上连续。接受集是闭射线 $[0,\infty)$ 的原像。反向取环境闭集 $B$，使得 $B\cap\Omega=D\cap\Omega$，对 $B$ 作下述距离构造即可。即使 $\Omega$ 本身不闭，分数仍定义在整个 $E$ 上。取 $\Omega=E$ 就得到全域充要条件，目标为空时同样成立。

**索引**　[LEARN-220](TheoremIndex.md#learn-220) · [LEARN-221](TheoremIndex.md#learn-221) · [LEARN-227](TheoremIndex.md#learn-227) · [LEARN-228](TheoremIndex.md#learn-228)

### 一般特征的充要条件

设 $z:E\to Z$，其中 $Z$ 是伪度量空间。记比较域内正类和负类的特征集为 $A_+$ 和 $A_-$。[LEARN-043](TheoremIndex.md#learn-043) 的任意函数判据只要求相同特征具有相同标签。若要求 $H$ 在整个 $Z$ 上连续，精确条件加强为

$$
A_-\cap\overline{A_+}=\varnothing.
$$

连续分数在 $A_+$ 上非负，就在其闭包上非负，所以该条件必要。反过来，若 $A_+$ 非空，令 $H(w)=-\operatorname{dist}(w,A_+)$，接受集恰为 $\overline{A_+}$。若 $A_+$ 为空，令 $H\equiv-1$。两种分数均为 1-Lipschitz。由此也证明了存在连续分数与存在 1-Lipschitz 分数等价。这里对 $z$ 不要求连续，不需要正负两类之间有统一的正间隔。

**索引**　[LEARN-222](TheoremIndex.md#learn-222) · [LEARN-223](TheoremIndex.md#learn-223) · [LEARN-224](TheoremIndex.md#learn-224) · [LEARN-225](TheoremIndex.md#learn-225) · [LEARN-226](TheoremIndex.md#learn-226)

[边界用例](../Tests/ContinuousLabels.lean#L19)分别验证正类为空、全体为正和比较域为空。距离构造只保证精确分类。在单点目标 $\{0\}$ 上，$-|x|$ [在零点不可微](../Tests/ContinuousLabels.lean#L39)，但另一个同样精确的分数 $-x^2$ [处处光滑](../Tests/ContinuousLabels.lean#L54)。

### 接入式 (5.21) 与定理 5.1 的限制

正相对阶证书已要求零阶输出可微。因此 `StateClassifier.Regular` 蕴含每个状态分数连续，任意指标族的接受集都是闭集的交，空族时为全空间。若再要求全域精确，目标必须闭。此必要条件不能代替式 (5.21) 的正则性、初始各层条件与共同输入要求。

**索引**　[LEARN-229](TheoremIndex.md#learn-229) · [LEARN-230](TheoremIndex.md#learn-230) · [LEARN-231](TheoremIndex.md#learn-231)

| 检验 | 结果 |
|---|---|
| [反例 110](Assumptions.md#half-open-110) | 物理问题的一秒可行域为 $[0,1)$，若连续复合分数接受全部可行起点，便会误收右端点。故精确正则分数族的存在需要另证。 |
| [保守内域](../Tests/ConservativeScore.lean#L148) | $0<a<1$ 时，$x(a-x)$ 光滑且无误收，但接受域上无统一相对阶，右端点共同输入为空。零输入轨迹从 $a$ 出发立即越域，沿该闭段[可逐时重启的精确阈值](../Tests/ConservativeScore.lean#L139)是 $a<1/2$。 |
| [独立下游](LibraryUsage.md#continuous-labels) | 同一个二阶物理域对位置特征可连续精确分类，对速度特征无法分类。另一个光滑特征能区分标签，但负类特征落入正类特征闭包，故只允许不连续的精确分数。 |

<a id="joint-restarts"></a>

## P2-06 · 式 (5.1) 的共同物理计划与定义 5.2 的固定时域重启

式 (5.1)（印刷 53 / PDF 69）要求在每一时刻满足每条物理约束。定义 5.2 与定理 5.1（印刷 68 / PDF 84）进一步涉及未来的可行性。这里选用固定时长的经典 OCP 解释物理可行性。联合 QP、采样路径和物理可行域各自保留原定义。

### 每次重启共享哪些量

令 $T>0$，$b=(b_j)_{j\in J}$。记 $\mathcal P_T(z,y,v)$ 为[共同物理计划](../ILeanSafeAutonomyCBF/Feasibility/Family.lean#L28)。要求 $y(0)=z$，$y$ 是 $[0,T]$ 上输入为 $v$ 的经典解，并且

$$
\forall s\in[0,T],\quad v(s)\in U\quad\land\quad \forall j\in J,\ b_j(y(s))\ge0.
$$

[物理可行域](../ILeanSafeAutonomyCBF/Feasibility/Family.lean#L33)为 $D_T=\{z\mid \exists y,v,\ \mathcal P_T(z,y,v)\}$。一次计划的状态和输入先于行指标选定。共同计划可以限制到任意子族，每行分别存在的计划却未必能合并。这里不要求行数有限，也不要求常输入。只在讨论剩余时长时允许时长为零。底层谓词使用 `Icc 0 T`，直接调用时应排除负时长，以免区间为空。经典 OCP 的 `T_pos` 已保证正时长。

给定同一个闭环 $k$，定义 5.2 的全称结论等价于对每条从 $D_T$ 出发的全局解 $x$ 有

$$
\forall t\ge0,\ \exists y,v,\ \mathcal P_T(x(t),y,v).
$$

新计划使用局部时间零，起点是实际状态 $x(t)$，时长仍是 $T$。输入可随重启时刻改变，无须等于产生 $x$ 的反馈。若只把原计划在 $t$ 之后的轨迹和输入平移到零，能直接证明的时长为 $T-t$。若要得到实际全局运行，还需[域内有解](#global-restarts)。

**索引**　[FEAS-122](TheoremIndex.md#feas-122) · [FEAS-123](TheoremIndex.md#feas-123) · [FEAS-124](TheoremIndex.md#feas-124) · [FEAS-125](TheoremIndex.md#feas-125) · [FEAS-126](TheoremIndex.md#feas-126)

### 如何复用经典 OCP

若旧输出非负与所有行非负逐点等价，则同一对状态轨迹和输入可双向转换。有限族 $C^1$ 输出可以直接取

$$
B(z)=-\sum_{j\in J}\bigl(\min(0,b_j(z))\bigr)^2.
$$

各项平方非负，故 $B\ge0$ 等价于所有行非负。截断平方在零处的左右导数都为零，导数 $2\min(0,s)$ 连续。由复合与有限求和得到 $B\in C^1$。每个可行点都使 $B$ 取到最大值零，故其 Fréchet 导数为零。式 (5.21) 的学习行和原控制约束仍应分别计算。该编码没有给出相对阶、控制系数或最优控制器的等价性。

`P.withRows b hb` 替换 `P.b`，其余问题数据原样保留。对任意实际起点和任意一对轨迹、输入验证等价，再对见证取存在量词得到相同的可行起点集，最后转移全时域重启结论。

**索引**　[OCP-035](TheoremIndex.md#ocp-035) · [OCP-036](TheoremIndex.md#ocp-036) · [OCP-037](TheoremIndex.md#ocp-037) · [FEAS-127](TheoremIndex.md#feas-127) · [FEAS-128](TheoremIndex.md#feas-128) · [FEAS-129](TheoremIndex.md#feas-129) · [FEAS-130](TheoremIndex.md#feas-130) · [FEAS-131](TheoremIndex.md#feas-131)

### 从定理 5.1 到多行计划

保留[定理 5.1 的修正条件](#theorem51)。若使用精确分类路线，核对的是联合域 $D_T$。在正则性、各层初值及沿解的共同学习输入条件下，可用 [LEARN-067](TheoremIndex.md#learn-067) 取得不变性，再展开每次重启的见证。也可直接调用 [LEARN-218](TheoremIndex.md#learn-218) 后对每个新计划做双向转换。单行标签全部准确无法替代对 $D_T$ 的判定。

| 核查对象 | 验证结果 |
|---|---|
| [反例 111](Assumptions.md#joint-111) | 单行物理标签和单行 QP 标签完全一致。非负初态下联合 QP 的阈值为 $x_0+y_0\ge2$，共同物理计划为 $x_0+y_0\ge2T$，原计划全段逐时重启完整 $T$ 为 $x_0+y_0\ge4T$。 |
| [空族、单行与分段轨迹](../Tests/RowBridge.lean) | 空族仍需动力学和输入合格，单行恢复原问题。对分段合格且满足全部物理行的拼接对，转为经典计划恰好需要内部切换点速度匹配。验证了指令跳变而速度匹配的正例，以及速度不匹配的反例 24。 |
| [双圆盘物理约束](../Tests/RobotRows.lean#L39) | 在物理层用平方距离减 49 表示两盘，另加 $v$ 与 $2-v$。证明原 `FeasibleStart` 与四行共同域等价。沿指定的全局制动轨迹，[每个时刻都有六秒新计划](../Tests/RobotRows.lean#L119)。未由此推出任意起点的闭环不变性或 60 拍 QP 的最优性。 |
| [独立下游](LibraryUsage.md#joint-restarts) | 对二阶系统所有非负象限起点和任意正规划时长，零反馈均有实际全局解，逐时取出一对见证同时满足两行和编码后的经典 OCP。 |

<a id="feedback-rounds"></a>

## P2-07 · 图 5.5 的两轮反馈训练与停止保证

原书 §5.2.4 的图 5.5 及不可行率定义见印刷第 69–70 页（PDF 第 85–86 页）。结合[式 (5.22)](#augmented)、[原有训练协议](#training)及[两种失败率](#stopping-rate)复审。以下中点学习器、测试数据、阈值与推广定理均为项目补充。

### 从抽样到首次停止

沿用[反例 89 的动力学](../Tests/Counterexamples/StateLabels.lean#L25)，$\dot x=-2+u$，$0\le u\le1$，$b=x$，物理与学习行均用单位增益。两轮都调用 `feedbackLabel`，深度为 1，每个保留编号求解一次。原模型的两步窗口不参与本次标签。CLF 可自由松弛，故检验全部硬行是否有共同输入即可。对 $H_a(x)=x-a$，

$$
q_b=x+u-2,\qquad q_a=x+u-a-2.
$$

两行都随 $u$ 增大，先用 $u\le1$ 得到必要条件，再用 $u=1$ 同时满足下界。因此[原问题](../Tests/FeedbackPlant.lean#L28)可行当且仅当 $x\ge1$，[增广问题](../Tests/FeedbackPlant.lean#L40)可行当且仅当 $x\ge\max(1,a+1)$。紧输入与连续目标还给出[最优解存在的同一阈值](../Tests/FeedbackPlant.lean#L64)。标签来自精确数学判据，无需假定数值求解器返回成功。

| 批次 | 编号对应状态 | 判据与保留标签 | 失败 / 调用 | 对照 $\varepsilon=1/3$ |
| --- | --- | --- | --- | --- |
| [下标 0](../Tests/FeedbackRounds.lean#L22) | 0、1、2 对应 0、2、3 | 从空模型起步。均满足初筛，原 QP 给出负、正、正 | $1/3$ | 相等，继续训练 |
| [下标 1](../Tests/FeedbackRounds.lean#L30) | 3、4、5 对应 0、2、3 | 编号 3 未通过 $H_1\ge0$，无调用。编号 4、5 的增广 QP 均为正 | $0/2$ | 严格小于，首次停止 |
| [替代第二轮](../Tests/Counterexamples/FeedbackGeneralization.lean#L92) | 在第二批外增加编号 6 对应 $3/2$ | 保持同一模型，新增状态通过筛选，增广 QP 给出负标签 | $1/3$ | 再次相等，不能停止 |

第一轮[训练编号为 0、1，留出编号为 2](../Tests/FeedbackRounds.lean#L61)。[中点规则](../Tests/FeedbackRounds.lean#L54)仅读取训练观测，要求恰有两个异号样本，负点在左。由 $(0+2)/2=1$ 唯一得到 $H=x-1$。留出的 3 分类正确，准确率为 $1/1$。本例的外部划分谓词核对基数及覆盖，`Split` 核对互斥。跨批编号不同但状态重复，不能据此主张独立同分布、统计无偏或域外准确率。

[两轮运行](../Tests/FeedbackRounds.lean#L150)在同一 `Protocol` 下检查 `Recorded`、`Round` 和 `Run`。首轮未停才触发拟合替换，停止轮无需产生新模型。[首停下标唯一为 1](../Tests/Counterexamples/FeedbackGeneralization.lean#L25)，两轮只有一次模型替换。补抽是对照实验，不属于这条已停止的运行。

[LEARN-232](TheoremIndex.md#learn-232) · [LEARN-233](TheoremIndex.md#learn-233) · [LEARN-234](TheoremIndex.md#learn-234)

### 精确失效区间及保证范围

[反例 112](Assumptions.md#feedback-112)中的分数 $H=x-1$ 对原问题全域精确。通过筛选却无法满足增广硬行的全体原可行点为 $[1,2)$。区间内每一点都未被抽到，其[原标签为正、增广标签为负](../Tests/Counterexamples/FeedbackGeneralization.lean#L62)。两种失败率在这两轮完全相同，问题仍然存在。查准原问题与加入学习行后仍有共同输入是两个命题。

对真实单步记录，调用总数等于保留数 $N$。失败恰好发生在池内、获准且当轮问题不可行的编号上。当 $N>0$ 且 $0<\varepsilon N\le1$ 时，严格停止等价于所有获准抽样均可行。若目标域中每一点都被获准样本命中，结论可逐点转移。[本例直接覆盖](../Tests/Counterexamples/FeedbackGeneralization.lean#L37)的是 $\{2,3\}$。

[LEARN-235](TheoremIndex.md#learn-235) · [LEARN-236](TheoremIndex.md#learn-236) · [LEARN-237](TheoremIndex.md#learn-237) · [LEARN-238](TheoremIndex.md#learn-238)

| 推广路线 | 需补充的证据 | 能够推出的结论 |
| --- | --- | --- |
| 保持模型，收紧部署筛选 | 对该标量族证明 [最小阈值](../Tests/FeedbackPlant.lean#L164) $m\ge\max(1-a,1)$，并要求 $x\ge0$ 且 $H_a\ge m$ | 对 $a=1$，$H\ge1$ 等价于增广可行。只要求 $H>0$ 仍会误收 $3/2$ |
| 有限闭球覆盖 | 中心 $s_i$ 需给出同一个合法输入 $u_i$，使每条物理和学习硬行在球心的值至少为该行 Lipschitz 常数乘半径。目标中的每一点须落在某个球内 | 逐行减去最大变化后仍非负，再逐点选松弛。[状态 3、半径 1、输入 1](../Tests/AugmentedMargin.lean#L29)给出余量 2 和 1，覆盖 $[2,4]$，包括未见点 $5/2$ |
| 闭性与稠密性 | 输入集紧，固定模型、参数和时刻，各硬行关于状态和输入联合连续。目标包含于已证成功集的闭包 | 消去无界松弛后投影闭集，成功集的极限点仍可行。[正例](../Tests/AugmentedMargin.lean#L67)另证整个 $(2,\infty)$ 成功，再补上 2。有限的 $\{2,3\}$ 本身是闭集 |

[LEARN-239](TheoremIndex.md#learn-239) · [LEARN-240](TheoremIndex.md#learn-240) · [LEARN-241](TheoremIndex.md#learn-241) · [LEARN-242](TheoremIndex.md#learn-242)

以上推广只保证当前时刻的点问题可行，不能单凭一次首停推出后继可行、整段安全或统计置信度。参见[下游复用](LibraryUsage.md#feedback-rounds)及[验收记录](Chapter5Remediation.md#p2-07)。

<a id="translated-replay"></a>

## P2-08 · 第 5.2.5 节的增广 QP 与最优回放迁移

原书印刷第 70 页（PDF 第 86 页）讨论同类障碍换位置后如何使用预训练曲面，并指出训练所得曲面可能不唯一。这里研究固定平移 $x\mapsto x+d$ 下的确定性等价。以下充要条件、反例与回放定理均为项目补充。它们不评价未知环境的统计泛化能力。

### 分类器、原始问题与学习行

[原始平移](#translation)给出相同时钟、对应状态处相同的受控向量场，以及整个式 (5.3) 点问题相同，包含目标和松弛。它允许保留控制与松弛、只平移状态。增加式 (5.21) 的学习行后，需要按待迁移的对象分别检查条件。

| 对象 | 条件与适用范围 |
| --- | --- |
| 初筛 | `SameAcceptance` 比较两个接受域。对每个状态 $x$ 和指标 $j$，分类分数满足 $H'_j(x+d)\ge0\iff H_j(x)\ge0$ 即可，零分仍接纳。式 (5.21) 的输入约束另见下文 `RowsAgreeAt`。双方全为一阶时可推出学习初始层对应。高阶需补证其余层。物理初筛也需单独匹配。 |
| 点问题有解 | 固定 $t,x$，在同一原可行域内，分别存在一个满足源学习行、一个满足目标学习行的决策。比较这两个存在命题的真值即可，允许两边都无解。 |
| 逐决策可行性 | 对每一个原可行的 $(u,\delta)$，两侧全部学习行对这个 $u$ 的接纳结果等价。用 [`RowsAgreeAt`](../ILeanSafeAutonomyCBF/Learning/FeedbackTranslation.lean#L49) 表达。只需比较合取，无需逐行数值相等。 |

令 $D$ 表示该点原始 QP 的可行决策集，$L,L'$ 分别是两个对应状态下满足全部学习行的共同输入集。原始平移使 $D$ 可共用。利用[增广可行决策的分解](../ILeanSafeAutonomyCBF/Learning/AugmentedQP.lean#L71)，得到

$$
\{z\in D:z_1\in L\}=\{z\in D:z_1\in L'\}
\quad\Longleftrightarrow\quad
\forall z\in D,\quad z_1\in L\ \Longleftrightarrow\ z_1\in L'.
$$

这里 $z=(u,\delta)$，$z_1=u$。左推右时固定一个原可行决策，消去两边同时满足的原约束。右推左时分开考虑原可行与原不可行决策。若原可行域为空，判据自动成立。即使该域非空，也允许学习行在原本不准执行的输入上不同。[冗余学习行正例](../Tests/TranslationChecks.lean#L77)用 $H=x$ 和 $\widetilde H=x+1$ 检查了这一点。[反例 113 的第二组状态](../Tests/TranslationBoundary.lean#L36)反过来说明，仅保留非空性并不能保留逐决策可行性。

[LEARN-243](TheoremIndex.md#learn-243) · [LEARN-244](TheoremIndex.md#learn-244) · [LEARN-245](TheoremIndex.md#learn-245) · [LEARN-246](TheoremIndex.md#learn-246)

### 最优决策与实际轨迹

[`FeedbackTranslation`](../ILeanSafeAutonomyCBF/Learning/FeedbackTranslation.lean#L78)在原始平移上加入反馈点问题的逐决策等价。首轮两个模型都为空，直接用 `feedback_none`。已有模型时用 `feedback_some`，在所有时刻及对应状态提供上面的判据。全局条件便于复用，单条轨迹不必检验从未访问的点才能比较其每一步。

增广只加入硬行，固定决策的目标保留。对任一给定决策，先转移其可行性，再转移与每个可行竞争决策的代价比较。由此得到全部最优决策的双向对应，并可在存在量词下转移最小值取到性。这一路线沿用整个式 (5.3) 相同这一充分条件。仅保留最优解时，保持可行域与代价次序也足够，不能由本结果反推出数值相等是必要条件。

[LEARN-247](TheoremIndex.md#learn-247) · [LEARN-248](TheoremIndex.md#learn-248) · [LEARN-249](TheoremIndex.md#learn-249) · [LEARN-250](TheoremIndex.md#learn-250) · [LEARN-251](TheoremIndex.md#learn-251) · [LEARN-252](TheoremIndex.md#learn-252)

设试验包含状态轨迹和决策序列。对轨迹逐点加 $d$，决策序列不变。常向量平移不改变导数，时钟和向量场相容，于是每个闭保持段的微分方程及两端点条件都保留。逐拍应用最优性等价，得到[完整窗口双向迁移](../ILeanSafeAutonomyCBF/Learning/TranslatedReplay.lean#L39)。有并列最优输入时，对具体确定性选择器，只要且必须在这条已执行前缀的采样点上选择相同输入，才能保留该前缀。对全体可能前缀，处处相容是一个方便的充分条件。[反例 102 的复验](../Tests/TranslationChecks.lean#L104)保持物理问题和最优解集合不变，改用另一条选择规则就能改变标签。

[LEARN-253](TheoremIndex.md#learn-253) · [LEARN-254](TheoremIndex.md#learn-254) · [LEARN-255](TheoremIndex.md#learn-255)

### 标签、调用次数和训练批次

深度 $n$ 的回放记录由 $k<n$ 个已执行的最优保持段及其后的终端判定组成。平移保持每一段，也保持终端问题的可行与不可行。逆向给目标试验减去 $d$，恢复源试验。因而保留符号 $\ell$ 与实际调用次数 $q=k+1$。负标签的首次失败下标为 $q-1$。正标签要求 $q=n$，最后一次仅检验可行，不能由标签多推一个已执行的保持段。无选择规则时，迁移的是所有可能的 $(\ell,q)$，不预设结果唯一。深度为零时两边都不产生标签。

筛选等价使 `Checked` 和 `Recorded` 双向转移，退样仍不计入调用。`Batch.translate` 只改状态，编号、保留集、标签、调用数均不变，同一阈值下该批的停止判定不变。若要重新训练，还须证明划分与学习器在新坐标下产生对应的模型。

[LEARN-256](TheoremIndex.md#learn-256) · [LEARN-257](TheoremIndex.md#learn-257) · [LEARN-258](TheoremIndex.md#learn-258) · [LEARN-259](TheoremIndex.md#learn-259) · [LEARN-260](TheoremIndex.md#learn-260)

| 回归 | 已核验的结果 |
| --- | --- |
| [零平移负例](../Tests/TranslationChecks.lean#L41) | 反例 92 的同阶版本在 $(1,0)$ 使用 $q$ 和 $q\exp(v)$，接受域与一阶初始层完全一致，原始标签与两种增广标签依次为正、正、负。 |
| [非零平移负例 113](Assumptions.md#translated-113) | 物理平移与初筛成立。对应点 $2\mapsto4$ 的学习行从 $u-1$ 变为 $4u-6$，可行性反转。$4\mapsto6$ 两边可行，最优代价发生变化。 |
| [非零平移正例](../Tests/TranslatedReplay.lean#L192) | 参考位置与障碍同时移动，初态 $(4,0)\mapsto(6,0)$。源位置沿零输入为 $2+2e^{-t}$，学习行是 $p-4+u$。首个保持段后 $p<3$，即使 $u=1$ 也不可行。以 3 次调用为预算，两侧空模型均只出现 $(+1,3)$，已有模型均只出现 $(-1,2)$。该回放预算单独指定。 |
| [独立下游](LibraryUsage.md#translated-replay) | 取 $d=5$，核验两类失败和 60 次正标签。对任意 $d$，另证 P2-07 的中点拟合把分隔点从 1 平移到 $1+d$，保持两轮首停。 |

参考[代码结构](Architecture.md#translated-replay)与[验收台账](Chapter5Remediation.md#p2-08)。

<a id="opposed-rows"></a>

## P2-09 · 第 5.2.6 节中两个圆盘能否共用一次控制？

[反例 114](Assumptions.md#pair-114)给出了同时冲突的情形。在同一个初态，两个单盘问题都有最优解，双盘问题却在第一次调用失败。另有一条持续六秒的物理轨迹始终满足两盘的净空约束。这三个结论使用同一套动力学和输入界。

### 为什么选择这个初态

沿用[第 5.2.6 节](#composite)的几何（印刷第 71–72 页，PDF 第 87–88 页）。[原盘](../Examples/RobotDiskGeometry.lean#L26)圆心为 $(22,28)$ 和 $(31,19)$，间距 $9\sqrt 2$ 介于 12 和 14 之间。半径 6 的原盘分离，加入 1 米安全距离后两个半径 7 的禁入盘相交。项目选取[对称初态](../Examples/RobotDiskPair.lean#L22) $(23.5,20.5,\pi/4,1)$，航向沿两圆心的垂直平分线，输入为 $(\omega,a)$，满足 $|\omega|\le 0.2$、$|a|\le 0.5$。两级增益均取恒等函数。这个初态和增益用于检验推论，未假设它们是原书仿真使用的参数。

记 $R=3\sqrt{2}\sqrt{13}/2$，$n=-2/\sqrt{13}$，$k=3/\sqrt{13}$。两盘初始距离均为 $R$，两个法向速度均为 $n$，转向系数分别为 $-k,+k$。[初始层与相对阶](../Examples/RobotDiskPair.lean#L113)满足

$$
\psi_0=R-7>0,\qquad 0.0938290<\psi_1=R-7+n<0.0938291.
$$

Lean 在单点集上验证了两个障碍的相对阶都是 2。以下计算从[距离函数的二阶导数](../Examples/RobotDiskRows.lean#L85)得到，保留曲率项，并[核对实际 QP 的硬约束](../Examples/RobotDiskPairQP.lean#L34)。令

$$
M=\frac{9}{13R}-k+R-7,\qquad
r_{\pm}(\omega,a)=M+n(a+1/2)\pm k\omega.
$$

### 两个最大值回答不同的问题

| 检验 | 最优值与达到它的输入 | 结论 |
| --- | --- | --- |
| 每次只保留一盘 | [各行最大值](../Examples/RobotDiskPairQP.lean#L49) $M+0.2k\in(0.0734041,0.0734042)$，第一盘用 $(-0.2,-0.5)$，第二盘用 $(0.2,-0.5)$ | 各有严格可行输入。另由[单盘最优解存在性](../Examples/RobotDiskPairQP.lean#L57)得到一次回放的正标签。 |
| 同一输入同时处理两盘 | [较小残差的最大值](../Examples/RobotDiskPairQP.lean#L72) $M\in(-0.0930059,-0.0930058)$，唯一取到它的输入为 $(0,-0.5)$ | 两个残差无法同时非负，故[原联合 QP 不可行](../Examples/RobotDiskPairQP.lean#L95)。 |

这些开区间来自 [Lean 中的有理数界](../Examples/RobotDiskPair.lean#L88)。表中输入最大化相应的残差，单盘 QP 的代价最小化另有证明。关键一步是

$$
\min(r_-,r_+)=M+n(a+1/2)-|k\omega|\le M<0.
$$

把冲突写成转向区间更直观。因为 $n(a+1/2)\le0$，第一盘要求 $\omega\le M/k<0$，第二盘要求 $\omega\ge -M/k>0$。即便在最大制动时，两盘要求的转向方向也相反，角速度绝对值至少为 $-M/k\approx0.11178$ rad/s。制动减弱只会让两个区间离得更远。

CLF 松弛量不出现在这两个硬约束中，叠加学习约束无法扩大可行域。[初筛之前的反馈回放](../Tests/Counterexamples/RobotDiskPair.lean#L41)对任意旧模型和任意正预算都只调用一次，标签为 $-1$。零预算没有判定。取 60 次预算时仍在第一次调用失败。

### 同一起点的六秒物理计划

机器人保持 $\omega=0$，在 $[0,1.5]$ 以 $a=-1/2$ 制动，在 $[1.5,2.5]$ 取 $a=(t-2.5)/2$，此后静止至第 6 秒。[控制连续](../Examples/RobotDiskPairBrake.lean#L41)，[经典解](../Examples/RobotDiskPairBrake.lean#L75)覆盖两个切换点。速度始终在 $[0,1]$，路程 $s(t)$ 单调增加至 $49/48$。对每一盘都有

$$
d_j(t)^2=\frac{81}{2}+(3\sqrt{2}-s(t))^2,\qquad
\min_{0\le t\le6} b_j(t)=\sqrt{\frac{81}{2}+(3\sqrt{2}-49/48)^2}-7>0.133.
$$

[最小值](../Tests/Counterexamples/RobotDiskPair.lean#L64)在停车时取得。两个距离约束及速度上下界由[同一个四行计划](../Tests/Counterexamples/RobotDiskPair.lean#L71)满足，初态也属于经典 OCP 的可行初态集。此处物理任务允许停车，没有终点到达要求。这条连续控制不承担最优回放或零阶保持的证明。

### 何时能恢复共同输入

对一般对称输入盒 $|\omega|\le W,\ |a|\le A$，令 $W,A,k\ge0$、$n\le0$，两行写为 $M+n(a+A)\pm k\omega$。下表中的参数 $M$ 是零转向、最大制动时的残差。

| 可复用结果 | 适用条件和结论 |
| --- | --- |
| [CON-034](TheoremIndex.md#con-034)、[CON-035](TheoremIndex.md#con-035) | 较小残差等于公共部分减去转向项的绝对值。在盒内，公共部分至少等于该绝对值当且仅当该输入同时可行。 |
| [CON-036](TheoremIndex.md#con-036)、[CON-037](TheoremIndex.md#con-037)、[CON-038](TheoremIndex.md#con-038) | 单行最大值为 $M+kW$，联合最大最小值为 $M$。若 $n<0$ 且 $k\ne0$，后者仅在 $(0,-A)$ 取到。 |
| [CON-039](TheoremIndex.md#con-039)、[CON-040](TheoremIndex.md#con-040)、[CON-041](TheoremIndex.md#con-041) | 分别可行等价于 $M+kW\ge0$，共同可行等价于 $M\ge0$，冲突区间恰为 $[-kW,0)$。 |
| [CON-042](TheoremIndex.md#con-042)、[CON-043](TheoremIndex.md#con-043) | 两行同加 $s$ 要求且只要求 $s\ge-M$。保留原残差函数并把加速度界改为 $B\ge0$ 时，精确条件为 $M+(-n)(B-A)\ge0$。 |

代回本例可直接比较两种修改，每次只改变一项。

1. **保留原输入界及第一层单位增益。** 第二层取正线性增益 $g$，每行增加 $(g-1)\psi_1$。[联合可行当且仅当](../Tests/RobotDiskPairGain.lean#L59) $g\ge1-M/\psi_1$，临界值在 $(1.991,1.992)$ 内。等号可行，[$g=2$](../Tests/RobotDiskPairGain.lean#L90) 时 $(0,-0.5)$ 使两行严格为正。此时两行残差均为 $M+\psi_1$，由上面的有理数界可知其值介于 $0.0008231$ 和 $0.0008233$ 之间。
2. **保留两级单位增益。** 对任意非负转向界，[联合可行当且仅当](../Examples/RobotDiskPairQP.lean#L131) $B\ge 1/2-M\sqrt{13}/2$，临界值在 $(0.66766,0.66767)$ 内。只增大转向界始终无效，[临界值和 $B=0.7$](../Tests/Counterexamples/RobotDiskPair.lean#L94) 均可行。这个比较改变了硬件输入盒。

两种判据都只解决当前点的可行性。若直接给硬行加常数，还须重新证明安全含义。证明后续 60 步持续可行需要沿实际选解逐段验证后继条件与采样间安全。参见[下游独立算例](LibraryUsage.md#opposed-rows)与[验收记录](Chapter5Remediation.md#p2-09)。

<a id="braking-loss"></a>

## P2-10 · 两种方案都完成 60 步，学习约束让机器人少走了多远？

第 5.2.6 节图 5.8（印刷第 72 页，PDF 第 88 页）从轨迹对比讨论保守性。这里沿用[反例 101](Assumptions.md#conservative-101)的人工分数和双圆盘模型，固定起点 $(1,28,0,1.5)$、动力学、输入界、物理硬约束、CLF 和代价，比较有无学习约束时的完整闭环回放。没有重训原书的分类器。初审报告第 22 页的数值预测在[反例 115](Assumptions.md#cap-115)中得到严格验证。

| 六秒窗口 | 原始巡航 | 增广 QP，$k=1/4$ |
| --- | ---: | ---: |
| 反馈标签与调用次数 | $(+1,60)$ | $(+1,60)$ |
| 完整保持段 | 60 | 60 |
| 末端横坐标（米） | 10 | $(5.654796,5.654797)$ |
| 实际行驶距离（米） | 9 | $(4.654796,4.654797)$ |
| 末速（米/秒） | 1.5 | $(0.334945,0.334946)$ |
| 加速度平方加权和 $\sum_{i=0}^{59}0.1a_i^2$ | 0 | $(0.268002,0.268003)$ |

每个采样点的速度都严格为正，段内速度在两端点之间线性变化。两条轨迹都沿 $y=28$ 直行，所以本例的横坐标增量就是实际行程。括号内为开区间。增广轨迹少走约 4.3452 米，按原行程 9 米计算的[损失率](../Examples/RobotCapBounds.lean#L107)严格介于 48.28% 和 48.29% 之间。Lean 直接验证最后一行的 60 项加权和。由于每段加速度恒定，该和等于加速度平方的时间积分。它不含 CLF 松弛罚项，也不代表机器人实际电耗。

### 从首步筛选到每一步的唯一最优解

取 $H_k(x,v)=1.5-v-k(x-1)$，沿轴线定义 $H_i=H_k(x_i,v_i)$、$B_i=kv_i-H_i$。两盘保留各自物理行，共用同一学习行。由[实际分类器的导数](../Examples/RobotDiskLearning.lean#L52)，学习约束在零航向时化为 $a_i\le-B_i$。初始 $H_0=0$、$B_0=1.5k$。当 $k=1/4$ 时，首次制动量为 $3/8$。每段长 0.1 秒，取零转向和 $a_i=-B_i$。由[精确样本递推](../Examples/RobotCapSteps.lean#L39)得

$$
\begin{aligned}
x_{i+1}&=x_i+v_i/10-B_i/200,& v_{i+1}&=v_i-B_i/10,\\
H_{i+1}&=0.9H_i+0.005kB_i,& B_{i+1}&=(1-0.105k)B_i+0.1H_i.
\end{aligned}
$$

1. **归纳界。** 对 $0\le k\le1/3$，[非负性与速度界](../Examples/RobotCapInvariant.lean#L23)给出 $H_i,B_i\ge0$、$0<v_i\le1.5$ 以及 $B_i\le kv_i\le1.5k\le0.5$。取 $k=1/4$ 还得到 $0.975v_i\le v_{i+1}\le v_i$。前 60 步内 $x_i\le1+0.15i\le10$。
2. **共同输入。** 在上述区域，[近盘硬行](../Examples/RobotCapQP.lean#L24)的残差为 $15-x_i-2v_i+B_i\ge2$，[远盘硬行](../Examples/RobotDiskRows.lean#L141)由同一制动输入满足。CLF 取最小可用松弛 $\delta_i^*=2(v_i-1.5)(-B_i)+10(v_i-1.5)^2\ge0$。
3. **最优性。** 任何可行竞争决策都要求 $a\le-B_i$。因为 $v_i\le1.5$，更强制动不会降低所需松弛。[代价差下界](../Examples/RobotCapQP.lean#L52)为 $\omega^2+(a+B_i)^2+(\delta-\delta_i^*)^2$。因此 $(0,-B_i,\delta_i^*)$ 是每次增广 QP 的[唯一最优决策](../Examples/RobotCapQP.lean#L85)。这项逐次最优性不包含六秒总成本的全局最优性。

### 闭区间拼接与安全性

[拼接证明](../Examples/RobotCapStitch.lean#L23)把每段常输入解接在同一状态上，再用常输入解的唯一性，证明[任意完整最优回放](../Examples/RobotCapWindow.lean#L33)在每个时刻都遵循上述运动。对于 $s=t-t_i\in[0,0.1]$，

$$
x(t)=x_i+v_i s-B_i s^2/2,\quad v(t)=v_i-B_i s,\quad
H_k(t)=(1-s)H_i+kB_i s^2/2\ge0 .
$$

[段内验证](../Examples/RobotCapWindow.lean#L67)同时覆盖速度界、两盘物理安全、两盘高阶初始层和学习分数。相邻闭区间共用端点，最后一次 QP 之后的保持段一直验证到 $t=6$。[60 次成功标签](../Examples/RobotCapWindow.lean#L51)由完整窗口推出。只知道标签不能代替最后一段的动力学验证。

### 数值界如何进入内核

[整数证书](../Examples/RobotCapBounds.lean#L31)以 $d_i=8\cdot800^i$ 为分母记录位置、分数和制动量，能量分母为 $d_i^2$。先证明[整数递推和实数轨迹一致](../Examples/RobotCapBounds.lean#L52)，再由 Lean 内核精确比较第 60 步的整数乘积。[终点界](../Examples/RobotCapBounds.lean#L100)通过[终点与实际输入记录](../Examples/RobotCapWindow.lean#L114)传回每条最优轨迹。数值界无须假设浮点误差大小。

### 怎样减少保守性

对于本例给定的初态和非负斜率，完整 60 步最优回放存在[当且仅当](../Examples/RobotCapWindow.lean#L44) $k\le1/3$。必要性来自首步加速度界，充分性来自逐段构造。该等价依赖上述模型和时域。对于可行斜率，终点到达 $x=10$ 或加速度能量为零，两者都[等价于 $k=0$](../Tests/Counterexamples/RobotCap.lean#L34)。$k=0$ 可保留巡航，却失去对两个起点的精确分类。

通用的制动递推令 $h>0$、$b_i\ge0$，每段加速度为 $-b_i$。与相同起点和初速的匀速参考比较，得到有向位移损失。通用公式允许速度为负。

$$
x_0+nhv_0-x_n=h^2\sum_{i=0}^{n-1}(n-i-1/2)b_i .
$$

- [SD-045](TheoremIndex.md#sd-045)、[SD-046](TheoremIndex.md#sd-046) 分别给出末速与位移损失。越早制动，后续受影响的保持段越多。
- [SD-047](TheoremIndex.md#sd-047)、[SD-048](TheoremIndex.md#sd-048) 给出速度和位置上界。[SD-049](TheoremIndex.md#sd-049)、[SD-050](TheoremIndex.md#sd-050)、[SD-051](TheoremIndex.md#sd-051) 刻画等位、严格落后与零加速度能量。
- [SD-052](TheoremIndex.md#sd-052) 在 $b_i\le c$ 时给出损失上界 $(nh)^2c/2$。本例 $c=1.5k$，从而 $10-x_{60}\le27k$。给定任意正的行程损失预算 $\varepsilon$（米），[取 $k=\min(1/3,\varepsilon/27)$](../Tests/Counterexamples/RobotCap.lean#L84) 可保持两点分类正确、六秒内安全并保证 $0<10-x_{60}\le\varepsilon$。这是充分选择，没有宣称它是满足预算的最大斜率。

例如允许少走 0.1 米，取 $k=1/270$ 就能保证末端横坐标至少为 9.9 米。代入同一递推作有理数复算得到 $x_{60}\approx9.900732$ 米。这个小数用于说明上界的大小，Lean 中的保证来自上面的通用损失预算定理。

[独立下游的制动时机比较](LibraryUsage.md#braking-loss) · [P2-10 验收](Chapter5Remediation.md#p2-10)

<a id="update"></a>

## 更新方法

每条新增公开结果先按[入库规则](TheoremAdmission.md#chapter-membership)在[章节清单](TheoremChapters.tsv)登记第 5 章归属，再在[索引](TheoremIndex.md#learn-001)登记来源，并在对应小节补齐回链。跨章结果分别核查。详见[P3-01 双删与恢复试验](Chapter5Remediation.md#p3-01)。修改评分窗口、终点检查、估计器或接受规则后，复核[反例记录](Assumptions.md#fit-82)、[使用示例](LibraryUsage.md#learning)及[验收流程](TheoremAdmission.md#verify)。修改分类目标、回放深度、学习输出或重启时域时，另核对[反例 88–91](Assumptions.md#initial-88)和[定理 5.1 的适用条件](#theorem51)。变更反馈标签、筛选或迁移条件时，复核[反例 92–96](Assumptions.md#augmented-92)、[真实 QP 标签](#feedback-replay)与[下游例子](LibraryUsage.md#augmented)。更改复合障碍、保持时域、学习行或目标判据时，核对[反例 97–101](Assumptions.md#horizon-97)和[独立调用](LibraryUsage.md#composite)。

变更选解或采样深度时，应同时复核[同一初态下的选解差异](#replay-choice)和[规则域的单步判定](#regular-depth)。前者固定深度、改变最优回放，后者固定回放语义、改变判定深度。分别用[反例 102](Assumptions.md#choice-102)和[反例 103](Assumptions.md#depth-103)检验。

改变保留集、失败调用的计数或停止阈值时，同时复验[退样统计](../Tests/StoppingRate.lean#L23)、[反例 104](Assumptions.md#rate-104)和[下游的两种判定](LibraryUsage.md#stopping-rate)。

改动采样执行语义时，请分别核对[反例 105](Assumptions.md#hold-105)、[两段运动](../Tests/AugmentedHold.lean#L165)与[终点决策](../integration/Downstream/IntegralDemo/AugmentedHold.lean#L95)。

改动首触、网格或切换时刻的输入约定时，复验[反例 106](Assumptions.md#score-106)、[隐函数调用](../Tests/TransverseEvent.lean#L112)和[无评分分支](../integration/Downstream/IntegralDemo/ActivationScore.lean#L94)。

改动算法 1 的测量、候选选择、回放诊断或停止条件时，核对[反例 107](Assumptions.md#priority-107)、[严格回退正反例](../Tests/SearchRetry.lean)和[先跳过再停止的独立下游](../integration/Downstream/IntegralDemo/SearchPriority.lean#L56)。

变更幂函数延拓、逐层求导或末行展开时，复核[反例 108](Assumptions.md#power-108)、[三阶正例](../Tests/PowerChain.lean#L167)、[零阶对照](../Tests/RowDerivative.lean#L42)和[机器人保持段](../Tests/RobotPower.lean#L220)。

涉及全局解量词时，复核[空真和修正反馈](Assumptions.md#escape-109)、[域内有解的严格弱化](../Tests/DomainExistence.lean)及[二阶物理重启](#global-restarts)。

调整式 (5.20) 的阈值、比较域或特征映射时，复查[反例 110](Assumptions.md#half-open-110)、[空类和单点](../Tests/ContinuousLabels.lean)、[保守内域](../Tests/ConservativeScore.lean)与[下游特征比较](LibraryUsage.md#continuous-labels)。

修改多行约束、局部时钟或重启量词时，复核[反例 111](Assumptions.md#joint-111)、[分段切换](../Tests/RowBridge.lean)、[双圆盘物理接口](../Tests/RobotRows.lean)及[二阶共同重启](LibraryUsage.md#joint-restarts)。

修改划分、拟合、旧模型筛选或反馈标签时，复验[两轮首停](#feedback-rounds)、[补抽对照](../Tests/Counterexamples/FeedbackGeneralization.lean#L114)与[独立下游](LibraryUsage.md#feedback-rounds)。

修改平移、学习行或选解语义时，复验[逐决策充要条件](#translated-replay)、[反例 113](Assumptions.md#translated-113)、[实际最优窗口](../Tests/TranslatedReplay.lean#L177)及[下游中点拟合](LibraryUsage.md#translated-replay)。

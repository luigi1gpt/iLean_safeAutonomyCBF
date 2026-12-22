# 第 5 章逐式核查 · 参数学习与状态可行性

[第 5 章审查整改](Chapter5Remediation.md) · [P1-01 回放与选解](#replay-choice) · [反例 102](Assumptions.md#choice-102) · [P1-02 单步可靠性](#regular-depth) · [反例 103](Assumptions.md#depth-103) · [P1-03 停止与失败率](#stopping-rate) · [反例 104](Assumptions.md#rate-104) · [P1-04 增广最优保持](#augmented-hold) · [反例 105](Assumptions.md#hold-105)

[路线 9a](BookMap.md#step-9a) · [反例 82–87](Assumptions.md#fit-82) · [调用方法](LibraryUsage.md#learning) · [定理索引](TheoremIndex.md#learn-001)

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
| (5.1)，印刷 53 / PDF 69 | [闭时域安全](../ILeanSafeAutonomyCBF/Learning/Online.lean#L135)对每个时刻及每个障碍要求非负。同类型复用参数，每个障碍保留自己的输出和行。 |
| (5.3)，55–56 / 71–72 | [在线问题](../ILeanSafeAutonomyCBF/Learning/Online.lean#L108)共用一个输入和一个 CLF 松弛量，代价为径向控制代价加松弛平方罚。有限障碍、有限输入盒及二次目标时有 QP 表示。紧输入集、连续代价时，存在共同输入即可取得最小值。 |
| (5.4)，56 / 72 | [幂增益](../ILeanSafeAutonomyCBF/Learning/Online.lean#L27)取正系数和至少为 1 的实指数。非负层按原式，负层采用奇延拓。已证有界正半区间 K 类性质及右导数。高阶递推涉及的沿解正则性仍单列。 |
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
| (5.11)，58 / 74 | [链式法则](../ILeanSafeAutonomyCBF/Learning/GuidedStep.lean#L107)要求目标在所用参数处可微。实值函数 D 必须在使用范围代表实际评分。首次等号、唯一评分或有限差分均不自动提供可微性。 |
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
4. [受检版本](../ILeanSafeAutonomyCBF/Learning/ParameterSearch.lean#L76)将两分支的验收统一为域内、实际成功、有真实评分且评分不增。无可用提案时跳过一轮，零估计允许停机，候选未通过验收时保留原记录并停止。预算耗尽返回当前记录。并列最优方向可有不同运行。

[跳过与停机](../Tests/Offline.lean#L91)和[缩步正例](../Tests/Counterexamples/ParameterSearch.lean#L338)均已验证。证明范围是有限轮返回记录的有效性和评分不增，未推断全局收敛、唯一最优参数或训练成功率。

**索引**　[LEARN-033](TheoremIndex.md#learn-033) · [LEARN-034](TheoremIndex.md#learn-034) · [LEARN-035](TheoremIndex.md#learn-035) · [LEARN-036](TheoremIndex.md#learn-036) · [LEARN-037](TheoremIndex.md#learn-037)

<a id="replay"></a>

## 回到同一条实际轨迹

[在线到离线接口](../ILeanSafeAutonomyCBF/Learning/Replay.lean#L42)固定每个参数的执行记录、已完成段数、目标集、评分方式。在每个实际切换时刻采用新输入，在最后一个保持段的右端点读取最后一条旧命令。采样模式只看已执行段的起点。失败前缀可保留观测值，不能借此构造完整执行。对失败前缀的物理真实性需另行核验，如[两段有效前缀](../Tests/Counterexamples/ParameterSearch.lean#L209)。

[返回点定理](../ILeanSafeAutonomyCBF/Learning/Replay.lean#L81)要求同一实验的初始验证记录。目标为全空间时不附加到达要求。再提供正则性和各保持段的逐行损失界即可得到 [闭时域安全](../ILeanSafeAutonomyCBF/Learning/Replay.lean#L91)。[独立下游](../integration/Downstream/IntegralDemo/ParameterSearch.lean#L75)在积分器边界调用上述接口。[反例 87](Assumptions.md#hold-87)给出执行成功但采样间不安全的算例。

**索引**　[LEARN-038](TheoremIndex.md#learn-038) · [LEARN-039](TheoremIndex.md#learn-039) · [LEARN-040](TheoremIndex.md#learn-040) · [LEARN-041](TheoremIndex.md#learn-041)

<a id="robot"></a>

## 第 5.1.5 节机器人与证据边界

| 印刷页 / PDF 页 | 对应内容 | 验证范围 |
| --- | --- | --- |
| 61 / 77 | (5.13)–(5.14) | [四维动力学](../Examples/RobotLearning.lean#L40)、[能量积分和终端位置罚](../Examples/RobotLearning.lean#L59)，取书中终端权重 1。 |
| 62 / 78 | (5.15)–(5.18) | [目标左侧的参考匹配](../Examples/RobotLearning.lean#L64)、[圆形障碍距离](../Examples/RobotLearning.lean#L77)、速度及输入界。[直线校准](../Examples/RobotLearning.lean#L88)检验给定解。未从参考匹配断言全局到达。 |
| 62–63 / 78–79 | 实验参数、(5.19) | [书中学习参数](../Examples/RobotLearning.lean#L136)满足实验采样域，第二指数小于 1。[七次多项式核](../Examples/RobotLearning.lean#L145)光滑。已核实[零点的 Lipschitz 问题](../Examples/RobotLearning.lean#L157)及正下界修正。 |
| 62–63 / 78–79 | 训练场景与换初态 | 沿用原训练初态，另取目标偏移 0 和跟踪函数 $θ^2+(v-2)^2$，证明[一步 0.1 秒的可行最优控制和安全](../Tests/RobotLearning.lean#L44)。同一组参数换初态即可能失效，见[反例 86](Assumptions.md#robot-86)。 |

在机器人算例中，速度界作为轨迹的状态约束核对。输入类型为实数对，Lean 的乘积范数为最大范数。一步结果适用于在零处取最小值的径向代价。(5.14) 的欧氏能量积分单独计算，一步最优不推出积分最优。

注记 5.1 的复杂度、表 5.1 的训练统计、图 5.2 的搜索路径、图 5.3 与表 5.2 的规划比较和文中引用的环境实验属于算法或数值材料。这里没有复现 MATLAB 训练、探测器、地图或规划器性能，没有用统计精度代替执行证明。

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
| [给定解全程可行](../ILeanSafeAutonomyCBF/Learning/CertifiedRegion.lean#L159) | 从 $B$ 出发，逐时共同控制及 $B\subseteq A\subseteq D$。不要求零假阴性。此时也可直接[取得 OCP 重启见证](../ILeanSafeAutonomyCBF/Learning/CertifiedRegion.lean#L210)。 |
| [所有可行初态都保持可行](../ILeanSafeAutonomyCBF/Learning/CertifiedRegion.lean#L182) | $A=D$，每个可行起点满足其余各层初值，每条相应解上共同控制始终合格。也可直接验证 $D=B$，或对同一闭环用多个不变子集覆盖 $D$。 |
| [一阶情形](../ILeanSafeAutonomyCBF/Learning/CertifiedRegion.lean#L198) | 各阶为 1 时 $A=B$，全域精确及逐时选控即可恢复初始分数判据。仍需正则性证书。 |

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

分母为零时不定义比率。图 5.5 的停止条件是 $r<\varepsilon$，相等时继续。[计数测试](../Tests/FeedbackTraining.lean#L47)中两条保留样本共三次求解，一条失败，故 $1/3<2/5<1/2$，误用样本数作分母会改变决策。若 $0<\varepsilon\sum q_i\le1$，达标等价于本批零失败。多步回放的两种分母、精确换算和模型存在条件见[整改 P1-03](#stopping-rate)。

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

[反例 96](Assumptions.md#transfer-96)同步平移障碍和初始绝对位置，保持相对特征及动力学参考点不变，得到相反的真实标签。[正例](../Tests/Generalization.lean#L52)同步平移动力学中的参考位置，连同[完整执行](../Tests/Generalization.lean#L120)一起迁移。这是充分条件。仅迁移单步标签时未必需要完整点问题相等。新增其他障碍或学习行时，必须再次核对共同输入与相应模型。

**注 5.3 的界限。** 参数搜索固定增益后仍要检查具体初值和执行。采样学习可以改变判定深度，代价是新硬行可能排除原有最优解，甚至排除全部控制。这里用[反例 92 的严格代价上升](../Tests/Counterexamples/AugmentedQP.lean#L208)量化这种保守性。未把注中的经验判断提升为普遍性能排序，也未实现神经网络训练或可微求解器。

[LEARN-101](TheoremIndex.md#learn-101) · [LEARN-102](TheoremIndex.md#learn-102) · [LEARN-103](TheoremIndex.md#learn-103) · [LEARN-104](TheoremIndex.md#learn-104) · [LEARN-105](TheoremIndex.md#learn-105)

### 本阶段验收

相对 `ca675b1`，本阶段增加四个主库模块、七个测试模块和一个独立下游模块。新增 LEARN-070–105 及反例 92–96。主库和总入口 129 个模块、示例 63 个、测试 193 个，共 385 个模块、8,674 个声明（含生成项）通过公理审计。684 条公开定理与引理通过索引、总入口与历史指纹核查。

`lake build`、`lake build Checks` 和 `lake test` 通过。核对开发提交、稳定标签和只追加的索引历史。[独立下游](../integration/Downstream/IntegralDemo/AugmentedQP.lean)通过本地路径依赖构建。`leanchecker` 重放主工程 385 个模块和下游 19 个模块，逐一核对源码路径，无遗漏或陈旧模块。路线、双向索引与模块图纳入本地文档验收。

本次只做本地验证。项目版本配置保持 `0.4.0`，新接口尚未随正式版本发布。

<a id="composite"></a>

## 第 5.2.6 节 · 双圆盘机器人控制

以 [v0.4.0](Release.md#v0-4-0) 为稳定基线，以 [a055996](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/a05599693117dc3c9390362e512c87a08ff35d30) 为开发基线。原书印刷第 71–72 页（PDF 第 87–88 页），参数回查第 5.1.5 节印刷第 61–63 页（PDF 第 77–79 页）。本节没有新增编号定理。下文的充要条件、反例与补充假设由项目提出。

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

10. **在同一状态比较两个问题。** 选取[构造分数](../Examples/RobotDiskLearning.lean#L23) $H_k=1.5-v-k(x-1)$，两盘索引共享同一约束，重复要求等价于[单条学习行](../Examples/RobotDiskLearning.lean#L52) $-a-kv\cos\theta+H_k\ge0$。该输出[处处相对阶为 1](../Examples/RobotDiskLearning.lean#L38)。在 $(1,28,0,1.5)$ 处，$H_k=0$。固定 $k\ge0$ 后，首步增广 QP 可行当且仅当 $k\le1/3$，可行时[最优决策](../Examples/RobotDiskLearning.lean#L99)可以取 $(0,-1.5k,0)$，代价为 $(1.5k)^2$。[反例 101](Assumptions.md#conservative-101)展示拟合正确而代价严格增加、甚至无解的两种情形。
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

<a id="update"></a>

## 更新方法

每条新增公开结果在[索引](TheoremIndex.md#learn-001)登记来源和本节回链。修改评分窗口、终点检查、估计器或接受规则后，复核[反例记录](Assumptions.md#fit-82)、[使用示例](LibraryUsage.md#learning)及[验收流程](TheoremAdmission.md#verify)。修改分类目标、回放深度、学习输出或重启时域时，另核对[反例 88–91](Assumptions.md#initial-88)和[定理 5.1 的适用条件](#theorem51)。变更反馈标签、筛选或迁移条件时，复核[反例 92–96](Assumptions.md#augmented-92)、[真实 QP 标签](#feedback-replay)与[下游例子](LibraryUsage.md#augmented)。更改复合障碍、保持时域、学习行或目标判据时，核对[反例 97–101](Assumptions.md#horizon-97)和[独立调用](LibraryUsage.md#composite)。

变更选解或采样深度时，应同时复核[同一初态下的选解差异](#replay-choice)和[规则域的单步判定](#regular-depth)。前者固定深度、改变最优回放，后者固定回放语义、改变判定深度。分别用[反例 102](Assumptions.md#choice-102)和[反例 103](Assumptions.md#depth-103)检验。

改变保留集、失败调用的计数或停止阈值时，同时复验[退样统计](../Tests/StoppingRate.lean#L23)、[反例 104](Assumptions.md#rate-104)和[下游的两种判定](LibraryUsage.md#stopping-rate)。

改动采样执行语义时，请分别核对[反例 105](Assumptions.md#hold-105)、[两段运动](../Tests/AugmentedHold.lean#L165)与[终点决策](../integration/Downstream/IntegralDemo/AugmentedHold.lean#L95)。

# 第 5 章逐式核查 · 参数学习与状态可行性

[路线 9a](BookMap.md#step-9a) · [反例 82–87](Assumptions.md#fit-82) · [调用方法](LibraryUsage.md#learning) · [定理索引](TheoremIndex.md#learn-001)

[状态标签与定义 5.1](#state-labels) · [定义 5.2](#def52) · [式 (5.20)](#score52) · [式 (5.21)](#row52) · [定理 5.1 条件版](#theorem51)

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

稳定基线为 [v0.4.0](Release.md#v0-4-0)，开发基线为 [a5aa4f5](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/a5aa4f5f1909edd69419d77811f80a1479faad60)。范围为印刷第 65–68 页（PDF 第 81–84 页），止于定理 5.1 及证明后的精度讨论。LEARN-042–069 覆盖这一部分。后续增广优化问题、反馈训练和机器人实验仍待研究。

**结论**　对所有可行初态的前向不变性，需要说明这些初态如何进入保持性证明。只检查分类分数非负在二阶时可能失效，即使分类完全准确、控制器全局 Lipschitz 且每个初态都有全局解。[反例 90](Assumptions.md#ocp-90)把真实有限时域 OCP 的可行性与准确分类逐点对齐，并证明一次完整执行结束时仍可能无法重启。

<a id="state-labels"></a>

### 定义 5.1、状态采样和标签

| 原书位置（印刷 / PDF） | 形式化解释与检验 |
| --- | --- |
| §5.2.1、定义 5.1、图 5.4（65–66 / 81–82） | [不安全集](../ILeanSafeAutonomyCBF/Learning/StateLabels.lean#L66)由原输出严格为负定义。固定动力学、代价、参数、采样时钟和正的决策数，逐一[隔离障碍](../ILeanSafeAutonomyCBF/Learning/StateLabels.lean#L69)。在非空的 OCP 可行初态比较域上，成功路径的存在性恒定即[规则](../ILeanSafeAutonomyCBF/Learning/StateLabels.lean#L108)，真值不同的两个起点见证[非规则](../ILeanSafeAutonomyCBF/Learning/StateLabels.lean#L113)。图中形状是动机，形状本身不能完成证明。 |
| §5.2.2（66–67 / 82–83） | 每个时域分别定义可行状态集。比较域由调用者指定并另证属于原 OCP 可行域，例如[时域为 1/2 的见证](../Tests/Counterexamples/StateLabels.lean#L70)。规则性允许常假。推广正结论要有至少一个成功起点。 |
| §5.2.3、注记 5.2（67–68 / 83–84） | [采样深度](../ILeanSafeAutonomyCBF/Learning/StateLabels.lean#L119)对规则障碍取一次，对非规则障碍取大于一次的有限窗口。判断规则性时的比较时域先固定，避免循环定义。[相对坐标](../ILeanSafeAutonomyCBF/Learning/StateLabels.lean#L23)保留其他状态分量。同特征须有同一标签才能被任意确定性函数精确表示。 |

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

<a id="update"></a>

## 更新方法

每条新增公开结果在[索引](TheoremIndex.md#learn-001)登记来源和本节回链。修改评分窗口、终点检查、估计器或接受规则后，复核[反例记录](Assumptions.md#fit-82)、[使用示例](LibraryUsage.md#learning)及[验收流程](TheoremAdmission.md#verify)。修改分类目标、回放深度、学习输出或重启时域时，另核对[反例 88–91](Assumptions.md#initial-88)和[定理 5.1 的适用条件](#theorem51)。

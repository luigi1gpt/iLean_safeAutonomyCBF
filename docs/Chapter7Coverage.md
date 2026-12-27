# 第 7 章逐式核查 · 未知动力学与事件触发控制

[路线 11](BookMap.md#step-11) · [第 7.2.1 节](#event721) · [反例 146](Assumptions.md#vector-trigger-146) · [重置](#reset721) · [本批复验](#verify721) · [相对阶接口](Architecture.md#model-matching) · [反例 145](Assumptions.md#coordinate-145) · [独立下游](LibraryUsage.md#model-matching) · [复验方法](#verification) · [维护规则](#update)

**当前范围**　第 7.1 节及第 7.2.1 节基础部分共 38 条主库结论。稳定基线为 [v0.6.0](Release.md#v0-6-0)。本批基于 [`918a4d3`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/918a4d36e02fb34097ffe6f4e717a1393521013f)，新增 27 条，证明到单段误差界为止。定理 7.1–7.2 均未开展。

## 第 7.1 节 · 真实系统与仿射模型

书页 95–96，PDF 第 111–112 页。该批基于 [`3ba2c29`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/3ba2c2923894f302b22d65ed81d0e0575258a650)，收录 11 条主库结论。

| 原书对象 | 本次处理 | 证明边界 |
| --- | --- | --- |
| 假设 7.1 及脚注 | [真实系统的坐标相对阶表](#coordinates) | 表是外部给定的数据。验证它对真实动力学成立，不从传感器数据识别阶数。 |
| OCP-U | [核查目标和约束](#ocpu) | 本节仅明确数学任务，未构造最优控制器。 |
| 式 (7.1) 与第 1 步 | [仿射模型及共同输入](#joint) · [安全函数匹配](#matching) | 仿射性只施加于模型。坐标表相同不足以保证安全输出同阶。 |
| 第 2–4 步 | [一阶误差展开、触发与重置](#event721)已推进 | 尚未证明真实轨迹安全、可行性或代价最优性。 |

<a id="coordinates"></a>

## 从真实系统的坐标表读出什么

原书假设已知真实动力学下每个状态分量的相对阶。令真实场为 $F(x,u)$，状态空间为 $E$。在 Lean 中，$F$ 是对证明者任意给定的函数，控制器不因这一定义获得 $F$ 的数值实现。[`KnownCoordinateDegrees`](../ILeanSafeAutonomyCBF/Dynamics/ModelMatching.lean#L26) 使用有限、非空索引集以及连续线性坐标 $c_i$。要求 $x\mapsto(c_i(x))_i$ 为双射，排除只选部分状态、遗漏其他分量的情形。相对阶表 $d$ 独立给定，要求每个 $c_i$ 在非空指定域 $D$ 都有阶 $d_i>0$。

### 项目的非仿射解释

脚注指向定义 3.1。为避免把未知的真实场预先限定为控制仿射，项目将“输入首次显式出现”解释为相对于整个输入空间的**非恒定依赖**。写

$$
R_F h(z,u)=Dh(z)[F(z,u)],\qquad
h_0=b,\qquad h_{i+1}(z)=R_F h_i(z,0).
$$

[`HasInputDegreeOn`](../ILeanSafeAutonomyCBF/Dynamics/InputDegree.lean#L41) 要求 $h_0,\ldots,h_{m-1}$ 在 $D$ 每点可微。对每个 $z\in D$，当 $i+1<m$ 时所有输入的速率均等于零输入速率。当 $i=m-1$ 时存在某个输入使二者相异。见证可随状态改变。零输入只作比较基准，不要求可执行。本定义不要求对输入求导，也不保证在给定受限输入集内能观察到差异。

| 结论 | 证据 |
| --- | --- |
| 相同场、输出和非空域上的阶唯一，整张坐标表也唯一 | [MDL-001](TheoremIndex.md#mdl-001) · [MDL-006](TheoremIndex.md#mdl-006) · [坐标表测试](../Tests/UnknownPlant.lean#L27) |
| 若给定解全段留在 $D$ 且时间集合具有唯一导数，则低阶导数等于参考链，首个含输入的导数使用实际 $u(t)$ | [MDL-002](TheoremIndex.md#mdl-002) · [MDL-003](TheoremIndex.md#mdl-003) · [非仿射轨迹测试](../Tests/UnknownPlant.lean#L58) |
| 对仿射场 $f+gu$，参考链为漂移 Lie 导数链，证书与第 3 章定义等价 | [MDL-004](TheoremIndex.md#mdl-004) · [MDL-005](TheoremIndex.md#mdl-005) |

非仿射解释属于项目推广。沿解结论明确要求给定解以及驻域条件，未推断解的存在或全时延拓。

<a id="matching"></a>

## 为什么需要单独检查安全函数

[`CoordinatesMatch`](../ILeanSafeAutonomyCBF/Dynamics/ModelMatching.lean#L45) 在假设 7.1 之外要求仿射模型的完整坐标表也为 $d$。[`MatchesOutput`](../ILeanSafeAutonomyCBF/Dynamics/ModelMatching.lean#L51) 直接要求 $b$ 在真实域 $D$ 和模型域 $B$ 都为同一正阶 $m$。原书第 1 步要求匹配的是安全约束的阶。若 $b=c_i$，可以用 [MDL-007](TheoremIndex.md#mdl-007) 取出对应证书。对一般 $b$，组合时输入项可能抵消。

**[反例 145](Assumptions.md#coordinate-145)**　取 $F_a(z,u)=(z_2+au,u)$ 和 $b(z)=z_1-z_2$。真实系统取 $a=1$，模型取 $a=2$。两张坐标表均为 $(1,1)$。输出的一阶输入项为 $(a-1)u$，真实系统中它消失，模型中保留。真实二阶而模型一阶。[汇总证明](../Tests/Counterexamples/CoordinateDegree.lean#L144)排除了所有可能的共同阶数。在这一族中，保持第二个输入系数为 1 时，[输出同阶当且仅当 $a=1$](../Tests/Counterexamples/CoordinateDegree.lean#L154)。这个参数条件只适用于该族。

### 三种核对方法

1. **已知真实输出的阶，检查模型各行。** 给定真实侧 $m$ 阶证书、模型非空域及模型链所需可微性，[MDL-008](TheoremIndex.md#mdl-008) 给出充要条件。对每个 $i<m$ 和 $z\in B$，$L_{g_a} L_{f_a}^{i} b(z)\ne 0$ 当且仅当 $i+1=m$。这允许模型漂移不同。[位置输出测试](../Tests/UnknownPlant.lean#L34)直接验算两行。
2. **需要同时迁移多个输出，检查速度集合。** 若在整个状态空间 $F(z,0)=f_a(z)$，且在共同域 $D$ 上逐点有

   $$
   \{F(z,u):u\in U\}=\{f_a(z)+g_a(z)u:u\in U\},
   $$

   则 [MDL-009](TheoremIndex.md#mdl-009) 把每个已有的真实输出证书迁移到模型。这里 $U$ 表示环境输入空间。第一项保证全空间参考链相同，从而可在域边界使用相同导数。第二项保证同一线性泛函在两组速度上的取值同时恒定或同时非恒定。两侧实现同一个速度的输入可以不同。
3. **真实系统也为仿射时，检查漂移和输入像。** 若两漂移函数相等，两个输入矩阵在共同域上逐点具有相同的像空间，则 [MDL-010](TheoremIndex.md#mdl-010) 给出同阶保证。此条件不要求矩阵相等，也不推出两套受限输入的效果相同。

**非仿射正例**　[真实加速度](../Examples/UnknownPlant.lean#L22)为 $u^3$，[三点取值证明](../Examples/UnknownPlant.lean#L25)排除任意仿射表示。模型加速度为 $u$。两者在零输入时速度场相同，实数立方映射满射，故[速度集合相等](../Examples/UnknownPlant.lean#L116)。已分别验证[速度一阶](../Examples/UnknownPlant.lean#L101)、[位置二阶](../Examples/UnknownPlant.lean#L104)，并对[任意已获证输出](../Examples/UnknownPlant.lean#L129)应用充分条件。

<a id="joint"></a>

## 式 (7.1) 与同一输入

对一组固定的模型参数，用既有 `ControlAffineSystem E U` 表示模型。其漂移和增益具有库要求的局部 Lipschitz 性，允许输入集为闭集。式 (7.1) 后的文字将漂移的值域写作 $\mathbb R$，但状态有 $n$ 个分量。按方程的向量加法，[`field`](../ILeanSafeAutonomyCBF/Dynamics/InputDegree.lean#L102) 取 $f_a:E\to E$ 和 $g_a:E\to(U\to_L E)$，其中每个 $g_a(z)$ 是连续线性映射。

$$
\dot x(t)=F(x(t),u(t)),\qquad
\dot{\bar x}(t)=f_a(\bar x(t))+g_a(\bar x(t))u(t).
$$

[`IsJointRunOn`](../ILeanSafeAutonomyCBF/Dynamics/ModelMatching.lean#L133) 的两条给定解共用同一个输入信号，允许集统一取模型记录的输入集。它不假设状态相同。给出两条解分别驻域及时间集合导数唯一的证据后，[MDL-011](TheoremIndex.md#mdl-011) 同时给出两条输出的第 $m$ 阶实际导数。

**独立下游**　取 $\dot p=v,\ \dot v=a u$，允许输入 $0\le u\le1$。真实侧 $a=1$，模型侧 $a=-2$。初态均为零并取 $u=1$，两条路径分别为 $(t^2/2,t)$ 和 $(-t^2,-2t)$。[共同执行](../integration/Downstream/IntegralDemo/ModelMatching.lean#L120)及[导数结论](../integration/Downstream/IntegralDemo/ModelMatching.lean#L125)覆盖 $t\ge0$。位置均为二阶，实际加速度却分别为 $1$ 和 $-2$。因此同阶不能用作误差界或轨迹相等的证明。

<a id="ocpu"></a>

## OCP-U 的核查范围

原书沿用式 (2.17) 的代价以及式 (2.18)–(2.19) 的安全和输入约束。可行性要在真实系统的实际轨迹上逐时检验。第 2 章的 [`OCP`](../ILeanSafeAutonomyCBF/OptimalControl/Problem.lean#L25) 固定了控制仿射系统。[可行性](../ILeanSafeAutonomyCBF/OptimalControl/Problem.lean#L61)和[最优性](../ILeanSafeAutonomyCBF/OptimalControl/Problem.lean#L68)分别要求真实过程满足约束，以及代价可积且不大于所有合格竞争过程。此处核对了问题陈述，未把仿射模型上的可行性或最优性转移给未知系统，也未将非仿射场直接代入该结构。

<a id="verification"></a>

## 如何单独复验第 7.1 节

在开发工作区的根目录依次运行以下命令。第一条构建反例及参数族的充要条件，第二条检查非仿射正例和沿解导数，第三条在独立 Lake 项目中只通过主库总入口调用本节结果。

```powershell
lake --no-cache build Tests.Counterexamples.CoordinateDegree
lake --no-cache build Tests.UnknownPlant
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.ModelMatching
```

第 7.1 节开发时还在空白 Lake 项目中仅复制[下游算例](../integration/Downstream/IntegralDemo/ModelMatching.lean)，以本地路径引用开发工作区，重新生成依赖清单并完成构建与内核重放。正式标签 `v0.6.0` 不含第 7.1 节接口。复核历史结果和全部反例时，按[全库验证步骤](../README.md#本地验证)运行。

<a id="event721"></a>

## 第 7.2.1 节基础部分 · 一个事件区间内究竟保证了什么

书页 97–102，PDF 第 113–118 页。图 7.1 中，真实系统和模型共用同一个求解所得的控制。每一段都从重置后的状态出发，固定该段的模型和输入，直到首次触界或给定时域结束。任一监测分量达到阈值即触发。**只要起点严格达标且监测量连续，三组监测量在首次触界之前严格达标，在重置前的终点仍满足闭界。** 这个结论只约束误差、速差和模型位移。要证明真实安全函数非负，还需要另外的控制约束。

| 原书位置 | 已核查内容 | 本次边界 |
| --- | --- | --- |
| (7.2)–(7.6) | [状态重建、段内导数和 CBF 展开](#error721) | 需要已给定的共同解和实际速差。 |
| (7.7)–(7.8) | [与第 2 章目标、松弛 CLF 行的对应](#objective721) | 核对积分及模型侧约束，未求解 QP。 |
| (7.9)–(7.11) | [误差界与状态盒](#hold721) | 位移界与驻域条件分别检查。 |
| (7.12)–(7.17)、备注 7.1、定理 7.1 | 后续的一阶控制约束与安全证明 | 本次未形式化极值或推导区间安全。 |
| (7.18) | [两种等号语义](#trigger721)与[反例 146](Assumptions.md#vector-trigger-146) | 监测连续时间的精确首次触界。 |
| (7.19)–(7.20)、算法 1 | [状态同步、漂移修正与新输入](#reset721)及[单段调用](#hold721) | 未形式化求解器、带容差的事件检测、测量不确定性或多段无聚积。 |

<a id="error721"></a>

### (7.2)–(7.6) · 在真实状态处求输出微分

记 $y=\bar x$，真实场为 $F$，模型为 $A(y,u)=f_a(y)+g_a(y)u$。对 `IsJointRunOn` 给出的同一输入和两条解，

$$
e=x-y,\qquad x=y+e,\qquad d=F(x,u)-A(y,u)=\dot e .
$$

[EVT-001](TheoremIndex.md#evt-001) 重建状态。[EVT-003](TheoremIndex.md#evt-003) 证明速度差给出段内导数，[EVT-004](TheoremIndex.md#evt-004) 在时间集有唯一导数时给出 `derivWithin` 等式。对给定段的端点使用该段的单侧信息，重置处不要求误差函数跨段连续。

[EVT-002](TheoremIndex.md#evt-002) 对 $b(y+e)$ 用链式法则。两个方向都在 $y+e=x$ 处计算。于是式 (7.6) 的[四项表达式](../ILeanSafeAutonomyCBF/EventDriven/Error.lean#L63)为

$$
Db(x)[f_a(y)] + Db(x)[g_a(y)u] + Db(x)[d] + \alpha_1(b(x)).
$$

[EVT-005](TheoremIndex.md#evt-005) 将其化为 $Db(x)[F(x,u)]+\alpha_1(b(x))$。这个代数恒等式不需要假设真实输入律仿射。要解释为沿解不等式，另需 $b$ 在 $x$ 处可微。[EVT-006](TheoremIndex.md#evt-006) 由此得到式 (7.5) 和式 (7.6) 的逐点等价。导数展开本身不依赖相对阶，使用一阶控制设计时仍应另验[真实输出与模型同阶](#matching)。

[非仿射轨迹测试](../Tests/ModelError.lean#L33)沿用加速度 $u^3$ 和 $u$，令 $u=2$。[实际误差导数](../Tests/ModelError.lean#L44)为 $(6t,6)$，可分别验证[速度约束](../Tests/ModelError.lean#L63)和[非线性输出的四项和](../Tests/ModelError.lean#L74)。

<a id="objective721"></a>

### (7.7)–(7.8) · 目标与模型侧约束

当原运行代价为控制范数的平方，[积分及可积性](../Tests/EventObjective.lean#L27)均与第 2 章已有接口一致。书中要求 $p>0$，这使[非零松弛严格增加瞬时代价](../Tests/EventObjective.lean#L35)。在实内积空间取恒等二次型，得到[目标函数](../Tests/EventObjective.lean#L42) $V(y)=\|y-K\|^2$，它在目标点也[连续可微](../Tests/EventObjective.lean#L49)。式 (7.8) 的 Lie 导数行在给定共同解且时间集具有唯一导数时等价于[模型轨迹的松弛微分不等式](../Tests/EventObjective.lean#L57)。此处不把模型的 CLF 性质转移到真实系统。

<a id="trigger721"></a>

### (7.18) · 分量触界和首次时刻

[监测量](../ILeanSafeAutonomyCBF/EventDriven/Trigger.lean#L37)由三组实值轨迹及各自半径组成。它们是 $e_i,\dot e_i,y_i-y_i(a)$ 和 $w_i,\nu_i,s_i$，其中 $a$ 是本段起点。原书给出分量不等式和三种事件，但式 (7.18) 使用向量等号。项目将两种读法分开。

- [整组等号](../ILeanSafeAutonomyCBF/EventDriven/Trigger.lean#L54)要求其中一组的所有分量同时达到各自阈值。
- [分量触界](../ILeanSafeAutonomyCBF/EventDriven/Trigger.lean#L50)要求三组中存在一个分量达到阈值。它对应盒子的任一面，符合分量界的监测目的。

在非空坐标族上，前者推出后者 [EVT-009](TheoremIndex.md#evt-009)。[反例 146](../Tests/Counterexamples/VectorTrigger.lean#L193)中两种首次时刻分别为 $2$ 和 $1/2$。该样本检验触发语义，未对定理 7.1 的完整假设作出结论。

[`FirstAfter P a b`](../ILeanSafeAutonomyCBF/EventDriven/Trigger.lean#L25) 要求 $a<b$，在 $b$ 处发生事件，且 $(a,b)$ 内没有更早事件。它不对空集或没有最小元的集合强行取最小值。下表中 EVT-010 至 EVT-015 都要求起点严格处于盒内，三组监测量在相应的闭段或时间射线上逐分量连续。

| 问题 | 精确结论 |
| --- | --- |
| 首次时间能否有两个值 | [EVT-007](TheoremIndex.md#evt-007) 给出唯一性。有限坐标、初值严格达标、各量在闭段连续且有后继触界时，[EVT-014](TheoremIndex.md#evt-014) 由有限个闭集合的并和时间段的紧致性得到最小元。 |
| 触界前能否先越界 | [EVT-008](TheoremIndex.md#evt-008) 排除严格内点触界。[EVT-010](TheoremIndex.md#evt-010) 用介值定理排除越界而无较早触界。[EVT-011](TheoremIndex.md#evt-011) 给出左闭右开段的严格界及闭段的非严格界。 |
| 刚好相切算不算事件 | [EVT-012](TheoremIndex.md#evt-012) 证明首次触界等价于首次失去严格界，包含相切但未穿越的情形。 |
| 没有下次触界怎么办 | [EVT-013](TheoremIndex.md#evt-013) 在给定无触界的有限区间内维持严格界。已给定全未来连续监测轨迹且坐标有限时，[EVT-015](TheoremIndex.md#evt-015) 给出唯一首次触界或永久处于严格界内两种情形。 |

**假设检验**　以下为标量监测接口的测试，不假设它们来自真实系统。信号[跳过阈值](../Tests/TriggerLimits.lean#L35)时，等号检测会漏报。[起点恰在边界后立刻外移](../Tests/TriggerLimits.lean#L47)时，没有正延迟等号。[持续停在边界](../Tests/TriggerLimits.lean#L61)时，所有正时刻都触界却没有最小元。[相切测试](../Tests/TriggerLimits.lean#L72)则在未越界时触发。这说明连续性和起点严格裕量在一般性保证中的作用，并不声称每条特定轨迹都必须满足这些充分假设。

<a id="reset721"></a>

### (7.19)–(7.20) · 状态同步后为什么还需检查新控制

在同一事件处记真实状态为 $x$，重置前后的模型状态为 $y,z$，模型为 $A,B$，旧、新指令为 $u,v$。这里 $v$ 表示新指令，速差阈值写成 $\nu$。给定[重置关系](../ILeanSafeAutonomyCBF/EventDriven/Reset.lean#L29)

$$
z=x,\qquad f_B(z)=f_A(y)+\delta .
$$

[EVT-016](TheoremIndex.md#evt-016) 给出一种具体实现，把旧漂移函数整体平移 $f_A(y)+\delta-f_A(x)$，保留输入集和增益函数。式 (7.20) 仅规定更新点处的值，不唯一确定新函数。即便保留增益函数，换状态也可能改变增益值。[EVT-017](TheoremIndex.md#evt-017) 证明状态同步后误差为零。

记 $D^-=F(x,u)-A(y,u)$，$D^+=F(x,v)-B(z,v)$。由 [EVT-018](TheoremIndex.md#evt-018)，

$$
J=(F(x,v)-F(x,u))-(g_B(x)v-g_A(y)u),\qquad D^+=D^--\delta+J .
$$

**累加的含义**　原书取 $t_1=0$，而式 (7.20) 的求和从 $i=0$ 开始。[`driftSum`](../ILeanSafeAutonomyCBF/EventDriven/Reset.lean#L48) 要求调用者给出第零项。若用当前事件前的速差作 $d_k=D^-$ 且直接将 $\delta=\sum_{i=0}^k d_i$ 加到旧漂移上，[EVT-019](TheoremIndex.md#evt-019) 证明

$$
D^+=J-\sum_{i=0}^{k-1}d_i .
$$

[代数样本](../Tests/ModelReset.lean#L98)取 $(d_0,d_1,d_2)=(0,1,0)$，重复加入历史项会把已经为零的速差变为 $-1$。该样本只检验更新算式，没有断言两次更新来自实际事件序列。若改用单次增量 $\delta=D^-$，则只剩 $J$，仍要检查输入与增益的变化。

**重启判据**　对坐标 $c_i$，令 $r_i=c_i(D^-+J)$。以下条件分别用于不同的可用信息。

| 时点 | 检查方法 |
| --- | --- |
| 已选定新指令 | [EVT-020](TheoremIndex.md#evt-020) 的充要条件为 $r_i-\nu_i<c_i(\delta)<r_i+\nu_i$ 对每个分量成立。 |
| 已知各项误差的绝对值 | [EVT-021](TheoremIndex.md#evt-021) 将修正后旧速差和切换差额的逐分量绝对值相加，严格小于各自阈值即可。该条件忽略了可能的抵消。 |
| 按算法 1 在重新求解前先更新 | [EVT-022](TheoremIndex.md#evt-022) 对所有允许的新输入统一估计切换差额，再为修正后旧速差预留裕量。它不保证存在可行指令。 |

[实解测试](../Tests/ModelReset.lean#L60)中 $F(x,u)=1+2u$，旧模型速度为 $u$。旧指令为零，旧速差为 1。在 $t=0$ 把模型状态从 $-2$ 同步到零并把漂移增至 1。若新指令为 2，则真实速度为 5，模型速度为 3，右侧速差为 2，超过 $3/2$。若[新指令改为 1](../Tests/ModelReset.lean#L73)，则满足该阈值。把阈值放宽到 3 时，可在求解前覆盖[全部允许输入](../Tests/ModelReset.lean#L82) $[0,2]$。两段的导数各在自己的闭段内计算。

<a id="hold721"></a>

### (7.9)–(7.11) 与算法 1 · 从一次重置到下一次触界

监测接口允许指定任意连续线性坐标族 $c$。要得到原书的全状态分量界，应沿用[假设 7.1 的完整坐标系](#coordinates)。只监测部分投影时，结论仅适用于选取的分量，空坐标族的全称不等式自动成立。

1. **构造监测量。** [`observe`](../ILeanSafeAutonomyCBF/EventDriven/Hold.lean#L40) 对两条状态轨迹使用同一保持输入。模型位移从本段起点 $a$ 计算。[EVT-023](TheoremIndex.md#evt-023) 将状态盒改写为位移界与 $y(t)\in X$ 的合取。
2. **检查起点和段内正则性。** [EVT-025](TheoremIndex.md#evt-025) 表明重置后若 $w_i,s_i>0$，严格起步当且仅当新速差逐分量严格达标。[EVT-024](TheoremIndex.md#evt-024) 从共同解和沿真实轨迹的速度连续性推出三组监测量连续。
3. **核对真实导数。** [EVT-026](TheoremIndex.md#evt-026) 在驻域和唯一导数条件下，把监测闭界化为实际状态误差、段内导数界和模型盒成员关系。[EVT-027](TheoremIndex.md#evt-027) 将重置裕量、给定共同解、段内连续性、模型驻域和首次分量触界结合起来，得到整个闭段的式 (7.9)–(7.11)。
4. **处理终点。** 旧段闭界使用旧输入与重置前模型。新段使用新输入和新模型，另验起点。没有后继触界时，仅对已有轨迹和已知时域使用无触界结论。

原书算法 1 还包括求解和带容差的事件检测。本批以精确的连续时间首次触界为准，未证明离散测量、漏检或检测延迟下仍可保持闭界。各段都有正长度也不能直接排除有限时间内发生无限次事件。

**独立下游**　[公共入口算例](../integration/Downstream/IntegralDemo/EventHold.lean#L33)取真实速度 $u$，旧模型速度 $1+2u$，旧指令为零。[重置](../integration/Downstream/IntegralDemo/EventHold.lean#L45)后模型速度为 $2u$，半径 $(w,\nu,s)=(1,2,3)$。指令为 1 时，真实和模型轨迹分别为 $t,2t$，[首次触界为 1](../integration/Downstream/IntegralDemo/EventHold.lean#L74)，[整段界](../integration/Downstream/IntegralDemo/EventHold.lean#L92)可直接调用。指令为 0 时，两者恒为零，[没有后继触界且永久严格达标](../integration/Downstream/IntegralDemo/EventHold.lean#L105)。

<a id="verify721"></a>

### 单独复验本批

在完整下游项目之外，还把 [`EventHold`](../integration/Downstream/IntegralDemo/EventHold.lean) 单独放入空白 Lake 项目。该项目从本地路径引用开发工作区，复用已锁定的依赖检出，独立生成清单并完成构建和内核重放。正式标签 `v0.6.0` 尚不含第 7 章的接口。

从工作区根目录运行以下命令。第一条核查反例，第二条覆盖模型误差、目标、重置和触发边界，第三条仅从公共入口使用新增结果。完整验证另按[全库验证步骤](../README.md#本地验证)执行。

```powershell
lake --no-cache build Tests.Counterexamples.VectorTrigger
lake --no-cache build Tests.ModelError Tests.EventObjective Tests.ModelReset Tests.TriggerLimits
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.EventHold
```

<a id="update"></a>

## 后续维护

按[入库标准](TheoremAdmission.md#chapter-membership)把新增编号登记至第 7 章，逐项维护来源和回链。记录真实场的已知信息、模型参数的适用范围、域及量词，区分结构相对阶、共同执行和实际安全。原书路线按[验收项](BookMap.md#step-11)计数。

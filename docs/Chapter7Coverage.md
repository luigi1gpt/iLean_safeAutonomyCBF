# 第 7 章逐式核查 · 未知动力学与事件触发控制

[P3-03 直链检查](Chapter7Remediation.md#p3-03) · [P3 联合验收](Chapter7Remediation.md#p3-joint) · [P3-02 一次制动后永久静止](#brake-tail) · [P3-01 单段与事件点假设](#hold-domains) · [事件点 CLF](#program721) · [P2-11 低速阻力](#speed-floor) · [反例 167](Assumptions.md#speed-167) · [反例 168](Assumptions.md#rest-168) · [P2-10 扰动切换](#gap-jump) · [反例 166](Assumptions.md#flip-166) · [P2-09 高阶共同自车](#shared-ego) · [反例 165](Assumptions.md#projection-165) · [路线 11](BookMap.md#step-11) · [P2-08 触零重启](#sign-restart) · [反例 164](Assumptions.md#restart-164) · [P2-07 严格改善](#highest-tower) · [反例 163](Assumptions.md#flat-163) · [P2-06 提前触发](#sample-guard) · [反例 162](Assumptions.md#late-162) · [P2-05 事件 2 驻留时间](#rate-dwell) · [反例 161](Assumptions.md#rate-161) · [P2-04 漂移更新](#drift-history) · [反例 160](Assumptions.md#drift-160) · [P2-03 目标排序](#objective-transfer) · [反例 159](Assumptions.md#objective-159) · [P2-02 模型 CLF](#model-clf) · [反例 158](Assumptions.md#max-norm-158) · [P2-01 边界可行性](#boundary-transfer) · [反例 157](Assumptions.md#restricted-cubic-157) · [P1-04 ACC 闭裕量](#gap-margin) · [反例 156](Assumptions.md#force-jump-156) · [P1-03 全时执行](#full-execution) · [反例 154](Assumptions.md#optimal-zeno-154) · [反例 155](Assumptions.md#fixed-escape-155) · [P1-02 高阶一致性](#high-uniform) · [反例 153](Assumptions.md#moving-search-153) · [整改台账](Chapter7Remediation.md) · [P1-01 严格重启](#restart-program) · [反例 152](Assumptions.md#restart-conflict-152) · [第 7.3 节](#acc73) · [反例 151](Assumptions.md#acc-sampling-151) · [重置](#reset73) · [鲁棒优化](#program73) · [采样安全](#hold73) · [图 7.2](#figure73) · [复验](#verify73) · [第 7.2.3 节](#multi-agent) · [反例 150](Assumptions.md#sign-150) · [共同输入](#joint723) · [安全推广](#safety723) · [本批复验](#verify723) · [多段安全](#multi-hold) · [反例 149](Assumptions.md#event-zeno-149) · [单智能体多段复验](#verify-multi) · [第 7.2.2 节](#high-hold) · [反例 148](Assumptions.md#mixed-evaluation-148) · [定理 7.2](#safety722) · [高阶单段复验](#verify722) · [一阶单段安全](#safety721) · [反例 147](Assumptions.md#robust-trigger-147) · [备注 7.1](#row721) · [事件优化](#program721) · [一阶复验](#verify-robust721) · [第 7.2.1 节](#event721) · [反例 146](Assumptions.md#vector-trigger-146) · [重置](#reset721) · [基础复验](#verify721) · [相对阶接口](Architecture.md#model-matching) · [反例 145](Assumptions.md#coordinate-145) · [独立下游](LibraryUsage.md#model-matching) · [复验方法](#verification) · [维护规则](#update)

**[最终复审报告](第7章_最终复审与版本发布条件核查_8838bfb.pdf) · [复审修订](Chapter7Remediation.md#final-review) · [v0.7.0 发布验证](Release.md#v0-7-0) · [按标签复验](LibraryUsage.md#chapter7-snapshot)**

**发布范围**　第 7 章的 7 / 7 项已随 [v0.7.0](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/releases/tag/v0.7.0) 发布，相对 [v0.6.0](Release.md#v0-6-0) 新增 436 条公开定理与引理。[审查整改](Chapter7Remediation.md)已完成 18 / 18 项。[P2-11](Chapter7Remediation.md#p2-11) 新增 [30 条低速阻力、鲁棒力界与解存在结论](TheoremIndex.md#speed-floor)。[P2-10](Chapter7Remediation.md#p2-10) 新增 [23 条扰动路径与层传递结论](TheoremIndex.md#gap-jump)。[P2-09](Chapter7Remediation.md#p2-09) 新增 [18 条相容性、输入方向与高阶安全结论](TheoremIndex.md#shared-ego)。[P2-08](Chapter7Remediation.md#p2-08) 新增 [14 条符号监测与重启结论](TheoremIndex.md#sign-restart)。[P2-07](Chapter7Remediation.md#p2-07) 新增 [13 条局部相对阶与规范层结论](TheoremIndex.md#highest-tower)。[P2-06](Chapter7Remediation.md#p2-06) 新增 [18 条提前触发与采样监测结论](TheoremIndex.md#sample-guard)。[P2-05](Chapter7Remediation.md#p2-05) 新增 [9 条驻留时间结论](TheoremIndex.md#rate-dwell)。[P2-04](Chapter7Remediation.md#p2-04) 新增 [13 条漂移更新结论](TheoremIndex.md#drift-history)。[P2-03](Chapter7Remediation.md#p2-03) 新增 [11 条目标排序与最优性结论](TheoremIndex.md#objective-transfer)。[P2-02](Chapter7Remediation.md#p2-02) 新增 [12 条模型 CLF 与代价结论](TheoremIndex.md#model-clf)。[P2-01](Chapter7Remediation.md#p2-01) 以 `ae8081a` 为基线，新增 [11 条受限输入判据](TheoremIndex.md#boundary-transfer)。审查整改从 [`5dd4287`](Chapter7Remediation.md#checkpoint) 开始，P1-01 新增 [10 条结论](TheoremIndex.md#restart-program)，P1-02 新增 [16 条结论](TheoremIndex.md#high-uniform)，P1-03 新增 [18 条结论](TheoremIndex.md#full-execution)，P1-04 新增 [17 条结论](TheoremIndex.md#gap-margin)。

**第 7.3 节批次**　从 [`c052d84`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/c052d84363842d36c8ec7bd4ad23f9545c2e9dcf) 开始，新增 [24 条](TheoremIndex.md#unknown-acc)，涵盖车距的两阶导数、式 (7.37) 的校正残差、鲁棒力界与采样安全。

## 第 7.1 节 · 真实系统与仿射模型

书页 95–96，PDF 第 111–112 页。该批基于 [`3ba2c29`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/3ba2c2923894f302b22d65ed81d0e0575258a650)，首批收录 11 条主库结论。加上本次[受限输入补充](#boundary-transfer)，第 7.1 节共 22 条。

| 原书对象 | 本次处理 | 证明边界 |
| --- | --- | --- |
| 假设 7.1 及脚注 | [真实系统的坐标相对阶表](#coordinates) | 表是外部给定的数据。验证它对真实动力学成立，不从传感器数据识别阶数。 |
| OCP-U | [核查目标和约束](#ocpu) | 本节仅明确数学任务，未构造最优控制器。 |
| 式 (7.1) 与第 1 步 | [仿射模型及共同输入](#joint) · [安全函数匹配](#matching) | 仿射性只施加于模型。坐标表相同不足以保证安全输出同阶。 |
| 式 (7.1) 及物理输入界 | [受限输入与边界速率](#boundary-transfer) | 同阶、可行输入存在及原指令可执行须分别检验。 |
| 第 2–4 步 | [一阶误差展开、触发与重置](#event721)已推进 | [单段安全](#safety721)和[冻结问题的最优性](#program721)已分别核对。 |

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

<a id="boundary-transfer"></a>

## P2-01 · 模型的边界可行性怎样迁移到真实系统

[只读审查](第7章_未知动力学与事件触发控制理论库只读审查报告_67cc49b.pdf)第 10 页要求核对输入界。[MDL-009](TheoremIndex.md#mdl-009) 与 [MDL-010](TheoremIndex.md#mdl-010) 处理结构上的相对阶。书页 95 的假设 7.1 给定真实系统的各坐标阶数。书页 96 第 1 步另要求模型匹配安全约束的相对阶，该页末段又明确将每次求解得到的同一指令施加于两侧。把环境输入空间换成允许集合后，能达到的速度可能改变。[反例 157](Assumptions.md#restricted-cubic-157)在同一个闭区间上给出符号相反的两个最大速率。

### 先固定输入集和评价点

记真实场为 $F$，模型场为 $G$，两侧允许集分别为 $T,S$。对任一场及其指定状态，定义[受限速度像](../ILeanSafeAutonomyCBF/Dynamics/BoundaryTransfer.lean#L28)、[输出速率像](../ILeanSafeAutonomyCBF/Dynamics/BoundaryTransfer.lean#L31)和[边界输入集](../ILeanSafeAutonomyCBF/Dynamics/BoundaryTransfer.lean#L35)。

$$
V_F(x,T)=\{F(x,u):u\in T\},\qquad
R_F(x,T)=\{Db(x)[v]:v\in V_F(x,T)\},
$$

$$
K_F(x,T)=\{u\in T:Db(x)[F(x,u)]\ge0\}.
$$

这些集合按 `fderiv` 的代数值定义。用于安全集 $b\ge0$ 的一阶边界检验时，需在相应点确认 $b=0$ 及可微性。对仿射模型，$b(z)=0$ 且 $\alpha(0)=0$ 时，$K_G$ [恰为第 2 章的 `safeInputs`](../Tests/BoundaryTransfer.lean#L126)。在内部点，完整 CBF 行还含增益项。高阶约束仍要验证对应的递推层。

### 允许为真实系统重选输入

目标为 $K_G(y,S)\ne\varnothing\Rightarrow K_F(x,T)\ne\varnothing$。两侧输入的类型都可以不同。

| 判据 | 证明与适用范围 |
| --- | --- |
| [MDL-012](TheoremIndex.md#mdl-012) · [MDL-014](TheoremIndex.md#mdl-014) | 同一点 $z$ 上，若 $V_G(z,S)\subseteq V_F(z,T)$，对两侧使用相同的 $Db(z)$，速率像也包含。模型的非负速率在真实侧可达。 |
| [MDL-013](TheoremIndex.md#mdl-013) | 可在不同状态比较。对每个 $r\in R_G(y,S)$，只需存在 $d\in R_F(x,T)$ 满足 $r\le d$。对模型可行输入的速率使用一次该条件即可。 |
| [MDL-015](TheoremIndex.md#mdl-015) | $T$ 非空且 $R_F$ 有上界时，$K_F$ 非空当且仅当 $\sup R_F>0$ 或 $0\in R_F$。若所有速率均为负，则 0 是上界。若已有非负速率，它要么严格为正，要么正好见证零速率。 |
| [MDL-016](TheoremIndex.md#mdl-016) · [MDL-017](TheoremIndex.md#mdl-017) | 已有最大元 $m$ 时只需检验 $m\ge0$。非空紧输入集上，若 $F(x,\cdot)$ 连续，则速率像为非空紧集，最大元存在。 |
| [MDL-018](TheoremIndex.md#mdl-018) | 上一行的真实侧紧性与连续性成立、模型速率有上界，且 $\sup R_G\le\sup R_F$ 时，模型可行性迁移到真实侧。只用到模型的一条可行指令，不要求模型取到上确界。 |

[紧集测试](../Tests/BoundaryTransfer.lean#L84)中，模型能达到负速度，真实速度集只有 $[0,1/2]$。虽然速度像不包含，最大速率比较 $1/4<1/2$ 仍有效。另一方面，若模型和真实速率集合分别为 $[-1,0]$ 与 $[-1,0)$，两者上确界都等于 0，只有模型通过。[缺失端点测试](../Tests/BoundaryTransfer.lean#L63)检验了这个等号情形。

### 式 (7.1) 要求同一物理指令

[反向输入测试](../Tests/BoundaryTransfer.lean#L40)取 $G=u-1/4$、$F=-u-1/4$ 和共同区间 $[-1/2,1/2]$。用 $u\mapsto -u$ 可复现相同速度，但是通过两侧检验的输入分别位于 $[1/4,1/2]$ 和 $[-1/2,-1/4]$。两个集合都非空，交集为空。

| 判据 | 如何使用 |
| --- | --- |
| [MDL-019](TheoremIndex.md#mdl-019) | 沿用任一模型通过的指令，当且仅当每条这样的指令在真实侧允许且给出非负速率，即 $K_G(y,S)\subseteq K_F(x,T)$。求解时还须确认模型能选出指令。 |
| [MDL-020](TheoremIndex.md#mdl-020) | 若 $S\subseteq T$，只在 $u\in K_G(y,S)$ 上比较 $Db(y)[G(y,u)]\le Db(x)[F(x,u)]$ 即可推出上述包含。[保守模型正例](LibraryUsage.md#boundary-transfer)验证了真包含。 |
| [MDL-021](TheoremIndex.md#mdl-021) | 在同一点 $z$，对选定的 $u\in T$，若 $\lVert G(z,u)-F(z,u)\rVert\le\varepsilon$，且模型速率至少为 $\lVert Db(z)\rVert\varepsilon$，则算子范数估计保证真实速率非负。[误差取等测试](../Tests/BoundaryTransfer.lean#L109)中预留 $1/8$ 恰好足够。 |
| [MDL-022](TheoremIndex.md#mdl-022) | 两条实际解满足 `IsJointRunOn`，当前时刻在时间集内且集合内导数唯一，输出在两个状态可微。把模型沿解导数非负与输入集包含结合，使用链式法则两次得到同一时刻真实沿解导数非负。 |

这些命题按项目推论入库。反例针对只靠同阶就推断可行性的额外推断，原书后续步骤还使用误差状态及事件条件。单点导数非负本身不推出轨迹始终安全，也不证明 OCP-U 的可行性。[下游常指令正例](../integration/Downstream/IntegralDemo/BoundaryTransfer.lean#L99)另外构造了整条解。

<a id="ocpu"></a>

## OCP-U 的核查范围

原书沿用式 (2.17) 的代价以及式 (2.18)–(2.19) 的安全和输入约束。可行性要在真实系统的实际轨迹上逐时检验。第 2 章的 [`OCP`](../ILeanSafeAutonomyCBF/OptimalControl/Problem.lean#L25) 固定了控制仿射系统。[可行性](../ILeanSafeAutonomyCBF/OptimalControl/Problem.lean#L61)和[最优性](../ILeanSafeAutonomyCBF/OptimalControl/Problem.lean#L68)分别要求真实过程满足约束，以及代价可积且不大于所有合格竞争过程。此处核对了问题陈述，未把仿射模型上的可行性或最优性转移给未知系统，也未将非仿射场直接代入该结构。

<a id="verification"></a>

## 如何单独复验第 7.1 节

在 `v0.7.0` 源码根目录依次运行以下命令。前两条复验同阶与受限输入的正反例，第三条在独立 Lake 项目中通过主库总入口调用本节结果。

```powershell
lake --no-cache build Tests.Counterexamples.CoordinateDegree Tests.UnknownPlant
lake --no-cache build Tests.Counterexamples.RestrictedCubic Tests.BoundaryTransfer
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.ModelMatching IntegralDemo.BoundaryTransfer
```

第 7.1 节开发时还在空白 Lake 项目中仅复制[下游算例](../integration/Downstream/IntegralDemo/ModelMatching.lean)，以本地路径引用开发工作区，重新生成依赖清单并完成构建与内核重放。独立项目现可[按 `v0.7.0` 标签引用](LibraryUsage.md#chapter7-snapshot)。复核历史结果和全部反例时，按[全库验证步骤](../README.md#本地验证)运行。

<a id="event721"></a>

## 第 7.2.1 节基础部分 · 一个事件区间内究竟保证了什么

书页 97–102，PDF 第 113–118 页。基础批基于 [`918a4d3`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/918a4d36e02fb34097ffe6f4e717a1393521013f)，收录 27 条结论。图 7.1 中，真实系统和模型共用同一个求解所得的控制。每一段都从重置后的状态出发，固定该段的模型和输入，直到首次触界或给定时域结束。任一监测分量达到阈值即触发。**只要起点严格达标且监测量连续，三组监测量在首次触界之前严格达标，在重置前的终点仍满足闭界。** 这个结论只约束误差、速差和模型位移。要证明真实安全函数非负，还需要另外的控制约束。

| 原书位置 | 已核查内容 | 本次边界 |
| --- | --- | --- |
| (7.2)–(7.6) | [状态重建、段内导数和 CBF 展开](#error721) | 需要已给定的共同解和实际速差。 |
| (7.7)–(7.8) | [与第 2 章目标、松弛 CLF 行的对应](#objective721) | 核对积分及模型侧约束，补充[两种沿解判据](#model-clf)。 |
| (7.9)–(7.11) | [误差界与状态盒](#hold721) | 位移界与驻域条件分别检查。 |
| (7.12)–(7.17)、备注 7.1、定理 7.1 | [极值](#extrema721)、[符号选择](#sign721)、[保守性](#row721)、[事件优化](#program721)与[区间安全](#safety721) | [补齐边界论证](#boundary721)，保留给定共同解和分量触界条件。 |
| (7.18) | [两种等号语义](#trigger721)与[反例 146](Assumptions.md#vector-trigger-146) | 监测连续时间的精确首次触界。 |
| (7.19)–(7.20)、算法 1 | [状态同步、漂移修正与新输入](#reset721)及[单段调用](#hold721) | [提前触发与有界测量误差](#sample-guard)按单段条件处理，求解器与任意容差语义仍需另验。[排除聚积的条件](#dwell-multi)另证。 |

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

当原运行代价为控制范数的平方，[积分及可积性](../Tests/EventObjective.lean#L27)均与第 2 章已有接口一致。书中要求 $p>0$，这使[非零松弛严格增加瞬时代价](../Tests/EventObjective.lean#L35)。在实内积空间取恒等二次型，得到[目标函数](../Tests/EventObjective.lean#L42) $V(y)=\|y-K\|^2$，它在目标点也[连续可微](../Tests/EventObjective.lean#L49)。式 (7.8) 的 Lie 导数行在给定共同解且时间集具有唯一导数时等价于[模型轨迹的松弛微分不等式](../Tests/EventObjective.lean#L54)。此处不把模型的 CLF 性质转移到真实系统。

<a id="model-clf"></a>

### P2-02 · 式 (7.8) 的模型导数和事件代价

原书第 98 页（PDF 第 114 页）的 CLF 约束使用仿射模型的状态 $y=\bar x$、固定目标 $K$ 和 $V(z)=\lVert z-K\rVert^2$。模型输入取实际指令 $v(t)$。对给定时间集 $I$，要比较的两个量为

$$
\begin{aligned}
A(t)&=L_{f_a}V(y(t))+L_{g_a}V(y(t))v(t)+\epsilon V(y(t)),\\
D(t)&=(V\circ y)'_I(t)+\epsilon V(y(t)).
\end{aligned}
$$

[`Program.point`](../ILeanSafeAutonomyCBF/EventDriven/Program.lean#L59) 在事件起点使用 $A(0)$。[`FeasibleOn`](../ILeanSafeAutonomyCBF/EventDriven/Program.lean#L134) 在同一条模型解上逐点使用 $A(t)$，并保持同一指令和鲁棒硬约束。[EVT-053](TheoremIndex.md#evt-053) 与 [EVT-059](TheoremIndex.md#evt-059) 的代数结论保留原假设。要用 $D(t)$ 替换 $A(t)$，还需说明沿解求导的依据。

**失效点。** [`clfValue`](../ILeanSafeAutonomyCBF/CLF/Basic.lean#L24) 经 [Lie 导数](../ILeanSafeAutonomyCBF/Dynamics/LieDerivative.lean#L18)使用 `fderiv`。当 $V$ 在某状态不可微时，Mathlib 的 `fderiv_zero_of_not_differentiableAt` 给出零算子。此时轨迹的单侧导数仍可能非零。[反例 158](Assumptions.md#max-norm-158)中 $A(0)=1$，$D(0)=3$。这是一般赋范空间接口的适用边界，欧氏平方范数满足下述方案 A。

**方案 B · 显式验证逐点可微。** 设实际模型路径满足 $y'=f_a(y)+g_a(y)v$。在 $t\in I$ 处，只需 $V$ 在 $y(t)$ 处 Fréchet 可微即可应用链式法则。再由微分的线性性得到

$$
(V\circ y)'_I(t)=DV(y(t))[f_a(y(t))+g_a(y(t))v(t)]
=L_{f_a}V(y(t))+L_{g_a}V(y(t))v(t).
$$

| 结论 | 使用范围 |
| --- | --- |
| [EVT-255](TheoremIndex.md#evt-255) | 对给定共同解和候选函数 $V$ 证明 `HasDerivWithinAt`。此步不需要预先假定 CLF 下降。 |
| [EVT-256](TheoremIndex.md#evt-256) · [EVT-257](TheoremIndex.md#evt-257) | 加上该时刻的 `UniqueDiffWithinAt`，得到 $A(t)=D(t)$，从而对每个松弛值有 $A(t)\le d\iff D(t)\le d$。 |
| [EVT-259](TheoremIndex.md#evt-259) | 对正时长、常指令、模型起点与事件状态相符的共同解，在起点核对可微性，得到事件决策可行当且仅当鲁棒行非负且 $D(0)\le d$。共同解已经保证输入合法。 |
| [EVT-260](TheoremIndex.md#evt-260) | 固定上述共同解且两侧初值相符，在模型经过的每个状态核对可微性。保持段可行当且仅当鲁棒行非负且每个 $t\in[0,T]$ 均有 $D(t)\le\delta(t)$。左端取右导数，右端取左导数。 |

[一般赋范空间正例](../Tests/ModelCLF.lean#L48)仍用乘积最大范数，令 $y(t)=(2+t,1)$、$K=0$、$\epsilon=1$。在 $[0,1]$ 上，第一坐标绝对值严格较大，所以 $V$ 在每个访问点附近都等于第一坐标平方。[局部可微证明](../Tests/ModelCLF.lean#L71)足以推出[起点门槛 8](../Tests/ModelCLF.lean#L96)及[全段精确判据](../Tests/ModelCLF.lean#L103)

$$
\delta(t)\ \ge\ 2(2+t)+(2+t)^2,\qquad 0\le t\le1.
$$

取等时两端松弛分别为 8 和 15。无须证明 $V$ 在整个状态空间可微。

**方案 A · 实内积状态空间。** [`trackingSq`](../ILeanSafeAutonomyCBF/EventDriven/ModelCLF.lean#L27) 可写成 $V(z)=\langle z-K,z-K\rangle$。连续双线性形式与仿射映射复合给出全局 $C^1$，目标点也包含在内。

| 结论 | 使用范围 |
| --- | --- |
| [EVT-254](TheoremIndex.md#evt-254) · [EVT-258](TheoremIndex.md#evt-258) | 由内积结构自动提供可微性，得到式 (7.8) 的逐点等价性。[原测试](../Tests/EventObjective.lean#L54)现直接调用主库接口。 |
| [EVT-261](TheoremIndex.md#evt-261) · [EVT-262](TheoremIndex.md#evt-262) | 保留共同解、时长及相应初值假设，分别得到事件决策判据和闭段判据。 |
| [EVT-263](TheoremIndex.md#evt-263) | 把可行保持段的解、允许指令、正衰减率和松弛行交给第 2 章 [`RelaxedAlong`](../ILeanSafeAutonomyCBF/CLF/Relaxed.lean#L26)。给定子区间上的松弛上界即可调用函数值估计，见[下游验证](LibraryUsage.md#model-clf)。 |

**输入代价另验。** 设物理输入空间为实内积空间，决策坐标为 $u$，则命令映射 $L(u)=\sum_i u_iq_i$ 是连续线性映射。把物理输入的内积拉回坐标空间，再加上 $p\delta^2$，由 [EVT-264](TheoremIndex.md#evt-264) 得到原代价的二次表示。提升后投影掉符号辅助变量，[EVT-265](TheoremIndex.md#evt-265) 仍给出二次目标。方向冗余时无需满秩，也不能据此断言严格凸性。称为标准 QP 还须验证约束的仿射表示。

[交叉测试](../Tests/ModelCLF.lean#L118)在最大范数状态与标量输入下验证两种目标均为二次。若物理输入改用二维最大范数，[平方范数即使允许附加线性项和常数项也无二次表示](../Tests/ModelCLF.lean#L123)。该结果针对整个物理输入空间，若命令只落在一条直线上，仍可单独检验限制后的代价。

两种修正均针对给定的模型解。实际系统的安全性、跟踪误差或后续解的存在性须另证。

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

<a id="drift-history"></a>

### P2-04 · 式 (7.20) 的历史速差应怎样计入漂移？

[主库实现](../ILeanSafeAutonomyCBF/EventDriven/DriftHistory.lean) · [反例 160](Assumptions.md#drift-160) · [独立下游](LibraryUsage.md#drift-history) · [验收台账](Chapter7Remediation.md#p2-04)

**更新时序。** 原书第 101–102 页（PDF 第 117–118 页）先测量，再按式 (7.19)–(7.20) 同步并调整模型，随后重新计算边界和求解 QP。下文以 $k$ 表示已经进行的更新次数，约定 $k=0$ 为初始状态。第 $k$ 个正索引样本 $d_k$ 取自事件前的旧模型与旧指令。令 $S_k=\sum_{i=0}^k d_i$。保留第零项为显式输入，在反例和下游中均取 $d_0=0$。

**一、同一列样本上的三种规则。** 记基准漂移为 $b_0$。每行初始值都是 $b_0$。

| 规则 | 第 $k$ 次更新后的值，$k\ge1$ | 应用到模型 |
| --- | --- | --- |
| [旧值加完整历史](../ILeanSafeAutonomyCBF/EventDriven/DriftHistory.lean#L31) | $A_k=A_{k-1}+S_k$ | [EVT-283](TheoremIndex.md#evt-283) 用完整前缀和构造重置。 |
| [固定基准重构](../ILeanSafeAutonomyCBF/EventDriven/DriftHistory.lean#L36) | $B_k=b_0+\sum_{i=1}^k d_i$ | [EVT-284](TheoremIndex.md#evt-284) 用相邻重构值构造重置。 |
| [单次增量](../ILeanSafeAutonomyCBF/EventDriven/DriftHistory.lean#L40) | $C_k=C_{k-1}+d_k$ | [EVT-285](TheoremIndex.md#evt-285) 用增量递推构造重置。 |

由[重构的相邻差](TheoremIndex.md#evt-277)和[归纳等价性](TheoremIndex.md#evt-278)，对同一基准及相同样本有 $B_k=C_k$。当 $d_0=0$ 时，[EVT-279](TheoremIndex.md#evt-279) 还给出 $B_k=b_0+S_k$。三个重置接口均要核对旧模型在真实段末模型状态处的漂移与新模型在同步点处的漂移。若漂移依赖于状态，旧段末取值未必等于旧段起点的漂移值。

[EVT-280](TheoremIndex.md#evt-280) 精确计算了重复加入历史项带来的差异

$$
A_k-C_k=\sum_{i=0}^{k-1} S_i.
$$

[EVT-281](TheoremIndex.md#evt-281) 表明在某一次更新相同只要求上式右边为零，正负项可以抵消。[EVT-282](TheoremIndex.md#evt-282) 表明若两种递推对所有索引都相同，则每个样本都为零，反向也成立。以上恒等式比较同一输入样本列，策略改变后必须从实际轨迹重新生成读数和事件时刻。

**二、从重置到严格重启。** 记 $J$ 为 [EVT-018](TheoremIndex.md#evt-018) 中换指令与增益变化产生的失配。若 $d_k$ 为本次更新前真实速差，按完整历史累加后，第 $i$ 个坐标严格满足速差界的精确条件是

$$
\left|c_i\left(J-\sum_{j=0}^{k-1}d_j\right)\right|<\nu_i .
$$

[EVT-286](TheoremIndex.md#evt-286) 对实际选定的新指令给出上述全坐标充要判据。采用任一修正且满足漂移取值条件时，[EVT-287](TheoremIndex.md#evt-287) 给出新速差为 $J$。指令保持且两处增益对该指令的作用相同，[EVT-288](TheoremIndex.md#evt-288) 得到新速差为零；发生切换时，[EVT-289](TheoremIndex.md#evt-289) 要求失配严格小于各自阈值。结合状态同步、正状态误差半径及正模型位移半径，才得到[三组监测量严格重启](TheoremIndex.md#evt-025)。

**三、用实际保持段检验。** [反例 160](Assumptions.md#drift-160) 取真实速度 $(x_2+u,u)$、模型速度 $(a+u,u)$，安全输出为 $x_2$。取 $u=1$ 时，记段首时间为 $s$，$\tau=t-s$。真实和模型状态在段首一致。最关键的三个第一分量为

$$
e_1(t)=\frac{\tau^2}{2}+(s-a)\tau,\qquad
\dot e_1(t)=t-a,\qquad
y_1(t)-y_1(s)=(a+1)\tau .
$$

第二分量状态误差与速差恒为零，位移为 $\tau$。[实际共同解](../Tests/DriftPlant.lean#L119)及[段内导数](../Tests/DriftPlant.lean#L134)给出读数依据。单次更新已有的代数样本没有要求读数来自真实事件，本次检验了[所有相关段的首次触界](../Tests/DriftClock.lean#L102)。

- **冻结求解。** 在 $t,a\ge0$ 上，物理输入 $1\le u\le2$。在 $x(t)=(t^2/2+t,t)$ 同步，模型 CLF 左端为 $2((t^2/2+t)(a+u)+tu)+\lVert x(t)\rVert^2$。[松弛下界](../Tests/DriftOptimum.lean#L82)非负且随输入非减。输入平方严格递增，故取 $u=1$ 且取最小可行松弛，得到[唯一最优对](../Tests/DriftOptimum.lean#L103)。这只涉及每个事件点的冻结问题。
- **鲁棒行。** $b=x_2$ 的漂移贡献为零，输入系数为 $1$，使用安全域上的比较下界 $0$ 与速差下界 $-1$，故硬行为 $u-1\ge0$。[下界](../Tests/DriftOptimum.lean#L142)始终有效。模型位移与状态误差半径均为 $10$，可共同把第二分量减到零的条件是 $t\le20$。因此在非负事件时间上，该组[极值精确当且仅当 $t\le20$](../Tests/DriftOptimum.lean#L152)。更晚的修正段使用有效的保守下界。
- **累计方案。** 三次段末读数均为 $(1,0)$，漂移第一分量依次为 $0,1,3,6$。第二次更新在 $t=2$ 失去严格裕量。仅按严格晚于当前时刻的下一次等号继续搜索才会得到 $t=4$，随后新速差为 $-2$。安全输出始终为 $t$。
- **修正方案。** 两种修正从自身的[段末样本](../Tests/DriftCorrection.lean#L27)递推。对每个事件索引 $k$，修正漂移第一分量为 $t_k$，同步后速差为零。[联合证明](../Tests/DriftCorrection.lean#L87)还给出最优物理指令、共同解、首个正延迟触界与新段严格内点。

在修正后从 $s$ 出发的段中，$a=s$。速差第一分量在一秒后取等，位移第一分量在 $10/(s+1)$ 秒后取等。状态误差在此之前至多为 $1/2$。由[严格内点证明](../Tests/DriftClock.lean#L32)和[首次触界证明](../Tests/DriftClock.lean#L45)得到

$$
t_0=0,\qquad t_{k+1}=t_k+\min\left(1,\frac{10}{t_k+1}\right).
$$

因此[前十个间隔均为一秒](../Tests/DriftCorrection.lean#L106)。在 $s=9$ 开始的一段，[速差与位移同时触界](../Tests/DriftClock.lean#L64)。从 $s=10$ 开始，[第 11 次更新](../Tests/DriftCorrection.lean#L116)提前到 $10+10/11$，第一分量新样本为 $10/11$。这里未将有限前缀的单位间隔推广到全部后继事件。

<a id="rate-dwell"></a>

### P2-05 · 如何从速度分量得到事件 2 的驻留下界？

[主库实现](../ILeanSafeAutonomyCBF/EventDriven/RateDwell.lean) · [反例 161](Assumptions.md#rate-161) · [独立下游](LibraryUsage.md#rate-dwell) · [验收台账](Chapter7Remediation.md#p2-05)

**原书第 102 页（PDF 第 118 页）。** 算法 1 前的讨论以 $\nu_{\min}/(L-\bar L)$ 估计事件 2 的最短等待时间。两个速度分量沿轨迹可能向相反方向变化。即使已知各自的最小空间 Lipschitz 常数，取差也无法控制速差随时间的增幅。若分母非正，原式更不能直接给出正驻留时间。此处检验式 (7.18) 的任一分量触界解释。

在一个闭保持段 $[a,b]$ 上，固定共同输入 $u$，记真实场为 $F$，当前模型场为 $A(y,u)=f_a(y)+g_a(y)u$。取实际监测的连续线性坐标 $c_i$，置

$$
p_i(t)=c_i(F(x(t),u)),\qquad q_i(t)=c_i(A(y(t),u)),\qquad
d_i(t)=p_i(t)-q_i(t).
$$

段首用重置并选定本段指令后的读数，段末仍用该指令下的读数。在非退化保持段 $a<b$ 上，共同解保证 $d_i$ 是误差在该闭段内的导数分量，端点只用段内单侧导数。不能从 $x(a)=y(a)$ 单独推出 $d_i(a)=0$。可结合[漂移修正的速差判据](#drift-history)核对实际初值。

**路径一 · 直接控制时间变化。** 若已知相对段首的两项变化分别至多为 $P_i(t-a)$、$Q_i(t-a)$，则由三角不等式和 [EVT-290](TheoremIndex.md#evt-290) 得到

$$
|d_i(t)-d_i(a)|
\le |p_i(t)-p_i(a)|+|q_i(t)-q_i(a)|
\le (P_i+Q_i)(t-a).
$$

该路径只用相对段首的界，不要求在两个保持段之间连续，也不要求速差可微。

**路径二 · 从空间界推导时间界。** 真实与模型轨迹分别位于 $X,Y$。固定指令下，两个投影速度关于各自状态的 Lipschitz 常数为 $L_{F,i},L_{A,i}$。若给出的是向量场常数，先计入投影的算子范数。给定

$$
\|F(x(t),u)\|\le V_F,\qquad \|A(y(t),u)\|\le V_A ,
$$

由闭区间上的导数界和中值不等式得到两轨迹的时间 Lipschitz 常数 $V_F,V_A$。[EVT-295](TheoremIndex.md#evt-295) 将各空间界与相应路径界复合，[EVT-296](TheoremIndex.md#evt-296) 对共同解给出

$$
|d_i(t)-d_i(s)|\le K_i |t-s|,\qquad
K_i=L_{F,i}V_F+L_{A,i}V_A,\qquad s,t\in[a,b].
$$

[EVT-297](TheoremIndex.md#evt-297) 将此估计交给 `FaceDwell`，可用裕量为 $\eta_i=\nu_i-|d_i(a)|$。两条路径都需要对执行段给出依据。未知动力学下，形式化定理本身不提供可在线获得的速度界。

**驻留时间。** 设 $\eta_i>0$。若 $|d_i(b)|=\nu_i$ 且 $a\le b$，则

$$
0<\eta_i\le |d_i(b)-d_i(a)|\le K_i(b-a).
$$

[EVT-291](TheoremIndex.md#evt-291) 从实际触界推出 $K_i>0$，故 [EVT-298](TheoremIndex.md#evt-298) 给出 $0<\eta_i/K_i\le b-a$。若 $K_i=0$，由 [EVT-292](TheoremIndex.md#evt-292) 知这个坐标始终严格在界内，无须除以零。

**从一个坐标到下一次事件。** 给定候选时长 $\delta>0$，[EVT-293](TheoremIndex.md#evt-293) 直接比较 $\delta K_i$ 与剩余裕量。对误差、速差和模型位移的所有坐标逐一核验 $\delta K_i\le\eta_i$，从严格内点出发，[EVT-294](TheoremIndex.md#evt-294) 得到三类监测量中任一分量首次触界时的共同下界。若只验证速差坐标，其他触发面仍可能提前到达。对无限多段排除 Zeno，还需验证[统一正下界或下界部分和发散](#multi-hold)，同时另外处理每一段解的存在和延拓。

**在同一条轨迹上复验。** [反例 161](Assumptions.md#rate-161) 中初始速差为零，第一速差半径为 $1$，首次触界时间为 $1/3$。在这个区间上，真实速度范数平方[至多为 $34/9$](../Tests/RateConstants.lean#L79)，模型速度范数平方[至多为 $2$](../Tests/RateConstants.lean#L84)。

| 路径 | 时间变化界 | 结果 |
| --- | --- | --- |
| 两侧速度范数均以 $2$ 为上界 | $2\cdot 2+1\cdot 2=6$ | [第一速差分量的空间界给出 $1/6$ 秒](../Tests/RateBounds.lean#L27)，比真实间隔保守。 |
| 直接沿轨迹计算 $1+2t$ 与 $1-t$ | $2+1=3$ | [时间界给出 $1/3$ 秒](../Tests/RateBounds.lean#L46)，且 [$3$ 是最小增长上界](../Tests/RateBounds.lean#L61)。 |
| 全部六个触发面 | 状态误差、位移各取 $1$，两速差坐标分别取 $3,0$ | [零增长坐标不触发](../Tests/RateBounds.lean#L76)，[共同预算](../Tests/RateBounds.lean#L82)为 $1/3$ 秒，[首次触界恰好取等](../Tests/RateBounds.lean#L109)。 |

[非零初值下游](LibraryUsage.md#rate-dwell)在另一组系统上给出 $\nu=1,\ |d(0)|=1/2,\ K=1$ 的情形。实际驻留时间为 $1/2$ 秒，若不扣除初值则会高估一倍。

<a id="hold721"></a>

### (7.9)–(7.11) 与算法 1 · 从一次重置到下一次触界

监测接口允许指定任意连续线性坐标族 $c$。要得到原书的全状态分量界，应沿用[假设 7.1 的完整坐标系](#coordinates)。只监测部分投影时，结论仅适用于选取的分量，空坐标族的全称不等式自动成立。

1. **构造监测量。** [`observe`](../ILeanSafeAutonomyCBF/EventDriven/Hold.lean#L40) 对两条状态轨迹使用同一保持输入。模型位移从本段起点 $a$ 计算。[EVT-023](TheoremIndex.md#evt-023) 将状态盒改写为位移界与 $y(t)\in X$ 的合取。
2. **检查起点和段内正则性。** [EVT-025](TheoremIndex.md#evt-025) 表明重置后若 $w_i,s_i>0$，严格起步当且仅当新速差逐分量严格达标。[EVT-024](TheoremIndex.md#evt-024) 从共同解和沿真实轨迹的速度连续性推出三组监测量连续。
3. **核对真实导数。** [EVT-026](TheoremIndex.md#evt-026) 在驻域和唯一导数条件下，把监测闭界化为实际状态误差、段内导数界和模型盒成员关系。[EVT-027](TheoremIndex.md#evt-027) 将重置裕量、给定共同解、段内连续性、模型驻域和首次分量触界结合起来，得到整个闭段的式 (7.9)–(7.11)。
4. **处理终点。** 旧段闭界使用旧输入与重置前模型。新段使用新输入和新模型，另验起点。没有后继触界时，仅对已有轨迹和已知时域使用无触界结论。

以上结论使用精确的连续时间首次触界。离散检查、有界读数误差和有限响应期见[提前触发条件](#sample-guard)，不覆盖任意漏检。各段都有正长度也不能直接排除有限时间内发生无限次事件。

**独立下游**　[公共入口算例](../integration/Downstream/IntegralDemo/EventHold.lean#L33)取真实速度 $u$，旧模型速度 $1+2u$，旧指令为零。[重置](../integration/Downstream/IntegralDemo/EventHold.lean#L45)后模型速度为 $2u$，半径 $(w,\nu,s)=(1,2,3)$。指令为 1 时，真实和模型轨迹分别为 $t,2t$，[首次触界为 1](../integration/Downstream/IntegralDemo/EventHold.lean#L74)，[整段界](../integration/Downstream/IntegralDemo/EventHold.lean#L92)可直接调用。指令为 0 时，两者恒为零，[没有后继触界且永久严格达标](../integration/Downstream/IntegralDemo/EventHold.lean#L105)。

<a id="sample-guard"></a>

### P2-06 · 算法 1 和备注 7.2 如何计入测量误差、采样间隔与响应时间？

**原书与项目条件。** 第 102 页算法 1 通过式 (7.18) 搜索下一次事件，容差没有注明单位或单边方向。备注 7.2 提到以有界测量范围评估误差和速差。[反例 162](Assumptions.md#late-162)专门检查允许迟检的解释。对任意 $\varepsilon>0$，都有系统在真实首次触界后、最迟响应前失安。对每个固定系统，例中仍有[精确的迟检时间上限](../Tests/Counterexamples/LateDetection.lean#L33)。下述阈值是项目给出的充分条件，不将原书的 $\varepsilon$ 同时视作幅值误差与时间误差。

**一条监测通道。** 设 $f$ 为实际保持段上的状态误差、速差或模型位移的某个坐标，$m(s)$ 为检查时刻 $s$ 的读数。由真实侧和模型侧的误差界相加得到差值界 $d$，见 [EVT-310](TheoremIndex.md#evt-310)。若仪器误差与数值比较误差均按幅值计，可将各自最坏值相加计入 $d$。从读数到下一次检查最长 $\Delta$，从发现告警到换输入生效最长 $\tau$，若迟检另占时间也需计入总时限。$L$ 是在实际执行的旧输入下有效的时间变化界，可用 [P2-05 的估计](#rate-dwell)。测量误差有界本身不提供 $L$。

对每个待保护时刻 $t$，要求有本段授权样本 $s\le t$，满足 $t-s\le H=\Delta+\tau$、$\lvert f(s)-m(s)\rvert\le d$，以及 $\lvert f(t)-f(s)\rvert\le L(t-s)$。由三角不等式得到

$$
\lvert f(t)\rvert \le \lvert m(s)\rvert + d + L(t-s)
\le \lvert m(s)\rvert+d+LH,\qquad \theta=r-d-LH.
$$

| 检查 | Lean 结果 | 应用范围 |
| --- | --- | --- |
| 严格授权 $\lvert m(s)\rvert<\theta$，达到阈值即告警 | [EVT-299](TheoremIndex.md#evt-299)、[EVT-301](TheoremIndex.md#evt-301)、[EVT-305](TheoremIndex.md#evt-305) | 得到真实严格内点。$\theta\le0$ 时连零读数也无法严格通过，需重新选择参数或停止授权。 |
| 闭授权 $\lvert m(s)\rvert\le\theta$ | [EVT-300](TheoremIndex.md#evt-300)、[EVT-302](TheoremIndex.md#evt-302)、[EVT-303](TheoremIndex.md#evt-303)、[EVT-304](TheoremIndex.md#evt-304) | 严格授权可放宽为闭授权，真实幅值至多为 $r$。 |
| 何时可以取等 | [EVT-312](TheoremIndex.md#evt-312) | $L>0$ 且样本年龄严格小于 $H$ 时，闭授权仍给出严格内点。满龄或 $L=0$ 时须单独判断。 |
| 最坏情形 | [EVT-311](TheoremIndex.md#evt-311) | 允许测量误差与段内增量各自在对称区间中任意取值时，向读数同号方向取满两项即可证明严格判据也是必要的。特定动力学可能无法同时取满。 |

**从检查序列到实际执行。** 第 0 至 $N$ 次检查授权，第 $N+1$ 次可以告警。验证这 $N+1$ 个相邻间隔均不超过 $\Delta$，且实际切换点 $b$ 位于第 $N+1$ 次检查后的 $[0,\tau]$ 内。[EVT-313](TheoremIndex.md#evt-313) 用第 $N$ 个样本覆盖最后一个检查间隔和响应期，包含 $b$。不要求告警读数再次通过阈值。[EVT-314](TheoremIndex.md#evt-314) 将有限前缀、读数误差、时间 Lipschitz 界与逐次严格检验组合。只使用有限前缀，无需时钟发散。若一段短于或等于 $H$，可通过 [EVT-315](TheoremIndex.md#evt-315) 直接使用段首读数与 `FaceDwell` 的相对增长界。

**接入定理 7.1。** `Monitor.Sampled` 允许各坐标使用不同样本。状态误差及模型位移用闭判据，速差用严格判据。[EVT-307](TheoremIndex.md#evt-307) 与 [EVT-308](TheoremIndex.md#evt-308) 恢复实际监测界。在鲁棒包络、非负鲁棒行、增益零点、中心匹配、真实一阶相对阶、状态驻域、初始安全及共同解条件下，[EVT-309](TheoremIndex.md#evt-309) 给出整段真实安全和 CBF 不等式。变化界须独立覆盖旧指令实际执行的区间，不能先假设待证的监测界来取得变化界。此接口要求速差在闭段上严格，强于 [`Bound.on_hold`](../ILeanSafeAutonomyCBF/EventDriven/Safety.lean#L39) 所需的半开段严格。若速差只在终点取等，可另证闭段监测界和半开段严格界后直接调用后者。

**重启。** [EVT-306](TheoremIndex.md#evt-306) 要求非空闭段的首个授权样本就在段首。换输入或重置模型后需对新信号重新检验。若同一时刻的漂移修正 $\delta$ 与失配 $J$ 准确已知，[EVT-316](TheoremIndex.md#evt-316) 可用 $m-c(\delta)+c(J)$ 修正旧速差读数，并验证新段增长界和长度。失配未知时需重新测量或另计估计误差。没有由单段证书推出带噪 QP 数据的可靠性、求解时限、后继可行性、全时安全或排除 Zeno。

| 复验情形 | 结果 |
| --- | --- |
| [反例族取 $k=1$](../Tests/EarlyStop.lean#L88)，$d=1/16,\ L=2,\ \Delta=1/4,\ \tau=1/8$ | 速差阈值 $3/16$。段首幅值 $1/16$ 通过，$1/4$ 秒读数幅值 $7/16$ 告警，此时真实速差幅值仅 $1/2$。[整段安全](../Tests/EarlyStop.lean#L99)，[切换点](../Tests/EarlyStop.lean#L107) $3/8$ 秒的安全函数与真实 CBF 行分别为 $15/64,31/64$。 |
| [两次授权与响应期](../Tests/SampleWindow.lean#L45) | $f(t)=t$，读数 $t-1/4$，样本为 $0,1$，第 2 秒检查，第 $5/2$ 秒切换。半径 3 时严格安全。若改用半径 $5/2$ 和闭授权，第 1 秒读数恰等于阈值，真实值[只在终点触界](../Tests/SampleWindow.lean#L59)。 |
| [遗漏三项中的任一项](../Tests/SampleWindow.lean#L84) | 半径 $19/8$ 时，漏算测量、检查间隔或响应延迟均会误放行，实际终点越界。另查[零阈值、双读数及零增长](../Tests/SampleWindow.lean#L92)。 |
| [切换后沿用旧读数](../Tests/SampleRestart.lean#L70) | 新输入 $1$ 使真实速差立即触界。改用 $1/2$，修正读数 $9/16<15/16$，[新段导数严格受限](../Tests/SampleRestart.lean#L104)。 |
| [独立下游](LibraryUsage.md#sample-guard) | 两个授权样本覆盖五秒。两项闭界在终点同时取等，速差仍严格，得到整段真实安全与 CBF 行非负。 |

<a id="verify721"></a>

### 单独复验基础部分

开发时还在空白 Lake 项目中单独验证了 [`EventHold`](../integration/Downstream/IntegralDemo/EventHold.lean)。该项目从本地路径引用开发工作区，复用已锁定的依赖检出，独立生成清单并完成构建和内核重放。

从工作区根目录运行以下命令。`Tests` 核查反例、提前告警、响应终点、模型误差、目标与重置。独立下游 `IntegralDemo` 仅从公共入口使用项目声明。完整验证另按[全库验证步骤](../README.md#本地验证)执行。

```powershell
lake --no-cache build Tests.Counterexamples.VectorTrigger Tests.Counterexamples.MaxNormCLF
lake --no-cache build Tests.Counterexamples.LateDetection Tests.EarlyStop Tests.SampleWindow Tests.SampleRestart
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.SampleGuard
lake --no-cache build Tests.ModelError Tests.EventObjective Tests.ModelCLF Tests.ModelReset Tests.TriggerLimits
lake --no-cache build Tests.DriftPlant Tests.DriftOptimum Tests.DriftClock Tests.Counterexamples.DriftReplay Tests.DriftCorrection
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.DriftHistory
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.EventHold IntegralDemo.ModelCLF
```

<a id="robust721"></a>

## 第 7.2.1 节 · 先有鲁棒行，怎样得到真实安全

书页 99–101，PDF 第 115–117 页。原书先在一个事件区间的起点求极值，再用式 (7.16) 约束保持输入。[反例 147](Assumptions.md#robust-trigger-147)表明，完整的极值证书也无法弥补整组等号漏掉的首次分量触界。下表区分两种读法和三种证明责任。

| 问题 | 判断 | Lean 证据 |
| --- | --- | --- |
| 整组同时取等时，满足式 (7.16) 就足够吗？ | 否。若等到 $t=2$，则在 $1<t<2$ 真实输出已经为负。 | [反例 147 汇总](../Tests/Counterexamples/RobustVectorTrigger.lean#L230) |
| 任一分量取等时，式 (7.18) 直接给出安全吗？ | 它给出误差、速差与模型位移界。重构状态的安全性仍需证明。 | [触发界](#trigger721) · [边界证明](#safety721) |
| 修正后可以得到什么？ | 给定共同保持解，单段内真实输出和真实一阶 CBF 表达式均非负，含旧输入作用下的终点。 | [条件版定理 7.1](../ILeanSafeAutonomyCBF/EventDriven/Safety.lean#L77) · [复用](LibraryUsage.md#robust-hold) |
| 所有时间都安全吗？ | 还需证明各次重新求解和重置有效、解可延续且事件区间覆盖目标时间域。 | [本次证明的边界](#safety721) |

<a id="extrema721"></a>

### (7.12)–(7.15) · 安全部分的极值是否存在

令 $y$ 为模型状态，$e=x-y$，$d$ 为误差速度，$z=y+e$。[统一搜索域](../ILeanSafeAutonomyCBF/EventDriven/Envelope.lean#L30)为

$$
\mathcal P=\{(y,e,d)\mid y\in S(t_k),\ |e|\le w,\ b(y+e)\ge0,\ |d|\le\nu\}.
$$

绝对值与不等式均按分量解释。速差半径非负时，允许 $d=0$，投影掉它恰得原书式 (7.12)、(7.13)、(7.15) 的域 [EVT-028](TheoremIndex.md#evt-028)。这里 $d$ 在闭盒内独立变化，搜索点不必是动力学能达到的状态。

| 式 | 在同一搜索域上的函数 | 所需证据 |
| --- | --- | --- |
| (7.12) | $F=Db(z) f_a(y)$ | [漂移项](../ILeanSafeAutonomyCBF/EventDriven/Envelope.lean#L34)的最小值 |
| (7.13) | $K=\alpha_1(b(z))$ | [比较项](../ILeanSafeAutonomyCBF/EventDriven/Envelope.lean#L37)的最小值 |
| (7.14) | $D=Db(z)d$ | [速差贡献](../ILeanSafeAutonomyCBF/EventDriven/Envelope.lean#L40)的最小值 |
| (7.15) | $g_i=Db(z)g_a(y)q_i$ | [输入方向](../ILeanSafeAutonomyCBF/EventDriven/Envelope.lean#L43) $q_i$ 对应的最小值与最大值 |

[精确证书](../ILeanSafeAutonomyCBF/EventDriven/Envelope.lean#L59)要求上下界在域上有效且实际取到。安全的同步中心与非负半径给出非空见证 [EVT-029](TheoremIndex.md#evt-029)。当有限坐标构成连续线性等价、$X$ 闭且 $b$ 连续时，该域紧 [EVT-030](TheoremIndex.md#evt-030)。进一步取 $b\in C^1$、$\alpha_1$ 在非负半轴连续，结合仿射模型的连续性得到全部极值与联合极值 [EVT-031](TheoremIndex.md#evt-031)。

这些是充分条件。[闭域正例](../Tests/RobustExtrema.lean#L16)直接调用存在性定理。同一标量模型若限制 $X=(-\infty,2)$，漂移项 $-y$ 可趋近 $-2$ 却无法取得最小值，见[开域检验](../Tests/RobustExtrema.lean#L41)。此时仍可使用[逐点有效的保守界](../ILeanSafeAutonomyCBF/EventDriven/RobustRow.lean#L20)。有限采样所得最小值可能高于真正的下确界，单凭样本无法充当这类证书。

<a id="sign721"></a>

### (7.15)–(7.16) · 未知控制符号如何进入求解

对每列先同时求出有序端点 $\ell_i,h_i$。将输入坐标 $u_i$ 沿方向 $q_i$ 合成物理命令 $v=\sum_i u_i q_i$。非负输入取下端点，负输入取上端点，零输入贡献为零 [EVT-032](TheoremIndex.md#evt-032)。有

$$
m_i(u_i)=\min(\ell_i u_i,h_i u_i)\le g_i u_i,\qquad
L_j(u)=j+\sum_i m_i(u_i).
$$

[EVT-033](TheoremIndex.md#evt-033) 和 [EVT-034](TheoremIndex.md#evt-034) 分别证明乘积下界与最小值公式，[EVT-035](TheoremIndex.md#evt-035) 汇总各列。有效双侧界已覆盖系数变号的情形。仅知道系数符号，不能据此确定最优输入的符号。例如 $\ell=1,h=3,u=-2$，常数为 2，错用下端点会给出 0，真实最坏值为 $-4$，见[负输入检验](../Tests/SignedBounds.lean#L22)。

**避免先知道解再构造问题。** 取自由辅助量 $r_i$，同时加入

$$
r_i\le\ell_i u_i,\qquad r_i\le h_i u_i,\qquad j+\sum_i r_i\ge0 .
$$

存在这样的 $r$ 当且仅当 $L_j(u)\ge0$ [EVT-036](TheoremIndex.md#evt-036)。正向用 $r_i\le m_i$，反向取 $r_i=m_i$。该条件恰对应**独立**系数盒内每个向量都达标 [EVT-037](TheoremIndex.md#evt-037)。若两列总为 $(t,1-t)$，$0\le t\le1$，它们各自的最小值不能同时实现。取 $u=(1,1),j=-1$，真实值恒为零，盒下界为 $-1$，见[耦合列算例](../Tests/SignedBounds.lean#L49)。

<a id="row721"></a>

### (7.16) 与备注 7.1 · 哪些保守性可以消除

[EVT-038](TheoremIndex.md#evt-038) 从极值证书推出端点有序。原式用 $s=\min F+\min K+\min D$，备注使用 $j=\min(F+K+D)$。二者都给出有效下界 [EVT-039](TheoremIndex.md#evt-039)、[EVT-040](TheoremIndex.md#evt-040)。在同一域上有

$$
s\le j,\qquad L_s(u)\le L_j(u)\le F+K+D+\sum_i g_i u_i .
$$

- [EVT-041](TheoremIndex.md#evt-041) 在联合极小点上逐项比较。[EVT-042](TheoremIndex.md#evt-042) 进一步证明，**两界相等当且仅当三项存在共同极小点**。在联合极小点上，三个非负差额的和为零，故各自为零。反例 147 恰有[共同见证](../Tests/RobustHold.lean#L72)。
- [EVT-043](TheoremIndex.md#evt-043) 给出可行集包含关系。[EVT-044](TheoremIndex.md#evt-044) 展开式 (7.6)，[EVT-045](TheoremIndex.md#evt-045) 证明最后一个不等式，前提是三元组属于搜索域。联合方法仍可能因输入列之间或列与其余项之间的耦合而保守。
- 当输出微分非零且速差严格在盒内时，最后一个不等式严格成立 [EVT-046](TheoremIndex.md#evt-046)。这一步是下面边界论证的关键。

**严格改善的算例。** 取 $\dot y=-y+u$，$b=\alpha_1=\mathrm{id}$，$y\in[-2,2]$，误差和速差半径均为 1，$y+e\ge0$。漂移、比较和速差项[分别最小化](../Tests/JointExtrema.lean#L58)得到 $-2,0,-1$。三项之和为 $e+d$，[共同搜索](../Tests/JointExtrema.lean#L85)得到 $-2$。前者要求 $u\ge3$，后者要求 $u\ge2$。本例后者与[域内逐点要求](../Tests/JointExtrema.lean#L102)等价，前者恰好多排除 $[2,3)$，见[精确差集](../Tests/JointExtrema.lean#L115)。

<a id="boundary721"></a>

### 原证明的循环在哪里

原书第 100 页从式 (7.18) 推出模型盒与两类误差界时，一并写入 $y(t)+e(t)\in C_1$。然而 $C_1=\{z:b(z)\ge0\}$ 且 $y+e=x$，这已经等于待证的真实状态安全性。若直接从极值比较推导整段安全，便在使用比较之前假定了它的适用条件。这个缺口和整组等号的读法相互独立。

采用局部边界论证，先令 $h(t)=b(x(t))$。连续、初始非负且在右端点以前的每个零点有严格正的段内导数，就能推出整个闭段非负 [EVT-047](TheoremIndex.md#evt-047)。理由是正值处由连续性保持，零点处由右差商保持，再用闭性延至终点。仅要求每个零点导数非负并不足够，$h(t)=(1-t)^3$ 在 $t=1$ 导数为零，之后变负，见[光滑穿越检验](../Tests/StrictBoundary.lean#L37)。这一检验只针对单条标量轨迹上的弱零点条件。

在零点固定 $y,e$，此时 $b(y+e)=0$ 已经满足安全筛选。所有满足 $|d'|\le\nu$ 的替代速差都属于同一搜索域。若 $L=Db(y+e)\ne0$，可取 $Lq>0$。实际速差 $d$ 在各分量上严格处于盒内，有限个分量允许同时选足够小的 $\epsilon>0$，使 $d-\epsilon q$ 仍在闭盒内，而

$$
L(d-\epsilon q)=Ld-\epsilon Lq<Ld .
$$

故 $Ld$ 严格高于任一全盒下界 [EVT-048](TheoremIndex.md#evt-048)。把固定的漂移和比较项移回即可得到严格鲁棒行下界。这是对**搜索域**的比较，不要求替代速差对应另一条真实轨迹。若把域缩成耦合的可达集合，必须重新证明允许这样的扰动。[速差在面上](../Tests/StrictBoundary.lean#L63)或[微分为零](../Tests/StrictBoundary.lean#L68)时，严格改进均可能消失。

<a id="safety721"></a>

### 定理 7.1 · 单保持区间条件修正版

给定闭区间 $[a,b_\ast]$ 和固定物理指令 $v=\sum_i u_i q_i$。[共同解](../ILeanSafeAutonomyCBF/Dynamics/ModelMatching.lean#L133)要求指令合规，且真实轨迹 $x$ 和模型轨迹 $y$ 在同一段上分别满足各自的动力学。起点 $b(x(a))\ge0$，`C.center` 等于 $y(a)$，$\alpha_1(0)=0$。选定有效极值证书并验证该输入的鲁棒行非负。

1. **确认微分非零。** 输出为一阶意味着至少两个输入产生不同输出速率，故 $Db(x(t))\ne0$ [EVT-049](TheoremIndex.md#evt-049)。只知道坐标相对阶还不够，见[反例 145](Assumptions.md#coordinate-145)。
2. **只在零点进入搜索域。** 若三组界在闭段成立且速差在半开段严格达标，则在半开段的每一个零点，刚才的严格比较给出 $\dot h(t)+\alpha_1(0)>L_j(u)\ge0$。由零点引理得闭段安全，随后才在全部时刻用非严格比较推出真实 CBF 不等式 [EVT-050](TheoremIndex.md#evt-050)。段末的速差允许取等号。
3. **按当前指令确定触界时刻。** 给出[精确分项极值](../ILeanSafeAutonomyCBF/EventDriven/Envelope.lean#L59)、真实和模型输出的一阶证书及沿段连续的真实速度。按起点刚选定的指令核对[严格起步](../ILeanSafeAutonomyCBF/EventDriven/Trigger.lean#L58)，即状态误差、速度误差和模型位移的每个分量均严格入盒。要求 $b_\ast>a$，在 $b_\ast$ [至少一个分量触界](../ILeanSafeAutonomyCBF/EventDriven/Trigger.lean#L50)，且 $(a,b_\ast)$ 内从未触界。这些条件提供第 2 步所需的界。[EVT-051](TheoremIndex.md#evt-051) 返回

$$
\forall t\in[a,b_*],\qquad b(x(t))\ge0,\qquad
Db(x(t))F_{\mathrm{plant}}(x(t),v)+\alpha_1(b(x(t)))\ge0 .
$$

4. **覆盖不触发的有限段。** 保持真实速度沿段连续、三组监测量严格起步等条件，若在 $(a,b_*]$ 没有触界，则可应用 [EVT-052](TheoremIndex.md#evt-052)，无需假设下一事件存在。[反例 147 的安全前缀](../Tests/RobustHold.lean#L48)按首次分量触界调用第 3 步，在[截短区间](../Tests/RobustHold.lean#L78)上改用联合界和无触发分支。两次调用均未把整段安全作为输入。

在上述共同执行、驻域、初值和监测条件下，[核心结论](../ILeanSafeAutonomyCBF/EventDriven/Safety.lean#L39)使用真实输出的一阶性质、有效逐点下界和比较函数零点条件。它无需额外假设模型输出同阶、每个安全状态都有 HOCBF 见证或控制是最优解。**没有证明所有附加条件分别必要。** 结论针对给定共同解，未从坐标表推断共同解存在，未推出重置后下一指令可行、无事件聚积或全时前向不变性。

<a id="hold-domains"></a>

#### EVT-051 的三个域与切换端点

[单段声明](../ILeanSafeAutonomyCBF/EventDriven/Safety.lean#L77)中的三个域分工如下。第一列对应 Lean 参数，第二列列出调用时要提供的事实。

| 域 | 所需证据 |
| --- | --- |
| `D` | 真实输出在此域有一阶输入证书，且整段 $x(t)\in D$。 |
| `C.X` | 整段模型状态 $y(t)\in C.X$。这是将模型状态放入搜索盒的条件之一。 |
| `B` | 模型输出在此域有一阶相对阶证书，作为 [`MatchesOutput`](../ILeanSafeAutonomyCBF/Dynamics/ModelMatching.lean#L51) 的第二项。声明没有要求 $y(t)\in B$。 |

调用 [EVT-051](TheoremIndex.md#evt-051) 时仍须提供完整的 `MatchesOutput`。证明向 [`Bound.on_hold`](../ILeanSafeAutonomyCBF/EventDriven/Safety.lean#L39) 传入第一项 `hdeg.1`。[`LowPiece`](../ILeanSafeAutonomyCBF/EventDriven/LowSequence.lean#L21) 也只保存真实侧一阶证书和两条轨迹各自的驻域条件。[下游回归](../integration/Downstream/IntegralDemo/RobustHold.lean#L108)选 $D=[0,1]$、`C.X = univ`、$B=\{0\}$。模型轨迹 $y(t)=t$ 对每个 $0<t\le1$ 都在 $B$ 外，仍能直接调用 EVT-051 得到全闭段的两项结论。

同一条指令在 $a$ 是刚选定的新指令，到 $b_\ast$ 则是切换前的旧指令。结论包含旧指令下的终点值。下一段须按其新指令重新计算速差并核对严格内点，见[反例 152](Assumptions.md#restart-conflict-152)。两段的速差不能靠状态同步直接等同。

<a id="program721"></a>

### (7.17) · 输入约束、松弛和目标

[事件问题](../ILeanSafeAutonomyCBF/EventDriven/Program.lean#L28)沿用第 2 章的 `PointProblem`。给定事件处的模型状态 $y$、目标 $K$、输入盒、正罚权 $p$，取 $V(y)=\lVert y-K\rVert^2$，物理命令 $v=\sum_i u_i q_i$。事件处核对三项

$$
v\in U,\qquad L_s(u)\ge0,\qquad
L_{f_a}V(y)+L_{g_a}V(y)v+\epsilon V(y)\le\delta .
$$

[EVT-053](TheoremIndex.md#evt-053) 给出逐点等价。自由松弛只作用于 CLF，故事件问题可行当且仅当存在同时满足输入盒及鲁棒行的输入 [EVT-054](TheoremIndex.md#evt-054)。引入两端约束后，原可行决策与最优决策各自恰为提升问题相应集合的投影 [EVT-055](TheoremIndex.md#evt-055)、[EVT-056](TheoremIndex.md#evt-056)。前提是辅助量没有额外代价或限制，且物理命令、模型状态和目标保持一致。

**代数行与导数行。** [EVT-053 的证明](../ILeanSafeAutonomyCBF/EventDriven/Program.lean#L76)只用 `Q.inputs_eq` 替换输入集并重排合取，无需求导。给出正时长、同一常指令的共同解且 `y 0 = Q.y`，若 $V$ 在模型起点 Fréchet 可微，则 [EVT-259](TheoremIndex.md#evt-259) 可将第三项解释为模型复合函数的初始右导数加 $\epsilon V(y(0))$。闭段导数判据还要核对两侧初值和沿途每个模型状态处的可微性，见 [EVT-260](TheoremIndex.md#evt-260) 与 [P2-02 的两条路线](#model-clf)。

- [可微正例](../Tests/ModelCLF.lean#L96)在最大范数下逐点证明光滑性。[反例 158](Assumptions.md#max-norm-158)中，代数门槛为 1，实际初始右导数为 2，计入衰减项后的门槛为 3。
- 即使 $V$ 光滑，事件点可行也不能代替整段可行。[下游回归](../integration/Downstream/IntegralDemo/ModelCLF.lean#L144)固定同一条路径和常松弛 $d$，证明三项事件条件均成立且整段条件失败，当且仅当 $1\le d<5$。这里的 1 与 5 属于该标量算例。

[积分接口](../ILeanSafeAutonomyCBF/EventDriven/Program.lean#L49)记录

$$
J=\int_0^T\bigl(\lVert v(t)\rVert^2+p\delta(t)^2\bigr)\,dt .
$$

输入与松弛同为常值时，已证可积且 $J=T(\lVert v\rVert^2+p\delta^2)$ [EVT-057](TheoremIndex.md#evt-057)。冻结事件数据并比较**同一正时长**的常值决策，单点与积分最优性等价 [EVT-058](TheoremIndex.md#evt-058)。[可行最优例](../Tests/EventProgram.lean#L54)另验[同长积分下界](../Tests/EventProgram.lean#L66)，[无解例](../Tests/EventProgram.lean#L76)检验输入盒与鲁棒行的冲突。

**沿轨迹实施式 (7.17)。** [`FeasibleOn`](../ILeanSafeAutonomyCBF/EventDriven/Program.lean#L134)要求正时长、固定初始数据、同一保持输入的共同解、固定鲁棒行与沿模型状态逐时满足的 CLF 行。允许松弛 $\delta(t)$ 随时间变化。[EVT-059](TheoremIndex.md#evt-059) 证明整个保持段只需同一个辅助向量。[`IsOptimalOn`](../ILeanSafeAutonomyCBF/EventDriven/Program.lean#L146) 要求实际目标可积，并与同一初始数据和时长下所有可行且代价可积的竞争解比较，竞争轨迹可以各不相同。

**起点可行、整段失效。** [共同保持轨迹](../Tests/EventHorizon.lean#L27)取 $\dot x=\dot y=-1+u$，两侧从零出发，$u=2$，$0\le t\le1$，输入盒为 $[-2,2]$。给定代数鲁棒行 $-1+\min(u,2u)\ge0$。模型目标为零且 $\epsilon=1$，故 $y(t)=t$，CLF 左端为 $2t+t^2$。[零松弛](../Tests/EventHorizon.lean#L39)在起点通过，却在终点需要至少 3 的松弛。改用[时变松弛](../Tests/EventHorizon.lean#L49) $\delta(t)=2t+t^2$ 即可，并可[沿用同一辅助量](../Tests/EventHorizon.lean#L56)。另选 $u=1,\delta=0$，轨迹恒在目标处，硬约束使每个竞争输入都至少为 1，故[该决策在本例的整个固定时域上最优](../Tests/EventHorizon.lean#L62)。这里验证优化约束的量词，没有把算例给定的代数行当作真实安全证书。

使用通常的有限维欧氏平方范数和仿射行时可按二次规划求解。一般赋范空间上的代价接口不自动提供二次性。使用者仍需确认方向能表示所需物理输入、模型 CLF 可微、极值证书适用于该段。事件处的 CLF 行无法单独保证整个保持段都合规。上述固定时域结论不推及事件时间随决策变化的多段动态最优控制。

<a id="objective-transfer"></a>

### P2-03 · 式 (7.17) 的最优解何时也使式 (2.17) 最小？

[主库实现](../ILeanSafeAutonomyCBF/EventDriven/ObjectiveTransfer.lean) · [反例 159](Assumptions.md#objective-159) · [独立下游](LibraryUsage.md#objective-transfer) · [验收台账](Chapter7Remediation.md#p2-03)

**先固定比较范围。** 原书第 14–15 页（PDF 第 31–32 页）的式 (2.17) 允许一般严格递增运行代价 $C$，将终端误差计入目标。式 (2.18)–(2.19) 给出状态和输入约束。式 (2.20) 改用松弛罚项和 CBF、CLF 行，原书已指出两问题一般不等价。第 98–99 页（PDF 第 114–115 页）式 (7.7) 和 (7.17) 均积分物理输入的平方范数及松弛罚项，后者换用鲁棒行 (7.16)。冻结代价是求解事件决策时使用的单点代价。

| 比较对象 | 允许的竞争者 | 能推出的结论 |
| --- | --- | --- |
| [冻结点](../ILeanSafeAutonomyCBF/EventDriven/Program.lean#L59) | 同一组事件数据下满足冻结约束的决策 | 固定同一正时长且指令和松弛都为常值时，积分只乘以正因子 $T$，见 [EVT-058](TheoremIndex.md#evt-058)。 |
| [全段可行](../ILeanSafeAutonomyCBF/EventDriven/Program.lean#L134)且松弛为常值 | 指令和松弛均恒定，模型 CLF 随状态更新 | [EVT-266](TheoremIndex.md#evt-266) 从闭段提取起点可行性。[EVT-267](TheoremIndex.md#evt-267) 表明冻结最优对若能全段执行，仍优于或等于每个全段可行常值对。 |
| [单保持段最优](../ILeanSafeAutonomyCBF/EventDriven/Program.lean#L146) | 每个竞争者有各自的轨迹、常指令和时变松弛，要求可行且代价可积 | 前一行不够。反例 159 中[只改变松弛](../Tests/ObjectiveTransfer.lean#L101)便能把积分从 $1/5$ 降至 $13/75$。 |
| [原始 OCP 最优](../ILeanSafeAutonomyCBF/OptimalControl/Problem.lean#L68) | 含时变输入的全部原始可行、运行代价可积的经典解 | 必须覆盖未必可由单保持段生成的竞争者，同时核查代价的变化。 |

**一、罚项差控制排序。** 在同一原始时域 $[0,T]$ 上，记 $J$ 为原始代价，$I$ 为事件积分代价，$j$ 为冻结点代价。取 $C(r)=r^2$（$r\ge0$），记 $\lambda$ 为原始终端权重，$p$ 为松弛罚权。对同一物理输入 $u$ 和给定的原始轨迹 $x$ 定义[罚项差](../ILeanSafeAutonomyCBF/EventDriven/ObjectiveTransfer.lean#L56)

$$
\Delta(x,\delta)=\lambda\lVert x(T)-K\rVert^2-\int_0^T p\delta(t)^2\,dt.
$$

[EVT-269](TheoremIndex.md#evt-269) 从两侧运行项的可积性推出松弛罚项可积，得到 $J=I+\Delta$。当指令与松弛恒定时，[EVT-268](TheoremIndex.md#evt-268) 将积分罚项化为 $Tpd^2$，[EVT-270](TheoremIndex.md#evt-270) 得到 $J=Tj+\Delta$。这些是数值恒等式，是否来自可行轨迹要另行核查。

对两个决策 A、B，[EVT-271](TheoremIndex.md#evt-271) 与 [EVT-272](TheoremIndex.md#evt-272) 给出精确分界

$$
\begin{aligned}
J_A\le J_B&\iff\Delta_A-\Delta_B\le I_B-I_A,\\
J_B<J_A&\iff I_B-I_A<\Delta_A-\Delta_B .
\end{aligned}
$$

若 $I_A<I_B$，第二行就是反序条件。[反例 159 的直接计算](../Tests/ObjectiveTransfer.lean#L34)给出 $I_B-I_A=1/20$、$\Delta_A-\Delta_B=7/100$。两条路径使用完全准确的模型，[三项监测均未触发](../Tests/ObjectiveMonitor.lean#L58)，[分项取界](../Tests/ObjectiveMonitor.lean#L76)与[联合取界](../Tests/ObjectiveMonitor.lean#L101)也给出相同基项下界 $7$。因此这一差异可以单独由目标替换产生。

反过来，[EVT-273](TheoremIndex.md#evt-273) 在两侧罚项差相等时保持排序。[对照正例](../Tests/ObjectiveTransfer.lean#L52)沿用相同系统，对于 $0\le u\le1/2$ 固定 $d=1-u$，整段可行且 $\Delta=0$。[排序等价](../Tests/ObjectiveTransfer.lean#L65)限于这样选取松弛的决策族，不能直接扩展到自由选择松弛的优化问题。

**二、怎样证明原始最优性。** 有两条可复用的证明路线。

1. [EVT-274](TheoremIndex.md#evt-274) 给出充要判据。先验证候选原始可行和代价可积，再给每一个原始可行、运行代价可积的竞争者指定一条使事件代价可积的松弛。逐个核查第一行的不等式即可。这里的松弛只辅助分解代价，无须满足 CLF 行。若要求每个竞争者先通过额外的事件约束，就可能缩小原可行域。
2. [EVT-275](TheoremIndex.md#evt-275) 用一个统一下界处理冻结点。若 $z_*$ 是冻结最优对，固定 $a>0,c\in\mathbb R$，给每个原始竞争者 $(y,v)$ 构造一个冻结可行对 $w$，满足 $a\,j(w)+c\le J(y,v)$。再验证候选 $(x,u)$ 原始可行、可积且 $J(x,u)\le a\,j(z_*)+c$。于是

$$
J(x,u)\le a\,j(z_*)+c\le a\,j(w)+c\le J(y,v).
$$

竞争者可以随时间改变控制。[下游正例](LibraryUsage.md#objective-transfer)将其终点映射到冻结决策，并用能量界证明下界。该路线无需原始运行代价为平方，只要证明所需不等式。它也不自动保证最优指令可以执行整段，所以正例[单独验证闭段](../integration/Downstream/IntegralDemo/ObjectiveTransfer.lean#L112)。

[EVT-276](TheoremIndex.md#evt-276) 对 `IsOptimalOn` 给出对应版本，比较对象换成可行且代价可积的实际保持段，允许不同的松弛轨迹。[起点即目标的正例](../Tests/ObjectiveTransfer.lean#L118)同时核验[从保持段迁移](../Tests/ObjectiveTransfer.lean#L136)与[全部竞争者的罚项差判据](../Tests/ObjectiveTransfer.lean#L155)。

<a id="verify-robust721"></a>

### 复验修正版及反例

```powershell
lake --no-cache build Tests.Counterexamples.RobustVectorTrigger Tests.RobustHold
lake --no-cache build Tests.RobustExtrema Tests.JointExtrema Tests.StrictBoundary
lake --no-cache build Tests.SignedBounds Tests.EventProgram Tests.EventHorizon
lake --no-cache build Tests.Counterexamples.ObjectiveReversal Tests.ObjectiveMonitor Tests.ObjectiveTransfer
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.ObjectiveTransfer
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.RobustHold
```

[下游正例](../integration/Downstream/IntegralDemo/RobustHold.lean#L96)仅导入总入口，直接调用修正版。开发时另以本地路径建立空白 Lake 客户端，复用已锁定的依赖检出，单独生成依赖清单并构建、重放该模块。

<a id="high-hold"></a>

## 第 7.2.2 节 · 高相对阶约束与定理 7.2

书页 103–105，PDF 第 119–121 页，止于定理 7.2 后的同步说明。令 $x$ 为真实状态，$y$ 为模型状态，$e=x-y$，$m>1$。**本节验证了单个保持区间上的条件修正版。** [反例 148](Assumptions.md#mixed-evaluation-148)表明，仅由两侧相对阶相同无法直接导出式 (7.21) 所需的混合点消项。为避免把错误的展开送进优化器，先建立真实递推与候选层的联系，再在完整输入列上取界。

| 原书 | 本次核查的结果 | 证据 |
| --- | --- | --- |
| (7.21) | 二阶完整展开及任意阶递推。冻结误差的形式另验系数。 | [链式法则](#chain722) · [输入列](#row722) |
| (7.22)、(7.31) | 按阶、按分量监测，终点取旧段导数。 | [严格起步与首次触界](#trigger722) |
| (7.23)–(7.28) | 交集非空、紧性、极值存在各有独立条件。 | [联合域](#extrema722) |
| (7.29) | 按指令符号选取列端点，证明下界与严格改善。 | [保守性算例](#row722) |
| (7.30) | 分开处理冻结点态问题、固定时长常决策和沿段约束。 | [可行与取优](#program722) |
| 定理 7.2 | 已有共同解上，从所有低层初值推出整段真实高阶安全，含终点。 | [证明](#safety722) · [下游复验](LibraryUsage.md#high-hold) |

<a id="chain722"></a>

### 式 (7.21) · 先确定究竟在对谁求导

令 $v=\dot y$、$w=\dot e$、$A=\ddot y$、$d=\ddot e$。所有输出微分都在 $x=y+e$ 处评价。二阶求导给出

$$
\begin{aligned}
\ddot b(x(t))={}&Db(x)A+D^2b(x)[v,v]+Db(x)d\\
 &+D^2b(x)[v,w]+D^2b(x)[w,v]+D^2b(x)[w,w].
\end{aligned}
$$

[EVT-060](TheoremIndex.md#evt-060) 展开双线性项，[EVT-061](TheoremIndex.md#evt-061) 对重构速率求导，[EVT-062](TheoremIndex.md#evt-062) 识别二阶时间导数，[EVT-063](TheoremIndex.md#evt-063) 代入共同保持解。模型加速度为 $D_y F_a(y,u)F_a(y,u)$，其中 $F_a(y,u)=f_a(y)+g_a(y)u$。固定输入并不使混合项自动消失。

- 若把式 (7.21)、(7.26) 的记号按普通空间高阶偏导理解，二阶时 $D^2b$ 是双线性映射，单独给出 $\ddot e$ 无法得到标量。最高阶误差项在二阶公式中为 $Db(x)\ddot e$。[线性输出](../Tests/SecondOrder.lean#L50)的二阶空间微分为零，真实输出加速度仍为 2。
- [平方输出测试](../Tests/SecondOrder.lean#L80)取 $y=e=t$，$b(z)=z^2$。两个混合项各贡献 2，完整结果为 8。若将原书记号理解为对沿轨迹求导的简写，仍要交代这些项归入何处。
- [混合评价点测试](../Tests/Counterexamples/MixedEvaluation.lean#L413)区分 $Db(y)g_a(y)$ 与 $Db(x)g_a(y)$。误差速率本身也可能依赖输入。即使完整求和后抵消，先单独删去一项仍可能改变结果。

**一般阶的构造。** 在同一时间域 $T$ 上存放 [模型与误差序列](../ILeanSafeAutonomyCBF/EventDriven/HighJet.lean#L21) $z=(y,e_0,\ldots,e_{m-1})$，其中 $e_0=e$，$e_i=e^{(i)}$，另记 $d=e^{(m)}$。令 $V_0$ 为模型漂移与误差移位，$V_u$ 仅将模型输入写入第一栏，$Jd$ 仅将 $d$ 写入末槽。由 [EVT-064](TheoremIndex.md#evt-064) 和 [EVT-065](TheoremIndex.md#evt-065)，

$$
\dot z=V_0(z)+V_u(z,u)+Jd=(f_a(y)+g_a(y)u,e_1,\ldots,e_{m-1},d).
$$

对拟用的可微层 $H_i$，要求 $H_0(z)=b(y+e_0)$ 且在每个实际时刻、每个 $i+1<m$ 有

$$
H_{i+1}(z)=DH_i(z)\dot z+\alpha_{i+1}(H_i(z)).
$$

[`Consistent`](../ILeanSafeAutonomyCBF/EventDriven/HighJet.lean#L82)只检查根、可微性和低层等式，不含非负性。Lean 中 `P.α i` 对应数学记号 $\alpha_{i+1}$。用纯漂移生成低层时，可逐层验证 $DH_i(z)(V_u+Jd)=0$，见 [EVT-066](TheoremIndex.md#evt-066)。若验证失败，应改用含缺失项的层并重新验等式，或限制适用域。[EVT-067](TheoremIndex.md#evt-067) 在共同解上证明导数链，[EVT-068](TheoremIndex.md#evt-068) 用归纳法证明从第零层至末行，计算值逐一等于从 $b\circ x$ 直接求段内导数得到的物理递推。此方法没有把任意阶冻结公式视为已知恒等式。

<a id="trigger722"></a>

### 式 (7.22)、(7.31) · 哪个分量先触界

监测 $|c_j e|\le w_j$、$|c_j e^{(k)}|\le v_{k,j}$（$1\le k\le m$）和 $|c_j(y-y(a))|\le s_j$。取任一分量首次触界，不等整组同时取等。零阶单列，正阶包含最高阶。对同一保持段的观测量，[EVT-074](TheoremIndex.md#evt-074) 由模型连续和误差 $C^m$ 得到连续性，[EVT-075](TheoremIndex.md#evt-075) 和 [EVT-076](TheoremIndex.md#evt-076) 分别展开严格界与闭界，后者要求模型状态留在环境域。

[EVT-069](TheoremIndex.md#evt-069)、[EVT-070](TheoremIndex.md#evt-070) 给出严格内点的直接推论。起步严格且在 $b_*$ 首次触界，[EVT-071](TheoremIndex.md#evt-071) 给出 $[a,b_*)$ 严格界和 $[a,b_*]$ 闭界。若有限时域内没有触界，用 [EVT-072](TheoremIndex.md#evt-072)。若已给出整个未来的连续信号且分量有限，[EVT-073](TheoremIndex.md#evt-073) 给出唯一首次事件或永远严格在内的二分。重置状态使 $e(a)=0$ 时，仍须用新指令核实各阶初始裕量。

[三次误差测试](../Tests/HighTrigger.lean#L72)取 $e=t^3$，半径 $w=2,\ v_1=v_2=6$。在 $t=1$ 仅二阶触界，低阶仍严格在内。[截短](../Tests/HighTrigger.lean#L89)和[静止](../Tests/HighTrigger.lean#L101)覆盖无触发情形。

<a id="extrema722"></a>

### 式 (7.23)–(7.28) · 在什么集合上求极值

[`P.points`](../ILeanSafeAutonomyCBF/EventDriven/HighJet.lean#L73)存放 $(z,d)$，包含模型盒、零至最高阶误差闭盒和所有 $H_i(z)\ge0$（$i<m$）。后者依赖低阶误差槽。把导数槽作为独立候选量容许保守外包，不要求每一点都能够由同一输入实现。只有在沿解核实递推一致性后，这组不等式才对应真实高阶交集。

[EVT-077](TheoremIndex.md#evt-077) 在中心属于环境域、零误差序列通过所有低层约束且半径非负时给出非空见证。[EVT-078](TheoremIndex.md#evt-078) 要求模型盒和每个误差盒紧、各层连续，用有限乘积与闭约束证明交集紧。仅测量部分坐标不足以自动保证紧性。[EVT-079](TheoremIndex.md#evt-079) 还要求四个标量函数及每一输入列在域上连续，才得到 [`HighExact`](../ILeanSafeAutonomyCBF/EventDriven/HighJet.lean#L114) 的极值存在性。数值采样的极小值没有自动获得全域下界的资格。

<a id="row722"></a>

### 式 (7.24)–(7.29) · 完整末行与保守性

令 $L=DH_{m-1}(z)$，$b_{e_0}(y)=b(y+e_0)$，$q_i$ 为输入方向。下表列出构造事件行时实际使用的函数。

| 式号 | 取界对象 | 解释 |
| --- | --- | --- |
| (7.24) | $F=L_{f_a}^m b_{e_0}(y)$ | 冻结误差的漂移项 |
| (7.25) | $K=\alpha_m(H_{m-1}(z))$ | 最后一层比较函数 |
| (7.26) | $N=L(Jd)$ | 最高误差导数贡献 |
| (7.27) | $O=L(V_0)-F$ | 保留移位和低层比较函数求导等贡献 |
| (7.28) | $G_i=L(V_u(z,q_i))$ | 实际输入列，分别取下界与上界 |

[EVT-080](TheoremIndex.md#evt-080) 证明末行恒为 $F+O+K+N+\sum_i G_i u_i$。若另证 $L\circ J=Db(x)$ 且每个 $G_i$ 等于冻结列 $L_{g_a q_i}L_{f_a}^{m-1}b_{e_0}(y)$，可用 [EVT-081](TheoremIndex.md#evt-081) 恢复修正的冻结形式。这个等式只识别末行，低层检验仍不可少。

[EVT-082](TheoremIndex.md#evt-082) 将四项极小值和列界组合成 `HighBound`。对输入符号未知的情形，用两个端点乘积的较小值。零指令下两者都是零。式 (7.29) 的认证形式为

$$
\rho(u)=F_{\min}+O_{\min}+K_{\min}+N_{\min}
+\sum_i \min\{G_i^- u_i,G_i^+ u_i\}\ge0.
$$

[EVT-087](TheoremIndex.md#evt-087) 对域内点保证 $\rho(u)\le H_m$。这里不要求列在域上同号。若最高阶误差严格在盒内且 $L\circ J\ne0$，[EVT-088](TheoremIndex.md#evt-088) 固定其余量，沿使泛函下降的方向小幅扰动 $d$，得到 $\rho(u)<H_m$。这一步利用了最高阶闭盒与低层安全约束的独立性。

**分项取界与保守性。** 原书第 104 页式 (7.28) 后提出进一步拆分各项以降低保守性。在同一搜索域 $S$ 上，若四个分项及其和均取得最小值，则比较方向相反。[EVT-083](TheoremIndex.md#evt-083) 允许用联合最小值替换分项和，[EVT-084](TheoremIndex.md#evt-084) 给出

$$
\min_S F+\min_S O+\min_S K+\min_S N\le \min_S(F+O+K+N).
$$

由 [EVT-085](TheoremIndex.md#evt-085)，等号成立当且仅当四项有共同极小点。保持输入列界不变时，[EVT-086](TheoremIndex.md#evt-086) 证明对任意指令 $u$，分项行的值不超过联合行的值。因此分项取界只能保持或缩小通过鲁棒行的输入集合。若同时改变搜索域或列界，需另行比较。

**严格差距。** [二阶阻尼系统](../Tests/HighJoint.lean#L45)取 $\dot y=(v,-2v+u)$，$y=(2,v)$，$-1\le v\le1$，误差各槽为零。四项 $F,O,K,N$ 依次为 $-2v,v,2+v,0$。[分项取界](../Tests/HighJoint.lean#L112)得到 $-2$，[联合取界](../Tests/HighJoint.lean#L148)得到 $2$。通过[一致性](../Tests/HighJoint.lean#L161)和[冻结展开](../Tests/HighJoint.lean#L180)后，末行为 $2+u$。分项行要求 $u\ge2$，联合行只要求 $u\ge-2$，故[零输入被分项行排除](../Tests/HighJoint.lean#L206)。该比较限于事件点。

<a id="program722"></a>

### 式 (7.30) · 何时可行，何时有最优解

[EVT-089](TheoremIndex.md#evt-089) 证明列界有序。[事件程序](../ILeanSafeAutonomyCBF/EventDriven/HighProgram.lean#L34)把余项下界计入漂移常数一次，沿用式 (7.17) 的输入盒、模型 CLF 松弛和代价 $\|u_{\rm phys}\|^2+p\delta^2$，$p>0$。用辅助变量分别限制在两端乘积之下，可以同时求解指令和符号相关的行。[EVT-090](TheoremIndex.md#evt-090) 证明提升前后有最优解等价。

- 自由松弛下，[EVT-092](TheoremIndex.md#evt-092) 把点态可行性化为同一指令通过输入盒与鲁棒行。若输入盒在指令空间的原像紧，[EVT-091](TheoremIndex.md#evt-091) 证明可行即取优。若合成指令后再取盒坐标能逐项还原原指令，[EVT-093](TheoremIndex.md#evt-093) 直接得到有最优解的充要条件。
- [双积分器测试](../Tests/HighProgram.lean#L107)取状态 $(b_0,-b_0)$，$b_0\ge0$，输入盒 $[-2,2]$。余项为 $-b_0$，可行及取优当且仅当 $b_0\le2$。零半径搜索域只用于隔离余项，不能用于证明严格起步。
- 原式含时间积分。对同一正时长和冻结约束下的常决策，复用[积分比较](TheoremIndex.md#evt-058)。若按实际模型轨迹逐时实施 CLF，须验证[整段可行性](TheoremIndex.md#evt-059)。一般赋范空间未必给出二次目标。这里没有证明变时长、多事件动态优化问题的全局最优性。

<a id="safety722"></a>

### 定理 7.2 · 单保持区间的条件修正版

**结论。** 给定正时长共同保持解，在下述条件下，[EVT-098](TheoremIndex.md#evt-098) 推出任意 $t\in[a,b_*]$ 均有 $b(x(t))\ge0$、各受约束层非负、末级残差非负。$b_*$ 为首次触界，终点采用旧段单侧导数。[EVT-096](TheoremIndex.md#evt-096) 将后两项合并为对真实输出递推的 $0\le i\le m$ 全部不等式。

1. 真实系统与模型执行同一允许常输入，模型状态留在环境域，中心为 $y(a)$。误差沿段为 $C^m$，逐点核实根、可微性和所有低层递推。相对阶用于构造及审查候选层，安全证明直接使用这些等式。
2. 起点全部 $m$ 个受约束层非负。各比较函数在负半轴非正，末比较函数在零点取零。只检查 $b$ 和最后一层会漏掉中间初值。[三阶测试](../Tests/HighBoundary.lean#L52)有 $\psi_0=t^2-t,\ \psi_1=t^2+t-1,\ \psi_2=t^2+3t$，末行严格正，但 $\psi_1(0)=-1$，$\psi_0(1/2)=-1/4$。
3. 有限观测与输入方向、各监测量严格起步、精确极值证书及非负鲁棒行。首次触界前最高阶误差系数非零。若已有全域有效界和整段监测证据，可改用 [EVT-097](TheoremIndex.md#evt-097)，鲁棒行严格为正时允许系数退化。若在指定有限段上没有触界，用 [EVT-099](TheoremIndex.md#evt-099)。

**为何没有预设安全。** 在当前安全点，[EVT-095](TheoremIndex.md#evt-095) 才把闭监测界和当前各层非负合成为搜索域成员关系。在半开段，若最高受约束层此时为零，则严格改善给出它的右导数严格为正。若该层为正，连续性即可保证右邻域非负。[EVT-094](TheoremIndex.md#evt-094) 在这个小区间上逐层向下应用标量比较，再用闭性和局部右延续覆盖整个闭段。此后重新应用末行下界，即使终点发生触界，也得到非严格的末行结论。严格改善是本证明采用的充分条件，未断言为唯一途径。

此结论没有证明任意给定输入均存在共同解，也没有保证重置后可行、事件不聚积或多段覆盖。反例 148 限定了原证明可以使用的消项步骤，两条轨迹保持安全，不能据此断言定理 7.2 的安全结论为假。

<a id="highest-tower"></a>

### P2-07 · 真实相对阶何时能保证严格改善？

**审查对象。** 原书第 103–105 页的式 (7.21)–(7.31) 与定理 7.2 涉及高阶输出、误差导数和受限极值。[EVT-097](TheoremIndex.md#evt-097) 在半开保持段上逐点要求鲁棒行严格为正或最高阶误差导数的系数非零。[EVT-098](TheoremIndex.md#evt-098) 采用后者与首次触界条件。若真实的最高阶误差导数处于误差盒内部，非零线性系数允许在盒内向减小末行的方向移动，因而实际末行严格高于鲁棒下界。这个论证只需要当前数据处于受限搜索域。

[反例 163](Assumptions.md#flat-163)检验一般层上删去上述条件的弱化命题。初值时两层和末行都为零，真实二阶输入系数至少为 $1/2$，模型误差恒为零。沿解满足低层递推，却在任意正时刻失安。关键在于沿解相等无法决定独立误差方向的微分。以下是项目证明的补充条件。

**规范漂移递推。** 对正阶 $m$，写 $z=(y,e_0,\ldots,e_{m-1})$，$J_i d$ 表示只向第 $i$ 阶误差分量加 $d$。令 $V(z)=(f_a(y),e_1,\ldots,e_{m-1},0)$。规范层采用已有的 [`HighData.tower`](../ILeanSafeAutonomyCBF/EventDriven/HighChain.lean#L57)，定义如下。

$$
H_0(z)=b(y+e_0),\qquad H_{i+1}(z)=DH_i(z)V(z)+\alpha_i(H_i(z)).
$$

1. [EVT-319](TheoremIndex.md#evt-319) 识别末个注入映射，[EVT-320](TheoremIndex.md#evt-320) 证明 $V(z+J_{i+1}d)=V(z)+J_i d$。模型漂移保持不变。
2. [EVT-321](TheoremIndex.md#evt-321) 对层数归纳证明 $j>i$ 时 $H_i(z+J_jd)=H_i(z)$。这是函数恒等式，因此平移后的微分也相同。代入递推式，[EVT-322](TheoremIndex.md#evt-322) 给出
   $$H_{i+1}(z+J_{i+1}d)-H_{i+1}(z)=DH_i(z)J_i d.$$
3. 在各层于 $z$ 可微的条件下，对上式的 $d$ 在零点求导。第 0 层对 $e_0$ 的偏微分为 $Db(y+e_0)$，逐层传递即得 [EVT-323](TheoremIndex.md#evt-323) 的对角偏微分公式。取 $i=m-1$ 得
   $$L_{\mathrm{err}}(z)=DH_{m-1}(z)\circ J_{m-1}=Db(y+e_0).$$
4. [EVT-324](TheoremIndex.md#evt-324) 只要求候选末个受约束层在该点邻域内等于规范层，且规范各层在该点可微。[EVT-325](TheoremIndex.md#evt-325) 和 [EVT-326](TheoremIndex.md#evt-326) 提供完整函数等式的常用版本和非零推论。[EVT-327](TheoremIndex.md#evt-327) 代入 $e_0=x-y$ 得到 $Db(x)$。这个推论允许非零模型误差。

**从局部相对阶推出输出正则。** 对控制仿射系统，假设在 $D$ 上相对阶为 $m$，$x$ 是 $D$ 的内点，且 $b,f,g$ 在 $x$ 处为 $C^m$。固定一个输入方向 $u$，令 $V_0(q)=g(q)u$、$V_{j+1}=[V_j,f]$。这里按 Mathlib 的向量场 Lie 括号约定把漂移放在右侧。[EVT-317](TheoremIndex.md#evt-317) 证明

$$
D(L_f^i b)(x)V_j(x)=L_g L_f^{i+j}b(x)u,\qquad i+j<m.
$$

归纳步使用 $L_{[V_j,f]}h=L_{V_j}L_f h-L_f L_{V_j}h$。当 $i+j+1<m$ 时，后一项所微分的函数由低阶消项在邻域内恒为零。取 $i=0,\ j=m-1$，若 $Db(x)=0$ 则首个非零输入行对每个方向都为零，与相对阶矛盾。这是 [EVT-318](TheoremIndex.md#evt-318)。只在单点满足低阶消项时，无法据此把该函数的导数置零。

**如何调用。** 有两种充分途径。可以直接核对重建状态处的 $Db\ne0$，这也适用于相对阶域边界。也可用 [EVT-328](TheoremIndex.md#evt-328) 的内点与光滑性条件获得非零系数。[EVT-329](TheoremIndex.md#evt-329) 将 EVT-097 的严格改善检查写为半开段上逐点满足 $R(u)>0$ 或 $Db(x(t))\ne0$。仍需非负鲁棒行、共同解、驻域、增益、初值、监测证据和沿解的低层递推一致性。仅有漂移塔表达式不会自动消去实际输入项，也不会自动保证 QP 有解。

| 核验 | Lean 结果 |
| --- | --- |
| 同一模型修正规范层 | [补回两项](../Tests/FlatCanonical.lean#L40)后，最高系数为位置投影，并且[任意输入下全盒一致](../Tests/FlatCanonical.lean#L65)。重算得到[基项精确最小值 $-5/2$](../Tests/FlatCanonical.lean#L217)，独立盒上的鲁棒约束无允许解。 |
| 零系数与严格行 | [常正输出](../Tests/TowerStrict.lean#L68)的最高系数为零，[严格正行仍推出整段安全](../Tests/TowerStrict.lean#L88)。这里只验证严格行分支，未给常数输出赋予相对阶。 |
| 单点域与开邻域 | $x'=1+u,\ b=x^2/2$ 仅在 [单点域](../Tests/TowerCritical.lean#L58) 可取得结构二阶。原点 $L_gL_fb=1$，但 [输出微分及规范最高系数均为零](../Tests/TowerCritical.lean#L119)。 |
| 阶数边界与高阶回归 | [一阶](../Tests/TowerStrict.lean#L35)直接得到位置投影。[三重积分器](../Tests/BracketDegree.lean#L27)的一重括号作用为零，二重括号对单位输入给出 1。 |
| 非零误差与取等的鲁棒行 | [独立下游](LibraryUsage.md#highest-tower)在同一应用中直接调用 EVT-097、EVT-098 和 EVT-329。验证保守行取零和原精确极值两种证书。 |

<a id="verify722"></a>

### 复验高阶接口

```powershell
lake --no-cache build Tests.Counterexamples.MixedEvaluation Tests.SecondOrder
lake --no-cache build Tests.Counterexamples.FlatHighest Tests.FlatCanonical Tests.TowerCritical
lake --no-cache build Tests.BracketDegree Tests.TowerStrict
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.HighestTower
lake --no-cache build Tests.HighBoundary Tests.HighTrigger Tests.HighProgram Tests.HighJoint
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.HighHold
```

[双积分器下游](LibraryUsage.md#high-hold)从总入口核实实际递推、精确极值和首次触界，并对[任意提前截止时刻](../integration/Downstream/IntegralDemo/HighHold.lean#L145) $0<c<1/2$ 证明 $[0,c]$ 上真实零至二阶递推非负。独立客户端可重放这三个模块。

<a id="multi-hold"></a>

## 单智能体多段安全与时间覆盖

本批接续[定理 7.1](#safety721)与[定理 7.2](#safety722)的单段条件版。目标分为两步。先证明已执行各段的安全性，再证明这些段是否覆盖所关心的每个时刻。即使每段都安全、每次都能重置到严格内点，第二步仍可能失败，见[反例 149](Assumptions.md#event-zeno-149)。

| 执行方式 | 实际可用的结论 | 还要检查的证据 |
| --- | --- | --- |
| 有限个已完成的保持段 | 闭前缀安全，包含最后一次触发时刻 | 各段共同执行、首次触界，必要的低层衔接 |
| 无穷多个有限保持段 | 每个已覆盖时刻安全 | 若目标是整个半轴，再证事件时刻趋正无穷 |
| 最后一次触发后永久保持 | 有限前缀与余下半轴均安全 | 用最后的固定指令给出余下半轴的共同解、证书与无触界证明 |
| 事件在有限时间聚积 | 仅凭逐段证明能得到极限以前的结论 | 极限处延拓及此后的执行需额外证明 |

<a id="coverage-clock"></a>

### 怎样从闭段证明拼接结论

复用采样时钟 [`Schedule`](../ILeanSafeAutonomyCBF/SampledData/Schedule.lean) 和[有限前缀覆盖](../ILeanSafeAutonomyCBF/SampledData/IntervalSafety.lean#L22)。给定一条真实轨迹 $x$，在每个 $J_n=[t_n,t_{n+1}]$ 上独立验证同一真实系统和该段模型共享指令。相邻段在同一真实状态换段。也可先拼接逐段解，再用 `IsExecution.solution_stitch` 得到每个闭段的解证明。模型、指令和误差导数可以在切换处改变。

对依赖当前段的性质 $S_n(t)$，假设它从段首传到整段，且旧段终点的 $S_n(t_{n+1})$ 能推出新段起点的 $S_{n+1}(t_{n+1})$。[EVT-100](TheoremIndex.md#evt-100) 逐段归纳到指定段。[EVT-101](TheoremIndex.md#evt-101) 使用所有段都能推出的同一命题得到闭前缀结论。[EVT-102](TheoremIndex.md#evt-102) 将归纳应用于任意有覆盖见证的时间集。所有有限前缀只要求实际用到的段有证书，时钟后续取值不代表另有可行执行。[EVT-103](TheoremIndex.md#evt-103) 把闭前缀接到永久保持的尾段上。

<a id="dwell-multi"></a>

### 首次触界何时排除 Zeno

把任一观测分量写成 $f$，阈值为 $r$，第 $n$ 段起点与终点为 $a,b$。对本段所有可能触发的分量，要求同一对 $\eta_n,L_n>0$ 满足

$$
|f(a)|+\eta_n\le r,\qquad
|f(t)-f(a)|\le L_n(t-a)\quad(a\le t\le b).
$$

[EVT-104](TheoremIndex.md#evt-104) 说明段内 Lipschitz 界足够。实际只需要相对本段起点的变化界，不要求跨切换点连续。若 $|f(b)|=r$，由三角不等式得到 $\eta_n\le L_n(b-a)$，这就是 [EVT-105](TheoremIndex.md#evt-105)。对一阶监测，[EVT-106](TheoremIndex.md#evt-106)、[EVT-107](TheoremIndex.md#evt-107) 分别给出严格起步和驻留下界。高阶情形 [EVT-108](TheoremIndex.md#evt-108)、[EVT-109](TheoremIndex.md#evt-109) 同时检查位移及零至最高阶误差。仅知道最高阶误差的幅值上界，并不能控制其变化速度。事件 2 从空间常数推导时间界的条件见 [P2-05](#rate-dwell)。

对于严格递增且每一项均有限的无限时钟，[EVT-110](TheoremIndex.md#evt-110) 给出精确判据

$$
[t_0,+\infty)\subseteq\bigcup_{n\ge0}J_n
\quad\Longleftrightarrow\quad
\sum_{n=0}^{N-1}(t_{n+1}-t_n)\longrightarrow+\infty
\quad\Longleftrightarrow\quad t_N\longrightarrow+\infty.
$$

[EVT-111](TheoremIndex.md#evt-111) 允许用任意可证的下界序列代替实际段长来给出充分条件。[EVT-112](TheoremIndex.md#evt-112) 处理统一正下界。特别地，起步裕量统一为至少 $\eta>0$、各段增长常数至多为 $L>0$ 时，$t_{n+1}-t_n\ge\eta/L$。[EVT-113](TheoremIndex.md#evt-113)、[EVT-114](TheoremIndex.md#evt-114) 把一阶或高阶实际首次触界和逐段证据直接接到时间覆盖，只要求

$$
\sum_{n=0}^{N-1}\frac{\eta_n}{L_n}\longrightarrow+\infty.
$$

用于比较的下界可以偏小，其部分和收敛不能反推出 Zeno。

| 样本 | 间隔 | 验证边界 |
| --- | --- | --- |
| [反例 149](../Tests/Counterexamples/EventZeno.lean#L368) | $2^{-(n+1)}$ | 有界真实轨迹、严格正鲁棒行、逐段首次触界，却只覆盖 $[0,1)$ |
| [谐和间隔](../Tests/EventDwell.lean#L74) | $1/(n+1)$ | 监测与时钟正例，间隔趋零且无统一正下界，仍覆盖半轴 |
| [二阶负向触界](../Tests/EventDwell.lean#L130) | $1/2$ | $e=-t^3/3$，$e''=-2t$，仅最高阶在负向触界，$\eta=1,L=2$ 的下界取等 |

<a id="sequence71"></a>

### 定理 7.1 · 多保持区间条件版

[`LowPiece`](../ILeanSafeAutonomyCBF/EventDriven/LowSequence.lean)保留每段各自的模型、域、搜索界、控制及监测数据。给定同一真实轨迹和输出，证书要求新指令可执行、通过鲁棒行、共同解驻域、真实速度连续和监测严格起步等。初始输出非负另行提供。这样，后续段的初始安全由归纳得到。

[EVT-115](TheoremIndex.md#evt-115) 在当前闭段使用有效全域下界，证明输出及当前指令的一阶残差非负。[EVT-117](TheoremIndex.md#evt-117) 归纳至前 $N$ 次触发，包含 $N=0$ 的初始时刻。[EVT-118](TheoremIndex.md#evt-118) 对任意有覆盖见证的 $I$ 给出

$$
b(x(t_0))\ge0\quad\Longrightarrow\quad
\forall t\in I,\ b(x(t))\ge0.
$$

若最后一次事件后永久不触发，[EVT-116](TheoremIndex.md#evt-116) 将同一个半轴解限制至每个所需闭段，应用无触界定理。[EVT-119](TheoremIndex.md#evt-119) 再接上有限前缀。没有找到下一次事件并不能代替“整个余下半轴有解且无触界”。

<a id="restart-multi"></a>

### 切换处怎样核查高阶初值与监测裕量

**物理低层。** 记 $h=b\circ x$，按各段自身的导数域计算

$$
\psi_0^J=h,\qquad
\psi_{i+1}^J=D_J\psi_i^J+\alpha_{i+1}(\psi_i^J).
$$

这里按书中习惯把第一个增益记作 $\alpha_1$，对应 Lean 的 `α 0`。对每次换段，可采用的充分条件为 $\psi_i^{J_n}(t_{n+1})\le\psi_i^{J_{n+1}}(t_{n+1})$，$0\le i<m$。[EVT-120](TheoremIndex.md#evt-120) 传递旧段的非负性。这个条件允许低层上跳，也强于只要求新值非负。末级残差不在这一条件中。

- [EVT-121](TheoremIndex.md#evt-121)、[EVT-122](TheoremIndex.md#evt-122) 提供一般阶的证明路径。若存在同一组状态函数 $\Phi_i$，$\Phi_0=b$，对 $i+1<m$ 满足 $D\Phi_i(z)F(z,u)+\alpha_{i+1}(\Phi_i(z))=\Phi_{i+1}(z)$，且具有所需可微性，则各段物理低层都等于 $\Phi_i(x)$，切换时相等。
- 二阶情形 [EVT-123](TheoremIndex.md#evt-123) 可直接从真实输出输入阶为 2 和两侧驻域解推出衔接。输入可跳变。[标量切换测试](../Tests/EventRestart.lean#L176)把一阶系统的输入从 1 换到 $-2$，状态连续但第一层值从 2 变至 $-1$。这个例子检验仅凭状态连续传递导数的风险，不满足二阶输入阶前提。

**监测裕量。** [EVT-124](TheoremIndex.md#evt-124) 证明，在状态同步、状态与位移半径为正并有新段解时，严格起步等价于新指令下的速差及二至最高阶误差导数逐项严格在界内。可先用[一阶重置判据](../ILeanSafeAutonomyCBF/EventDriven/Reset.lean#L81)检验速差。[三维重置测试](../Tests/EventRestart.lean#L138)中 $x=(t^3/3,t^2,t)$、$y=(0,0,t)$，起点状态和速差均为零，二阶误差为 $(0,2,0)$。相应半径为 2 时起点已触界，大于 2 时才严格起步。起点触界不等同于一次正延迟的首次事件。

<a id="sequence72"></a>

### 定理 7.2 · 多保持区间条件版

[`HighPiece`](../ILeanSafeAutonomyCBF/EventDriven/HighPiece.lean)在多段定理中共用物理输出、增益和阶数 $m>1$，逐段核实模型、实际输入、误差光滑性、递推一致性、有效界、严格起步及边界严格改善等单段条件。[EVT-125](TheoremIndex.md#evt-125) 证明物理低层初值和增广安全等价。[EVT-126](TheoremIndex.md#evt-126) 限制到闭子段时逐阶核对误差导数，保证新终点也对应同一保持解。[EVT-127](TheoremIndex.md#evt-127) 在首次触界的闭段上给出零至末级全部物理不等式。

- [EVT-129](TheoremIndex.md#evt-129) 从首段低层初值和换段衔接归纳到任意指定段，包括该段的末行非负。[EVT-130](TheoremIndex.md#evt-130) 得到非空有限闭前缀的真实输出安全。
- [EVT-132](TheoremIndex.md#evt-132) 对任意已覆盖的时间集证明物理输出非负。若半轴被覆盖，[EVT-131](TheoremIndex.md#evt-131) 对活动段进一步证明每个 $0\le i\le m$ 的物理层都非负。切换时旧段有自己的闭段结论，活动段的残差使用新指令，无需在切换点求双侧导数。
- 若从起点即永久保持，用 [EVT-128](TheoremIndex.md#evt-128)。若有限次事件后永久保持，用 [EVT-133](TheoremIndex.md#evt-133) 在最后事件另证从旧段到半轴末段的低层衔接，再得到整个半轴输出安全。见[一次制动与末次低层衔接](#brake-tail)。

**结论的量词。** 这些结果对每条满足证书的给定执行成立。未从单次 QP 可行推出后继指令一定存在，未证明任意重置律都满足裕量、全时解存在或无条件排除 Zeno。反例 149 也没有验证原书指定的累积补偿和最优选择。多智能体推广另见[第 7.2.3 节](#multi-agent)。

<a id="brake-tail"></a>

### P3-02 · 一次制动后永久静止

[EVT-133](TheoremIndex.md#evt-133) 的参数 $N$ 是最后一个有限窗口的下标。取 $N=0$ 时，前缀只有 $[0,1]$，恰有一次事件。前缀内部的 `join` 没有相邻窗口要比较，最后的 `link` 仍须把旧段接到 $[1,\infty)$。若从起点就永久保持，改用 [EVT-128](TheoremIndex.md#evt-128)。

**同一条物理轨迹。** 取二阶双积分器 $\dot p=v,\ \dot v=u$，输出 $g=p$，两级增益都取恒等映射。真实状态与模型状态相同。对[分段轨迹](../integration/Downstream/IntegralDemo/BrakePath.lean#L27)分别在两个闭域证明联合解，端点按各自域内的单侧导数计算。

| 时间域 | 保持输入 | 状态 $(p,v)$ | 监测结果 |
| --- | --- | --- | --- |
| $[0,1]$ | $-1$ | $(4+t-t^2/2,1-t)$ | $[0,1)$ 严格在界内。到 $1$ 时位置位移为 $1/2$，速度变化的绝对值首次达到 $1$。 |
| $[1,\infty)$ | $0$ | $(9/2,0)$ | 在 $1$ 重新定中心，此后位移和误差均为零，所有 $t>1$ 都无后继触界。 |

**两段的鲁棒约束。** 两个模型坐标的位移半径都为 $1$，状态误差及其一、二阶导数各分量的半径都为 $1/8$。以 $z=(z_p,z_v)$ 为中心，无输入部分为 $p_m+2v_m+e_p+2e'_p+e''_p$，故下界为

$$
z_p+2z_v-\left(1+2+\frac{1+2+1}{8}\right)=z_p+2z_v-\frac{7}{2}.
$$

当 $z_p\ge 9/8$ 且 $z_p+z_v\ge 9/4$ 时，把两个模型坐标各减 $1$，三个误差槽的位置分量各取 $-1/8$，仍满足搜索域的低层约束。[这个取值点](../integration/Downstream/IntegralDemo/BrakeBounds.lean#L63)证明下界可达，实际执行误差始终为零。两个中心都满足条件，最小值分别是 $5/2$ 和 $1$。输入系数为 $1$，加上各段输入后得到[鲁棒行](../integration/Downstream/IntegralDemo/BrakeTail.lean#L62) $3/2$ 与 $1$。

**末次重启传什么。** 物理层依次为 $\psi_0=p$、$\psi_1=p+v$、$\psi_2=p+2v+u$。初值的两层为 $4,5$。在 $t=1$，[两侧的低层](../integration/Downstream/IntegralDemo/BrakePath.lean#L101)均为 $(9/2,9/2)$，满足 [`LayerLink`](../ILeanSafeAutonomyCBF/EventDriven/Restart.lean#L24) 对每个 $i<2$ 要求的左值不大于右值。最高层从 $7/2$ 变为 $9/2$，允许跳变。这两个数是切换时的物理值，前述鲁棒行是在各自搜索域上计算的下界。

**全时结论。** [首次触界](../integration/Downstream/IntegralDemo/BrakeTail.lean#L99)、[末段无后继触界](../integration/Downstream/IntegralDemo/BrakeTail.lean#L103)和[低层衔接](../integration/Downstream/IntegralDemo/BrakePath.lean#L113)一并交给 [`theorem72_tail`](../ILeanSafeAutonomyCBF/EventDriven/HighSequence.lean#L85)。[独立下游直接调用](../integration/Downstream/IntegralDemo/BrakeTail.lean#L111)得到 $\forall t\ge0,\ p(t)\ge0$。时钟只提供 $0,1$ 两个端点，后续安全来自永久末段证书。这里验证给定的执行，未断言优化器一定选择这组指令。

**低层跳变反例。** 复用[标量切换](../Tests/EventRestart.lean#L176) $z(t)=1+\min(t,-2t)$，旧段 $[-1,0]$ 和新半轴 $[0,\infty)$ 的指令分别为 $1,-2$。旧段两层始终非负。输出连续且 $z(0)=1$，但 $\psi_1=z'+z$ 从 $2$ 降到 $-1$，因此末次 `LayerLink` 失败，随后 $z(1)=-1$。[负向回归](../Tests/EventTailLink.lean#L39)说明仅凭输出连续和前缀安全不能推出这一衔接。它用一阶系统单独检验低层条件，未满足 EVT-133 的全部二阶假设，不构成对定理的反驳。参见[调用与复验](LibraryUsage.md#brake-tail)。

<a id="verify-multi"></a>

### 复验单智能体的多段接口

```powershell
lake --no-cache build Tests.Counterexamples.EventZeno Tests.EventDwell Tests.EventRestart Tests.EventTailLink
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.EventSequence IntegralDemo.HighSequence IntegralDemo.BrakeTail
```

[独立下游](LibraryUsage.md#multi-hold)验证一阶持续触发、三次触发后保持、二阶周期触发和从起点保持静止四种执行。第五种执行是[一次制动后永久静止](#brake-tail)。其中 `IntegralDemo.BrakeTail` 直接调用 [EVT-133](TheoremIndex.md#evt-133)，主工程的 `Tests.EventTailLink` 验证低层跳变时末次衔接失败。末段的独立内核重放命令见[使用指南](LibraryUsage.md#brake-tail)。

<a id="multi-agent"></a>

## 第 7.2.3 节 · 多智能体系统中的事件触发控制

书页 105–106，PDF 第 121–122 页。原书给出式 (7.32) 和七类事件，并提出可建立与定理 7.1 或 7.2 类似的结果。以下安全结论按**项目推广定理**登记。采用一个受控智能体、一族邻居和一个公共更新时钟。每次事件后同步重新选取共同指令与各对证书。邻居可以有各自的动态，所有成对模型都必须与同一次真实执行相容。

| 原书内容 | 本批核查 | 关键限制 |
| --- | --- | --- |
| 式 (7.32) | [成对域与联合域](#domain723) | 同一自车样本必须适配所有邻居。 |
| Event 1–6 | [分量触界和首个全局时刻](#race723) | 某对先触发，其他对只需保持到提前截断的终点。 |
| Event 7 | [符号语义](#sign723)、[反例 150](Assumptions.md#sign-150)和[反例 164](Assumptions.md#restart-164) | 初始或重启列为零时，三值符号事件可能无最小元。见[两种修正](#sign-restart)。 |
| 共同决策 | [鲁棒硬约束](#joint723) | 逐对能选输入无法保证存在共同输入。 |
| 参考定理 7.1、7.2 的推广 | [一阶与高阶安全](#safety723)和[全局时间覆盖](#seven723) | 需要实际执行、正确的成对递推和每次更新后的新证书。 |

<a id="sign723"></a>

### 第七类事件的三种读法

在保持段起点 $a$，对于邻居 $i$ 与控制通道 $j$，监测

$$
c_{ij}(t)=D_x b_i(x(t),y_i(t))\,g_j(\bar x(t)).
$$

这里 $x,y_i$ 表示双方真实状态，$\bar x$ 表示自车模型状态。比较对象为**系数的符号**。原书另提到式 (7.6) 中输入项的符号，固定指令在保持段内部不变，切换处按新指令重验输入界。

| 约定 | 触发条件 | 结果 |
| --- | --- | --- |
| 三值符号变化 | $\operatorname{sgn} c(t)\ne\operatorname{sgn} c(a)$ | 包括零与非零之间的变化，见[反例 150](Assumptions.md#sign-150)。 |
| 严格异号 | $c(a)c(t)<0$ | 连续时无法给出首个严格异号的正延迟时刻。 |
| 首次触零 | $c(t)=0$ | 连续且非零起步时，与三值符号的首次变化等价。 |

若 $c(a)\ne0$，到达零点即改变符号 [EVT-134](TheoremIndex.md#evt-134)，连续系数一旦变号必在此之前或当时触零 [EVT-135](TheoremIndex.md#evt-135)。因此两个首次判据等价 [EVT-136](TheoremIndex.md#evt-136)，给定一条连续未来迹即可得到唯一首次变化或全程同号的二分 [EVT-137](TheoremIndex.md#evt-137)。严格异号是开条件 [EVT-138](TheoremIndex.md#evt-138)，发生时已有更早的正延迟异号时刻。若初始绝对值至少为 $\eta>0$ 且变化受 $L>0$ 控制，首次触零需要至少 $\eta/L$ 时间 [EVT-139](TheoremIndex.md#evt-139)。

**重启时的处理。** 刚刚触零的列可能在下一段仍从零出发。再次使用非零起步定理之前应检查新模型、新方向和新监测列。若全搜索域两端约束已对两种符号给出证明，可将不需要符号保持的列从事件族中移除，仍保留对应安全约束。未证明任意零起步都可立即重启。[P2-08](#sign-restart)给出两种处理及其安全条件。

<a id="domain723"></a>

### 式 (7.32) 的六块变量与量词

每个智能体保留一组三元组 $p=(\bar x,e_x,\dot e_x)$ 或 $q_i=(\bar y_i,e_i,\dot e_i)$，由模型状态盒、误差盒和速差盒决定各自的样本集 $A,B_i$。定义

$$
S_i=\{(p,q_i)\in A\times B_i :
  b_i(\bar x+e_x,\bar y_i+e_i)\ge0\},\qquad
S=\{(p,(q_i)_i):p\in A,\ \forall i,\ (p,q_i)\in S_i\}.
$$

当每个状态都有 $n$ 个实坐标时，式 (7.32) 的 $6n$ 个坐标对应一对智能体。若有 $r$ 个邻居并显式保留各自的数据，合并后有 $3n(1+r)$ 个坐标，自车只出现一次。[EVT-140](TheoremIndex.md#evt-140) 把一对的六块重排成三个成对变量，等价地复用一阶 `Cell.points`。高阶监测另须纳入从二阶到指定阶的误差导数和相应安全层。

[EVT-141](TheoremIndex.md#evt-141) 给出 $S\ne\varnothing$ 的精确条件 $\exists p\in A,\ \forall i,\ \exists q_i,\ (p,q_i)\in S_i$。先逐对选自车点再合并可能失败。[两侧位置要求](../Tests/PairControl.lean#L164)分别允许 $x\ge1$ 与 $x\le-1$，却没有公共自车位置。若中心安全且零误差、零速差样本合法，[EVT-142](TheoremIndex.md#evt-142) 直接给出联合域见证。这个构造没有断言实际测得的速差为零。

完整有限坐标及闭状态域保证三元组域紧 [EVT-143](TheoremIndex.md#evt-143)。配合屏障连续性，成对搜索域 [EVT-144](TheoremIndex.md#evt-144) 和联合域 [EVT-145](TheoremIndex.md#evt-145) 也紧。极值存在仍需核查非空性和目标连续性。

<a id="joint723"></a>

### 所有邻居共用一个输入

令第 $i$ 行的非输入部分下界为 $j_i$，输入系数区间为 $[\ell_{ik},h_{ik}]$。同一条控制向量 $u\in D$ 需满足

$$
\forall i,\qquad j_i+\sum_k \min(\ell_{ik}u_k,h_{ik}u_k)\ge0.
$$

假设每个端点对满足 $\ell_{ik}\le h_{ik}$。[EVT-146](TheoremIndex.md#evt-146) 将上述鲁棒行化为联合线性约束。允许输入集 $D$ 可以是任意集合，仍需单独检验 $u\in D$。可对每行每列分别选择 $r_{ik}\le\ell_{ik}u_k$、$r_{ik}\le h_{ik}u_k$，并要求 $j_i+\sum_k r_{ik}\ge0$。只有辅助变量可以逐行选择。[EVT-147](TheoremIndex.md#evt-147) 在联合样本与有效成对界下推出同一指令满足每条模型不等式。这是给定点的结论，不能以整段未来已经安全作为证明前提。

对有界标量输入 $u\in[a,z]$，把 $a$ 放入下界集合、$z$ 放入上界集合。对每行的两个端点 $c$ 分别处理。若 $c>0$，把 $-j_i/c$ 放入下界集合。若 $c<0$，把它放入上界集合。若 $c=0$，检查 $j_i\ge0$。[EVT-148](TheoremIndex.md#evt-148) 给出固定输入的等价判据。[EVT-149](TheoremIndex.md#evt-149) 证明**存在共同输入当且仅当所有零端点通过常数检查，且每个下界都不超过每个上界**。充分性取下界集合的上确界。这个判据包括空邻居族、零系数及区间跨零的情形。

**双邻居检验。** 自车位于 0，邻居分别位于 $-1,1$。令 $d_i=\pm1$，$b_i=d_i(x-y_i)-1$，邻居模型速度为 $d_i v$，双方速差半径均为 $1/8$。由[成对下界](../Tests/PairControl.lean#L66)与[共同输入判据](../Tests/PairControl.lean#L84)得到

$$
u\in[-1,1],\qquad v+\tfrac14\le u\le -(v+\tfrac14).
$$

[联合可行的精确门槛](../Tests/PairControl.lean#L92)为 $v\le-1/4$，限于该例的鲁棒行。取 $v=1/2$ 时，[两行分别可行](../Tests/PairControl.lean#L101)，同时满足却需要 $u\ge3/4$ 与 $u\le-3/4$。取 $v=-1/2$ 时，[共同输入区间](../Tests/PairControl.lean#L112)为 $[-1/4,1/4]$，其中 [0 同时满足两条模型行](../Tests/PairControl.lean#L123)。未由此推断后续所有决策均可行。

<a id="race723"></a>

### 提前截断与同时触发

`race P Q` 定义为 $(\exists i,\ P_i(t))\lor Q(t)$，其中局部事件为 $P_i$，附加事件为 $Q$。令 $b$ 是从 $a$ 起的全局首次时刻。对每个局部事件，恰有两种情况 [EVT-150](TheoremIndex.md#evt-150)。

1. 在 $b$ 首次触发。按原来的首次触界定理处理，右端点使用旧指令。
2. 在 $(a,b]$ 内始终没有发生。此时由新的全局决策截断原来的保持段，不能假设局部量在 $b$ 取等。

[EVT-151](TheoremIndex.md#evt-151) 保证至少一种原因在 $b$ 首次发生，允许并发。若每个局部原因各有首个正时刻或以后不发生，可在有限族中只对有事件者取最小值 [EVT-152](TheoremIndex.md#evt-152)，并与附加事件合并 [EVT-153](TheoremIndex.md#evt-153)。空族不产生虚拟事件。只要所有可能先发生的原因都给出时长下界，且这些逐段下界的部分和趋正无穷，就能得到半轴覆盖 [EVT-154](TheoremIndex.md#evt-154)。

<a id="seven723"></a>

### 七类事件与公共时间覆盖

| 事件 | 本项目判断的触发量 |
| --- | --- |
| 1、2、3 | 自车的状态误差、速差、模型相对本段起点的位移。 |
| 4、5、6 | 任一邻居的状态误差、速差、模型相对本段起点的位移。 |
| 7 | 任一被监测的输入系数相对于本段起点的三值符号发生变化。 |

前六类对每个坐标分别判断是否接触相应盒面。依照式 (7.32) 中的模型状态盒解释事件 3 和 6，真实状态由模型状态与误差重建。按连续时间精确首触解释原文中“即将违反”的描述，不含传感器采样延迟。

[EVT-155](TheoremIndex.md#evt-155) 拆解成对坐标监测。[EVT-156](TheoremIndex.md#evt-156) 在至少有一个邻居时把七类事件写成成对监测并集加符号事件。若没有邻居，`seven` 仍保留[自车监测](../Tests/GlobalEvent.lean#L78)。连续的有限列族非零起步时，第七类事件满足首次存在或永不发生的二分 [EVT-157](TheoremIndex.md#evt-157)。在同样的列连续和非零起步条件下，若各方的盒监测量连续、严格在盒内起步，且邻居和坐标均有限，则全局事件也满足该二分 [EVT-158](TheoremIndex.md#evt-158)。这些结论要求给定未来迹。

对第 $n$ 段，设盒内裕量与每个被监测列的初始绝对值都至少为 $\eta_n>0$。要求每一监测量 $f$ 满足 $|f(t)-f(t_n)|\le L_n(t-t_n)$，$L_n>0$，且列连续。符号事件单独触发时，[EVT-159](TheoremIndex.md#evt-159) 给出驻留下界。合并其他原因得到 [EVT-160](TheoremIndex.md#evt-160)。于是对于无限多个有限保持段，

$$
t_{n+1}-t_n\ge\frac{\eta_n}{L_n},\qquad
\sum_{n=0}^{N-1}\frac{\eta_n}{L_n}\longrightarrow+\infty
\ \Longrightarrow\ t_N\longrightarrow+\infty.
$$

[EVT-161](TheoremIndex.md#evt-161) 证明七类事件的半轴覆盖。若各对具有不同高阶相对阶 $m_i$，必须把相应误差监测扩充至 $m_i$ 阶，并对所用附加列提供同样的证据 [EVT-162](TheoremIndex.md#evt-162)。[一阶](../Tests/GlobalEvent.lean#L64)与[高阶](../Tests/GlobalEvent.lean#L71)监测测试让所有盒面保持沉默，只有列触零产生周期更新。此处验证的是触发逻辑，未将任意逐段重设的标量列解释为真实动力学。

<a id="sign-restart"></a>

### P2-08 · 第七类事件触零后的两种重启方案

书页 106，PDF 第 122 页。[反例 164](Assumptions.md#restart-164)和[以下结论](TheoremIndex.md#sign-restart)检验三值符号读法。原书没有具体规定零参考值的重启策略。下列规则是项目补充，使用一阶成对安全证书。

设第 $n$ 段的起点为 $a$。每列 $c_{ij}$ 用第 $i$ 对的真实状态计算输出偏微分，作用在当前模型的第 $j$ 个自车输入方向上。每段先固定模型、指令和监测模式，再由自车的三类盒面、所有邻居的三类盒面及第七类监测信号共同决定终点。重启后要重新评价实际列。

#### 方案一 · 选择性符号监测

令 $S_n$ 为本段保留的邻居与列编号对。`watchCols` 只限制符号测试，成对约束保留所有物理输入列。坐标、邻居和保留族有限，双方监测连续且严格起步，每条保留列连续、初值非零时，[EVT-338](TheoremIndex.md#evt-338)给出首次事件或永久静默。若保留族为空，[EVT-339](TheoremIndex.md#evt-339)证明仅第七类退出竞争，自车和邻居的所有盒面仍在。

以反例 164 的 $t=1$ 为起点。位移半径为 2，状态误差界为 1，故重构的 $q$ 在全搜索域上属于 $[-3,3]$。第一列[两端都能取到](../Tests/SignBounds.lean#L163)，第二列恒为 1。只读取起点值 0 会漏掉第一列的两种符号。漂移项、比较项、速差项的下界分别为 $-3,94,-5$，可取共同下界 $86$。任意试探输入的认证行是

$$
86-3\lvert u_1\rvert+u_2.
$$

[两种输入符号](../Tests/SignBounds.lean#L79)下，$(1,0)$ 与 $(-1,0)$ 的行值均为 83。实际保持指令为 $(0,0)$，行值为 86。只监测第二列时，在 $t=3$ 首次触及位移边界，闭段 $[1,3]$ 安全。这里的 86 是经过证明的下界，不要求它是联合最小值。

#### 方案二 · 正裕量重启和迟滞带

取带宽 $\eta>0$，按本段起点选择信号 $s$，整个保持段使用同一分支。

$$
s(t)=
\begin{cases}
c(t), & \lvert c(a)\rvert\ge\eta,\\
\eta-\lvert c(t)\rvert, & \lvert c(a)\rvert<\eta.
\end{cases}
$$

| 起点或事件 | 已证结论 |
| --- | --- |
| 带外或恰在边缘 | [EVT-330](TheoremIndex.md#evt-330)沿用首次触零规则。 |
| 带内，包括 $c(a)=0$ | [EVT-331](TheoremIndex.md#evt-331)把派生符号变化化为闭条件 $\lvert c(t)\rvert\ge\eta$。连续时，[EVT-332](TheoremIndex.md#evt-332)证明首次变化恰是首次触边。 |
| 触边重置 | [EVT-333](TheoremIndex.md#evt-333)证明更新后幅值保持足以恢复原列监测。若更新改变了列，按新幅值选分支。 |
| 其他事件抢先或并列 | [EVT-334](TheoremIndex.md#evt-334)给出带内起步的闭段幅值界，[EVT-335](TheoremIndex.md#evt-335)给出 $c(t)u\ge-\eta\lvert u\rvert$。此路径界不能直接替代 `Bound` 在全部搜索点上的要求。 |
| 给定未来迹 | [EVT-336](TheoremIndex.md#evt-336)在有限、连续及严格盒内起步条件下给出首次事件或永久静默，允许物理列从零出发。 |
| 驻留裕量 | [EVT-337](TheoremIndex.md#evt-337)将物理列的增长界传给派生信号。取 $0<\rho\le\eta$，还需每条带内列满足 $\rho\le\eta-\lvert c(a)\rvert$。 |

在反例 164 中取 $\eta=1$，$a=1$，则 $s_1(t)=1-\lvert t-1\rvert$。$t=2$ 时达到带边，早于位移触界。若在 $3/2$ 被其他事件打断并沿用同一列，新段的[实际裕量仅为 $1/2$](../Tests/SignBand.lean#L67)。带宽为零会[复现原问题](../Tests/SignBand.lean#L87)。固定正带宽本身不能推出所有保持段有共同正下界。

#### 安全性与时间覆盖

1. 所有邻居的 `LowPiece` 共享同一自车、控制指令及自车监测，具备完整的全搜索域双端界、非负鲁棒行、相对阶、严格起步、轨迹和驻域条件。至少有一个邻居，监测坐标有限。以安全状态起步，[EVT-340](TheoremIndex.md#evt-340)把两种监测都归入同一个闭段证明。局部盒面首达时用接触定理，尚未触界时用无接触定理。对每一对，终点仍用旧指令核算残差。[同例对照](../Tests/SignPolicies.lean#L75)验证 $[1,3]$ 和 $[1,2]$ 上的安全及物理残差。
2. 若所有事件永久静默，[EVT-341](TheoremIndex.md#evt-341)要求每对具备整条半轴上的同一指令运行证书，再推出半轴安全。
3. 对给定的无限首达时钟，所有可能获胜的盒面及信号均具备正裕量 $\rho_n$ 和增长界 $L_n>0$。由 [EVT-160](TheoremIndex.md#evt-160) 得 $t_{n+1}-t_n\ge\rho_n/L_n$。若 $\sum_n\rho_n/L_n=+\infty$，则时钟覆盖未来半轴。由闭段结论逐段传递安全初值，[EVT-342](TheoremIndex.md#evt-342)允许逐段改变保留集合，[EVT-343](TheoremIndex.md#evt-343)允许逐段改变带宽。

#### 反例 164 修正后的无限执行

每次重新以 $p(a)$ 为中心构造搜索域，位移半径和误差界不变，第一列的[双端界](../Tests/SignHolds.lean#L38)为 $[a-4,a+2]$。尽管各段的中心沿 $q$ 方向无界，仍能给出与 $a$ 无关的基础项下界。设 $q$ 为重构值，$d$ 为该坐标的速差，$\lvert d\rvert\le1$。把同一个 $q$ 的三项合并，有

$$
\frac{q^2}{2}+q+qd
=\frac{(q+1+d)^2}{2}-\frac{(1+d)^2}{2}\ge-2.
$$

其余两坐标的重构值绝对值至多为 3，两个速差分量绝对值至多为 1，故[基础项统一下界](../Tests/SignHolds.lean#L52)为 $100-2-6-2=90$。与 $a=1$ 时的分项估计 86 相比，配方保留了同一搜索点各项的相互关系。每次都能为零指令[重新建立完整证书](../Tests/SignHolds.lean#L75)。

| 规则 | 全部共同首次事件 | 多段结论 |
| --- | --- | --- |
| 初始检查两列，首次触零后只保留第二列 | [时钟](../Tests/SignClocks.lean#L82)为 $0,1,3,5,7,\ldots$。从 1 起每隔 2 单位时间到达位移边界。 | [选择性监测全时安全](../Tests/SignExecution.lean#L24) |
| 两列均用单位迟滞带 | [时钟](../Tests/SignClocks.lean#L105)为 $0,1,2,4,6,\ldots$。在 2 到达带边，重置位移中心，此后第一列始终为正。 | [迟滞监测全时安全](../Tests/SignExecution.lean#L35) |

每段均可取 $\rho=L=1$。证明确认各次均为**首次**共同事件，再由驻留下界之和发散推出覆盖。该例逐段给出了真实可行指令，没有对最优性作要求。

[独立下游](LibraryUsage.md#sign-restart)在两邻居、一条共同指令的实际执行上调用两条多段定理。上述结论不自动产生后继最优解、全时轨迹或新证书。若原控制器依赖单侧符号保持，还需单独证明跨零后的鲁棒行有效。

<a id="safety723"></a>

### 多智能体安全推广定理

**给定执行。** 每对使用同一物理系统在本对上的轨迹表示。对于每个保持段，所有成对证书实现同一物理指令 $u_n$，并满足各自的单段条件。将全局事件作为该段终点。允许不同模型、成对安全函数和增益，更新后必须重新检查。结论涵盖受控智能体与每个纳入约束的邻居，不自动涵盖邻居之间的碰撞约束。

- [EVT-163](TheoremIndex.md#evt-163) 证明一阶共同闭段上每个真实安全输出及同一指令下的 CBF 残差均非负。对先触发者用 `LowPiece.contact`，对未触发者用 `Bound.no_hit`。
- [EVT-164](TheoremIndex.md#evt-164) 证明高阶共同闭段上每对共用指令的执行和第 0 至 $m_i$ 层物理不等式。要求各 $m_i>1$、每对有高阶递推一致性及严格性证据、首端所有低层非负。对未触发者用 `HighMonitor.inside_of_no_hit` 与 `HighPiece.on_closed` 保留截断终点。
- [EVT-165](TheoremIndex.md#evt-165) 与 [EVT-166](TheoremIndex.md#evt-166) 在共同时间表上逐段归纳。前者传递输出非负，后者逐对借助 [`LayerLink`](../ILeanSafeAutonomyCBF/EventDriven/Restart.lean#L24) 传递 $0\le k<m_i$ 的低层。末级残差可以随指令改变。后者在被覆盖的时域 $I$ 上得到 $\forall t\in I,\ \forall i,\ g_i(x_i(t))\ge0$。若要用同一个物理自车解释这些轨迹，还要验证[共同投影](#shared-ego)。

**同一自车的七类触发。** 通用定理允许每对使用成对状态或等价的相对状态表示。直接使用成对物理状态时，`LowPiece.egoColumn` 在真实点把屏障微分作用于自车输入方向和零邻居方向。若模型该列在邻居分量为零，[EVT-167](TheoremIndex.md#evt-167) 将此值与鲁棒行的完整成对输入列识别。只有独立驱动邻居等满足这一要求的模型才能直接使用该识别。

[EVT-168](TheoremIndex.md#evt-168) 显式使用同一条自车轨迹 $x$、逐邻居轨迹 $y_i$、可拆成公共自车监测与逐邻居监测的证书和真实偏导列。给定非空邻居族、共同指令、首段各对安全、每段首次七类事件和上述裕量与发散条件，同时得到

$$
[t_0,+\infty)\subseteq\bigcup_n[t_n,t_{n+1}],
\qquad \forall t\ge t_0,\ \forall i,\ b_i(x(t),y_i(t))\ge0 .
$$

**边界。** 所有多段结论均要求给定可执行的共同解和相应的时间条件。没有从一次可行推出递归可行、每次重置后均有正裕量、指定 QP 的最优性或无条件排除 Zeno。若全局永久无事件，应另证余下半轴的所有成对保持解及无触界，再逐对用[永久保持接口](#multi-hold)。本批未处理异步局部重置、测量误差和时延。未知车辆动力学的单车案例见[第 7.3 节](#acc73)。

<a id="shared-ego"></a>

### P2-09 · 高阶成对证书能否由同一辆自车实现？

[第 7.2.3 节审查与验收](Chapter7Remediation.md#p2-09) · [反例 165](Assumptions.md#projection-165) · [定理索引](TheoremIndex.md#shared-ego) · [下游调用](LibraryUsage.md#shared-ego)

**先核对量词。** 各对使用同一条指令，仍可能要求自车在同一时刻处于不同的位置。反例 165 中两邻居静止在 0 和 1，分别观测到相对位置 4 和 4。每对都满足双积分器方程，初始层和末层都严格为正，然而 $4+0\ne4+1$。下列判据补足在物理坐标中解释 [EVT-166](TheoremIndex.md#evt-166) 时需要的假设。

#### 从相对数据重构自车

设 $I$ 为观测时域，$y_i$ 为给定邻居状态，$d_i$ 为自车减邻车所得的状态差。若高阶证书以 $x_i=d_i-c_i$ 表示扣除固定安全偏置后的量，应先取 $d_i=x_i+c_i$。位置和速度必须按同一约定恢复。

$$
\bigl(\exists z,\ \forall i,\ \forall t\in I,\ d_i(t)=z(t)-y_i(t)\bigr)
\ \Longleftrightarrow\
\forall i,j,\ \forall t\in I,\ d_i(t)+y_i(t)=d_j(t)+y_j(t).
$$

- [EVT-344](TheoremIndex.md#evt-344) 和 [EVT-345](TheoremIndex.md#evt-345) 由投影方程还原自车并推出一致性。反向由 [EVT-346](TheoremIndex.md#evt-346) 固定任一邻居 $j$，取 $z=d_j+y_j$。[EVT-347](TheoremIndex.md#evt-347) 也处理空邻居族，此时任取一条轨迹即可。
- [EVT-348](TheoremIndex.md#evt-348) 在有邻居时给出 $I$ 上的唯一性。[EVT-349](TheoremIndex.md#evt-349) 将乘积状态的一致性拆成两个分量。[边界测试](../Tests/RelativeChecks.lean#L40)覆盖空时域、空邻居族和单点位置相同而速度不同。
- [EVT-350](TheoremIndex.md#evt-350) 要求指定自车方程时，再检查 $d_j+y_j$ 在 $I$ 上满足该方程即可。必要性由同域相等传递解条件，充分性直接取该轨迹。[修正算例](../Tests/RelativeChecks.lean#L22)把第二份相对位置改为 3，得到共同自车 $(4,0)$。若全部记录都还原为 $(4+t,0)$，则[运动学方程仍不成立](../Tests/RelativeChecks.lean#L85)。

#### 邻车是否也受模型输入作用？

设 $Q$ 是成对物理状态到证书坐标的投影微分，模型的一列输入方向为 $Q(v,w)$，其中 $v,w$ 分别作用于自车和邻车。记 $G$ 为固定误差导数坐标后末个受约束低层的微分。将它解释为实际导数需另验相应可微性与方向映射。

$$
C_{\mathrm{full}}-C_{\mathrm{ego}}=G(Q(0,w),0).
$$

[EVT-351](TheoremIndex.md#evt-351) 用线性分解给出上式。[EVT-352](TheoremIndex.md#evt-352) 说明只取自车列的充要条件是右侧为零。[EVT-353](TheoremIndex.md#evt-353) 给出简单充分条件 $w=0$。[EVT-354](TheoremIndex.md#evt-354) 直接用于乘积坐标，[EVT-355](TheoremIndex.md#evt-355) 在平移后的相对坐标中取两项之差。

[二阶测试](../Tests/PairColumn.lean#L95)取 $q''=u,\ y''=ru,\ b=q-ky$。完整列为 $1-kr$，自车列为 1。两者相等当且仅当 $k=0$ 或 $r=0$。在 $k=0,r=2$ 时，输入对邻车有作用但输出不受影响。在 $k=r=1$ 时完整列抵消，不能继续主张二阶输入非退化。在 $k=1,r=2$ 时两列异号。

#### 高阶安全与时间覆盖

1. [EVT-356](TheoremIndex.md#evt-356) 允许各对阶数 $m_i>1$ 不同。在整个初始射线上验证 $x_i(t)=P_i(z(t),y_i(t))$，对每段每对提供高阶保持证书和同一合成指令。监测包含直到 $m_i$ 阶的误差导数，并对所选符号信号给出变化界。共同首次事件和正裕量、正速率界使第 $n$ 段长度至少为 $\rho_n/L_n$。若这些下界之和发散，整个时间射线均被覆盖。再用初始低层非负与换段时 $k<m_i$ 各层传递，推出所有时刻 $g_i(P_i(z(t),y_i(t)))\ge0$。
2. [EVT-357](TheoremIndex.md#evt-357) 在上述逐对证书、时钟和低层条件下，固定一位邻居。存在共同自车满足相对投影、逐段自车动力学、时间覆盖和全时安全，当且仅当恢复偏置后的记录在整条射线上相容，且该邻居的重构轨迹在每段公共指令下满足自车方程。该判据允许从相对数据出发，不用预先给出自车见证。
3. [EVT-358](TheoremIndex.md#evt-358) 将成对监测的触发分解为自车或邻车触发，[EVT-359](TheoremIndex.md#evt-359) 合并两侧的驻留界。[EVT-360](TheoremIndex.md#evt-360) 在邻居非空时将自车、邻车各三类盒面和符号变化合为逐对首次事件。空邻居族下逐对析取可能漏掉自车事件。
4. [EVT-361](TheoremIndex.md#evt-361) 直接使用 $(z,y_i)$，要求非空邻居族、统一阶次 $m>1$、可拆成同一自车监测和各邻车监测的证书，以及全部完整输入列的符号监测。在上述驻留、共同指令、初值和传递条件下，得到全时覆盖和逐对安全。[直接成对算例](../Tests/HighPairNetwork.lean#L88)以两邻居、二阶系统、单位时钟及零指令验证了自车列为 $+1$、完整列为 $-1$ 时的调用。[下游相对坐标算例](../integration/Downstream/IntegralDemo/SharedConvoy.lean#L119)另行验证共享物理轨迹和安全间距。

**适用边界。** 一般投影只要求沿给定执行的等式，不能由此推得任意投影保持动力学。实际邻车的运动、坐标变换及输入方向须按模型核验。上述安全结论以每段均有合格执行为前提，不保证下次求解可行，也不覆盖未列入约束的邻车之间的碰撞。

<a id="verify723"></a>

### 复验多智能体推广

```powershell
lake --no-cache build Tests.Counterexamples.SignEvent Tests.PairControl Tests.GlobalEvent
lake --no-cache build Tests.Counterexamples.IncompatiblePairs Tests.RelativeChecks Tests.PairColumn Tests.HighPairHold Tests.HighPairNetwork
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.MultiAgent IntegralDemo.SharedConvoy
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.MultiAgent IntegralDemo.SharedConvoy
```

[独立下游算例](LibraryUsage.md#multi-agent)给出了两邻居提前截断和高阶同时触发两种调用。

<a id="acc73"></a>

## 第 7.3 节 · 未知车辆动力学下的自适应巡航控制

书页 106–108，PDF 第 122–124 页，参照书页 49 表 4.1。验收对象是式 (7.33)–(7.37)、图 7.2 及定理 7.2 在 ACC 上的应用。书中本节没有新增编号定理。下列 24 条主库结论为项目推导，优先检验的[反例 151](Assumptions.md#acc-sampling-151)已独立登记。

| 要回答的问题 | 证据与结论 |
| --- | --- |
| 真实车距和名义车距是否同阶？ | [模型与导数](#row73)区分固定参数计算与含时轨迹。 |
| 状态同步后能否把误差导数也设为零？ | [重置审查](#reset73)分离历史残差、速度重新求值和换力。 |
| 何时存在唯一的当前决策？ | [冻结问题](#program73)给出五维独立盒的充要判据。 |
| 速度盒触及零时能否使用原 QP？ | [低速阻力与鲁棒力界](#speed-floor)分开检验最小点、力约束与经典解。 |
| 连续监测与离散读数分别能证明什么？ | [保持段与递归可行性](#hold73)给出不同的执行证书和正反边界。 |
| 如何解释仿真？ | [图 7.2](#figure73)逐项核查单位、初值、信号幅值和经验统计。 |

<a id="row73"></a>

### 式 (7.33)–(7.36) · 物理车距及导数

记 $b=z-l_p$、$q=\dot b$、$\bar b=\bar z-l_p$。式 (7.35) 按闭约束 $b\ge0$ 处理，允许恰好等于安全距离。控制量 $u$ 是力，$M>0$。两个系统共用质量、恒定前车速度和同一力。其[阻力系数可以不同](../Examples/UnknownACC.lean#L40)。

$$
\begin{aligned}
\dot v &= \sigma_1+\sigma_3u/M-F_r(v)/M, &q&=\sigma_2+v_p-v,\\
\dot{\bar v}&=h_1-F_n(\bar v)/M+u/M, &\dot{\bar b}&=h_2+v_p-\bar v.
\end{aligned}
$$

**相对阶。** 对固定扰动值，[实际车距](../Examples/UnknownACC.lean#L108)二阶的充要条件为 $\sigma_3\ne0$，控制系数为 $-\sigma_3/M$。[自适应模型的控制系数](../Examples/UnknownACC.lean#L138)为 $-1/M$。在 $\sigma_3\in[0.9,1]$ 时[同阶](../Examples/UnknownACC.lean#L160)，但输入增益可以不同。连续控制仿射模型使用正速分支的光滑延拓，[与带符号阻力的等式](../Examples/UnknownACC.lean#L58)只在验证正速度后使用。过零时不能沿用该等式。

**时变扰动。** 由[真实轨迹](../Examples/UnknownACC.lean#L169)和 [EVT-169](TheoremIndex.md#evt-169)，

$$
\dot q=\dot\sigma_2-\sigma_1-\sigma_3u/M+F_r(v)/M .
$$

$\sigma_2(t)=\min(2,|t-1|)$ [连续有界却在 1 不可微](../Tests/GapRegularity.lean#L31)。当车速可微时，[车距速率仍有尖点](../Tests/GapRegularity.lean#L48)。即使要求光滑，$\sin(r(t-1))$ [在 1 处的导数可为任意实数](../Tests/GapRegularity.lean#L22)。取值范围或单时刻分布均不能代替轨迹正则性。若采用跳变路径，须另行提供分段导数和跳变处低层安全的传递证据。

**式 (7.36)。** 记 $e=z-\bar z$、$r=\dot e$、$d=\ddot e$。原书左端为

$$
R=-h_1+F_n(\bar v)/M-u/M+d+2(h_2+v_p-\bar v+r)+\bar b+e .
$$

在 $h_2$ 可微且段内导数唯一时，实际末行是 $R+\dot h_2$，见 [EVT-170](TheoremIndex.md#evt-170) 和[模型导数](../Examples/UnknownACC.lean#L181)。故逐点照用原式需要该点 $\dot h_2=0$，保持段内冻结偏移满足此条件。重置点使用各自段内的单侧导数。冻结时 [EVT-171](TheoremIndex.md#evt-171) 给出精确误差条件

$$
d=\dot\sigma_2-\sigma_1+h_1+\frac{F_r(v)-F_n(\bar v)}{M}
  +\frac{(1-\sigma_3)u}{M}.
$$

误差加速度本身可依赖当前力。固定误差盒进行鲁棒优化后，仍须检查所选力引出的真实误差落在盒中。

**从方程到物理安全。** [共同解](../Examples/ACCGapTrace.lean#L95)给出[标量导数证书](../Examples/ACCGapTrace.lean#L104)。[物理车距](../Examples/ACCGapTrace.lean#L76)、[速率](../Examples/ACCGapTrace.lean#L81)和[完整末行](../Examples/ACCGapTrace.lean#L86)与该证书相符。[EVT-172](TheoremIndex.md#evt-172) 和 [EVT-173](TheoremIndex.md#evt-173) 核对前两阶导数。若起点 $b,\psi_1=q+b$ 均非负，且全段 $R\ge0$，依次对 $\dot\psi_1=R-\psi_1$ 和 $\dot b=\psi_1-b$ 比较，得[两层闭段安全](TheoremIndex.md#evt-174)。这里全段下界来自包含全部盒点的估计，无需先假定未来安全。

<a id="reset73"></a>

### 式 (7.37) · 同步与两通道校正

按原式用负号更新 $h_1$，正号更新 $h_2$。以 $D=(r,d)$ 表示[当前误差导数对](../Examples/ACCGapTrace.lean#L70)，校正量 $\delta$ 实施为 $(h_1-\delta_2,h_2+\delta_1)$。设旧模型求值速度为 $y$，同步到真实速度 $v$，旧力 $u^-$ 切换到 $u^+$。假设切换两侧的实际速度、扰动及 $\dot\sigma_2$ 等物理数据一致，两个偏移各自在一侧保持常值。[EVT-175](TheoremIndex.md#evt-175) 与 [EVT-176](TheoremIndex.md#evt-176) 给出

$$
D^+=D^--\delta+J,\qquad
J=\left(v-y,\frac{F_n(y)-F_n(v)+(1-\sigma_3)(u^+-u^-)}M\right).
$$

| 选择 | 可核查的后果 |
| --- | --- |
| 每次给旧偏移叠加从 0 至 $k$ 的历史和，当前项等于 $D^-$ | 余项为 $J-\sum_{i<k} D_i$ [EVT-177](TheoremIndex.md#evt-177)。[EVT-178](TheoremIndex.md#evt-178) 分别检查两项的绝对值严格小于半径。 |
| 只校正本次创新 | 剩余恰为 $J$ [EVT-179](TheoremIndex.md#evt-179)。这是一种替代更新律。 |
| 在同步后的速度重新算一次创新并换力 | [EVT-180](TheoremIndex.md#evt-180) 要求 $\nu_{2,1}>0$ 且 $\lvert1-\sigma_3\rvert\lvert u^+-u^-\rvert<M\nu_{2,2}$。需要允许整个新力区间时，按[最远端点判据](TheoremIndex.md#evt-181)检验。 |

[累计测试](../Tests/GapReset.lean#L47)中，本次创新已为零，重用历史仍会使新导数对变成 $(-1,0.001)$。[改变评价点](../Tests/GapReset.lean#L59)留下 $(1,-31/6600)$。取 $M=1650,\sigma_3=0.9$ 时，力从 0 变到 1650 N 的[误差恰达 0.1](../Tests/GapReset.lean#L73)。按表 4.1 的力界、旧力 0 和一阶半径 1，覆盖所有允许新力需且只需[二阶半径严格大于 0.3924](../Tests/GapReset.lean#L83)。这些是重置计算，未声称这组离散数据由某个最优闭环产生。若实际增益未知，在线使用上界还需要该界对全体可能增益成立。

<a id="program73"></a>

### 冻结 QP · 五维独立盒上的联合可行性

式 (7.36) 的实际读数取 $(\bar v,\bar b,e,r,d)$，中心为 $(v_0,b_0,0,0,0)$，半径为 $(s_v,s_z,w,\nu,\mu)$。这里 $w=w_2,\nu=\nu_{2,1},\mu=\nu_{2,2}$。在整个独立盒上取最坏情况，包含可能无法由模型实现的组合，也没有先截去不安全点。由此得到的条件对该盒精确，对带物理相关性的可达集可能保守。

令 $v_*$ 最小化 $F_n(v)/M-2v$。对速度区间内的正二次系数阻力，顶点 $(2M-g_1)/(2g_2)$ 截到区间即为解 [EVT-182](TheoremIndex.md#evt-182)。[正速证书](../Examples/ACCGapTrace.lean#L147)保证含符号律在该盒上适用。令 $P_*=(v_*,b_0-s_z,-w,-\nu,-\mu)$。末行在其余四项单调，且最坏点本身属于盒。故 [EVT-183](TheoremIndex.md#evt-183) 和 [EVT-184](TheoremIndex.md#evt-184) 给出

$$
\forall P\in B,\ R(P,u)\ge0
\quad\Longleftrightarrow\quad
R(P_*,u)\ge0
\quad\Longleftrightarrow\quad u\le M R(P_*,0).
$$

[EVT-185](TheoremIndex.md#evt-185) 将力上限与物理力区间求交。[EVT-186](TheoremIndex.md#evt-186) 证明当前问题可行当且仅当 $R(P_*,u_{\min})\ge0$。跟踪行只约束自由松弛量的下界，不能松弛安全行。所用[速度跟踪行](../Examples/UnknownACC.lean#L81)和代价为

$$
\begin{aligned}
2(v_0-v_d)(h_1-F_n(v_0)/M+u/M)+\epsilon(v_0-v_d)^2 &\le \delta,\\
J(u,\delta)&=((u-F_{\mathrm{ref}})/M)^2+p\delta^2 .
\end{aligned}
$$

[EVT-187](TheoremIndex.md#evt-187) 证明这是二次规划。[EVT-188](TheoremIndex.md#evt-188) 在 $p>0$ 下证明可行与存在唯一最优对等价。原书[积分代价](../Examples/UnknownACC.lean#L68)使用真实阻力，受扰动时其被积函数未必等于[物理加速度](../Examples/UnknownACC.lean#L74)的平方。冻结决策显式传入参考力。在线用名义阻力代替未知真实阻力通常会改变最优决策。这里没有声称求得原轨迹积分问题的最优解。

<a id="hold73"></a>

### 连续触发、离散监测及有限步递归可行性

**连续监测。** [二阶正例](../Examples/ACCEventHold.lean#L57)选 $M=1,v_p=2,l_p=1$，两组阻力系数分别为 $(1,1,1)$、$(1/2,1,3/2)$。取 $\sigma=(3/20,0,19/20)$、$u=3$、$h_1=h_2=0$，力界为 $[-10,10]$。两系统均有[真实执行](../Examples/ACCEventHold.lean#L150) $(v,z)=(1,6+t)$。半径均为 $1/20$，每段在 [0.05 秒后首次触及车距盒面](../Examples/ACCEventHold.lean#L194)。保守鲁棒行的[余量为 1](../Examples/ACCEventHold.lean#L201)。从[高阶保持段](../Examples/ACCEventHold.lean#L205)与[物理低层衔接](../Examples/ACCEventHold.lean#L241)直接调用定理 7.2 的[单段](../Examples/ACCEventHold.lean#L252)、[有限前缀](../Examples/ACCEventHold.lean#L257)与[多段条件版](../Examples/ACCEventHold.lean#L265)，得到整个非负半轴上 $z\ge1$。

**第零项有影响。** 正例在零时刻固定初始偏移并选首力 3，历史的第零项补零，从首次真实触界开始更新。[每个正事件的创新均为零](../Examples/ACCEventHold.lean#L292)。若在零时刻把虚拟旧力 0 代入并立即校正，再选 3，[新二阶误差为 3/20](../Examples/ACCEventHold.lean#L306)，超过半径 $1/20$。二者的初始化条件必须分开。

**采样监测。** [反例 151](Assumptions.md#acc-sampling-151)给出满足扰动幅值限制的真实解。两个端点均通过检测且起点最优，保持中途仍出盒、越界。连续观测下的数学首次触界不一定出现在采样网格上。

[EVT-189](TheoremIndex.md#evt-189) 的一个可操作修正是对五个通道分别预留裕量。令 $y_i$ 为相对当前中心的实际监测量，$\hat y_i$ 为测得值，$\rho_i$ 为半径。每个实际时刻 $t$ 有段内样本 $s\le t$，$t-s\le\Delta$。若量测误差至多 $\eta_i$，变化量不超过 $L_i(t-s)$，要求

$$
|\hat y_i(s)|+\eta_i+L_i\Delta\le\rho_i.
$$

于是三角不等式保证 $t$ 时仍在盒中。重置后要按新模型和新力重新检查。20 Hz 的理想等间隔覆盖取 $\Delta=0.05$ 秒，有延迟时须计入实际最大年龄。对 $d=\ddot e$ 也要有变化估计，不能只给 $|d|$ 的采样值。证书允许上界恰好取等，若要从严格内部重新启动首次触界机制，需另验严格性。[EVT-190](TheoremIndex.md#evt-190) 将覆盖证书与同一硬可行力的执行连接，[实际车辆推论](../Examples/ACCGapTrace.lean#L124)给出力界以及整段 $z\ge l_p,\psi_1\ge0$。

**递归可行的充分条件。** 每次同步取 $b_0=b$，真实速率 $q\ge-C$，并要求 $h_2+v_p-v_0\ge q-\nu$。下面的预算使最小力的最坏残差非负 [EVT-191](TheoremIndex.md#evt-191)。

$$
-h_1+F_n(v_*)/M-u_{\min}/M
\ \ge\ C+s_z+w+2s_v+4\nu+\mu .
$$

事实上，$2q+b=(q+b)+q\ge-C$。最坏速度和两次速率误差分别耗用 $2s_v$ 和 $4\nu$。这给出可独立检查的制动条件。预算本身需在每个决策点验证，包括终点。它是充分条件，精确判据仍为最小力测试。

[EVT-192](TheoremIndex.md#evt-192) 从首段两层初值出发归纳。当前问题一旦可行，求解器应返回最优决策，实际执行要符合该力的导数关系和采样证书。各段给出相同的物理余量与速率。由单段安全得到终点的两层非负，再由下一点的预算得到新的可行性。结论包括前 $N$ 段的最优执行、闭区间安全和 $N+1$ 个决策点上的唯一最优对。终点不需要额外保持段。没有假设每次 QP 已经可行，也不从动力学幅值界自动产生这些证书。

- **独立正例。** [下游项目](LibraryUsage.md#unknown-acc)沿用连续正例的参数，跟踪目标取 1，参考力为 3。证明每段起点的一个样本及变化界足够覆盖本段。[600 段验证](../integration/Downstream/IntegralDemo/UnknownACC.lean#L108)给出 30 秒连续两层安全，终点也能求解。该时域与原图相同，参数为项目自选。
- **后继边界回归。** 另取 $M=1000,v=2,v_p=1$、力界 $[-10,10]$ N，真实及名义阻力系数为 $(2,1/2,1)$ 与 $(1,1,1)$，五个半径都取 $1/20$。[可行充要条件](../Tests/GapSuccessor.lean#L75)为 $b\ge2.3327475$。从 $b_0=2.3497475$ 出发，唯一零代价最优力为 7 N。[实际轨迹](../Tests/GapSuccessor.lean#L109)以速率 $-1$ 缩小车距，0.05 秒后[首触](../Tests/GapSuccessor.lean#L174)，全段两层安全。[重置时误差导数清零](../Tests/GapSuccessor.lean#L197)，但余量已减至 $2.2997475$，新鲁棒力上限为 $-43$ N，低于最小允许力 $-10$ N。[后继检验](../Tests/GapSuccessor.lean#L236)说明本段最优且安全仍不足以保证所选全盒 QP 递归可行。它不说明下一段物理上必然无法制动。

<a id="gap-jump"></a>

### P2-10 · 扰动路径与切换层传递

[反例 166](Assumptions.md#flip-166) · [23 条公开结论](TheoremIndex.md#gap-jump) · [独立下游](LibraryUsage.md#gap-jump) · [验收台账](Chapter7Remediation.md#p2-10)

书页 106 式 (7.33) 与书页 108 的扰动分布回答了两个不同的问题。前者给出车距余量 $b$ 的变化率 $q=\sigma_2+v_p-v$。后者规定固定时刻的取值分布，未指定不同时间的抽样关系。对恒等增益，令 $\psi_1=q+b$。每段使用本段的端点导数，先检查两侧 $\psi_1$ 如何衔接，再求解和认证新段。

#### 同一分布，不同的切换结果

反例 166 只抽取一次 $U\sim\mathcal U[-2,2]$，在切换时刻 $s$ 把 $U$ 改为 $-U$。[Lean 证明](../Tests/Counterexamples/GapFlip.lean#L223)覆盖同分布、几乎处处全路径有界以及非零样本在切换处不连续。在 $b(s)=1,\ v=v_p$ 时，切换前后第一层分别是 $1+U$ 和 $1-U$。联合事件 $\{\psi_1^-\ge0,\ \psi_1^+<0\}=\{U>1\}$ 的概率为 $1/4$。切换前合格的概率为 $3/4$，因此[条件概率为 $1/3$](../Tests/Counterexamples/GapFlip.lean#L253)。

若始终使用同一常值 $U$，各时刻分布相同而联合失败概率为零。[对照证明](../Tests/GapCoupling.lean#L52)与[上界](../Tests/GapCoupling.lean#L28)说明，取反过程在这个固定状态下达到可能的最大联合失败概率。旧段和新段各有[真实车辆解](../Tests/Counterexamples/GapFlip.lean#L200)，切换前后各 $1/4$ 秒内余量均不小于 $1/2$。这一检验既不要求独立重抽，也不把层传递失败当作碰撞。

#### 路线 A · 共用端点值，逐段控制增长

- [EVT-362](TheoremIndex.md#evt-362)、[EVT-363](TheoremIndex.md#evt-363) 和 [EVT-364](TheoremIndex.md#evt-364) 从段内导数及界得到连续的 $q$、$q'=\sigma_2'-v'$，以及 $s\le t$ 时的估计 $\lvert q(t)-q(s)\rvert\le(L_\sigma+L_v)(t-s)$。前车速度固定。相邻段可有不同的单侧导数。
- 由误差速率读数 $r=\sigma_2-h_2+\bar v-v$，[EVT-365](TheoremIndex.md#evt-365) 还原物理速率。[EVT-366](TheoremIndex.md#evt-366) 还需保持方程和限制域导数唯一性来识别真实二阶项。[EVT-367](TheoremIndex.md#evt-367) 在相邻段共用端点车速、扰动、前车速度和余量时传递第一层，允许模型同步和换力。
- [EVT-368](TheoremIndex.md#evt-368) 和 [EVT-369](TheoremIndex.md#evt-369) 把五个监测量的导数界转成变化界。前四个来自保持方程，误差加速度的变化另需控制。[`Follows.guard`](../ILeanSafeAutonomyCBF/EventDriven/GapRegular.lean#L120) 以一次准确起始采样与逐通道预算构造原有 `Guard`。含噪采样仍要另计测量误差。
- [连续正例](../Tests/GapContinuous.lean#L43)取 $\sigma_2(t)=\min(t,2-t)$，在 $[0,2]$ 内分别使用斜率 $1$ 和 $-1$。切换点 $t=1$ 处速率不可微，旧侧误差速率触界，新侧同步后为零，$b=41/2,\ q=1$。左右第一层均为 $43/2$。[两段安全](../Tests/GapContinuous.lean#L175)直接调用 `Decision.safe_hold`，不需要跨切换点求导。

#### 路线 B · 分开记录左右速率

保持实际车速、前车速度及余量在切换处连续，令 $\delta=\sigma_2^+-\sigma_2^-$。[EVT-370](TheoremIndex.md#evt-370) 给出 $q^+=q^-+\delta$。[EVT-371](TheoremIndex.md#evt-371) 说明公共速率恰好要求 $\delta=0$。[EVT-372](TheoremIndex.md#evt-372) 与 [EVT-373](TheoremIndex.md#evt-373) 进一步给出

$$
\psi_1^+=\psi_1^-+\delta,\qquad
\psi_1^+\ge0\quad\Longleftrightarrow\quad\delta\ge-\psi_1^-.
$$

若只知道 $\lvert\delta\rvert\le R$，由 [EVT-374](TheoremIndex.md#evt-374)，所有允许跳量均安全当且仅当 $R\le\psi_1^-$。若本段从 $a$ 持续到 $s$，实际鲁棒行使 $\dot\psi_1+\psi_1\ge0$，则 [EVT-375](TheoremIndex.md#evt-375) 给出

$$
\psi_1(s^-)\ge e^{-(s-a)}\psi_1(a^+).
$$

当已知段长或其上界时，可用这个下界提前为负跳变留出余量。[精确等号和超界](../Tests/GapJump.lean#L22)验证闭阈值。若单位时间内第一层恒为 1，精确判据可以承受下降 1，指数下界只有 $e^{-1}$。[该正例](../Tests/GapJump.lean#L44)说明提前估计可能偏保守。

#### 跳变后如何重算读数和控制力

在切换处保留同一质量 $M$、车速和阻力规律，允许 $\sigma_1,\sigma_2,\sigma_3$ 及 $\dot\sigma_2$ 的单侧值改变。以旧力 $u^-$ 评价误差导数对，扰动变化造成的增量为

$$
J(u^-)=\left(\Delta\sigma_2,\
\Delta\dot\sigma_2-\Delta\sigma_1-\Delta\sigma_3\,u^-/M\right).
$$

1. [EVT-376](TheoremIndex.md#evt-376) 将新侧读数分解为旧侧读数减校正量，加 $J(u^-)$ 及按新侧增益计算的同步和换力失配。[EVT-377](TheoremIndex.md#evt-377) 给出继续使用旧侧单次创新时严格入盒的精确判据。
2. [EVT-378](TheoremIndex.md#evt-378) 先同步速度，仍取旧力，用右侧读数更新偏置，等价于给同步旧读数补上 $J(u^-)$。此处须能取得右侧信息。[EVT-379](TheoremIndex.md#evt-379) 再用新力还原物理速率和二阶项。整个过程没有对跳跃求导。
3. 设换力半径为 $R_u\ge0$，加速度阈值为 $\mu$。[EVT-380](TheoremIndex.md#evt-380) 证明全窗留出裕量 $\eta$ 的充要条件为 $\lvert1-\sigma_3^+\rvert R_u\le M(\mu-\eta)$。[EVT-381](TheoremIndex.md#evt-381) 在 $\eta>0$、速率半径为正时保证窗内可行决策的两项误差导数严格入盒。实际调用时仍需使用新盒与新模型求解，验证该选择的保持解和增长界。

[重采样测试](../Tests/GapResample.lean#L23)中第一层从 7 降至 6，沿用旧读数却无法严格重启。重采样后，原最优力 4 使加速度误差恰好触界。限制换力半径为 $1/2$ 后，[新最优力](../Tests/GapResample.lean#L89)为 $7/2$，保留[裕量 $1/40$](../Tests/GapResample.lean#L113)。这是一次切换检验，下面另给完整执行。

#### 有限段递归与终点

[EVT-382](TheoremIndex.md#evt-382) 将原共同速率执行嵌入零跳量情形。新的 [`JumpExecution`](../ILeanSafeAutonomyCBF/EventDriven/GapSwitch.lean#L25) 使用共同物理余量和每段自己的速率 $q_i$。要求每个新决策点按右侧速率核算制动预算，问题可行时求优，所得最优力有相应的执行、增长与监测证书。下一力窗以实际旧力为中心，且显式核对两侧速率差。

[EVT-383](TheoremIndex.md#evt-383) 从初始两层非负出发，先用右侧预算推出当前问题可行，再以保持证书传播到左侧终点，最后用跳量判据传给下一段。每次满足精确跳量判据，等价于包含两侧第一层安全的整套 `Certified` 结论。反向仅使用右侧第一层非负，不能推广为单独保证 QP 可行或无碰撞的必要条件。

[EVT-384](TheoremIndex.md#evt-384) 用每段已知的最大向下损失和段首指数估计替代精确终点检验。[独立下游](../integration/Downstream/IntegralDemo/GapNoise.lean#L191)证明 600 段按最优力执行、601 个决策点均有唯一最优对，且 30 秒内物理余量非负。各实际执行段开始时两项误差导数严格入盒。末点右迹只需两层非负与重新求解可行，未要求再执行一段。另行回归[原 600 段执行](../integration/Downstream/IntegralDemo/GapNoise.lean#L224)和[采样反例 151](../Tests/Counterexamples/InterSampleACC.lean#L333)。

```powershell
lake --no-cache build Tests.Counterexamples.GapFlip Tests.GapCoupling Tests.GapContinuous Tests.GapJump Tests.GapResample
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.GapNoise IntegralDemo.UnknownACC
```

<a id="speed-floor"></a>

## 第 7.3 节 · 低速阻力与鲁棒力界

[反例 167](Assumptions.md#speed-167) · [反例 168](Assumptions.md#rest-168) · [定理索引](TheoremIndex.md#speed-floor) · [下游用法](LibraryUsage.md#speed-floor) · [P2-11 验收](Chapter7Remediation.md#p2-11)

原书第 106–108 页的式 (7.33)–(7.36) 涉及带符号阻力。库内[原阻力与正速延拓](../Examples/ACCResistance.lean#L58)分别在零点给出 $0$ 与 $c_0$。[车辆模型桥接](../Examples/UnknownACC.lean#L58)只在正速条件下替换阻力。下述两条路线和零速存在判据属于项目补充。算例采用归一化参数，保留 $\operatorname{sgn}(0)=0$。

### 路线 A · 在严格正速域内使用原最小点接口

设 $I=[v_c-s_v,v_c+s_v]$。[EVT-385](TheoremIndex.md#evt-385) 给出全盒正速的充要条件 $v_c-s_v>0$。对 $c_0\ne0$，[EVT-386](TheoremIndex.md#evt-386) 证明这也是带符号阻力与正速多项式在整个盒上一致的充要条件。此时 $c_2>0$，[EVT-387](TheoremIndex.md#evt-387) 将 $(2M-c_1)/(2c_2)$ 截到 $I$，直接给出旧 `Minimum` 见证。中心为正而左端为零仍不能替换。

监测覆盖把名义速度限制在 $I$（[EVT-388](TheoremIndex.md#evt-388)），相同的盒内阻力可以沿给定保持解替换（[EVT-389](TheoremIndex.md#evt-389)）。真车速度另需满足以下任一组充分条件。

- [EVT-390](TheoremIndex.md#evt-390) 要求速度跟踪误差至多为 $\varepsilon$ 且 $0\le\varepsilon<v_c-s_v$。同一时刻两种速度都严格为正。
- [EVT-391](TheoremIndex.md#evt-391) 和 [EVT-392](TheoremIndex.md#evt-392) 直接使用真实速度导数下界 $\dot v\ge-D$。若 $D\ge0$ 且段首 $v(a)>D(b-a)$，则全段 $v(t)\ge v(a)-D(t-a)>0$。

[非恒速执行](../Tests/GapPositive.lean#L75)在 $[0,1]$ 上令真速为 $1-t/25$、模型速度为 1、两车距读数均为 6，施力 3。逐项验证两场、扰动范围、监测、两种正速证书、硬约束与两层安全。原 [600 段正速算例](../integration/Downstream/IntegralDemo/UnknownACC.lean#L108)仍按原接口运行。

### 路线 B · 直接约束速度项的下界

写 $f(v)=F_n(v)/M-2v$。对左端为负、右端 $U\ge0$ 的盒，若 $f(v)=c\operatorname{sgn}(v)-dv+kv^2$ 且 $c,k>0,\ d\ge0$，令

$$
r=\min\{U,d/(2k)\},\qquad R=c-dr+kr^2.
$$

负支靠近零时从上方逼近 $-c$，零点实际取值为 0。$R$ 是正支连续延拓的最低值。[EVT-393](TheoremIndex.md#evt-393) 证明 $\inf_I f=\min\{-c,R\}$。[EVT-394](TheoremIndex.md#evt-394) 和 [EVT-395](TheoremIndex.md#evt-395) 给出最小点存在的充要条件 $R\le-c$，成立时可选 $r$。即使 $r=0$，公式仍有效，因为此时 $R=c>-c$，不会错误地选取零点。[EVT-396](TheoremIndex.md#evt-396) 特化为单位系数和[反例 167](Assumptions.md#speed-167)的未取得情形。[四组边界测试](../Tests/Counterexamples/SpeedInfimum.lean#L61)分别覆盖从左触零、从右触零、全负盒和 $R=-c$。

对一般阻力，不需跨零公式的系数假设。记 $z_c$ 为名义车距余量中心，$s_z,w,\nu,\mu$ 分别为车距、误差、一阶误差与二阶误差的半径。定义

$$
C=-h_1-\mu+2(h_2+v_p-\nu)+z_c-s_z-w.
$$

已有最小点可提供下确界（[EVT-397](TheoremIndex.md#evt-397)）。对每个速度，其余四个坐标同时取下端的角点属于独立盒（[EVT-398](TheoremIndex.md#evt-398)）。因此整行处处至少为 $\eta$，等价于 $\eta+u/M-C$ 是速度项下界（[EVT-399](TheoremIndex.md#evt-399)）。给定任意可靠下界 $L$，整行至少为 $L+C-u/M$（[EVT-400](TheoremIndex.md#evt-400)）。若 $L=\inf_I f$，这个值正是整行下确界（[EVT-401](TheoremIndex.md#evt-401)），故 [EVT-402](TheoremIndex.md#evt-402) 给出

$$
\bigl(\forall p\in B,\ \operatorname{row}(p,u)\ge0\bigr)
\iff u\le M(L+C).
$$

这里保留等号。即使没有最小点，界上也满足非严格鲁棒行。若另加坐标相关性，最坏角点未必可达，等价式的必要性需重新核查。

### 从力界到保持解

`FloorDecision.qp L` 把 $M(L+C)$ 与物理上限取较小者，保留 CLF 残差和代价。将参数从 $L$ 提高到 $K$，截断前力上限增加 $M(K-L)$（[EVT-403](TheoremIndex.md#evt-403)），硬可行集单调扩大（[EVT-404](TheoremIndex.md#evt-404)）。普通下界给出可靠性（[EVT-405](TheoremIndex.md#evt-405)），精确下确界保留全部鲁棒可行力（[EVT-406](TheoremIndex.md#evt-406)）。点态可行当且仅当物理下限不超过计算上限（[EVT-407](TheoremIndex.md#evt-407)）。[EVT-408](TheoremIndex.md#evt-408) 证明二次规划表示，[EVT-409](TheoremIndex.md#evt-409) 证明正罚权下可行与唯一最优对存在等价。实际安全还要求同一力的 `Follows`、监测证书和两层非负初值（[EVT-410](TheoremIndex.md#evt-410)）。旧接口提供最小点时，新旧 QP 整体相等（[EVT-411](TheoremIndex.md#evt-411)）。

对冻结场 $\dot v=g(v)-c\operatorname{sgn}(v)$，若 $c>0$、$g$ 在零点连续，在正长区间含初始右导数的解从静止出发，则必有 $g(0)=0$（[EVT-412](TheoremIndex.md#evt-412)）。反向用恒零速度构造解。该判据对标量闭段（[EVT-413](TheoremIndex.md#evt-413)）及增加 $\dot z=q-v$ 的二维闭段（[EVT-414](TheoremIndex.md#evt-414)）均为充要条件。二维情形可取 $z(t)=z(a)+q(t-a)$。结论不涉及唯一性或其他解概念。

[反例 168](Assumptions.md#rest-168)的 $g(0)=1/2$ 违反平衡条件。[下游对照](../integration/Downstream/IntegralDemo/GapEnvelope.lean#L63)固定单位车、零速中心及相同力界，仅改变名义车距余量中心。精确下确界为 $-1$，鲁棒上限为 $z_c-1$。当 $z_c=1$ 时，最优对 $(0,1)$ 有实解且全段安全，改用可靠下界 $-2$ 却会拒绝所有力。当 $z_c=2$ 时，唯一最优对 $(1/2,0)$ 无法从零速执行正时长的经典保持段。

<a id="figure73"></a>

### 图 7.2 · 物理量、初值与统计范围

核查 PDF 第 124 页图 7.2 和第 65 页表 4.1。式 (7.33) 的三个随机量按正文分别取区间 $[-0.2,0.2]$ m/s²、$[-2,2]$ m/s 和 $[0.9,1]$ 上的均匀分布。原有确定性证书使用这些界限作路径条件。[反例 166](Assumptions.md#flip-166) 单独给出一种满足第二项分布的时间耦合。标准事件监测采样率 20 Hz，时间驱动比较步长 0.1 秒。采样次数、实际触发次数和 QP 成功求解次数需要分开。

| 图示与文字 | 可核实的内容 | 限制 |
| --- | --- | --- |
| 图 7.2a 上图，速度 | 表 4.1 给定初始速度 6 m/s。[车速比较](../Tests/GapFigure.lean#L75)只需速度连续且各时刻的右导数满足真实方程和输入、扰动界。由 $v(t)\le 6+4.124t$ 得 [2 秒时至多 14.248 m/s](../Tests/GapFigure.lean#L90)。 | 图中 2 秒处多条曲线已接近 24 m/s。该读图与上述条件有冲突，需核实初态、时间原点、单位和输入设置。 |
| 图 7.2a 下图，归一化输入 | 表 4.1 给出 $M=1650$ kg、$c_a=c_d=0.4$、$g=9.81$ m/s²。[力界](../Tests/GapFigure.lean#L23)等价于 $\lvert u/M\rvert\le3.924$ m/s²。 | 蓝线有峰值看起来越过绝对值 5 的刻度。如果按标出的 $u/M$ 读图，则[这样的值与力界不相容](../Tests/GapFigure.lean#L29)。$u/M$、扣除阻力后的加速度及实际受扰加速度有区别。 |
| 图 7.2b，车距余量及第一层 | 表 4.1 初始距离 100 m，安全距离 10 m，前车速度 13.89 m/s。由扰动界得[初始两层](../Tests/GapFigure.lean#L36) $b=90$，$\psi_1\in[95.89,99.89]$。 | 两个纵坐标的显示范围都截去了相应初值。图中蓝线是事件驱动，红、绿为不带与带同步的时间驱动。曲线及局部放大图不能证明连续时间或所有初态的前向不变性。 |

**实验结论。** 图 7.2a 还用洋红色表示较低不确定性。正文报告不确定性降低一个数量级后控制较平滑，事件驱动相对时间驱动的 QP 数量约减少 50%，将前两个扰动范围加倍后在 20 Hz、100 Hz 下事件数约增加 23%。这些是原书 MATLAB 运行的经验结果，包括单次求解小于 0.01 秒的报告。书页未提供足以确定轨迹与统计量的扰动样本、名义参数和五项半径、全部求解日志或绘图程序。本次不复现随机仿真，也未把这些近似比例、运行时间或读图坐标当作 Lean 定理。

<a id="verify73"></a>

### 第 7.3 节复验

```powershell
lake --no-cache build Examples.UnknownACC Examples.ACCGapTrace Examples.ACCEventHold
lake --no-cache build Tests.Counterexamples.InterSampleACC Tests.GapRegularity Tests.GapReset Tests.GapSuccessor Tests.GapFigure
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.UnknownACC
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.UnknownACC
```

全库验证见 [README](../README.md#本地验证)。第 7.3 节验收时项目版本为 `0.6.0`。第 7 章七项路线与[审查整改](Chapter7Remediation.md#checkpoint)分开统计，均已随 [v0.7.0](Release.md#v0-7-0) 发布。

<a id="restart-program"></a>

## P1-01 · 第 7.2.1 节算法 1 的严格重启

[反例 152](Assumptions.md#restart-conflict-152)给出完整的冻结最优解与共同轨迹。重置时状态同步，旧指令速差为零，式 (7.16) 的可行输入为 $[1,2]$，但切换后严格速差界要求 $-1/2<u<1/2$。两者没有共同输入。若按旧流程继续保持最优指令，安全性会早于第一次等号失效。[EVT-051](TheoremIndex.md#evt-051) 明确要求起点严格入盒，仍然成立。

### 为同一个输入求解

在同步点 $q$，用 $u$ 表示输入坐标，$v$ 表示其物理指令。记原硬可行集为 $H$，$F$ 为真实场，$A^+$ 为重置后的模型场。监测坐标 $c_i$ 对应的真实速差幅值为

$$
r_i(v)=\left|c_i\big(F(q,v)-A^+(q,v)\big)\right|.
$$

`CanRestart` 要求存在同一个 $u\in H$ 满足所有 $r_i(v)<\nu_i$。实用筛选可以用有证明的上界 $G_i(v)$ 代替真实值，加入

$$
u\in H,\qquad G_i(v)+\eta\le\nu_i\quad(\forall i),\qquad \eta>0.
$$

[主库实现](../ILeanSafeAutonomyCBF/EventDriven/RestartProgram.lean)保留了式 (7.17) 冻结点的目标、松弛与原鲁棒约束。对固定裕量求解，不把裕量作为新的优化变量。

| 决策问题 | Lean 结论 |
| --- | --- |
| 给定决策能否通过？ | [EVT-193](TheoremIndex.md#evt-193) 分解为原可行对及所有速差裕量不等式。 |
| 是否有任意一个可行对？ | [EVT-194](TheoremIndex.md#evt-194) 消去自由松弛，输入域、鲁棒行和裕量约束必须有共同输入。 |
| 原最优指令能否复用？ | 若该对通过筛选，[EVT-195](TheoremIndex.md#evt-195) 保证仍然最优。若该对被拒，需重新判断交集。 |
| 闭约束下能否取到最优值？ | [EVT-196](TheoremIndex.md#evt-196) 要求输入盒在决策坐标下的原像紧、每个估计连续。此时可行等价于有最优解。 |
| 重启本身何时可行？ | 监测族有限，取 $G_i=r_i$ 时，[EVT-197](TheoremIndex.md#evt-197) 证明严格可行等价于存在某个正裕量使闭约束可行。空族也成立。再加上述紧性和连续性，[EVT-198](TheoremIndex.md#evt-198) 将右侧换为存在某个正裕量使闭问题有最优解。 |

### 为什么需要区分严格入盒和闭约束取优

[取优回归](../Tests/RestartProgram.lean#L48)仅更换真实场为 $\dot x=2u-2$，模型仍为 $\dot y=u$。严格重启要求 $\lvert u-2\rvert<1$，硬可行集缩为 $(1,2]$。任何可行对均可用 $((1+u)/2,0)$ 严格降低代价，因而[可行却无最优解](../Tests/RestartProgram.lean#L75)。若令 $\eta=0$，原最优对仍会通过，但恰在阈值上。对任意 $0<\eta\le1$，[闭约束最优对](../Tests/RestartProgram.lean#L98)为 $(1+\eta,0)$。

**未知场与保守性。** [EVT-199](TheoremIndex.md#evt-199) 把校正后的旧残差与切换失配分别取投影绝对值后相加，用其上界认证新指令的速差。这个上界必须在原硬可行集上成立。由[EVT-200](TheoremIndex.md#evt-200)，通过正裕量筛选即可严格重启。反向一般不成立，例如[完全匹配的模型](../Tests/RestartProgram.lean#L35)速差为零，但取常数估计 1、阈值 1 时任何正裕量都被拒绝。一般连续上界也未必保留 QP 结构。

### 从返回的指令到真实轨迹

[EVT-201](TheoremIndex.md#evt-201) 用返回的可行对、正裕量、可靠上界、同步重置和正误差及位移阈值，推出换指令后起点严格入盒。[EVT-202](TheoremIndex.md#evt-202) 再接入原单段定理。需另给精确极值、中心一致、比较函数零点、相对阶匹配、安全初值、驻域、真实速度连续、该指令的共同执行及首次触界。结论是闭保持段上真实安全函数和一阶 CBF 表达式均非负。见[独立下游验证](LibraryUsage.md#restart-program)。

**执行边界。** 交集为空时，不能凭旧最优解继续下发。备用控制、下一决策点可行性及排除事件聚积需要各自的证明。本次未改变原积分问题，也未把单段结论外推至整条闭环。

```sh
lake --no-cache build Tests.Counterexamples.RestartConflict Tests.RestartProgram
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.Restart
```

<a id="high-uniform"></a>

## P1-02 · 如何在选取输入之前验证高阶递推

原书第 103–105 页，PDF 第 119–121 页。先核对式 (7.21) 中实际微分的评价点，再核对式 (7.22)–(7.28) 中的取界范围，最后才将式 (7.29)–(7.30) 的冻结决策用于保持段。这里补足[点态可行判据](TheoremIndex.md#evt-092)与[单段定理](TheoremIndex.md#evt-098)之间的递推条件。原条件版定理继续保留。

### 先区分监测盒和安全搜索域

将模型状态与低阶误差组成 $z=(y,e,\ldots,e^{(m-1)})$，将最高阶误差导数记为 $d=e^{(m)}$。令 $B$ 表示 `monitorBox`，仅要求模型状态在指定域与位移盒内，且所有误差及导数满足闭界。令 $S$ 表示 `points`。两者满足

$$
S=\{(z,d)\in B:\ \forall i<m,\ H_i(z)\ge0\}.
$$

[EVT-203](TheoremIndex.md#evt-203) 给出精确分解。[EVT-204](TheoremIndex.md#evt-204) 从驻域、中心一致与监测闭界推出实际数据属于 $B$。若预先只在 $S$ 上证明一致性，直接套用 EVT-098 时就缺少整个保持段属于 $S$ 的依据。改在 $B$ 上核验递推可以避免提前假设未来各层安全。

### 路线一 · 低层不依赖待求指令

令 $D$ 为候选物理指令集。`UniformOn D` 要求对每个 $v\in D$ 和每个 $(z,d)\in B$，重建输出、低层可微性与真实递推均成立。对纯漂移递推，记 $V_0$ 为模型漂移与误差移位，$V_u$ 为输入方向，$Jd$ 为最高阶误差注入。需要验证

$$
\begin{aligned}
H_{i+1}(z)&=DH_i(z)[V_0(z)]+\alpha_i(H_i(z)),\\
DH_i(z)[V_u(z,v)+Jd]&=0,\qquad i+1<m .
\end{aligned}
$$

| 结论 | 数学作用 |
| --- | --- |
| [EVT-205](TheoremIndex.md#evt-205) | 只需核对 $0,\dots,m-1$ 层与漂移递推一致及其可微性。末行另算。 |
| [EVT-206](TheoremIndex.md#evt-206) | 在漂移递推前提下，统一一致性等价于盒内每个候选的遗漏项之和为零。 |
| [EVT-207](TheoremIndex.md#evt-207) | 固定 $z,v$ 后，独立盒允许将 $d$ 换成零。先证输入项为零，再相减得到最高阶误差项为零。分项消去与合并消去在此等价。 |
| [EVT-208](TheoremIndex.md#evt-208) | 若 $D$ 包含在有限输入方向生成的像内，逐列消去输入项并验证最高误差项即可。无需可逆坐标或线性无关。 |
| [EVT-209](TheoremIndex.md#evt-209) | 对给定共同解，用误差光滑性、严格起步和首次触界导出整段监测闭界，再将全盒证明应用到同一新指令和每个实际时刻。 |
| [EVT-210](TheoremIndex.md#evt-210) | 若认证集覆盖冻结硬可行集的物理指令像，给定可行对即可提取同一鲁棒行与递推一致性，直接调用定理 7.2 的单段版。 |

在一条给定轨迹上 $d$ 可能由动力学决定。分项消去对单条轨迹未必必要。[反例 148](Assumptions.md#mixed-evaluation-148)验证实际递推缺项。对同一模型，[全盒回归](../Tests/HighUniform.lean#L37)进一步证明纯漂移层在 $D$ 上统一一致当且仅当 $D\subseteq\{0\}$。

### 路线二 · 低层依赖待求指令

[反例 153](Assumptions.md#moving-search-153)给出 $H_1^v=1/4+v/2$ 的独立盒见证，成员条件为 $v\ge-1/2$。真实执行的误差速率与见证不相容，故不能将它用作失安轨迹。令 `forInput` 只替换层函数 $H^v$，在计算微分时保持 $v$ 固定。

| 结论 | 数学作用 |
| --- | --- |
| [EVT-211](TheoremIndex.md#evt-211) | 每个精确域 $S_v$ 都是公共监测盒与该指令的逐层非负集合之交。 |
| [EVT-212](TheoremIndex.md#evt-212) | 单一集合能同时精确表示所有 $S_v$ 当且仅当任意两个允许输入在每个盒内点对低层安全的判定相同。相同集合仍不足以保证被取界的函数相同。 |
| [EVT-213](TheoremIndex.md#evt-213) | 对非空紧乘积域 $U\times B$，四个标量项及每个输入列联合连续即可得到共同的分项界。已对[反例 153 的修正族](../Tests/HighUniform.lean#L130)实际应用。 |
| [EVT-214](TheoremIndex.md#evt-214) | 将 `CommonBound` 限制到任一允许指令的安全域，得到 `HighBound`，无需在该域内取到界。 |
| [EVT-215](TheoremIndex.md#evt-215) | 将输入坐标合成为物理指令。按同一指令选层和执行时，公共鲁棒行在整个监测盒上不超过真实展开末行。 |
| [EVT-216](TheoremIndex.md#evt-216) | 对同一指令，公共行不大于逐指令精确分项行。负输入坐标使用列上界，比较时相应反向。 |
| [EVT-217](TheoremIndex.md#evt-217) | 允许自由 CLF 松弛时，公共界冻结问题有解等价于存在满足输入限制与公共行的同一输入。 |
| [EVT-218](TheoremIndex.md#evt-218) | 每个允许指令的对应层在盒内对该指令一致时，用可行对确定实际层，核对该层的初值和共同执行，通过 `HighBound.on_hold` 得到闭段安全。 |

**保守性边界。** [双积分器测试](../Tests/HighOuterBox.lean#L28)让所有指令共用同一组正确递推。中心为零，输入区间 $[-2,2]$，位移、误差及二阶误差半径均为 $1/4$，一阶误差半径为 1。两种取界方式各有共同的极值点。

| 域 | 比较项下界 | 余项下界 | 最高误差项下界 | 鲁棒行 | 允许输入 |
| --- | ---: | ---: | ---: | --- | --- |
| 安全域 $S$ | $0$ | $-1/2$ | $-1/4$ | $u-3/4$ | $[3/4,2]$ |
| 独立盒 $B$ | $-7/4$ | $-5/4$ | $-1/4$ | $u-13/4$ | 空集 |

[精确问题可行](../Tests/HighOuterBox.lean#L202)。放大后的盒中多出一个[低层不安全的点](../Tests/HighOuterBox.lean#L123)，在这个点即使用最大输入，末行也只有 $-5/4$。由全盒上界比较可得[任何覆盖整个盒的共同界均无可行指令](../Tests/HighOuterBox.lean#L211)。因此全盒验证递推与全盒计算鲁棒界应分开选择。固定层能通过消项判据时，可以继续在较小的安全域上取界。

**安全结论的范围。** 两条路线都要求阶数大于一、有限监测、所选指令对应的实际共同解、模型驻域与中心一致、误差足阶光滑、各层初值非负、比较函数的符号与零点条件、严格起步和首次触界。精确路线另要求半开段内最高阶系数非零。公共界路线也允许在对应时刻用严格正鲁棒行代替这一项。结论覆盖首次触界的旧指令端点，未保证下一次求解或全时覆盖。见[非零误差正例及下游调用](LibraryUsage.md#high-uniform)。

<a id="full-execution"></a>

## P1-03 · 事件能否一直触发下去，且真实解始终存在？

原书式 (7.18)–(7.20) 与定理 7.1、7.2 的多段解释涉及两个独立问题。第一，从当前状态出发，下一段解、输入和更新后的状态能否继续满足执行条件？第二，若每次确实都有下一段，任意未来时刻是否都在这些段里？单段安全与严格重启都不能单独回答这两个问题。

### 两种机制在同一时刻失效

沿用逐分量首次触界。旧指令负责闭段终点读数，新指令须在重置后重新验证。下表两例都满足相对阶匹配、精确分项界、含松弛的冻结最优性、状态同步和累计漂移关系，在 $[0,1)$ 内满足相应多段安全定理。

| 性质 | [反例 154](Assumptions.md#optimal-zeno-154) | [反例 155](Assumptions.md#fixed-escape-155) |
| --- | --- | --- |
| 更新方式 | 漂移按累计创新更新，输入增益可随段改变 | 真实场与固定模型相同，创新恒为零 |
| 唯一最优物理输入 | $1$ | $0$ |
| 首次触界 | 第一分量速差达到阈值 | 第三分量模型位移达到阈值 |
| 段长 | $2^{-n-1}$ | $1/((n+1)(n+2))$ |
| 重启裕量 | 至多为本段时长，趋于零 | 统一取 $1/8$ |
| 各观测量相对段首的增长界 | 统一取 5 | 至少为 $(n+1)(n+2)$ |
| $t=1$ 的问题 | 时钟不覆盖 1，物理轨迹可延长 | 时钟不覆盖 1，完整状态无连续延拓 |

因此，单靠严格内点不足以推出共同正裕量，单靠共同正裕量也无法排除增长界发散。

反例 155 的[闭段解存在判据](../Tests/Counterexamples/FixedEscapePath.lean#L178)区分两个方向。对给定初态，任何允许输入下的 $[0,b]$ 经典解都要求 $b<1$。反过来，对每个 $0\le b<1$，至少存在一个允许输入和一条相应的经典解，可取 $u\equiv0$。这不保证每个允许输入都能执行到该时刻。原最优轨迹也[无法连续延拓至 $t=1$](../Tests/Counterexamples/FixedEscapePath.lean#L102)。

### 如何检查时钟

令 $f$ 是任一监测分量，$r$ 为其阈值。若段首有 $\lvert f(t_n^+)\rvert+\eta_n\le r$，且整段满足 $\lvert f(t)-f(t_n^+)\rvert\le L_n(t-t_n)$，则在触界分量上以反三角不等式得到

$$
t_{n+1}-t_n\ge\eta_n/L_n,\qquad \eta_n>0,\quad L_n>0 .
$$

估计只比较本段读数与段首读数。需要验证真实监测量沿时间的增长，误差导数的幅值界与它的变化界应分开处理。可直接复用[已有驻留时间结果](#multi-hold)。以下判据中，只有第一条是对严格递增无限时钟的等价刻画。

| 定理 | 内容 |
| --- | --- |
| [EVT-219](TheoremIndex.md#evt-219) | $t_n\to+\infty$ 当且仅当每个有限 $T$ 都有 $\delta_T>0$，使所有满足 $t_n\le T$ 的段都有 $t_{n+1}-t_n\ge\delta_T$。正向取有限前缀最小间隔。反向若全序列有上界，在该上界处可取统一正下界，产生矛盾。 |
| [EVT-220](TheoremIndex.md#evt-220) | 对一阶监测，在 $T$ 前开始的段共享正裕量与正增长上界即足够。最后一段的增长估计须延伸至其触界时刻。 |
| [EVT-221](TheoremIndex.md#evt-221) | 高阶监测须包括误差的一至最高阶各个导数及模型位移。 |

若能直接证明 $\sum_n\eta_n/L_n$ 的部分和趋于无穷，也可避免寻找全局统一常数。[实际间隔为调和项的检验](../Tests/FullExecution.lean#L40)排除了统一正下界，而[反例 149 的时钟](../Tests/FullExecution.lean#L106)连有限时域条件也不满足。某组估计的和有限，并不能据此认定实际段长可求和。

### 如何检查执行

[Execution](../ILeanSafeAutonomyCBF/EventDriven/Execution.lean) 允许每段使用独立轨迹。`FullExecution` 保存真实闭段解与物理端点相接、时钟趋于无穷和拼接输出安全。求解器最优性或模型重置可作为附加关系保留。

| 定理 | 可直接使用的结论 |
| --- | --- |
| [EVT-222](TheoremIndex.md#evt-222) · [EVT-223](TheoremIndex.md#evt-223) · [EVT-224](TheoremIndex.md#evt-224) | 覆盖从初时起的射线，物理状态连续，在每个有限闭时域上有界。 |
| [EVT-225](TheoremIndex.md#evt-225) · [EVT-226](TheoremIndex.md#evt-226) | 在左闭右开段上满足实际保持输入的动力学。每个前向时刻都有活动段、相应段内导数与安全输出。切换时允许两侧导数不同。 |
| [EVT-227](TheoremIndex.md#evt-227) | 已有段解时，从安全初值、逐段传播、端点相接和时钟发散得到全时执行。 |
| [EVT-228](TheoremIndex.md#evt-228) | 未给定时钟时，在每个就绪安全状态选择后继、输入及实际安全解。用端点安全递归构造下一状态，再用发散的时长下界之和保证覆盖。保留用户定义的后继关系。 |

[FullSafety](../ILeanSafeAutonomyCBF/EventDriven/FullSafety.lean) 把上述结论接到原书的单段安全条件上。

| 可用信息 | 一阶 | 高阶 |
| --- | --- | --- |
| 每个有限时域的间隔下界 | [EVT-229](TheoremIndex.md#evt-229) | [EVT-234](TheoremIndex.md#evt-234) |
| 共同正裕量和共同有限正增长界 | [EVT-230](TheoremIndex.md#evt-230) | [EVT-235](TheoremIndex.md#evt-235) |
| 逐段裕量与增长界之比的和发散 | [EVT-231](TheoremIndex.md#evt-231) | [EVT-236](TheoremIndex.md#evt-236) |

- **仅给一阶局部规则时**，[EVT-232](TheoremIndex.md#evt-232) 从就绪安全初态出发，每步要求相接的 `LowPiece`、后继就绪、首次触界、监测界与指定关系。由单段定理推导安全，不预设未来轨迹或事件序列。证明给出存在性，并不保证任意选择都符合规则。
- **给定高阶分段解时**，[EVT-233](TheoremIndex.md#evt-233) 先在旧段末到新段首传递 $i<m$ 的层非负性，再在各自导数域上逐段证明 $0\le i\le m$ 各层非负。物理端点相接另行核验。高阶拼接定理仍需每段证书及首次触界，不能由冻结 QP 推出后继必然存在。
- **事件只有有限次时**，沿用 [一阶永久保持](../ILeanSafeAutonomyCBF/EventDriven/LowSequence.lean)和[高阶永久保持](../ILeanSafeAutonomyCBF/EventDriven/HighSequence.lean)。末段须有实际全射线解且不再触发。一次未观测到触界不足以保证末段存在。

[独立下游调用](LibraryUsage.md#full-execution)分别检验从一阶局部规则生成全时执行，以及二阶给定解的统一界与变下界两种证明。

<a id="gap-margin"></a>

## P1-04 · 从 ACC 最优换力到采样间安全

[反例 156](Assumptions.md#force-jump-156)分开检验了式 (7.36) 的冻结可行性、式 (7.37) 的更新与换力后的实际读数。原最优力从 3 变成 5 时，二阶误差幅值从 0 跳到 $1/10$，超过 $1/20$ 的阈值。两次求解均有唯一最优对，首段可调用 [EVT-192](TheoremIndex.md#evt-192)。[第二段执行条件不成立](../Tests/Counterexamples/ForceJump.lean#L127)，所以该例不反驳 EVT-192。以下修正方案和证明为项目补充。

### 先检查闭窗口是否保留可行力

记 $u_-$ 为上一段实际施加的力，$\rho$ 为换力半径，$c$ 为车距鲁棒行给出的力上限。设置

$$
\ell=\max(u_{\min},u_--\rho),\qquad h=\min(u_{\max},u_-+\rho),\qquad
U_\rho=[\ell,\min(h,c)] .
$$

只替换硬力区间，保留原努力代价、跟踪行、CLF 松弛及罚权。直接要求严格重启可能产生开区间，反例中下确界 10 无法取到。仅把开区间闭合也不够，最优力 4 正好触界。

| 结论 | 用法 |
| --- | --- |
| [EVT-237](TheoremIndex.md#evt-237) · [EVT-238](TheoremIndex.md#evt-238) | 新硬域和可行对均为原约束加 $\lvert u-u_-\rvert\le\rho$。 |
| [EVT-239](TheoremIndex.md#evt-239) | 非空的充要条件为 $\ell\le h$ 且最坏车距行在 $\ell$ 处非负。用松弛吸收跟踪残差，再利用鲁棒行对力单调递减。 |
| [EVT-240](TheoremIndex.md#evt-240) · [EVT-241](TheoremIndex.md#evt-241) | 若旧力仍满足本次硬约束且半径非负，至少有一个可行对。若本次原最优力已经在窗口内，原最优对可直接保留。 |
| [EVT-242](TheoremIndex.md#evt-242) · [EVT-243](TheoremIndex.md#evt-243) | 窗口固定后仍为二次规划。正质量、正罚权下，修正问题可行当且仅当力与松弛的最优对存在且唯一。 |

将原制动预算中 $u_{\min}$ 换成 $\ell$，同时要求 $\ell\le h$，得到 [EVT-244](TheoremIndex.md#evt-244)。沿用原符号，$v_*$ 为最坏名义速度，$s_z,s_v,w,\nu,\mu$ 是五个监测半径。同步与速率失配条件仍按 [EVT-191](TheoremIndex.md#evt-191) 检查。

$$
C+s_z+w+2s_v+4\nu+\mu\ \le\
-h_1+\frac{F_n(v_*)-\ell}{M}.
$$

该不等式结合 $q+b\ge0$ 和 $q\ge-C$ 推出修正下端的鲁棒行非负。[窗口与原硬域分离的测试](../Tests/GapMargin.lean#L24)表明原预算本身不足。另一方面，反例 156 在 2 秒处取半径 $1/2$ 仍可行，却[不存在非负 $C$ 通过该修正预算](../Tests/Counterexamples/ForceJumpOpt.lean#L153)。可先做精确非空检验，避免把充分条件误作必要条件。

### 更新后再评估旧力基线

设 $r_0,d_0$ 是新模型同步并完成偏移更新以后，用旧力重新计算的车距误差一、二阶导数。换力时

$$
r^+=r_0,\qquad d^+=d_0+\frac{1-\sigma_3}{M}(u-u_-).
$$

| 结论 | 条件与范围 |
| --- | --- |
| [EVT-245](TheoremIndex.md#evt-245) | 在同步速度上用旧力做一次创新校正时，$d_0=0$。对于 $\rho\ge0$，整个对称窗口满足 $\lvert d^+\rvert+\eta\le\mu$ 当且仅当 $\lvert1-\sigma_3\rvert\rho\le M(\mu-\eta)$。端点给出必要性。[增益匹配](../Tests/GapMargin.lean#L66)时无需除以零。 |
| [EVT-246](TheoremIndex.md#evt-246) | 任意偏移更新下，若 $\lvert d_0\rvert\le D$ 且 $\lvert1-\sigma_3\rvert/M\le K$，则 $\lvert d^+\rvert\le D+K\lvert u-u_-\rvert$。 |
| [EVT-247](TheoremIndex.md#evt-247) | 累计校正时，$D$ 须覆盖旧模型速度与同步速度的名义阻力差除以质量后，减去此前二阶创新和的残差。见[非零历史测试](../Tests/GapMargin.lean#L77)。 |
| [EVT-248](TheoremIndex.md#evt-248) | 若 $\lvert r_0\rvert<\nu$ 且 $D+K\rho<\mu$，每个修正可行对都保证两阶误差导数严格重启。[半单位窗口](../Tests/GapMargin.lean#L45)直接调用此结论。 |

若增益未知，应使用经验证的上界。完整对称窗口与原硬域相交后，最远端点可能已被排除，此时全窗界可能偏保守。

### 同一力还须满足保持条件

给定段长 $\Delta$，`HoldBudget` 使用一次精确段首读数。对名义速度位移、名义车距位移、车距误差及其一、二阶导数五个信号 $f_i$，要求对实际执行力建立

$$
\lvert f_i(t)-f_i(t_k)\rvert\le L_i(t-t_k),\qquad L_i\ge0 .
$$

二阶通道要求 $D+K\rho+L_d\Delta\le\mu$，其余四个通道要求 $\lvert f_i(t_k)\rvert+L_i\Delta\le R_i$。严格起步条件另行保留。仅有扰动幅值界不能自动给出这些变化界。

| 结论 | 证明中的作用 |
| --- | --- |
| [EVT-249](TheoremIndex.md#evt-249) · [EVT-250](TheoremIndex.md#evt-250) | 用实际换力界推出段首二阶读数上界与两阶严格起步。 |
| [EVT-251](TheoremIndex.md#evt-251) | 由 `HoldBudget.guard` 构造原 `Guard`，再用同一可行力的 `Follows` 解和两个非负初值，得到闭段内 $b\ge0$ 且 $q+b\ge0$。 |
| [EVT-252](TheoremIndex.md#evt-252) | 各决策点满足修正预算，可行时按修正问题求优，所选力有保持解及增长界，各段真实余量和速率一致。用两层安全传播归纳得到 $N+1$ 点可行且最优对唯一、前 $N$ 段按最优力执行并安全。 |
| [EVT-253](TheoremIndex.md#evt-253) | 逐段核对旧力等于上一段实际施加的力，给出实际跳变量界和两阶误差导数严格重启。首段取指定的旧力。 |

这里未从冻结求解自动推出局部解和变化界，未要求第 $N+1$ 段执行，也未推出无限时间覆盖。带噪声、多采样点的证明可继续使用 `Guard` 的原接口。[独立下游](LibraryUsage.md#gap-margin)在另设参数下给出 600 段实例。

<a id="update"></a>

## 后续维护

按[入库标准](TheoremAdmission.md#chapter-membership)把新增编号登记至第 7 章，逐项维护来源和回链。记录真实场的已知信息、模型参数的适用范围、域及量词，区分结构相对阶、共同执行和实际安全。原书路线按[验收项](BookMap.md#step-11)计数。

# 第 7 章只读审查整改台账

[只读审查报告](第7章_未知动力学与事件触发控制理论库只读审查报告_67cc49b.pdf) · [路线 11](BookMap.md#step-11) · [逐式核查](Chapter7Coverage.md) · [P1-01 验收](#p1-01) · [P1-02 验收](#p1-02) · [P1-03 验收](#p1-03) · [P1-04 验收](#p1-04) · [P1 联合验收](#p1-joint) · [P2-01 验收](#p2-01) · [P2-02 验收](#p2-02) · [P2-03 验收](#p2-03) · [P2-04 验收](#p2-04) · [P2-01 至 P2-04 联合验收](#p2-first) · [稳定版 v0.6.0](Release.md#v0-6-0)

<a id="checkpoint"></a>

## 审查检查点

报告审查 [`67cc49b`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/67cc49b2e108075529c827ea8221810eed44af2b)。[PR #76](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/76) 仅新增报告，合入主分支 [`5dd4287`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/5dd428768dcd14cb20d9eb6e067c9b5e578a2045)。[工作分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52217059004)、[合并请求](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52217098936)和[主分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52220553085)的 `build` 与 `release-check-tests` 均通过。以下整改从该检查点开始，单独验收。

| 等级 | 报告所列问题 | 本地完成 | 待处理 |
| --- | ---: | ---: | ---: |
| P0 | 0 | 0 | 0 |
| P1 | 4 | [4](#p1-joint) | 0 |
| P2 | 11 | [4](#p2-first) | 7 |
| P3 | 3 | 0 | 3 |
| **合计** | **18** | **8** | **10** |

整改进度 **8 / 18** 与本章路线 **7 / 7** 分开统计。四项 P1 已随 [PR #77](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/77) 合入 [`ae8081a`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/ae8081a28f586c768ff773f38b611ffbcd4ed993)，[主分支验证](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52302473225)通过。[P2-01 至 P2-04](#p2-first) 已完成本地联合验收。项目版本保持 `0.6.0`。

<a id="p1-01"></a>

## P1-01 · 算法 1 换指令后的严格重启

**结论**　即使在重置时同步了状态、旧指令下的速差为零，冻结 QP 的唯一最优指令仍可能让速差立即越界。要从本次求解走到一次安全保持，必须检验**实际选中的新指令**。新接口把可验证的速差上界加入硬约束，保留式 (7.16) 的鲁棒行、原有 CLF 松弛和目标函数。

| 验收步骤 | 可复核证据 |
| --- | --- |
| 1. 核对起点 | [反例 152](Assumptions.md#restart-conflict-152)取 $\dot x=-u$、$\dot y=u$，$u\in[-2,2]$。两侧安全输出均为恒等函数，相对阶均为一。起点 $x=y=0$，旧输入为零，三个阈值均为 1。 |
| 2. 核对冻结最优解 | [精确分项极值与唯一性证明](../Tests/Counterexamples/RestartConflict.lean)给出鲁棒行 $u-1\ge0$。最小化 $u^2+\delta^2$ 的唯一解为 $(1,0)$。 |
| 3. 检查共同输入 | 原硬约束要求 $u\in[1,2]$，严格重启要求 $2\lvert u\rvert<1$。所有原可行输入都违反速差闭界，改变 CLF 松弛也无法补救。 |
| 4. 回放失效过程 | `counterexample152` 证明执行 $u=1$ 得 $x=-t$、$y=t$。速差始终为 $-2$。首次满足触界等式的时刻是 $1/2$，但在整个 $(0,1/2)$ 内真实状态已经不安全。此时[定理 7.1 的单段版本](TheoremIndex.md#evt-051)要求的严格起步条件不成立。 |
| 5. 刻画严格重启 | [`Program.CanRestart`](../ILeanSafeAutonomyCBF/EventDriven/RestartProgram.lean)要求同一输入通过原硬约束和每个严格速差界。监测族有限时，这等价于存在某个 $\eta>0$，使按真实速差幅值构造的 `guarded` 问题可行。 |
| 6. 用已知信息筛选 | [`Program.Certifies` 与 `Program.guarded`](Chapter7Coverage.md#restart-program)允许在原硬约束集上证明上界 $G_i(u)$，求解时要求 $G_i(u)+\eta\le\nu_i$。输入坐标域紧且各上界连续时，该问题可行即有最优解。通过附加约束的原最优解仍然最优。 |
| 7. 从求解接到安全 | [重启测试](../Tests/RestartProgram.lean)核对接口。`Program.guarded_safe_on_hold` 用同一可行决策证明重启并接入定理 7.1。仍需精确极值、相对阶匹配、安全初值、域内联合轨迹、速度连续及首次触界等条件。 |
| 8. 独立下游对照 | [正例](../integration/Downstream/IntegralDemo/Restart.lean)将真实动力学改为 $\dot x=ku$，$k\in[3/4,5/4]$。同一最优指令 $u=1$ 使速差幅值至多为 $1/4$。模型位移在 $t=1$ 首次触界，整个 $[0,1]$ 上 $x(t)=kt\ge0$ 且 $k+x(t)\ge0$。 |

**适用范围**　未知动力学下，使用估计上界前需要验证它覆盖新指令引起的失配。某个固定裕量或保守上界下筛选失败，不能据此断言严格重启无解。一般上界可能改变优化问题的类型，原来的二次规划结构需另行核对。备用策略的安全性和下一次求解的可行性也需要单独证明。

**取优边界。** [回归测试](../Tests/RestartProgram.lean#L75)还给出一个严格可行却没有最优解的例子。把真实场换成 $\dot x=2u-2$，严格条件将 $[1,2]$ 缩为 $(1,2]$。对每个 $0<\eta\le1$，改用闭裕量约束后[最优对为 $(1+\eta,0)$](../Tests/RestartProgram.lean#L98)。

### 本地验收记录

| 检查范围 | 结果 |
| --- | --- |
| 主库、示例、测试 | 构建通过。公理检查覆盖 738 个模块、18,408 个声明，含自动生成项。 |
| 定理索引 | 1,369 条公开定理与引理的声明位置、总入口可见性和编号历史均通过。 |
| 独立下游 | 71 个模块构建通过。增益区间正例同时调用原单段定理及带筛选的安全定理。 |
| Lean 内核重放 | 本地针对下列四个新增模块重放，全部通过。检查点的 GitHub Actions 对应审查报告提交，未包含本次整改。 |
| 文档与路线 | 定理双向链接、反例注册和依赖关系检查通过。21 项检查器回归测试通过。 |

```sh
lake --no-cache env leanchecker --verbose ILeanSafeAutonomyCBF.EventDriven.RestartProgram
lake --no-cache env leanchecker --verbose Tests.Counterexamples.RestartConflict
lake --no-cache env leanchecker --verbose Tests.RestartProgram
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.Restart
```

### 本地复验入口

- 主库新增 `EventDriven.RestartProgram`，登记 EVT-193 至 EVT-202。P1-01 验收时累计 238 个专题模块、1369 条公开定理与引理，其中第 7 章 213 条。反例独立编号至 152。
- 依次执行 `lake --no-cache build`、`lake --no-cache build Checks`、`lake --no-cache test` 检查主库、证据与回归测试。
- 在项目根目录执行 `lake -d integration/Downstream --keep-toolchain --no-cache build`，核对下游调用。请使用开发版路径依赖，`v0.6.0` 标签尚不含第 7 章。
- 执行 `lean --run scripts/Roadmap.lean --check` 核对形式化路线。全书进度仍为 **12 / 15**。

<a id="p1-02"></a>

## P1-02 · 高阶约束与实际递推的一致性

**问题。** 审查报告第 7 页指出，[EVT-092](TheoremIndex.md#evt-092)只检验输入盒与鲁棒行的联合可行性，[EVT-098](TheoremIndex.md#evt-098)还要求在实际保持段上逐点满足 `Consistent`。在优化之前，怎样给出随所选指令一起生效的递推证明？

**结论。** 固定低层时，可在不预设低层非负的监测盒上验证递推。低层依赖指令时，应对每个候选指令核验对应的递推，并证明共同界覆盖各自的搜索域。两条路线都需要另外核验实际保持解与触发条件。

| 验收步骤 | 可复核证据 |
| --- | --- |
| 1. 复核式 (7.21)–(7.30) | [反例 148](Assumptions.md#mixed-evaluation-148)在实际解上说明混合输入项可能非零。[原单段定理](../ILeanSafeAutonomyCBF/EventDriven/HighSafety.lean#L106)需要从零层到末层之前的所有递推等式。 |
| 2. 核对搜索域变化 | [反例 153](Assumptions.md#moving-search-153)在独立误差盒中找到同一个候选点，补回混合项后，该点属于安全搜索域当且仅当 $u\ge-1/2$。 |
| 3. 定义统一条件 | [`HighData.monitorBox` 与 `HighData.UniformOn`](../ILeanSafeAutonomyCBF/EventDriven/HighUniform.lean)在环境域及各阶监测闭界内，对候选集中的每个物理指令核验一致性。此处不以未来安全为前提。 |
| 4. 核验低层消项 | 对满足零层恒等式和可微性条件的漂移递推，统一一致性等价于逐层满足 $DH_i(z)[V_u(z,u)+Jd]=0$，其中 $i+1<m$。在最高阶误差可独立置零的盒上，还等价于[两项分别为零](Chapter7Coverage.md#high-uniform)。 |
| 5. 覆盖依赖输入的搜索域 | [`HighFamily`](../ILeanSafeAutonomyCBF/EventDriven/HighFamily.lean)为候选指令对应的递推族统一取界。覆盖所有搜索域的共同集合允许包含额外点，所得鲁棒行可能更保守。 |
| 6. 从候选域到保持段 | `HighExact.safe_of_feasible` 从原可行对提取实际指令。结合[统一条件](LibraryUsage.md#high-uniform)、起点严格入盒、共同解、误差正则性、模型驻域和首次触界等条件，得到整个闭段的递推一致性。再核对各层初值、最高阶系数和比较函数条件，接入定理 7.2。 |
| 7. 独立下游正例 | [分项极值](../integration/Downstream/IntegralDemo/BiasedHighExtrema.lean)与[实际保持段](../integration/Downstream/IntegralDemo/BiasedHigh.lean)分别验证非零加速度误差下的鲁棒行与首次触界为止的闭段安全性。 |
| 8. 入库与回归 | [EVT-203 至 EVT-218](TheoremIndex.md#high-uniform)登记 16 条主库结论。对照[接口测试](../Tests/HighUniform.lean)、[反例](../Tests/Counterexamples/MovingSearch.lean)和下游项目复验。 |

**怎样减少输入检查量？** 在纯漂移递推下，如果每个候选指令都可由有限个输入方向线性组合得到，则可对各个方向[逐列核验消项](../ILeanSafeAutonomyCBF/EventDriven/HighUniform.lean#L107)，再单独核验最高阶误差项。输入方向可以线性相关。对一条实际轨迹，两个非零项也可能恰好相消，不能由全盒上的判据反推逐项消去是沿轨迹一致性的必要条件。

### 同一候选点为何随输入进入或离开搜索域

沿用反例 148 的 $b(z)=z_1+z_2^2$。令 $y=(-1/4,1/4)$、$e=(0,1/4)$、$\dot e=\ddot e=0$。此时 $H_0=b(y+e)=0$。仅用漂移得到 $H_1=1/4$。完整计算需补入 $2e_2u$，给出

$$
H_1(u)=\frac14+\frac u2,\qquad H_1(1)=\frac34,\qquad H_1(-1)=-\frac14.
$$

原输入域允许这两个指令，因此单一固定集合无法同时精确表示二者的安全搜索域。该候选点取 $\dot e_2=0$，而[共同执行时的误差速率](../Tests/Counterexamples/MovingSearch.lean#L116)要求 $\dot e_2=(u+1/2)-u=1/2$。这一矛盾排除了它作为实际执行数据的可能。反例针对独立搜索盒中的成员关系，定理 7.2 的单段条件版仍然成立。

### 非零模型误差下的独立下游复用

真实加速度为 $u+1/8$，模型加速度为 $u$。两侧从位置 3、速度 0 出发，在 $[0,1]$ 共同执行 $u=0$。位置与速度误差分别为 $t^2/16$ 和 $t/8$。各监测半径取 $1/4$，仅将位置误差的一阶导数半径设为 $1/8$，因此首次触界发生在 $t=1$。

以位置为输出，各级增益取恒等函数。漂移、比较、余项和最高阶误差贡献的下界依次为 $0,17/8,-3/8,-1/4$。零输入下鲁棒行等于 $3/2$。下游项目调用 [EVT-098](TheoremIndex.md#evt-098)，证明包含首次触界时刻的整个闭段上，真实位置、受约束的各层及末级残差均非负。

**从求解到执行。** 为检验可行对接口，本例另取输入盒 $[-1,1]$、目标 $(3,0)$、CLF 系数和松弛罚权均为 1。原问题和将比较下界放宽到 $11/8$ 后的公共界问题都以 $(u,\delta)=(0,0)$ 取优。[精确路线](../integration/Downstream/IntegralDemo/BiasedHigh.lean#L245)和[公共界路线](../integration/Downstream/IntegralDemo/BiasedHigh.lean#L304)对同一对实际轨迹给出安全证明。实际物理末行为 $3+t^2/16+t/4+1/8$。

**适用边界。** [反例 153 的修正层族](../Tests/HighUniform.lean#L130)满足共同界存在条件。另一个[双积分器回归](../Tests/HighOuterBox.lean#L211)中，去掉安全交集后，即使采用全盒最紧的分项界也会失去全部可行输入。全盒上的一致性证明与全盒上的鲁棒取界可以分开选用。验收针对一个保持段，未推出后续决策点仍有解。

### P1-02 本地验收记录

| 范围 | 实测结果 |
| --- | --- |
| 主库、示例、测试 | 全部构建通过。公理检查覆盖 743 个模块、18,581 个声明，含自动生成项。 |
| 公开接口 | 1,385 条公开定理与引理全部通过索引、总入口与编号历史检查。 |
| 独立下游 | 73 个模块构建通过。对非零误差正例，原条件版、精确可行对及公共界可行对三条证明路径均通过。 |
| 内核重放 | 逐项重放本批新增的 2 个主库模块、3 个测试模块和 2 个独立下游模块，全部通过。 |
| 工程检查 | 形式化路线、文档链接、反例登记、架构依赖和检查器的 21 项回归测试均通过。 |
| 基线与范围 | 基于 `5dd4287`，保留 P1-01。本批仅在本地验收，未同步 GitHub。版本保持 `0.6.0`。 |

### P1-02 本地复验

从项目根目录运行以下命令，另按[全库验证步骤](../README.md#本地验证)核查公理依赖、公开声明与编号历史。

```sh
lake --no-cache build Tests.Counterexamples.MovingSearch Tests.HighUniform Tests.HighOuterBox
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.BiasedHigh
lake --no-cache env leanchecker --verbose ILeanSafeAutonomyCBF.EventDriven.HighUniform
lake --no-cache env leanchecker --verbose ILeanSafeAutonomyCBF.EventDriven.HighFamily
lake --no-cache env leanchecker --verbose Tests.Counterexamples.MovingSearch
lake --no-cache env leanchecker --verbose Tests.HighUniform
lake --no-cache env leanchecker --verbose Tests.HighOuterBox
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.BiasedHighExtrema
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.BiasedHigh
```

P1-02 验收时开发版共 240 个专题模块、1,385 条公开定理与引理，其中第 7 章 229 条。编号反例累计 153 个，独立下游包含 73 个模块。

<a id="p1-03"></a>

## P1-03 · 排除 Zeno 与保证全时执行

**结论。** 每次重启都能维持一小段安全，不足以推出任意未来时刻都有解。审查报告第 8、21 页的两个候选反例均已通过 Lean 验证，分别登记为 [154](Assumptions.md#optimal-zeno-154) 和 [155](Assumptions.md#fixed-escape-155)。两条事件序列均在 1 处聚积，前者的真实状态有界，后者的内部状态逃逸。详见[逐式核查](Chapter7Coverage.md#full-execution)。

| 验收步骤 | 可复核证据 |
| --- | --- |
| 1. 明确执行语义 | 保持 `5dd4287` 的原有接口和 P1-01、P1-02 本地成果。按式 (7.18)–(7.20) 区分分量首次触界、旧指令下的段末创新、累计校正及新指令下的严格起步。 |
| 2. 核验有界系统的重置 | [四周期参数](../Tests/Counterexamples/OptimalZenoModel.lean#L65)和[创新求和](../Tests/Counterexamples/OptimalZenoHold.lean#L107)实现每次状态同步与漂移更新。增益允许段间更新。 |
| 3. 验证反例 154 | [完整 QP](../Tests/Counterexamples/OptimalZenoQP.lean#L158)的唯一最优输入为 1。[汇总定理](../Tests/Counterexamples/OptimalZeno.lean#L98)验证真实首次触界、状态有界和逐段安全，并证明裕量 $h_n=2^{-n-1}$ 趋于零。 |
| 4. 验证反例 155 | 固定精确模型，统一重启裕量 $1/8$。[汇总定理](../Tests/Counterexamples/FixedEscape.lean#L197)验证唯一最优、逐段高阶安全及不可连续延拓。对 $b\ge0$，存在允许输入和相应的 $[0,b]$ 经典解[当且仅当 $b<1$](../Tests/Counterexamples/FixedEscapePath.lean#L178)。 |
| 5. 证明排除 Zeno 的条件 | [时钟发散的等价判据](TheoremIndex.md#evt-219)允许正间隔下界依赖有限时域。统一裕量和增长界、逐段下界之和发散分别给出充分条件。[调和时钟](../Tests/FullExecution.lean#L38)具有局部间隔但无全局正下界。 |
| 6. 从时钟到解 | [全时执行](../ILeanSafeAutonomyCBF/EventDriven/Execution.lean)包含真实分段动力学、端点相接、发散时钟及输出安全。[事件安全接口](../ILeanSafeAutonomyCBF/EventDriven/FullSafety.lean)从局部后继构造一阶执行，并拼接给定的一阶或高阶分段证书。 |
| 7. 验证独立下游 | [一阶实例](../integration/Downstream/IntegralDemo/FullExecution.lean#L302)从任意非负同步初值递归得到唯一最优指令和全时解。[二阶实例](../integration/Downstream/IntegralDemo/FullExecutionHigh.lean#L72)复用双积分器，分别验证常数界和趋零的调和下界。 |
| 8. 回归与登记 | [EVT-219 至 EVT-236](TheoremIndex.md#full-execution)已计入第 7 章，更新[形式化路线](BookMap.md#step-11)、[入库标准](TheoremAdmission.md)、[架构](Architecture.md)与[使用说明](LibraryUsage.md#full-execution)。 |

**适用范围。** 反例 154 不要求固定增益，反例 155 只有局部 Lipschitz 正则性。`exists_low_full_of_step` 从可继续的局部规则得到一条存在性结论。高阶接口明确要求每段解和层间传递。一般冻结问题的最优性无法替代这些条件。若事件有限次后停止，须另证永久保持段上的解与不再触发。

### P1-03 本地验收记录

| 范围 | 实测结果 |
| --- | --- |
| 主库、示例、测试 | 主库及 `Checks` 构建通过。`lake test` 公理审计覆盖 753 个模块、18,981 个声明，含自动生成项。 |
| 公开接口 | 1,403 条公开定理和引理通过索引、总入口与编号历史检查。第 7 章共 247 条，本次新增 18 条。 |
| 下游与内核重放 | 本地路径依赖下 75 个独立下游模块构建通过。本次新增的 2 个主库、8 个测试和 2 个独立下游模块逐个通过 `leanchecker`。 |
| 关键结论 | 单独读取两条汇总定理、经典解时域充要条件、主要构造与正例的公理依赖，均只用 `propext`、`Classical.choice` 和 `Quot.sound`。 |
| 工程检查 | 路线 12 / 15，反例独立登记至 155。文档链接、反例回链、声明位置、架构及 21 项故障回归全部通过。 |
| 范围 | 保留 P1-01、P1-02 原有的 11 份独立 Lean 源文件，总入口只追加导入。项目版本仍为 `0.6.0`，本次仅本地验收。 |

### P1-03 本地复验

按[全库验证步骤](../README.md#本地验证)检查主库、`Checks`、公理依赖、编号及下游，再从项目根目录复验本项。以下命令构建两个反例、时钟测试和两个独立示例。

```sh
lake --no-cache build Tests.Counterexamples.OptimalZeno Tests.Counterexamples.FixedEscape Tests.FullExecution
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.FullExecution IntegralDemo.FullExecutionHigh
lean --run scripts/Roadmap.lean --check
```

内核重放使用 `lake --no-cache env leanchecker --verbose <模块>` 逐一检查以下新增模块，下游命令见[使用说明](LibraryUsage.md#full-execution)。

| 位置 | 模块 |
| --- | --- |
| `ILeanSafeAutonomyCBF.EventDriven` | `Execution`、`FullSafety` |
| `Tests.Counterexamples` | `OptimalZenoModel`、`OptimalZenoQP`、`OptimalZenoHold`、`OptimalZeno`、`FixedEscapeModel`、`FixedEscapePath`、`FixedEscape` |
| `Tests` | `FullExecution` |
| 独立下游 `IntegralDemo` | `FullExecution`、`FullExecutionHigh` |

<a id="p1-04"></a>

## P1-04 · ACC 最优换力后的重启与递归可行性

**结论。** 原制动预算可以保证当前车距问题可行，无法保证下一次最优力满足实际重启条件。解决办法是在求解前限制换力幅度，为实际二阶误差留出正裕量，并按窗口内可用的制动力重新计算下一点的预算。保持段须针对同一个力证明真实解与五个通道的变化界。详见[式 (7.36)–(7.37) 核查](Chapter7Coverage.md#gap-margin)。

| 验收步骤 | 可复核证据 |
| --- | --- |
| 1. 复查原执行条件 | [EVT-191](TheoremIndex.md#evt-191) 给出冻结可行性的充分条件。[EVT-192](TheoremIndex.md#evt-192) 另需最优力对应的实际解和 `Guard`。 |
| 2. 实现报告第 9 页参数 | [反例 156](Assumptions.md#force-jump-156)给出两种阻力、幅值扰动及同步重置。[首段真实解](../Tests/Counterexamples/ForceJumpPath.lean#L63)在 2 秒首次触界，旧力下的两次创新均为零。 |
| 3. 验证原优化 | 由[最坏速度与力上限](../Tests/Counterexamples/ForceJumpQP.lean#L47)得到两次硬约束区间，唯一最优对分别为 $(3,5)$ 和 $(5,1)$。两个决策点都有制动预算。 |
| 4. 验证越界 | [汇总证明](../Tests/Counterexamples/ForceJump.lean#L143)给出换力后二阶误差幅值 $1/10>1/20$，因此无法满足[两段执行条件](../Tests/Counterexamples/ForceJump.lean#L127)。[局部解](../Tests/Counterexamples/ForceJumpFlow.lean#L125)还可在一段正时长内持续越界。未推出碰撞。 |
| 5. 检查开约束取优 | 严格重启等价于 $2<u<4$。代价[下确界为 10 且无最优解](../Tests/Counterexamples/ForceJumpOpt.lean#L93)。将开区间直接闭合会取到阈值上的力 4。 |
| 6. 验证闭裕量 | [一般窗口判据](../ILeanSafeAutonomyCBF/EventDriven/GapMargin.lean)保留原代价与松弛。取预留量 $1/40$，使用当前增益和全范围失配上界分别得到半径 $1/2$ 与 $1/4$，对应最优力 $7/2$ 与 $13/4$。反例中两者均有局部安全保持段。 |
| 7. 从单段到多段 | [修正预算、段内增长与归纳](../ILeanSafeAutonomyCBF/EventDriven/GapContinuation.lean)给出有限步充分条件。[独立下游](LibraryUsage.md#gap-margin)采用常阻力与周期采样，执行 600 段，最后一段换力，终点重新校正并验证第 601 个决策点可行。 |
| 8. 加入理论库 | [EVT-237 至 EVT-253](TheoremIndex.md#gap-margin)登记 17 条公开结论。更新[路线](BookMap.md#step-11)、[架构](Architecture.md)、[定理入库标准](TheoremAdmission.md)和独立下游说明。 |

**限制。** [原制动预算可能高估窗口内的制动能力](../Tests/GapMargin.lean#L24)，而修正预算只给充分条件，[精确可行时它也可能不成立](../Tests/Counterexamples/ForceJumpOpt.lean#L153)。反例 156 的局部解没有给出统一采样周期。独立下游的 30 秒结果使用另一组明确指定的参数，未证明一般场景中的无限时域安全。

<a id="p1-joint"></a>

## 第 7 章四项 P1 联合验收

整改基线为 `5dd4287`，版本保持 `0.6.0`。P1-04 开始前已有 36 个变更文件。复核时，前三项 23 个独立 Lean 文件的定义与证明全部保留，仅清理 `RestartConflict.lean` 文件末尾的一个空行。总入口只新增两个导入，原有定理编号和类型记录完整保留。

| 项目 | 新增公开结论 | 编号反例 | 新增主库 / 测试 / 下游模块 |
| --- | ---: | --- | ---: |
| [P1-01](#p1-01) | 10 | 152 | 1 / 2 / 1 |
| [P1-02](#p1-02) | 16 | 153 | 2 / 3 / 2 |
| [P1-03](#p1-03) | 18 | 154、155 | 2 / 8 / 2 |
| [P1-04](#p1-04) | 17 | 156 | 2 / 6 / 3 |
| 合计 | **61** | **5 项** | **7 / 19 / 8** |

- 主库、示例和测试均通过 Lean 4 验证。公理审计覆盖 761 个模块、19,350 个声明，含自动生成项。总入口、索引及编号历史共同核对 1,420 条公开定理与引理，其中第 7 章 264 条。
- 78 个独立下游模块全部构建通过。P1-04 新增的两个主库、六个测试与三个下游模块逐个通过 `leanchecker`。
- [本地验证流程](../README.md#本地验证)同步检查形式化路线、章节归属、证据回链与模块依赖。本批新增模块可单独复验。

```sh
lake --no-cache build Tests.Counterexamples.ForceJump Tests.GapMargin
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.GapMargin
lake --no-cache test
lean --run scripts/Roadmap.lean --check
python -B scripts/check_evidence.py
python -B scripts/test_evidence.py -v
```

主库与测试可用 `lake --no-cache env leanchecker --verbose <模块>` 逐个重放。主库模块是 `ILeanSafeAutonomyCBF.EventDriven.GapMargin`、`ILeanSafeAutonomyCBF.EventDriven.GapContinuation`。测试为 `Tests.GapMargin` 以及 `Tests.Counterexamples` 下的 `ForceJumpQP`、`ForceJumpOpt`、`ForceJumpPath`、`ForceJumpFlow` 与 `ForceJump`。下游命令见[使用说明](LibraryUsage.md#gap-margin)。

<a id="p2-01"></a>

## P2-01 · 受限输入下的边界可行性迁移

**本地验收。** 基线 `ae8081a`。审查报告第 10 页指出，输出同阶和受限边界控制能力须分别验证。[反例 157](Assumptions.md#restricted-cubic-157)证实这一限制。原有同阶定理的类型、证明和编号全部保留。[补充判据](Chapter7Coverage.md#boundary-transfer)按项目推论登记。

| 步骤 | 验收证据 |
| --- | --- |
| 1. 复核假设 7.1 与式 (7.1) | [坐标表](Chapter7Coverage.md#coordinates)、[MDL-009](TheoremIndex.md#mdl-009) 与 [MDL-010](TheoremIndex.md#mdl-010) 按环境空间讨论阶。式 (7.1) 的[共同执行](Chapter7Coverage.md#joint)要求同一条允许指令。 |
| 2. 定义受限对象 | [主库](../ILeanSafeAutonomyCBF/Dynamics/BoundaryTransfer.lean)分别定义 `velocitySet`、`rateSet` 和 `boundaryInputs`，并[核对第 2 章的仿射边界输入集](../Tests/BoundaryTransfer.lean#L126)。 |
| 3. 验证并登记反例 | [汇总证明](../Tests/Counterexamples/RestrictedCubic.lean#L109)给出同阶证书与两个实际最大速率。模型最大值 $1/4$，真实最大值 $-1/8$。 |
| 4. 允许重选输入 | [受限速度像包含](TheoremIndex.md#mdl-014)给出真实见证。[反向输入](../Tests/BoundaryTransfer.lean#L40)说明两像相等仍可能没有共同指令。 |
| 5. 只比较输出方向 | [速率支配](TheoremIndex.md#mdl-013)允许两侧评价点不同。[不可达端点](../Tests/BoundaryTransfer.lean#L63)和[紧集正例](../Tests/BoundaryTransfer.lean#L84)检验上确界与最大值的区别。 |
| 6. 检验原指令 | 证明[指令包含的充要条件](TheoremIndex.md#mdl-019)、[逐指令速率比较](TheoremIndex.md#mdl-020)、[误差裕量](TheoremIndex.md#mdl-021)及[共同执行下的导数迁移](TheoremIndex.md#mdl-022)。[等号测试](../Tests/BoundaryTransfer.lean#L109)验证预留 $1/8$ 刚好满足真实约束。 |
| 7. 独立下游与回归 | [保守模型](LibraryUsage.md#boundary-transfer)证明输入集真包含，显式给出两条解，最小模型指令使真实输出为 $t/4$。主库、示例、测试与独立下游全部构建通过。 |
| 8. 证据维护 | [MDL-012 至 MDL-022](TheoremIndex.md#boundary-transfer)共 11 条。更新[路线](BookMap.md#step-11)、[架构](Architecture.md#model-matching)、[入库标准](TheoremAdmission.md#chapter-membership)、章节清单和编号历史。 |

本地公理审计覆盖 764 个模块、19,417 个声明（含自动生成项），总入口与索引核对 1,431 条公开定理和引理，其中第 7 章 275 条。新增 11 条公开结论和反例 157 的公理依赖仅含 `propext`、`Classical.choice` 与 `Quot.sound`。

Lean 内核重放通过。按源文件逐一比对重放清单，主库含总入口 246 个模块、示例 142 个、测试 376 个，独立下游 79 个，共 843 个模块，无遗漏或重复。[调用示例](LibraryUsage.md#boundary-transfer)中的 Lean 片段也已单独编译。

见[本节复验命令](Chapter7Coverage.md#verification)及[独立下游重放](LibraryUsage.md#boundary-transfer)。一般迁移结论限于指定状态或给定解的当前导数。由此推断整个保持段安全还需要段内证据。

<a id="p2-02"></a>

## P2-02 · 式 (7.8) 的可微性与事件代价

**本地验收。** 以 `ae8081a` 为基线，保留 P2-01 的本地成果。本项对应只读审查报告第 10 页。原有 `Program.point` 和 `FeasibleOn` 继续提供代数接口。[新模块](../ILeanSafeAutonomyCBF/EventDriven/ModelCLF.lean)给出把模型代数约束解释为微分不等式的两种充分条件。结论限于给定模型解，不自动推出真实系统收敛。

| 步骤 | 验收证据 |
| --- | --- |
| 1. 复核式 (7.8) | [逐式核查](Chapter7Coverage.md#model-clf)区分事件起点与闭保持段、状态空间与物理输入空间。[原测试](../Tests/EventObjective.lean#L54)保留原有声明并改为直接复用主库。 |
| 2. 构造共同解 | 在乘积最大范数下，指令 $1$ 满足输入盒和硬约束。[真实轨迹和模型轨迹](../Tests/Counterexamples/MaxNormCLF.lean#L67)均为 $(1+t,1-t)$，消除了模型误差的影响。 |
| 3. 验证不可微 | 直线延拓的平方误差在零点左右导数不同，由链式法则反推[状态函数不可微](../Tests/Counterexamples/MaxNormCLF.lean#L112)，故 `fderiv` 按约定返回零。 |
| 4. 登记反例 | [反例 158](Assumptions.md#max-norm-158)在起点的代数门槛为 $1$，右导数为 $2$，微分门槛为 $3$。[汇总证明](../Tests/Counterexamples/MaxNormCLF.lean#L171)还给出使整段代数约束成立、起点微分约束失败的跳变松弛。 |
| 5. 方案 B | [沿解链式法则](TheoremIndex.md#evt-255)只需候选函数在当前模型状态可微。[起点](TheoremIndex.md#evt-259)和[闭段](TheoremIndex.md#evt-260)判据分别核对起点和沿途可微性。 |
| 6. 方案 A 与 QP 范围 | [实内积状态空间](TheoremIndex.md#evt-254)保证固定目标平方误差全局连续可微，覆盖到达目标的时刻。[原代价](TheoremIndex.md#evt-264)和[提升代价](TheoremIndex.md#evt-265)的二次性单独使用物理输入内积。[最大范数输入测试](../Tests/ModelCLF.lean#L123)排除一般范数下的无条件二次性。 |
| 7. 正例和独立复用 | [方案 B 正例](../Tests/ModelCLF.lean#L112)首尾精确松弛为 $8$ 和 $15$。[方案 A 下游](LibraryUsage.md#model-clf)穿过目标，起点门槛为 $1$，整段最小常松弛为 $5$，并复用第 2 章的[子区间估计](../integration/Downstream/IntegralDemo/ModelCLF.lean#L135)。 |
| 8. 证据维护 | [EVT-254 至 EVT-265](TheoremIndex.md#model-clf)共 12 条，均为项目推论。同步[路线](BookMap.md#step-11)、[架构](Architecture.md)、[入库标准](TheoremAdmission.md#chapter-membership)、章节清单、反例导航与编号历史。 |

主库、示例、测试与独立下游构建通过，[使用指南](LibraryUsage.md#model-clf)的 Lean 片段已单独编译。本地公理审计覆盖 767 个模块、19,518 个声明（含自动生成项）。总入口、定理索引和编号历史核对 1,443 条公开定理与引理，其中第 7 章 287 条。新增 12 条公开结论和反例 158 的公理依赖仅含 `propext`、`Classical.choice` 与 `Quot.sound`。

Lean 内核重放通过。按源文件逐一比对重放清单，主库含总入口 247 个模块、示例 142 个、测试 378 个、独立下游 80 个，共 847 个模块，无遗漏或重复。另在独立下游环境只用主库总入口及 Mathlib 编译方案 B 的通用调用片段和最大范数正例，均通过。P2-01 新增的四个 Lean 源文件与本次开始时的哈希一致。

文档证据检查与 21 组故障测试通过。第 7 章整改完成 6 / 18 项，原书章节路线仍为 7 / 7 项。

复验见[第 7 章验证命令](Chapter7Coverage.md#verification)及[独立下游命令](LibraryUsage.md#model-clf)。P2-01 至 P2-04 联合验收后再同步 GitHub。

<a id="p2-03"></a>

## P2-03 · 冻结代价排序与原始最优性迁移

**本地验收。** 整改基线 `ae8081a`，保留 P2-01 和 P2-02 的本地成果。只读审查报告第 11 页的反序构造已验证。即使两条轨迹都满足原始约束和整段事件约束，模型完全准确，也不能仅凭冻结点最优推出原始最优。区分四种竞争集合，见[逐式核查](Chapter7Coverage.md#objective-transfer)。

| 步骤 | 验收证据 |
| --- | --- |
| 1. 复核目标与可行域 | 式 (2.17)–(2.19) 使用[原始终端罚项和安全条件](../ILeanSafeAutonomyCBF/OptimalControl/Problem.lean#L47)，式 (2.20)、(7.7)–(7.8) 和 (7.17) 使用松弛罚项。原有 [EVT-057](TheoremIndex.md#evt-057) 和 [EVT-058](TheoremIndex.md#evt-058) 均保留。 |
| 2. 固定同一系统与数据 | [原问题](../Tests/Counterexamples/ObjectiveReversal.lean#L37)与[事件程序](../Tests/Counterexamples/ObjectiveReversal.lean#L52)使用同一标量积分器，初态 $0$，目标与时长均为 $1$。[共同解](../Tests/Counterexamples/ObjectiveReversal.lean#L75)为 $x(t)=y(t)=ut$。 |
| 3. 核对全段可行性和事件 | 证明[两组决策全段可行](../Tests/Counterexamples/ObjectiveReversal.lean#L115)、[三个监测量严格在盒内](../Tests/ObjectiveMonitor.lean#L39)及[闭段无事件](../Tests/ObjectiveMonitor.lean#L58)。证明[极值证书](../Tests/ObjectiveMonitor.lean#L76)和[硬行裕量](../Tests/ObjectiveMonitor.lean#L111)。 |
| 4. 唯一性与比较域 | 用[平方差下界](../Tests/Counterexamples/ObjectiveReversal.lean#L149)证明 $(2/5,1/5)$ 是[唯一冻结最优对](../Tests/Counterexamples/ObjectiveReversal.lean#L161)，并[比较全段可行的常值决策](../Tests/ObjectiveTransfer.lean#L25)。 |
| 5. 独立登记反例 | [反例 159](Assumptions.md#objective-159)中，事件积分 $1/5<1/4$，原始代价 $13/25>1/2$。[同指令时变松弛](../Tests/ObjectiveTransfer.lean#L90)还将前者降至 $13/75$，说明允许时变松弛时常值最优对可能失效。 |
| 6. 排序与迁移条件 | 证明[严格反序门槛](TheoremIndex.md#evt-272)、[等罚项差下排序等价](TheoremIndex.md#evt-273)及[原始最优性充要判据](TheoremIndex.md#evt-274)。分别从[冻结点](TheoremIndex.md#evt-275)和[实际保持段](TheoremIndex.md#evt-276)给出覆盖全体原始竞争者的下界证书。 |
| 7. 正例及独立下游 | [等罚项差正例](../Tests/ObjectiveTransfer.lean#L65)和[实际保持段正例](../Tests/ObjectiveTransfer.lean#L136)直接复用主库。[独立下游](LibraryUsage.md#objective-transfer)把衰减系数改为 $5/4$，通过[能量下界](../integration/Downstream/IntegralDemo/ObjectiveTransfer.lean#L146)证明控制 $1/2$ 在包括时变控制的原始问题上全局最优，代价为 $1/2$。 |
| 8. 证据维护 | 新增 [EVT-266 至 EVT-276](TheoremIndex.md#objective-transfer) 共 11 条项目推论。同步[路线](BookMap.md#step-11)、[架构](Architecture.md#modules)、[入库标准](TheoremAdmission.md#chapter-membership)、定理索引、章节清单、编号历史与版本记录。 |

主库、测试、示例和独立下游均构建通过。公理审计覆盖 771 个模块、19,647 个声明（含自动生成项）。总入口、索引与编号历史核对 1,454 条公开定理与引理，其中第 7 章 298 条。

Lean 内核重放通过。按源文件核对，主库含总入口 248 个模块、示例 142 个、测试 381 个、独立下游 81 个，共 852 个模块，无遗漏或重复。新增 11 条公开结论、反例 159、监测和正例的关键声明仅使用 `propext`、`Classical.choice` 和 `Quot.sound`。除总入口新增导入外，P2-01 和 P2-02 已有的 Lean 源文件均与开始时的哈希一致。

[指南中的两个片段](LibraryUsage.md#objective-transfer)单独编译通过。交叉核验确认独立下游与反例的原始 OCP 定义相同，事件程序只更改 CLF 衰减系数，B 的物理控制达到原始全局最小值 $1/2$。文档证据检查与 21 组故障测试通过。整改累计 7 / 18 项，其中 P2 完成 3 / 11 项。

复验见[本节验证命令](Chapter7Coverage.md#verify-robust721)和[独立下游调用](LibraryUsage.md#objective-transfer)。本批仍按 P2-01 至 P2-04 联合验收后统一同步，项目版本保持 `0.6.0`。

<a id="p2-04"></a>

## P2-04 · 漂移的历史累加与事件重启

**本地验收。** 以 `ae8081a` 为基线，保留 P2-01 至 P2-03。式 (7.20) 若在上次已经更新的漂移上反复加入全部历史速差，即使测量准确且最优指令保持不变，也可能在第二次重置时失去严格重启裕量。[反例 160](Assumptions.md#drift-160)针对这一读法。若每次从固定基准重构，结论不同。

| 步骤 | 验收证据 |
| --- | --- |
| 1. 核对原式与更新次序 | [式 (7.18)–(7.20) 与算法 1](Chapter7Coverage.md#drift-history)中，取重置前的速差作为本次观测，区分旧漂移、初始基准和第零项。沿用原有 `IsModelReset`。 |
| 2. 形式化三种规则 | [重复累加、基准重构和单次增量](../ILeanSafeAutonomyCBF/EventDriven/DriftHistory.lean#L31)。证明[两种修正逐项相同](TheoremIndex.md#evt-278)、[重复计入的精确差值](TheoremIndex.md#evt-280)以及[单次](TheoremIndex.md#evt-281)和[所有步](TheoremIndex.md#evt-282)相等的充要条件。 |
| 3. 对齐系统与监测 | [真实系统和模型](../Tests/DriftPlant.lean#L31)在同一物理指令下生成[共同解](../Tests/DriftPlant.lean#L119)。证明[速差是实际误差的导数](../Tests/DriftPlant.lean#L134)。 |
| 4. 验证求解与首次事件 | [唯一最优对](../Tests/DriftOptimum.lean#L103)给出物理指令 $1$。[旧模型的首次接触](../Tests/DriftClock.lean#L102)和[实际样本](../Tests/Counterexamples/DriftReplay.lean#L39)分别从轨迹求出。 |
| 5. 独立登记反例 | [反例 160 的联合结论](../Tests/Counterexamples/DriftReplay.lean#L130)给出重置后第一坐标速差 $0,-1,-2$。$t=2$ 时仍在闭盒内，但已不严格。此处若继续搜索正延迟首次等号，在 $t=4$ 重置后才超出闭盒。实际安全函数始终非负。 |
| 6. 两种修正 | [重置判据](TheoremIndex.md#evt-286)区分历史项和换指令失配。[修正执行](../Tests/DriftCorrection.lean#L87)按每段的实际首次接触取样，证明两种修正均得到零速差和严格重启。前十次间隔为 $1$，第十一次[由位移先触发](../Tests/DriftCorrection.lean#L116)，间隔为 $10/11$。 |
| 7. 独立下游 | [变指令正反例与指南片段](LibraryUsage.md#drift-history)仅使用公开入口。实际样本为 $+1,-1$，切换后两种修正的速差均为 $-1/2$，重复累加则为 $-3/2$，超出半径 $5/4$。 |
| 8. 同步证据与验收 | 新增 [EVT-277 至 EVT-289](TheoremIndex.md#drift-history)，同步章节归属、类型历史、反例导航、[逐式核查](Chapter7Coverage.md#drift-history)及[路线](BookMap.md#step-11)。见[本批联合验收](#p2-first)。 |

<a id="p2-first"></a>

## P2-01 至 P2-04 联合验收

基线 [`ae8081a`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/ae8081a28f586c768ff773f38b611ffbcd4ed993)。四项新增 4 个公开专题模块、47 条公开结论、4 个独立编号反例和 4 个独立下游模块。接入 P2-04 前后，前三项的 14 份 Lean 实现、测试和下游文件逐一比对 SHA-256，内容相同。总入口只追加新模块导入，定理历史和章节归属保留原有记录。

| 整改项 | 公开结论 | 反例 | 独立下游 |
| --- | --- | --- | --- |
| [P2-01](#p2-01) | [MDL-012 至 MDL-022](TheoremIndex.md#boundary-transfer) · 11 条 | [157](Assumptions.md#restricted-cubic-157) | [受限边界控制](LibraryUsage.md#boundary-transfer) |
| [P2-02](#p2-02) | [EVT-254 至 EVT-265](TheoremIndex.md#model-clf) · 12 条 | [158](Assumptions.md#max-norm-158) | [模型 CLF](LibraryUsage.md#model-clf) |
| [P2-03](#p2-03) | [EVT-266 至 EVT-276](TheoremIndex.md#objective-transfer) · 11 条 | [159](Assumptions.md#objective-159) | [代价与最优性](LibraryUsage.md#objective-transfer) |
| [P2-04](#p2-04) | [EVT-277 至 EVT-289](TheoremIndex.md#drift-history) · 13 条 | [160](Assumptions.md#drift-160) | [漂移更新与重启](LibraryUsage.md#drift-history) |

**验证范围。** 主库、`Checks` 和独立下游均通过构建。以 `ae8081a` 为历史基线执行 `lake test`，公理审计覆盖 777 个模块、19,902 条声明（含自动生成），定理索引、公开入口与历史检查均覆盖 1,467 条公开定理和引理，其中第 7 章 311 条。另检查新增 13 条公开结论及反例、最优性、阈值与修正执行等 5 个测试结论的公理依赖，均在 `propext`、`Classical.choice`、`Quot.sound` 范围内。

**复验。** [全库与独立下游](LibraryUsage.md#downstream-examples)的内核重放共 859 个不同模块，含总入口及主库 249 个、示例 142 个、测试 386 个、下游 82 个。按文件清单逐项核对重放结果。路线、文档证据和 21 组故障测试通过。整改累计 8 / 18 项，P2 完成 4 / 11 项。项目版本保持 `0.6.0`。

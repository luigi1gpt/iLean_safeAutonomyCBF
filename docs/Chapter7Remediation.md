# 第 7 章只读审查整改台账

[只读审查报告](第7章_未知动力学与事件触发控制理论库只读审查报告_67cc49b.pdf) · [路线 11](BookMap.md#step-11) · [逐式核查](Chapter7Coverage.md) · [P1-01 验收](#p1-01) · [P1-02 验收](#p1-02) · [P1-03 验收](#p1-03) · [P1-04 验收](#p1-04) · [P1 联合验收](#p1-joint) · [P2-01 验收](#p2-01) · [P2-02 验收](#p2-02) · [P2-03 验收](#p2-03) · [P2-04 验收](#p2-04) · [P2-01 至 P2-04 联合验收](#p2-first) · [P2-05 验收](#p2-05) · [P2-06 验收](#p2-06) · [P2-07 验收](#p2-07) · [P2-08 验收](#p2-08) · [P2-09 验收](#p2-09) · [P2-05 至 P2-09 联合验收](#p2-second) · [P2-10 验收](#p2-10) · [P2-11 验收](#p2-11) · [第四批联合验收](#p2-final) · [P3-01 验收](#p3-01) · [P3-02 验收](#p3-02) · [P3-03 验收](#p3-03) · [P3 联合验收](#p3-joint) · [最终复审报告](第7章_最终复审与版本发布条件核查_8838bfb.pdf) · [复审修订](#final-review) · [v0.7.0 发布验证](Release.md#v0-7-0)

<a id="checkpoint"></a>

## 审查检查点

报告审查 [`67cc49b`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/67cc49b2e108075529c827ea8221810eed44af2b)。[PR #76](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/76) 仅新增报告，合入主分支 [`5dd4287`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/5dd428768dcd14cb20d9eb6e067c9b5e578a2045)。[工作分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52217059004)、[合并请求](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52217098936)和[主分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52220553085)的 `build` 与 `release-check-tests` 均通过。以下整改从该检查点开始，单独验收。

| 等级 | 报告所列问题 | 已验收 | 待处理 |
| --- | ---: | ---: | ---: |
| P0 | 0 | 0 | 0 |
| P1 | 4 | [4](#p1-joint) | 0 |
| P2 | 11 | [11](#p2-11) | 0 |
| P3 | 3 | [3](#p3-joint) | 0 |
| **合计** | **18** | **18** | **0** |

整改进度 **18 / 18** 与本章路线 **7 / 7** 分开统计。四项 P1 已随 [PR #77](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/77) 合入 [`ae8081a`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/ae8081a28f586c768ff773f38b611ffbcd4ed993)，[主分支验证](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52302473225)通过。[P2-01 至 P2-04](#p2-first) 已合入 `b3a1f11`。[P2-05 至 P2-09](#p2-second) 已随 [PR #79](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/79) 合入 [`8fda2e9`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/8fda2e976e816a44f45287741997fee2ff3f1f5b)。[P2-10 与 P2-11](#p2-final) 已随 [PR #80](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/80) 合入 [`ce0f30f`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/ce0f30f6ceec09ab7ad1f458036f8e962e1ddba0)，[主分支验证](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52549415861)通过。[三项 P3](#p3-joint) 已随 [PR #81](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/81) 合入 [`8838bfb`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/8838bfba1dafa26734e6f10ae37f4708d8a72ab6)，[主分支 CI #258](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52579312963) 通过。复审基线的项目版本为 `0.6.0`。下文各批次的版本、进度和同步状态均按当时的验收记录保留。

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
- 在项目根目录执行 `lake -d integration/Downstream --keep-toolchain --no-cache build`，核对下游调用。仓库内使用路径依赖，独立项目可[按 `v0.7.0` 标签复验](LibraryUsage.md#chapter7-snapshot)。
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
| 5. 独立登记反例 | [反例 160 联合结论](../Tests/Counterexamples/DriftReplay.lean#L130)给出重置后第一坐标速差 $0,-1,-2$。$t=2$ 时仍在闭盒内，但已不严格。此处若继续搜索正延迟首次等号，在 $t=4$ 重置后才超出闭盒。实际安全函数始终非负。 |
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

**第二批检查点。** [PR #78](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/78) 已合入 [`b3a1f11`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/b3a1f11f70f8aaa70931d46ec357c7984e090632)。[分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52349483402)、[合并请求](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52349528493)及[主分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52353558869)的 `build` 和 `release-check-tests` 均已通过。

<a id="p2-05"></a>

## P2-05 · 事件 2 的时间变化界和驻留时间

**本地验收。** 本批基线 `b3a1f11`。第 7 章只读审查报告第 12 页的候选反例已验证。原书第 102 页给出的空间常数之差不能一般地控制速差沿时间的变化。[反例 161](Assumptions.md#rate-161)的实际首次触界时间为 $1/3$ 秒，早于原估计的 $1/2$ 秒。

| 步骤 | 验收证据 |
| --- | --- |
| 1. 复核原式和已有接口 | 区分固定输入下的空间 Lipschitz 常数、时间变化界和段首剩余裕量。复用 [EVT-104](TheoremIndex.md#evt-104) 和 [EVT-105](TheoremIndex.md#evt-105)。见[逐式核查](Chapter7Coverage.md#rate-dwell)。 |
| 2. 系统和轨迹 | 验证[共同解](../Tests/RatePlant.lean#L127)和[误差导数](../Tests/RatePlant.lean#L142)，证明[坐标](../Tests/RatePlant.lean#L147)及[输出](../Tests/RatePlant.lean#L176)的相对阶匹配。 |
| 3. 最小常数 | 对任意固定指令，证明[真实场](../Tests/RateConstants.lean#L42)与[模型场](../Tests/RateConstants.lean#L50)各分量的最小空间常数分别为 $(2,0)$ 和 $(1,0)$，再核验[取极值的次序](../Tests/Counterexamples/RateDifference.lean#L74)。 |
| 4. 触发与求解 | [精确极值证书](../Tests/RateOptimum.lean#L89)、[鲁棒行的联合最小值](../Tests/RateOptimum.lean#L118)、[唯一最优对](../Tests/RateOptimum.lean#L155)和[首次分量触界](../Tests/Counterexamples/RateDifference.lean#L56)对应同一保持段。[其余五项](../Tests/Counterexamples/RateDifference.lean#L35)在闭段上严格满足各自的界。 |
| 5. 独立登记 | [反例 161 联合命题](../Tests/Counterexamples/RateDifference.lean#L96)同时验证原估计与只取第一坐标时的失效。物理安全函数非负，未推断无限次事件聚积。 |
| 6. 修正下界 | [EVT-290 至 EVT-298](TheoremIndex.md#rate-dwell)给出两种时间变化界、非正增长分支、单个坐标和三类事件共同下界。分别验证[保守估计 $1/6$](../Tests/RateBounds.lean#L27)和[精确估计 $1/3$](../Tests/RateBounds.lean#L109)。 |
| 7. 正例与下游 | [零增长坐标](../Tests/RateBounds.lean#L76)不触发。[独立下游与指南示例](LibraryUsage.md#rate-dwell)检验初始速差 $1/2$，扣除初值后的精确驻留时间为 $1/2$ 秒。 |
| 8. 工程验收 | 新增 1 个专题模块、9 条公开结论、5 个测试模块和 1 个独立下游模块。同步[路线](BookMap.md#step-11)、[架构](Architecture.md#modules)、编号历史、章节归属、定理与反例索引。 |

**本地验收范围。** 主库、`Checks` 和独立下游构建通过。公理审计覆盖 783 个模块、20,049 条声明（含自动生成）。索引、公开入口与以 `b3a1f11` 为基线的历史检查均覆盖 1,476 条公开定理与引理，其中第 7 章 320 条。额外检查 9 条新增公开结论、11 个测试结论和 3 个下游结论，依赖仅在 `propext`、`Classical.choice`、`Quot.sound` 范围内。

**复验记录。** 内核重放按源文件清单核对，主库含总入口 250 个、示例 142 个、测试 391 个、独立下游 83 个，共 866 个不同模块。文档证据、路线和 21 组故障测试通过。[复验命令](Chapter7Coverage.md#verification)。本项只记本地验收，项目版本为 `0.6.0`。

<a id="p2-06"></a>

## P2-06 · 提前触发与采样间监测安全

**结论。** 以 `b3a1f11` 为本批基线，保留 P2-05 的时间变化界。原书第 102 页算法 1 未指定容差的单位与方向。若容差允许晚于首次触界处理，则对任意正的统一时间容差都存在失安系统。给定测量误差上界、沿实际轨迹的变化界和响应时限后，可用提前阈值保证定理 7.1 的单保持段安全。

| 步骤 | 验收证据 |
| --- | --- |
| 1. 核对原书和审查意见 | 对照只读审查报告第 12 页、式 (7.18)、算法 1 和备注 7.2。[逐式核查](Chapter7Coverage.md#sample-guard)区分精确触界、读数误差与时间延迟。 |
| 2. 建模采样与延迟 | [标量证书](../ILeanSafeAutonomyCBF/EventDriven/SampleGuard.lean#L53)逐通道记录有效样本、误差、时间变化界及覆盖。验证[差值误差](TheoremIndex.md#evt-310)和[有限前缀至切换点的覆盖](TheoremIndex.md#evt-313)。 |
| 3. 参数化系统 | [真实场](../Tests/DelayedPlant.lean#L46)、相对阶、HOCBF、[共同解](../Tests/DelayedPlant.lean#L114)、[误差导数](../Tests/DelayedPlant.lean#L129)和[原点 QP 唯一最优对](../Tests/DelayedPlant.lean#L274)对应同一旧输入。 |
| 4. 独立登记反例 162 | [首次触界](../Tests/DelayedPlant.lean#L187)为 $1/(2k)$，[真实安全截止时刻](../Tests/DelayedPlant.lean#L200)为 $1/k$。[迟检窗口充要条件](../Tests/Counterexamples/LateDetection.lean#L33)与[汇总定理](../Tests/Counterexamples/LateDetection.lean#L105)见[独立登记](Assumptions.md#late-162)。 |
| 5. 提前阈值与安全 | 对称独立区间下证明[严格阈值的充要性](TheoremIndex.md#evt-311)。按实际执行的指令和闭时间段给出[单段安全充分条件](TheoremIndex.md#evt-309)。 |
| 6. 等号与重启 | [等号测试](../Tests/SampleWindow.lean#L59)、[漏算裕量](../Tests/SampleWindow.lean#L84)、[零增长](../Tests/SampleWindow.lean#L103)和[两种切换结果](../Tests/SampleRestart.lean#L70)区分闭界、严格内点和重置后的新速差。 |
| 7. 正例与下游 | [提前告警](../Tests/EarlyStop.lean#L88)和[切换终点](../Tests/EarlyStop.lean#L107)验证 $1/8$ 秒的完整响应期。[独立下游](LibraryUsage.md#sample-guard)用两个含偏差的样本验证五秒闭段，另核对指南中的两段调用。 |
| 8. 工程验收 | 新增 2 个专题模块、[18 条公开结论](TheoremIndex.md#sample-guard)、5 个测试模块和 1 个独立下游模块。更新总入口、编号历史、章节归属、反例索引、[架构](Architecture.md#modules)和[形式化路线](BookMap.md#step-11)。 |

**本地验收范围。** 主库、`Checks` 与独立下游已构建。公理审计覆盖 790 个模块、20,288 条声明（含自动生成）。索引、公开入口与编号历史检查通过，1,494 条公开结论中第 7 章占 338 条。本次 18 条主库结论、70 条测试结论与 8 条下游结论逐条检查，仅用到 `propext`、`Classical.choice`、`Quot.sound` 范围内的公理。另建独立 Lake 项目，按本地路径引用开发库，复用锁定依赖。仅放入下游算例和使用指南中的代码，两个模块均通过构建和内核重放。

**复验记录。** [内核重放](Chapter7Coverage.md#verification)与源文件清单逐模块一致。主库含总入口 252 个、示例 142 个、测试 396 个、独立下游 84 个，共 874 个不同模块，额外的独立复验不重复计数。文档证据、形式化路线与 21 组故障测试均通过。P2-05 的 7 个专题、测试与下游 Lean 源文件逐字节保留，总入口只追加本项的两条导入。整改累计 10 / 18 项，其中 P2 为 6 / 11 项。按本批计划保留本地成果至 P2-09 完成后统一同步，版本保持 `0.6.0`。

<a id="p2-07"></a>

## P2-07 · 一般递推层的严格改善及规范层的非零条件

**结论。** 以 `b3a1f11` 为第三批整改基线，保留 P2-05、P2-06 的本地成果。沿解递推一致、真实相对阶匹配，仍不能从一般层的非负鲁棒行单独推出安全。保留 EVT-097、EVT-098 的既有假设。对规范漂移递推层，在相应可微性条件下证明最高阶误差系数等于真实输出微分。

| 步骤 | 验收证据 |
| --- | --- |
| 1. 核对原命题 | 对照审查报告第 13 页、原书第 103–105 页式 (7.21)–(7.31) 与定理 7.2，区分[一般界单段版](TheoremIndex.md#evt-097)与[首次触界版](TheoremIndex.md#evt-098)。 |
| 2. 构造实际执行 | [三维系统](../Tests/FlatPlant.lean#L42)、[二阶输入系数下界](../Tests/FlatPlant.lean#L116)、[输出和坐标相对阶](../Tests/FlatPlant.lean#L140)、[共同解与驻域](../Tests/FlatPlant.lean#L174)在同一保持段成立。 |
| 3. 检查非规范层 | [最高阶误差系数为零](../Tests/FlatRow.lean#L51)，[沿解仍满足递推](../Tests/FlatRow.lean#L136)。给出[独立误差盒内的不一致点](../Tests/FlatRow.lean#L119)。 |
| 4. 验证极值和触界 | [精确极值与零命令行](../Tests/FlatRow.lean#L202)和[首次触界](../Tests/FlatPlant.lean#L219)给出反例需要的单段条件。真实状态在监测盒内但已[离开受限搜索域](../Tests/Counterexamples/FlatHighest.lean#L38)。 |
| 5. 独立登记反例 163 | [汇总定理](../Tests/Counterexamples/FlatHighest.lean#L59)验证任意 $0<t<1/4$ 均失安，$t=1/8$ 时输出为 $-1/1536$。见[假设边界](Assumptions.md#flat-163)。 |
| 6. 建立充分条件 | [EVT-317 至 EVT-329](TheoremIndex.md#highest-tower)证明迭代 Lie 括号恒等式、规范递推的对角偏微分、非零条件和真实输出微分下的[单段安全](Chapter7Coverage.md#highest-tower)。[规范层修复](../Tests/FlatCanonical.lean#L40)保持实际层值，独立误差盒的[最优鲁棒行值](../Tests/FlatCanonical.lean#L233)为 $-2$。 |
| 7. 正例与边界 | [一阶与严格行](../Tests/TowerStrict.lean#L35)、[单点域退化](../Tests/TowerCritical.lean#L119)、[三重积分器](../Tests/BracketDegree.lean#L34)和[非零模型误差下游](LibraryUsage.md#highest-tower)覆盖两条严格改善路径及适用限制。 |
| 8. 工程验收 | 新增 3 个专题模块、13 条公开结论、7 个测试模块和 1 个下游模块。更新[架构](Architecture.md#modules)、[形式化路线](BookMap.md#step-11)、入库标准、定理与反例索引、章节归属及编号历史。 |

**本地验收范围。** 主库、`Checks` 和独立下游构建通过。公理审计覆盖 800 个模块、20,639 条声明（含自动生成）。总入口、索引和以 `b3a1f11` 为基线的编号历史检查通过，1,507 条公开结论中第 7 章占 351 条。

**复验记录。** [全量内核重放](Chapter7Coverage.md#verification)与源文件清单逐项一致。主库含总入口 255 个、示例 142 个、测试 403 个、独立下游 85 个，共 885 个不同模块。单独检查本次 13 条公开结论、112 条测试结论和 13 条下游结论，仅涉及 `propext`、`Classical.choice`、`Quot.sound` 三项标准公理。另建本地 Lake 项目，按路径引用当前工作区并复用锁定的依赖，6 个下游模块和指南示例均通过构建及重放，未重复计入总数。

文档证据、形式化路线及 21 组故障测试通过。与本轮起点快照比较，P2-05、P2-06 新增的 15 个 Lean 文件内容保持不变，总入口保留原有导入并新增两条。整改累计 11 / 18 项，其中 P2 完成 7 / 11 项。本轮仅做本地验收，版本保持 `0.6.0`，按计划在 P2-09 完成后统一同步。

<a id="p2-08"></a>

## P2-08 · 第七类事件首次触零后的重启

**结论。** 在 `b3a1f11` 和本地 P2-05 至 P2-07 的基础上，验证了非零起步、首次触零、同步后无最早事件的完整过程。保留全搜索域的双端鲁棒界后，选择性监测和迟滞监测都可以给出可执行的下一段。两种方案得到不同的终点。

| 步骤 | 验收证据 |
| --- | --- |
| 1. 复核规则 | 对照只读报告第 13 页和原书第 106 页。[三值符号](Chapter7Coverage.md#sign723)在非零起步时首次变化等价于首次触零。`ColumnDwell` 另需正裕量才能推出正驻留时间。 |
| 2. 验证物理模型 | [动力学及联合解](../Tests/SignPlant.lean#L56)给出 $\dot q=1+u_1,\dot r=u_2$。真实与模型相同，邻居静止，输入为零。[完整输入行](../Tests/SignPlant.lean#L97)是 $(t-1,1)$，安全输出及实际残差全程严格为正。 |
| 3. 验证首次事件 | 起点两列非零，[前六类保持严格](../Tests/Counterexamples/RestartSign.lean#L55)，[共同首次事件](../Tests/Counterexamples/RestartSign.lean#L59)为第一列在 $t=1$ 触零。 |
| 4. 独立登记反例 164 | [汇总证明](../Tests/Counterexamples/RestartSign.lean#L93)验证同步后事件集为 $(1,\infty)$，无最小元，不能再给原列正裕量。见[假设边界](Assumptions.md#restart-164)。 |
| 5. 选择性监测 | [全域双端界](../Tests/SignBounds.lean#L66)保留两列，第一列上下端 $-3,3$ 均[可以取到](../Tests/SignBounds.lean#L163)。[仅监测第二列](../Tests/SignPolicies.lean#L25)和[空列族](../Tests/SignPolicies.lean#L40)均在 $t=3$ 首次触及位移边界。 |
| 6. 迟滞重启 | [带内外切换](Chapter7Coverage.md#sign-restart)以 1 为带宽，$t=2$ 首次触边。[闭段验证](../Tests/SignPolicies.lean#L75)对两种终点分别给出物理安全与终点残差。 |
| 7. 正例、边界与复用 | [边界测试](../Tests/SignBand.lean)覆盖触边后更新、负输入取等、抢先更新、恒零和零带宽。[重建全盒证书](../Tests/SignHolds.lean#L66)后，[两条无限时钟](../Tests/SignClocks.lean#L20)与[全时安全](../Tests/SignExecution.lean#L24)均通过。[独立下游](LibraryUsage.md#sign-restart)用同一双邻居执行验证 `selected_low` 和 `band_low`。 |
| 8. 工程验收 | 新增 2 个专题模块、[14 条公开结论](TheoremIndex.md#sign-restart)、8 个测试模块及 1 个下游模块。同步更新[架构](Architecture.md#modules)、[路线](BookMap.md#step-11)、入库标准、反例登记、定理索引、章节归属和编号历史。 |

**适用边界。** 原始符号事件缺少最早时刻，不能据此推断 Zeno 或失安。两种多段定理对给定执行成立，需要逐段重验完整证书、共同首达时钟及驻留下界之和发散。下一次优化问题的可行性仍需单独证明。

**构建和审计。** 主库、`Checks` 与独立下游均通过构建。公理审计覆盖 810 个模块、20,927 条声明（含自动生成），总入口、索引和相对 `b3a1f11` 的编号历史通过。主库累计 1,521 条公开结论，第 7 章占 365 条。另行检查本次 14 条公开结论、76 条测试结论和 6 条下游结论的公理依赖，均只用到 `propext`、`Classical.choice`、`Quot.sound` 三项标准公理。

**复验记录。** [内核重放](Chapter7Coverage.md#verification)覆盖主库含总入口 257 个模块、示例 142 个、测试 411 个和下游 86 个，共 896 个不同模块，逐项比对源码清单通过。测试分两批重放，首批 408 个，追加的 `SignHolds`、`SignClocks` 和 `SignExecution` 覆盖任意更新点的证书、两种无限时钟及全时安全。另建本地 Lake 项目，按路径引用工作区并复用锁定依赖，5 个下游模块及使用指南示例均通过构建与重放，未重复计入总数。

文档证据、形式化路线和 21 组故障测试通过。P2-05 至 P2-07 新增的 26 个 Lean 文件与本轮开始时的快照逐字节一致，总入口只追加了两条导入。第 7 章整改累计 12 / 18 项，其中 P2 完成 8 / 11 项。版本保持 `0.6.0`，本批留在本地，待 P2-09 完成后统一同步。

<a id="p2-09"></a>

## P2-09 · 高阶成对证书的共同自车与物理相容性

[报告第 14 页](第7章_未知动力学与事件触发控制理论库只读审查报告_67cc49b.pdf#page=14) · [逐式核查](Chapter7Coverage.md#shared-ego) · [定理索引](TheoremIndex.md#shared-ego) · [反例 165](Assumptions.md#projection-165)

原有 [EVT-166](TheoremIndex.md#evt-166) 对逐对给出的高阶轨迹成立。P2-09 保留其接口，补充从相对数据还原自车、验证动力学并用共同自车表达高阶安全的条件。

| 步骤 | 验收结果 |
| --- | --- |
| 1. 核对基线和量词 | 从 `b3a1f11` 出发，保留前四项。区分各对各有物理解、各对使用共同指令、存在共同物理自车三个命题。 |
| 2. 验证不相容数据 | [反例 165](../Tests/Counterexamples/IncompatiblePairs.lean#L81)的两对二阶轨迹使用同一零指令，各层恒为 4，重构的自车位置分别为 4 和 5。任何非空时域都不能同时实现。 |
| 3. 证明相容性判据 | [EVT-344 至 EVT-350](TheoremIndex.md#evt-344)证明逐时重构一致等价于存在共同状态，非空邻居族在观测域上唯一。给定自车方程时再检查一条固定重构轨迹。 |
| 4. 核对控制方向 | [EVT-351 至 EVT-355](TheoremIndex.md#evt-351)分解完整输入列。仅当邻车贡献被末个低层微分消去时可只取自车列。[二阶测试](../Tests/PairColumn.lean#L151)覆盖邻车独立、贡献不可见、完全抵消和符号反转。 |
| 5. 证明共同投影安全 | [EVT-356](TheoremIndex.md#evt-356)连接逐对高阶证书、共同指令、首次事件、时间覆盖和低层传递。[EVT-357](TheoremIndex.md#evt-357)把安全的物理解存在性化为恢复偏置后的相容性和逐段自车方程。 |
| 6. 验证直接成对状态 | [EVT-358 至 EVT-361](TheoremIndex.md#evt-358)合并自车和邻车各三类监测及完整列符号事件。[双邻车测试](../Tests/HighPairNetwork.lean#L88)以完整列 $-1$ 调用安全定理，自车列单独为 $+1$。 |
| 7. 检查正例和边界 | [重构测试](../Tests/RelativeChecks.lean#L22)把第二份相对位置修正为 3，并验证空时域、空邻居、速度冲突和违反运动学的记录。[独立下游](LibraryUsage.md#shared-ego)从相对坐标验证共同自车、动力学及全时间距至少为 1。 |
| 8. 入库和验证 | 接入 4 个专题模块、18 条公开结论、5 个测试模块和 1 个下游模块。另查 18 条公开结论、55 条测试结论及 17 条下游结论的公理依赖，仅涉及 `propext`、`Classical.choice`、`Quot.sound`。 |

**适用边界。** 结论针对给定的执行证书，不从共同输入推导各对动力学一致，也不保证下一次优化求解成功。一般投影接口允许不同阶次，直接成对接口要求同阶且邻居非空。安全范围为自车与每一位受约束邻居。

<a id="p2-second"></a>

## P2-05 至 P2-09 联合验收

基线 [`b3a1f11`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/b3a1f11f70f8aaa70931d46ec357c7984e090632)。五项共新增 12 个专题模块、72 条公开结论、30 个测试模块、5 个独立编号反例和 5 个下游模块。接入 P2-09 前后的 SHA-256 比对确认前四项新增的 37 份 Lean 文件逐字节一致，总入口只增加本项的四条导入，编号历史与章节归属保留前四项原记录。

| 整改项 | 公开结论 | 反例 | 独立下游 |
| --- | --- | --- | --- |
| [P2-05](#p2-05) | [EVT-290 至 EVT-298](TheoremIndex.md#rate-dwell) · 9 条 | [161](Assumptions.md#rate-161) | [时间变化与驻留界](LibraryUsage.md#rate-dwell) |
| [P2-06](#p2-06) | [EVT-299 至 EVT-316](TheoremIndex.md#sample-guard) · 18 条 | [162](Assumptions.md#late-162) | [提前触发与采样监测](LibraryUsage.md#sample-guard) |
| [P2-07](#p2-07) | [EVT-317 至 EVT-329](TheoremIndex.md#highest-tower) · 13 条 | [163](Assumptions.md#flat-163) | [规范递推与最高阶系数](LibraryUsage.md#highest-tower) |
| [P2-08](#p2-08) | [EVT-330 至 EVT-343](TheoremIndex.md#sign-restart) · 14 条 | [164](Assumptions.md#restart-164) | [触零与重启](LibraryUsage.md#sign-restart) |
| [P2-09](#p2-09) | [EVT-344 至 EVT-361](TheoremIndex.md#shared-ego) · 18 条 | [165](Assumptions.md#projection-165) | [高阶共同自车](LibraryUsage.md#shared-ego) |

**构建与审计。** Lean 和 Mathlib 均为 `v4.37.0-rc2`。主库、`Checks` 和独立下游构建通过。公理审计覆盖 819 个模块、21,190 条声明（含自动生成）。1,539 条公开定理与引理全部可由总入口访问，索引及相对整改基线的编号历史通过。第 7 章共 383 条公开结论。在同一环境另行核对本批 72 条公开结论及 5 个反例的汇总证明，77 项公理依赖均限于上述三项标准公理。

**内核重放。** [完整复验](Chapter7Coverage.md#verification)逐项核对主库含总入口 261 个模块、示例 142 个、测试 416 个、下游 87 个，共 906 个不同模块。测试分两批，第二批为 `HighPairHold` 和 `HighPairNetwork`。另建按路径引用工作区的独立 Lake 项目，复用锁定的依赖。五个新下游算例连同所需的示例依赖共 12 个模块，加上使用指南片段，均完成构建与重放，未重复计入总数。

**文档与工程。** 形式化路线、证据链接、依赖图、21 组证据故障测试和 13 组发布检查脚本测试通过。第 7 章整改累计 13 / 18 项，其中 P2 已完成 9 / 11 项。本批截止 P2-09，版本仍为 `0.6.0`。

**第三批合并记录。** [PR #79](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/79) 已合入 [`8fda2e9`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/8fda2e976e816a44f45287741997fee2ff3f1f5b)。[工作分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52513177144)、[合并请求](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52513219994)和[主分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52517924797)的 `build` 与 `release-check-tests` 均通过。这些运行只覆盖截至 P2-09 的提交。

<a id="p2-10"></a>

## P2-10 · 边缘分布、扰动正则性与切换层传递

[报告第 14 页](第7章_未知动力学与事件触发控制理论库只读审查报告_67cc49b.pdf#page=14) · [逐式核查](Chapter7Coverage.md#gap-jump) · [反例 166](Assumptions.md#flip-166) · [定理索引](TheoremIndex.md#gap-jump) · [独立下游](LibraryUsage.md#gap-jump)

本项以 `8fda2e9` 为整改基线。保留 [`Execution`](../ILeanSafeAutonomyCBF/EventDriven/GapHold.lean#L108) 与 [`LimitedExecution`](../ILeanSafeAutonomyCBF/EventDriven/GapContinuation.lean#L98) 的共同速率语义，另提供允许速率跳变的接口。

| 步骤 | 结果 |
| --- | --- |
| 1. 核实原书和既有契约 | 书页 106 式 (7.33) 给出 $q=\sigma_2+v_p-v$，书页 108 指定扰动分布。已有[正则性边界](../Tests/GapRegularity.lean#L31)说明有界连续仍可在切换点不可微。 |
| 2. 区分边缘分布与样本路径 | [同分布对照](../Tests/GapCoupling.lean#L52)比较同一抽样值保持不变与在固定时刻取反。两者逐时均匀，前者层传递的联合失败概率为零，后者达到上界 $1/4$。 |
| 3. 独立登记反例 166 | [汇总证明](../Tests/Counterexamples/GapFlip.lean#L223)验证分布保持、路径有界、非零样本不连续及联合失败概率。切换前合格概率为 $3/4$，条件失败概率为[$1/3$](../Tests/Counterexamples/GapFlip.lean#L253)。[局部车辆轨迹](../Tests/Counterexamples/GapFlip.lean#L200)在切换前后各 $1/4$ 秒内均保有至少 $1/2$ 的车距余量。 |
| 4. 连续路径修正 | [EVT-362 至 EVT-369](TheoremIndex.md#evt-362)由段内导数、共同端点和通道增长界支持原保持证书。[折线正例](../Tests/GapContinuous.lean#L175)验证切换点无需双侧可微，左右第一层同为 $43/2$。 |
| 5. 显式跳变修正 | [EVT-370 至 EVT-375](TheoremIndex.md#evt-370)给出精确阈值、对称跳量界和切换前指数下界。核验[等号、超界及提前预算保守性](../Tests/GapJump.lean#L22)。 |
| 6. 监测与重选力 | [EVT-376 至 EVT-381](TheoremIndex.md#evt-376)分解扰动增量，先按旧力获取右侧读数，再按新力检验严格重启。[局部测试](../Tests/GapResample.lean#L113)以半径 $1/2$ 选得最优力 $7/2$，保留加速度裕量 $1/40$。 |
| 7. 递归、边界与回归 | [EVT-382 至 EVT-384](TheoremIndex.md#evt-382)给出原接口嵌入、有限段联合验收判据和段首预算。下游直接调用，核实[新算例 600 段](../integration/Downstream/IntegralDemo/GapNoise.lean#L191)、[原共同速率 600 段](../integration/Downstream/IntegralDemo/GapNoise.lean#L224)和[采样反例 151](../Tests/Counterexamples/InterSampleACC.lean#L333)。 |
| 8. 入库与工程验证 | 新增 4 个专题模块、23 条公开结论、5 个测试模块及 1 个独立下游模块。同步更新总入口、定理索引和编号历史、章节归属、反例、形式化路线、架构、入库标准及使用说明。 |

**适用边界。** 反例只为 $\sigma_2$ 指定一种时间耦合，概率针对给定切换状态的第一层。两条修正都要求实际保持段有相应的动力学和监测证据。正裕量针对重启时的两项误差导数。第 601 个决策点验证两层及重新求解，不要求第 601 段存在。

**本地验收。** 全库构建及公理审计覆盖 828 个模块、21,534 条声明（含自动生成）。主库 1,562 条公开结论全部通过总入口、索引和相对 `8fda2e9` 的编号历史检查，其中第 7 章占 406 条。另查新增 23 条公开结论、55 条测试结论和 15 条下游结论的公理依赖，仅涉及 `propext`、`Classical.choice` 和 `Quot.sound`。

[内核重放](Chapter7Coverage.md#verification)逐项核对主库含总入口 265 个模块、示例 142 个、测试 421 个及下游 88 个，共 916 个不同模块。测试首批 420 个，另行重放 `Tests.GapCoupling`。独立 Lake 工程按路径引用工作区，5 个下游模块及使用指南片段均完成构建与重放，未重复计数。文档证据、形式化路线、21 组证据故障测试及 13 组发布检查脚本测试通过。

第 7 章整改在本项验收时累计 14 / 18，其中 P2 完成 10 / 11。后续见[第四批联合验收](#p2-final)。

<a id="p2-11"></a>

## P2-11 · 低速阻力、鲁棒力界和零速起步

[报告第 15 页](第7章_未知动力学与事件触发控制理论库只读审查报告_67cc49b.pdf#page=15) · [逐式核查](Chapter7Coverage.md#speed-floor) · [反例 167](Assumptions.md#speed-167) · [反例 168](Assumptions.md#rest-168) · [下游用法](LibraryUsage.md#speed-floor)

| 步骤 | 结果 |
| --- | --- |
| 1. 固定基线与模型 | 延续 `8fda2e9` 和 P2-10。核对原书式 (7.33)–(7.36)、[原阻力](../Examples/ACCResistance.lean#L58)和正速延拓，保留 `Real.sign 0 = 0`。 |
| 2. 检验最小点 | [反例 167](../Tests/Counterexamples/SpeedInfimum.lean#L39)证明中心为正的跨零盒有下确界 $-1$，没有最小点。另验从左触零、从右触零、严格负速和正支恰取负侧极限。 |
| 3. 检验零速保持 | [反例 168](../Tests/Counterexamples/NoRestSolution.lean#L94)证明 $u=1/2$ 允许且初距充足，真实场与自适应场却都没有正时长经典解。$u=0$ 有共同解。 |
| 4. 严格正速路线 | [EVT-385 至 EVT-392](TheoremIndex.md#evt-385)建立整盒正速、阻力替换、真速误差和减速预算。[非恒速正例](../Tests/GapPositive.lean)验证两场和段内安全。 |
| 5. 下确界路线 | [EVT-393 至 EVT-402](TheoremIndex.md#evt-393)建立跨零取得判据、完整鲁棒行下确界与精确力上界。任意可靠下界可给出保守保证。 |
| 6. 求解与执行 | [EVT-403 至 EVT-411](TheoremIndex.md#evt-403)验证硬约束、代价、唯一最优性、给定解上的安全及原 QP 兼容。[EVT-412 至 EVT-414](TheoremIndex.md#evt-412)独立给出零速经典解平衡判据。 |
| 7. 独立复用 | [GapEnvelope](../integration/Downstream/IntegralDemo/GapEnvelope.lean)只导入主库总入口和 Mathlib。相同车与代价下，余量中心 1 的最优对可执行，中心 2 的唯一最优力无法启动。 |
| 8. 登记与回归 | [新增 30 条公开结论](TheoremIndex.md#speed-floor)和两个独立反例，更新假设、路线、架构、使用说明和入库要求。与 P2-10 一起核验。 |

**适用范围。** 力界等价针对独立闭盒的非严格行。下界可靠性与动力学解的存在分别核验。平衡判据针对冻结的带符号场和含初始右导数的经典解，未扩展到微分包含。旧最小点决策、既有车辆模型和原轨迹回归均保留。

<a id="p2-final"></a>

## P2-10 与 P2-11 联合验收

[基线 `8fda2e9`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/8fda2e976e816a44f45287741997fee2ff3f1f5b)之后，两项共增加 9 个主库专题模块、8 个测试模块、2 个独立下游模块、53 条公开结论及 3 个编号反例。第 7 章路线仍为 7 / 7，本批验收时整改累计 15 / 18。四项 P1、十一项 P2 已完成，当时三项 P3 尚未开始。项目版本仍为 `0.6.0`。

**GitHub 检查点。** [联合提交 `12bc381`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/12bc381595bb32e9607021262834cba273e2b891) 经 [PR #80](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/80) 合入主分支 [`ce0f30f`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/ce0f30f6ceec09ab7ad1f458036f8e962e1ddba0)。[工作分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52544789317)、[合并请求](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52544838611)与[主分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52549415861)的 `build` 和 `release-check-tests` 均通过。这三轮验证对应 P2-10 和 P2-11。

| 验收对象 | 核验内容 |
| --- | --- |
| [P2-10](#p2-10) | [反例 166](Assumptions.md#flip-166)保持逐时均匀分布，层传递联合失败概率 $1/4$，条件概率 $1/3$。覆盖连续变化与显式跳变的修正、切换前后信息和[600 段执行](../integration/Downstream/IntegralDemo/GapNoise.lean)。 |
| [P2-11](#p2-11) | [反例 167](Assumptions.md#speed-167)和[反例 168](Assumptions.md#rest-168)分别约束最小点和解存在性。[下游](../integration/Downstream/IntegralDemo/GapEnvelope.lean)检验精确力界、保守下界、静止正例及唯一最优力无解。 |
| 既有行为 | 保留原 [600 段、30 秒正例](../integration/Downstream/IntegralDemo/UnknownACC.lean#L108)、[采样间越界反例 151](../Tests/Counterexamples/InterSampleACC.lean#L333)及原有闭裕量、换力和重启接口。 |
| 构建与公理 | `lake --no-cache build Checks` 和相对 `8fda2e9` 的 `lake --no-cache test` 覆盖 836 个模块、21,773 条声明（含自动生成）。1,592 条公开结论全部通过总入口、索引与历史检查，其中第 7 章 436 条。两项新增的 53 条公开、77 条测试及 23 条下游具名结论另查公理依赖，仅涉及 `propext`、`Classical.choice`、`Quot.sound`。 |
| [内核重放](Chapter7Coverage.md#verification) | 主库含总入口 270 个、示例 142 个、测试 424 个、独立下游 89 个，共 925 个不同模块。另建按路径依赖当前库的 Lake 工程，核验 6 个客户端和使用指南代码，未重复计入。 |
| 文档与工程 | 反例 166–168 分别双向链接，EVT-362 至 EVT-414 逐条登记。核验路线、证据链接、21 组证据故障样本、13 组发布检查脚本测试及 Git 差异。发布检查脚本仅做回归，未启动版本发布。 |

<a id="p3-01"></a>

## P3-01 · EVT-051 与 EVT-053 的索引假设

[审查报告第 19 页](第7章_未知动力学与事件触发控制理论库只读审查报告_67cc49b.pdf#page=19) · [三个域与端点](Chapter7Coverage.md#hold-domains) · [事件可行性](Chapter7Coverage.md#program721) · [下游调用](LibraryUsage.md#robust-hold)

本项在 [`ce0f30f`](#p2-final) 上修订两条索引，并扩展两个既有独立下游算例。主库声明与证明保持原样。

| 步骤 | 核验结果 |
| --- | --- |
| 1. 固定基线 | 主分支起点为 PR #80 合并提交。项目版本 `0.6.0`，Lean 4 与 Mathlib 均为 `v4.37.0-rc2`。 |
| 2. 对照 EVT-051 | [单段定理](../ILeanSafeAutonomyCBF/EventDriven/Safety.lean#L77) 接收两侧的一阶匹配证书，证明将真实侧证书交给 [`Bound.on_hold`](../ILeanSafeAutonomyCBF/EventDriven/Safety.lean#L39)。[`LowPiece`](../ILeanSafeAutonomyCBF/EventDriven/LowSequence.lean#L21) 也只保留真实侧阶数及两条驻域条件。 |
| 3. 区分域和端点 | [EVT-051](TheoremIndex.md#evt-051) 要求整段真实轨迹属于 `D`，模型轨迹属于 `C.X`。`B` 是模型相对阶证书域。新指令下三组量各分量严格入盒，首次分量触界时仍按旧指令取闭段终点值。换力后须重验，见[反例 152](Assumptions.md#restart-conflict-152)。 |
| 4. 对照 EVT-053 | [事件决策判据](../ILeanSafeAutonomyCBF/EventDriven/Program.lean#L76) 使用模型输入集与输入盒相等。三个条件分别是物理指令合规、鲁棒行非负及模型 CLF 代数值不超过松弛。 |
| 5. 核对 P2-02 | [EVT-053](TheoremIndex.md#evt-053) 的沿解解释补入共同解、起点和可微性条件，区别[起点](TheoremIndex.md#evt-259)与[整段](TheoremIndex.md#evt-260)。关联[可微正例](../Tests/ModelCLF.lean#L96)与[反例 158](Assumptions.md#max-norm-158)。 |
| 6. 保留接口并回归 | [`distinct_domains`](../integration/Downstream/IntegralDemo/RobustHold.lean#L108) 验证 $D=[0,1]$、`C.X = univ`、$B=\{0\}$，对 $0<t\le1$ 有 $y(t)\notin B$，闭段结论仍成立。[`event_only_slacks`](../integration/Downstream/IntegralDemo/ModelCLF.lean#L144) 验证常松弛满足事件点三项条件却不能覆盖给定保持段的范围恰为 $[1,5)$。 |
| 7. 同步文档 | 补齐 [PR #80 检查点](#p2-final)，更新[形式化路线](BookMap.md#step-11)、[单段使用说明](LibraryUsage.md#robust-hold)、[沿解使用说明](LibraryUsage.md#model-clf)及[入库要求](TheoremAdmission.md)。保留原编号、声明名与类型哈希。 |
| 8. 验收 | 主库、示例、测试和独立下游全量构建并按源文件清单核对内核重放。单独验证下游端点和松弛边界，复核公理、导出接口、索引、编号历史、路线及证据链接。 |

**独立下游复用。** 两个客户端均只依赖主库总入口与所需 Mathlib 模块。另建路径依赖本地库的独立 Lake 工程，编译并重放两个客户端和一个调用模块。调用模块提取 $t=1$ 时模型已离开 $B$ 且两项结论成立，分别检查 $d=1$ 只通过事件点、$d=5$ 通过整段。这些数值对应各自算例。

**本地验收。** 公理审计覆盖 836 个模块、21,773 条声明。1,592 条公开结论全部通过索引、总入口和相对 `ce0f30f` 的编号历史核验。两条原定理、两条下游回归和两条独立调用的公理依赖仅含 `propext`、`Classical.choice` 和 `Quot.sound`。内核重放覆盖主库含总入口 270 个、示例 142 个、测试 424 个、独立下游 89 个，共 925 个不同模块。单独工程的重复调用未计入总数。文档证据、路线和工程脚本回归均通过。

本项完成后，P3 本地进度 1 / 3，第 7 章整改 16 / 18。P3 的 GitHub 同步与远端验证留待三项全部完成后统一执行。

<a id="p3-02"></a>

## P3-02 · EVT-133 的一次制动与永久末段

[审查报告第 19 页](第7章_未知动力学与事件触发控制理论库只读审查报告_67cc49b.pdf#page=19) · [定理索引](TheoremIndex.md#evt-133) · [数学核查](Chapter7Coverage.md#brake-tail) · [下游复验](LibraryUsage.md#brake-tail)

本项在 [`ce0f30f`](#p2-final) 与 [P3-01](#p3-01) 的本地成果上补齐 [`theorem72_tail`](../ILeanSafeAutonomyCBF/EventDriven/HighSequence.lean#L85) 的直接调用。主库、版本和反例编号保持不变。

| 步骤 | 核验结果 |
| --- | --- |
| 1. 保留基线 | 核对 P3-01 的两个客户端、EVT-051 和 EVT-053 索引、PR #80 检查点。三个原定理的声明类型与编号历史一致。 |
| 2. 审核量词 | $m=2,N=0$ 对应一个闭窗口和一次触界。前缀内部没有相邻窗口，旧段到新半轴的 `link` 仍需实际证明。 |
| 3. 建立联合解 | [制动与静止](../integration/Downstream/IntegralDemo/BrakePath.lean#L38)共用一条轨迹，分域验证 $\dot p=v,\dot v=u$。真实状态与模型状态相同。 |
| 4. 验证首段 | 起点 $(4,1)$，输入 $-1$，鲁棒行 $3/2$。速度变化量的绝对值在 $t=1$ [首次达到阈值](../integration/Downstream/IntegralDemo/BrakeTail.lean#L99)，位置只移动了 $1/2$。 |
| 5. 验证末段 | 在 $(9/2,0)$ 重新定中心，输入为零，鲁棒行为 $1$。[闭半轴静止解](../integration/Downstream/IntegralDemo/BrakePath.lean#L52)覆盖切换点，所有 $t>1$ 都[无后继触界](../integration/Downstream/IntegralDemo/BrakeTail.lean#L103)。 |
| 6. 检验衔接 | [正例](../integration/Downstream/IntegralDemo/BrakePath.lean#L101)两侧的 $\psi_0,\psi_1$ 均为 $9/2$，物理末行从 $7/2$ 跳到 $9/2$。[反例](../Tests/EventTailLink.lean#L39)旧段低层非负，输出连续，第一层却从 $2$ 降为 $-1$，随后输出为负。 |
| 7. 下游复用 | [`confirmed`](../integration/Downstream/IntegralDemo/BrakeTail.lean#L111)直接调用 EVT-133 得到 $\forall t\ge0,\ p(t)\ge0$。另建路径依赖工程，编译五个算例模块及一份[调用示例](LibraryUsage.md#brake-tail)，检查证明项确实引用原定理。 |
| 8. 联合核查 | 构建主库、示例、测试和下游，按源文件清单核对内核重放，检查公理、索引、公开接口、编号历史、路线、文档证据和脚本回归。 |

**适用范围。** 两段的[无输入部分最小值](../integration/Downstream/IntegralDemo/BrakeBounds.lean#L85)分别为 $5/2$ 和 $1$。最小值的见证属于搜索域，实际误差为零。结论针对给定的执行。负向回归复用已有一阶标量切换，单独检验低层传递，未推翻 EVT-133，也不新增编号反例。

**本地验收。** 公理审计覆盖 837 个模块、21,782 条声明。1,592 条公开结论全部通过索引、总入口和相对 `ce0f30f` 的编号历史核验。三条原定理、24 条新增下游证明及三条低层跳变相关测试证明的公理依赖均限于 `propext`、`Classical.choice` 和 `Quot.sound`。按文件清单核对内核重放，主库含总入口 270 个、示例 142 个、测试 425 个、独立下游 92 个，共 929 个不同模块。另建工程的六个模块单独核验，未重复计入。文档证据、路线及工程脚本回归均通过。

本项完成后，P3 本地进度 2 / 3，第 7 章整改 17 / 18。三项 P3 全部完成后再统一同步 GitHub 并验证远端工作流。

<a id="p3-03"></a>

## P3-03 · 反例直链编号与声明身份

[审查报告第 20 页](第7章_未知动力学与事件触发控制理论库只读审查报告_67cc49b.pdf#page=20) · [直链登记表](CounterexampleLinks.tsv) · [维护规则](TheoremAdmission.md#case-sources) · [检查器](../scripts/check_evidence.py) · [自动化回归](../scripts/test_evidence.py)

**问题与修复。** 原检查器会检查 Lean 声明起始行。反例 146 与 151 的主声明都有效，反例 149 同文件的 `dwell` 也是有效定理，因此只检查声明行会漏报。现在先从[反例清单](Assumptions.md)取得有效编号，再由独立登记表确定允许的文件和声明，最后对照文档中的实际目标。具有行号的链接区分主声明与辅助证据，整文件导航单独核对。旧章节用中文数字、多结论或非标准名称的声明也按实际声明逐项核对。

**盘点范围。** 本批共核对 291 处显式带号的 Lean 直链，其中 149 处主声明、60 处辅助证据、82 处整文件导航。205 条登记由 84 条主声明、47 条辅助证据和 74 条文件导航组成，涉及 116 个编号。重复引用可以共用一条登记，组合引用逐号检查。未使用这类直链的反例仍由原清单管理，编号反例总数为 168。

**五类样本。** 只在内存或隔离副本中替换链接，保留其他文件与锚点。表中的数字为每组样本的诊断条数，未修改的基线均为零。

| 样本 | 修改前 | 修改后 | 判定依据 |
| --- | ---: | ---: | --- |
| 保留反例 146，改指反例 151 | 0 | 1 | `VectorTrigger.lean` 中的 `counterexample146` 被跨文件替换。 |
| 保留反例 149，改指同文件 `dwell` | 0 | 1 | 起始行有效，但该处要求 `counterexample149`。 |
| 保留反例 151，清单锚点改为 `sign-150` | 1 | 1 | 目标登记号为 150。 |
| 保留 EVT-192，锚点改为 `evt-191` | 2 | 2 | 标识不符，原来源区段同时丢失正确回链。 |
| 保留反例 147 的安全前缀 | 0 | 0 | `Tests/RobustHold.lean` 的 `first_hold` 是合法辅助证据。 |

**扩展检查。** 另在内存中逐条保留文字和用途，将目标替换为其他编号、同用途且不属于原编号的有效异文件目标。原始 291 处全部通过，291 次替换全部检出。该实验单独运行，不计入下列自动化测试数。

**边界。** 另测同名异文件、主声明与辅助证据互换、成组引用缺项、无效登记与注释伪声明。单纯的数值标签可能是实验读数，写反例时须显式带上“反例”或“负例”。本检查验证引用身份，数学适用性继续由人工审查和 Lean 证明共同核实。

<a id="p3-joint"></a>

## 三项 P3 联合验收

[审查报告第 21 页](第7章_未知动力学与事件触发控制理论库只读审查报告_67cc49b.pdf#page=21) · [路线 11](BookMap.md#step-11) · [独立下游](LibraryUsage.md#brake-tail)

基线为 [PR #80](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/80) 合入后的 `ce0f30f`。P3-03 前后按快照复核 P3-01、P3-02 的六个 Lean 文件和三条定理的索引。保留全部本地成果，主库、定理编号历史与项目版本均未改动。

| 项目 | 联合核验结果 |
| --- | --- |
| [P3-01](#p3-01) | 重验 EVT-051 的三个域和闭段端点，重验 EVT-053 的事件点与整段松弛边界。 |
| [P3-02](#p3-02) | 重验一次制动后永久静止及低层跳变。独立编译后的 `confirmed` 证明项直接引用 EVT-133。 |
| [P3-03](#p3-03) | 五类样本均按预期判定。文档证据、路线、26 项证据测试和 13 项发布脚本测试通过。 |
| Lean 4 构建与公理 | 审计 837 个模块、21,782 条声明。1,592 条公开定理与引理均通过索引、导出和编号历史核对，含第 7 章 436 条。 |
| 内核重放 | 主库含总入口 270 个、示例 142 个、测试 425 个、独立下游 92 个，共 929 个不同模块。逐文件比对清单。 |
| 独立调用 | 另建仅以本库为直接依赖的 Lake 工程，合并七个客户端模块和两个调用模块，完成构建、证明依赖检查与重放。九个模块单独核验，未重复计数。 |

第 7 章路线 7 / 7，P3 完成 3 / 3，整改 18 / 18。[PR #81](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/81) 合入 [`8838bfb`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/8838bfba1dafa26734e6f10ae37f4708d8a72ab6)，[主分支 CI #258](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52579312963) 的 `build` 与 `release-check-tests` 均通过。本次合并保持 `0.6.0`。

<a id="final-review"></a>

## 第 7 章最终复审与 v0.7.0 发布准备

[最终复审报告](第7章_最终复审与版本发布条件核查_8838bfb.pdf)核查了 [`8838bfb`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/8838bfba1dafa26734e6f10ae37f4708d8a72ab6)。初审 18 项全部关闭，未发现新增 P0、P1 或 P2。报告第 22–24 页的九项 P3 与第 25 页的两项版本准备如下，单独记录，不改变初审统计。

| 编号 | 处置与复核依据 |
| --- | --- |
| F-01 | [反例直链登记](CounterexampleLinks.tsv)区分同一编号下的不同辅助用途。[回归测试](../scripts/test_evidence.py)核验反例 153 的共同界指向 `common`，错换为 `repaired` 时应报错，另核验反例 147 的安全前缀。 |
| F-02 | [首页](../README.md#形式化路线)、[路线 11](BookMap.md#step-11)和[整改检查点](#checkpoint)统一为路线 7 / 7、整改 18 / 18，并补录 [PR #81](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/81)、[`8838bfb`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/8838bfba1dafa26734e6f10ae37f4708d8a72ab6) 与[主分支 CI #258](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52579312963)。 |
| F-03 | [反例 155 的时域](Chapter7Coverage.md#full-execution)将每条合规解的必要条件与每个短时域上至少有一条解分开。反向见证为零输入。 |
| F-04 | [式 (7.28) 的分项与联合界](Chapter7Coverage.md#row722)限定同一域和相同输入列界。已证算例在零输入时分项行取 −2、联合行取 2。 |
| F-05 | [多段复验](Chapter7Coverage.md#verify-multi)补入 `Tests.EventTailLink`、`IntegralDemo.BrakeTail` 及 [EVT-133 的实际调用](LibraryUsage.md#brake-tail)。 |
| F-06 | [EVT-052](TheoremIndex.md#evt-052)、[EVT-202](TheoremIndex.md#evt-202)区分轨迹驻域和阶证书域。[EVT-097](TheoremIndex.md#evt-097)、[EVT-098](TheoremIndex.md#evt-098)分别列明增益、端点及严格改善条件。 |
| F-07 | [EVT-192](TheoremIndex.md#evt-192)、[EVT-383](TheoremIndex.md#evt-383)明确可行时须返回最优对、最优时须提供同一力的保持证书。末点只需重新可行和相应预算，不新增执行段。 |
| F-08 | [EVT-403](TheoremIndex.md#evt-403) 至 [EVT-410](TheoremIndex.md#evt-410)区分速度项的下界、下确界和最小值，避免误用速度区间端点。 |
| F-09 | [EVT-414](TheoremIndex.md#evt-414)单列正长闭段、正阻力系数、零点连续性和二维初值。 |
| V-01 | [Lake 项目版本](../lakefile.toml)改为 `0.7.0`，Lean 与 Mathlib 仍为 `v4.37.0-rc2`。 |
| V-02 | [版本记录](../CHANGELOG.md)新增带日期的 `v0.7.0` 段，保留原始开发记录和[编号历史](TheoremHistory.tsv)。 |

**正式发布。** [PR #82](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/82) 收录复审报告并完成上述修订，合入 [`04728be`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/04728bed677428065fa6bb4cdd22fdf8a4e0caef)。[主分支 CI #261](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52700829091)、[发布预检 #7](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52704771828) 和[标签 CI #262](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52752062430) 均在该提交上通过。附注标签 `v0.7.0` 指向该提交。标签对象及下游复验结果见[发布验证记录](Release.md#v0-7-0)。

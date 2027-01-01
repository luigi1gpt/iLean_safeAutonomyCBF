# iLean_safeAutonomyCBF

**[正式版 v0.7.0](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/releases/tag/v0.7.0)** · [版本记录](CHANGELOG.md) · [下游项目引用方法](docs/LibraryUsage.md#public-dependency) · [发布验证记录](docs/Release.md#v0-7-0)

## 项目定位

本项目以《Safe Autonomy with Control Barrier Functions》为理论主线，以 Lean 4 为形式化语言与证明验证工具，以 Mathlib 为数学基础库，逐步建立一个**独立、可复用、可扩展、经过机器验证的控制障碍函数（CBF）理论库**，为安全控制理论的研究、验证与创新提供可靠的数学基础。

**[查找定理](docs/TheoremIndex.md)** · [查看原书进度](docs/BookMap.md) · [核对假设与反例](docs/Assumptions.md) · [学习如何调用](docs/LibraryUsage.md) · [提交新定理](docs/TheoremAdmission.md)

定理索引按研究问题组织，可按中英文名称、稳定编号或 Lean 声明名检索。常用入口包括[定理 2.1 的状态反馈版](docs/TheoremIndex.md#cbf-001)、[定理 2.2 的状态反馈版](docs/TheoremIndex.md#clf-001)和[交集不变性](docs/TheoremIndex.md#inv-002)。

## 开发进展 · 第 8.2.3.2 节

**开发版共 305 个专题模块、1832 条公开定理与引理、180 个编号反例。** 本次新增 [FOC-203](docs/TheoremIndex.md#foc-203) 至 [FOC-240](docs/TheoremIndex.md#foc-240)。稳定版 `v0.7.0` 尚不包含第 8 章接口。

- [定义 8.1 与式 (8.39)–(8.40)](docs/Chapter8Coverage.md#degree8232) 已形式化。[反例 179](docs/Assumptions.md#positive-degree-179) 显示逐时重算正阶会使辅助函数跳变。[反例 180](docs/Assumptions.md#recovery-authority-180) 显示即使相对阶为 2，受限输入也可能完全无法恢复。
- [高阶有限时间恢复定理](docs/Chapter8Coverage.md#finite8232) 在每段固定正阶、具有净增长下界且能按新初值继续执行时，给出累计恢复时间界。每段时长至多为 $L$，时域充足时，严格恢复耗时至多为 $\rho(a)L$。首次触零与恢复后的持续安全分别证明。
- [二阶下游](docs/LibraryUsage.md#high-recovery) 在 $1+\sqrt{2}$ 首次触零，两段正目标期限合计为 $7/2$。[三阶正例](Tests/ThirdOrderRecovery.lean#L227) 检验 $3\to2\to1\to0$。见[本地验收](docs/Chapter8Coverage.md#verification8232)。

### 第 8.2.3.1 节 · 一阶恢复

[PR #89](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/89) 已合入 `8a89d1b`，[主分支验证](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/53145220892)通过。该阶段新增 [FOC-163](docs/TheoremIndex.md#foc-163) 至 [FOC-202](docs/TheoremIndex.md#foc-202)。

- [式 (8.35)–(8.36)](docs/Chapter8Coverage.md#robust8231) 给出两种扰动集上的精确裕量。[式 (8.37)–(8.38)](docs/Chapter8Coverage.md#program8231) 分开检查标称增长、实际导数和恢复段最优性。
- [反例 176](docs/Assumptions.md#recovery-rate-176) 在无扰动下每时增长最快且整段最优，仍只能渐近逼近边界。[反例 177](docs/Assumptions.md#recovery-noise-177) 验证有界均匀噪声下的失败。[反例 178](docs/Assumptions.md#recovery-attainment-178) 区分最优解存在与最大增长率。
- [首次恢复时间](docs/Chapter8Coverage.md#deadline8231) 有两条证明路线。可积净增长下界累计覆盖缺口即可到达。越界时实际导数至少为 $\varepsilon>0$，且解覆盖期限，则首次到零所需时长不超过初始缺口除以 $\varepsilon$。[独立下游](docs/LibraryUsage.md#first-order-recovery) 恰在 $4/3$ 到达并切换至安全控制。

### 第 8.2.2.3 节 · 联合控制器与采样执行

[PR #88](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/88) 已合并到 `4bfd0c0`，[主分支验证](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/53091359666)通过。该阶段登记 [FOC-134](docs/TheoremIndex.md#foc-134) 至 [FOC-162](docs/TheoremIndex.md#foc-162)。

- [式 (8.27)–(8.34)](docs/Chapter8Coverage.md#rows8223) 给出联合控制器、松弛消元和最优解存在唯一的条件。松弛无上界时，全部硬行与输入盒必须有共同输入。[备注 8.1](docs/Chapter8Coverage.md#remark81) 另验免求解条件，并给出降低末层罚权导致标称 QP 不可行的[边界算例](Tests/OCBF.lean#L148)。
- [反例 174](docs/Assumptions.md#ocbf-hold-174) 中初始最优输入保持超过半秒就违反硬行，超过一秒才越过物理安全边界。见[采样裕量与递归可行性](docs/Chapter8Coverage.md#hold8223)及[独立下游调用](docs/LibraryUsage.md#joint-controller)。
- [反例 175](docs/Assumptions.md#ocbf-cost-175) 中逐时唯一最优的执行代价为 $214/63$，另一条可行执行只需 $1$。见[积分最优性迁移条件](docs/Chapter8Coverage.md#cost8223)。

### 第 8.2.2.2 节 · 连续硬约束

[PR #87](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/87) 已合并为 `efc51a8`，覆盖 [FOC-107](docs/TheoremIndex.md#foc-107) 至 [FOC-133](docs/TheoremIndex.md#foc-133)，[主分支验证通过](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/53011699905)。

- [式 (8.24)–(8.26)](docs/Chapter8Coverage.md#hard8222) 把原始安全条件、状态上下界与输入盒放到同一控制上。由[受扰执行](docs/Chapter8Coverage.md#safe8222)推导实际安全，见[独立下游](docs/LibraryUsage.md#hard-limits)。
- [反例 172](docs/Assumptions.md#hard-noise-172) 的三条标称约束全程严格成立，实际轨迹仍越界。[反例 173](docs/Assumptions.md#lower-noise-173) 表明二阶末行的裕量不能替代低层投影检查。
- [标量共同输入判据](docs/Chapter8Coverage.md#joint8222) 适用于退化和无限行族。在反例 172 的 $0\le x\le2$ 上，三条收紧行与输入盒共同可行的最大扰动半径为 1，门槛处的反馈 `u = 1 - x` 沿给定闭环解保持安全和可行。

### 第 8.2.2 节引言与第 8.2.2.1 节 · 软跟踪

[PR #86](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/86) 已合并为 `fe042a9`，覆盖[FOC-071](docs/TheoremIndex.md#foc-071) 至 [FOC-106](docs/TheoremIndex.md#foc-106)，[主分支验证通过](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52988915523)。

- [式 (8.15)–(8.22)](docs/Chapter8Coverage.md#physical822) 说明物理跟踪与约束行最优性的关系。比值和参考在一致点可能放大信号，另证[取均值与空集回退](docs/Chapter8Coverage.md#feedback822)的修正。
- [反例 171](docs/Assumptions.md#frozen-target-171) 在无扰动、零松弛时检验冻结时变参考的错误。终点冻结判据为 $-1/4$，真实判据为 $3/4$。
- [式 (8.23)](docs/Chapter8Coverage.md#moving822) 保留时间偏导和状态反馈项，证明[名义与鲁棒软跟踪误差界](docs/Chapter8Coverage.md#estimate822)。[独立下游](docs/LibraryUsage.md#moving-reference)给出中点参考的受扰执行。

### 第 8.2.1 节 · 最优轨迹规划

[PR #85](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/85) 已合并为 `7764a6c`，覆盖[式 (8.9)–(8.14)](docs/Chapter8Coverage.md#hamiltonian) 及 [FOC-032 至 FOC-070](docs/TheoremIndex.md#foc-032)，[主分支验证通过](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52972203099)。

- [式 (8.9)–(8.14)](docs/Chapter8Coverage.md#hamiltonian)区分路径约束、乘子互补性和极值方程。即使输入上界全程活跃，最优过程的终点乘子也可能必须为零。
- [一阶必要性](docs/Chapter8Coverage.md#variation)从双侧有效变分推导。在单积分器、单位位移与 $C=u^2+r(t)$ 的模型中，证明终时局部最优迫使全段匀速，再推导内点的协态、驻值和横截条件。输入饱和时单独构造[增广乘子](docs/Chapter8Coverage.md#saturation)。
- [反例 170](docs/Assumptions.md#stationarity-170)中，一秒终时在邻域内最优，并使哈密顿函数逐时唯一取到最小值。改为两秒匀速却能将总代价从 $19/6$ 降至 $37/12$。[仅改变时间权重的对照](Tests/Counterexamples/FreeStationarity.lean#L247)还表明，极值方程与逐时极小不能保证终时局部最优。另给出[凸性充分条件与简化模型迁移](docs/Chapter8Coverage.md#transfer)及[独立下游正例](docs/LibraryUsage.md#free-extremal)。

### 第 8.1 节 · 自由终止时间与参考跟踪

[PR #84](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/84) 已合并为 `9f9dc97`，覆盖[式 (8.1)–(8.8)](docs/Chapter8Coverage.md#planning) 与 [FOC-001 至 FOC-031](docs/TheoremIndex.md#foc-001)，[主分支验证通过](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52882875528)。

- [参考规划](docs/Chapter8Coverage.md#planning)同时选择终止时间、状态轨迹和控制。全局最优性要对所有代价可积的可行过程检验。同一时域只需比较运行代价，跨时域还要计入时间代价。
- [代价归一化](docs/Chapter8Coverage.md#normalization)在共用正尺度且权重匹配时保留最优解。[反例 169](docs/Assumptions.md#free-normalization-169)改用各自时域的上确界作为尺度，原问题固定 $\beta=1$。取 $\alpha=1/2$ 时，两个问题均取得最小值却无共同最优解。改取 [$\alpha=9/10$](Tests/FreePlanning.lean#L80) 后，两个最优解集完全相同。
- [参考跟踪](docs/Chapter8Coverage.md#execution)在给定时域上比较输入误差的平方积分。[单积分器测试](Tests/ReferenceTracking.lean#L100)中，精确跟踪的代价为零，但时间权重取 2 时，另一条更快的轨迹把规划代价从 $2$ 降至 $3/2$。受扰执行的沿解安全另需验证高阶障碍条件。

## 稳定版本 · 第 7 章未知动力学与事件触发控制

**[v0.7.0](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/releases/tag/v0.7.0) 于 2026 年 12 月 30 日发布**，标签指向 [`04728be`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/04728bed677428065fa6bb4cdd22fdf8a4e0caef)。相对 `v0.6.0` 新增 71 个专题模块、436 条公开定理与引理、24 个编号反例和 32 个下游模块。**正式版共 269 个专题模块、1592 条公开定理与引理、168 个编号反例**，保留原有 1156 条公开声明的编号和类型指纹。

[第 7 章逐式核查](docs/Chapter7Coverage.md)区分单段安全、跨段衔接和全时执行。定理 [7.1](docs/TheoremIndex.md#evt-051)、[7.2](docs/TheoremIndex.md#evt-098) 给出单个保持段上的条件版。推广到[多段](docs/Chapter7Coverage.md#multi-hold)时，须另验重启、低层衔接与时间覆盖。

[第 7 章最终复审报告（PDF）](docs/第7章_最终复审与版本发布条件核查_8838bfb.pdf)以 [`8838bfb`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/8838bfba1dafa26734e6f10ae37f4708d8a72ab6) 为基线，确认[本章路线](docs/BookMap.md#step-11) **7 / 7**、[初审整改](docs/Chapter7Remediation.md#checkpoint) **18 / 18**。[PR #82](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/82) 完成[复审新增的 9 项 P3 和两项版本工作](docs/Chapter7Remediation.md#final-review)。

### 在下游使用 v0.7.0

Lean 与 Mathlib 均使用 `v4.37.0-rc2`。在下游项目的 `lakefile.toml` 中加入以下依赖。若已配置本库，只需更新 `rev`。

```toml
[[require]]
name = "iLean_safeAutonomyCBF"
git = "https://github.com/luigi1gpt/iLean_safeAutonomyCBF.git"
rev = "v0.7.0"
```

运行 `lake update iLean_safeAutonomyCBF` 和 `lake build ILeanSafeAutonomyCBF`，随后在 Lean 文件中写入 `import ILeanSafeAutonomyCBF`。锁文件中本库的 `inputRev` 应为 `v0.7.0`，`rev` 应指向 [`04728be`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/04728bed677428065fa6bb4cdd22fdf8a4e0caef)。详见[锁文件核对](docs/LibraryUsage.md#public-dependency)与[下游示例配置](docs/LibraryUsage.md#downstream-examples)。

<details>
<summary>第 7 章初审与历次整改检查点</summary>

[第 7 章只读审查报告](docs/第7章_未知动力学与事件触发控制理论库只读审查报告_67cc49b.pdf)已随 [PR #76](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/76) 合入主分支。[检查点 `5dd4287` 的验证](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52220553085)通过。[本章路线](docs/BookMap.md#step-11)已完成 **7 / 7**，[整改进度](docs/Chapter7Remediation.md)为 **18 / 18**。四项 P1 已随 [PR #77](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/77) 合入主分支，[`ae8081a` 的验证](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52302473225)通过。[P2-01 至 P2-04 联合验收](docs/Chapter7Remediation.md#p2-first)已随 [PR #78](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/78) 合入 [`b3a1f11`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52353558869)。[P2-05 至 P2-09](docs/Chapter7Remediation.md#p2-second)已随 [PR #79](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/79) 合入主分支，[`8fda2e9` 的验证](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52517924797)通过。[P2-10 与 P2-11](docs/Chapter7Remediation.md#p2-final)已随 [PR #80](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/80) 合入 [`ce0f30f`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/ce0f30f6ceec09ab7ad1f458036f8e962e1ddba0)，[主分支验证](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52549415861)通过。三项 P3 已随 [PR #81](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/81) 合入 [`8838bfb`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/8838bfba1dafa26734e6f10ae37f4708d8a72ab6)，[主分支 CI #258](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52579312963) 通过。

</details>

**[P3-03 · 如何发现反例直链指错定理？](docs/Chapter7Remediation.md#p3-03)**　[检查器](scripts/check_evidence.py)按[独立登记表](docs/CounterexampleLinks.tsv)核对编号、证据用途、Lean 路径和声明名。反例 146 错指反例 151、反例 149 错指同文件的 `dwell` 都会报错。反例 147 的安全前缀指向 `first_hold`。同一编号下的辅助证据还按用途区分，反例 153 的共同界必须指向 `common`。见[维护方法](docs/TheoremAdmission.md#case-sources)和[第 7 章 P3 联合验收](docs/Chapter7Remediation.md#p3-joint)。

**[P3-02 · 一次制动后能否永久保持安全？](docs/Chapter7Remediation.md#p3-02)**　双积分器从 $(4,1)$ 出发，制动一秒后静止在 $(9/2,0)$。[独立下游](docs/LibraryUsage.md#brake-tail)直接调用 [EVT-133](docs/TheoremIndex.md#evt-133) 证明所有 $t\ge0$ 的位置非负。[低层跳变反例](docs/Chapter7Coverage.md#brake-tail)说明即使输出连续，重启时仍须检查低层能否传递。

**[P3-01 · 如何核对单段安全与事件点可行的假设？](docs/Chapter7Remediation.md#p3-01)**　[EVT-051](docs/TheoremIndex.md#evt-051) 分清真实轨迹域、模型轨迹域与模型相对阶证书域，明确起步和终点使用的指令。[EVT-053](docs/TheoremIndex.md#evt-053) 标明模型 CLF 的代数条件何时能解释为沿解导数。两个独立下游算例分别验证[模型离开证书域](docs/LibraryUsage.md#robust-hold)和[只在事件点可行的常松弛范围](docs/LibraryUsage.md#model-clf)。原编号和公开声明保持不变。

**[P2-11 · 有最优力就能从静止起步吗？](docs/Chapter7Remediation.md#p2-11)**　[反例 167](docs/Assumptions.md#speed-167)的速度盒跨零，带符号阻力的速度项有下确界却没有最小点。[反例 168](docs/Assumptions.md#rest-168)从零速施加允许力，经典解不存在。[两条修正路线](docs/Chapter7Coverage.md#speed-floor)分别验证严格正速和无需最小点的鲁棒力界。[独立下游](docs/LibraryUsage.md#speed-floor)把唯一最优力与同一力的保持解分开检验。

**[P2-10 · 均匀分布能保证切换时第一层安全吗？](docs/Chapter7Remediation.md#p2-10)**　[反例 166](docs/Assumptions.md#flip-166)用同一次抽样在切换时取反，逐时分布不变。切换前合格且切换后失效的概率为 $1/4$，在切换前已合格的样本中占 $1/3$。两者都只描述本例的层传递。[两种修正方案](docs/Chapter7Coverage.md#gap-jump)分别处理连续路径与显式跳变。[独立下游](docs/LibraryUsage.md#gap-jump)验证了含一次负跳变的 600 段最优执行。

**[P2-09 · 相同的指令能否保证是同一辆自车？](docs/Chapter7Remediation.md#p2-09)**　[反例 165](docs/Assumptions.md#projection-165)中两个高阶系统使用同一零输入，各安全层均为正，却分别反推出自车位置 4 和 5。[相容性判据](docs/Chapter7Coverage.md#shared-ego)要求所有邻居在每个时刻还原同一状态。给定自车动力学时，还须验证重构轨迹满足该方程。[独立下游](docs/LibraryUsage.md#shared-ego)在双邻车场景验证了全时间距安全。

**[P2-08 · 输入列首次触零后，下一次何时更新？](docs/Chapter7Remediation.md#p2-08)**　[反例 164](docs/Assumptions.md#restart-164)中系统始终安全，第一列在 $t=1$ 首次触零。按原三值符号重启时，每个 $t>1$ 都满足事件条件，因而没有最早时刻。保留完整双端鲁棒约束后，[只监测第二列](docs/Chapter7Coverage.md#sign-restart)在 $t=3$ 触及位移边界，[采用单位迟滞带](docs/LibraryUsage.md#sign-restart)在 $t=2$ 恢复第一列监测。[两种修正后的时钟](Tests/SignExecution.lean)都覆盖未来半轴，且每段安全。

**[P2-07 · 真实相对阶能否保证严格改善？](docs/Chapter7Remediation.md#p2-07)**　对一般递推层，仅凭真实相对阶无法保证。[反例 163](docs/Assumptions.md#flat-163)中真实与模型完全一致，鲁棒行取等，真实输出在首次触界前已经变负。[规范递推层](docs/Chapter7Coverage.md#highest-tower)的最高阶误差系数恰为真实输出微分。可直接验证其非零，或在相对阶域内点利用光滑性推出非零。见[下游正例](docs/LibraryUsage.md#highest-tower)。

**[P2-06 · 触发后有延迟，怎样保证切换前安全？](docs/Chapter7Remediation.md#p2-06)**　[反例 162](docs/Assumptions.md#late-162)表明，若容差允许迟检，任意统一的正时间容差都可能失效。[提前阈值](docs/Chapter7Coverage.md#sample-guard)同时扣除测量误差、两次检查之间的变化和执行延迟内的变化。[正例](Tests/EarlyStop.lean#L99)在 $1/4$ 秒告警，证明直至 $3/8$ 秒换输入生效时仍然安全。见[下游用法](docs/LibraryUsage.md#sample-guard)。

**[P2-05 · 事件 2 最早何时触发？](docs/Chapter7Remediation.md#p2-05)**　[反例 161](docs/Assumptions.md#rate-161)中速差为 $(3t,0)$，在 $1/3$ 秒首次触界，早于原书估计的 $1/2$ 秒。用[两侧空间常数和速度界](docs/Chapter7Coverage.md#rate-dwell)可证 $1/6$ 秒下界，直接计算时间变化率得到精确下界 $1/3$ 秒。[独立下游](docs/LibraryUsage.md#rate-dwell)验证初始速差非零时要先扣除已用裕量。

**[P2-04 · 为何同步后仍会重复补偿？](docs/Chapter7Remediation.md#p2-04)**　[反例 160](docs/Assumptions.md#drift-160)中，最优指令保持为 $1$，第二次更新后速差落在边界，继续按下一次等号触发则第三次更新后越界。[固定基准重构和单次增量](docs/Chapter7Coverage.md#drift-history)都能在本例恢复严格重启。修正后的第 11 个间隔为 $10/11$。另见[独立下游的切换指令](docs/LibraryUsage.md#drift-history)。

**[P2-03 · 冻结问题的最优指令也使原始代价最小吗？](docs/Chapter7Remediation.md#p2-03)**　[反例 159](docs/Assumptions.md#objective-159)中，两条轨迹均安全且整段无事件。冻结最优控制 $2/5$ 的原始代价为 $13/25$，高于控制 $1/2$ 的 $1/2$。见[代价排序判据](docs/Chapter7Coverage.md#objective-transfer)和[独立下游正例](docs/LibraryUsage.md#objective-transfer)。正例只改 CLF 衰减系数，用全体可行且代价可积的原始控制作比较。

**[P2-02 · 模型 CLF 约束何时等价于沿解不等式？](docs/Chapter7Remediation.md#p2-02)**　[反例 158](docs/Assumptions.md#max-norm-158)中，最大范数平方在起点不可微。代数行允许松弛量 1，模型右导数却要求至少 3。[两种修正](docs/Chapter7Coverage.md#model-clf)分别利用实内积结构和轨迹所经状态的逐点可微性。[独立下游](docs/LibraryUsage.md#model-clf)验证穿过目标的模型解，复用第 2 章的松弛下降估计。

**[P2-01 · 模型有安全输入，真实系统也有吗？](docs/Chapter7Remediation.md#p2-01)**　[反例 157](docs/Assumptions.md#restricted-cubic-157)中，两侧输出同为一阶，模型在边界能达到 $1/4$，真实侧最高只有 $-1/8$。[受限输入迁移判据](docs/Chapter7Coverage.md#boundary-transfer)分开处理允许重选输入和必须使用同一指令的情形。[独立下游](docs/LibraryUsage.md#boundary-transfer)验证保守模型接受的每条指令均通过真实边界检验。

**[P1-04 · 最优换力后能否继续安全执行？](docs/Chapter7Remediation.md#p1-04)**　[反例 156](docs/Assumptions.md#force-jump-156)中，力从 3 换至 5，车距误差的二阶导数幅值达到阈值的两倍。直接要求严格重启后，跟踪问题有下确界却没有最优解。[闭裕量方案](docs/Chapter7Coverage.md#gap-margin)限制换力幅度，保留原代价，并按窗口内可用的制动力核验递归可行性。[独立下游](docs/LibraryUsage.md#gap-margin)用另设参数验证了 600 段采样间安全。

**[P1-03 · 每段都安全，能否一直执行？](docs/Chapter7Remediation.md#p1-03)**　[反例 154](docs/Assumptions.md#optimal-zeno-154)的状态有界，各段输入唯一最优，但重启裕量逐渐消失。[反例 155](docs/Assumptions.md#fixed-escape-155)的模型完全准确，重启裕量统一为 $1/8$，但内部状态在 $t=1$ 逃逸。两者的事件都在有限时间内聚积。[全时执行判据](docs/Chapter7Coverage.md#full-execution)把时钟覆盖与真实解的接续分开证明。见[一阶与二阶下游正例](docs/LibraryUsage.md#full-execution)。

**[P1-02 · 换一个输入，安全搜索域会变吗？](docs/Chapter7Remediation.md#p1-02)**　[反例 153](docs/Assumptions.md#moving-search-153)中，同一候选点的完整第一层为 $1/4+u/2$。取 $u=1$ 时该点在搜索域内，取 $u=-1$ 时在域外。先对[候选输入和监测盒统一核验低层递推](docs/Chapter7Coverage.md#high-uniform)，可为实际保持段提供定理 7.2 所需的一致性证明。[二阶正例](docs/LibraryUsage.md#high-uniform)验证了存在加速度偏差时直到首次触界的安全性。

**[P1-01 · 冻结 QP 的最优指令能否直接执行？](docs/Chapter7Remediation.md#p1-01)**　[反例 152](docs/Assumptions.md#restart-conflict-152)中，唯一最优指令为 1，换指令后速差幅值为 2，已经超过阈值 1。应在求解时[为新指令的速差预留裕量](docs/Chapter7Coverage.md#restart-program)，再核对单段安全条件。[下游正例](integration/Downstream/IntegralDemo/Restart.lean)验证真实增益在 $[3/4,5/4]$ 时，同一指令可安全保持到首次触界。

### 第 7.3 节未知车辆动力学下的 ACC

[式 (7.33)–(7.37) 与图 7.2](docs/Chapter7Coverage.md#acc73)对应 [24 条公开结论](docs/TheoremIndex.md#unknown-acc)。

**20 Hz 测量能否保证连续车距安全？**　[反例 151](docs/Assumptions.md#acc-sampling-151)中，冻结 QP 的唯一最优力在两个采样点均通过检查，25 毫秒时的真实安全余量却为 −2.5 毫米。若连续监测，首次触界会早于 12.5 毫秒。[单段安全定理](docs/TheoremIndex.md#evt-190)要求为量测误差和两次观测间的变化预留裕量。

**下一次还能求解吗？**　[全盒 QP 判据](docs/TheoremIndex.md#evt-186)只保证当前可行。[后继测试](Tests/GapSuccessor.lean#L236)中，本段始终安全，重置后却无可行力。加入制动裕量及实际执行条件后，[递归可行性定理](docs/TheoremIndex.md#evt-192)覆盖最后一次决策。[独立下游](docs/LibraryUsage.md#unknown-acc)给出 30 秒、600 段的确切算例。相关结论使用明确的轨迹和参数条件，图 7.2 的仿真统计另作核查。

### 第 7.2.3 节多智能体事件触发控制

[式 (7.32) 与多智能体安全推广定理](docs/Chapter7Coverage.md#multi-agent)见[定理索引](docs/TheoremIndex.md#multi-agent)和[双邻居下游算例](docs/LibraryUsage.md#multi-agent)。

**变号事件一定有首次时刻吗？**　[反例 150](docs/Assumptions.md#sign-150)中，两台积分器的安全余量为 $t^2+3$，第一列系数为 $2t$。从零起步时，三值符号在任意正时刻都与初始符号不同，因而没有首个正时刻。若连续列在段首非零，[首次符号变化等价于首次触零](docs/TheoremIndex.md#evt-136)。触零后若再次从零起算，同样可能没有最早时刻，见[反例 164](docs/Assumptions.md#restart-164)。

**各自有解就能共同执行吗？**　[双邻居算例](Tests/PairControl.lean#L92)给出该例有共同输入的精确条件 $v\le-1/4$。对一般有界标量输入，[端点判据](docs/TheoremIndex.md#evt-149)同时处理零系数和跨零区间。对满足证书的给定执行，[一阶与高阶推广定理](docs/Chapter7Coverage.md#safety723)允许一个邻居提前触发，也允许同时触发。若要得到整个半轴上的结论，需另验[共同时间覆盖](docs/Chapter7Coverage.md#seven723)。

**每次触发前都安全，能保证全时安全吗？**　[反例 149](docs/Assumptions.md#event-zeno-149)的监测量每次严格起步，鲁棒行严格为正，但首次触界时刻依次为 $1/2,3/4,7/8,\ldots$，所有保持段只覆盖 $[0,1)$。这条执行使用可行指令和零漂移修正，未验证完整 QP 最优性，也不符合式 (7.20) 的累积补偿。

**如何得到全时结论？**　逐段核查共同执行、首次触界和鲁棒安全条件，高阶情形还要检查[低层衔接](docs/Chapter7Coverage.md#restart-multi)。无限次触发时，可用[驻留时间下界的部分和发散](docs/Chapter7Coverage.md#dwell-multi)证明时间覆盖。若触发有限次，还需证明[最后一段永久保持](integration/Downstream/IntegralDemo/EventSequence.lean#L211)时有解、满足安全条件且不再触界。

**两侧输出都是二阶，可以直接消去输入项吗？**　[反例 148](docs/Assumptions.md#mixed-evaluation-148)中，同点计算有 $Db(z)g(z)=0$，混合计算却有 $Db(x(t))g_a(y(t))=t$。在 $t=1$，冻结模型、真实系统和候选增广递推的输入列分别为 1、2、3。两条轨迹保持安全，反例定位的是展开中的消项问题。

**哪些条件足以保证高阶安全？**　先[验证物理递推](docs/Chapter7Coverage.md#chain722)，再取[完整输入列的界](docs/Chapter7Coverage.md#row722)。对给定共同保持解，在递推一致、所有低层初值合规、严格起步和边界严格内指等条件下，已证明直到首次分量触界的闭段安全。[双积分器](integration/Downstream/IntegralDemo/HighHold.lean#L134)在鲁棒行恰好取零时仍通过验证。多段衔接见[定理 7.2 多段版](docs/Chapter7Coverage.md#sequence72)。

**满足式 (7.16) 后，能保持到什么时候？**　[反例 147](docs/Assumptions.md#robust-trigger-147)补齐了[反例 146](docs/Assumptions.md#vector-trigger-146)未涉及的 HOCBF 和极值证书。速差第一分量在 $t=1/2$ 率先触界。若等到整组同时取等的 $t=2$，则真实输出在 $1<t<2$ 已为负。按首次分量触界截断，从安全初值和[严格速差界](docs/Chapter7Coverage.md#boundary721)出发，已证明给定共同解在整个闭段上安全。[一阶多段版](docs/Chapter7Coverage.md#sequence71)另需验证各段可行及时间覆盖。

**怎样减少保守性？**　[备注 7.1](docs/Chapter7Coverage.md#row721)合并三项求最小值，两种下界相等当且仅当三项有共同极小点。[严格改善算例](Tests/JointExtrema.lean#L115)精确给出分项方法多排除的输入区间 $[2,3)$。输入符号未知时，可用[两端线性约束](docs/Chapter7Coverage.md#sign721)同时求解输入和辅助量。

**各坐标的相对阶都相同，安全函数也同阶吗？**　[反例 145](docs/Assumptions.md#coordinate-145)中两个坐标都是一阶，但相减后输入项只在真实系统中抵消。安全输出在真实系统中为二阶，在模型中为一阶。可用[逐行判据](docs/TheoremIndex.md#mdl-008)直接核对，或用[速度集合](docs/TheoremIndex.md#mdl-009)和[仿射输入像](docs/TheoremIndex.md#mdl-010)给出充分条件。

## 历史版本 · 第 6 章自适应控制障碍函数理论库正式发布

**[v0.6.0](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/releases/tag/v0.6.0) 已于 2026 年 12 月 27 日发布。** 标签指向 [`cfd7f5f`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/cfd7f5fd37bd3139ad81dcf95246db8fccc0e0c5)。相对 `v0.5.0` 新增 44 个专题模块、273 条公开定理与引理、27 个编号反例及 24 个下游模块。保留原有 883 条公开声明的编号和类型指纹。参见[发布验证记录](docs/Release.md#v0-6-0)和[第 6 章逐式核查](docs/Chapter6Coverage.md)。

[最终复审报告](docs/第6章_最终复审与版本发布条件核查_271b703.pdf)核查了 [`271b703`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/271b703746604f3d5d997442a294748c5118d6ca)。初审 17 项均已关闭，复审未发现新的 P0、P1 或 P2 问题。[7 项 P3 与两项版本准备](docs/Chapter6Remediation.md#final-review)已随 [PR #67](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/67) 合并。

[路线 10](docs/BookMap.md#step-10) 已完成 **8 / 8**。本章以 [`v0.5.0`](docs/Release.md#v0-5-0) 为稳定基线，覆盖[定义 6.1 与定理 6.1 的条件版](docs/Chapter6Coverage.md#safety)、[严格保持与选权](docs/Chapter6Coverage.md#theorem62)、[第 6.2.2 节与定理 6.3 的条件版](docs/Chapter6Coverage.md#theorem63)、[第 6.2.3 节 ACC 与式 (6.23)](docs/Chapter6Coverage.md#acc-force)、[定义 6.2 与定理 6.4 的条件版](docs/Chapter6Coverage.md#racbf-definition)、[第 6.3.1 节的 RACBF 优化问题](docs/Chapter6Coverage.md#program631)、[第 6.3.2 节的理论比较](docs/Chapter6Coverage.md#projection632)和[第 6.3.3 节的 RACBF 巡航控制](docs/Chapter6Coverage.md#acc633)。正式版共 **198 个专题模块、1156 条公开定理与引理、144 个编号反例**。

### 第 6 章审查与验收

**[第 6 章整改完成](docs/Chapter6Remediation.md#p3-checkpoint)**　[P3-03](docs/Chapter6Remediation.md#p3-03) 将反例编号与登记标题逐项核对。发布准备时又补充了含嵌套方括号的链接及中文编号边界检查。参见[反例清单](docs/Assumptions.md)和[维护规则](docs/TheoremAdmission.md#evidence-checks)。

**[第 6 章 P3-02](docs/Chapter6Remediation.md#p3-02)**　修复四处公式显示，核清 [ADA-004 的七项前提](docs/Chapter6Coverage.md#projection632)。[反例 127 复验](Tests/AdaptiveComparisonPremises.lean)和[独立下游](integration/Downstream/IntegralDemo/AdaptiveProjection.lean)分别验证真包含与相等。PACBF 侧使用正斜率和联合硬域非空，RACBF 侧传入完整证书。

**[第 6 章 P3-01](docs/Chapter6Remediation.md#p3-01)**　核对[图 6.2–6.3](docs/Chapter6Coverage.md#pacbf-figures)与[图 6.8–6.10](docs/Chapter6Coverage.md#racbf-figures)。两组道路图的 road 2 分别为 $0.35$ 和 $0.30$。区分图示 $u/M$ 与车辆净加速度，分别列出正文初值、曲线近似读数与库内参数。[Lean 参数测试](Tests/AdaptiveACCFigures.lean)覆盖两套道路编号、权重、扰动及增益选择。

**[第 6 章 P2-10](docs/Chapter6Remediation.md#p2-10)**　[反例 144](docs/Assumptions.md#racbf-144) 的起点有最优解。同一允许扰动下，所有可行控制保持 $0.1$ 秒后，双链低层条件仍严格合格，下一次 QP 却无解。已证明[余量变化率判据和可延续子域](docs/Chapter6Coverage.md#racbf-exit)，验证[独立下游](docs/LibraryUsage.md#racbf-exit)。见 [P2-07 至 P2-10 联合验收](docs/Chapter6Remediation.md#p2-exit-checkpoint)。

**[第 6 章 P2-09](docs/Chapter6Remediation.md#p2-09)**　[反例 143](docs/Assumptions.md#racbf-143) 的主链和辅助链四个低层值均严格为正，全幅扰动预算下的冻结 QP 仍无解。对同增益 ACC 模型，已证明[全域冻结可行性的充要条件](docs/Chapter6Coverage.md#racbf-threshold)。制动系数 $0.23$ 能覆盖名义和半幅预算下的全部合格状态，不能覆盖全幅预算。见[三组临界力盒](Tests/RACBFThreshold.lean#L42)及[独立下游](docs/LibraryUsage.md#racbf-threshold)。

**[第 6 章 P2-08](docs/Chapter6Remediation.md#p2-08)**　[反例 142](docs/Assumptions.md#adaptive-142) 在同一二阶系统上比较 PACBF 和 RACBF。末权系数为零时，保留任一非负末权即可保持物理投影。若另限动态辅助输入 $\nu\le M$，两投影在 $M=4$ 时相等，PACBF 在 $M\ge8$ 时才覆盖整个物理盒。见[零斜率消元与包含判据](docs/Chapter6Coverage.md#adaptive-boundary)和[独立下游](docs/LibraryUsage.md#adaptive-boundary)。

**[第 6 章 P2-07](docs/Chapter6Remediation.md#p2-07)**　[反例 140](docs/Assumptions.md#pacbf-140) 说明端点递归可能漏掉越界路径。[反例 141](docs/Assumptions.md#pacbf-141) 说明同一物理力下，改变辅助输入会使实际主行立即失效。新增[执行分支覆盖与硬指令一致性定理](docs/Chapter6Coverage.md#execution)，回归[原策略及预留裕量策略各 300 段](Tests/PACBFCommand.lean#L115)，并在[独立下游](docs/LibraryUsage.md#execution)验证同端点、不同路径和非零辅助输入。

**[第 6 章 P2-06](docs/Chapter6Remediation.md#p2-06)**　[反例 139](docs/Assumptions.md#racbf-139) 的 RACBF-QP 在联合安全域处处有唯一最优决策，两个最优输入在严格内点仍不满足局部 Lipschitz 条件。[单半空间投影定理](docs/Chapter6Coverage.md#racbf-feedback)给出了充分条件。[正例](Tests/RACBFFeedback.lean#L284)和[独立下游](docs/LibraryUsage.md#racbf-feedback)分别检验二维矩形上的统一常数及主约束切换。参见 [P2-04 至 P2-06 联合验收](docs/Chapter6Remediation.md#p2-feedback-checkpoint)。

**[第 6 章 P2-05](docs/Chapter6Remediation.md#p2-05)**　[反例 138](docs/Assumptions.md#pacbf-138) 表明，在负方向辅助通道上直接保留线性罚项，两个冻结目标都可能无下界。已证明[最优解存在的充分条件](docs/Chapter6Coverage.md#pacbf-attainment)，允许末项权重 $Q=0$。[独立下游](docs/LibraryUsage.md#pacbf-attainment)验证原问题的非空可行子水平集均不紧时，仍能取到最优值 $7/64$。

**[第 6 章 P2-04](docs/Chapter6Remediation.md#p2-04)**　[反例 136](docs/Assumptions.md#pacbf-136) 中，跟踪误差和松弛恒为零、所有辅助行严格通过，位置仍在 4 与 6 之间振荡。[反例 137](docs/Assumptions.md#racbf-137) 的初始代数残差为 1，沿轨迹的实际右导残差为 3。已证明[平方可微时的沿解不等式与稳定增益下的四坐标收敛](docs/Chapter6Coverage.md#tracking-convergence)，并在[独立下游](docs/LibraryUsage.md#tracking-convergence)核验相异速率与两类逐时最小松弛。

**[第 6 章 P2-03](docs/Chapter6Remediation.md#p2-03)**　[反例 135](docs/Assumptions.md#pacbf-135) 中，大目标最优控制始终取下界，小目标首步最优命令保持一秒后已无可行后继。逐时重求解存在短时解，却不能运行到两秒。放弃最优性后仍有全时安全策略。新增[目标调整与递归可行性](docs/Chapter6Coverage.md#pacbf-retarget)定理，证明任意有限步内的两目标任意切换与相应共同可延续域的等价性。[独立下游](docs/LibraryUsage.md#pacbf-retarget)验证后继不同仍可切换的情形。三项整改见[联合验收](docs/Chapter6Remediation.md#p2-checkpoint)。

**[第 6 章 P2-02](docs/Chapter6Remediation.md#p2-02)**　[反例 134](docs/Assumptions.md#racbf-134) 的 RACBF 反馈全局 Lipschitz，两条约束在所有状态均成立，但从 $(2,1)$ 出发的解在 $\log 2$ 时逃逸。对该闭环，全时联合安全解存在当且仅当 $0\le r_0\le x_0\le1$。[PACBF 与 RACBF 全时安全解](docs/Chapter6Coverage.md#adaptive-existence)给出三组充分条件及[独立下游调用](docs/LibraryUsage.md#adaptive-existence)。

**[第 6 章 P2-01](docs/Chapter6Remediation.md#p2-01)**　在完整主辅初值、证书和正则性等条件下，[物理安全过程投影定理](docs/TheoremIndex.md#pacbf-105)将给定 PACBF 增广可行过程投影为原问题的可行过程。[反例 133](docs/Assumptions.md#pacbf-133)与[下游二阶正例](docs/LibraryUsage.md#pacbf-process)使用相同的时变输入盒和跟踪目标，两者末行均恒为零，初始速度不同使一级初值与安全结论不同。

**[第 6 章四项 P1 整改](docs/Chapter6Remediation.md#p1-checkpoint)**　[P1-04](docs/Chapter6Remediation.md#p1-04) 验证[反例 132](docs/Assumptions.md#racbf-132)。在主增益修正为 0.12 的 RACBF 全幅扰动模型中，唯一最优输入对从采样后立即违反辅助硬约束，整段物理安全和重选可行性仍成立。[两行联合保持](docs/Chapter6Coverage.md#joint-hold)给出整段共用辅助输入的充要条件，分别验证双裕量最优命令的首段安全与备用反馈的任意有限步安全。

**[P1-03 · PACBF 最优命令的采样间检验](docs/Chapter6Remediation.md#p1-03)**　[反例 131](docs/Assumptions.md#pacbf-131) 验证了车辆初始 QP 的唯一最优命令。在允许扰动下保持命令，鲁棒主行立即变负，整段净间距仍至少为 89.1 m，且每个时刻重新选取决策仍可行。[首段最小裕量](docs/Chapter6Coverage.md#hold-margin)严格为正且不超过 225/971，取 1/4 时原主行保持严格正值。另证[备用反馈](Examples/PACBFHoldBackup.lean)从初态可安全执行任意有限步。

**[P1-02 · 定理 6.3 的采样激活](docs/Chapter6Remediation.md#p1-02)**　[反例 130](docs/Assumptions.md#pacbf-130) 中实际行和上确界均在第 1 秒首次采样取零，保持唯一最优指令任意正时长都会使下一程序无解。本例只需在该点补入一个输入条件，就能[恢复任意有限步递归可行性](Examples/PACBFSampledContinuation.lean)。另已证明一般的[有限步递归可行充要条件](docs/Chapter6Coverage.md#sampled-recursion)。连续时间首次取等与采样网格上的首次取等须分开检验。

[第 6 章只读审查报告](docs/第6章_自适应控制障碍函数理论库只读审查报告_92558e0.pdf)已由 [PR #61](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/61) 合入主分支。[首项整改 P1-01](docs/Chapter6Remediation.md#p1-01) 区分定义 6.1 的主链交集和包含全部辅助条件的安全集。[反例 129](docs/Assumptions.md#pacbf-129) 表明，固定恒等增益时，受限域证书可能成立而主链全域证书失败。例 6.2 在改选第一主增益后仍有[存在型证书](docs/Chapter6Coverage.md#pacbf-safe-domain)。

**[RACBF 巡航控制](docs/Chapter6Coverage.md#acc633)**　[反例 128](docs/Assumptions.md#racbf-128)给出持续 30 秒的安全物理轨迹，初始 RACBF-QP 却无解。在原书初态，取全幅扰动并将第一主增益从 0.1 调为 0.12，[指定反馈](docs/Chapter6Coverage.md#execution633)在四种固定路面及制动能力下降时均能完成 300 步，采样间车距至少 13 米。另验证了[辅助状态连续变化的 300 步轨迹](Tests/RACBFMoving.lean#L86)。常值辅助反馈在起点[有更便宜的可行替代](Tests/RACBFExecution.lean#L101)。[任意最优命令的递归安全](docs/Chapter6Coverage.md#optimal633)另有整段执行条件。

**[PACBF 与 RACBF 的比较](docs/Chapter6Coverage.md#projection632)**　在[反例 127](docs/Assumptions.md#adaptive-127)中，末罚权无上限时 PACBF 接受更多输入，另加上限后包含方向可能反转。[整段比较](docs/Chapter6Coverage.md#trajectory632)说明了固定增益与时变罚权的差别。[同一收缩输入盒](docs/Chapter6Coverage.md#recursion632)中，两种方法的最优保持都[恰能完成前三步](Tests/AdaptiveSimulation.lean#L243)。另有[决策维数判据](docs/Chapter6Coverage.md#dimension632)和[一阶混合模型](docs/Chapter6Coverage.md#hybrid632)。

**[式 (6.31)–(6.33)](docs/Chapter6Coverage.md#tracking631)**　[逐点可行、QP 结构及最优解实取](docs/Chapter6Coverage.md#geometry631)分别给出判据。[反例 126](docs/Assumptions.md#racbf-126)中，每个可行点都有唯一最优解，沿逐点最优执行却不能完成整个时域。对该例，严格递增网格从零起算，末点不超过 $3/4$ 恰好是[递归可行](docs/Chapter6Coverage.md#recursion631)的条件。另验[目标选择](docs/Chapter6Coverage.md#target631)、[含噪安全](docs/Chapter6Coverage.md#noise631)和[下游积分最优正例](docs/LibraryUsage.md#racbf-qp)。

**[RACBF 与定理 6.4](docs/Chapter6Coverage.md#racbf-safety)**　沿同一条增广解，主链初值及执行条件保证 $b-r$ 的高阶交集保持不变。要推出 $b\ge r\ge0$，可补齐辅助链初值，或独立证明 $r$ 全程非负。[反例 125](docs/Assumptions.md#racbf-125) 在主链始终严格合格时仍可使物理输出变负。[备注 6.4 的检验](docs/Chapter6Coverage.md#racbf-adapt)给出辅助输入消元判据。

**[时变力界下的 ACC](docs/Chapter6Coverage.md#acc-policy)**　[反例 124](docs/Assumptions.md#pacbf-124) 中，起点可行的制动力在任意正时刻失效。对容纳指定力区间的道路，给出了[一条可行策略](Examples/PACBFPolicy.lean)。在两个通道逐段连续、幅值分别不超过 2 m/s 和 0.45 m/s² 的扰动下，已验证 [300 段共 30 秒](Tests/PACBFACC.lean)的输入合法性、车距安全和末端可行性。该结论只适用于所证策略。[有限时间恢复](docs/Chapter6Coverage.md#acc-recovery)需要累计加权残差补足初始缺口。

**[PACBF-QP](docs/LibraryUsage.md#pacbf-qp)**　给出逐点可行的充要条件、保持区间的安全性和有限步递归定理。[反例 122](docs/Assumptions.md#pacbf-122) 验证首步唯一最优且两行取等，后继仍可无解。[反例 123](docs/Assumptions.md#pacbf-123) 检验调小目标后两节点可行性是否保持。

[反例 119–121](docs/Assumptions.md#pacbf-119) 分别检验有限时间触零、全时罚权无统一上界和缺少主链高阶初值。对[例 6.2](docs/Chapter6Coverage.md#sacc62) 的给定标称物理解，已证明闭段严格车距与存在一条满足动力学及式 (6.15) 的辅助轨迹之间的等价关系。见[下游调用](docs/LibraryUsage.md#pacbf-strict)。

[反例 118](docs/Assumptions.md#pacbf-118) 表明辅助罚权初值严格为正仍可能越界。定理要求核对辅助高阶初值、实际联合控制和递推导数。在这些条件以及增益符号等假设下，罚权可以触零。[式 (6.12)–(6.14) 核查](docs/Chapter6Coverage.md#rows)区分了真实末行、展开行与同增益下省略末权重的读法。

<a id="chapter5-learning"></a>

## 历史版本 · 第 5 章机器学习与可行性理论库正式发布

**[v0.5.0](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/releases/tag/v0.5.0) 已于 2026 年 12 月 24 日发布。** 标签指向 [`1b80410`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/1b80410d2423545b8bee7b10859a8435a62dcf09)。本版新增 38 个专题模块、304 条公开定理与引理和 36 个编号反例，覆盖参数搜索、学习分类、增广 QP、反馈训练与机器人控制案例。详见[第 5 章逐式覆盖表](docs/Chapter5Coverage.md)、[下游引用](docs/LibraryUsage.md#public-dependency)与[发布验证记录](docs/Release.md#v0-5-0)。

[最终复审报告](docs/第5章_最终复审与版本发布条件核查_9a9d00c.pdf)核查了 [`9a9d00c`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/9a9d00c78ce0a5682b7bbe96e141c13878a6cefd)。初审 17 项全部关闭，复审未发现新的 P0、P1 或 P2 问题。[7 项 P3 与两项版本准备](docs/Chapter5Remediation.md#final-review)已落实。

### 第 5 章审查与验收

第 5 章从 [v0.4.0](docs/Release.md#v0-4-0) 开始开发。[第 5 章只读审查报告](docs/第5章_机器学习与可行性理论库只读审查报告_7fd4b10.pdf)已随 [PR #44](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/44) 合并，[6fa3d86 的主分支验证](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/51101047843)通过。原书清单 **4/4** 与[审查整改 **17/17**](docs/Chapter5Remediation.md) 分别计数。[P1 已完成 **4/4**](docs/Chapter5Remediation.md#joint-p1)，涵盖回放选解、判定深度、停止指标和采样执行。[前三项 P2](docs/Chapter5Remediation.md#joint-p2-01-03)已合并至 [0a3598e](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/0a3598e701766fe1b2ad2b396fd16a64ec6c91a8)。在此基线上完成 [P2-04](docs/Chapter5Remediation.md#p2-04)、[P2-05](docs/Chapter5Remediation.md#p2-05) 和 [P2-06](docs/Chapter5Remediation.md#p2-06)，见[三项联合验收](docs/Chapter5Remediation.md#joint-p2-04-06)。该批次已合并至 [6d7a04e](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/6d7a04ea8ac737682d138d74b54bf06b0bd9ab07)。在此基础上完成 [P2-07](docs/Chapter5Remediation.md#p2-07)、[P2-08](docs/Chapter5Remediation.md#p2-08)、[P2-09](docs/Chapter5Remediation.md#p2-09) 和 [P2-10](docs/Chapter5Remediation.md#p2-10)，[P2 联合验收](docs/Chapter5Remediation.md#joint-p2-07-10)后进度 **10/10**。该版发布时共 **154 个专题模块、883 条公开定理与引理、117 个编号反例**。

**[三项 P3 联合验收](docs/Chapter5Remediation.md#joint-p3)**　完成章节双向链接检查、采样评分与固定罚权的适用范围核验，以及[实验数据与复杂度复核](docs/Chapter5Coverage.md#experiment-evidence)。第 5 章初审的 17 项整改已在 `9a9d00c` 全部完成。

- **准确率更高，优化结果是否更好？**　[反例 117](docs/Assumptions.md#table-117)核验表 5.1 的两列，分类准确率由 0.966 升至 0.970，优于 GD 的比例由 0.288 降至 0.266。
- **表 5.3 的失败数是多少？**　若 100000 是保留样本数，逐行调用符合深度 60 的规则，且不可行率恰为 0.0004，则[失败数在 2345 至 2400 之间](docs/Chapter5Coverage.md#failure-counts)。仅凭这些计数条件，区间内每个整数都可能。若 100000 指调用次数，答案不同。

**[P3-02 本地验收](docs/Chapter5Remediation.md#p3-02)**　[反例 116](docs/Assumptions.md#score-116)中，一条可行且安全的制动轨迹得到分数 1，同一起点的所有最优回放都没有采样评分。[LEARN-038](docs/TheoremIndex.md#learn-038)只读取给定试验。新增 9 条定理，说明如何[核验首次取等的最优决策及保持段](docs/LibraryUsage.md#score-evidence)，并比较[式 (5.3) 的固定非负罚权](docs/Chapter5Coverage.md#score-evidence)。

**[P3-01 本地验收](docs/Chapter5Remediation.md#p3-01)**　以 `32ce31d` 为基线，新增[章节清单](docs/TheoremChapters.tsv)。九组删链与恢复试验均通过。独立复验第 5 章全部 295 个编号时，每一次同时删除来源与回链都能定位到缺失编号。见[入库维护规则](docs/TheoremAdmission.md#chapter-membership)。

- **两次回放都成功，为什么少走了 4.35 米？**　[反例 115](docs/Assumptions.md#cap-115)中，原始与增广 QP 都完成 60 步，全程安全。加入人工学习约束后，六秒行程从 9 米降到约 4.655 米。Lean 证明每步最优决策唯一，并给出[限制行程损失的斜率选择](docs/Chapter5Coverage.md#braking-loss)和[独立下游算例](docs/LibraryUsage.md#braking-loss)。

- **分别能避开两个圆盘，就能找到同一个控制吗？**　[反例 114](docs/Assumptions.md#pair-114)中，两盘各自都有最优解，却需要相反的转向才能满足各自的硬约束。联合 QP 在首次调用就无解。同一起点仍能[安全制动并保持六秒](Examples/RobotDiskPairBrake.lean#L157)，两盘最小净空均超过 0.133 米。参见[冲突区间和修正条件](docs/Chapter5Coverage.md#opposed-rows)及[下游示例](docs/LibraryUsage.md#opposed-rows)。

- **同类障碍换位置后，能直接复用学习模型吗？**　[反例 113](docs/Assumptions.md#translated-113)中，两个分类器都精确识别原 QP 的可行域。平移 2 后，原来可行的增广 QP 在对应位置却无解。需要比较[学习行在原可行域内的共同输入](docs/Chapter5Coverage.md#translated-replay)。[独立下游](docs/LibraryUsage.md#translated-replay)展示怎样迁移最优回放、首次失败及两轮训练。
- **两轮反馈训练停止，未抽到的点也可行吗？**　[反例 112](docs/Assumptions.md#feedback-112)从空模型出发，首轮失败率 $1/3$ 恰等于阈值，训练得到 $H=x-1$。次轮只对 2 和 3 求解，零失败后首次停止。分类器在全域精确识别原 QP，但增广 QP 在 $[1,2)$ 上失败。见[两轮逐项核查](docs/Chapter5Coverage.md#feedback-rounds)和[覆盖与余量的用法](docs/LibraryUsage.md#feedback-rounds)。
- **多条约束能否同时满足？**　[多行物理计划](docs/Chapter5Coverage.md#joint-restarts)要求同一条轨迹和同一个输入满足全部约束。[反例 111](docs/Assumptions.md#joint-111) 给出精确阈值。从 $(1/2,1/2)$ 出发，半秒安全计划存在，但对每条这样的计划，任意正时刻都无法重新规划完整半秒。
- **哪些轨迹可以持续重启？**　[双圆盘制动轨迹](Tests/RobotRows.lean#L119)在任一非负时刻都能从当前状态重新规划六秒，同时满足两盘及速度上下界。[独立下游](docs/LibraryUsage.md#joint-restarts)则对二阶系统的整个非负象限证明逐时重启。
- **连续分数能精确识别可行域吗？**　在伪度量空间上取恒等特征，以 $H\ge0$ 为接受条件，[充要条件](docs/Chapter5Coverage.md#continuous-labels)是可行域在比较域内相对闭。[反例 110](docs/Assumptions.md#half-open-110) 的一秒可行域为 $[0,1)$。全域连续分数若接受全部可行点，就会误收 $1$。
- **缩小接受域能保证执行吗？**　光滑分数 $x(a-x)$ 接受 $[0,a]$，其中 $0<a<1$。所有接受点都有计划，但上界处没有输入能满足一阶保持条件。[下游示例](docs/LibraryUsage.md#continuous-labels)还说明了更换特征对连续分类的影响。
- **每个可行起点都有解吗？**　[反例 109](docs/Assumptions.md#escape-109)中，输入 1 能保持任意非负初态。换成零反馈后没有全局解，沿所有全局解的条件却自动成立。[域内存在判据](docs/TheoremIndex.md#feas-120)明确了这项额外要求。
- **二阶情形如何得到可重启的轨迹？**　[独立下游](docs/LibraryUsage.md#global-restarts)从任意 $q_0\ge0$ 和 $v_0\in\mathbb R$ 出发，直接调用定理 5.1，得到每个未来时刻的新计划。也可[拼接局部解段](docs/Chapter5Coverage.md#global-restarts)，拼接步长不必等于计划时长。

- **参数合法仍可能缺少高阶导数**　[反例 108](docs/Assumptions.md#power-108)中，三阶系统通过初值检查且有安全的最优回放。首层指数 $3/2$ 使第二层在起点无有限右导数。改用线性增益后，[同一系统通过正则性检查](Tests/PowerChain.lean#L167)。
- **怎样把末行解释为真实导数**　按剩余求导次数检查每层增益，并单独核对低阶输入项。[补充条件与机器人算例](docs/Chapter5Coverage.md#power-regularity) · [下游复用](docs/LibraryUsage.md#power-regularity) · [定理索引](docs/TheoremIndex.md#learn-200)
- **实测为零时是否必须停止**　[反例 107](docs/Assumptions.md#priority-107)给出同一条零割线，旧关系既允许保留 $(3,1)$，也允许更新至 $(2,0)$。[严格运行](docs/Chapter5Coverage.md#search-priority)规定全缺跳过、实测零优先停止，只有非零估计才进入方向优化。
- **回退后仍需复验**　引导候选越域或回放失败时，去掉分类器约束重解原方向问题。两条路径均核对新参数、实际回放及评分。[九种诊断](docs/TheoremIndex.md#learn-179) · [回退正反例](Tests/SearchRetry.lean) · [下游调用](docs/LibraryUsage.md#search-priority)
- **首次激活评分可以跳跃**　[反例 106](docs/Assumptions.md#score-106)将反例 82 推广至整个参数区间。每步最优决策唯一，网格评分在左端点从 2 跳到 1，连续观测的评分却为 $1/p$。在时刻 2，区间内[任意更大的增益](Tests/ActivationScore.lean#L177)都会使连续评分降低，同时使实际可行输入集严格缩小。
- **何时能对评分求导**　先固定试验和观测规则。网格上核验首触索引局部固定及余量可微，连续观测下检查时间横截和更早零点的排除。[条件与推导](docs/Chapter5Coverage.md#score-derivative) · [真实评分与代理目标](docs/LibraryUsage.md#score-derivative) · [定理索引](docs/TheoremIndex.md#learn-164)
- **唯一最优输入也可能在下一拍失效**　[反例 105](docs/Assumptions.md#hold-105)中，物理与学习约束在起点均成立。保持该输入 0.1 秒，状态在 0.04 秒后越界，超过 0.08 秒再求解时已无可行输入。
- **怎样保证有限多步安全**　对每段分别估计两类约束的损失。在[共同输入、最优值可达与局部延拓等条件](docs/Chapter5Coverage.md#augmented-hold)下，已证明存在 $N$ 段安全执行，含终点的 $N+1$ 个采样点均有最优解。[任意窗口保证](docs/TheoremIndex.md#learn-161) · [存在性](docs/TheoremIndex.md#learn-163) · [下游 60 段调用](docs/LibraryUsage.md#augmented-hold)
- **达到停止阈值仍可全批失败**　[反例 104](docs/Assumptions.md#rate-104)中，双盘机器人第 60 次或第 61 次调用首次无解。按调用次数计算的不可行率低于 2%，保留样本却全部失败，首轮停止时还没有训练模型。
- **如何控制保留样本失败率**　保留原书规则，另证[两种失败率的精确界](docs/TheoremIndex.md#learn-145)。若目标是 $f<\delta$，可预先把阈值设为 $\delta/H$，也可在计数完成后按 $\delta N/Q$ 作等价检验。[证明](docs/Chapter5Coverage.md#stopping-rate) · [使用方法](docs/LibraryUsage.md#stopping-rate) · [当前模型条件](docs/TheoremIndex.md#learn-153)
- **何时只查一次**　在非空规则域、正深度及同一孤立障碍下，单步与完整窗口的正路径存在性逐点等价，[当且仅当](docs/TheoremIndex.md#learn-135)有一个完整正见证或首步全域失败。[证明与对照](docs/Chapter5Coverage.md#regular-depth) · [调用方法](docs/LibraryUsage.md#regular-depth)
- **规则性本身不够**　[反例 103](docs/Assumptions.md#depth-103)在 $[1,5/4]$ 上物理可行，首步全部通过。任意最优首段后的第二次 QP 均不可行，最大硬约束余量不超过 $-1/16$。两步判定恒假，因此该域仍满足规则性。
- **选解影响标签**　[反例 102](docs/Assumptions.md#choice-102)从同一初态出发，两个首步最优输入使第二次判定一正一负。深度 2 时两条记录都调用 2 次。深度 3 时两条记录同为负，分别调用 2 次和 3 次。
- **可复用条件**　[Learning.ReplayChoice](ILeanSafeAutonomyCBF/Learning/ReplayChoice.lean)在同一规则下，分别验证[物理输入唯一性和回放延拓](docs/Chapter5Coverage.md#replay-choice)。[独立下游](integration/Downstream/IntegralDemo/ReplayChoice.lean#L46)验证原始和增广 60 次判定。见[使用方法](docs/LibraryUsage.md#replay-choice)和[新增定理](docs/TheoremIndex.md#learn-117)。

### 已完成的双圆盘案例

- **几何与非规则性**　[两个圆心](docs/Chapter5Coverage.md#composite)相距 $9\sqrt{2}$ 米。沿用原书半径时，实体圆盘分离，安全距离对应的禁入区重叠。两个起点均有六秒安全轨迹，原始 QP 却分别通过 60 次和仅通过 1 次判定。
- **窗口边界**　[反例 97 加强版](Tests/Counterexamples/RobotDeadline.lean)更换起点后恰好能完成 60 个最优保持段，第 61 次无解。[反例 100](docs/Assumptions.md#stationary-100)从另一起点出发，任意多次最优求解均可行，机器人却始终停在距目标 30 米处。
- **学习约束**　[反例 101](docs/Assumptions.md#conservative-101)中，构造的分数正确拟合两个起点的标签，加入学习行仍可能增加最优代价或排除所有输入。[图表核对](docs/Chapter5Coverage.md#table53)列出原书报告值和验证范围。
- **如何复用**　[独立下游](integration/Downstream/IntegralDemo/Horizon.lean) · [窗口与进展条件](docs/LibraryUsage.md#composite) · [增广 QP 与反馈标签](docs/LibraryUsage.md#augmented) · [定理 5.1 条件版](docs/Chapter5Coverage.md#theorem51) · [参数搜索](docs/LibraryUsage.md#learning)。

<a id="chapter4-review"></a>

## 历史版本 · 第 4 章可行性保证理论库正式发布

**[v0.4.0](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/releases/tag/v0.4.0) 已于 2026 年 12 月 19 日发布。** 附注标签指向 [`2027c3f`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/2027c3f10c8523db4437c9fc71184c00d9484672)。本版在第 2、3 章的基础上新增 35 个专题模块、197 条公开定理与引理和 24 个编号反例，覆盖罚权、共同控制、整段轨迹存在性、高阶约束与 ACC 采样执行。可查阅[逐式覆盖表](docs/Chapter4Coverage.md)、[定理索引](docs/TheoremIndex.md)及[下游配置](docs/LibraryUsage.md#public-dependency)。

[最终复审报告（PDF）](docs/第4章_最终复审与版本发布条件核查_6f3184f.pdf)以 [`6f3184f`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/6f3184f6f27cce64229952a45ec11fbfea114b98) 为基线。原有 15 项整改均通过，未发现新增 P0、P1 或 P2 问题。[四项 P3 与两项版本准备](docs/Chapter4Remediation.md#final-review)已落实。[发布验证记录](docs/Release.md#v0-4-0)列出主分支 CI、只读预检、标签 CI 与独立下游验证结果。

[第 4 章路线](docs/BookMap.md#step-9)完成 **3 / 3**，[初审整改](docs/Chapter4Remediation.md)已验收 **15 / 15**。[只读审查报告](docs/第4章_可行性保证理论库只读审查报告_5d70dc5.pdf)以 `5d70dc5` 为基线，经 [PR #33](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/33) 合并至 `836dd73`，[主分支验证](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50350079086)通过。该检查点仅归档报告。

**[P3-03 · 文档与架构持续检查](docs/Chapter4Remediation.md#p3-03)**　[检查程序](scripts/check_evidence.py)核对定理来源回链、Lean 声明位置和实际模块依赖。除原有的缺失回链、错移声明行与改接依赖外，现也能检出来源与回链同时缺失。[三项 P3 联合验收](docs/Chapter4Remediation.md#p3-final)完成，第 4 章初审的 15 项整改全部通过本地验证。

**[P3-02 · 图 4.8 的纵轴单位](docs/Chapter4Remediation.md#p3-02)**　表 4.1 的最大推进力为 6474.6 N，对应 $u/M=3.924$ m/s² 和 $u/(Mg)=0.4$。图中虚线约在 $\pm0.4$，与重力倍数相符，实际绘图变量仍待确认。见[换算证明与图面核查](docs/Chapter4Coverage.md#acc-units)和[四种误判](docs/Assumptions.md#acc-unit-checks)。

**[P3-01 · 有限时域内的后继求解](docs/Chapter4Remediation.md#p3-01)**　同一条首段轨迹在 $t=2$ 到达 $x=-1$，QP 无解。[两秒算例](Tests/FeasibilityHorizon.lean#L91)在此结束，[四秒算例](Tests/FeasibilityHorizon.lean#L134)则必须为 $[2,4)$ 求解，无法接续。参阅[时间条件与适用范围](docs/Chapter4Coverage.md#finite-horizon)。

**[P2-09 · 逐点 QP 与积分代价](docs/Chapter4Remediation.md#p2-09)**　同一初态和 0.1 秒时域下，首步 QP 唯一最优力为 6474.6 N，实际加速度平方积分至少为 1.51321。恒力 39.1 N 的积分为零。[反例 81](docs/Assumptions.md#acc-cost-81)限定在不计松弛和终端代价的纯积分上。[后四项 P2 联合验收](docs/Chapter4Remediation.md#p2-final)覆盖反例 77–81。

**[P2-08 · 式 (4.38) 的制动距离与下一步可行性](docs/Chapter4Remediation.md#p2-08)**　[反例 80](docs/Assumptions.md#stopping-hold-80) 从制动距离集内出发。单独用制动行时，唯一最优推进力保持 0.1 秒后，普通车距仍合格，下一步却无合法输入。[缩短至 0.05 秒或改用阻力补偿](docs/Chapter4Coverage.md#stopping-hold)均能保住这一段的可行性。该例采用自选初态，未据此推断图 4.8 的失效原因。

**[P2-07 · 式 (4.37) 与目标速度触达](docs/Chapter4Remediation.md#p2-07)**　同一组车辆参数和初态下，连续补偿控制可在 12 秒时达到 24 m/s。逐次最优、每 0.1 秒更新的物理 QP 在每个有限时刻均低于目标速度。[反例 79](docs/Assumptions.md#optimal-target-79)给出两种控制的对照，[误差下界](docs/Chapter4Coverage.md#optimal-target)覆盖切换时刻和采样间。见[有限前缀调用](docs/LibraryUsage.md#optimal-target)。

**[P2-06 · 例 4.4 的证书范围](docs/Chapter4Remediation.md#p2-06)**　[反例 77](docs/Assumptions.md#acc-boundary-77)中，辅助障碍全域一阶，边界却无可行输入。[反例 78](docs/Assumptions.md#acc-degree-78)中，精确裕度在可行域内部失去一阶相对阶。对正速、车距不限的域，[两种辅助证书各自的充要条件](docs/Chapter4Coverage.md#acc-certificate)是每个允许速度满足 $r+\varphi\ge0$。[共同制动正例](Tests/ACCRestricted.lean#L46)验证同一输入满足四行，并得到局部安全解。参阅[调用方法](docs/LibraryUsage.md#acc-certificate)。

**[P2-05 · 直接残差何时改变可行域](docs/Chapter4Remediation.md#p2-05)**　对所选二阶系统，[式 (4.27) 直接分支](docs/Chapter4Coverage.md#direct-residual)在 $-1/2\le x+v\le1$ 时恰有可行输入，并可构造整段有限代价轨迹。$x+v>1/4$ 时可行域严格缩小。[反例 76](docs/Assumptions.md#direct-residual-76)给出原行和辅助行共同可行、直接行与物理输入界冲突的初态。参见[使用指南](docs/LibraryUsage.md#direct-residual)和[P2-01 至 P2-05 联合验收](docs/Chapter4Remediation.md#p2-first)。

**[P2-04 · 切换前的执行与终点可行性](docs/Chapter4Remediation.md#p2-04)**　[两条路线](docs/Chapter4Coverage.md#hold-endpoint)分别由行值比较和左极限得到终点合法见证。只在 $[a,d)$ 检查控制即可，所需初值和连续性条件见[使用指南](docs/LibraryUsage.md#hold-endpoint)。[反例 75](docs/Assumptions.md#endpoint-switch-75)说明切换时仍有可行输入，新命令却可能违反约束。

**[P2-03 · 指定时长、输入和实际轨迹的保持证书](docs/Chapter4Remediation.md#p2-03)**　[反例 74](docs/Assumptions.md#rotation-hold-74)中，静止和旋转一周具有相同端点与时长，旋转轨迹在半程越界。即使固定输入，改变时长也可能回到同一终点。[新接口](docs/LibraryUsage.md#certified-hold)可直接核验实际保持段，也可由同初态、同命令、同时长的局部证书和解唯一性恢复实际证书。见[一阶与高阶 QP 验证](Tests/CertifiedHoldQP.lean)。

**[P2-02 · 输入系数变号时的可行性保持](docs/Chapter4Remediation.md#p2-02)**　已在 `0aa3c6a` 和 P2-01 本地成果上完成验证。[新定理](docs/Chapter4Coverage.md#lower-bound)允许每个状态使用不同的合法输入证明下界，沿实际解仅对下界求导。[反例 63 的二次下界证明](Tests/LowerBoundCrossing.lean#L100)表明，精确裕度在零点不可微，两条光滑下界都能跨过该点证明可行性。[反例 73](docs/Assumptions.md#lower-initial-73)说明只检查原行初始可行仍不够。参阅[调用方式](docs/LibraryUsage.md#lower-bound)。

**[P2-01 · 候选函数的定义域与延拓](docs/Chapter4Remediation.md#p2-01)**　以 [`0aa3c6a`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/0aa3c6a4efb13cd264fcabe4dfec4a6b5d35ac5d) 为基线完成本地验收。新增[局部判据与延拓证书](docs/LibraryUsage.md#candidate-domain)，保留原有接口。[反例 65 的限制版本](docs/Assumptions.md#restricted-65)检验域外输入依赖。[反例 72](docs/Assumptions.md#candidate-extension-72)证明单点域内同值的光滑延拓可以给出不同的候选约束。何时可安全替换见[行相等判据](docs/Chapter4Coverage.md#candidate-domain)。

**[P1-03 · 最优采样与安全](docs/Chapter4Remediation.md#p1-03)**　对表 4.1 初态及含候选行的物理 QP，已证明[五组增益](Tests/ACCOptimalExecution.lean#L63)下每隔 0.1 秒重新求解可无限继续，所有采样间时刻均保持车距和高阶安全。证明覆盖 $1/2\le p_1\le4$、$1\le p_2\le4$。[反例 71](docs/Assumptions.md#hold-conservative-71)表明安全的最优力也可能被保守检查拒绝。参见[数学推导](docs/Chapter4Coverage.md#optimal-holds)和[调用示例](docs/LibraryUsage.md#optimal-holds)。

**[P1-02 · 共同输入与整段解](docs/Chapter4Remediation.md#p1-02)**　[反例 70](docs/Assumptions.md#candidate-escape-70)证明，即使原始 OCP 可行、辅助控制有全时域解、每个安全状态都有共同输入，式 (2.20) 与 (4.17) 仍可能都无解。新增 [`IsFeasibleWithRow`](ILeanSafeAutonomyCBF/Synthesis/FeasibilityQP.lean#L186) 及[四条定理](docs/Chapter4Coverage.md#realized-input)，区分逐点选取、整段执行及前向完备性。参见[独立下游正例](docs/LibraryUsage.md#realized-input)。

**[P1-01 · 经典候选的可微性](docs/Chapter4Remediation.md#p1-01)**　`IsCandidateOn` 保留代数判别。新增 [`IsClassicalCandidateOn`](ILeanSafeAutonomyCBF/Feasibility/Barrier.lean#L105) 核验原输出和辅助障碍在域内各点可微，给出[沿解导数与残差行的对应关系](docs/Chapter4Coverage.md#classical-candidate)。[反例 69](docs/Assumptions.md#candidate-kink-69) 中，代数辅助行值为 $3/2$，沿同一输入的实际右导数计算却得到 $-1/2$。参阅[光滑正例](Tests/ClassicalCandidate.lean)和[独立下游](docs/LibraryUsage.md#classical-candidate)。

`v0.4.0` 共 **116 个专题模块、579 条公开定理与引理、81 个编号反例**。P3-01 新增 [FEAS-115–119](docs/Chapter4Coverage.md#finite-horizon)。P2-09 新增 [OCP-026–034](docs/Chapter4Coverage.md#acc-cost)。P2-08 新增 [SD-041–044](docs/Chapter4Coverage.md#stopping-hold)。P2-07 新增 [SD-035–040](docs/Chapter4Coverage.md#optimal-target)。P2-06 新增 [CBF-014–019](docs/Chapter4Coverage.md#acc-certificate)。P2-05 新增 [FEAS-105–114](docs/Chapter4Coverage.md#direct-residual)。P2-04 新增 [CBF-012–013、FEAS-098–104、SD-033–034](docs/Chapter4Coverage.md#hold-endpoint)。P2-03 新增 [DYN-023–024、FEAS-091–097、SD-030–032](docs/Chapter4Coverage.md#certified-hold)。P2-02 新增 [FEAS-082–090](docs/TheoremIndex.md#feas-082)，P2-01 新增 [FEAS-067–081](docs/TheoremIndex.md#feas-067)。三项 P1 共新增 FEAS-059–066 和 [SD-029](docs/TheoremIndex.md#sd-029)。以上结果均已收入 `v0.4.0`。

### 第 4.3 节 · ACC 可行性案例

- **式 (4.36)**　[印刷版](Examples/ACCMatrix.lean#L37)把力下界写成了第二个上界。两增益为正且松弛自由时，印刷版在任意状态有可行决策。[反例 67](docs/Assumptions.md#acc-matrix-67)在同一状态验证印刷版可行、物理版不可行。按式 (4.3) 修正后，[共同输入区间及最优解判据](Examples/ACCInterval.lean#L41)适用于非零松弛。
- **采样**　表 4.1 的初值和图中五组增益从[首段验证](Tests/ACCFirstHold.lean#L41)推广至[任意时刻](Examples/ACCOptimalExecution.lean#L174)。另一组初值和增益给出[反例 68](docs/Assumptions.md#acc-hold-68)，当前唯一最优力保持 0.1 秒后下一次 QP 无解。[采样时的充分条件](Examples/ACCSampled.lean#L27)可用于证明整段安全和后继可行。
- **式 (4.36) 的代价**　[固定状态的常数平移](Examples/ACCCost.lean#L28)保持最小点。跨轨迹比较可使用[平移积分的精确条件](docs/LibraryUsage.md#acc-cost)。
- **式 (4.37) 与 (4.38)**　[速度界容纳目标](Tests/ACCTracking.lean#L35)、[有限时间到达](Tests/ACCTracking.lean#L120)和[长期跟踪](Tests/ACCTracking.lean#L137)有不同条件。制动距离行在[等速处失去输入系数](Examples/ACCStopping.lean#L58)，仍须按状态核对[与物理力界的相容性](Tests/ACCStopping.lean#L32)。 [整段间距估计](docs/LibraryUsage.md#stopping-hold)说明何时能在下一采样点重新选力。

第 4 章的[ACC 案例与调用方法](docs/LibraryUsage.md#acc-case)适用于 `v0.4.0`。该节对图 4.5–4.8 的数学主张逐项检验，没有复现 MATLAB 数值曲线。

### 第 4.2.2 节例 4.4 · 速度上界与共同控制

- **式 (4.28)–(4.35)**　在正速度域内，[精确裕度](Examples/ACCMargin.lean)非负等价于高阶末行有合法输入。去掉阻力项给出较保守的充分条件。将保守裕度除以 $p_1+p_2$ 后，可核对[辅助行与候选函数](Examples/ACCCandidate.lean)之间的恒等式。
- **速度上界的适用范围**　[反例 66](docs/Assumptions.md#case-66)中，车速恒为 $8$，低于上界 $9$。实际控制初始满足各行，此后始终满足力界和候选行，但在 $t>6/7$ 时原高阶行已无合法输入。该例在整个高阶交集上没有有界输入 HOCBF 证书。
- **补充条件**　已证明[给定车速的精确车距判据](Examples/ACCComparison.lean#L55)和[覆盖所有符合速度界的正车速所需的保守车距](Examples/ACCComparison.lean#L68)。正速度、完整高阶初值、保守裕度和速度界等条件满足时，存在[正时长的局部安全制动解](Examples/ACCComparison.lean#L192)。时长可以依赖初始状态。
- **两条可行轨迹**　[同一初值改用制动反馈](Tests/ACCBraking.lean#L113)后，一秒内高阶行值始终至少为 $1$。[另一条轨迹](Tests/ACCBraking.lean#L137)在前半秒超出速度上界，仍在整秒内满足各硬约束。使用[比较定理](ILeanSafeAutonomyCBF/Feasibility/Comparison.lean)时，需要分别检查初值、解的范围及实际控制满足的约束。

### 第 4.2.2 节一般理论 · 高相对阶约束

这一阶段从 `de62a27` 开始，覆盖[式 (4.22)–(4.27)、定理 4.4–4.5 的条件修正版及注 4.1](docs/Chapter4Coverage.md#high-order)，新增 4 个专题模块、30 条公开定理与引理、2 个编号反例。参阅[独立下游的二阶系统示例](docs/LibraryUsage.md#high-order)。

- **定理 4.4**　在给定闭环解上，初始可行且全程满足辅助行时，可在固定极值输入、裕度正则性和增益保号等条件下证明原高阶行始终有可行输入。要保证原输出安全，还须核查实际控制、各级初值与比较条件。[反例 64](docs/Assumptions.md#high-degree-64)中二阶末行化为 $-u$，可行裕度恒等于 $1$，无法据此推断裕度具有一阶相对阶。
- **定理 4.5**　[反例 65](docs/Assumptions.md#high-candidate-65)的反馈始终满足候选行和输入界。在 $t=3\log 4$ 时，原输出 $b=3/2$ 仍为正，可行裕度已降至 $-1/4$，高阶末行没有可行输入。[同一模型的正例](Tests/HighOrderControl.lean)用固定极值输入同时满足原行、候选行和辅助行。
- **式 (4.27) 与注 4.1**　[有限时域问题](ILeanSafeAutonomyCBF/OptimalControl/HighOrder.lean)与[逐点 QP](ILeanSafeAutonomyCBF/Synthesis/HighOrderFeasibility.lean)分别表达整段可行性和各时刻的共同决策。[多行测试](Tests/HighOrderFamily.lean)验证多条约束共用极值输入时的判据，也给出逐条可行却没有共同输入的例子。

### 第 4.2 节引言与第 4.2.1 节 · 一阶可行性保持

这一阶段从 `cbd70aa` 开始，覆盖至式 (4.21)，增加 7 个专题模块、33 条公开定理与引理和 4 个编号反例。详见[版本记录](CHANGELOG.md)。

- [定义 4.1–4.3 与引理 4.1](docs/Chapter4Coverage.md#first-order)区分下一步可行、当前约束有共同输入以及候选函数的相对阶。对单行约束，投影条带和原输入盒的可行性等价。 经典导数的适用条件见[整改 P1-01](docs/Chapter4Coverage.md#classical-candidate)。 局部资格与经典导数要求分开核验，见[整改 P2-01](docs/Chapter4Coverage.md#candidate-domain)。
- [定理 4.2](docs/Chapter4Coverage.md#barrier)分别给出沿解保持、增广点问题和整段可行轨迹的条件。[定理 4.3](docs/Chapter4Coverage.md#candidate)给出共同输入和固定顶点控制的构造。[变号情形](docs/Chapter4Coverage.md#lower-bound)可用逐点合法见证证明光滑下界，再沿实际轨迹保持可行性。
- [反例 60–63](docs/Assumptions.md#units-60)检验 ACC 量纲、相对阶退化、候选控制的量词和变号处的可微性。[原两秒测试](Tests/FeasibilityStep.lean#L155)检验终点不可行。[四秒测试](Tests/FeasibilityHorizon.lean#L115)证明保持当前最优输入可能使时域内下一次 QP 无解。参阅[调用示例](docs/LibraryUsage.md#first-order)。 关于保持输入、时长和实际轨迹的对应条件，见[反例 74](docs/Assumptions.md#rotation-hold-74)。

### 第 4.1 节 · 罚函数方法

- [定理 4.1](docs/TheoremIndex.md#pen-012)和[推论 4.1](docs/TheoremIndex.md#pen-013)允许非负罚权。全零权使单行可行，但不能满足原有高阶证书的 K 类增益条件。
- [反例 58 和 59](docs/Assumptions.md#penalty-58)排除了只凭原假设选取统一严格正权的加强版。可复用的补充条件包括[紧域上的严格可行性、统一损失界和二阶输出上界](docs/Chapter4Coverage.md#positive)。
- [逐项覆盖表](docs/Chapter4Coverage.md)区分罚权调整、指定初值保持及 ACC 图示的验证范围。[下游调用](docs/LibraryUsage.md#penalty)展示如何比较单行裕度和实际输入。

<a id="chapter3-review"></a>

## 历史版本 · 第 3 章正式发布

**[v0.3.0](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/releases/tag/v0.3.0) 已于 2026 年 12 月 18 日发布。** 本版收录第 2、3 章的核心成果，共 **81 个专题模块、382 条公开定理与引理、57 个编号反例**。附注标签指向 [`555f12d`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/555f12db485a0e396b8e9678a80b4ad92c444dc0)。复用高阶控制障碍函数时，请先核对[定理 3.1–3.3 的适用条件](docs/Chapter3Coverage.md#theorems)。

第 3 章[最终复审报告（PDF）](docs/第3章_最终复审与版本发布条件核查_a4645ac.pdf)以 [`a4645ac`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/a4645ac902df58bf9b321233ea7b6de544bf4aa8) 为基线。新增的 1 项 P2 和 4 项 P3 已完成[说明修订](docs/Chapter3Remediation.md#final-review)。[发布验证记录](docs/Release.md#v0-3-0)列出主分支 CI、发布预检、标签 CI 及匿名下游的验证结果。

<details>
<summary>展开第 3 章初审的 16 项整改与验证记录</summary>

**已验收 [16 / 16 项](docs/Chapter3Remediation.md)。** 未发现 P0。P1（3 / 3）、P2（10 / 10）、P3（3 / 3）均已完成。

[P2-01](docs/Chapter3Remediation.md#p2-01-evidence) 区分有限段保持、全局安全解和延拓。[P2-02](docs/Chapter3Remediation.md#p2-02-evidence) 已验证反例 37 的加强版。[P2-03](docs/Chapter3Remediation.md#p2-03-evidence) 已验证高阶初值正例、内部状态无界反例及完整状态有界的充分条件。[P2-04](docs/Chapter3Remediation.md#p2-04-evidence) 已验证正阶输出提取、时间覆盖与增广执行投影。

**[P2-05 已验收](docs/Chapter3Remediation.md#p2-05-evidence)。** [反例 54](docs/Assumptions.md#held-comparison-54)从同一初态执行同一最优反馈。连续更新保持安全，每 0.1 秒更新并保持时，全部采样点安全且决策最优，首段最低位置为 $-1/12800$。

**[P2-06 已验收](docs/Chapter3Remediation.md#p2-06-evidence)。** [反例 55](docs/Assumptions.md#robot-effort-55)将反例 45 的唯一段能量最优决策代回机器人动力学。在首个 0.1 秒内，物理速度满足上下界，但保持的决策在每个正时刻都违反速度下界障碍行。

**[P2-07 已验收](docs/Chapter3Remediation.md#p2-07-evidence)。** 在对称初态、软约束与转向无关、严格惩罚非零转向、采样状态避开圆心且实际取优时，两套机器人模型均[保持对称](docs/Assumptions.md#robot-symmetry)。若整段持续避障，从 $(5,15)$ 出发到目标 $(65,15)$ 的距离始终至少为 30 米。另有[首段非零最优转向正例](Tests/RobotTurn.lean#L52)。[P2-05 至 P2-07 联合验收](docs/Chapter3Remediation.md#p2-sampling-checkpoint)对应检查点 `933a0b4`。

**[P2-08 已验收](docs/Chapter3Remediation.md#p2-08-evidence)。** ACC 从原书初态出发，[连续反馈](Tests/ACCSpeed.lean#L59)同时保持车距和严格正速度。[反例 56](docs/Assumptions.md#acc-speed-56)采用最大制动，两种车距约束和加速度界始终成立，却在 $5000/981$ 秒首次停车。

**[P2-09 已验收](docs/Chapter3Remediation.md#p2-09-evidence)。** 对紧决策域上的联合最大值、覆盖全体原解的兼容提升、保持段投影方程，分别完成[库内具体调用](docs/Chapter3Coverage.md#integral-witnesses)和[独立下游复用](docs/LibraryUsage.md#integral-demo)。

**[P2-10 已验收](docs/Chapter3Remediation.md#p2-10-evidence)。** 在指定点逐层选择增益。[反例 57](docs/Assumptions.md#initial-gains-57)说明同一组增益未必覆盖所有正初值。给定 HOBF 证书和已有解，各层初值严格正可推出[有限段指数下界和严格交集保持](docs/LibraryUsage.md#strict-initial)。

[P2-08 至 P2-10 联合验收](docs/Chapter3Remediation.md#p2-final-checkpoint)合入 [PR #24](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/24)，形成[检查点 `71f6b9a`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/71f6b9abcc6c0a78d272da70fbab500bf4aa5b45)。[主分支验证](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50120601439)覆盖至 P2-10。

**[P3-01 已验收](docs/Chapter3Remediation.md#p3-01-evidence)。** [HSD-007](docs/TheoremIndex.md#hsd-007) 和 [HSD-010](docs/TheoremIndex.md#hsd-010) 直接返回拼接状态的交集成员关系。[逐行非负与输入条件](docs/LibraryUsage.md#margin-results)已分别在库内和独立下游验证。

**[P3-02 已验收](docs/Chapter3Remediation.md#p3-02-evidence)。** [空方向族](docs/Assumptions.md#channel-family)满足逐通道全称条件，但没有最小或最大阶。非空族证书保证区域非空，各个通道的阶均为正。对原系统的定义 3.5，已证明[最大阶由直达通道取得](docs/TheoremIndex.md#ihocbf-042)。见[独立下游验证](docs/LibraryUsage.md#channel-family-demo)。

**[P3-03 已验收](docs/Chapter3Remediation.md#p3-03-evidence)。** 核对[四个例、四条注记](docs/Chapter3Coverage.md#examples)和[三幅图](docs/Chapter3Coverage.md#figures)。[双积分器的 Lean 测试](Tests/LinearGainOrder.lean#L32)验证，交换两层线性增益可保留末行和可行输入集，同时改变初始交集。详见[一般 ECBF 等价的条件](docs/Assumptions.md#ecbf-scope)。

[P3 联合验收](docs/Chapter3Remediation.md#p3-checkpoint)覆盖全部 221 个项目模块和 5 个独立下游模块。[PR #25](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/25) 合并后，[主分支 CI](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50134859564) 验证了复审基线。

已完成的三项 P1 包括[原书逐式覆盖](docs/Chapter3Remediation.md#p1-01)、[指定直达通道的保留](docs/Chapter3Remediation.md#p1-02)和[二阶直达系数核查](docs/Chapter3Remediation.md#p1-03)。

[只读审查报告（PDF）](docs/第3章_HOCBF理论库只读审查报告_763f844.pdf) · [P1 检查点 1d8f763](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50047109748) · [P2-01 至 P2-04 联合验收](docs/Chapter3Remediation.md#p2-checkpoint) · [检查点 b5776f4](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50074835039) · [检查点 933a0b4](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50100746089) · [P2-08 至 P2-10 检查点 71f6b9a](docs/Chapter3Remediation.md#p2-final-checkpoint) · [P3 联合验收](docs/Chapter3Remediation.md#p3-checkpoint) · [原书覆盖表](docs/Chapter3Coverage.md) · [式 (3.19) 与定理 3.3 的量词](docs/Chapter3Coverage.md#quantifiers) · [反例 31–57](docs/Chapter3Coverage.md#limits)

</details>

### 第 3.5 节高阶 QP、采样间安全与机器人控制

**第 3 章的 [7 / 7 项路线任务](docs/BookMap.md#step-8)已完成。** 新增 [HOCBF-QP 和 iHOCBF-QP](ILeanSafeAutonomyCBF/Synthesis/HOCBFQP.lean)、[最优解存在与唯一性](ILeanSafeAutonomyCBF/Synthesis/HOCBFQPGeometry.lean)和[保持区间安全判据](ILeanSafeAutonomyCBF/Synthesis/HeldSafety.lean)。

| 需要核对的问题 | Lean 验证结果 |
| --- | --- |
| 交集保持能直接保证实际采样输出安全吗？ | [反例五十二](docs/Assumptions.md#zero-order-52)检验阶数为零的边界，[反例五十三](docs/Assumptions.md#accumulation-53)检验采样时刻的有限累积。见[带覆盖的投影](docs/LibraryUsage.md#covered-projection)。 |
| 物理输入受限，全部辅助状态就有界吗？ | [反例五十一](docs/Assumptions.md#unbounded-51)中 $1\le z\le2$，内部状态 $w=t$。可另查[闭盒连续重构或有界次水平集](docs/LibraryUsage.md#auxiliary-boundedness)。 |
| 所有合格起点解都满足印刷式 (3.7)，能保证安全吗？ | [反例五十](docs/Assumptions.md#all-solutions-50)中零反馈在所有状态都通过，仍有一族解越界。保留印刷式时，可用[沿解比较条件](docs/LibraryUsage.md#book-inputs-from)证明安全。 |
| 高阶约束处处满足，是否就有全局安全解？ | [反例四十九](docs/Assumptions.md#finite-escape-49)在 $t=\pi/2$ 发生有限时间逃逸。可用[存在与延拓接口](docs/LibraryUsage.md#continuation)单独核对完整闭环场。 |
| 式 (3.16) 的直达系数何时与实际递推一致？ | [二阶判据](docs/Chapter3Coverage.md#direct-coefficient)检查混合导数。[反例四十八](docs/Assumptions.md#case-48)中同一决策得到相反判定，两个上确界仍相同。 |
| 增广后，每个直达输入都还能起作用吗？ | [反例四十七](docs/Assumptions.md#dropped-direct-channel)说明整行非零仍可能丢列。[加强版](docs/Chapter3Coverage.md#direct-channels)逐列核查提升和相对阶，[域内可调性](docs/LibraryUsage.md#direct-channels)还需允许的非零步长。 |
| 静止起步时，转向能直接影响避障行吗？ | [原书初值](Examples/Robot.lean)处的转向系数为零，驱动力或其变化率仍有效。[另一边界点](Tests/Robot.lean)上两套 QP 仍可行，整行控制系数却都消失。 |
| 起点没有转向项，就一定无法绕行吗？ | 还需[逐点取优、软行与代价条件](docs/Chapter3Coverage.md#robot-symmetry)。[两套跨段定理](Examples/RobotSampled.lean#L125)另用连续避障推出目标不可达。改变软行可使机器人在首段[原地旋转](Tests/RobotSampled.lean#L83)。 |
| 如何选择增广控制代价？ | [反例四十五](docs/Assumptions.md#robot-objective)区分当前力、力变化率和整段真实输入能量。在同一可行集上，三者可给出不同的最优解集。终端距离也会改变轨迹的优劣。 |
| 精确计算积分代价就能保证保持期间可行吗？ | [反例五十五](docs/Chapter3Coverage.md#robot-effort-55)中，原决策失效时，同一状态仍有可行替代。给定初态和周期，直行常值推力变化率的[整段可行区间](Tests/Counterexamples/RobotEffortFeasibility.lean#L72)为 $[-420/241,49490/11]$。 |
| 每次更新时都取到最优解，能保证连续安全吗？ | [反例四十四](docs/Assumptions.md#held-hocbf)在每个采样点都满足两层条件且取到最优解，首段中点却越界。[反例五十四](docs/Assumptions.md#held-comparison-54)用连续更新的安全解作对照。[反例四十六](docs/Assumptions.md#auxiliary-qp)说明增广主行也不能替代辅助输入界。 |

[ACC 首次更新](Examples/ACCHeldQP.lean)验证线性与二次增益的共同最优决策及首段安全。[机器人保持段](Examples/RobotHold.lean)给出 0.1 秒真实运动的解析证明，涵盖避障、速度、角速度和物理输入界。完整避障到达与图 3.2–3.3 的数值复现不在已证范围内。

[调用高阶 QP](docs/LibraryUsage.md#hocbf-qp) · [数学条件与反例](docs/Assumptions.md#hocbf-qp) · [模块依赖](docs/Architecture.md#hocbf-qp) · [第 3.4 节导数审查](docs/Assumptions.md#ihocbf-derivative)

<a id="chapter2-review"></a>

## 第 2 章复审与正式发布

**第 2 章按既定范围通过最终复审。** 原审查的 15 / 15 项整改已验收。复审另提的注 2.2 文字建议已在[覆盖表](docs/Chapter2Coverage.md#remarks)中落实，详见[复审记录](docs/Chapter2Remediation.md#final-review)。

**[v0.2.0](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/releases/tag/v0.2.0) 已于 2026 年 12 月 16 日发布。** 附注标签指向 [`b9c2037`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/b9c20371d8313f1d5cbcdbe2fb20682b1b81d377)，包含 155 条公开定理与引理、30 个编号反例。复现这一历史版本可固定 `rev = "v0.2.0"`，详见[第 2 章发布验证记录](docs/Release.md#v0-2-0)。

### 审查整改结果

| 等级 | 已验收 | 待处理 | 整改重点 |
| --- | ---: | ---: | --- |
| P0 | 0 | 0 | 未发现阻断项 |
| [P1](docs/Chapter2Remediation.md#p1) | 4 | 0 | 原书覆盖、正则边界、状态域、分段执行与经典 OCP |
| [P2](docs/Chapter2Remediation.md#p2) | 8 | 0 | 数学前提、调用回归与发布流程 |
| [P3](docs/Chapter2Remediation.md#p3) | 3 | 0 | 使用说明、路线证据与注释 |

[最终复审与版本发布条件核查（PDF）](docs/第2章_最终复审与版本发布条件核查_91edd49.pdf) · [审查整改清单](docs/Chapter2Remediation.md) · [逐式覆盖表](docs/Chapter2Coverage.md#formulas) · [整改实施原则](docs/Chapter2Remediation.md#principles) · [原始审查报告（PDF）](docs/第2章_CBF理论库只读审查报告_54b307b.pdf)

## 形式化路线

全书路线已完成 **13 / 15** 项。[第 2 章](docs/Chapter2Coverage.md#decisions)已验收 **19 / 19**，[第 3 章](docs/Chapter3Coverage.md#decisions)已验收 **7 / 7**，[第 4 章](docs/Chapter4Coverage.md)已验收 **3 / 3**，[第 5 章](docs/Chapter5Coverage.md)已完成 **4 / 4**。[第 6 章](docs/Chapter6Coverage.md)已完成 **8 / 8**，其中[定理 6.3](docs/Chapter6Coverage.md#theorem63)按有限步条件版验收，[定理 6.4](docs/Chapter6Coverage.md#racbf-safety)区分主链不变性和物理安全。[理论比较](docs/Chapter6Coverage.md#projection632)与[RACBF 的 ACC 案例](docs/Chapter6Coverage.md#acc633)均已完成。第 6 章只读审查已完成，[整改进度](docs/Chapter6Remediation.md)为 **17 / 17**，[第 7 章](docs/Chapter7Coverage.md)已完成 **7 / 7**，包括模型匹配、触发与重置、[一阶单段安全](docs/Chapter7Coverage.md#robust721)、[高阶单段安全](docs/Chapter7Coverage.md#high-hold)、[单智能体多段安全与时间覆盖](docs/Chapter7Coverage.md#multi-hold)、[多智能体扩展](docs/Chapter7Coverage.md#multi-agent)和[未知车辆动力学 ACC](docs/Chapter7Coverage.md#acc73)。[第 7 章整改](docs/Chapter7Remediation.md)已完成 **18 / 18**。全书路线和审查整改分别计数，[第 4 章整改](docs/Chapter4Remediation.md)为 **15 / 15**，[第 5 章整改](docs/Chapter5Remediation.md)为 **17 / 17**。

[第 8 章路线 12](docs/BookMap.md#step-12) 已验收 **3 / 3**。第一项覆盖第 8.1 节与第 8.2.1 节，必要条件的推导范围见[第 8 章核查页](docs/Chapter8Coverage.md#stationarity)。第二项已完成[参考构造与软跟踪](docs/Chapter8Coverage.md#physical822)、[连续时间硬约束](docs/Chapter8Coverage.md#hard8222)、[联合控制器与采样保持](docs/Chapter8Coverage.md#verification8223)。第三项已完成[一阶恢复](docs/Chapter8Coverage.md#verification8231)和[高阶恢复条件版](docs/Chapter8Coverage.md#verification8232)。下一项工作为第 8 章系统性只读审查。

<details>
<summary>展开全书路线。表内“下一步”指首个未完成的理论主题。`v0.7.0` 已覆盖至第 7.3 节。</summary>

<!-- roadmap:start -->

**已完成 13 / 15 项**　每项对应表中一行，按验收清单计数。

**下一步**　[第 13 项 · 交通网络与多车协调](docs/BookMap.md#step-13)　定义跟车间距、排序和冲突对象选择，分别检验有无车头时距项时的相对阶。

| 阶段 | 理论内容 | 对应原书 | 当前进度 |
| --- | --- | --- | --- |
| 1 | [K 类与扩展 K 类函数](docs/BookMap.md#step-1) | 定义 2.1 | ✅ 已形式化 |
| 2 | [前向不变性](docs/BookMap.md#step-2) | 定义 2.2 | ✅ 已形式化 |
| 3 | [控制障碍函数 CBF](docs/BookMap.md#step-3) | 定义 2.3 | ✅ 已形式化 |
| 4 | [CBF 前向不变性](docs/BookMap.md#step-4) | 定理 2.1 | ✅ 已证明 |
| 5 | [控制 Lyapunov 函数 CLF](docs/BookMap.md#step-5) | 定义 2.4 | ✅ 已形式化 |
| 6 | [CLF 与指数稳定性](docs/BookMap.md#step-6) | 定理 2.2 | ✅ 已证明 |
| 7 | [CBF–CLF–QP](docs/BookMap.md#step-7) | 第 2.5 节 | ✅ 已完成 |
| 8 | [高阶控制障碍函数 HOCBF](docs/BookMap.md#step-8) | 第 3 章 | ✅ 已完成 |
| 9 | [可行性保证](docs/BookMap.md#step-9) | 第 4 章 | ✅ 已完成 |
| 9a | [学习与可行域认证](docs/BookMap.md#step-9a) | 第 5 章 | ✅ 已完成 |
| 10 | [自适应控制障碍函数 AdaCBF](docs/BookMap.md#step-10) | 第 6 章 | ✅ 已完成 |
| 11 | [未知动力学与事件触发](docs/BookMap.md#step-11) | 第 7 章 | ✅ 已完成 |
| 12 | [分层最优控制与安全恢复](docs/BookMap.md#step-12) | 第 8 章 | ✅ 已完成 |
| 13 | [交通网络与多车协调](docs/BookMap.md#step-13) | 第 9 章 | ▶️ 下一步 0/2 |
| 14 | [机器人与规则约束](docs/BookMap.md#step-14) | 第 10 章 | 待开展 0/4 |

<!-- roadmap:end -->

</details>

第 2.5 节全部五项验收已完成，覆盖[点态联合可行性](docs/Assumptions.md#joint)、[有限时域 OCP 和 OCP-CBF](docs/Assumptions.md#ocp)、[逐点优化及二次规划](docs/Assumptions.md#pointwise)、[可行反馈的安全性及松弛 CLF 估计](docs/Assumptions.md#feedback)以及[采样控制与零阶保持](docs/Assumptions.md#sampled)。第 2 章共收录三十个编号反例，其中[反例三十](docs/Assumptions.md#case-30)说明即使逐点最优决策唯一，反馈仍可能跳变。使用首发版 `v0.1.0` 的下游项目可按[公开依赖配置](docs/LibraryUsage.md#public-dependency)升级至 `v0.7.0`，使用自 `v0.2.0` 起提供的第 2.5 节接口。

点击表中的理论内容可查看原书页码、Lean 证据和未完成的任务。[更新进度](docs/BookMap.md#update) · [按数学依赖组织的七阶段架构](docs/Architecture.md#migration)

## 长期研究目标

- **建立统一的数学基础**，围绕 K 类函数、控制仿射系统、Lie 导数、微分不等式和前向不变性，提炼可供不同安全控制问题复用的定义与引理。
- **发展安全性与稳定性理论**，系统证明控制障碍函数（CBF）与控制 Lyapunov 函数（CLF）的核心定理，研究同一控制律同时满足安全约束与稳定性要求的条件。
- **拓展高阶与自适应控制障碍函数理论**，研究高阶控制障碍函数（HOCBF）的递推约束与初始条件，以及自适应控制障碍函数（AdaCBF）中参数演化对安全性的影响。
- **研究控制约束的可行性保证**，在输入受限、多项约束并存时，分别刻画当前状态下可行控制的存在条件，以及闭环系统演化过程中保持可行的条件。
- **支持独立研究**，将其他文献中的结果和原创成果纳入同一理论体系，积累经过机器验证的例子与反例，明确各类定理的适用范围。

## 具体实施原则

**按照原书的理论顺序推进研究，按照数学知识的依赖关系组织代码。**

新增或修订公共定理时，按[定理入库流程与验收标准](docs/TheoremAdmission.md)完成证明、测试和文档登记。在同一次变更中[更新定理索引](docs/TheoremIndex.md#maintenance)，每个可独立调用的版本都有自己的稳定编号。

1. **保留原书与代码的对应关系**，将定义、公式和定理编号关联到具体的 Lean 声明。对原文的解释、补充假设和推广分别说明，便于读者核对。
2. **分离通用引理与具体应用**。例如，[正则边界判据](ILeanSafeAutonomyCBF/Invariance/RegularBoundary.lean) 中的 `forwardInvariant_of_boundary` 给出前向不变性的充分条件，[定理 2.1 的证明](ILeanSafeAutonomyCBF/CBF/ForwardInvariance.lean) 再说明 CBF 条件如何满足该判据。
3. **显式写出数学假设**，逐项核对定义域、量词、正则性和解的存在区间，区分可行输入的存在性、实际控制律的选择与闭环解的存在性。
4. **复用定理前逐项验证其前提**。例如，若高阶约束在边界上满足 $L_g b=0$，就不能直接套用要求 $L_g b\ne 0$ 的定理 2.1。使用递推构造的辅助函数时，还须证明在给定初始条件下，辅助约束如何保证原安全约束始终成立。
5. **结合机器验证与数学审查**，用 Lean 4 内核检查证明，审查证明依赖，并核对形式化命题是否准确表达预期的数学结论。用反例说明放宽假设后结论为何可能失效，将典型例子和反例纳入回归测试。

## 理论库结构

[完整架构设计方案](docs/Architecture.md)说明模块依赖和七阶段路线。[v0.7.0](docs/Architecture.md#multi-agent)在共同执行、监测和重置接口之上，用 `Robust.Bounds` 处理输入符号，用 `EventDriven` 连接成对与联合搜索域、事件决策、单段安全、换段衔接与共同时间覆盖。式 (2.20) 的有限时域安全性与[采样执行](docs/Architecture.md#sampled)共用[任意起点的区间安全判据](docs/TheoremIndex.md#cbf-006)。式 (2.21) 的逐点最优性、[连续反馈下的跟踪](docs/Architecture.md#relaxed)和保持期间的安全性各有独立条件。

使用 `import ILeanSafeAutonomyCBF` 即可访问主库的全部公开声明，命名空间为 `SafeAutonomyCBF`。[总入口](ILeanSafeAutonomyCBF.lean)直接公开导入以下 165 个模块，传递覆盖[全部 305 个专题模块](docs/Architecture.md#modules)。第 8.1 节直接导入 `OptimalControl.FreePlanning`、`OptimalControl.Normalization` 和 `OptimalControl.ReferenceTracking`，三者均公开导入共用的 `OptimalControl.Reference`。第 8.2.1 节通过 `OptimalControl.TripBoundary` 公开导出本节全部 7 个模块。软跟踪通过 `OptimalControl.FeedbackReference` 与 `OptimalControl.SoftTracking` 公开导出。硬约束由 `OptimalControl.HardSafety` 与 `OptimalControl.HardFeasibility` 公开导出。联合控制器由 `Synthesis.OCBFContinuous`、`Synthesis.OCBFGeometry`、`Synthesis.OCBFHold` 公开导出。一阶恢复由 `Synthesis.RecoveryExecution` 与 `Synthesis.RecoveryOptimum` 公开导出。高阶恢复由 `Recovery.Authority` 与 `Recovery.FiniteTime` 公开导出。

`EventDriven.GapPositive`、`GapInfimum`、`GapFloor`、`GapFloorProgram` 和 `GapRest` 分别处理正速、下确界、鲁棒行、力约束和零速解。`EventDriven.GapRegular` 处理连续扰动，`EventDriven.GapJump`、`EventDriven.GapResample` 和 `EventDriven.GapSwitch` 连接两侧速率、换力重启与有限段安全。`EventDriven.Compatibility` 与 `EventDriven.HighNetwork` 连接共同物理状态与高阶安全，`EventDriven.PairColumn` 与 `EventDriven.HighPair` 处理成对控制方向及七类事件。`EventDriven.SignBand` 与 `EventDriven.SignSafety` 支持触零后的迟滞重启与选择性符号监测。`EventDriven.HighestTower` 和 `EventDriven.TowerSafety` 将规范递推的最高阶误差系数与真实输出微分联系起来。`EventDriven.SampleGuard`、`EventDriven.SampleWindow` 给出提前阈值、有限检查序列和切换重启条件。`EventDriven.RateDwell` 给出事件 2 的增长界和逐坐标驻留时间估计。`EventDriven.DriftHistory` 区分三种漂移更新规则，给出重启时的速差判据。`EventDriven.ObjectiveTransfer` 提供冻结决策、保持段与原始代价的比较判据。`EventDriven.ModelCLF` 将模型的 CLF 行与沿解导数联系起来。`Dynamics.BoundaryTransfer` 提供受限输入下的边界可行性判据。`EventDriven.Execution` 定义全时物理执行，`EventDriven.FullSafety` 将各段触界证书用于真实解的拼接。`EventDriven.HighUniform` 将监测盒上的统一递推条件用于高阶保持段，`EventDriven.HighFamily` 为依赖输入的递推族提供共同界。`EventDriven.RestartProgram` 将带重启裕量的冻结决策接入定理 7.1 的单段条件版。`RACBF.Gap` 提供二阶双链安全、扰动预算与力界投影。`AdaptiveComparison` 命名空间提供输入投影、轨迹接受、最优执行迁移、维数比较与混合模型。`Synthesis.RelaxationFeasibility` 导出 RACBF 逐点优化和递归定理。`Adaptive.RelaxationTracking` 与 `Adaptive.RelaxationNoise` 处理辅助跟踪和受扰保持。`Adaptive.Relaxation` 和 `Adaptive.RelaxationInput` 导出 RACBF 的安全与联合输入接口。`Synthesis.AdaptiveHoldMargin` 经 `Synthesis.DisturbedHold` 导出鲁棒保持与裕量判据。`Dynamics.LocalGrowth` 提供分时间窗延拓、线性增长和紧集判据。`Adaptive.Existence` 将全时解存在性与两类自适应障碍证书结合。`Synthesis.AdaptiveRetarget` 提供目标迁移与任意切换判据。`Synthesis.AdaptiveProcess` 导出增广过程的联合解、实际输入与物理安全投影。`Synthesis.AdaptiveFeasibility` 导出时变盒、跟踪、目标、冻结程序与递归定理。`Adaptive.Strict` 导出增广系统与严格保持，`Adaptive.ConstantChain` 导出高阶标量选权。`Learning.Replay` 导出第 5.1 节的五个基础模块。`Learning.ScoreEvidence` 提供指定分数的首次取等、执行见证和固定罚权比较。`Learning.Generalization` 提供有限覆盖与原始问题的平移复用。`Learning.TranslatedReplay` 经 `Learning.FeedbackTranslation` 导出增广决策、最优回放及反馈批次的平移判据。`Learning.RegularDepth` 提供单步可靠性判据，经 `Learning.ReplayChoice` 导出选解和标签判据，经 `Learning.Horizon` 导出完整窗口和进展判据，经 `Learning.FeedbackReplay` 导出增广 QP、反馈训练和分类区域。`Learning.StoppingRate` 导出失败率换算、统计报告与停止判据。`Learning.FeedbackGuarantee` 提取实际替换，限定首停保证的范围。`Learning.AugmentedMargin` 用共同输入余量或闭性验证目标域。`Learning.AugmentedHold` 导出增广最优保持的安全证书与存在性定理。`Learning.ScoreDerivative` 和 `Learning.TransverseEvent` 给出网格与连续首触评分的可微条件。`Learning.ReplayDiagnosis` 和 `Learning.SearchPriority` 给出回放诊断和严格运行规则。`Learning.PowerSmooth`、`Learning.PowerChain` 和 `Learning.RowDerivative` 给出幂次判据、逐层正则性和沿解的真实变化率。`Learning.GlobalRestarts` 提供可行初态上的解存在判据和两条全局重启定理。`Learning.ContinuousLabels` 给出连续精确分类的充要条件，`Learning.ClosedRegion` 从正则性证书推出接受域的闭性。`Feasibility.RowBridge` 导出多行物理计划、标量编码和固定时域重启接口。`Constraints.OpposedRows` 给出两条硬约束转向系数相反时的共同可行条件。`SampledData.BrakingLoss` 提供有限步制动下的位移损失公式和界。

`v0.4.0` 比 `v0.3.0` 多 19 个直接导入，分别是 `CBF.Restricted`、`Constraints.SymmetricBox`、`Feasibility.CandidateDomain`、`Feasibility.Comparison`、`Feasibility.FiniteHorizon`、`Feasibility.LowerBound`、`Feasibility.Positive`、`Feasibility.SecondOrder`、`OptimalControl.CostShift`、`OptimalControl.SquaredEffort`、`Optimization.RelaxedInterval`、`SampledData.StoppingMargin`、`SampledData.TrackingError`、`Synthesis.DirectResidual`、`Synthesis.FeasibilityQP`、`Synthesis.HeldEndpoint`、`Synthesis.HeldFeasibility`、`Synthesis.HighOrderFeasibility` 和 `Synthesis.HOCBFMargin`。

<details>
<summary>展开 165 个模块的导入语句</summary>

```lean
import ILeanSafeAutonomyCBF.Adaptive.ComparisonTrajectory
import ILeanSafeAutonomyCBF.Adaptive.ConstantChain
import ILeanSafeAutonomyCBF.Adaptive.Existence
import ILeanSafeAutonomyCBF.Adaptive.Hybrid
import ILeanSafeAutonomyCBF.Adaptive.Recovery
import ILeanSafeAutonomyCBF.Adaptive.Relaxation
import ILeanSafeAutonomyCBF.Adaptive.RelaxationHold
import ILeanSafeAutonomyCBF.Adaptive.RelaxationInput
import ILeanSafeAutonomyCBF.Adaptive.RelaxationNoise
import ILeanSafeAutonomyCBF.Adaptive.RelaxationProjection
import ILeanSafeAutonomyCBF.Adaptive.RelaxationStep
import ILeanSafeAutonomyCBF.Adaptive.RelaxationThreshold
import ILeanSafeAutonomyCBF.Adaptive.RelaxationTracking
import ILeanSafeAutonomyCBF.Adaptive.Strict
import ILeanSafeAutonomyCBF.Adaptive.TimedForce
import ILeanSafeAutonomyCBF.Adaptive.TrackingConvergence
import ILeanSafeAutonomyCBF.CBF.ForwardInvariance
import ILeanSafeAutonomyCBF.CBF.Restricted
import ILeanSafeAutonomyCBF.CBF.Violation
import ILeanSafeAutonomyCBF.CLF.ExponentialStability
import ILeanSafeAutonomyCBF.Constraints.JointFeasibility
import ILeanSafeAutonomyCBF.Constraints.OpposedRows
import ILeanSafeAutonomyCBF.Constraints.ScalarBounds
import ILeanSafeAutonomyCBF.Constraints.SymmetricBox
import ILeanSafeAutonomyCBF.Dynamics.BoundaryTransfer
import ILeanSafeAutonomyCBF.Dynamics.GlobalExistence
import ILeanSafeAutonomyCBF.Dynamics.LocalGrowth
import ILeanSafeAutonomyCBF.Dynamics.ModelMatching
import ILeanSafeAutonomyCBF.Dynamics.RelativeDegree
import ILeanSafeAutonomyCBF.EventDriven.Compatibility
import ILeanSafeAutonomyCBF.EventDriven.DriftHistory
import ILeanSafeAutonomyCBF.EventDriven.Dwell
import ILeanSafeAutonomyCBF.EventDriven.Execution
import ILeanSafeAutonomyCBF.EventDriven.Extrema
import ILeanSafeAutonomyCBF.EventDriven.FullSafety
import ILeanSafeAutonomyCBF.EventDriven.GapContinuation
import ILeanSafeAutonomyCBF.EventDriven.GapFloor
import ILeanSafeAutonomyCBF.EventDriven.GapFloorProgram
import ILeanSafeAutonomyCBF.EventDriven.GapHold
import ILeanSafeAutonomyCBF.EventDriven.GapInfimum
import ILeanSafeAutonomyCBF.EventDriven.GapJump
import ILeanSafeAutonomyCBF.EventDriven.GapMargin
import ILeanSafeAutonomyCBF.EventDriven.GapPositive
import ILeanSafeAutonomyCBF.EventDriven.GapRegular
import ILeanSafeAutonomyCBF.EventDriven.GapResample
import ILeanSafeAutonomyCBF.EventDriven.GapReset
import ILeanSafeAutonomyCBF.EventDriven.GapRest
import ILeanSafeAutonomyCBF.EventDriven.GapSwitch
import ILeanSafeAutonomyCBF.EventDriven.HighExtrema
import ILeanSafeAutonomyCBF.EventDriven.HighFamily
import ILeanSafeAutonomyCBF.EventDriven.HighNetwork
import ILeanSafeAutonomyCBF.EventDriven.HighPair
import ILeanSafeAutonomyCBF.EventDriven.HighProgram
import ILeanSafeAutonomyCBF.EventDriven.HighSafety
import ILeanSafeAutonomyCBF.EventDriven.HighSequence
import ILeanSafeAutonomyCBF.EventDriven.HighUniform
import ILeanSafeAutonomyCBF.EventDriven.HighestTower
import ILeanSafeAutonomyCBF.EventDriven.JointControl
import ILeanSafeAutonomyCBF.EventDriven.LowSequence
import ILeanSafeAutonomyCBF.EventDriven.ModelCLF
import ILeanSafeAutonomyCBF.EventDriven.Network
import ILeanSafeAutonomyCBF.EventDriven.ObjectiveTransfer
import ILeanSafeAutonomyCBF.EventDriven.PairColumn
import ILeanSafeAutonomyCBF.EventDriven.Program
import ILeanSafeAutonomyCBF.EventDriven.RateDwell
import ILeanSafeAutonomyCBF.EventDriven.RestartProgram
import ILeanSafeAutonomyCBF.EventDriven.Safety
import ILeanSafeAutonomyCBF.EventDriven.SampleGuard
import ILeanSafeAutonomyCBF.EventDriven.SampleWindow
import ILeanSafeAutonomyCBF.EventDriven.SecondOrder
import ILeanSafeAutonomyCBF.EventDriven.SignBand
import ILeanSafeAutonomyCBF.EventDriven.SignSafety
import ILeanSafeAutonomyCBF.EventDriven.TowerSafety
import ILeanSafeAutonomyCBF.Feasibility.CandidateDomain
import ILeanSafeAutonomyCBF.Feasibility.Comparison
import ILeanSafeAutonomyCBF.Feasibility.FiniteHorizon
import ILeanSafeAutonomyCBF.Feasibility.LowerBound
import ILeanSafeAutonomyCBF.Feasibility.Positive
import ILeanSafeAutonomyCBF.Feasibility.RowBridge
import ILeanSafeAutonomyCBF.Feasibility.SecondOrder
import ILeanSafeAutonomyCBF.HOCBF.AlongSolution
import ILeanSafeAutonomyCBF.HOCBF.AuxiliaryBoundedness
import ILeanSafeAutonomyCBF.HOCBF.DirectChannels
import ILeanSafeAutonomyCBF.HOCBF.DirectCoefficient
import ILeanSafeAutonomyCBF.HOCBF.ForwardInvariance
import ILeanSafeAutonomyCBF.HOCBF.HOBF
import ILeanSafeAutonomyCBF.HOCBF.InitialGains
import ILeanSafeAutonomyCBF.HOCBF.IntegralSafety
import ILeanSafeAutonomyCBF.HOCBF.Interval
import ILeanSafeAutonomyCBF.HOCBF.OutputSafety
import ILeanSafeAutonomyCBF.HOCBF.Strict
import ILeanSafeAutonomyCBF.Invariance.Intersection
import ILeanSafeAutonomyCBF.Invariance.Nagumo
import ILeanSafeAutonomyCBF.Invariance.SafeExistence
import ILeanSafeAutonomyCBF.Learning.AugmentedHold
import ILeanSafeAutonomyCBF.Learning.AugmentedMargin
import ILeanSafeAutonomyCBF.Learning.ClosedRegion
import ILeanSafeAutonomyCBF.Learning.ContinuousLabels
import ILeanSafeAutonomyCBF.Learning.FeedbackGuarantee
import ILeanSafeAutonomyCBF.Learning.Generalization
import ILeanSafeAutonomyCBF.Learning.GlobalRestarts
import ILeanSafeAutonomyCBF.Learning.PowerChain
import ILeanSafeAutonomyCBF.Learning.PowerSmooth
import ILeanSafeAutonomyCBF.Learning.Replay
import ILeanSafeAutonomyCBF.Learning.ReplayDiagnosis
import ILeanSafeAutonomyCBF.Learning.RegularDepth
import ILeanSafeAutonomyCBF.Learning.RowDerivative
import ILeanSafeAutonomyCBF.Learning.ScoreDerivative
import ILeanSafeAutonomyCBF.Learning.ScoreEvidence
import ILeanSafeAutonomyCBF.Learning.SearchPriority
import ILeanSafeAutonomyCBF.Learning.StoppingRate
import ILeanSafeAutonomyCBF.Learning.TransverseEvent
import ILeanSafeAutonomyCBF.Learning.TranslatedReplay
import ILeanSafeAutonomyCBF.OptimalControl.CostShift
import ILeanSafeAutonomyCBF.OptimalControl.Feasibility
import ILeanSafeAutonomyCBF.OptimalControl.PiecewiseClassical
import ILeanSafeAutonomyCBF.OptimalControl.PiecewiseCost
import ILeanSafeAutonomyCBF.OptimalControl.SquaredEffort
import ILeanSafeAutonomyCBF.Optimization.RelaxedInterval
import ILeanSafeAutonomyCBF.Optimization.ScalarInterval
import ILeanSafeAutonomyCBF.Recovery.Authority
import ILeanSafeAutonomyCBF.Recovery.FiniteTime
import ILeanSafeAutonomyCBF.SampledData.BrakingLoss
import ILeanSafeAutonomyCBF.SampledData.StoppingMargin
import ILeanSafeAutonomyCBF.SampledData.TrackingError
import ILeanSafeAutonomyCBF.Synthesis.AdaptiveAttainment
import ILeanSafeAutonomyCBF.Synthesis.AdaptiveBoundary
import ILeanSafeAutonomyCBF.Synthesis.AdaptiveComparison
import ILeanSafeAutonomyCBF.Synthesis.AdaptiveConsistency
import ILeanSafeAutonomyCBF.Synthesis.AdaptiveDimension
import ILeanSafeAutonomyCBF.Synthesis.AdaptiveExecution
import ILeanSafeAutonomyCBF.Synthesis.AdaptiveFeasibility
import ILeanSafeAutonomyCBF.Synthesis.AdaptiveHoldMargin
import ILeanSafeAutonomyCBF.Synthesis.AdaptiveProcess
import ILeanSafeAutonomyCBF.Synthesis.AdaptiveRetarget
import ILeanSafeAutonomyCBF.Synthesis.AdaptiveSimulation
import ILeanSafeAutonomyCBF.Synthesis.AdaptiveTracking
import ILeanSafeAutonomyCBF.Synthesis.CBFQP
import ILeanSafeAutonomyCBF.Synthesis.DirectResidual
import ILeanSafeAutonomyCBF.Synthesis.FeasibilityQP
import ILeanSafeAutonomyCBF.Synthesis.FeedbackTracking
import ILeanSafeAutonomyCBF.Synthesis.HeldCBF
import ILeanSafeAutonomyCBF.Synthesis.HeldEndpoint
import ILeanSafeAutonomyCBF.Synthesis.HeldFeasibility
import ILeanSafeAutonomyCBF.Synthesis.HeldProjection
import ILeanSafeAutonomyCBF.Synthesis.HeldSafety
import ILeanSafeAutonomyCBF.Synthesis.HighOrderFeasibility
import ILeanSafeAutonomyCBF.Synthesis.HOCBFMargin
import ILeanSafeAutonomyCBF.Synthesis.HOCBFQP
import ILeanSafeAutonomyCBF.Synthesis.HOCBFQPGeometry
import ILeanSafeAutonomyCBF.Synthesis.OCBFContinuous
import ILeanSafeAutonomyCBF.Synthesis.OCBFGeometry
import ILeanSafeAutonomyCBF.Synthesis.OCBFHold
import ILeanSafeAutonomyCBF.Synthesis.RecoveryExecution
import ILeanSafeAutonomyCBF.Synthesis.RecoveryOptimum
import ILeanSafeAutonomyCBF.Synthesis.RelaxationFeasibility
import ILeanSafeAutonomyCBF.Synthesis.RelaxationFeedback
import ILeanSafeAutonomyCBF.OptimalControl.FreePlanning
import ILeanSafeAutonomyCBF.OptimalControl.Normalization
import ILeanSafeAutonomyCBF.OptimalControl.ReferenceTracking
import ILeanSafeAutonomyCBF.OptimalControl.TripBoundary
import ILeanSafeAutonomyCBF.OptimalControl.FeedbackReference
import ILeanSafeAutonomyCBF.OptimalControl.SoftTracking
import ILeanSafeAutonomyCBF.OptimalControl.HardSafety
import ILeanSafeAutonomyCBF.OptimalControl.HardFeasibility
```

</details>

**旧代码迁移**　库根目录下的六个转发模块已删除。若原来直接导入 `ILeanSafeAutonomyCBF` 下的 `Basic`、`ClosedLoop`、`Invariance`、`CLF`、`Theorem21` 或 `Theorem22`，可将这些导入合并为 `import ILeanSafeAutonomyCBF`。原有定义和定理的名称、类型和调用方式保持不变。

## 本地验证

按开发版源码统计，主库含总入口共 274 个模块，另有 142 个示例模块、428 个测试模块和 93 个独立下游模块，合计 937 个。下游工程使用[单独的验证命令](#独立下游验证)。

Lean 与 Mathlib 均为 `v4.37.0-rc2`。首次配置时可运行 `lake exe cache get` 获取预编译依赖。在项目根目录运行以下命令。

```powershell
lake build
lake test
lake env leanchecker --verbose ILeanSafeAutonomyCBF
lake env leanchecker --verbose Examples
lake env leanchecker --verbose Tests
lean --run scripts/Roadmap.lean --check
python -B scripts/check_evidence.py
python -B scripts/test_evidence.py -v
```

`lake build` 构建主库。日常验证可直接运行 **`lake test`**。它会构建主库，递归编译 `Examples/` 和 `Tests/` 下的 Lean 文件，并将示例和测试中的警告视为错误。[公理检查程序](scripts/CheckAxioms.lean)逐项检查总入口、主库、示例和测试中的声明，包含私有声明。传递依赖中只允许 `propext`、`Classical.choice`、`Quot.sound`，遇到 `sorryAx` 或额外公理会报告来源并失败。

`lake test` 还会将主库公开具名定理和引理与[定理索引](docs/TheoremIndex.md)逐条比对，核对编号锚点及“Lean 声明”栏的全名、源码文件与行号，在只导入总入口的环境中核实可见性，并重放[定理编号历史](docs/TheoremHistory.tsv)。漏登、声明链接过期、漏导出、旧编号重用和未登记的命题类型变化都会使检查失败。数学含义和适用限制仍须人工复核。

随后三条 `leanchecker` 命令让 Lean 内核分别重放主库、示例与测试。`Roadmap.lean` 核对本页路线表、清单和已勾选项中的 Lean 文件路径。

最后两条命令使用 Python 3.10 及以上版本的标准库。Linux 可用 `python3`。[文档与架构检查](scripts/check_evidence.py)核对本地链接、反例显示编号和目标登记、[反例直链及用途](docs/TheoremAdmission.md#case-sources)、声明位置、第 3–8 章的来源回链和主库导入关系。[回归测试](scripts/test_evidence.py)在临时副本中检验反例错指、单向链接缺失、双向链接同时缺失、章节归属、声明行和模块依赖。第 5–8 章在用编号另据[独立清单](docs/TheoremChapters.tsv)与[编号历史](docs/TheoremHistory.tsv)复核。[持续集成](.github/workflows/lean_action_ci.yml)在 `build` 开始时运行这两步。文档对数学命题的解释仍须[人工复核](docs/TheoremAdmission.md#evidence-checks)。

若内核重放时内存占用过高，可在单独的 PowerShell 会话中先运行 `$env:LEAN_NUM_THREADS = "2"`，再依次执行上述三条 `leanchecker` 命令。此设置限制并发数，检查范围不变。

如果本地曾构建过旧版，可在上述命令前运行 `lake clean iLean_safeAutonomyCBF`，清理本项目残留的编译产物，保留 Mathlib 的构建缓存。

### 独立下游验证

完成主库构建后，在仓库根目录的 PowerShell 中运行以下命令。环境变量仅在这个脚本块执行期间设置。

```powershell
& {
    $previous = $env:MATHLIB_NO_CACHE_ON_UPDATE
    try {
        $env:MATHLIB_NO_CACHE_ON_UPDATE = '1'
        lake -d integration/Downstream --keep-toolchain --no-cache --update build
        if ($LASTEXITCODE -ne 0) { throw 'Downstream build failed' }
        lake -d integration/Downstream --no-cache env leanchecker --verbose Tank
        if ($LASTEXITCODE -ne 0) { throw 'Tank replay failed' }
        lake -d integration/Downstream --no-cache env leanchecker --verbose IntegralDemo
        if ($LASTEXITCODE -ne 0) { throw 'IntegralDemo replay failed' }
    } finally {
        $env:MATHLIB_NO_CACHE_ON_UPDATE = $previous
    }
}
```

[下游工程](integration/Downstream/lakefile.toml)有独立的 Lake 配置，按本地路径引入主库并复用已下载的依赖，默认构建两个目标。

- [`Tank`](integration/Downstream/Tank.lean) 只导入主库总入口，证明恒定满流量下每个非负初值都存在全局非负解。[第 2.5 节采样用例](docs/LibraryUsage.md#tank-sampled)进一步验证逐点优化、零阶保持和采样间安全。
- [`IntegralDemo`](docs/LibraryUsage.md#integral-demo) 使用主库总入口及 Mathlib。[标量积分扩展](integration/Downstream/IntegralDemo/Model.lean)验证紧域取值与全体原解提升，[采样执行](integration/Downstream/IntegralDemo/Held.lean)验证段内动力学与切换，[逐行裕度](integration/Downstream/IntegralDemo/Margins.lean)分别验证拼接交集保持与闭段输入条件。
- [`IntegralDemo.ChannelFamily`](integration/Downstream/IntegralDemo/ChannelFamily.lean) 在同一目标中验证空族、单通道与固定扩展。它只导入下游自身的 `IntegralDemo.Model`。
- [`IntegralDemo.Penalty`](integration/Downstream/IntegralDemo/Penalty.lean) 在原始单积分器上分别调用定理 4.1、推论 4.1 和单行裕度判据。
- [`IntegralDemo.Feasibility`](integration/Downstream/IntegralDemo/Feasibility.lean) 在同一系统上验证定理 4.2–4.3 的沿解保持、共同输入与具体控制器，并[构造整段可行轨迹](docs/LibraryUsage.md#realized-input)。
- [`IntegralDemo.HighOrder`](integration/Downstream/IntegralDemo/HighOrder.lean) 在[二阶系统](docs/LibraryUsage.md#high-order)上调用定理 4.4–4.5 的条件修正版，验证末行可行、三行的共同输入、固定控制和高阶交集安全。
- [`IntegralDemo.Comparison`](integration/Downstream/IntegralDemo/Comparison.lean) 为该二阶系统构造严格小于精确裕度的下界，验证共同输入、固定极值控制及平衡解上的保持性。
- [`IntegralDemo.RelaxedInterval`](integration/Downstream/IntegralDemo/RelaxedInterval.lean) 验证带偏移的区间 QP 中需要正松弛的唯一最优解。
- [`IntegralDemo.Direct`](integration/Downstream/IntegralDemo/Direct.lean) 独立验证式 (4.27) 的逐点判据、边界单点、区间收缩与整段不可行性。
- [`IntegralDemo.Restricted`](integration/Downstream/IntegralDemo/Restricted.lean) 独立证明速度域上的受限证书判据，验证全域相对阶为一时仍可能没有全域证书。
- [`IntegralDemo.TrackingError`](integration/Downstream/IntegralDemo/TrackingError.lean) 在单积分器的实际保持解上验证误差下界与达到指定精度所需的最短时间下界。
- [`IntegralDemo.StoppingMargin`](integration/Downstream/IntegralDemo/StoppingMargin.lean) 在双积分器上检验制动距离、保持时长和换力条件。
- [`IntegralDemo.CostComparison`](integration/Downstream/IntegralDemo/CostComparison.lean) 在单积分器上验证纯积分最优性及状态相关的平移何时改变排序。
- [`IntegralDemo.FiniteHorizon`](integration/Downstream/IntegralDemo/FiniteHorizon.lean) 检验末段只剩半秒时的后继求解、多个允许输入和无后继的情况。
- [`IntegralDemo.ParameterSearch`](integration/Downstream/IntegralDemo/ParameterSearch.lean) 验证有限搜索返回的可执行性和逐段安全。
- 开发版的 [`IntegralDemo.FreeReference`](integration/Downstream/IntegralDemo/FreeReference.lean) 仅从总入口引入主库。单积分器从 0 到 1，在时间与输入平方积分等权时，最优时长为 1，最小代价为 2。取共同尺度 4 和时间占比 $1/5$ 后，最小代价为 $2/5$，最优解集不变。

这里验证本地路径依赖。[v0.7.0](docs/LibraryUsage.md#chapter7-snapshot)有 92 个下游模块。第 7 章包括[一次制动与永久末段](integration/Downstream/IntegralDemo/BrakeTail.lean)、[ACC 闭裕量与递归可行性](integration/Downstream/IntegralDemo/GapMargin.lean)、[从初值构造全时执行](integration/Downstream/IntegralDemo/FullExecution.lean)、[二阶全时安全](integration/Downstream/IntegralDemo/FullExecutionHigh.lean)、[模型匹配](integration/Downstream/IntegralDemo/ModelMatching.lean)、[重置后的触发分支](integration/Downstream/IntegralDemo/EventHold.lean)、[换指令后的重启裕量](integration/Downstream/IntegralDemo/Restart.lean)、[一阶单段安全](integration/Downstream/IntegralDemo/RobustHold.lean#L96)、[高阶单段安全](integration/Downstream/IntegralDemo/HighHold.lean#L134)、[非零误差下的高阶单段安全](integration/Downstream/IntegralDemo/BiasedHigh.lean)、[一阶多段与永久保持](integration/Downstream/IntegralDemo/EventSequence.lean#L171)、[高阶多段与活动段](integration/Downstream/IntegralDemo/HighSequence.lean#L169)、[多智能体共同安全](integration/Downstream/IntegralDemo/MultiAgent.lean#L300)和[未知动力学 ACC](integration/Downstream/IntegralDemo/UnknownACC.lean#L108)。[`v0.6.0` 的 60 个下游模块](docs/Release.md#v0-6-0)也已按正式标签独立构建并重放。第 6 章新增的 24 个模块包括[相等投影](integration/Downstream/IntegralDemo/AdaptiveProjection.lean)、[后继可行性](integration/Downstream/IntegralDemo/RACBFExit.lean)、[冻结门槛](integration/Downstream/IntegralDemo/RACBFThreshold.lean)、[高阶边界](integration/Downstream/IntegralDemo/AdaptiveBoundary.lean)、[真实分支](integration/Downstream/IntegralDemo/PACBFExecution.lean)、[最优反馈](integration/Downstream/IntegralDemo/RACBFFeedback.lean)、[冻结最优解](integration/Downstream/IntegralDemo/AdaptiveAttainment.lean)、[实际跟踪行](integration/Downstream/IntegralDemo/TrackingConvergence.lean)、[四阶收敛](integration/Downstream/IntegralDemo/FourthTracking.lean)、[目标切换](integration/Downstream/IntegralDemo/PACBFRetarget.lean)、[全时安全解的独立检验](integration/Downstream/IntegralDemo/AdaptiveExistence.lean)、[二阶物理安全投影](integration/Downstream/IntegralDemo/PACBFProcess.lean)、[跨时刻共同输入](integration/Downstream/IntegralDemo/RACBFHold.lean)、[保持裕量的独立检验](integration/Downstream/IntegralDemo/PACBFHold.lean)、[PACBF](integration/Downstream/IntegralDemo/PACBF.lean)、[二阶受限域证书](integration/Downstream/IntegralDemo/PACBFSafeDomain.lean)、[采样激活与递归](integration/Downstream/IntegralDemo/PACBFSampled.lean)、[严格保持和选权](integration/Downstream/IntegralDemo/PACBFStrict.lean)、[采样可行性](integration/Downstream/IntegralDemo/AdaptiveQP.lean)、[双扰动轨迹](integration/Downstream/IntegralDemo/AdaptiveCruise.lean)、[RACBF](integration/Downstream/IntegralDemo/RACBF.lean)、[时域最优实例](integration/Downstream/IntegralDemo/RelaxationQP.lean)、[一阶轨迹和混合执行](integration/Downstream/IntegralDemo/AdaptiveComparison.lean)与[二阶车辆间距](integration/Downstream/IntegralDemo/RelaxationGap.lean)。`v0.5.0` 的 [36 个下游模块](docs/Release.md#v0-5-0)覆盖第 2–5 章。使用 Git 依赖时，请按[下游示例配置](docs/LibraryUsage.md#downstream-examples)同时固定主库和示例的版本。`v0.4.0` 包含其中 16 个模块，`v0.3.0` 包含其中 5 个。

### 示例和回归测试

| 想核对的内容 | 可运行的文件 |
| --- | --- |
| 式 (8.1)–(8.6) 的代价排序 | [自由终止时间测试](Tests/FreePlanning.lean)核对必要条件、权重端点与变尺度正例。[反例 169](Tests/Counterexamples/FreeNormalization.lean#L237)在同一可行域内比较固定时间权重、逐个时域换权与归一化三种目标。 |
| 式 (8.7)–(8.8) 的实际执行 | [跟踪与规划的最优性对照](Tests/ReferenceTracking.lean#L100)及[匹配扰动下的沿解安全](Tests/ReferenceTracking.lean#L137)。 |
| 式 (8.9)–(8.14) 与活跃乘子 | [活跃零乘子](Tests/Hamiltonian.lean#L121) · [边界最优与简化方程冲突](Tests/TripBoundary.lean#L32) · [反例 170](Tests/Counterexamples/FreeStationarity.lean#L207) |
| 式 (8.15)–(8.23) 与软跟踪 | [参考一致性](Tests/FeedbackReference.lean) · [反例 171](Tests/Counterexamples/FrozenTarget.lean#L85) · [控制系数抵消](Tests/TrackingDerivative.lean#L52) · [误差界](Tests/MovingError.lean) · [实际执行](Tests/SoftTracking.lean) |
| 式 (8.24)–(8.26) 与硬安全 | [反例 172](Tests/Counterexamples/HardSafety.lean#L200) · [反例 173](Tests/DisturbedHOCBF.lean#L124) · [沿解保持](Tests/HardRows.lean#L93) · [标量共同可行](Tests/ScalarIntersection.lean) · [下游边界算例](integration/Downstream/IntegralDemo/HardLimits.lean) |
| 式 (8.27)–(8.34) 与备注 8.1 | [反例 174](Tests/Counterexamples/OCBFHold.lean#L304) · [反例 175](Tests/Counterexamples/OCBFCost.lean#L321) · [矩阵及调参](Tests/OCBF.lean) · [保持与重启](Tests/OCBFHold.lean) · [独立下游](integration/Downstream/IntegralDemo/JointController.lean) |
| 式 (8.35)–(8.38) | [反例 176](Tests/Counterexamples/Recovery.lean#L315) · [反例 177](Tests/Counterexamples/RecoveryNoise.lean#L306) · [反例 178](Tests/Counterexamples/RecoveryAttainment.lean#L268) · [扰动](Tests/RecoveryRobust.lean) · [期限](Tests/RecoveryDeadline.lean) · [决策](Tests/RecoveryProgram.lean) · [切换](Tests/RecoveryExecution.lean) |
| 定义 8.1、式 (8.39)–(8.40) | [反例 179](Tests/Counterexamples/PositiveDegree.lean#L179) · [反例 180](Tests/Counterexamples/RecoveryAuthority.lean#L141) · [输入能力](Tests/RecoveryAuthority.lean) · [重启](Tests/RecoveryPhase.lean) · [三阶恢复](Tests/ThirdOrderRecovery.lean) |
| 如何从简化问题返回原问题 | [凸性与迁移判据测试](Tests/PlanningTransfer.lean) · [独立下游求优与恢复协态](integration/Downstream/IntegralDemo/FreeExtremal.lean) |
| 低层递推会改变安全搜索域吗 | [反例 153](Tests/Counterexamples/MovingSearch.lean)核验输入改变时同一候选点的成员关系。[接口回归](Tests/HighUniform.lean)与[独立下游](docs/LibraryUsage.md#high-uniform)检验统一条件的用法。 |
| 冻结最优指令能否满足严格重启条件 | [输入冲突](Tests/Counterexamples/RestartConflict.lean)与[重启裕量测试](Tests/RestartProgram.lean)核对式 (7.16) 和新速差约束能否由同一指令满足。 |
| 高阶可行性条件如何失效 | [相对阶退化](Tests/Counterexamples/HighOrderDegree.lean)、[候选控制模型](Tests/Counterexamples/HighOrderPlant.lean)与[失去可行性的闭环解](Tests/Counterexamples/HighOrderCandidate.lean)。 |
| 怎样验证选定控制和多条约束 | [二阶控制对照](Tests/HighOrderControl.lean)、[式 (4.27) 的调用](Tests/HighOrderFeasibility.lean)与[注 4.1 的共同输入判据](Tests/HighOrderFamily.lean)。 |
| 高阶初值与辅助状态有界性 | [初值正例](Tests/AuxiliaryInitial.lean#L104)、[能量界与越界](Tests/StateBoundedness.lean#L50)、[内部状态无界](Tests/AuxiliaryBoundedness.lean#L121)及[该模型的精确判据](Tests/AuxiliaryBoundedness.lean#L91)。 |
| 式 (3.7) 对一条解和所有解的区别 | [反例 37 的量词核对](Tests/Counterexamples/HOCBFOriginalScope.lean)、[反例 50 的半轴解](Tests/Counterexamples/HOCBFOrbit.lean)及[完整加强反例](Tests/Counterexamples/HOCBFAllSolutions.lean#L242)。 |
| 同一安全初值是否有半轴解 | [延拓测试](Tests/Continuation.lean)与[有限时间逃逸反例](Tests/Counterexamples/HOCBFEscape.lean)对比 $r'=0$ 和 $r'=1+r^2$。 |
| 两类高阶 QP 如何建模 | [普通与增广接口](Tests/HOCBFQP.lean)检验软行、输入重构及有限 QP 表示。[遗漏辅助行](Tests/Counterexamples/HOCBFQP.lean)检验联合约束。 |
| 采样间能否保持安全 | [增广保持](Tests/HeldSafety.lean)、[ACC 首段](Tests/ACCHeldQP.lean)和[采样点最优仍会越界](Tests/Counterexamples/HeldHOCBF.lean)。 |
| 机器人一定会停下吗 | [安全条件下的不可达性](docs/Assumptions.md#robot-symmetry)不蕴含最后停车。[转向与退化](Tests/Robot.lean)给出非零最优转向见证。[代价反例](Tests/Counterexamples/RobotObjective.lean)说明等待可以逐点最优，同时存在原书代价更低的运动方案。 |
| 例 3.2 的二次增益如何保号 | [标量及两级比较测试](Tests/QuadraticComparison.lean)和[ACC 区间结论](Tests/ACCSafety.lean)检验比较原理与原书输入集。 |
| ACC 如何保持自车速度严格为正 | [指数下界及联合可行条件](docs/Assumptions.md#acc-speed)和[Lean 调用示例](docs/LibraryUsage.md#acc-speed)。[反例 56](Tests/Counterexamples/ACCSpeed.lean#L142)验证车距安全仍可能停车。 |
| 初始条件能否推出 ACC 输入可行 | [原书初值及边界例](Tests/ACC.lean)、[两种增益的反例](Tests/Counterexamples/ACC.lean)和[可行的连续轨迹](Tests/ACCTrajectory.lean)分别检验三类结论。 |
| 例 4.4 的速度上界能保证后续可行吗 | [反例 66](Tests/Counterexamples/ACCCandidate.lean#L209)检验只执行候选行的局限。[两条制动轨迹](Tests/ACCBraking.lean)检验同一初值下的其他控制选择和速度界的必要性。 |
| 完整 QP 的可行性与采样执行如何区分 | [式 (4.36)](Examples/ACCQP.lean#L37)和[最优性](Examples/ACCInterval.lean#L74)描述一个时刻。[采样反例](Tests/Counterexamples/ACCHold.lean#L123)和[非最优多步正例](Tests/ACCSampled.lean#L124)、[最优多步正例](Tests/ACCOptimalExecution.lean#L63)检验后继。 |
| 定理 3.2 的哪些版本成立 | [时变相对阶](Tests/TimeVaryingRelativeDegree.lean)、[公开接口测试](Tests/HOCBF.lean)和[双积分器正例](Tests/HOCBFDoubleIntegrator.lean)核对沿解导数、输入选择及自治不变性。 |
| 式 (3.6) 的展开与上确界会带来哪些问题 | [单点检验](Tests/HOCBFExpansion.lean)、[整条轨迹反例](Tests/Counterexamples/HOCBF.lean)和[上确界未取到](Tests/Counterexamples/Unattained.lean#L174)。 |
| 时变集合交怎样保持前向不变 | [右侧保持测试](Tests/TimeVarying.lean)检验局部与整体的关系。[HOBF 正例](Tests/HOBF.lean)验证移动半直线和移动区间。 |
| 定理 3.1 的假设能否放宽 | [二阶反例](Tests/Counterexamples/HOBF.lean)检验交集内条件。[递推测试](Tests/HOBFChain.lean)检查中间层初值与负值延拓。 |
| 初值严格正时能得到什么 | [逐点选增益](Tests/InitialGains.lean)需与[反例 57](Tests/Counterexamples/InitialGains.lean#L93)对照。给定完整证书后，[严格交集测试](Tests/HOBFStrict.lean)给出逐层指数下界。 |
| 如何验证相对阶和沿解的实际导数 | [时变全导数](Tests/TotalDerivative.lean)检验闭区间端点。[相对阶测试](Tests/RelativeDegree.lean)检验两个积分器、区域限制和显式轨迹。 |
| 单点的判据和受限输入能推出什么 | [退化点与变阶](Tests/Counterexamples/RelativeDegree.lean)检验有限阶和轨迹条件。[单点输入集](Tests/Counterexamples/RestrictedInputs.lean)检验输入能否改变导数。 |
| 同一条闭环解是否安全且收敛 | [单积分器](Examples/SingleIntegrator.lean)给出具体证明，[组合示例](Examples/SafeAndConvergent.lean)给出通用推导，[第 2 章测试](Tests/Chapter2.lean)将两者结合并保留定理 2.1、2.2 的两个反例。 |
| 公开接口和基础估计能否独立调用 | [公共接口](Tests/PublicAPI.lean)只导入主库总入口，[基础引理](Tests/Foundations.lean)检查区间解和标量指数估计。 |
| 保持安全集是否就能满足状态约束 | [两种调用方式](docs/LibraryUsage.md#state-domain)及[有界状态域测试](Tests/StateDomain.lean)给出所需条件。[越界反例](Tests/Counterexamples/StateDomain.lean#L45)检验其适用范围。 |
| 同一向量场如何保持多个集合的交集 | [交集调用测试](Tests/Intersection.lean)覆盖二元交集、任意指标族和空族。[交集反例](Tests/Counterexamples/Intersection.lean)说明只在交集上检查输入的局限。 |
| 放宽下降要求后，原约束是否仍可满足 | [有界输入反例](Tests/Counterexamples/BoundedCLF.lean)证明一个状态处的最小残差为 4，严格要求残差非正时没有允许输入。 |
| 两条约束各自可行能否推出联合可行 | [联合可行性测试](Tests/JointFeasibility.lean)核对共同输入和边界情形。[冲突反例](Tests/Counterexamples/JointFeasibility.lean)在同一允许输入集上证明逆推失效。 |
| 分段轨迹能否用作经典解，代价如何累加 | [调用指南](docs/LibraryUsage.md#piecewise)与[速度匹配判据](docs/TheoremIndex.md#ocp-018)区分输入跳变与状态折点。[代价测试](Tests/PiecewiseCost.lean#L101)核对两个目标。 |
| 有限时域代价和约束如何验证 | [分量界与仿射行](Tests/BarrierRows.lean)核对输入限制和不等式方向，[最优性测试](Tests/OptimalControl.lean)在非零目标上分别证明两个最小值。 |
| 原 OCP 可行能否推出 OCP-CBF 可行 | [初始输入冲突](Tests/Counterexamples/OCP.lean)与[有限时间逃逸](Tests/Counterexamples/FiniteEscape.lean)给出两种失败机制。[另两个反例](Tests/Counterexamples/CBFExtension.lean)检验另一方向的假设。 |
| 每个状态处的最优决策是否存在且唯一 | [单积分器解析解](Tests/Pointwise.lean)验证最小值与唯一性。[三个反例](Tests/Counterexamples/Pointwise.lean)展示不可行、多解和有可行点却没有最小点。 |
| 可行反馈能否同时保证安全与跟踪 | [零松弛回归](Tests/FeedbackSafety.lean)和[非零目标跟踪](Tests/RelaxedCLF.lean)展示充分条件。[两个反例](Tests/Counterexamples/RelaxedCLF.lean)区分可行与最优，[反例十五](Tests/Counterexamples/OptimalRelaxation.lean)同时满足硬 CLF 证书和逐点唯一最优。 |
| 区间解如何拼接，更新之间是否会越界 | [区间与延拓](Tests/Interval.lean)、[切换、裕度与时钟](Tests/SampledData.lean)、[采样单积分器示例](Examples/SampledIntegrator.lean)与[两秒保持反例](Tests/Counterexamples/SampledData.lean)检验时间域、周期界和采样检查的局限。 |

## 原书与代码对应

| 原书 | Lean 声明 | 文件 |
| --- | --- | --- |
| 定义 2.1 | `IsClassK`、`IsExtendedClassK` | [Foundations/ClassK](ILeanSafeAutonomyCBF/Foundations/ClassK.lean) |
| 式 (2.11) | `ControlAffineSystem`、`closedLoop` | [Dynamics/ControlAffine](ILeanSafeAutonomyCBF/Dynamics/ControlAffine.lean) |
| 闭环向量场的局部 Lipschitz 性 | `locallyLipschitz_closedLoop` | [Dynamics/ClosedLoop](ILeanSafeAutonomyCBF/Dynamics/ClosedLoop.lean) |
| 解与前向完备性 | `IsSolutionOn`、`IsSolutionFrom`、`IsSolution`、`IsForwardComplete` | [Dynamics/Trajectory](ILeanSafeAutonomyCBF/Dynamics/Trajectory.lean) |
| 定义 2.2、式 (2.12) | `IsForwardInvariant`、`safeSet` | [Invariance/Basic](ILeanSafeAutonomyCBF/Invariance/Basic.lean) |
| 定义 2.2 的推论（项目补充） | `IsForwardInvariant.inter`、`IsForwardInvariant.iInter` | [Invariance/Intersection](ILeanSafeAutonomyCBF/Invariance/Intersection.lean) |
| 式 (2.13)、(2.16) 的 Lie 导数 | `lieF`、`lieG` | [Dynamics/LieDerivative](ILeanSafeAutonomyCBF/Dynamics/LieDerivative.lean) |
| 定义 2.3 | `cbfValue`、`safeInputs`、`IsCBFWith`、`IsCBF` | [CBF/Basic](ILeanSafeAutonomyCBF/CBF/Basic.lean) |
| [紧输入集上的极值](docs/LibraryUsage.md#attainment) | `IsCBFWith.exists_isMaxOn`、`IsCLFWith.exists_isMinOn` | [Constraints/Attainment](ILeanSafeAutonomyCBF/Constraints/Attainment.lean) |
| 正则边界上的前向不变性 | `SafeAutonomyCBF.forwardInvariant_of_boundary` | [Invariance/RegularBoundary](ILeanSafeAutonomyCBF/Invariance/RegularBoundary.lean) |
| [式 (2.6) 的充要条件](docs/LibraryUsage.md#nagumo) | `forwardInvariant_iff_boundary_autonomous`、`forall_forwardInvariantFrom_iff_boundary` | [Invariance/Nagumo](ILeanSafeAutonomyCBF/Invariance/Nagumo.lean) |
| [式 (2.9)–(2.10) 的违反量与距离](docs/LibraryUsage.md#violation) | `barrierViolation`、`barrierViolation_le_exp`、`tendsto_barrierViolation`、`tendsto_infDist_of_errorBound`、`tendsto_infDist_of_compact` | [CBF/Violation](ILeanSafeAutonomyCBF/CBF/Violation.lean) |
| [式 (2.11) 的状态域约束](docs/Assumptions.md#state-domain) | `IsForwardInvariant.mem_of_subset`、`IsForwardInvariant.inter` | [Invariance/Basic](ILeanSafeAutonomyCBF/Invariance/Basic.lean#L32) · [Invariance/Intersection](ILeanSafeAutonomyCBF/Invariance/Intersection.lean#L18) |
| 定理 2.1 | `IsCBFWith.forwardInvariant`、`IsCBFWith.forwardInvariant_input` | [CBF/ForwardInvariance](ILeanSafeAutonomyCBF/CBF/ForwardInvariance.lean) |
| 式 (2.16)、定义 2.4 | `clfValue`、`clfInputs`、`IsCLFWith`、`IsCLF` | [CLF/Basic](ILeanSafeAutonomyCBF/CLF/Basic.lean) |
| 标量指数估计 | `exp_bound_of_deriv`、`exp_bound_of_sq_bound` | [Foundations/ExponentialBound](ILeanSafeAutonomyCBF/Foundations/ExponentialBound.lean) |
| 指数稳定性与收敛 | `IsExponentiallyStableFrom`、`tendsto_zero` | [Stability/Exponential](ILeanSafeAutonomyCBF/Stability/Exponential.lean) |
| 定理 2.2 | `IsCLFWith.exponentiallyStable`、`IsCLFWith.exponentiallyStable_input` | [CLF/ExponentialStability](ILeanSafeAutonomyCBF/CLF/ExponentialStability.lean) |
| 第 2.5 节 · 仿射不等式 | `AffineConstraint`、`AffineConstraint.inputs` | [Constraints/Affine](ILeanSafeAutonomyCBF/Constraints/Affine.lean) |
| 第 2.5.2 节 · 点态联合可行性 | `jointInputs`、`IsJointlyFeasible`、`IsIndividuallyFeasible` | [Constraints/JointFeasibility](ILeanSafeAutonomyCBF/Constraints/JointFeasibility.lean) |
| 式 (2.17)–(2.19) | `OCP`、`cost`、`Admissible`、`Feasible`、`IsFeasible`、`IsOptimal` | [OptimalControl/Problem](ILeanSafeAutonomyCBF/OptimalControl/Problem.lean) · [Constraints/InputBox](ILeanSafeAutonomyCBF/Constraints/InputBox.lean) |
| 式 (2.20) | `OCP.CBFData`、`V`、`cost`、`Feasible`、`exists_slack_iff` | [OptimalControl/CBF](ILeanSafeAutonomyCBF/OptimalControl/CBF.lean) · [Constraints/BarrierRows](ILeanSafeAutonomyCBF/Constraints/BarrierRows.lean) |
| 可行性关系（项目补充） | `Feasible.toOCP`、`IsFeasible.toOCP`、`isFeasible_iff_exists_safe_path` | [OptimalControl/Feasibility](ILeanSafeAutonomyCBF/OptimalControl/Feasibility.lean) · [Foundations/Nonnegative](ILeanSafeAutonomyCBF/Foundations/Nonnegative.lean) |
| 式 (2.21) · 逐点优化 | `PointProblem`、`bestSlack`、`reducedCost`、`IsQuadraticProgram` | [Optimization/QuadraticProgram](ILeanSafeAutonomyCBF/Optimization/QuadraticProgram.lean) · [Optimization/QuadraticCost](ILeanSafeAutonomyCBF/Optimization/QuadraticCost.lean) |
| 式 (2.21) · 与 CBF、CLF 的关系 | `OCP.CBFData.pointwise`、`decisionRow`、`pointwise_hasUniqueOptimum` | [Synthesis/CBFQP](ILeanSafeAutonomyCBF/Synthesis/CBFQP.lean) · [Constraints/InputGeometry](ILeanSafeAutonomyCBF/Constraints/InputGeometry.lean) |
| 带余项的微分不等式与极限 | `relaxed_bound_of_deriv`、`tracking_limsup_le` | [Foundations/RelaxedBound](ILeanSafeAutonomyCBF/Foundations/RelaxedBound.lean) · [Foundations/TrackingBound](ILeanSafeAutonomyCBF/Foundations/TrackingBound.lean) |
| 松弛 CLF 与常目标跟踪 | `RelaxedAlong`、`error_le_exp`、`tendsto_target` | [CLF/Relaxed](ILeanSafeAutonomyCBF/CLF/Relaxed.lean) · [CLF/Tracking](ILeanSafeAutonomyCBF/CLF/Tracking.lean) |
| 式 (2.20)–(2.21) · 从可行性到闭环性质 | `exists_quadratic_bounds`、`FeasibleFeedback.forwardInvariant`、`safe_and_tendsto` | [OptimalControl/QuadraticBounds](ILeanSafeAutonomyCBF/OptimalControl/QuadraticBounds.lean) · [Synthesis/FeedbackSafety](ILeanSafeAutonomyCBF/Synthesis/FeedbackSafety.lean) · [Synthesis/FeedbackTracking](ILeanSafeAutonomyCBF/Synthesis/FeedbackTracking.lean) |
| 任意起点和区间 CBF 判据 | `IsForwardInvariantOn`、`IsForwardInvariantFrom`、`IsSolutionOn.safe_of_cbf` | [Invariance/Interval](ILeanSafeAutonomyCBF/Invariance/Interval.lean) · [Foundations/Nonnegative](ILeanSafeAutonomyCBF/Foundations/Nonnegative.lean) · [CBF/Interval](ILeanSafeAutonomyCBF/CBF/Interval.lean) |
| 有限分段 OCP | `PiecewiseAdmissible`、`PiecewiseFeasible`、`MatchingVelocities`、`cost_eq_sum`、`cbfCost_eq_sum` | [分段模型](ILeanSafeAutonomyCBF/OptimalControl/Piecewise.lean) · [经典解转换](ILeanSafeAutonomyCBF/OptimalControl/PiecewiseClassical.lean) · [代价](ILeanSafeAutonomyCBF/OptimalControl/PiecewiseCost.lean) |
| 跨轨迹积分代价比较 | `isMinOn_integral_sub_iff`、`isMinOn_integral_of_pointwise`、`integral_sq_eq_zero_iff` | [使用示例](docs/LibraryUsage.md#acc-cost) |
| 采样、零阶保持和分段解 | `Schedule.hold`、`IsSampledFeedback`、`IsHeldExecution`、`IsExecution.safe_of_invariant` | [SampledData/Schedule](ILeanSafeAutonomyCBF/SampledData/Schedule.lean) · [SampledData/IntervalSafety](ILeanSafeAutonomyCBF/SampledData/IntervalSafety.lean) |
| 保持期间的安全判据 | `IsHeldExecution.safe_of_cbf`、`IsHeldExecution.safe_of_margin` | [Synthesis/HeldCBF](ILeanSafeAutonomyCBF/Synthesis/HeldCBF.lean) |
| 第 3.5 节 · 高阶逐点控制 | `hocbfQP`、`ihocbfQP`、`BarrierQP.hasUniqueOptimum` | [逐点约束](ILeanSafeAutonomyCBF/Synthesis/HOCBFQP.lean) · [优化条件](ILeanSafeAutonomyCBF/Synthesis/HOCBFQPGeometry.lean) |
| 第 3 章 · 输出与执行投影 | `hocbf_nonneg_on`、`covers_iff_unique_active`、`project_safe_on` | [正阶输出](ILeanSafeAutonomyCBF/HOCBF/OutputSafety.lean) · [时间覆盖](ILeanSafeAutonomyCBF/SampledData/Coverage.lean) · [投影](ILeanSafeAutonomyCBF/Synthesis/HeldProjection.lean) |
| 第 3.5 节 · 标量区间最优决策 | `isOptimal_project_Icc`、`isOptimal_iff_project_Icc` | [投影定理](ILeanSafeAutonomyCBF/Optimization/ScalarInterval.lean) · [下游用法](docs/LibraryUsage.md#scalar-projection) |
| 第 3.5 节 · 保持段安全 | `HasHoldMargin`、`safe_of_hocbf_margin`、`safe_of_ihocbf_margin`、`project_safe` | [保持执行](ILeanSafeAutonomyCBF/Synthesis/HeldSafety.lean) · [下游用法](docs/LibraryUsage.md#hocbf-qp) |
| 第 4.1 节 · 罚权 | `PenaltyCompatibleOn`、`exists_positive_penalty` | [罚权定义](ILeanSafeAutonomyCBF/Feasibility/Zero.lean) · [下游用法](docs/LibraryUsage.md#penalty) |
| 第 4.2 节引言与第 4.2.1 节 · 一阶可行性 | `IsFeasibilityConstraintOn`、`IsConflictFreeOn`、`IsCandidateOn`、`IsClassicalCandidateOn`、`CandidateConditions.corner_solution`、`IsFeasibleWithRow` | [可行性约束](ILeanSafeAutonomyCBF/Feasibility/Recursive.lean) · [增广问题](ILeanSafeAutonomyCBF/Synthesis/FeasibilityQP.lean) · [下游用法](docs/LibraryUsage.md#first-order) |
| 定义 4.1 · 有限时域 | `Schedule.HasNextSolve`、`Schedule.IsFeasibilityConstraintUntil`、`IsFeasibilityConstraintUntil.along` | [主库模块](ILeanSafeAutonomyCBF/Feasibility/FiniteHorizon.lean) · [使用示例](docs/LibraryUsage.md#finite-horizon) |
| 定义 4.3 · 域内同值与状态延拓 | `IsLocalCandidateOn`、`IsStateCandidateOn`、`SameCandidateRowAt`、`CandidateConditions.congr` | [域与延拓](ILeanSafeAutonomyCBF/Feasibility/CandidateDomain.lean) · [边界调用](docs/LibraryUsage.md#candidate-domain) |
| 式 (4.18)–(4.21) · 变号点与光滑下界 | `HasFeasibilityLowerBound`、`.compact_iff`、`.feasible`、`.along`、`.high_along` | [下界与沿解证明](ILeanSafeAutonomyCBF/Feasibility/LowerBound.lean) · [独立调用](docs/LibraryUsage.md#lower-bound) |
| 定义 4.1 · 指定保持段与实际执行 | `IsCertifiedHoldOn`、`.along`、`.forget`、`isCertifiedHoldOn_iff_aligned`、`IsHeldExecution.certifiedHoldOn` | [指定证书](ILeanSafeAutonomyCBF/Feasibility/CertifiedHold.lean) · [零阶保持](ILeanSafeAutonomyCBF/Synthesis/HeldFeasibility.lean) · [使用示例](docs/LibraryUsage.md#certified-hold) |
| 定理 4.3–4.5 · 半开段执行与终点可行性 | `safe_of_cbf_Ico`、`high_endpoint_of_nonempty_Ico`、`highBarrier_of_values_Ico`、`high_feasible_of_hold_Ico` | [比较](ILeanSafeAutonomyCBF/CBF/HalfOpen.lean) · [行值与左极限](ILeanSafeAutonomyCBF/Feasibility/Endpoint.lean) · [采样执行](ILeanSafeAutonomyCBF/Synthesis/HeldEndpoint.lean) |
| 式 (4.27) · 直接残差与保守性 | `highResidualInputs`、`highResidualInputs_nonempty_iff`、`highPointwise_residual_iff`、`highFeasible_residual_iff` | [直接分支](ILeanSafeAutonomyCBF/Synthesis/DirectResidual.lean) · [模型与轨迹](Tests/DirectTrajectory.lean) · [反例 76](Tests/Counterexamples/DirectResidual.lean) |
| 第 4.2.2 节一般理论 · 高阶可行性 | `highFeasibilityBarrier`、`hocbfInputs_nonempty_on_of_highBarrier`、`CandidateConditions.high_corner_solution`、`HighFeasible` | [末行判据](ILeanSafeAutonomyCBF/Feasibility/HighOrder.lean) · [沿解保持](ILeanSafeAutonomyCBF/Feasibility/HighOrderControl.lean) · [下游用法](docs/LibraryUsage.md#high-order) |
| 例 4.4 · 式 (4.28)–(4.35) | `HighFeasibilityComparison`、`HighFeasibilityComparison.common_iff`、`HighFeasibilityComparison.corner_solution` | [比较定理](ILeanSafeAutonomyCBF/Feasibility/Comparison.lean) · [ACC 实例](Examples/ACCComparison.lean) · [下游用法](docs/LibraryUsage.md#acc-example44) |
| 第 4.3 节 · 式 (4.36)–(4.38) | `PointProblem.hasUniqueOptimum_iff_relaxed_Icc`、`Model.program_iff`、`Model.recursive_of_selection` | [通用 QP](ILeanSafeAutonomyCBF/Optimization/RelaxedInterval.lean) · [ACC 逐项核查](docs/Chapter4Coverage.md#acc-case) · [下游调用](docs/LibraryUsage.md#acc-case) |
| 第 5.1 节 · 参数学习 | `Online.Solves`、`Online.Safe` | [搜索与轨迹核查](docs/Chapter5Coverage.md) · [复用](docs/LibraryUsage.md#learning) |
| 第 5.2.1–5.2.5 节 · 可行性学习 | `Online.HasQPPath`、`StateClassifier.core`、`Online.augmented`、`Online.feedbackLabel` | [状态标签](docs/Chapter5Coverage.md#state-labels) · [增广 QP 与泛化](docs/Chapter5Coverage.md#augmented) |
| 第 5.2.6 节 · 机器人控制 | `Online.IrregularOn`、`Online.Window`、`Online.Stationary` | [窗口定理](ILeanSafeAutonomyCBF/Learning/Horizon.lean) · [双圆盘实例](docs/Chapter5Coverage.md#composite) |
| 定义 6.1 与定理 6.1–6.2 | `IsPACBFWith.mem_on`、`IsPACBFWith.strict_iff` | [增广安全](docs/Chapter6Coverage.md#safety) · [严格保持](docs/Chapter6Coverage.md#theorem62) |
| 第 6.3.3 节 · 余量变化与后继可行性 | `Gap.hasDerivWithinAt_margin`、`Gap.step_failure`、`Gap.step_feasible` | [可延续子域](docs/Chapter6Coverage.md#racbf-exit) · [反例 144](docs/Assumptions.md#racbf-144) · [下游验证](docs/LibraryUsage.md#racbf-exit) |
| 第 6.3.3 节 · 双链低层与全域冻结可行性 | `Gap.margin_minimum`、`Gap.uniform_iff`、`Gap.uniform_strict_iff` | [最小余量](docs/Chapter6Coverage.md#racbf-threshold) · [反例 143](docs/Assumptions.md#racbf-143) · [下游验证](docs/LibraryUsage.md#racbf-threshold) |
| 第 6.3.2 节 · 零斜率与辅助输入限制 | `zero_slope_iff`、`auxCap_projection`、`auxCap_compare`、`auxCap_full_iff` | [比较门槛](docs/Chapter6Coverage.md#adaptive-boundary) · [反例 142](docs/Assumptions.md#adaptive-142) · [下游验证](docs/LibraryUsage.md#adaptive-boundary) |
| 第 6.2.3、6.3.2 节 · 真实执行与辅助指令 | `Sampled.robustOptimal_of_coverage`、`Program.robustRun_checked_iff`、`Program.RobustRun.heldFeasible` | [覆盖与一致性](docs/Chapter6Coverage.md#execution) · [反例 140](docs/Assumptions.md#pacbf-140) · [反例 141](docs/Assumptions.md#pacbf-141) · [下游验证](docs/LibraryUsage.md#execution) |
| 式 (6.33) 与定理 6.4 · 最优反馈正则性 | `Halfspace.optimal_iff`、`Halfspace.locallyLipschitzOn`、`Halfspace.feedback` | [充分条件](docs/Chapter6Coverage.md#racbf-feedback) · [反例 139](docs/Assumptions.md#racbf-139) · [下游验证](docs/LibraryUsage.md#racbf-feedback) |
| 式 (6.18)、(6.21)–(6.22) · 辅助方向与最优解 | `isCompact_sublevel_of_lower`、`isCompact_least_sublevel`、`exists_optimal_of_lower` | [存在条件](docs/Chapter6Coverage.md#pacbf-attainment) · [反例 138](docs/Assumptions.md#pacbf-138) · [下游验证](docs/LibraryUsage.md#pacbf-attainment) |
| 式 (6.19)–(6.20)、(6.31)–(6.32) · 跟踪与内部收敛 | `tracking_of_augmented`、`FeasibleOn.tracking`、`fourth_tendsto_of_row` | [数学条件](docs/Chapter6Coverage.md#tracking-convergence) · [反例 136](docs/Assumptions.md#pacbf-136) · [反例 137](docs/Assumptions.md#racbf-137) · [下游验证](docs/LibraryUsage.md#tracking-convergence) |
| 备注 6.3 · 持续饱和与目标调整 | `Recursive.of_next_subset`、`switching_iff_exists_common` | [数学条件](docs/Chapter6Coverage.md#pacbf-retarget) · [反例 135](docs/Assumptions.md#pacbf-135) · [下游验证](docs/LibraryUsage.md#pacbf-retarget) |
| 定理 6.1 与 6.4 · 全时安全解 | `exists_safe`、`exists_safe_of_lipschitz` | [延拓条件](docs/Chapter6Coverage.md#adaptive-existence) · [反例 134](docs/Assumptions.md#racbf-134) · [下游验证](docs/LibraryUsage.md#adaptive-existence) |
| 第 6.2.2 节 · 过程投影 | `Design.safe_of_augmented`、`Design.original_of_augmented` | [数学条件](docs/Chapter6Coverage.md#pacbf-process) · [反例 133](docs/Assumptions.md#pacbf-133) · [调用示例](docs/LibraryUsage.md#pacbf-process) |
| 第 6.2.2 节 · 定理 6.3 条件版 | `Program.exists_optimal`、`Program.recursive_of_invariant`、`IsPACBFWith.held_successor` | [递归条件](docs/Chapter6Coverage.md#theorem63) · [保持段](ILeanSafeAutonomyCBF/Synthesis/AdaptiveFeasibility.lean) |
| 第 6.2.3 节 · 式 (6.23) 与 ACC | `ForceBounds.exists_critical_times`、`RecoveryOn.crossing`、`RobustGap.safe_on`、`Program.RobustRun.paths` | [力界](docs/Chapter6Coverage.md#acc-force) · [恢复](docs/Chapter6Coverage.md#acc-recovery) · [采样反馈](Examples/PACBFPolicy.lean) · [下游复用](docs/LibraryUsage.md#pacbf-acc) |
| 第 6.3 节 · 定义 6.2、定理 6.4 与备注 6.4 | `RACBF.IsRACBFWith`、`IsRACBFWith.region_invariant`、`IsRACBFWith.physical`、`IsRACBFWith.exists_aux_iff` | [定义](ILeanSafeAutonomyCBF/Adaptive/RACBF.lean) · [双链安全](ILeanSafeAutonomyCBF/Adaptive/Relaxation.lean) · [输入消元](ILeanSafeAutonomyCBF/Adaptive/RelaxationInput.lean) · [使用示例](docs/LibraryUsage.md#racbf) |
| 第 6.3.1 节 · RACBF 优化 | `RACBF.Design.point`、`Design.projected_iff`、`Design.unique_optimum`、`Design.recursive_of_buffered`、`RACBF.physical_of_reserve` | [式 (6.33)](ILeanSafeAutonomyCBF/Synthesis/RelaxationQP.lean) · [保持与递归](ILeanSafeAutonomyCBF/Synthesis/RelaxationFeasibility.lean) · [使用示例](docs/LibraryUsage.md#racbf-qp) |
| 第 6.3.3 节 · RACBF-ACC | `RACBF.Gap.safe_on`、`box_iff`、`strict_iff`、`exists_jointHold_iff` | [整段共同输入](docs/LibraryUsage.md#racbf-hold) · [反例 132](docs/Assumptions.md#racbf-132) · [安全与递归](docs/Chapter6Coverage.md#execution633) · [反例 128](docs/Assumptions.md#racbf-128) · [使用示例](docs/LibraryUsage.md#racbf-acc) |
| 第 6.3.2 节 · 两种自适应方法的比较 | `AdaptiveComparison.comparison`、`finite_comparison`、`Sampled.all_transfer`、`dimension_order`、`Hybrid.safe_on` | [比较条件](docs/Chapter6Coverage.md#projection632) · [反例 127](docs/Assumptions.md#adaptive-127) · [使用示例](docs/LibraryUsage.md#adaptive-comparison) |
| 第 7.2.2 节 · 高阶递推一致性 | `HighData.monitorBox`、`HighData.UniformOn`、`HighData.UniformOn.on_hold` | [统一条件](ILeanSafeAutonomyCBF/EventDriven/HighUniform.lean) · [递推族共同界](ILeanSafeAutonomyCBF/EventDriven/HighFamily.lean) · [定理索引](docs/TheoremIndex.md#high-uniform) |
| 第 7.2.2 节 · 规范层与严格改善 | `HighData.highest_eq_of_tower`、`HighData.highest_ne_zero_of_degree`、`HighBound.on_hold_of_tower` | [规范层](ILeanSafeAutonomyCBF/EventDriven/HighestTower.lean) · [局部相对阶](ILeanSafeAutonomyCBF/Dynamics/DegreeBracket.lean) · [单段安全](ILeanSafeAutonomyCBF/EventDriven/TowerSafety.lean) |
| 第 7.2.3 节 · 触零重启 | `watchCols`、`SignBand.signal`、`watched_hold`、`selected_low`、`band_low` | [迟滞监测](ILeanSafeAutonomyCBF/EventDriven/SignBand.lean) · [安全性](ILeanSafeAutonomyCBF/EventDriven/SignSafety.lean) · [下游复用](integration/Downstream/IntegralDemo/SignPolicies.lean) |
| 第 7.2.3 节 · 共同自车与高阶安全 | `exists_relative_iff`、`seven_high`、`relative_high_iff`、`seven_high_pair` | [相容性](ILeanSafeAutonomyCBF/EventDriven/Compatibility.lean) · [高阶安全](ILeanSafeAutonomyCBF/EventDriven/HighNetwork.lean) · [独立下游](integration/Downstream/IntegralDemo/SharedConvoy.lean) |
| 第 7.3 节 · 扰动路径与切换层传递 | `RegularRate.change`、`layer_jump_iff`、`JumpExecution.recursive_iff`、`JumpExecution.of_jump_bound` | [反例 166](Tests/Counterexamples/GapFlip.lean) · [两种修正](docs/Chapter7Coverage.md#gap-jump) · [下游](integration/Downstream/IntegralDemo/GapNoise.lean) |
| 第 7.3 节 · 低速阻力与鲁棒力界 | `signed_quadratic_minimum`、`robust_iff_glb`、`FloorDecision.safe_hold`、`signed_gap_rest_iff` | [反例 167](Tests/Counterexamples/SpeedInfimum.lean) · [反例 168](Tests/Counterexamples/NoRestSolution.lean) · [下游](integration/Downstream/IntegralDemo/GapEnvelope.lean) |
| 第 7.2.1 节 · 算法 1 的重启条件 | `Program.CanRestart`、`Program.guarded`、`Program.guarded_safe_on_hold` | [带裕量的冻结决策](ILeanSafeAutonomyCBF/EventDriven/RestartProgram.lean) · [条件与适用范围](docs/Chapter7Coverage.md#restart-program) |
| 第 7.2.1 节 · 采样间监测安全 | `earlyThreshold`、`Monitor.Sampled`、`Bound.sampled_on_hold`、`IsModelReset.sampled_rate` | [阈值与安全](ILeanSafeAutonomyCBF/EventDriven/SampleGuard.lean) · [采样与重启](ILeanSafeAutonomyCBF/EventDriven/SampleWindow.lean) · [定理索引](docs/TheoremIndex.md#sample-guard) |
| 式 (8.1)–(8.4) · 自由终止时间 | `Plan`、`FreeOCP`、`optimal_iff_same_and_other_times`、`Necessary.optimal_iff` | [问题定义](ILeanSafeAutonomyCBF/OptimalControl/Reference.lean) · [最优性比较](ILeanSafeAutonomyCBF/OptimalControl/FreePlanning.lean) |
| 式 (8.5)–(8.6) · 时间与运行代价 | `IsScale`、`normalized_optimal_iff`、`normalized_le_iff_cross` | [尺度与权重](ILeanSafeAutonomyCBF/OptimalControl/Normalization.lean) · [反例 169](docs/Assumptions.md#free-normalization-169) |
| 式 (8.7)–(8.8) · 给定参考的受扰执行 | `Tracking.Feasible.safe_of_hocbf`、`Tracking.cost_eq_zero_iff`、`Tracking.Feasible.planning_optimal_iff` | [执行与跟踪](ILeanSafeAutonomyCBF/OptimalControl/ReferenceTracking.lean) · [假设与范围](docs/Chapter8Coverage.md#execution) |
| 式 (8.9)–(8.14) · 极值方程 | `FreeOCP.LinearModel`、`Extremal`、`Complementary`、`augmented` | [哈密顿函数](ILeanSafeAutonomyCBF/OptimalControl/Hamiltonian.lean) · [约束乘子](ILeanSafeAutonomyCBF/OptimalControl/HamiltonianRows.lean) |
| 自由终时 · 最优性必要条件 | `TimeLocal.variation_zero`、`timeLocal_extremal`、`timeLocal_augmented` | [内点](ILeanSafeAutonomyCBF/OptimalControl/TripStationarity.lean) · [边界](ILeanSafeAutonomyCBF/OptimalControl/TripBoundary.lean) |
| 简化规划 · 充分条件 | `TimeProfile.optimal_iff_stationary`、`Relaxation.optimal_iff_feasible` | [全局比较](ILeanSafeAutonomyCBF/OptimalControl/PlanningTransfer.lean) |
| 式 (8.24)–(8.26) · 硬约束 | `FreeOCP.hardInputs`、`Tracking.Execution.physical_of_hardInputs`、`FreeOCP.scalar_hardInputs_iff` | [三族硬约束](ILeanSafeAutonomyCBF/OptimalControl/HardRows.lean) · [调用示例](docs/LibraryUsage.md#hard-limits) |
| 式 (8.27)–(8.34) · 联合控制器 | `Tracking.JointOptimal`、`Tracking.ocbf`、`Tracking.OCBFRun.safe` | [连续问题](ILeanSafeAutonomyCBF/Synthesis/OCBFContinuous.lean) · [采样执行](ILeanSafeAutonomyCBF/Synthesis/OCBFHold.lean) · [调用示例](docs/LibraryUsage.md#joint-controller) |
| 式 (8.35)–(8.38) · 一阶恢复 | `Recovery.RobustLower`、`Recovery.Evolves.hit_of_rate`、`Tracking.ValidRecovery.safe_after` | [首次到达](ILeanSafeAutonomyCBF/Recovery/Deadline.lean) · [受扰恢复](ILeanSafeAutonomyCBF/Synthesis/RecoveryExecution.lean) · [调用示例](docs/LibraryUsage.md#first-order-recovery) |
| 定义 8.1、式 (8.39)–(8.40) · 高阶恢复 | `Recovery.positiveDegree`、`Recovery.Phase.reach`、`Recovery.recovery_by` | [控制能力](ILeanSafeAutonomyCBF/Recovery/Authority.lean) · [时间上界](ILeanSafeAutonomyCBF/Recovery/FiniteTime.lean) · [调用示例](docs/LibraryUsage.md#high-recovery) |

### 定义中的约定

* 定义 2.1 用实函数和区间上的谓词表示。一般集合上的 `ClassKOn` 始终要求[零点归一化](docs/Assumptions.md#class-k-zero)，即使集合不含零点。普通 K 类函数在 $[0,a)$ 上 Lipschitz、严格递增且满足 $\alpha(0)=0$，非负值域由 `IsClassK.mapsTo` 推出。扩展 K 类按原文第二句在 $[-b,a)$ 上要求严格递增和零点归一化。`IsExtendedClassK.restrict` 说明加上 Lipschitz 条件后可限制为普通 K 类。为容纳无界的安全函数值，`IsClassKFor` 也接受定义在整个非负半轴上的 K 类函数。
* 状态空间和输入空间取实赋范空间，包含书中的有限维欧氏空间。系统写作 $\dot x=f(x)+g(x)u$，其中 $g(x)$ 是连续线性映射。输入集闭，$f,g$ 局部 Lipschitz。安全性针对 $C=\{x\mid b(x)\ge 0\}$，其他状态约束需另行编码。
* `IsSolutionOn F x T` 用 `HasDerivWithinAt` 在时间域 $T$ 内表达微分方程。`IsSolutionOn.mono` 将解限制到更小的时间域。`IsSolution` 取 $T=[0,\infty)$，在零点只要求右导数。定义 2.2 量化所有这样的解。书中假设的全局解存在性由 `IsForwardComplete` 单独表达。给出这项假设后，`IsForwardInvariant.exists_safe_solution` 对每个安全初值给出全局安全解。
* `S.IsCBF b` 表示存在 $\alpha$ 使 `S.IsCBFWith b α` 成立。后者包含 $b\in C^1$、K 类条件、式 (2.13) 和 $b(x)=0\Rightarrow L_gb(x)\ne0$。上确界取在扩展实数 `EReal` 中，允许无界输入集，也避免将空集的上确界误算为零。

## 定理 2.1 的假设和证明

式 (2.13) 对所有允许输入取上确界。定理使用实际选择的控制量，要求对每个 $t\ge0$ 和每个 $x\in C$ 都有

$$
k(t,x)\in U,\qquad L_f b(x)+L_g b(x)k(t,x)+\alpha(b(x))\ge0.
$$

这正是 `k (t, x) ∈ S.safeInputs b α x`。反馈版本要求 $k$ 对时间和状态联合局部 Lipschitz。时间输入版本取 $k(t,x)=u(t)$，只要求 $u$ 在非负半轴上 Lipschitz。证明以给定的控制器及其逐点不等式为前提，没有从上确界推断最大值可取或安全控制器存在。若输入集紧，[CBF-011](docs/TheoremIndex.md#cbf-011) 在每个安全点给出使该行取到最大值的安全输入。仅有闭性时见[反例二十八](docs/Assumptions.md#unattained-cbf)。

1. 记闭环向量场为 $F(t,x)$。当 $b(z)=0$ 时，利用 $\alpha(0)=0$ 得 $Db(z)F(t,z)\ge0$。由 $L_g b(z)\ne0$ 可选方向 $v$ 使 $Db(z)v>0$。
2. 对边界时刻 $a$，令 $y_\varepsilon(t)=x(t)+\varepsilon(t-a)v$。设 $L$ 为 $F$ 的局部 Lipschitz 常数。在 $b(y_\varepsilon(t))=0$ 处，记 $D=Db(y_\varepsilon(t))$，则

   $$
   \frac{d}{dt}b(y_\varepsilon(t))
   \ge \varepsilon\bigl(Dv-\lVert D\rVert L|t-a|\lVert v\rVert\bigr).
   $$

   由 $Db$ 连续，可取一个对所有充分小的正 $\varepsilon$ 都有效的右侧时间区间，使括号严格为正。
3. 用 Mathlib 的严格边界比较引理证明扰动轨迹在该区间内安全。令 $\varepsilon\downarrow0$ 得原轨迹局部安全，再用闭区间上的连续归纳法推广到任意 $[0,T]$。整个证明只在零水平集使用向内条件，允许边界切向运动。

### 为什么要对每个安全状态检查控制律

[单积分器示例](Examples/SingleIntegrator.lean)取 $\dot x=u$、$b(x)=x$、$\alpha(r)=r$，安全条件为 $u+x\ge0$。反馈 $k(t,x)=-x$ 和时间输入 $u(t)=0$ 都满足定理。

[`path_only_counterexample`](Tests/Chapter2.lean) 取 $u(t)=-2t$ 和 $x(t)=-t^2$。沿这条轨迹，只有 $t=0$ 时状态安全，此时不等式成立，但 $x(1)=-1$。因此只检查一条轨迹尚未越界的那些时刻，无法推出前向不变性。

## 定义 2.4 与定理 2.2

### 控制 Lyapunov 函数与控制器的选择

`S.IsCLF V` 表示存在正实数 $c_1,c_2,c_3$ 使 `S.IsCLFWith V c₁ c₂ c₃` 成立。后者要求 $V\in C^1$，并对每个状态 $z$ 满足

$$
c_1\|z\|^2\le V(z)\le c_2\|z\|^2,\qquad
\inf_{w\in U}\bigl[L_fV(z)+L_gV(z)w+c_3V(z)\bigr]\le 0.
$$

下确界取在 `EReal` 中，允许输入集无界，也不预设下确界能取到。用 `S.clfValue V c₃ z u` 表示方括号内的值。定理 2.2 中“控制器满足式 (2.16)”按实际选择理解，即 $u\in U$ 且这个值非正，对应 `u ∈ S.clfInputs V c₃ z`。必须沿用定义中的同一个 $c_3$。若输入集紧，[CLF-005](docs/TheoremIndex.md#clf-005) 在任意状态给出使该行取到最小值的合格输入。仅有闭性时见[反例二十九](docs/Assumptions.md#unattained-clf)。

### 指数估计

对任意初始时刻 $t_0$，`IsSolutionFrom F x t₀` 表示定义在 $[t_0,\infty)$ 上的解，在起点使用右导数。取 $t_0=0$ 时与 `IsSolution F x` 等价。`IsSolution.fromTime` 可以把已有的解限制到更晚的起点。

1. `IsCLFWith.value_le_exp` 沿一条给定解使用链式法则。若实际输入对所有 $t\ge t_0$ 都满足下降约束，则 $\dot V(x(t))+c_3V(x(t))\le 0$。因此 $e^{c_3(t-t_0)}V(x(t))$ 单调不增，得到 $V(x(t))\le e^{-c_3(t-t_0)}V(x(t_0))$。
2. `IsCLFWith.norm_le_exp` 将两侧二次界代入，再开平方，得到

$$
\|x(t)\|\le \sqrt{\frac{c_2}{c_1}}\,
e^{-\frac{c_3}{2}(t-t_0)}\|x(t_0)\|,\qquad t\ge t_0.
$$

3. `IsCLFWith.exponentiallyStable` 要求反馈 $k(t,z)$ 在每个时刻 $t\ge t_0$ 和每个状态 $z$ 上选出合格输入。`IsCLFWith.exponentiallyStable_input` 对时间信号 $u(t)$ 要求沿每条相应解都满足该条件。两者给出同一组与初值无关的增益和衰减率。若只检查一条解，可直接对它应用前两步。与定理 2.1 的单轨迹反例不同，这里的下降约束在整个时间区间都成立。

原书假设控制器 Lipschitz 连续。上述估计针对已给出的解，无须再用控制器的正则性，因此也适用于书中的 Lipschitz 控制器。`IsExponentiallyStableFrom` 记录增益、速率为正和所有解的范数界。`eq_zero` 证明原点保持不变，`tendsto_zero` 证明解收敛到原点。若另给出原书的前向完备性假设，`exists_convergent_solution` 从时刻零的任意初值构造存在性结论。这里没有从下确界条件推导控制器或全局解的存在性。

### 单积分器检验

[单积分器示例](Examples/SingleIntegrator.lean)验证 $\dot x=u$、$U=\mathbb R$、$V(x)=x^2$ 和 $(c_1,c_2,c_3)=(1,1,2)$。实际约束为 $2xu+2x^2\le 0$。

* `neg_feedback_stable` 取反馈 $u=-x$，得到增益 1、衰减率 1。`neg_feedback_complete` 用显式解 $x(t)=e^{-t}x(0)$ 验证前向完备性。
* [`inf_only_counterexample`](Tests/Chapter2.lean) 取 Lipschitz 输入 $u=0$ 和常值解 $x(t)=1$。定义中的下确界条件处处成立，但此时实际约束左端等于 2。对任意 $M,r>0$，取 $t=M/r$，假设的指数界将推出 $1\le M e^{-M}<1$。这说明仅凭下确界条件无法保证任意允许输入都稳定系统。

## 第 2.5 节 · 点态联合可行性

固定时刻和状态，设 $D$ 是允许输入集，$C_i$ 是第 $i$ 条约束允许的输入集。联合可行要求 $D\cap\bigcap_i C_i$ 非空。共同输入可以逐条复用，因此[联合可行推出分别可行](docs/TheoremIndex.md#con-003)。

反过来，在 $D=[-1,1]$ 中，$u=1$ 满足 $u\ge1$，$u=0$ 满足 $u\le0$。若存在共同输入，就有 $1\le u\le0$，矛盾。详见[反例证明](Tests/Counterexamples/JointFeasibility.lean)和[接口用法](docs/LibraryUsage.md#joint)。

## 第 2.5 节 · OCP 与 OCP-CBF 的可行性

固定初值、输入盒、动力学和时域。若 $b(x_0)\ge0$ 且 $r<0$ 时 $\alpha(r)\le0$，则式 (2.20) 的每条可行轨迹都满足原安全约束。[充要条件 OCP-009](docs/TheoremIndex.md#ocp-009) 进一步说明，OCP-CBF 可行当且仅当原问题至少有一条可行轨迹，其实际控制在全程满足 CBF 不等式。自由实值松弛可以吸收 CLF 行。

**逆向一般不成立。** 原问题的安全轨迹可能违反 CBF 行。即使每个安全状态都有合格输入，也可能没有满足该行且延续到终点的解。详见[证明与四个反例](docs/Assumptions.md#ocp)和[调用方法](docs/LibraryUsage.md#ocp)。这里的可行性只涉及约束，代价可积和取得最小值另行检查。

## 第 2.5 节 · 式 (2.21) 的逐点优化

固定当前状态 $x$。在自由松弛下，式 (2.21) 可行当且仅当存在满足输入界与 CBF 行的控制。若 $p_t>0$，给定可行输入 $u$ 后最优松弛量为

$$
\delta_r^*(u)=\max\{0,L_fV(x)+L_gV(x)u+\epsilon V(x)\}.
$$

当输入盒紧、问题可行且控制代价关于输入连续时，[最优决策存在](docs/TheoremIndex.md#qp-009)。若输入属于实内积空间，控制代价为 $\lVert u\rVert^2$ 且 $p_t>0$，则[最优决策唯一](docs/TheoremIndex.md#qp-010)。[调用示例](docs/LibraryUsage.md#pointwise)展示如何从定义 2.3 的证书推导这些结论。[反例十二](docs/Assumptions.md#case-12)说明仅要求严格递增仍可能没有最小点。上述结论只针对当前状态。

## 第 2.5 节 · 可行反馈的安全性与松弛 CLF 估计

在整个安全集上选择可行决策 $(k(t,z),\delta(t,z))$。若具有匹配的 CBF 证书且 $k$ 局部 Lipschitz，[定理 2.1 的反馈推论](docs/TheoremIndex.md#fb-002)保证从安全初值出发的全局解始终安全。沿同一条解记 $d(t)=\delta(t,x(t))$。若 $\dot V\le -\epsilon V+d(t)$，则跟踪精度取决于实际松弛量。

* 若 $d(t)\le M$、$M\ge0$，且安全集内 $V(z)\ge c_1\lVert z-K\rVert^2$、$c_1>0$，则[误差上极限](docs/TheoremIndex.md#fb-006)至多为 $\sqrt{M/(\epsilon c_1)}$。
* 若 $d(t)\to0$，有限维下的正定目标二次型保证[状态收敛到常目标](docs/TheoremIndex.md#fb-007)，即 $x(t)\to K$。零松弛时还可得到[指数估计](docs/TheoremIndex.md#rclf-007)。

[反例三十](Tests/Counterexamples/JumpingFeedback.lean#L255)中，每个状态都有唯一最优决策，但所有可行反馈都会在安全集内部跳变。此时无法直接调用 [FB-002](docs/TheoremIndex.md#fb-002)。本例代入最优反馈后得到 $\dot y=-y$，可[独立证明安全性](Tests/Counterexamples/JumpingFeedback.lean#L271)。

[反例十五](Tests/Counterexamples/OptimalRelaxation.lean)中，从 $x(0)=1$ 出发，零松弛反馈能安全收敛到目标 $0$，但逐点唯一最优反馈使状态一直停在 $1$。两者在式 (2.21) 下的初始瞬时代价分别为 $25$ 和 $20$。但在 $[0,1]$ 上，[零松弛反馈的全程代价](docs/Assumptions.md#horizon-cost)在式 (2.17) 下小于 $37/6$，在式 (2.20) 下小于 $31/6$，均严格低于逐点最优反馈的 $17$ 和 $20$。详见[证明与反例分析](docs/Assumptions.md#feedback)和[Lean 调用示例](docs/LibraryUsage.md#feedback)。这些跟踪结论针对连续时间反馈。

## 第 2.5 节 · 采样控制、零阶保持与采样间安全

只在 $t_n$ 计算 $u_n=k(t_n,x(t_n))$，并将该输入保持到下一次更新。控制信号在 $[t_n,t_{n+1})$ 上取值 $u_n$。每段解在闭区间上使用本段输入，相邻段的状态在交界处相等。只要初值安全、每段从安全初值保持安全且所有目标时刻都被覆盖，就可[拼接出全程安全的结论](docs/TheoremIndex.md#sd-015)。

**如何检查一段保持期间的安全性？** 可以直接证明整段 CBF 行非负，也可以证明该行在段内最多下降 $L_n(t-t_n)$，再在采样时留出至少 $L_n(t_{n+1}-t_n)$ 的裕度。两种判据都要检查区间和障碍函数的条件。见[调用示例](docs/LibraryUsage.md#sampled)和[完整假设](docs/Assumptions.md#sampled)。

对单积分器 $\dot x=u$、$U=\mathbb R$、安全集 $[0,\infty)$ 和采样反馈 $u_n=-x(t_n)$，从全部非负初值出发始终安全的[精确周期条件](Examples/SampledIntegrator.lean#L180)是 $0<T\le1$。若初值固定为零，任意正周期下状态都恒为零。用 `import Examples.SampledIntegrator` [调用示例](docs/LibraryUsage.md#sampled-integrator)。该阈值只适用于上述模型和反馈。[反例十八](Tests/Counterexamples/SampledData.lean#L194)进一步说明，即便每次更新时状态安全且 CBF 行严格为正，段内仍可能越界。

## 版本管理

单独升级 Lean 工具链或 Mathlib 只触发常规验证，不创建项目标签或 GitHub Release。正式发布前，在默认分支上手动运行 [Project release check](.github/workflows/release-check.yml)，输入项目标签和完整提交号。预检只读，核对 [Lake 版本](lakefile.toml)、[版本记录](CHANGELOG.md)、[编号历史](docs/TheoremHistory.tsv)和该提交的推送 CI。预检通过后，维护者另行按[项目发布流程](docs/Release.md)创建标签和 Release，保留已发布标签的原提交。

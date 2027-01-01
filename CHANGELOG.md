# 版本记录

## 未发布

### 第 8.2.3.2 节 · 正阶与高相对阶约束的安全恢复

- 以 `v0.7.0` 为稳定基线，承接 [PR #89](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/89) 的合并提交 `8a89d1b` 及其[主分支验证](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/53145220892)。形式化[定义 8.1 和式 (8.39)–(8.40)](docs/Chapter8Coverage.md#degree8232)。分别登记[反例 179](docs/Assumptions.md#positive-degree-179)与[反例 180](docs/Assumptions.md#recovery-authority-180)。
- 建立[最高阶正裕量判据](docs/Chapter8Coverage.md#authority8232)，证明[单段降阶](docs/Chapter8Coverage.md#phase8232)、[多段有限时间恢复和时限](docs/Chapter8Coverage.md#finite8232)。验证[二阶下游](docs/LibraryUsage.md#high-recovery)及[三阶正例](Tests/ThirdOrderRecovery.lean)。严格恢复与后续保持单独列明条件。
- 新增 [FOC-203](docs/TheoremIndex.md#foc-203) 至 [FOC-240](docs/TheoremIndex.md#foc-240)。开发版共 305 个专题模块、1832 条公开定理与引理、180 个编号反例、99 个下游模块。[路线 12](docs/BookMap.md#step-12) 完成 3/3。项目版本不变。

### 第 8.2.3.1 节 · 一阶约束的有限时间恢复

- 稳定基线 `v0.7.0`，开发基线为 [PR #88](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/88) 的合并提交 `4bfd0c0`。[该基线的主分支验证](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/53091359666)通过。新增 6 个专题模块、7 个测试模块和 1 个[下游模块](docs/LibraryUsage.md#first-order-recovery)。
- [式 (8.35)–(8.38)](docs/Chapter8Coverage.md#robust8231) 覆盖范数球及分量盒裕量、正标称增长、积分奖励、最优解取到性、累计净增长与恢复期限、普通安全行的恢复。独立登记[反例 176](docs/Assumptions.md#recovery-rate-176)、[反例 177](docs/Assumptions.md#recovery-noise-177)和[反例 178](docs/Assumptions.md#recovery-attainment-178)。
- 新增 [FOC-163](docs/TheoremIndex.md#foc-163) 至 [FOC-202](docs/TheoremIndex.md#foc-202)。该阶段共 300 个专题模块、1794 条公开定理与引理、178 个编号反例、98 个下游模块。[路线 12](docs/BookMap.md#step-12) 完成 2/3，第三项已完成一阶部分。项目版本不变。

### 第 8.2.2.3 节 · 联合控制器与采样执行

- 稳定基线 `v0.7.0`，开发基线为 [PR #87](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/87) 的合并提交 `efc51a8`。[前一阶段主分支验证](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/53011699905)通过。新增 4 个专题模块、4 个测试模块和 1 个[独立下游模块](docs/LibraryUsage.md#joint-controller)。
- [式 (8.27)–(8.34)](docs/Chapter8Coverage.md#rows8223) 增加联合积分、点态 QP、采样保持与重启的接口。证明共同可行判据、代价比较、末层罚权单调性与多段受扰安全的充分条件。[反例 174](docs/Assumptions.md#ocbf-hold-174) 和[反例 175](docs/Assumptions.md#ocbf-cost-175) 分别检验首个输入的保持与逐时最优性迁移。
- 新增 [FOC-134](docs/TheoremIndex.md#foc-134) 至 [FOC-162](docs/TheoremIndex.md#foc-162)。该阶段共 294 个专题模块、1754 条公开定理与引理、175 个编号反例、97 个下游模块。路线第 12 项完成 2/3。未调整项目版本。

### 第 8.2.2.2 节 · 三族硬约束与扰动安全

- 以 `v0.7.0` 和 [PR #86](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/86) 合并提交 `fe042a9` 为基线。[前一阶段主分支验证](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52988915523)通过。新增 5 个专题模块、4 个测试模块和 1 个[独立下游](docs/LibraryUsage.md#hard-limits)。
- 形式化[式 (8.24)–(8.26)](docs/Chapter8Coverage.md#hard8222)，证明沿受扰解保持安全的充分条件、有界标量输入共同可行的充要条件，登记[反例 172](docs/Assumptions.md#hard-noise-172)和[反例 173](docs/Assumptions.md#lower-noise-173)。
- 新增 [FOC-107](docs/TheoremIndex.md#foc-107) 至 [FOC-133](docs/TheoremIndex.md#foc-133)。该阶段共 290 个专题模块、1725 条公开定理与引理、173 个编号反例、96 个下游模块。路线第 12 项仍为 1/3。

### 第 8.2.2 节引言与第 8.2.2.1 节 · 时变参考与软跟踪

- [式 (8.15)–(8.23)](docs/Chapter8Coverage.md#physical822) 新增 5 个专题模块、36 条公开定理与引理（[FOC-071](docs/TheoremIndex.md#foc-071) 至 [FOC-106](docs/TheoremIndex.md#foc-106)）及 1 个下游模块。该阶段共 285 个专题模块、1698 条公开定理与引理、171 个编号反例、95 个下游模块。
- [反例 171](docs/Assumptions.md#frozen-target-171) 检验遗漏参考导数的影响。另证原式比值和的一致性条件、均值修正与误差输入系数抵消判据。
- 建立带松弛与扰动的[名义和鲁棒跟踪估计](docs/Chapter8Coverage.md#estimate822)。[下游算例](docs/LibraryUsage.md#moving-reference)验证实际扰动通过反馈参考产生的投影。

### 第 8.2.1 节 · 最优轨迹规划

- 新增 7 个专题模块、39 条公开定理与引理（[FOC-032](docs/TheoremIndex.md#foc-032) 至 [FOC-070](docs/TheoremIndex.md#foc-070)）、1 个编号反例和 1 个独立下游模块。开发版共 280 个专题模块、1662 条公开定理与引理、170 个编号反例、94 个下游模块。
- [式 (8.9)–(8.14)](docs/Chapter8Coverage.md#hamiltonian)覆盖线性动力学、增广与简化哈密顿函数、互补、横截和协态条件。验证活跃上界与零乘子的相容性，分别证明双侧与单侧变分在单位位移模型中的结论。
- [反例 170](docs/Assumptions.md#stationarity-170)验证终时局部最优、逐时极小与全部简化极值方程仍不足以推出全局最优。证明[最优值凸性判据及简化模型迁移条件](docs/Chapter8Coverage.md#transfer)。[下游验证](docs/LibraryUsage.md#free-extremal)从全局最优性恢复协态，并给出可行但不满足极值方程的对照。
- [路线 12](docs/BookMap.md#step-12) 完成第一项，已验收 1 / 3。结果限定于所列假设，未建立一般状态约束极小值原理。项目版本保持 `0.7.0`。

### 第 8.1 节 · 自由终止时间、代价归一化与参考跟踪

- 新增 4 个专题模块、31 条公开定理与引理（[FOC-001](docs/TheoremIndex.md#foc-001) 至 [FOC-031](docs/TheoremIndex.md#foc-031)）、1 个编号反例和 1 个独立下游模块。开发版共 273 个专题模块、1623 条公开定理与引理、169 个编号反例和 93 个下游模块。
- [式 (8.1)–(8.4)](docs/Chapter8Coverage.md#planning)将终止时间纳入候选过程，区分硬终端约束与终端罚项，给出同一时域和不同时域的最优性比较判据。
- [式 (8.5)–(8.6)](docs/Chapter8Coverage.md#normalization)核对共同正尺度下的权重换算、两个端点与尺度变化时的比较条件。[反例 169](docs/Assumptions.md#free-normalization-169)按各自时域取代价上确界，原问题固定 $\beta=1$。取 $\alpha=1/2$ 时，归一化问题与原问题没有共同最优解。[同一算例取 $\alpha=9/10$](Tests/FreePlanning.lean#L80) 时，最优解集保持不变。
- [式 (8.7)–(8.8)](docs/Chapter8Coverage.md#execution)在给定扰动和参考时域上定义输入跟踪问题。新增[受扰执行测试](Tests/ReferenceTracking.lean)和[独立下游示例](integration/Downstream/IntegralDemo/FreeReference.lean)，分别核查跟踪、沿解安全与规划最优性所需的条件。
- [路线 12](docs/BookMap.md#step-12) 第一项进行中，三项验收仍为 0 / 3。第 8.2.1 节的最优性必要条件留待后续推导。项目版本保持 `0.7.0`。

## v0.7.0 · 2026-12-30

**第 7 章 · 未知动力学与事件触发控制**　[发布验证](docs/Release.md#v0-7-0) · [逐式核查](docs/Chapter7Coverage.md) · [独立下游](docs/LibraryUsage.md#chapter7-snapshot)

[正式发布](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/releases/tag/v0.7.0)，标签指向 [`04728be`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/04728bed677428065fa6bb4cdd22fdf8a4e0caef)。[主分支 CI](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52700829091)、[发布预检](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52704771828)和[标签 CI](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52752062430) 均通过。独立下游项目按 `v0.7.0` 解析至同一提交，92 个模块均通过编译及内核重放。

主分支[使用指南](docs/LibraryUsage.md)已补上 `UnknownACC` 示例首行的 `module`。使用标签快照中的该片段时，请在 `import all` 前补上这一行。

- 新增 71 个专题模块、436 条公开定理与引理、24 个编号反例和 32 个下游模块。全库共 269 个专题模块、1592 条公开定理与引理、168 个编号反例、92 个下游模块。
- [模型匹配](docs/Chapter7Coverage.md#matching)区分坐标阶、输出阶和受限输入可行性。[定理 7.1](docs/Chapter7Coverage.md#robust721)与[定理 7.2](docs/Chapter7Coverage.md#high-hold)给出单保持段条件版。跨段安全另需重启、低层衔接与时间覆盖。
- [多智能体推广](docs/Chapter7Coverage.md#multi-agent)核查同一输入、物理相容性与符号监测。[未知车辆动力学 ACC](docs/Chapter7Coverage.md#acc73)覆盖采样间安全、有限步递归可行性、扰动跳变与低速解存在性。实际应用仍须提供相应执行证书。
- [最终复审报告](docs/第7章_最终复审与版本发布条件核查_8838bfb.pdf)确认初审 18 项全部关闭。[复审的 9 项 P3](docs/Chapter7Remediation.md#final-review)已处理，涵盖反例辅助证据、进度、时域量词、极值比较、尾段复验及定理索引。
- 保留 `v0.6.0` 既有的 1156 条公开编号和类型指纹。新增的 22 条 MDL 与 414 条 EVT 记录保留 `v0.7.0-dev` 标识。Lean 与 Mathlib 均为 `v4.37.0-rc2`。

### 开发与整改记录

以下记录按开发时点保留。当时的版本号、进度和工作范围均对应各自批次。

### 第 7 章 · P3-03 反例直链核对及三项 P3 联合验收

- 新增[反例直链登记表](docs/CounterexampleLinks.tsv)。按编号核对主声明、辅助证据与整文件链接，修复跨文件错号及同文件错声明两类漏报。补充早期章节的编号和辅助用途，保留原证明与历史编号。
- [故障测试](scripts/test_evidence.py)覆盖审查报告的四类错链及一类合法对照，另核对同名异文件、用途互换、组链接与登记错误。参见[入库规则](docs/TheoremAdmission.md#case-sources)。
- [三项 P3](docs/Chapter7Remediation.md#p3-joint)共同核查 EVT-051、EVT-053 和 EVT-133，完成第 7 章审查列出的 18 项整改。主库接口与版本保持不变。

### 第 7 章 · P3-02 一次制动后的永久保持

- [独立下游](docs/LibraryUsage.md#brake-tail)新增二阶制动轨迹、鲁棒界与永久末段三个模块。直接调用 [EVT-133](docs/TheoremIndex.md#evt-133) 从一次触界和末次衔接推出整个未来半轴的位置安全。
- [低层跳变回归](Tests/EventTailLink.lean#L39)复用已有标量切换，验证输出连续与前缀安全仍不足以推出末次 `LayerLink`。修订索引假设与[验收记录](docs/Chapter7Remediation.md#p3-02)，保留公开接口、编号和项目版本。

### 第 7 章 · P3-01 单段安全与事件点可行性的索引修订

- [P2 联合验收](docs/Chapter7Remediation.md#p2-final)已随 [PR #80](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/80) 合入 [`ce0f30f`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/ce0f30f6ceec09ab7ad1f458036f8e962e1ddba0)，[主分支验证](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52549415861)通过。[P3-01](docs/Chapter7Remediation.md#p3-01) 在此基线上完成本地整改，累计 16 / 18。项目版本保持 `0.6.0`。
- [EVT-051](docs/TheoremIndex.md#evt-051) 区分三个域和切换端点。[EVT-053](docs/TheoremIndex.md#evt-053) 补充沿解解释的条件，链接 [P2-02 的正反例](docs/Chapter7Coverage.md#model-clf)。两个公开声明、编号和类型保持不变。
- 扩展现有 [RobustHold](integration/Downstream/IntegralDemo/RobustHold.lean#L108) 和 [ModelCLF](integration/Downstream/IntegralDemo/ModelCLF.lean#L144) 客户端，验证非全空间证书域及常松弛 $1\le d<5$ 的精确范围。

### 第 7 章 · P2-11 低速阻力、鲁棒力界与保持解

- 新增 [30 条公开结论](docs/TheoremIndex.md#speed-floor)。[P2-10 与 P2-11 联合验收](docs/Chapter7Remediation.md#p2-final)共新增 53 条，P2 完成 11 / 11，第 7 章累计整改 15 / 18。版本保持 `0.6.0`。
- 登记[反例 167](docs/Assumptions.md#speed-167)和[反例 168](docs/Assumptions.md#rest-168)。分别检验带符号阻力在跨零盒上的最小点缺失和允许输入下零初速经典解不存在。
- [正速路线与下确界路线](docs/Chapter7Coverage.md#speed-floor)保留原有最小点接口，补充力约束等价式、下界保守性和零速起步判据。[独立下游](docs/LibraryUsage.md#speed-floor)验证新旧 QP 相等、可执行最优力和无经典保持解的唯一最优力。

### 第 7 章 · P2-10 扰动路径、两侧读数与第一层传递

- 在 [PR #79](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/79) 合并后的 [`8fda2e9`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/8fda2e976e816a44f45287741997fee2ff3f1f5b) 上新增 [23 条公开结论](docs/TheoremIndex.md#gap-jump)。[整改台账](docs/Chapter7Remediation.md#p2-10)累计完成 14 / 18，版本保持 `0.6.0`。
- 独立登记[反例 166](docs/Assumptions.md#flip-166)。Lean 证明逐时均匀分布保持及该构造下联合失败概率 $1/4$、条件失败概率 $1/3$，并验证切换两侧均有正车距余量的实际轨迹。
- [连续路径与显式跳变](docs/Chapter7Coverage.md#gap-jump)分别补充逐通道变化界、跳量的精确阈值、右侧重采样与按新力重启。[独立下游](docs/LibraryUsage.md#gap-jump)验证 600 段正例和原共同速率接口的兼容性。

### 第 7 章 · P2-09 高阶证书与共同自车

- [反例 165](docs/Assumptions.md#projection-165)验证了共同指令与逐对安全不能单独保证同一自车可实现。保留 EVT-166，补充其投影条件说明。
- 新增 [EVT-344 至 EVT-361](docs/TheoremIndex.md#shared-ego)，证明共同自车状态和动力学相容性的充要条件、邻车控制方向的消去判据，以及相对坐标和直接成对坐标下的高阶多智能体安全定理。
- [独立下游](docs/LibraryUsage.md#shared-ego)验证双邻车物理投影、重构与全时安全。[P2-05 至 P2-09 联合验收](docs/Chapter7Remediation.md#p2-second)涵盖反例 161 至 165 及 72 条公开结论。整改累计 13 / 18，版本保持 `0.6.0`。

### 第 7 章 · P2-08 第七类事件触零后的重启

- [反例 164](docs/Assumptions.md#restart-164)从非零输入列首次触零走到同步后无最早事件的下一段。真实输出全程严格为正。
- 新增 [EVT-330 至 EVT-343](docs/TheoremIndex.md#sign-restart)，证明选择性符号监测和迟滞监测的首达条件、驻留判据、闭段安全与多段时间覆盖。两种方案均保留所有输入列的全域双端证书。
- [同一物理算例](Tests/SignPolicies.lean)对比两种终点。[逐段复验](Tests/SignExecution.lean)给出两条无限执行的全时安全证明。[独立下游](docs/LibraryUsage.md#sign-restart)在双邻车场景复用两种多段定理。[本地整改](docs/Chapter7Remediation.md#p2-08)累计 12 / 18，项目版本保持 `0.6.0`。

### 第 7 章 · P2-07 规范递推层和严格改善条件

- 新增 [EVT-317 至 EVT-329](docs/TheoremIndex.md#highest-tower)，证明任意正阶规范层的最高阶误差系数公式。局部相对阶结合光滑性可通过迭代 Lie 括号推出输出微分非零。
- [反例 163](docs/Assumptions.md#flat-163)验证一般层上删除严格改善条件后的一段失安。修正规范层后，独立误差盒上的鲁棒行对所有允许输入至多为 $-2$，且可达到。
- [独立下游](docs/LibraryUsage.md#highest-tower)在非零模型误差下验证一般界和精确极值两种调用。[本地整改](docs/Chapter7Remediation.md#p2-07)累计 11 / 18，版本保持 `0.6.0`。

### 第 7 章 · P2-06 提前触发与采样间监测安全

- [SampleGuard](ILeanSafeAutonomyCBF/EventDriven/SampleGuard.lean) 和 [SampleWindow](ILeanSafeAutonomyCBF/EventDriven/SampleWindow.lean) 新增 [EVT-299 至 EVT-316](docs/TheoremIndex.md#sample-guard)。从有界测量误差、时间变化界、采样间隔与响应上限推出单保持段安全，并给出换输入后的读数修正条件。
- 独立登记[反例 162](docs/Assumptions.md#late-162)。在允许迟检的时间容差解释下，给出固定参数的精确安全时限和任意正容差下的失安见证。
- [正例与边界](docs/Chapter7Coverage.md#sample-guard)覆盖提前告警、响应终点、零增长、漏计裕量与切换重启。[独立下游](docs/LibraryUsage.md#sample-guard)复用公开入口验证两次授权后的五秒保持。[本地整改](docs/Chapter7Remediation.md#p2-06)累计 10 / 18，版本保持 `0.6.0`。

### 第 7 章 · P2-05 事件 2 的时间变化界与驻留时间

- [RateDwell](ILeanSafeAutonomyCBF/EventDriven/RateDwell.lean) 新增 [EVT-290 至 EVT-298](docs/TheoremIndex.md#rate-dwell)。将空间常数与沿解速度界合成时间界，保留重启时的初始速差，允许不同坐标采用不同增长界。
- [反例 161](docs/Assumptions.md#rate-161) 在唯一最优指令下验证实际首次触界早于原书估计。[两种有效估计](docs/Chapter7Coverage.md#rate-dwell)分别给出保守下界和取等下界，另证零增长坐标不触发。
- [独立下游](docs/LibraryUsage.md#rate-dwell)验证初始速差非零时的精确驻留时间。以 `b3a1f11` 为本批基线，[整改进度](docs/Chapter7Remediation.md#p2-05)为 9 / 18，项目版本保持 `0.6.0`。

### 第 7 章 · P2-04 历史补偿与重启

- [DriftHistory](ILeanSafeAutonomyCBF/EventDriven/DriftHistory.lean) 新增 [EVT-277 至 EVT-289](docs/TheoremIndex.md#drift-history)，比较式 (7.20) 的完整历史累加、固定基准重构与单次增量，证明重复计入的偏差及严格重启条件。
- [反例 160](docs/Assumptions.md#drift-160) 使用真实事件轨迹和唯一最优输入，区分第二次失去严格裕量与继续执行后第三次越界。[两种修正](Tests/DriftCorrection.lean#L87)都在各自的实际时钟上验证。第 11 次触发由位移提前引起。
- [独立下游](docs/LibraryUsage.md#drift-history)验证非零基准、异号速差与指令切换。完成[第 7 章 P2-01 至 P2-04 联合验收](docs/Chapter7Remediation.md#p2-first)，纳入反例 157–160。项目版本保持 `0.6.0`。

### 第 7 章 · P2-03 冻结目标与原始最优性

- [ObjectiveTransfer](ILeanSafeAutonomyCBF/EventDriven/ObjectiveTransfer.lean) 新增 [EVT-266 至 EVT-276](docs/TheoremIndex.md#objective-transfer)。给出代价分解、排序反转和全体竞争者的最优性判据，以及从冻结点或实际保持段向原始 OCP 迁移最优性的充分条件。
- [反例 159](docs/Assumptions.md#objective-159) 验证模型完全准确且全段无事件时的代价反序。另证[保持同一输入、改变松弛](Tests/ObjectiveTransfer.lean#L101)能降低事件积分代价。保留同一冻结约束和同一正时长下的 EVT-058。
- [独立下游](docs/LibraryUsage.md#objective-transfer)把 CLF 系数改为 $5/4$，证明控制 $1/2$ 对含时变控制的原始可行域达到全局最优值 $1/2$。见 [P2-03 验收](docs/Chapter7Remediation.md#p2-03)。

### 第 7 章 · P2-02 模型 CLF 约束与沿解导数

- [ModelCLF](ILeanSafeAutonomyCBF/EventDriven/ModelCLF.lean) 保留原有 `Program.point` 和 `FeasibleOn` 的代数定义。[EVT-254 至 EVT-265](docs/TheoremIndex.md#model-clf) 在逐点可微或实内积条件下证明事件起点和闭保持段的沿解等价性，并单独给出输入代价二次性的充分条件。
- [反例 158](docs/Assumptions.md#max-norm-158)验证最大范数下两种最小松弛量的差异。[一般赋范空间正例](Tests/ModelCLF.lean)验证轨迹避开不可微点时的精确条件。[独立下游](docs/LibraryUsage.md#model-clf)核对实际模型解、两个端点和目标点，并调用第 2 章的函数值估计。详见 [P2-02 验收](docs/Chapter7Remediation.md#p2-02)。

### 第 7 章 · P2-01 受限输入与边界可行性

- [审查整改](docs/Chapter7Remediation.md#p2-01)以 `ae8081a` 为基线，保留原相对阶接口。[MDL-012 至 MDL-022](docs/TheoremIndex.md#boundary-transfer)给出受限速度像、最大速率和同一指令的迁移条件，并在共同执行下证明沿解导数的迁移。
- [反例 157](docs/Assumptions.md#restricted-cubic-157)验证允许输入限幅后，真实系统可能失去全部边界可行输入。[测试](Tests/BoundaryTransfer.lean)覆盖指令反向、上确界不取到和误差裕量取等。[独立下游](docs/LibraryUsage.md#boundary-transfer)验证保守模型、指令集合真包含和同一常指令下的两条实际解。

### 第 7 章 · P1-04 闭裕量换力与四项 P1 联合验收

- [P1-04](docs/Chapter7Remediation.md#p1-04) 新增 [GapMargin](ILeanSafeAutonomyCBF/EventDriven/GapMargin.lean) 和 [GapContinuation](ILeanSafeAutonomyCBF/EventDriven/GapContinuation.lean)。[EVT-237 至 EVT-253](docs/TheoremIndex.md#gap-margin) 证明修正 QP 可行和唯一取优的判据，按窗口内可用制动力与五通道增长界保证有限步递归可行和段内安全。
- [反例 156](docs/Assumptions.md#force-jump-156)验证原最优力换入后监测越界、严格开约束下最优解不存在，以及闭裕量修正的保守性。[独立下游](docs/LibraryUsage.md#gap-margin)验证 600 段执行与 601 个决策点。四项 P1 合计新增 61 条公开结论和反例 152–156，项目版本保持 `0.6.0`。

### 第 7 章 · P1-03 排除 Zeno 与全时执行

- [P1-03](docs/Chapter7Remediation.md#p1-03) 在 `5dd4287` 基线上保留 P1-01 和 P1-02，新增 [Execution](ILeanSafeAutonomyCBF/EventDriven/Execution.lean) 和 [FullSafety](ILeanSafeAutonomyCBF/EventDriven/FullSafety.lean)，登记 [EVT-219 至 EVT-236](docs/TheoremIndex.md#full-execution)。证明有限时域间隔判据、逐段物理解的拼接和从局部后继规则构造全时执行的充分条件。
- 独立登记[反例 154](docs/Assumptions.md#optimal-zeno-154)和[反例 155](docs/Assumptions.md#fixed-escape-155)，区分重启裕量消失与有限时间逃逸。补充[调和间隔测试](Tests/FullExecution.lean)和[两个独立下游正例](docs/LibraryUsage.md#full-execution)。项目版本保持 `0.6.0`。

### 第 7 章 · P1-02 高阶递推一致性

- [P1-02](docs/Chapter7Remediation.md#p1-02)沿用 `5dd4287` 检查点并保留 P1-01。新增 [`EventDriven.HighUniform`](ILeanSafeAutonomyCBF/EventDriven/HighUniform.lean)，从[候选输入与监测盒上的统一条件](docs/TheoremIndex.md#high-uniform)推出实际保持段上的低层递推一致性。[`EventDriven.HighFamily`](ILeanSafeAutonomyCBF/EventDriven/HighFamily.lean)为依赖输入的递推族给出统一取界的充分条件。两模块共新增 16 条公开结论。
- [反例 153](docs/Assumptions.md#moving-search-153)说明补回混合项后，安全搜索域可能随输入改变。[二阶独立下游](docs/LibraryUsage.md#high-uniform)在加速度偏差为 $1/8$ 时验证鲁棒行值 $3/2$，并调用定理 7.2 证明闭段安全。

### 第 7 章 · 只读审查与 P1-01

- [只读审查报告](docs/第7章_未知动力学与事件触发控制理论库只读审查报告_67cc49b.pdf)审查 `67cc49b`，经 [PR #76](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/76) 合入 [`5dd4287`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/5dd428768dcd14cb20d9eb6e067c9b5e578a2045)。[主分支验证](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52220553085)通过。该检查点只新增报告。
- [P1-01](docs/Chapter7Remediation.md#p1-01)在[一阶冻结决策](docs/Chapter7Coverage.md#restart-program)中加入重启裕量，保留原有硬约束和松弛目标。新增主库模块 `EventDriven.RestartProgram` 和 10 条公开结论。
- [反例 152](docs/Assumptions.md#restart-conflict-152)验证有唯一最优解的冻结 QP 也可能没有允许重启的输入。[独立下游](integration/Downstream/IntegralDemo/Restart.lean)验证一族真实增益下的安全保持。项目版本仍为 0.6.0。

### 第 7.3 节 · 未知车辆动力学下的 ACC

- 从 [`c052d84`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/c052d84363842d36c8ec7bd4ad23f9545c2e9dcf) 开始。[两侧车辆方程](docs/Chapter7Coverage.md#row73)接入二阶车距，核对式 (7.36) 的时变项和[式 (7.37) 的历史补偿](docs/Chapter7Coverage.md#reset73)。
- [反例 151](docs/Assumptions.md#acc-sampling-151)验证 20 Hz 样点可以漏掉采样间越界。证明[独立盒上的冻结可行判据与唯一最优性](docs/Chapter7Coverage.md#program73)，给出[制动预算下的有限步递归可行性](docs/Chapter7Coverage.md#hold73)及后继失效边界。
- 调用定理 7.2 验证车辆的连续触发正例，在[独立下游](docs/LibraryUsage.md#unknown-acc)验证 600 段执行及终点求解。对[图 7.2](docs/Chapter7Coverage.md#figure73)按表 4.1 的参数作条件核查。
- 新增 4 个主库模块、[24 条公开定理与引理](docs/TheoremIndex.md#unknown-acc)、3 个示例模块、5 个测试模块和 1 个下游模块。[第 7 章路线](docs/BookMap.md#step-11)完成 7 / 7 项，项目版本保持 0.6.0。

### 第 7.2.3 节 · 多智能体事件触发控制

- 基于 [`9110843`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/9110843de01a96118153f5dcc092fa95f9442686) 形式化[式 (7.32)](docs/Chapter7Coverage.md#domain723)，证明共享自车样本的联合域非空判据、[共同输入的两端约束与标量充要条件](docs/Chapter7Coverage.md#joint723)。
- 登记[反例 150](docs/Assumptions.md#sign-150)，区分三值符号变化、严格异号与首次触零。证明[全局首次触发和排除 Zeno 的充分条件](docs/Chapter7Coverage.md#seven723)。
- 证明一阶与高阶[多智能体安全推广定理](docs/Chapter7Coverage.md#safety723)。[独立下游](docs/LibraryUsage.md#multi-agent)验证共同输入、提前截断和同时触发。
- 增加 7 个主库模块、[35 条公开结论](docs/TheoremIndex.md#multi-agent)、3 个测试模块及 1 个下游模块。[路线](docs/BookMap.md#step-11)补列第 7.3 节待办，完成 6 / 7 项。项目版本不变。

### 单智能体事件触发控制 · 多段安全与时间覆盖

- 基于 [`81f3fd5`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/81f3fd534599edfd83ec961361b69d9f3303346d) 证明[定理 7.1 与 7.2 的多段条件版](docs/Chapter7Coverage.md#multi-hold)。支持有限闭前缀、任意已覆盖时间集和永久保持，分开核实物理低层衔接和重置后的监测裕量。
- [反例 149](docs/Assumptions.md#event-zeno-149)验证严格起步、逐段安全与有限时间事件聚积可同时成立。新增[时间覆盖判据和驻留下界](docs/Chapter7Coverage.md#dwell-multi)，验证谐和间隔、最高阶负向触界及重置时的导数条件。
- 增加 6 个主库模块、[34 条公开结论](docs/TheoremIndex.md#multi-hold)、3 个测试模块和 [2 个独立下游模块](docs/LibraryUsage.md#multi-hold)。[第 7 章路线](docs/BookMap.md#step-11)将单智能体多段证明与多智能体扩展分开验收，完成 5 / 6 项。版本仍为 `v0.6.0`。

### 第 7.2.2 节 · 定理 7.2 的单保持区间版

- 基于 [`92c93f0`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/92c93f086bbad41006b284c89641549c8703e954) 核查[式 (7.21)–(7.31)](docs/Chapter7Coverage.md#high-hold)。[反例 148](docs/Assumptions.md#mixed-evaluation-148)显示输出同阶不足以保证混合点消项。新增二阶完整展开、一般阶递推一致性及冻结列识别条件。
- [单段条件版](docs/TheoremIndex.md#evt-098)由各层初值、有效极值和首次分量触界等条件证明闭段安全。补充[无触界分支](docs/TheoremIndex.md#evt-099)、[点态取优条件](docs/TheoremIndex.md#evt-093)和[联合取界的严格改善](Tests/HighJoint.lean#L206)。
- 新增 [EVT-060 至 EVT-099](docs/TheoremIndex.md#high-hold)、9 个专题模块、6 个测试模块和[3 个下游模块](docs/LibraryUsage.md#high-hold)。第 7 章路线达到 4 / 5。保留 `v0.6.0` 为稳定基线。

### 第 7.2.1 节 · 定理 7.1 的单保持区间版

- 基于 [`fd0194c`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/fd0194c97056bb222e812ad1520c461c8581d1b3) 形式化[式 (7.12)–(7.17)](docs/Chapter7Coverage.md#robust721)，证明极值存在的充分条件、输入符号的线性处理方式和备注 7.1 中两种下界相等的充要条件。
- [反例 147](docs/Assumptions.md#robust-trigger-147)验证精确鲁棒行与整组触界并用时仍可失安。[单段条件版](docs/TheoremIndex.md#evt-051)以任一分量首次触界为终点，先证零点严格内指，再证闭段安全。另证[无触发的有限段](docs/TheoremIndex.md#evt-052)。
- 对同一保持段定义[轨迹可行性及积分最优性](docs/Chapter7Coverage.md#program721)，检验事件起点的 CLF 行和沿轨迹的时变松弛。
- 新增 [EVT-028 至 EVT-059](docs/TheoremIndex.md#robust-hold)、7 个专题模块、8 个测试模块和[独立下游正例](integration/Downstream/IntegralDemo/RobustHold.lean)。[路线 11](docs/BookMap.md#step-11)将两条安全定理拆开验收，进度 3 / 5。版本仍为 `0.6.0`，未进入第 7.2.2 节或定理 7.2。

### 第 7.2.1 节基础部分 · 首次触界与模型重置

- 新增 [`EventDriven` 四个模块](docs/Architecture.md#event-hold)，覆盖式 (7.2)–(7.6)、(7.9)–(7.11)、(7.18)–(7.20)，另用第 2 章接口[核对 (7.7)–(7.8)](docs/Chapter7Coverage.md#objective721)。
- [反例 146](docs/Assumptions.md#vector-trigger-146)区分分量触界与整组向量等号。证明首次触界存在的条件、事件前后的单段误差界和新速差严格达标的充要条件，检验累计漂移修正的历史余项。
- 新增 [EVT-001 至 EVT-027](docs/TheoremIndex.md#event-driven)、5 个测试模块和 [1 个独立下游算例](integration/Downstream/IntegralDemo/EventHold.lean)。[路线 11](docs/BookMap.md#step-11)完成 2 / 4。项目版本保持 `0.6.0`，未证明定理 7.1–7.2。

### 第 7.1 节 · 未知动力学与仿射模型

- 以 `v0.6.0` 为稳定基线，增加[假设 7.1 和式 (7.1)](docs/Chapter7Coverage.md)的形式化。证明一般输入阶与仿射相对阶的衔接、模型输入行充要条件及两项迁移充分条件。
- [反例 145](docs/Assumptions.md#coordinate-145)验证坐标阶数全部相同但安全输出阶数不同，给出该参数族的精确匹配条件。新增[非仿射正例](Examples/UnknownPlant.lean)和[独立下游](integration/Downstream/IntegralDemo/ModelMatching.lean)。
- 新增 2 个主库模块、11 条公开定理与引理、1 个编号反例和 1 个下游模块。项目版本保持 `0.6.0`。`v0.7.0-dev` 仅用于追加编号历史。将[路线 11](docs/BookMap.md#step-11)的首项拆分后完成 1 / 4。

## v0.6.0 · 2026-12-27

**第 6 章 · 自适应控制障碍函数**　[GitHub Release](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/releases/tag/v0.6.0) · [发布验证记录](docs/Release.md#v0-6-0) · [最终复审报告](docs/第6章_最终复审与版本发布条件核查_271b703.pdf) · [逐式核查](docs/Chapter6Coverage.md) · [复用说明](docs/LibraryUsage.md#chapter6-snapshot)

### 本版要点

- 在 `v0.5.0` 基础上新增 44 个专题模块、273 条公开定理与引理、27 个编号反例及 24 个下游模块。主库共 198 个专题模块、1156 条公开定理与引理，反例登记至 144，独立下游共 60 个模块。Lean 与 Mathlib 均沿用 `v4.37.0-rc2`。
- 形式化定义 6.1、6.2 和定理 6.1–6.4 的条件版，区分沿解安全与全时解存在、严格正性与非负性、单点可行与保持执行，给出 PACBF 和 RACBF 两类巡航控制的扰动与后继条件。
- 初审 17 项及[最终复审 7 项 P3](docs/Chapter6Remediation.md#final-review)均已处理。核清定理索引中的证书、时域、返回值及执行量词，补充辅助输入限幅的空集分支和图 6.8 名义投影上界，修复嵌套区间链接与中文编号的检查。
- 正式标签 `v0.6.0` 指向 [`cfd7f5f`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/cfd7f5fd37bd3139ad81dcf95246db8fccc0e0c5)。[标签 CI](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/51993669301) 通过。独立工程按标签获取源码，核验 1156 条公开声明，并完成 60 个下游模块的编译和内核重放。
- 保留 `v0.5.0` 的 883 项公开声明及原类型指纹。新增记录保留 `v0.6.0-dev` 标识。版本准备未改变 Lean 声明、依赖锁或工具链。

### 开发与整改记录

以下按开发阶段倒序保留。各条中的版本和累计数量对应当时的快照。

- 第 6 章 [P3-03](docs/Chapter6Remediation.md#p3-03) 补齐 29 条历史反例的独立锚点，按登记标题核对编号、区间和并列引用。原来漏报的 3 处错指均可检出。三项 P3 [联合验收](docs/Chapter6Remediation.md#p3-checkpoint)，整改累计 17 / 17。
- 第 6 章 [P3-02](docs/Chapter6Remediation.md#p3-02) 修复归一化目标和三个独立公式块，澄清 [ADA-004](docs/TheoremIndex.md#ada-004) 与反例 127 的证书使用范围。新增[前提测试](Tests/AdaptiveComparisonPremises.lean)和[下游等号实例](integration/Downstream/IntegralDemo/AdaptiveProjection.lean)，保留公开接口及反例编号。整改累计 16 / 17。
- 第 6 章 [P3-01](docs/Chapter6Remediation.md#p3-01) 修正[图 6.2–6.3 的道路系数和坐标说明](docs/Chapter6Coverage.md#pacbf-figures)，分列[图 6.8–6.10 的正文、图示与执行参数](docs/Chapter6Coverage.md#racbf-figures)。新增 [7 条 Lean 测试](Tests/AdaptiveACCFigures.lean)，核验单位、权重和初值对照。整改累计 15 / 17。
- 第 6 章 [P2-10](docs/Chapter6Remediation.md#p2-10) 新增 RACBF-089–093，证明联合余量变化率与重新求解判据。[反例 144](docs/Assumptions.md#racbf-144) 在同一扰动下排除全部起点可行控制的鲁棒重启保证。验证[备用反馈子域](docs/Chapter6Coverage.md#racbf-exit)及[独立下游](docs/LibraryUsage.md#racbf-exit)。[P2-07 至 P2-10 联合验收](docs/Chapter6Remediation.md#p2-exit-checkpoint)覆盖 34 条新增公开定理及反例 140–144。P2 完成 10 / 10，整改累计 14 / 17。
- 第 6 章 [P2-09](docs/Chapter6Remediation.md#p2-09) 新增 RACBF-080–088，证明[合格域与严格合格域的全域冻结可行性充要条件](docs/Chapter6Coverage.md#racbf-threshold)。[反例 143](docs/Assumptions.md#racbf-143) 在全幅预算下四个低层值严格为正仍无解，同点半幅预算可行。核验[三组临界值](Tests/RACBFThreshold.lean#L42)及[独立下游](docs/LibraryUsage.md#racbf-threshold)。整改进度 13 / 17。
- 第 6 章 [P2-08](docs/Chapter6Remediation.md#p2-08) 新增 ADA-037–044，证明末权系数为零时的[消元、辅助限幅与投影比较](docs/Chapter6Coverage.md#adaptive-boundary)。[反例 142](docs/Assumptions.md#adaptive-142) 验证二阶系统在 $M=4$ 时两投影相等，在 $M\ge8$ 时恢复完整物理盒。[独立下游](docs/LibraryUsage.md#adaptive-boundary)检验另一组切换门槛和空投影。整改进度 12 / 17。
- 第 6 章 [P2-07](docs/Chapter6Remediation.md#p2-07) 新增 ADA-031–036、PACBF-128–133，给出[端点覆盖、逐扰动有解与实际硬指令检查](docs/Chapter6Coverage.md#execution)。登记[反例 140](docs/Assumptions.md#pacbf-140)和[反例 141](docs/Assumptions.md#pacbf-141)，补齐[反例 139](docs/Assumptions.md#racbf-139)导航，验证[两项 300 段回归](Tests/PACBFCommand.lean#L115)与[独立下游](docs/LibraryUsage.md#execution)。整改进度 11 / 17。
- 第 6 章 [P2-06](docs/Chapter6Remediation.md#p2-06) 新增 RACBF-075–079。[反例 139](docs/Assumptions.md#racbf-139) 具有全安全域唯一最优解，但两个输入在同一严格内点均无局部 Lipschitz 界。证明[单半空间投影下的充分条件](docs/Chapter6Coverage.md#racbf-feedback)，验证[二次障碍项正例](Tests/RACBFFeedback.lean#L99)与[下游主行切换](docs/LibraryUsage.md#racbf-feedback)。[P2-04 至 P2-06](docs/Chapter6Remediation.md#p2-feedback-checkpoint) 共新增 20 条公开结果和反例 136–139，整改进度 10 / 17。版本仍为 `0.5.0`。
- 第 6 章 [P2-05](docs/Chapter6Remediation.md#p2-05) 新增 PACBF-119–127。证明[冻结最优解的存在条件](docs/Chapter6Coverage.md#pacbf-attainment)，覆盖 $Q>0$ 与 $Q=0$。登记[反例 138](docs/Assumptions.md#pacbf-138)，核对负方向辅助输入的两种代价均无下界，并在[独立下游](docs/LibraryUsage.md#pacbf-attainment)验证最优值 $7/64$。
- 第 6 章 [P2-04](docs/Chapter6Remediation.md#p2-04) 新增 PACBF-114–118 与 RACBF-074。证明[沿解跟踪微分不等式、误差衰减及四阶收敛](docs/Chapter6Coverage.md#tracking-convergence)。独立登记[反例 136](docs/Assumptions.md#pacbf-136)和[反例 137](docs/Assumptions.md#racbf-137)，在[独立下游](docs/LibraryUsage.md#tracking-convergence)核验两种最小松弛和相异稳定速率。
- 第 6 章 [P2-03](docs/Chapter6Remediation.md#p2-03) 增加 PACBF-108–113。以[反例 135](docs/Assumptions.md#pacbf-135)区分最优饱和与强制饱和、保持与连续重求解。给出[后继包含、强制输入和共同可延续域](docs/Chapter6Coverage.md#pacbf-retarget)下的迁移结果。独立下游验证[后继不同仍可任意切换](docs/LibraryUsage.md#pacbf-retarget)。

- 第 6 章 [P2-02](docs/Chapter6Remediation.md#p2-02) 增加 DYN-027–029、PACBF-106–107、RACBF-072–073。分时间窗延拓支持线性增长和紧集保持两种条件，两类自适应反馈均可从指定初态构造全时安全解。[反例 134](docs/Assumptions.md#racbf-134) 给出固定反馈下的精确存在域与逃逸时间。同步增加[独立下游验证](docs/LibraryUsage.md#adaptive-existence)。

- [P2-01](docs/Chapter6Remediation.md#p2-01) 新增 PACBF-102–105，证明[从增广可行过程到原问题物理安全过程的投影](docs/Chapter6Coverage.md#pacbf-process)。将反例 121 加入时变输入盒、跟踪松弛与积分目标后独立登记为[反例 133](docs/Assumptions.md#pacbf-133)。[二阶下游正例](docs/LibraryUsage.md#pacbf-process)实际调用四条定理。

- [P1-04](docs/Chapter6Remediation.md#p1-04) 新增 RACBF-064–071，给出[全段联合可行判据](docs/Chapter6Coverage.md#joint-hold)。[反例 132](docs/Assumptions.md#racbf-132) 证明修正增益下原最优输入对立即违反辅助行，单独提高辅助裕量仍可能违反主行。验证双裕量修正的首段执行、备用反馈的任意有限步鲁棒安全和[独立下游复用](docs/LibraryUsage.md#racbf-hold)。[四项 P1 联合验收](docs/Chapter6Remediation.md#p1-checkpoint)覆盖反例 129–132。

- [P1-03](docs/Chapter6Remediation.md#p1-03) 新增 PACBF-097–101，提供[保持裕量与双通道安全判据](docs/Chapter6Coverage.md#hold-margin)。[反例 131](docs/Assumptions.md#pacbf-131) 证明首段保持原唯一最优命令会违反硬约束，净间距和重选可行性仍保持。刻画[首段最小裕量](Examples/PACBFHoldThreshold.lean)，证明备用反馈的任意有限步鲁棒安全，补充[独立下游调用](docs/LibraryUsage.md#pacbf-hold)。

- [P1-02](docs/Chapter6Remediation.md#p1-02) 新增 PACBF-088–096，区分[两种激活](docs/Chapter6Coverage.md#sampled-activation)，证明一步与有限步递归可行的充要条件及实际保持段的充分条件。[反例 130](docs/Assumptions.md#pacbf-130) 验证采样双激活后仍可失效，并给出激活点的精确修正，证明[一次修正后的多步延续](Examples/PACBFSampledContinuation.lean)。新增[独立下游验证](docs/LibraryUsage.md#pacbf-sampled)。开发版共 182 个专题模块、1072 条公开定理与引理、130 个编号反例和 46 个下游模块。

- [P1-01](docs/Chapter6Remediation.md#p1-01) 增加 PACBF-082–087，保留原主链域证书，证明受限域安全及例 6.2 的两种证书判据。登记[反例 129](docs/Assumptions.md#pacbf-129)，增加[独立下游调用](docs/LibraryUsage.md#pacbf-safe-domain)。该项完成时共 182 个专题模块、1063 条公开定理与引理、129 个编号反例及 45 个下游模块。
- [第 6 章只读审查报告](docs/第6章_自适应控制障碍函数理论库只读审查报告_92558e0.pdf)经 [PR #61](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/61) 合入主分支，检查点为 [9e1fa50](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/9e1fa503ff2dff692b8a5bf6f766ee597d7d0dfc)。

- [第 6.3.3 节](docs/Chapter6Coverage.md#acc633)新增 2 个专题模块与 RACBF-054–063。登记[反例 128](docs/Assumptions.md#racbf-128)，证明同一物理点的三种输入域严格包含，给出初态扰动预算与两条增益门槛。
- 验证半幅扰动及修正主增益后的全幅扰动反馈。四种固定制动系数及下降场景均有 [300 步递归执行与采样间安全证明](docs/Chapter6Coverage.md#execution633)。另验证[非零辅助输入的 30 秒轨迹](Tests/RACBFMoving.lean#L86)并给出[最优执行的条件版](docs/Chapter6Coverage.md#optimal633)。

- [第 6.3.2 节](docs/Chapter6Coverage.md#projection632)新增 5 个专题模块和 30 条公开结论。登记[反例 127](docs/Assumptions.md#adaptive-127)，证明指定物理输入的消元判据和受限罚权下的包含关系。复用反例 120 证明[紧时间段和无限时域的差别](docs/Chapter6Coverage.md#trajectory632)。
- 复用反例 122、126，区分[一条最优执行和全部最优执行](docs/Chapter6Coverage.md#recursion632)，证明同一收缩输入盒下，两种方法的存在型和全称最优保持保证均恰好在步数不超过 3 时成立。另验[决策维数与条件成本](docs/Chapter6Coverage.md#dimension632)、[一阶混合扩展](docs/Chapter6Coverage.md#hybrid632)及[独立下游](docs/LibraryUsage.md#adaptive-comparison)。
- 路线 10 完成 8/8。初审前累计 182 个专题模块、1057 条公开定理与引理、128 个编号反例及 44 个下游模块。项目版本保持 `0.5.0`。

- [第 6.3.1 节](docs/Chapter6Coverage.md#program631) 新增 5 个专题模块、30 条公开结论。形式化式 (6.31)–(6.33)，核查 [CLF 退化与稳定增益](docs/Chapter6Coverage.md#tracking631)，证明[逐点可行与最优解判据](docs/Chapter6Coverage.md#geometry631)及[最优保持的有限步条件版](docs/Chapter6Coverage.md#recursion631)。
- 登记[反例 126](docs/Assumptions.md#racbf-126)。同一初态存在成本可积的全程可行轨迹，但逐点最优前缀无法延续。核查[备注 6.5 的参考值](docs/Chapter6Coverage.md#target631)和[备注 6.6 的噪声预留量](docs/Chapter6Coverage.md#noise631)。[新下游实例](docs/LibraryUsage.md#racbf-qp)分别证明逐点与时域最优。
- 路线 10 将原来的最后一项按书目拆成理论比较与 ACC 案例，进度为 6/8。开发版累计 175 个专题模块、1017 条公开定理与引理、126 个编号反例及 42 个下游模块。项目版本保持 `0.5.0`。

- [第 6.3 节](docs/Chapter6Coverage.md#racbf-definition) 新增 3 个专题模块、23 条公开结论。形式化定义 6.2 及式 (6.24)–(6.30)，证明[主链前向不变性与物理安全条件版](docs/Chapter6Coverage.md#racbf-safety)。
- 登记[反例 125](docs/Assumptions.md#racbf-125)及严格内点加强版，复用反例 38 核查上确界。证明[备注 6.4 的输入消元判据](docs/Chapter6Coverage.md#racbf-adapt)，完成[独立下游验证](docs/LibraryUsage.md#racbf)。路线 10 完成 5/7。开发版累计 170 个专题模块、987 条公开定理与引理、125 个编号反例及 41 个下游模块，项目版本保持 `0.5.0`。
- [第 6.2.3 节 ACC 与式 (6.23)](docs/Chapter6Coverage.md#acc-force) 新增 4 个专题模块、20 条公开结论。核对归一化、制动系数变化与整段输入界，登记[反例 124](docs/Assumptions.md#pacbf-124)。复用反例 121，给出[有限时间恢复的积分判据与过零时限](docs/Chapter6Coverage.md#acc-recovery)。
- 证明[双扰动下的冻结可行判据](docs/Chapter6Coverage.md#acc-robust)及[选定反馈的 300 步安全执行](docs/Chapter6Coverage.md#acc-policy)。新增[独立下游验证](docs/LibraryUsage.md#pacbf-acc)。[路线 10](docs/BookMap.md#step-10)细分为 7 项，已完成 4 项。第 6.2.3 节完成时累计 167 个专题模块、964 条公开定理与引理、124 个编号反例及 40 个下游模块，项目版本保持 `0.5.0`。
- [第 6.2.2 节](docs/Chapter6Coverage.md#objective63) 新增 4 个专题模块、29 条公开结论。形式化式 (6.16)–(6.22)，给出代价补偿、逐点可行判据、[定理 6.3 的有限步条件版](docs/Chapter6Coverage.md#theorem63)与保持段安全条件。
- 登记[反例 122](docs/Assumptions.md#pacbf-122)和[反例 123](docs/Assumptions.md#pacbf-123)，分别核验提前激活和目标调小后的采样可行性。新增[下游积分器调用](docs/LibraryUsage.md#pacbf-qp)。第 6.2.2 节完成时累计 163 个专题模块、944 条公开定理与引理、123 个编号反例及 39 个下游模块，项目版本保持 `0.5.0`。

- [第 6.2.1 节](docs/Chapter6Coverage.md#theorem62) 新增 3 个专题模块、16 条公开结论。给出定理 6.2 的严格保持、标量选权、固定增广轨迹选权及[例 6.2](docs/Chapter6Coverage.md#sacc62) 的有限闭段等价式。核查式 (6.15) 在正间距、边界、受限辅助输入和指定加性扰动下的适用条件。
- 新增[反例 119–121](docs/Assumptions.md#pacbf-119) 和[独立下游验证](docs/LibraryUsage.md#pacbf-strict)。开发版累计 159 个专题模块、915 条公开定理与引理、121 个编号反例、38 个下游模块。路线 10 将定理 6.2 和 6.3 拆开验收，进度 2/4。

- 第 6 章路线 10 完成第 1 项。[PACBF](docs/Chapter6Coverage.md) 形式化定义 6.1 的递归行和书式展开行，证明定理 6.1 的有限区间、全时解与物理投影条件版。新增 2 个专题模块、16 条公开结论，开发版共 156 个专题模块、899 条公开定理与引理和 118 个编号反例。
- [反例 118](docs/Assumptions.md#pacbf-118) 验证辅助高阶初值缺失导致的越界，并给出指定反馈下全时非负的充要条件。[式 (6.12)–(6.14)](docs/Chapter6Coverage.md#rows) 核对控制系数、二阶乘积项和三阶混合项，区分末权重取零、上确界条件与实际输入。
- 新增[独立下游调用](integration/Downstream/IntegralDemo/PACBF.lean)，开发版下游共 37 个模块。`v0.6.0-dev` 仅用于[编号历史](docs/TheoremHistory.tsv)中的新增批次。项目版本、正式标签及依赖不变。

## v0.5.0 · 2026-12-24

[GitHub Release](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/releases/tag/v0.5.0) · [发布提交 `1b80410`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/1b80410d2423545b8bee7b10859a8435a62dcf09) · [发布验证记录](docs/Release.md#v0-5-0)

第 5 章研究机器学习如何影响控制问题的可行性。相对 `v0.4.0`，主库专题模块从 116 个增至 154 个，公开定理与引理从 579 条增至 883 条，编号反例从 81 个增至 117 个。保留原有编号及其历史，新增 304 条记录沿用 `v0.5.0-dev` 标记。Lean 与 Mathlib 继续固定为 `v4.37.0-rc2`。

- [第 5.1 节](docs/Chapter5Coverage.md#online)形式化在线求解、首次激活评分和离线参数搜索。证明从已验起点出发、逐轮复验候选的[算法 1 严格版本](docs/Chapter5Coverage.md#search-priority)保持可行且评分不增。另验证网格评分跳跃和零割线下仍可改进的反例。
- [第 5.2.1–5.2.3 节](docs/Chapter5Coverage.md#state-labels)形式化定义 5.1–5.2。在分类精确的前提下，补齐高阶初值、正则性与逐时共同输入条件，证明[定理 5.1 的条件版](docs/Chapter5Coverage.md#theorem51)。分别核验给定解上的可行性保持、全局解存在和固定时域重启。
- [式 (5.22) 与第 5.2.4–5.2.5 节](docs/Chapter5Coverage.md#augmented)给出增广 QP 的共同输入判据、有限步递归可行性与采样间安全的充分条件。证明[按调用和按样本计算的失败率之间的界](docs/Chapter5Coverage.md#stopping-rate)，用两轮反馈训练检验首次停止与泛化，并给出最优回放随平移迁移的条件。
- [第 5.2.6 节](docs/Chapter5Coverage.md#composite)给出[双圆盘反例](docs/Assumptions.md#pair-114)。两盘各自的 QP 有最优解，联合 QP 无解，同一起点仍可安全制动并停车至第六秒。[反例 115](docs/Assumptions.md#cap-115)比较两个完整的 60 步最优回放。在指定初态和构造的学习约束下，两者全程安全，增广控制的行程减少超过 48%。
- [最终复审报告](docs/第5章_最终复审与版本发布条件核查_9a9d00c.pdf)核对 17 项初审整改、反例 82–117 和工程验收。[复审修订](docs/Chapter5Remediation.md#final-review)澄清定理假设、反馈训练和算例边界，区分 PDF 与文本文件的差异检查。[章节清单](docs/TheoremChapters.tsv)为来源与回链同时缺失的检测提供独立编号依据。
- [独立下游](integration/Downstream/lakefile.toml)通过本地路径引用主库，新增 20 个模块，共 36 个模块。示例涵盖[二阶重启](integration/Downstream/IntegralDemo/SecondOrderRestarts.lean)、[增广控制保持](integration/Downstream/IntegralDemo/AugmentedHold.lean)和[最优回放迁移](integration/Downstream/IntegralDemo/TranslatedReplay.lean)。另建工程按 [`v0.5.0` 标签](docs/LibraryUsage.md#public-dependency)直接拉取主库，核对了 883 条公开声明，36 个下游模块均通过编译和内核重放。

## v0.4.0 · 2026-12-19

[GitHub Release](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/releases/tag/v0.4.0) · [发布提交 `2027c3f`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/2027c3f10c8523db4437c9fc71184c00d9484672) · [发布验证记录](docs/Release.md#v0-4-0)

第 4 章研究输入受限时的可行性保证。相对 `v0.3.0`，主库专题模块从 81 个增至 116 个，公开定理与引理从 382 条增至 579 条，编号反例从 57 个增至 81 个。保留原有接口与编号历史，Lean 和 Mathlib 继续固定为 `v4.37.0-rc2`。

- [第 4.1 节](docs/Chapter4Coverage.md#penalty)区分非负罚权与统一严格正权，给出单行可行判据和保留初值的条件。
- [第 4.2 节](docs/Chapter4Coverage.md#first-order)区分逐点共同输入、沿解保持与整段解存在，覆盖经典候选、变号下界、[高阶末行](docs/Chapter4Coverage.md#high-order)和切换端点。
- [第 4.3 节](docs/Chapter4Coverage.md#acc-case)在修正的物理力界下，对表 4.1 的指定初态、周期和增益范围证明最优采样执行存在、递归可行与采样间安全。分别检验目标触达、制动距离和积分代价。
- [最终复审报告](docs/第4章_最终复审与版本发布条件核查_6f3184f.pdf)核对 15 项初审整改、反例 58–81 和工程验收。[复审修订](docs/Chapter4Remediation.md#final-review)统一进度，澄清导数和截短末段，增加定理来源与回链同时缺失的检测。
- [独立下游](docs/LibraryUsage.md#public-dependency)通过 `v0.4.0` 标签解析至 `2027c3f10c8523db4437c9fc71184c00d9484672`。已从总入口核查 579 条公开声明及公理依赖，编译并重放 16 个下游模块。

### 第 4 章 P3-03 与三项 P3 联合验收

- [文档与架构检查](scripts/check_evidence.py)核对本地链接、Lean 声明位置、定理来源回链和主库导入图。修订若干链接的指向和标签，区分模块名、声明名与调用说明。
- [回归测试](scripts/test_evidence.py)在隔离副本删除回链、移错声明行和改接依赖，逐项验证报错与恢复。[持续集成](.github/workflows/lean_action_ci.yml)在 `build` 中运行两个检查步骤。
- [三项 P3 联合验收](docs/Chapter4Remediation.md#p3-final)完成。第 4 章初审 15 项全部整改，保留 579 条主库公开结果、81 个编号反例和 `0.3.0` 版本。

### 第 4 章 P3-02

- 在 [`Examples.ACCUnits`](Examples/ACCUnits.lean) 中验证物理力界、单位质量驱动力界和重力倍数界等价，给出扣除阻力后的实际加速度区间。沿用原有车辆模型和物理 QP。
- [表 4.1 的精确测试](Tests/ACCUnits.lean)核对首步最优力及读数。[四种误判](Tests/ACCUnitMismatch.lean)覆盖误拒和误收。[图 4.8](docs/Chapter4Coverage.md#acc-units)的虚线读数接近重力倍数，绘图尺度尚待原始资料确认。
- [第 4 章整改](docs/Chapter4Remediation.md#p3-02)已验收 14/15 项。主库 579 条公开结果、81 个编号反例和项目版本 `0.3.0` 均保持不变。

### 第 4 章 P3-01

- 为定义 4.1 新增 [`Feasibility.FiniteHorizon`](ILeanSafeAutonomyCBF/Feasibility/FiniteHorizon.lean) 与 [FEAS-115–119](docs/Chapter4Coverage.md#finite-horizon)。用下一输入段是否非空区分终点与时域内的决策时刻。
- 保留[两秒原例](Tests/FeasibilityStep.lean#L155)，[四秒算例](Tests/FeasibilityHorizon.lean#L134)证明首段唯一后继在 $t=2$ 不可行，无法接续至第二段。[独立下游](integration/Downstream/IntegralDemo/FiniteHorizon.lean)检验末段截短与后继量词。
- [第 4 章整改](docs/Chapter4Remediation.md#p3-01)已验收 13/15 项，编号反例保持 81 个。项目版本保持 `0.3.0`。

### 第 4 章 P2-09 与后四项 P2 联合验收

- 新增 [`OptimalControl.CostShift`](ILeanSafeAutonomyCBF/OptimalControl/CostShift.lean) 和 [`OptimalControl.SquaredEffort`](ILeanSafeAutonomyCBF/OptimalControl/SquaredEffort.lean)，登记 [OCP-026–034](docs/Chapter4Coverage.md#acc-cost)。
- [反例 81](docs/Assumptions.md#acc-cost-81)从相同初态比较首步 QP 最优执行和恒速执行。证明纯加速度平方积分的最优恒力为 39.1 N，最优推进的积分至少为 1.51321。另证车辆的平移积分不同，并用[独立下游](integration/Downstream/IntegralDemo/CostComparison.lean)验证积分排序可以逆转。
- [P2-06 至 P2-09 联合验收](docs/Chapter4Remediation.md#p2-final)涵盖 25 条公开结果及反例 77–81。第 4 章整改完成 12/15，全部 9 项 P2 已验收。版本保持 `0.3.0`。

### 第 4 章 P2-08

- 新增 [`SampledData.StoppingMargin`](ILeanSafeAutonomyCBF/SampledData/StoppingMargin.lean) 与 [SD-041–044](docs/Chapter4Coverage.md#stopping-hold)，证明整段制动距离的充分条件及初始闭合时对全部有界加速度轨迹的充要条件。
- [反例 80](docs/Assumptions.md#stopping-hold-80) 证明仅用制动行时，起点唯一最优力保持 0.1 秒后可能使下一步无解。另验原高阶行的影响，以及[短步与恒速两种修正](Tests/ACCStoppingHold.lean)。
- [下游双积分器](integration/Downstream/IntegralDemo/StoppingMargin.lean) 验证保持时长判据、换力及初始远离的情形。第 4 章[初审整改](docs/Chapter4Remediation.md#p2-08)已本地验收 11/15 项。项目版本保持 `0.3.0`。

### 第 4 章 P2-07

- 在 `7b54fc6` 和本地 P2-06 的基础上新增 [`SampledData.TrackingError`](ILeanSafeAutonomyCBF/SampledData/TrackingError.lean) 与 [SD-035–040](docs/Chapter4Coverage.md#optimal-target)，给出有限前缀的误差下界及达到容差所需时间的必要条件。开发版共 112 个专题模块、561 条公开定理与引理、79 个编号反例。
- [最优加速度三次上界](Examples/ACCOptimalRate.lean#L37)与[任意时刻误差界](Examples/ACCOptimalTarget.lean#L133)适用于表 4.1 规定的物理模型。[反例 79](docs/Assumptions.md#optimal-target-79)分开验证目标兼容、连续控制可达及最优采样控制不可精确触达。
- [五组增益与临界值](Tests/ACCOptimalTarget.lean#L64)、[有限步实例](Tests/ACCOptimalPrefix.lean)及[独立下游](integration/Downstream/IntegralDemo/TrackingError.lean)均已验证。第 4 章[初审整改](docs/Chapter4Remediation.md#p2-07)进度为 10/15，项目版本保持 `0.3.0`。

### 第 4 章 P2-06

- 基于 `7b54fc6` 新增 [`CBF.Restricted`](ILeanSafeAutonomyCBF/CBF/Restricted.lean) 与 [CBF-014–019](docs/Chapter4Coverage.md#acc-certificate)，保留定义 2.3 的原有全域接口。开发版累计 111 个专题模块、555 条公开定理与引理、78 个编号反例。
- [反例 77](docs/Assumptions.md#acc-boundary-77)排除两种辅助水平的全域证书。[反例 78](docs/Assumptions.md#acc-degree-78)验证精确裕度在正速点退化及直接残差对输入的依赖性。
- [受限域判据](Examples/ACCRestricted.lean#L108)给出不限车距时的充要条件。[共同制动](Tests/ACCRestricted.lean#L46)与[独立下游](integration/Downstream/IntegralDemo/Restricted.lean#L69)分别检验轨迹复用和证书范围。第 4 章[初审整改](docs/Chapter4Remediation.md#p2-06)已完成 9/15 项，版本仍为 `0.3.0`。

### 第 4 章 P2-05 及前五项 P2 联合验收

- [式 (4.27) 直接分支](docs/Chapter4Coverage.md#direct-residual)新增 `highResidualInputs` 和 FEAS-105–114。给出严格保守性判据、精确标量区间、逐点与整段接口及初始冲突的后果。
- [二阶正例](Tests/DirectTrajectory.lean#L161)验证固定零控制的适用范围。允许重新选择输入时，[常值控制解](Tests/DirectTrajectory.lean#L186)证明本例中初始逐点可行足以构造有限代价轨迹。[反例 76](docs/Assumptions.md#direct-residual-76)证明直接残差可与物理界冲突。
- [P2-01 至 P2-05 联合验收](docs/Chapter4Remediation.md#p2-first)共新增 57 条公开结果及反例 72–76。开发版累计 110 个专题模块、549 条公开定理与引理、76 个编号反例。[第 4 章整改](docs/Chapter4Remediation.md)完成 8/15，项目版本保持 `0.3.0`。

### 第 4 章 P2-04

- [半开段比较与终点见证](docs/Chapter4Coverage.md#hold-endpoint)新增 CBF-012–013、FEAS-098–104 和 SD-033–034。原 FEAS-015、036、039 保留，新增[从弱化条件恢复原结论的测试](Tests/Endpoint.lean)。
- [反例 75](docs/Assumptions.md#endpoint-switch-75)区分终点存在与新命令的可行性。另验证初始余量、残差、正时长和左连续性的作用，并在[独立下游](integration/Downstream/IntegralDemo/Comparison.lean#L223)调用二阶结果。
- 开发版累计 109 个专题模块、539 条公开定理与引理、75 个编号反例。[第 4 章整改](docs/Chapter4Remediation.md#p2-04)完成 7/15，项目版本仍为 `0.3.0`。

### 第 4 章 P2-03

- 新增 [`Dynamics.ConstantInput`](ILeanSafeAutonomyCBF/Dynamics/ConstantInput.lean)、[`Feasibility.CertifiedHold`](ILeanSafeAutonomyCBF/Feasibility/CertifiedHold.lean) 和 [`Synthesis.HeldFeasibility`](ILeanSafeAutonomyCBF/Synthesis/HeldFeasibility.lean)。由已有局部 Lipschitz 条件证明常输入解唯一性，给出指定保持段、原端点证书及实际零阶保持之间的[转移条件](docs/Chapter4Coverage.md#certified-hold)。
- [反例 74](docs/Assumptions.md#rotation-hold-74)验证相同端点下的不同执行。[一阶与高阶调用](Tests/CertifiedHoldQP.lean)复用旧接口，[独立下游](integration/Downstream/IntegralDemo/Held.lean#L224)核对切换点与非零起始时刻。
- 开发版累计 106 个专题模块、528 条公开定理与引理、74 个编号反例。[第 4 章整改](docs/Chapter4Remediation.md#p2-03)完成 6/15，项目版本仍为 `0.3.0`。

### 第 4 章 P2-02

- 新增 [`Feasibility.LowerBound`](ILeanSafeAutonomyCBF/Feasibility/LowerBound.lean) 与 [FEAS-082–090](docs/Chapter4Coverage.md#lower-bound)。合法见证可随状态变化，在实际闭环解上证明一阶行和正阶自治 HOCBF 末行逐点可行。保留固定极值输入的原有接口。
- [反例 63 的穿越检验](Tests/LowerBoundCrossing.lean#L115)验证两种下界跨越变号点时的可行性。[反例 73](docs/Assumptions.md#lower-initial-73)检验保守下界的初值。[独立下游](integration/Downstream/IntegralDemo/Comparison.lean#L142)检验严格次优见证、移动轨迹和二阶平衡轨迹。
- 开发版累计 103 个专题模块、516 条公开定理与引理、73 个编号反例。[第 4 章整改](docs/Chapter4Remediation.md#p2-02)完成 5/15，项目版本仍为 `0.3.0`。

### 第 4 章 P2-01

- 以 `0aa3c6a` 为基线，保留定义 4.3 的原有接口。新增 [`Feasibility.CandidateDomain`](ILeanSafeAutonomyCBF/Feasibility/CandidateDomain.lean) 与 [FEAS-067–081](docs/Chapter4Coverage.md#candidate-domain)，区分局部候选资格、指定状态延拓及候选行一致性。
- [反例 65 的限制版本](docs/Assumptions.md#restricted-65)检验全空间表示与域内同值的差别。[反例 72](docs/Assumptions.md#candidate-extension-72)独立登记。另证开域、闭半空间、切向方向和[独立下游](integration/Downstream/IntegralDemo/Feasibility.lean#L356)的替换条件。
- 开发版累计 102 个专题模块、507 条公开定理与引理、72 个编号反例。[第 4 章整改](docs/Chapter4Remediation.md#p2-01)完成 4/15，项目版本未变。

### 第 4 章 P1 联合验收

- 从 `836dd73` 起合并验收 [P1-01 至 P1-03](docs/Chapter4Remediation.md#p1)。保留经典候选和整段可行性接口，新增 [SD-029](docs/TheoremIndex.md#sd-029)，从逐段解和后继留域构造完整采样执行。[独立下游](integration/Downstream/IntegralDemo/Held.lean#L145)验证随状态变化的决策和拼接安全性。
- 证明表 4.1 初态、含候选行的物理 QP 在[五组增益](Tests/ACCOptimalExecution.lean#L63)下逐步求解可无限继续、采样间安全且可重新求解，覆盖第 300、600 步及所有中间时刻。独立登记[反例 71](docs/Assumptions.md#hold-conservative-71)，说明 `HoldCheck` 的保守性。
- 开发版累计 101 个专题模块、492 条公开定理与引理、71 个编号反例。第 4 章整改 3/15，P1 完成 3/3。项目版本和工具链保持不变。

### 第 4 章 P1-02

- 从报告检查点 `836dd73` 继续，保留 P1-01。新增 [`IsFeasibleWithRow`](ILeanSafeAutonomyCBF/Synthesis/FeasibilityQP.lean#L186) 和 [FEAS-063–066](docs/Chapter4Coverage.md#realized-input)，覆盖删行、整段解的充要条件、安全域上的冗余行判据与前向完备共同反馈的充分条件。
- 独立登记[反例 70](docs/Assumptions.md#candidate-escape-70)。同一初值和时域下，逐点联合可行且存在全时域辅助解，所有满足原行的合法输入却都无法产生覆盖 $[0,1/2]$ 的经典解。另验证[零输入的有限时间逃逸](Tests/Counterexamples/CandidateEscapeBound.lean#L104)和[缩短时域的正例](Tests/Counterexamples/CandidateEscape.lean#L175)。
- [独立下游](integration/Downstream/IntegralDemo/Feasibility.lean#L232)直接调用 FEAS-022、023 和四条新增定理。开发版含 101 个专题模块、491 条公开定理与引理、70 个编号反例。项目版本、工具链与依赖保持不变。

### 第 4 章初审及 P1-01

- [初审报告](docs/第4章_可行性保证理论库只读审查报告_5d70dc5.pdf)基于 `5d70dc5`。[PR #33](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/33) 仅归档报告，合并至 `836dd73`。[分支、合并请求和主分支检查](docs/Chapter4Remediation.md#checkpoint)全部通过。
- [P1-01](docs/Chapter4Remediation.md#p1-01) 保留 `IsCandidateOn` 的代数语义，增加 `IsClassicalCandidateOn`。新增[四条定理 FEAS-059–062](docs/Chapter4Coverage.md#classical-candidate)，涵盖证书构造、沿解求导、两级安全及残差行判据。
- 验证[反例 69](docs/Assumptions.md#candidate-kink-69)、[光滑直接候选](Tests/ClassicalCandidate.lean)与[独立下游状态候选](integration/Downstream/IntegralDemo/Feasibility.lean#L113)。开发版含 101 个专题模块、487 条公开定理与引理和 69 个编号反例。稳定版本及工具链不变。

### 第 4.3 节 ACC 可行性案例

稳定版本 `v0.3.0`，开发基线 `edc824c`。[第 4 章路线](docs/BookMap.md#step-9)完成 3/3 项，该阶段先完成分节验收。新增 1 个专题模块、5 条公开定理与引理（OPT-016–020）及 2 个编号反例，开发版共 101 个专题模块、483 条公开定理与引理和 68 个编号反例。版本、工具链和既有声明不变。

- [式 (4.36)](docs/Chapter4Coverage.md#acc-matrix)区分印刷版和物理版，核对固定状态下的目标及最优决策。[反例 67](docs/Assumptions.md#acc-matrix-67)证明两种输入矩阵的可行性不同。
- [`Optimization.RelaxedInterval`](ILeanSafeAutonomyCBF/Optimization/RelaxedInterval.lean)经总入口导出，覆盖非零松弛下的区间 QP。新增[独立下游示例](integration/Downstream/IntegralDemo/RelaxedInterval.lean)。
- [式 (4.37)](docs/Chapter4Coverage.md#acc-target)核对增益范围、等号不可达、有限触达和长期跟踪限制。[式 (4.38)](docs/Chapter4Coverage.md#acc-stop)检查等速退化及制动距离约束与力界的共同输入。
- [采样控制](docs/Chapter4Coverage.md#acc-holds)给出整段存在性、采样间安全及递归可行充分条件。验证表 4.1 初值的首步最优执行、多步匀速正例及[反例 68](docs/Assumptions.md#acc-hold-68)。

### 第 4.2.2 节例 4.4

以 [v0.3.0](docs/Release.md#v0-3-0) 为稳定基线、`1193d07` 为开发基线。本轮完成[例 4.4 的含阻力 ACC 可行性检验](docs/Chapter4Coverage.md#acc-example44)，覆盖式 (4.28)–(4.35)。新增 1 个专题模块、5 条公开定理与引理（FEAS-054–058）和反例 66。开发版累计 100 个专题模块、478 条公开定理与引理、66 个编号反例。[第 4 章](docs/BookMap.md#step-9)维持 2/3 项，尚未进入第 4.3 节。版本、工具链及既有接口保持不变。

- [输入界及精确裕度](Examples/ACCMargin.lean)给出合法高阶输入存在的充要条件。正速度下去掉阻力项得到严格较小的裕度。[归一化与候选条件](Examples/ACCCandidate.lean)核对一阶相对阶、增益选择和速度上界，保留边界等号。
- [保守裕度比较定理](ILeanSafeAutonomyCBF/Feasibility/Comparison.lean)在给定解上从下界保持推导原行可行性。另证明共同输入判据、实际执行下的保持性和固定极值输入的构造，见 [ACC 调用](Examples/ACCComparison.lean)。
- [车距判据](Examples/ACCComparison.lean#L55)分别刻画给定车速时的精确可行条件和对所有上界内正车速的保守条件。由正速初值与比较条件证明[局部安全制动解存在](Examples/ACCComparison.lean#L192)。
- [反例 66](docs/Assumptions.md#case-66)给出满足速度界和候选行却失去可行输入的闭环解。失效点仍在高阶交集内，因而该模型和增益在整个交集上没有有界输入 HOCBF 证书。[制动反馈](Tests/ACCBraking.lean)从相同初值给出可行轨迹。另一个初值验证速度上界对有限时域硬约束可行性并非必要。
- [总入口](ILeanSafeAutonomyCBF.lean)新增 `Feasibility.Comparison`，直接公开导入 39 个模块。[独立下游](integration/Downstream/IntegralDemo/Comparison.lean)在二阶系统上复用比较定理，累计 9 个下游模块。见[调用说明](docs/LibraryUsage.md#acc-example44)。

### 第 4.2.2 节一般理论

以 [v0.3.0](docs/Release.md#v0-3-0) 为稳定基线、`de62a27` 为开发基线。本轮完成[高相对阶约束的可行性保证](docs/Chapter4Coverage.md#high-order)的一般理论，新增 4 个专题模块、30 条公开定理与引理和反例 64–65。开发版累计 99 个专题模块、473 条公开定理与引理、65 个编号反例。[第 4 章](docs/BookMap.md#step-9)维持 2/3 项，例 4.4 与第 4.3 节尚未开展。版本、工具链及既有接口保持不变。

- [式 (4.22)–(4.24)](ILeanSafeAutonomyCBF/Feasibility/HighOrder.lean)将正阶自治 HOCBF 末行化为上一级输出的一阶行，给出单行盒判据、固定极值输入下的可行裕度和线性末级增益下的相对阶判据。[反例 64](docs/Assumptions.md#high-degree-64)验证了状态项完全抵消时裕度可以是常数。
- [定理 4.4–4.5 的条件修正版](ILeanSafeAutonomyCBF/Feasibility/HighOrderControl.lean)区分沿解保持可行、同一输入满足多行及原输出安全。[反例 65](docs/Assumptions.md#high-candidate-65)证明只落实候选行和输入界仍可失去末行可行性。[同模型对照](Tests/HighOrderControl.lean)验证固定极值输入的构造，并展示仅执行式 (4.25) 时实际末行可能为负。
- [式 (4.27)](ILeanSafeAutonomyCBF/OptimalControl/HighOrder.lean)保留动力学、初值、输入界和 CLF 松弛，加入高阶末行及附加硬行。[逐点问题与后继条件](ILeanSafeAutonomyCBF/Synthesis/HighOrderFeasibility.lean)分别处理有限 QP、共同反馈和允许的保持段。[实例](Tests/HighOrderFeasibility.lean)给出零代价最优解，并证明从反例 65 失去可行性的状态重新出发时，任意 CLF 松弛都无法恢复可行性。
- [注 4.1 的多行测试](Tests/HighOrderFamily.lean)对比共用极值输入的情形和要求 $u\ge1$ 与 $u\le9/16$ 的两条冲突行。[总入口](ILeanSafeAutonomyCBF.lean)新增 `Synthesis.HighOrderFeasibility`，直接公开导入 38 个模块。[独立下游](docs/LibraryUsage.md#high-order)新增 `IntegralDemo.HighOrder`，累计 8 个模块。

### 第 4.2 节引言与第 4.2.1 节

以 `v0.3.0` 为稳定基线、`cbd70aa` 为开发基线。本轮增加 7 个专题模块、33 条公开定理与引理（CON-024–033、FEAS-001–023）和[反例 60–63](docs/Assumptions.md#units-60)。保留版本、工具链及既有接口。

- [定义 4.1–4.3、例 4.3 与引理 4.1](docs/Chapter4Coverage.md#first-order)覆盖采样后继、ACC 力约束、共同输入、单行投影和候选残差。
- [定理 4.2](docs/Chapter4Coverage.md#barrier)区分初始可行、沿解保持与共同反馈。[定理 4.3](docs/Chapter4Coverage.md#candidate)验证正比例行的共同输入，给出可执行的固定顶点构造。
- [式 (4.17)](docs/Chapter4Coverage.md#augmented)验证两种额外硬行与具体最优解。[式 (4.18)–(4.21)](docs/Chapter4Coverage.md#sign)给出对称内盒、精确裕度与不可微反例。新增[独立下游验证](integration/Downstream/IntegralDemo/Feasibility.lean)。

### 第 4.1 节

以 [v0.3.0](docs/Release.md#v0-3-0) 为基线，新增 7 个专题模块、28 条公开定理与引理、[反例 58 和 59](docs/Assumptions.md#penalty-58)。保留全部历史接口、标签及工具链版本。

- [式 (4.1) 与非负权存在性](docs/Chapter4Coverage.md#penalty)核对实际递推与自主展开，分别证明全局比较和零输入两种条件。
- [输入盒顶点](docs/Chapter4Coverage.md#row)给出单行最大裕度和可行性判据。[严格正权](docs/Chapter4Coverage.md#positive)提供紧域、统一损失及二阶有界输出三类条件。
- [ACC 初值](docs/Chapter4Coverage.md#acc)与[独立下游实例](integration/Downstream/IntegralDemo/Penalty.lean)验证具体调用。图 4.1 只覆盖初始状态和输入范围。

## v0.3.0 · 2026-12-18

[GitHub Release](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/releases/tag/v0.3.0) · [提交 `555f12d`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/555f12db485a0e396b8e9678a80b4ad92c444dc0) · [发布验证记录](docs/Release.md#v0-3-0)

第 3 章高阶控制障碍函数理论库覆盖相对阶、HOBF、HOCBF、积分型 HOCBF、逐点优化和采样执行。相对 `v0.2.0`，专题模块从 45 个增至 81 个，公开定理与引理从 155 条增至 382 条，编号反例从 30 个增至 57 个。保留原有接口、编号和 Lean 与 Mathlib `v4.37.0-rc2` 工具链。

### 第 3 章 · 最终复审与引用

- [最终复审报告](docs/第3章_最终复审与版本发布条件核查_a4645ac.pdf)核对了 [40 个原书编号对象](docs/Chapter3Coverage.md)和[反例 31–57](docs/Chapter3Coverage.md#limits)。定理 3.1–3.3 的适用条件见[逐条对照](docs/Chapter3Coverage.md#theorems)。三幅图核对参数与数学主张，未复现完整数值曲线。
- [复审修订记录](docs/Chapter3Remediation.md#final-review)逐项说明增益下标、时空可微性、解的投影与提升、辅助输入域及有限维 QP 条件。修订保留 Lean 声明和编号历史。
- [独立下游](docs/LibraryUsage.md#integral-demo)通过主库总入口验证联合取优、逐解提升、采样投影、裕度提取和通道阶数。使用条件与复现方法见[跨项目引用](docs/LibraryUsage.md#public-dependency)。

### 第 3 章 · 只读审查与整改

- 以 `763f844` 为基线完成[只读审查](docs/第3章_HOCBF理论库只读审查报告_763f844.pdf)，报告随 [PR #20](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/20) 归档。新增[整改清单](docs/Chapter3Remediation.md)，与路线进度分别计数。
- P1-01 建立[第 3 章原书覆盖表](docs/Chapter3Coverage.md)，登记 40 个编号对象，补充定理索引反查和[式 (3.19) 的量词核对](docs/Chapter3Coverage.md#quantifiers)。同步例 2.1 的现有证据。本项不新增 Lean 声明。
- [P1-02](docs/Chapter3Remediation.md#p1-02) 为定义 3.5 增加[直达通道保留条件](ILeanSafeAutonomyCBF/HOCBF/DirectChannels.lean)，保留现有接口。登记 [IHOCBF-015 至 IHOCBF-021](docs/Chapter3Coverage.md#direct-channels)，该阶段结束时主库累计 316 条公开定理与引理。[反例 47](docs/Assumptions.md#dropped-direct-channel)区分固定扩展丢列、存在量词的反向推论和输入域限制。
- [P1-03](docs/Chapter3Remediation.md#p1-03) 新增[二阶直达系数](ILeanSafeAutonomyCBF/HOCBF/DirectCoefficient.lean)的混合项公式、相等条件和独立余项判据。登记 [IHOCBF-022 至 IHOCBF-030](docs/Chapter3Coverage.md#direct-coefficient)。用[常系数正例](Tests/DirectCoefficient.lean)和[反例 48](Tests/Counterexamples/DirectCoefficient.lean)区分同一决策与上确界。三项 P1 完成时，主库累计 325 条公开定理与引理。
- [P2-01](docs/Chapter3Remediation.md#p2-01-evidence) 在 `1d8f763` 基础上新增[指定初值的解、延拓和有限段联合保持](docs/Chapter3Coverage.md#continuation)，登记 DYN-013 至 DYN-018、INV-023 至 INV-028、IHOCBF-031 至 IHOCBF-032。证明[统一步长与 Lipschitz 充分条件](docs/Assumptions.md#continuation)，通过[反例 49](docs/Assumptions.md#finite-escape-49)及[完备正例](Examples/CompleteChain.lean)核对全局存在性的独立要求。
- [P2-02](docs/Chapter3Remediation.md#p2-02-evidence) 保留反例 37，证明原模型无法覆盖所有合格起点解。新增[全称条件与两条公开定理](docs/Chapter3Coverage.md#book-inputs-from) HOCBF-038、HOCBF-039。[反例 50](docs/Assumptions.md#all-solutions-50)只改漂移，在全状态满足印刷式 (3.7) 的情况下验证一族解越界，同时核查沿解比较条件。
- [P2-03](docs/Chapter3Remediation.md#p2-03-evidence) 区分物理盒保持、逐坐标有界和完整辅助状态有界。新增 [DYN-019 至 DYN-022、IHOCBF-033 至 IHOCBF-041](docs/Chapter3Coverage.md#auxiliary-boundedness)。对照[反例 42 的高阶初值正例](Tests/AuxiliaryInitial.lean#L104)与[反例 51](docs/Assumptions.md#unbounded-51)，给出配对线性增益下的闭盒连续重构条件和独立的次水平集判据。
- [P2-04](docs/Chapter3Remediation.md#p2-04-evidence) 新增[正阶输出提取、时间覆盖判据与带覆盖的执行投影](docs/Chapter3Coverage.md#covered-projection)，登记 HOCBF-040 至 HOCBF-043、SD-025 至 SD-028 和 HSD-012 至 HSD-014。验证[零阶反例 52](docs/Assumptions.md#zero-order-52)、[有限时间累积反例 53](docs/Assumptions.md#accumulation-53)及[切换时刻的状态与输入](Tests/HeldProjection.lean#L45)。保留既有交集及投影接口。
- [P2-05](docs/Chapter3Remediation.md#p2-05-evidence) 在 `b5776f4` 基础上证明[反例 44 的原初态制动界](Tests/Counterexamples/HeldBraking.lean#L60)。新增[标量区间投影定理](docs/Chapter3Coverage.md#held-comparison-54) OPT-014、OPT-015，独立登记[反例 54](Tests/Counterexamples/HeldComparison.lean#L96)。同一初态、输入盒和 QP 下，连续最优反馈安全，周期 0.1 秒的采样保持执行在两次采样之间越界。已验证精确越界区间及整域可行性限制。
- [P2-06](docs/Chapter3Remediation.md#p2-06-evidence) 保留反例 45，独立登记[反例 55](Tests/Counterexamples/RobotEffort.lean#L90)。证明初始 QP 的唯一最优决策在保持期间立即违反速度下界障碍行，而物理速度仍合规，同一状态仍有可行决策。给出该直行族的[整段可行区间与最小能量决策](docs/Assumptions.md#robot-effort-55)。新增 5 个测试模块，主库接口不变。
- [P2-07](docs/Chapter3Remediation.md#p2-07-evidence) 对普通和增广机器人证明[跨采样段对称性及连续避障条件下的目标不可达性](Examples/RobotSampled.lean#L106)，并给出[改变软行后的最优转向](Tests/RobotTurn.lean#L52)及真实首段解。新增 3 个示例和 2 个测试模块。见 [P2-05 至 P2-07 联合验收](docs/Chapter3Remediation.md#p2-sampling-checkpoint)。
- [P2-08](docs/Chapter3Remediation.md#p2-08-evidence) 证明 ACC 的[严格正速度下界和联合可行条件](docs/Assumptions.md#acc-speed)。在原书初态对照[连续反馈](Tests/ACCSpeed.lean#L59)与[反例 56](Tests/Counterexamples/ACCSpeed.lean#L142)的最大制动，验证同时满足两种车距条件仍可能停车。新增 2 个示例模块和 2 个测试模块，主库接口与定理编号不变。
- [P2-09](docs/Chapter3Remediation.md#p2-09-evidence) 为 IHOCBF-008、IHOCBF-014 和 HSD-008 分别增加[库内及独立下游调用](docs/Chapter3Coverage.md#integral-witnesses)。验证联合最大点、全体安全初值解的兼容提升及切换前后的动力学。新增 1 个示例模块、2 个测试模块和独立 Lake 目标 [`IntegralDemo`](docs/LibraryUsage.md#integral-demo)，纳入默认下游构建及 CI 内核重放。保留水箱目标、反例 43、56 和全部主库编号。
- [P2-10](docs/Chapter3Remediation.md#p2-10-evidence) 登记 HOBF-016 至 HOBF-026，证明[逐层增益选择和零值限制](docs/Chapter3Coverage.md#note-3-1)、[严格正初值的指数下界和交集保持](docs/Assumptions.md#hobf-strict)。新增[反例 57](docs/Chapter3Coverage.md#ce-57)，完成 [P2-08 至 P2-10 联合验收](docs/Chapter3Remediation.md#p2-final-checkpoint)。
- [P3-01](docs/Chapter3Remediation.md#p3-01-evidence) 修订 [HSD-007](docs/TheoremIndex.md#hsd-007) 和 [HSD-010](docs/TheoremIndex.md#hsd-010) 的结论说明。在[库内](Tests/HeldSafety.lean)和[独立下游](integration/Downstream/IntegralDemo/Margins.lean)分别检验拼接交集保持、逐行非负及输入成员关系。主库签名、编号和反例数量保持不变。
- [P3-02](docs/Chapter3Remediation.md#p3-02-evidence) 保留定义 3.4 的全称量词，新增 [RD-025 至 RD-027](docs/Assumptions.md#channel-family) 及 [IHOCBF-042](docs/TheoremIndex.md#ihocbf-042)。证明原系统最大阶由直达通道取得，并在[独立下游](integration/Downstream/IntegralDemo/ChannelFamily.lean)区分固定增广证书与原系统的通道要求。
- [P3-03](docs/Chapter3Remediation.md#p3-03-evidence) 核对跨章引用、注 3.3 的等价范围和图 3.1–3.3 的参数来源。新增[双积分器增益次序测试](Tests/LinearGainOrder.lean)，验证相同输入约束下初始交集仍可能不同。[第 3 章 16 项整改](docs/Chapter3Remediation.md#p3-checkpoint)均已验收。

### 第 3 章 · 第 3.5 节高阶 QP 与机器人控制

- 新增 [HOCBF-QP 和 iHOCBF-QP](ILeanSafeAutonomyCBF/Synthesis/HOCBFQP.lean)、[凸性和取优条件](ILeanSafeAutonomyCBF/Synthesis/HOCBFQPGeometry.lean)及[高阶采样间安全](ILeanSafeAutonomyCBF/Synthesis/HeldSafety.lean)。登记 HQP-001 至 HQP-022、HSD-001 至 HSD-011。该阶段结束时主库累计 309 条公开定理与引理。
- 检验[机器人相对阶](Examples/Robot.lean)、[两套硬约束](Examples/RobotQP.lean)、[零转向条件](Examples/RobotSteering.lean)及[保持段积分](Examples/RobotCost.lean)。[反例四十四至四十六](docs/Assumptions.md#held-hocbf)检验采样间越界、逐点目标与终端代价、遗漏辅助行。
- 验证[ACC 首个采样区间](Examples/ACCHeldQP.lean)、[机器人可行运动](Examples/RobotHold.lean)及[增广控制切换](Tests/HeldSafety.lean)。[第 3 章路线](docs/BookMap.md#step-8)完成 7/7 项。

### 第 3 章 · 多输入系统与积分型高阶控制障碍函数

- 形式化[定义 3.4](ILeanSafeAutonomyCBF/Dynamics/ChannelDegree.lean)和[定义 3.5](ILeanSafeAutonomyCBF/HOCBF/Integral.lean)。证明[定理 3.3 的条件版本](ILeanSafeAutonomyCBF/HOCBF/IntegralSafety.lean)，提供[输入界](ILeanSafeAutonomyCBF/HOCBF/AuxiliaryBounds.lean)和[增广解的投影](ILeanSafeAutonomyCBF/Dynamics/Augmentation.lean)，包括注 3.4 的非仿射接口。
- 核对[独轮车的三阶导数](Examples/UnicycleIntegral.lean)。[反例四十一至四十三](docs/Assumptions.md#ihocbf-derivative)分别检验印刷式符号、辅助初值和投影范围。补充[混合阶次证书](Examples/IntegralBarrier.lean)及[独轮车沿解安全性](Examples/UnicycleSafety.lean)。
- 登记 DYN-008 至 DYN-012、RD-013 至 RD-024、IHOCBF-001 至 IHOCBF-014，新增 31 条公开定理与引理。[第 3 章路线](docs/BookMap.md#step-8)累计完成 6/7 项。

### 第 3 章 · 例 2.1、例 3.1–3.2 与第 3.3 节 ACC

- 新增[二次增益比较](ILeanSafeAutonomyCBF/Foundations/QuadraticComparison.lean)、[有界标量输入](ILeanSafeAutonomyCBF/Constraints/ScalarBounds.lean)与[沿解高阶安全性](ILeanSafeAutonomyCBF/HOCBF/AlongSolution.lean)。登记 FND-014 至 FND-017、CON-016 至 CON-018 和 HOCBF-035 至 HOCBF-037。
- 形式化[车辆模型和式 (3.10)](Examples/AdaptiveCruiseControl.lean)，证明[输入可行性充要条件](Examples/ACCFeasibility.lean)及[两类增益的安全性](Examples/ACCSafety.lean)。[原书初值](Tests/ACC.lean)允许整个输入区间，[反例三十九、四十](docs/Assumptions.md#acc-linear-exit)均严格满足两层初始条件但无可行控制。
- 验证[从原书初值出发的连续反馈和全局解](Tests/ACCTrajectory.lean)，区分[速度跟踪、长期安全和有限时域代价](Examples/ACCTracking.lean)。更新[使用示例](docs/LibraryUsage.md#acc)和[形式化路线](docs/BookMap.md#step-8)，第 3 章累计完成 5/7 项。

### 第 3 章 · 定义 3.3 与定理 3.2

- 增加[时变相对阶](ILeanSafeAutonomyCBF/Dynamics/TimeVaryingRelativeDegree.lean)和[高阶控制递推](ILeanSafeAutonomyCBF/HOCBF/Basic.lean)，对照[式 (3.6) 的纯导数展开](ILeanSafeAutonomyCBF/HOCBF/Expansion.lean)及[式 (3.7) 的输入集](ILeanSafeAutonomyCBF/HOCBF/Book.lean)。一阶自治证书可以回到定义 2.3。登记 TDR-001 至 TDR-009 和 HOCBF-001 至 HOCBF-034。
- [反例三十七](docs/Assumptions.md#hocbf-exit)说明按纯导数展开时，时间混合项会影响定理 3.2 的结论。[反例三十八](docs/Assumptions.md#hocbf-unattained)在闭而非紧的输入集上同时检验两种上确界条件。
- 证明[沿解版、比较修正版与自治版](ILeanSafeAutonomyCBF/HOCBF/ForwardInvariance.lean)，验证式 (3.8)–(3.9) 的[双积分器正例](Tests/HOCBFDoubleIntegrator.lean)与[下游调用](docs/LibraryUsage.md#hocbf)。第 3 章已完成前四项验收。

### 第 3 章 · 定义 3.2 与定理 3.1

- 新增[标量比较](ILeanSafeAutonomyCBF/Foundations/Comparison.lean)、[时变前向不变性](ILeanSafeAutonomyCBF/Invariance/TimeVarying.lean)、[有限递推](ILeanSafeAutonomyCBF/HOCBF/Chain.lean)与 [HOBF](ILeanSafeAutonomyCBF/HOCBF/HOBF.lean) 模块，登记 FND-012 至 FND-013、INV-018 至 INV-022 和 HOBF-001 至 HOBF-015。
- [反例三十四](docs/Assumptions.md#hobf-exit)否定仅凭交集内式 (3.5) 推出前向不变。另证[沿解与切触判据](docs/TheoremIndex.md#hobf-013)及严格和邻域充分条件。[反例三十五](docs/Assumptions.md#hobf-initial)与[反例三十六](docs/Assumptions.md#hobf-extension)分别检验初值及增益延拓。
- 增加[两个时变正例](Tests/HOBF.lean)、[注 3.1 的初值检验](Tests/PublicAPI.lean#L75)与[下游调用示例](docs/LibraryUsage.md#hobf)。第 3 章完成前三项验收。

### 第 3 章 · 定义 3.1（相对阶）

- [时间全导数](ILeanSafeAutonomyCBF/Dynamics/TotalDerivative.lean)给出时变输出的求导分解与沿解链式法则，登记 [DYN-005 至 DYN-007](docs/TheoremIndex.md#dyn-005)。
- [相对阶](ILeanSafeAutonomyCBF/Dynamics/RelativeDegree.lean)定义漂移 Lie 导数迭代和区域相对阶，证明首次非零、子集限制、唯一性及实际输出的迭代导数公式，登记 [RD-001 至 RD-012](docs/TheoremIndex.md#rd-001)。
- [单积分器和双积分器测试](Tests/RelativeDegree.lean)验证一阶、二阶和区间端点。[反例三十一至三十三](docs/Assumptions.md#no-finite-degree)分别检验退化点、单点条件与允许输入集。

## v0.2.0 · 2026-12-16

[GitHub Release](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/releases/tag/v0.2.0) · [提交 `b9c2037`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/b9c20371d8313f1d5cbcdbe2fb20682b1b81d377) · [发布验证记录](docs/Release.md#v0-2-0)

第 2 章既定路线的 19 项任务和初审的 15 项整改均已验收。相对 `v0.1.0`，专题模块由 14 个增至 45 个，[公开定理与引理](docs/TheoremIndex.md)由 23 条增至 155 条，[编号反例](docs/Assumptions.md)由 4 个增至 30 个。Lean 与 Mathlib 均保持 `v4.37.0-rc2`，总入口仍为 `import ILeanSafeAutonomyCBF`。

### 第 2.5 节的可行性、优化与反馈

- 新增[仿射约束](ILeanSafeAutonomyCBF/Constraints/Affine.lean)、[公共输入集与联合可行性](ILeanSafeAutonomyCBF/Constraints/JointFeasibility.lean)，登记 `CON-001` 至 `CON-004`。
- 证明联合可行推出分别可行，构造[两条仿射约束的反例](Tests/Counterexamples/JointFeasibility.lean)否定逆命题。这一蕴涵只涉及固定时刻和状态的共同输入，不能据此推出 QP 最优解存在或递归可行性。

- 形式化[有限时域 OCP 与 OCP-CBF](docs/Assumptions.md#ocp)，覆盖式 (2.17)–(2.20)。分别定义约束可行性、代价可积性和最小值的取得，增加[非零目标的最优性测试](Tests/OptimalControl.lean)。
- 证明自由松弛的消去、带条件的可行性蕴涵与全程判据，登记 `FND-005`、`CON-005` 至 `CON-010`、`OCP-001` 至 `OCP-009`。用[输入冲突](Tests/Counterexamples/OCP.lean)、[有限时间逃逸](Tests/Counterexamples/FiniteEscape.lean)、[负值延拓和不安全初值](Tests/Counterexamples/CBFExtension.lean)检验四种推断。

- 形式化[式 (2.21) 的逐点优化](docs/Assumptions.md#pointwise)，证明硬约束可行性判据、仿射行表示、最优松弛公式以及最优决策存在与唯一的充分条件。登记 `CON-011` 至 `CON-015`、`OPT-001` 至 `OPT-013` 和 `QP-001` 至 `QP-010`。
- 用[单积分器](Tests/Pointwise.lean)验证解析最优决策和代价。[三个反例](Tests/Counterexamples/Pointwise.lean)覆盖硬约束冲突、零松弛权重下的多解和严格递增但不取最小值的跳跃代价。

- 证明[连续时间可行反馈的安全性与松弛 CLF 估计](docs/Assumptions.md#feedback)，覆盖有限区间估计、零松弛指数界、有界松弛的误差上极限与松弛趋零时的常目标跟踪。登记 `FND-006` 至 `FND-010`、`RCLF-001` 至 `RCLF-010`、`OCP-010` 至 `OCP-012` 和 `FB-001` 至 `FB-007`。
- 增加[零松弛回归](Tests/FeedbackSafety.lean)、[非零目标跟踪](Tests/RelaxedCLF.lean)及[反例十三、十四](Tests/Counterexamples/RelaxedCLF.lean)。[反例十五](Tests/Counterexamples/OptimalRelaxation.lean)证明同一系统中，即使零松弛控制可安全收敛，正罚权下的逐点唯一最优反馈仍可能停在非目标状态。

### 采样控制与零阶保持

- 完成[第 2.5 节第 5 项](docs/BookMap.md#step-7)。将标量保号与区间不变性推广到任意起点，式 (2.20) 与保持执行复用同一个[区间安全定理](ILeanSafeAutonomyCBF/CBF/Interval.lean)。原有公开声明的类型不变。
- 建立[采样时钟、零阶保持和分段解](ILeanSafeAutonomyCBF/SampledData/Schedule.lean)，证明[时间覆盖、状态连续与安全拼接](ILeanSafeAutonomyCBF/SampledData/IntervalSafety.lean)及[保持期间的裕度判据](ILeanSafeAutonomyCBF/Synthesis/HeldCBF.lean)。新增 `FND-011`、`INV-005` 至 `INV-010`、`CBF-006` 和 `SD-001` 至 `SD-020`。
- 验证单积分器采样反馈的[精确安全周期](Examples/SampledIntegrator.lean#L180)和[反例十六至十九](docs/Assumptions.md#case-16)，涵盖解的延拓、采样行可行、所有采样状态安全和有限时间聚积。

### 边界判据、状态域与分段执行

- 完成[第 2 章覆盖核对与正则边界整改](docs/Chapter2Remediation.md)。保留 `INV-004`，新增 `INV-011` 至 `INV-016`，证明式 (2.6) 在[自治场和时变场](ILeanSafeAutonomyCBF/Invariance/Nagumo.lean)下各自的充要条件。
- 补充[反例十六的边界可解性检验](Tests/Interval.lean#L93)，新增[退化表示](Tests/Counterexamples/DegenerateBoundary.lean)与[时变场重启](Tests/Counterexamples/InitialTime.lean)两个反例。

- 新增 [INV-017](docs/TheoremIndex.md#inv-017)，从安全集的前向不变性和集合包含关系推得沿解状态约束。复用 INV-002 验证[同一闭环的有界交集](Tests/StateDomain.lean#L54)，新增[反例二十二、二十三](docs/Assumptions.md#case-22)检验状态越界与初值范围。

- 增加[有限分段 OCP 和 OCP-CBF](docs/Assumptions.md#piecewise)，保留原有经典接口。登记 `SD-021` 至 `SD-024`、`DYN-004` 和 `OCP-013` 至 `OCP-025`，涵盖有限安全、切换速度匹配、两种可积性与代价加和。
- 新增[反例二十四](Tests/Counterexamples/Piecewise.lean#L171)，同时验证[输入跳变但速度匹配的正例](Tests/Piecewise.lean#L102)和[非零终端罚与松弛罚](Tests/PiecewiseCost.lean#L101)。[第 2 章整改](docs/Chapter2Remediation.md#p1)的四项 P1 已验收。

### 适用条件与反例

- 修正 [RCLF-003](docs/TheoremIndex.md#rclf-003) 和 [RCLF-006](docs/TheoremIndex.md#rclf-006) 的索引，显式列出 $a\le t$，保留 Lean 声明和证明。新增[反例二十五](Tests/Counterexamples/ReversedInterval.lean#L63)及正向、单点区间调用测试。

- 新增 [CBF-007 至 CBF-010](docs/Assumptions.md#violation)，验证式 (2.9)–(2.10) 的障碍违反量衰减，以及误差界或紧集条件下的距离收敛。[反例二十六](Tests/Counterexamples/BarrierDistance.lean#L90)给出距离恒为一的轨迹，[反例二十七](Tests/Counterexamples/AsymptoticEntry.lean#L65)给出距离指数趋零却从未进入的轨迹。

- 新增 [CBF-011 与 CLF-005](docs/Assumptions.md#attainment)，从紧输入集上的函数证书取得满足单行约束的输入。QP-008 复用 CBF-011，原接口和紧性条件不变。新增[闭非紧反例二十八、二十九](Tests/Counterexamples/Unattained.lean)及[紧盒对照](Tests/Attainment.lean)。

- 新增[反例三十](docs/Assumptions.md#case-30)。通过二维欧氏输入盒和式 (2.21) 的实际接口，证明每个状态都有唯一最优解，任何可行反馈仍会在安全集内部跳变。另证所选最优反馈下的闭环前向完备且安全。QP-010 和 FB-002 的声明保持不变。

- 扩展[反例十五](docs/Assumptions.md#case-15)，证明同一初值下两条轨迹均可行且代价可积。通过精确积分，验证式 (2.21) 的逐点唯一最优策略在式 (2.17) 和 (2.20) 下均非全程最优。沿用已有编号和主库接口。

### 下游复用与工程验证

- 为 STAB-001、CON-015、OPT-001、OCP-010 补充[具名调用测试](docs/Chapter2Remediation.md#call-verification)。独立下游增加[采样水箱](docs/LibraryUsage.md#tank-sampled)，验证式 (2.21) 的唯一最优决策、实际保持输入与全程非负水位。主库接口不变。

- 将单积分器的[精确周期界](docs/LibraryUsage.md#sampled-integrator)迁入可导入示例 `Examples.SampledIntegrator`。新增首次更新公式和零初值恒零证明。[测试](Tests/Counterexamples/SampledData.lean)直接调用示例，保留两秒保持反例。主库接口和定理编号不变。

- 取消工具链变更触发的自动发布，增加[手动只读预检](docs/Release.md)。按完整提交号核对库版本、变更记录、追加式定理历史及默认分支 CI，新增无写权限的离线回归。

- 修订[跨项目使用说明](docs/LibraryUsage.md#public-dependency)，区分匿名 HTTPS 读取和受限写入。分别验证首发标签与 P2 检查点的下游调用，补记[GitHub 自动验证与重复标签拦截结果](docs/Chapter2Remediation.md#release-verification)。

- 补齐[第 2 章路线清单的 8 项声明定位](docs/Chapter2Remediation.md#roadmap-verification)，核对具名声明、匿名测试与定理编号，并说明[路线和索引检查的覆盖范围](docs/BookMap.md#evidence)。

- 修正 [`ClassKOn` 的注释](ILeanSafeAutonomyCBF/Foundations/ClassK.lean#L16)，增加[函数替换与零点边界测试](docs/Assumptions.md#class-k-zero)。原定义、公开定理和编号历史保持不变。

### 最终复审与复现

- 收录[第 2 章最终复审报告](docs/第2章_最终复审与版本发布条件核查_91edd49.pdf)。报告针对 `91edd49`，其版本核查结果见[复审记录](docs/Chapter2Remediation.md#final-review)。[原书覆盖表](docs/Chapter2Coverage.md#decisions)列明尚未单独形式化的内容。
- 澄清[注 2.2](docs/Chapter2Coverage.md#remarks)中 $L_g b(x)=0$ 的情形。该点的一阶 CBF 约束与控制输入无关，是否满足取决于常数项的符号。
- [定理历史](docs/TheoremHistory.tsv)保留首发版的 23 条记录和 132 条 `v0.2.0-dev` 新增记录。下游项目可在 [Lake 依赖配置](docs/LibraryUsage.md#public-dependency)中设置 `rev = "v0.2.0"`，复现本章 Lean 结果。

## v0.1.0 · 2026-12-15

首个基础理论库版本。Lean 4 与 Mathlib 均锁定在 `v4.37.0-rc2`。使用 `import ILeanSafeAutonomyCBF` 访问公开结果。

### 数学范围

- 形式化定义 2.1–2.4，证明定理 2.1 与定理 2.2 的状态反馈和时间输入版本。区分极值条件、实际输入的选择条件和全局解存在性。
- 提供同一闭环下的二元交集与任意指标族交集不变性。14 个专题模块共收录 23 条公开定理与引理，见[定理索引](docs/TheoremIndex.md)。
- 提供单积分器、安全且收敛的组合证明及[四个反例](docs/Assumptions.md)。第 2.5 节的优化与采样理论尚未形式化。

### 接口与验证

- `lake test` 构建主库、示例和测试，检查传递公理、源码位置、总入口可见性和[定理编号历史](docs/TheoremHistory.tsv)。新增定理 2.2 时间输入版的通用调用测试。
- 独立 [Lake 下游项目](integration/Downstream/Tank.lean)使用有界输入的水箱模型，验证前向不变性、前向完备性及全局非负解的存在性。
- 按[验证说明](README.md#本地验证)运行内核重放和路线检查。GitHub Pages 未启用时跳过网站部署，数学验证仍执行。

### 使用与复现

在下游 Lake 依赖中指定 `rev = "v0.1.0"`，并保留工具链及依赖锁文件。仓库读取权限和调用方法见[跨项目使用](docs/LibraryUsage.md#package)。

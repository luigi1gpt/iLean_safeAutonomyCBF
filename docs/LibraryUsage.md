# CBF 理论库的使用方式与最终定位

**[第 8.2.3.2 节 · 高阶恢复调用](#high-recovery)** · [正阶](Chapter8Coverage.md#degree8232) · [重启与时间上界](Chapter8Coverage.md#finite8232)

**[第 8.2.3.1 节 · 一阶恢复调用](#first-order-recovery)** · [恢复时限](Chapter8Coverage.md#deadline8231) · [目标函数](Chapter8Coverage.md#cost8231) · [切换条件](Chapter8Coverage.md#executed8231)

**[第 8.2.2.3 节 · 联合控制器调用](#joint-controller)** · [整段最优](Chapter8Coverage.md#cost8223) · [采样保持](Chapter8Coverage.md#hold8223) · [备注 8.1](Chapter8Coverage.md#remark81)

**[第 8.2.2.2 节 · 硬约束调用](#hard-limits)** · [共同输入](Chapter8Coverage.md#joint8222) · [反例 172](Assumptions.md#hard-noise-172) · [反例 173](Assumptions.md#lower-noise-173)

**[第 8.2.2 节引言及第 8.2.2.1 节 · 开发版软跟踪](#moving-reference)** · [参考导数](Chapter8Coverage.md#moving822) · [反例 171](Assumptions.md#frozen-target-171)

**[第 8.2.1 节 · 开发版最优性必要条件](#free-extremal)** · [终时变分](Chapter8Coverage.md#variation) · [反例 170](Assumptions.md#stationarity-170)

**[第 8.1 节 · 开发版自由终时规划与执行](#free-reference)** · [公式和判据](Chapter8Coverage.md) · [反例 169](Assumptions.md#free-normalization-169)

**[快速安装 v0.7.0](#public-dependency)** · [第 7 章标签与复审快照](#chapter7-snapshot) · [第 6 章标签与复审快照](#chapter6-snapshot) · [下游构建与重放](#downstream-examples) · [第 7.1 节](#model-matching) · [受限输入迁移](#boundary-transfer) · [第 7.2.1 节基础部分](#event-hold) · [模型 CLF](#model-clf) · [目标排序与最优性](#objective-transfer) · [漂移更新](#drift-history) · [事件 2 驻留时间](#rate-dwell) · [提前触发与采样监测](#sample-guard) · [规范层与严格改善](#highest-tower) · [定理 7.1 单段版](#robust-hold) · [定理 7.2 单段版](#high-hold) · [多段安全](#multi-hold) · [一次制动后永久静止](#brake-tail) · [全时执行](#full-execution) · [ACC 闭裕量](#gap-margin) · [多智能体](#multi-agent) · [触零重启](#sign-restart) · [高阶共同自车](#shared-ego) · [扰动路径与切换层传递](#gap-jump) · [低速阻力与保持解](#speed-floor)

**[v0.5.0 正式版](Release.md#v0-5-0)**　[第 5.1 节 · 从学习参数到执行验证](#learning) · [采样评分与罚权](#score-evidence) · [实验记录与计数](#experiment-evidence) · [公式与适用条件](Chapter5Coverage.md) · [状态标签与定理 5.1](#certified-region) · [反例 82–87](Assumptions.md#fit-82) · [反例 88–91](Assumptions.md#initial-88) · [式 (5.22) 与图 5.5](#augmented) · [反例 92–96](Assumptions.md#augmented-92) · [第 5.2.6 节 · 多步可行性与目标触达](#composite) · [反例 97–101](Assumptions.md#horizon-97) · [回放选择与反例 102](#replay-choice) · [单步判定与反例 103](#regular-depth) · [停止指标与反例 104](#stopping-rate) · [增广保持与反例 105](#augmented-hold) · [首次激活评分与反例 106](#score-derivative) · [算法 1 与反例 107](#search-priority) · [幂增益与反例 108](#power-regularity) · [全局解、二阶重启与反例 109](#global-restarts) · [连续分类与反例 110](#continuous-labels) · [多行物理计划与反例 111](#joint-restarts) · [两轮反馈与反例 112](#feedback-rounds) · [平移复用与反例 113](#translated-replay) · [共同输入与反例 114](#opposed-rows) · [制动损失与反例 115](#braking-loss)。复现第 5 章发布时的结果，请固定[正式标签 `v0.5.0`](#public-dependency)。需要复现审查过程时可选用[复审快照](#chapter5-snapshot)。

**[v0.4.0](Release.md#v0-4-0) 新增**　[第 4.1 节 · 罚权与输入可行性](#penalty) · [第 4.2 节引言与第 4.2.1 节 · 输入冲突、共同控制与后继可行性](#first-order) · [第 4.2.2 节一般理论 · 高阶约束与实际轨迹安全](#high-order) · [例 4.4 · 保守下界与速度上界](#acc-example44) · [第 4.3 节 · 区间 QP](#acc-case) · [经典候选与实际导数](#classical-candidate) · [共同输入与整段可行性](#realized-input) · [候选函数的域与延拓](#candidate-domain) · [变号与可行下界](#lower-bound) · [核验实际保持段](#certified-hold) · [切换前的条件与终点可行性](#hold-endpoint) · [式 (4.27) 直接残差](#direct-residual) · [受限 CBF 证书与边界反证](#acc-certificate) · [有限前缀误差与目标触达](#optimal-target)

**本库的长期目标是成为安全控制研究中可独立引用、可复用、可追溯的 Lean 4 数学基础库。** 研究者可以引入已验证的定理，为自己的模型证明适用条件，再将所得结论用于控制器验证、论文或新的数学研究。

[直接调用](#reuse) · [证明新定理](#research) · [验证控制器](#controller) · [复现论文](#paper) · [对接工程实现](#engineering) · [跨项目使用](#package) · [长期定位](#vision)

## 目前可以使用哪些成果

**[v0.7.0 正式版](Release.md#v0-7-0) · [第 7 章未知动力学与事件触发控制](Chapter7Coverage.md)**　[总入口](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/blob/v0.7.0/ILeanSafeAutonomyCBF.lean)直接公开导入 150 个模块，传递覆盖 269 个专题模块。全库收录 1592 条公开定理与引理、168 个编号反例和 [92 个下游模块](#downstream-examples)。定理 7.1 和 7.2 给出单段安全的条件版。跨段使用时还须验证重启、低层衔接和时间覆盖。

[模型匹配](#model-matching)见 [MDL-001 至 MDL-011](TheoremIndex.md#model-matching)，[受限输入](#boundary-transfer)见 [MDL-012 至 MDL-022](TheoremIndex.md#boundary-transfer)，[触发与重置](#event-hold)见 [EVT-001 至 EVT-027](TheoremIndex.md#event-driven)，[单段安全与鲁棒约束](#robust-hold)见 [EVT-028 至 EVT-059](TheoremIndex.md#robust-hold)。[高阶事件约束](#high-hold)见 [EVT-060 至 EVT-099](TheoremIndex.md#high-hold)。[单智能体多段安全与时间覆盖](#multi-hold)见 [EVT-100 至 EVT-133](TheoremIndex.md#multi-hold)。[多智能体扩展](#multi-agent)见 [EVT-134 至 EVT-168](TheoremIndex.md#multi-agent)。[未知动力学 ACC](#unknown-acc)见 [EVT-169 至 EVT-192](TheoremIndex.md#unknown-acc)。[严格重启](#restart-program)见 [EVT-193 至 EVT-202](TheoremIndex.md#restart-program)。[高阶递推一致性](#high-uniform)见 [EVT-203 至 EVT-218](TheoremIndex.md#high-uniform)。[排除 Zeno 与全时执行](#full-execution)见 [EVT-219 至 EVT-236](TheoremIndex.md#full-execution)。[ACC 换力与递归可行性](#gap-margin)见 [EVT-237 至 EVT-253](TheoremIndex.md#gap-margin)。[模型 CLF 与事件代价](#model-clf)见 [EVT-254 至 EVT-265](TheoremIndex.md#model-clf)。[目标排序与最优性](#objective-transfer)见 [EVT-266 至 EVT-276](TheoremIndex.md#objective-transfer)。[漂移更新](#drift-history)见 [EVT-277 至 EVT-289](TheoremIndex.md#drift-history)。[事件 2 的驻留时间](#rate-dwell)见 [EVT-290 至 EVT-298](TheoremIndex.md#rate-dwell)。[提前触发与采样间监测](#sample-guard)见 [EVT-299 至 EVT-316](TheoremIndex.md#sample-guard)。[规范层与严格改善](#highest-tower)见 [EVT-317 至 EVT-329](TheoremIndex.md#highest-tower)。[触零重启](#sign-restart)见 [EVT-330 至 EVT-343](TheoremIndex.md#sign-restart)。[高阶共同自车](#shared-ego)见 [EVT-344 至 EVT-361](TheoremIndex.md#shared-ego)。[扰动与切换](#gap-jump)见 [EVT-362 至 EVT-384](TheoremIndex.md#gap-jump)。[低速阻力与保持解](#speed-floor)见 [EVT-385 至 EVT-414](TheoremIndex.md#speed-floor)。

**[v0.6.0 正式版](Release.md#v0-6-0)**　[第 6 章](Chapter6Coverage.md)收录定义 6.1 与定理 6.1 的条件版、[定理 6.2 的条件版](#pacbf-strict)、[定理 6.3 的条件版](#pacbf-qp)及[第 6.2.3 节 ACC 案例](#pacbf-acc)。第 6.3 节已完成 [RACBF 定义 6.2 与定理 6.4 的条件版](#racbf)、[第 6.3.1 节的 RACBF 优化](#racbf-qp)、[第 6.3.2 节的比较](#adaptive-comparison)和[第 6.3.3 节的巡航控制](#racbf-acc)。该版共 198 个专题模块、1156 条公开定理与引理、144 个编号反例及 60 个独立下游模块。参见[标签引用与复审快照](#chapter6-snapshot)、[两种投影的比较](#ada-004-call)、[后继重求解](#racbf-exit)、[全域冻结门槛](#racbf-threshold)、[零斜率边界](#adaptive-boundary)、[实际执行](#execution)、[最优反馈正则性](#racbf-feedback)、[冻结最优解](#pacbf-attainment)、[辅助跟踪](#tracking-convergence)、[目标切换](#pacbf-retarget)、[全时安全解](#adaptive-existence)、 [PACBF 物理安全投影](#pacbf-process)、[PACBF 保持裕量](#pacbf-hold)与 [RACBF 共同辅助输入](#racbf-hold)。

`v0.5.0` 收录了[第 5 章的 4/4 项](Chapter5Coverage.md#composite)及审查整改 [P1-01](Chapter5Remediation.md#p1-01)、[P1-02](Chapter5Remediation.md#p1-02)、[P1-03](Chapter5Remediation.md#p1-03)、[P1-04](Chapter5Remediation.md#p1-04)、[P2-01](Chapter5Remediation.md#p2-01)、[P2-02](Chapter5Remediation.md#p2-02)、[P2-03](Chapter5Remediation.md#p2-03)、[P2-04](Chapter5Remediation.md#p2-04)、[P2-05](Chapter5Remediation.md#p2-05)、[P2-06](Chapter5Remediation.md#p2-06)、[P2-07](Chapter5Remediation.md#p2-07)、[P2-08](Chapter5Remediation.md#p2-08)、[P2-09](Chapter5Remediation.md#p2-09)、[P2-10](Chapter5Remediation.md#p2-10)、[P3-01](Chapter5Remediation.md#p3-01)、[P3-02](Chapter5Remediation.md#p3-02) 和 [P3-03](Chapter5Remediation.md#p3-03)。[发布版总入口](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/blob/v0.5.0/ILeanSafeAutonomyCBF.lean)直接导入 73 个模块，覆盖 [154 个专题模块](Architecture.md#modules)和 [883 条公开定理与引理](TheoremIndex.md)。[编号反例](Assumptions.md)共 117 项。

历史版本 `v0.4.0` 含 116 个专题模块、579 条公开定理与引理、81 个编号反例。[该版总入口](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/blob/v0.4.0/ILeanSafeAutonomyCBF.lean)直接导入 51 个模块，其余专题通过公开依赖导出。独立项目可按[版本对照](#public-dependency)固定正式标签，也可在[本地路径下游](#downstream-examples)联调。

先在[定理索引](TheoremIndex.md)按问题选取合适的版本，复制条目中的完整 Lean 声明名，用 `#check` 查看类型。例如，[CBF-001](TheoremIndex.md#cbf-001) 需要对所有安全状态验证实际反馈，[CLF-004](TheoremIndex.md#clf-004) 只要求沿给定解在整个时间半轴验证实际输入。

| 研究问题 | 可用的结果或后续工作 |
| --- | --- |
| 60 次 QP 都可行，能否保证到达目标？ | [完整保持段与进展条件](#composite)给出到达的充分条件。[静止反例](Assumptions.md#stationary-100)有安全绕行路线，所有最优执行却都停在原地。 |
| 速度上界可否替代高阶可行性检查？ | [例 4.4](#acc-example44)区分精确裕度、归一化下界与候选约束。[独立下游](#acc-example44-demo)演示五条定理的用法。 |
| 有非零松弛时怎样判断最优解唯一？ | 使用[区间 QP 判据](#acc-case)。[独立下游](../integration/Downstream/IntegralDemo/RelaxedInterval.lean)给出具体调用。 |
| 高阶末行始终可行，实际输出就安全吗？ | [定理 4.4–4.5 的调用](#high-order)区分逐点存在、实际控制与整段安全。[独立二阶示例](#high-order-demo)给出三种证明。 |
| 速度上限已经允许目标，最优控制何时能达到？ | [有限前缀与容差](#optimal-target)检验每段误差的变化，给出指定时刻和整个时域的下界。 |
| 相对阶为一，为什么边界上仍可能无解？ | [受限证书与边界上界](#acc-certificate)给出构造证书和排除全域证书的两种调用。 |
| 原行与辅助行都合格，还需要检查直接残差吗？ | [直接分支的调用](#direct-residual)核对两行的大小次序，计算实际可行区间。 |
| 输入有界时，怎样判断一阶安全行是否可行？ | [单行判据与共同输入](#first-order)区分盒内见证与放宽区域中的输入。例 4.3 还要区分力与加速度。 |
| 当前可行，下一次求解还会可行吗？ | [给定闭环解与允许后继](#first-order)分别需要整段辅助行与后继证书。有限时域先[确认是否还需下一次求解](#finite-horizon)。[独立下游](#first-order-demo)演示怎样验证一个固定控制。 |
| 采样控制下怎样从高阶交集确认输出安全和实际输入合法？ | [正阶输出与带时间覆盖的投影](#covered-projection)检验阶数、活动区间及切换时的新决策。 |
| 如何把高阶约束接入 QP 并验证数字控制器？ | [高阶逐点问题与保持段](#hocbf-qp)分别检查实际决策、当前增广状态和两次更新之间的约束。 |
| 怎样分别取得采样间安全与逐段输入条件？ | [按返回类型选择接口](#margin-results)，再看[标量下游调用](#margin-demo)在切换点如何取值。 |
| 给定反馈能否保持安全集？ | [定理 2.1 的形式化版本](../ILeanSafeAutonomyCBF/CBF/ForwardInvariance.lean)支持状态反馈和时间输入。需验证所选输入满足安全约束以及相应的正则性。 |
| 初值在安全集外，式 (2.9) 能否保证接近安全集？ | [违反量与集合距离](#violation)分别处理标量衰减、误差界和轨迹最终留在紧集内的情形。 |
| 如何由安全性验证状态约束？ | [集合包含和交集的两种用法](#state-domain)适用于不同初值条件。 |
| 同一个闭环能保持多个安全集的交集吗？ | [交集定理](../ILeanSafeAutonomyCBF/Invariance/Intersection.lean)要求同一向量场分别保持每个集合，支持二元交集与任意指标族。 |
| 能否得到衰减速率和收敛性？ | [定理 2.2 的形式化版本](../ILeanSafeAutonomyCBF/CLF/ExponentialStability.lean)给出函数值与状态范数的指数界。[稳定性模块](../ILeanSafeAutonomyCBF/Stability/Exponential.lean)给出收敛推论。 |
| 每个安全初值都有全局安全解吗？ | 对已有解的安全结论，配合[前向完备性](../ILeanSafeAutonomyCBF/Dynamics/Trajectory.lean)，可用 [`IsForwardInvariant.exists_safe_solution`](../ILeanSafeAutonomyCBF/Invariance/Basic.lean) 得到存在性。 |
| 只有 CBF 或 CLF 证书，能取得合格输入吗？ | [紧输入集上的取值定理](#attainment)分别给出安全输入和硬 CLF 输入。 |
| 各条约束分别可行，是否就有共同输入？ | [点态联合可行性](#joint)给出共同输入判据并证明单向推论。[两行反例](../Tests/Counterexamples/JointFeasibility.lean)否定逆命题。 |
| OCP-CBF 轨迹何时满足原安全约束？ | [有限时域调用](#ocp)给出同一轨迹的转移条件，另见[问题可行性的充要条件](TheoremIndex.md#ocp-009)。 |
| 逐点优化问题是否有唯一解？ | [式 (2.21) 的调用示例](#pointwise)给出可行性和唯一最优决策的充分条件。后继可行性取决于[实际控制与保持规则](#first-order)。 |
| 两次更新之间怎样保证安全？ | [采样控制示例](#sampled)以保持执行和整段证书为前提。[反例十八](Assumptions.md#case-18)检验只看采样状态与输入的局限。 |
| 各状态都有唯一解，可以直接调用反馈安全定理吗？ | 检查实际控制律的局部 Lipschitz 性。参见[反馈定理的使用条件](#feedback)和[反例三十](Assumptions.md#case-30)。 |
| 如何从逐点可行决策得到闭环安全和目标跟踪？ | [连续反馈示例](#feedback)用同一条轨迹说明各自所需条件。[反例十五](Assumptions.md#case-15)说明正松弛罚权和唯一最优性仍不足以保证收敛。 |
| 怎样独立复用 iHOCBF 的取值、提升和采样投影定理？ | [`IntegralDemo`](#integral-demo) 从标量动力学建立证书，分别调用三条定理。见[库内对照](Chapter3Coverage.md#integral-witnesses)。 |
| 空方向族能证明什么，怎样取得实际通道？ | [定义 3.4 的量词](#channel-family)区分逐项条件和指标见证。[独立下游例子](#channel-family-demo)对照空族、单通道与固定扩展。 |
| 控制输入首次显式出现在哪一阶输出导数中？ | [定义 3.1](#relative-degree)给出指定状态集上的相对阶判据。[沿解公式](TheoremIndex.md#rd-012)可用于始终留在该集合中的轨迹段。 |
| 给定向量场和高阶障碍函数，如何证明时变集合交保持不变？ | [定义 3.2 与定理 3.1](#hobf)提供沿解和边界两种证明方法。只在交集内验证最高阶非负仍可能离开交集。 |
| 各层初值严格为正时能保持多大余量？怎样选取初始增益？ | [严格初值与增益选择](#strict-initial)给出沿解的逐层指数下界，并说明何时可以对给定初值逐层选取正斜率。 |
| 怎样从指定的安全初值出发，或保留已有的有限段？ | [解存在与安全延拓](#continuation)分别使用初值和实际终点的半轴解见证。 |
| 怎样用 HOCBF 验证给定反馈的安全性？ | [定义 3.3 与定理 3.2](#hocbf)区分全导数递推与式 (3.6) 的纯导数展开，提供带补充条件的前向不变性定理。 |
| 所有合格初值出发的解都满足式 (3.7)，能否保证安全？ | [沿解量词与越界判据](#book-inputs-from)区分印刷值和实际递推值，给出充分条件与越界时的差异见证。 |
| 自适应巡航控制中，如何检验加速度限制和高阶安全性？ | [ACC 案例](#acc)给出有界输入的联合可行性判据，以及二次增益下的沿解证明。 |
| 保持车距时，如何确保车速严格为正？ | [ACC 速度约束](#acc-speed)给出当前可行区间和沿解的指数下界。[反例 56](Assumptions.md#acc-speed-56)说明两者需要分开验证。 |
| 有界标量 QP 如何求解并比较连续和采样执行？ | [标量区间投影](#scalar-projection)给出最优解，另见[使用同一控制律的反例 54](Assumptions.md#held-comparison-54)。 |
| 怎样检查积分代价最优决策在保持段内的可行性？ | [反例 55 的本地调用](#robot-effort-55)同时检查旧决策、同一状态的替代决策和沿各自轨迹的整段可行性。 |
| 如何从逐点取优判定全程直行和目标不可达？ | [跨段转向示例](#robot-symmetry)分别传入实际保持执行、逐次取优、避障证明与时钟覆盖。 |
| 何时可直接使用原漂移的二阶系数？ | [直达系数示例](#direct-coefficient)核实对整个辅助区间成立的充要条件。 |
| 如何检查增广后指定直达输入的相对阶？ | [通道保留示例](#direct-channels)在同一扩展上配对提升与主链证书。 |
| 直达控制与积分控制共存时，如何证明状态安全且原输入合法？ | [iHOCBF 示例](#ihocbf)区分增广交集、实际选择、输入界和投影范围。 |
| 物理输入在盒内，能否推出完整辅助状态有界？ | [辅助状态有界性](#auxiliary-boundedness)给出紧盒上的连续重构和有界次水平集两种充分条件。 |
| 能否直接验证 AdaCBF？ | 见[路线 10](BookMap.md#step-10)。现阶段可以复用已有基础定义与引理。 |

最新验收状态见 [README 进度表](../README.md#形式化路线)，各个版本的量词、解的存在性和适用限制见[假设与反例记录](Assumptions.md)。下文用一个完整例子说明怎样把安全性、稳定性和解的存在性用于同一条闭环轨迹。

<a id="reuse"></a>

## 一、直接调用已有定理

在本仓库根目录运行 `lake build` 即可构建主库。完整检查见[本地验证说明](../README.md#本地验证)。独立项目可按[公开依赖配置](#public-dependency)固定 `v0.7.0`，使用第 2–7 章的公开接口。下列三条查询也适用于首发版 `v0.1.0`。

在 Lean 文件中导入总入口，查询所需定理的类型。

```lean
import ILeanSafeAutonomyCBF
open SafeAutonomyCBF

#check ControlAffineSystem.IsCBFWith.forwardInvariant
#check ControlAffineSystem.IsCLFWith.exponentiallyStable
#check IsExponentiallyStableFrom.exists_convergent_solution
```

对控制仿射系统 $\dot x=f(x)+g(x)u$ 和给定反馈 $u=k(t,x)$，应用定理 2.1 前需提供三项证明。

| Lean 参数 | 使用者需要证明的事实 |
| --- | --- |
| `hb` | 障碍函数 $b$ 与指定的 K 类函数 $\alpha$ 满足 [`S.IsCBFWith b α`](../ILeanSafeAutonomyCBF/CBF/Basic.lean)，包括边界正则性。 |
| `hk` | 反馈 $k$ 关于时间和状态联合局部 Lipschitz 连续。 |
| `hs` | 对每个 $t\ge 0$ 和每个安全状态 $y$，实际输入 $k(t,y)$ 都属于允许输入集，且满足 CBF 不等式。 |

此时 `hb.forwardInvariant hk hs` 就给出闭环安全集的前向不变性。调用者可以直接使用这个结论，无须重复正则边界判据的证明。若只需要这一分支，可以单独导入 `ILeanSafeAutonomyCBF.CBF.ForwardInvariance`。

对于多个安全集，若 `hA` 和 `hB` 分别证明 `IsForwardInvariant F A` 与 `IsForwardInvariant F B`，则 `hA.inter hB` 给出 `IsForwardInvariant F (A ∩ B)`。对一族集合，若 `h : ∀ i, IsForwardInvariant F (C i)`，可用 `IsForwardInvariant.iInter h`。具体调用见[交集测试](../Tests/Intersection.lean)。若仅在交集上检查所有 CBF 输入条件，[反例](../Tests/Counterexamples/Intersection.lean)表明交集仍可能失去前向不变性。

<a id="violation"></a>

### 从不安全初值判断能否接近安全集

先对给定轨迹 $x$ 检查 $b\circ x$ 的导数和式 (2.9)，尤其要覆盖集外时刻。若轨迹最终留在紧集 $K$ 内，可从[总入口](../Tests/PublicAPI.lean#L60)组合两条定理。下面的 $d$ 是沿解导数。

```lean
import ILeanSafeAutonomyCBF
open SafeAutonomyCBF
open Filter Topology

example {E : Type*} [MetricSpace E] {b : E → ℝ} {x : ℝ → E} {d : ℝ → ℝ}
    {a c : ℝ} {K : Set E} (hc : 0 < c)
    (hd : ∀ s ≥ a, HasDerivWithinAt (b ∘ x) (d s) (Set.Ici a) s)
    (hr : ∀ s ≥ a, 0 ≤ d s + c * b (x s))
    (hK : IsCompact K) (hx : ∀ᶠ t in atTop, x t ∈ K) (hb : ContinuousOn b K) :
    (K ∩ safeSet b).Nonempty ∧ Tendsto (fun t ↦ Metric.infDist (x t) (safeSet b)) atTop (𝓝 0) :=
  tendsto_infDist_of_compact (tendsto_barrierViolation hc hd hr) hK hx hb
```

若已知误差界，令 `hv := tendsto_barrierViolation hc hd hr`，改用 `tendsto_infDist_of_errorBound hv hω hzero hbound`。其中 `hω` 和 `hzero` 分别证明比较函数在零点连续、零点取零，`hbound` 证明从某时刻起，距离不超过违反量经该函数变换后的值。此时须另查安全集非空，Mathlib 的 `Metric.infDist` 对空集取零。

[一维调用](../Tests/Counterexamples/AsymptoticEntry.lean#L65)取恒等比较函数。它也说明距离趋零无法保证在有限时间进入。没有误差界或紧性等附加条件时，先保留[标量结论](TheoremIndex.md#cbf-008)，见[二维分离例](Assumptions.md#violation-far)。

<a id="state-domain"></a>

### 从安全集得到状态域约束

设 `F := S.closedLoop k`，`C := safeSet b`。由定理 2.1 得到 `hC` 后，若已知 `C ⊆ X`，使用第一种写法。若手里有同一闭环对 `X` 的不变性证明，使用第二种写法，初值须同时属于两个集合。

```lean
import ILeanSafeAutonomyCBF

open Set SafeAutonomyCBF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : ℝ × E → E} {C X : Set E} {x : ℝ → E}

example (hC : IsForwardInvariant F C) (hCX : C ⊆ X)
    (hx : IsSolution F x) (h0 : x 0 ∈ C) : ∀ t ≥ 0, x t ∈ X :=
  hC.mem_of_subset hCX hx h0

example (hC : IsForwardInvariant F C) (hX : IsForwardInvariant F X)
    (hx : IsSolution F x) (h0 : x 0 ∈ C ∩ X) : ∀ t ≥ 0, x t ∈ C ∩ X :=
  (hC.inter hX) x hx h0
```

[有界域示例](../Tests/StateDomain.lean#L44)用实际的 CBF 和 CLF 证明两种条件。[反例二十二和二十三](Assumptions.md#case-22)分别说明缺少集合关系和放宽初值范围的后果。若只有一条有限时域的可行轨迹，可直接使用 [`hCX (h.safe t ht)`](../Tests/StateDomain.lean#L28)。

<a id="nagumo"></a>

### 判断自治系统的边界条件是否等价于安全性

已有从任意初值出发的全程解时，可将 `hc` 限制到零水平点，调用 [INV-016](TheoremIndex.md#inv-016)。以下例子与[回归测试](../Tests/Nagumo.lean#L12)使用同一条声明。

```lean
import ILeanSafeAutonomyCBF

open SafeAutonomyCBF

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {b : E → ℝ} (hf : LocallyLipschitz f) (hb : ContDiff ℝ 1 b)
    (hreg : ∀ z, b z = 0 → ∃ v, 0 < fderiv ℝ b z v)
    (hc : IsForwardComplete (fun p ↦ f p.2)) :
    IsForwardInvariant (fun p ↦ f p.2) (safeSet b) ↔
      ∀ z, b z = 0 → 0 ≤ fderiv ℝ b z (f z) :=
  forwardInvariant_iff_boundary_autonomous hf hb hreg (fun z _ ↦ hc z)
```

用等价式的 `.mpr` 从边界条件证明不变性，用 `.mp` 从不变性推回边界条件。若只需充分性，可直接调用 [INV-004](TheoremIndex.md#inv-004)，省去解存在的前提。对时变向量场，请先核对[起始时刻与可解性](Assumptions.md#nagumo)。

<a id="attainment"></a>

### 从 CBF 或 CLF 证书取得一个实际输入

在使用定义 2.3、2.4 时，先区分给定输入和待选输入。已有 $u$ 时直接检查 `safeInputs` 或 `clfInputs`。若只给了函数证书且允许输入集紧，可用 [CBF-011](TheoremIndex.md#cbf-011) 或 [CLF-005](TheoremIndex.md#clf-005)。这两条定理也适用于非盒形的紧输入集。

```lean
import ILeanSafeAutonomyCBF
open SafeAutonomyCBF

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {S : ControlAffineSystem E U}
  {b V : E → ℝ} {α : ℝ → ℝ} {c₁ c₂ c₃ : ℝ}

example (hb : S.IsCBFWith b α) (hc : IsCompact S.inputs)
    {x : E} (hx : x ∈ safeSet b) : (S.safeInputs b α x).Nonempty := by
  obtain ⟨u, hu, _⟩ := hb.exists_isMaxOn hc hx
  exact ⟨u, hu⟩

example (hV : S.IsCLFWith V c₁ c₂ c₃) (hc : IsCompact S.inputs)
    (x : E) : (S.clfInputs V c₃ x).Nonempty := by
  obtain ⟨u, hu, _⟩ := hV.exists_isMinOn hc x
  exact ⟨u, hu⟩
```

若还要比较最优行值，可将 `_` 改为 `hm`，分别用 `isMaxOn_iff.mp hm v hv` 或 `isMinOn_iff.mp hm v hv` 与任意允许输入 `hv : v ∈ S.inputs` 比较。注意这里优化的是单行，式 (2.21) 的代价最小化另见[逐点优化](#pointwise)。

`S.closed_inputs` 仅提供闭性，无法直接传给 `hc`。若已知 `hc : IsCompact P.box.inputs`，可用 `rw [← P.inputs_eq] at hc` 取得系统输入集的紧性。参见[紧盒对照](../Tests/Attainment.lean)和[闭非紧反例](Assumptions.md#attainment)。若要求同一个输入同时满足两行，还需证明[联合可行性](#joint)。

<a id="joint"></a>

### 在固定时刻查找共同输入

本小节使用 `v0.2.0` 新增的[联合可行性接口](TheoremIndex.md#con-001)。

若 $D$ 是允许输入集，$C_i$ 是各条约束允许的输入集，给出一个 $u$ 及其满足全部约束的证明即可建立联合可行性。反过来可以提取同一个输入，供后续证明使用。

```lean
import ILeanSafeAutonomyCBF

open SafeAutonomyCBF

variable {U : Type*} {ι : Sort*} {D : Set U} {C : ι → Set U}

example {u : U} (hu : u ∈ D) (hall : ∀ i, u ∈ C i) :
    IsJointlyFeasible D C :=
  isJointlyFeasible_iff.mpr ⟨u, hu, hall⟩

example (h : IsJointlyFeasible D C) : ∃ u ∈ D, ∀ i, u ∈ C i := by
  obtain ⟨u, hu, hall⟩ := isJointlyFeasible_iff.mp h
  exact ⟨u, hu, hall⟩
```

需要分别可行时，使用 `h.individually`。若输入条件以 `AffineConstraint` 给出，使用 [CON-004](TheoremIndex.md#con-004) 将目标展开为对同一 $u$ 的一族标量不等式。[调用测试](../Tests/JointFeasibility.lean)验证了此用法。[冲突反例](Assumptions.md#joint)说明不能把每行单独找到的输入直接当作共同输入。

<a id="ocp"></a>

### 从式 (2.20) 的可行轨迹恢复原问题的可行轨迹

以下示例使用 `v0.2.0` 新增的[最优控制模块](../ILeanSafeAutonomyCBF/OptimalControl/Feasibility.lean)。标量输入盒用 `InputBox.scalar` 构造，有限维向量输入可用 `InputBox.euclidean`。

```lean
import ILeanSafeAutonomyCBF

open SafeAutonomyCBF

variable {P : OCP ℝ ℝ Unit} {D : P.CBFData} {x u δ : ℝ → ℝ}

example (h : D.Feasible x u δ) (h₀ : 0 ≤ P.b P.initial)
    (hα : ∀ r : ℝ, r < 0 → D.α r ≤ 0) : P.Feasible x u :=
  h.toOCP h₀ hα

example (h : P.Feasible x u)
    (hb : ∀ t ∈ Set.Icc 0 P.T, 0 ≤ P.sys.cbfValue P.b D.α (x t) (u t)) :
    ∃ δ, D.Feasible x u δ :=
  OCP.CBFData.exists_slack_iff.mpr ⟨h.toAdmissible, hb⟩
```

第一段证明保留同一状态和输入。若手中只有 `h : D.IsFeasible`，则 `h.toOCP h₀ hα` 给出 `P.IsFeasible`。第二段从一条已知的安全轨迹出发，还需要这条轨迹的实际控制满足全程 CBF 不等式。`exists_slack_iff` 构造一个满足要求的松弛函数。

若目标是证明最优性，还要验证 `CostIntegrable` 并与所有可积的可行候选比较。参见[非零目标的完整证明](../Tests/OptimalControl.lean)、[逐时提取共同输入](TheoremIndex.md#ocp-005)和[反例六至九](Assumptions.md#case-6)。

<a id="piecewise"></a>

### 处理有限分段轨迹和切换点

对 $N+1$ 个闭段的执行，先给出 `P.PiecewiseAdmissible τ N x u` 的首末时刻、初值、内部衔接、逐段方程与输入界。再按段证明 CBF 行与松弛 CLF 行，即得到下例中的 `h`。若只需要分段安全，第一种调用就足够。若需要整段经典解，第二种调用还要验证各内部切换点的左右速度一致。

```lean
import ILeanSafeAutonomyCBF

open SafeAutonomyCBF SafeAutonomyCBF.SampledData

variable {E U ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {P : OCP E U ι} {D : P.CBFData}
  {τ : Schedule} {N : ℕ} {x : ℕ → ℝ → E} {u : ℕ → ℝ → U} {δ : ℕ → ℝ → ℝ}

example (h : D.PiecewiseFeasible τ N x u δ) (h₀ : 0 ≤ P.b P.initial)
    (hα : ∀ r : ℝ, r < 0 → D.α r ≤ 0) :
    P.PiecewiseFeasible τ N x u :=
  h.toOCP h₀ hα

example (h : D.PiecewiseFeasible τ N x u δ) (hm : P.MatchingVelocities τ N x u) :
    D.Feasible (τ.prefixStitch N x) (τ.prefixStitch N u) (τ.prefixStitch N δ) :=
  h.toClassical hm
```

对 `a := h.toPiecewiseAdmissible`，使用 `a.continuousOn` 取得状态连续性，用 `a.admissible_iff` 检查能否转换为经典执行。两种代价分别调用 `a.cost_eq_sum` 与 `a.cbfCost_eq_sum`，都需要各自的逐段可积证据。见[可运行示例](../Tests/PiecewiseCost.lean#L101)、[速度匹配正例](../Tests/Piecewise.lean#L102)和[折点反例](Assumptions.md#piecewise)。

<a id="pointwise"></a>

### 在当前状态处判断式 (2.21) 是否有唯一解

`D.pointwise x` 复用有限时域问题的输入盒、控制代价、权重和 CBF、CLF 数据。单独导入 `ILeanSafeAutonomyCBF.Synthesis.CBFQP` 也可以调用下列结果。

```lean
import ILeanSafeAutonomyCBF

open SafeAutonomyCBF

variable {P : OCP ℝ ℝ Unit} (D : P.CBFData) (x : ℝ)

example (hu : (P.sys.safeInputs P.b D.α x).Nonempty) :
    (D.pointwise x).IsFeasible :=
  (D.pointwise_isFeasible_iff x).mpr hu

example {z : ℝ × ℝ} (h : (D.pointwise x).IsOptimal z) (hp : 0 < P.weight) :
    z.2 = max 0 (P.sys.clfValue D.V D.ε x z.1) :=
  h.slack hp

example (hbox : IsCompact P.box.inputs) (hb : P.sys.IsCBFWith P.b D.α)
    (hx : x ∈ safeSet P.b) (hp : 0 < P.weight)
    (hsq : ∀ u : ℝ, P.running ‖u‖ = ‖u‖ ^ 2) :
    (D.pointwise x).HasUniqueOptimum :=
  D.pointwise_hasUniqueOptimum x hbox (D.pointwise_isFeasible_of_cbf x hbox hb hx) hp hsq
```

第一例用一个满足输入界和 CBF 行的输入证明逐点可行。第二例从最优决策提取松弛量。第三例先通过 [QP-008](TheoremIndex.md#qp-008) 和 [CBF-011](TheoremIndex.md#cbf-011) 把定义 2.3 中的上确界条件转成逐点可行性，再结合平方控制代价和正权重证明唯一性。标量输入盒可用 `InputBox.isCompact_scalar`，有限维欧氏盒可用 `InputBox.isCompact_euclidean`。

若只知道控制代价连续，使用 [`pointwise_hasOptimum`](TheoremIndex.md#qp-009) 证明存在性。若已知式 (2.20) 的可行轨迹 `h`，用 `h.pointwise_feasible ht` 取得区间内时刻 `ht` 对应的可行点。验证最优性仍须比较代价，见[单积分器的推导](../Tests/Pointwise.lean)与[三种反例](../Tests/Counterexamples/Pointwise.lean)。

<a id="feedback"></a>

### 检验可行反馈的安全性与常目标跟踪

可单独导入 `ILeanSafeAutonomyCBF.Synthesis.FeedbackTracking`。下面通过总入口调用。`k` 给出实际输入，`δ` 给出松弛量。第一例从逐点最优反馈提取可行性，第二例只需要可行反馈。两例都要求控制律 `k` 关于时间和状态局部 Lipschitz。

**怎样检查 `hk`**　先用 `h.feasible` 从最优性得到可行性，再独立核实 `LocallyLipschitz k`。有这份证明时，可像[反例十五中的安全性证明](../Tests/Counterexamples/OptimalRelaxation.lean#L249)那样使用 FB-002。若求解器在不同状态返回不同的约束组合，应检查切换点两侧的极限。仅凭 QP-010 得不到 `hk`。即使两侧极限相同，也需另证局部 Lipschitz 界。

[反例三十](../Tests/Counterexamples/JumpingFeedback.lean#L255)在安全内点给出不同的左右极限，排除了 `hk`。此时可进一步检查实际闭环向量场。本例中输入跳变经动力学抵消，故可[直接验证安全性](../Tests/Counterexamples/JumpingFeedback.lean#L271)。

```lean
import ILeanSafeAutonomyCBF
open SafeAutonomyCBF Filter Topology
variable {P : OCP ℝ ℝ Unit} {D : P.CBFData}
  {k δ : ℝ × ℝ → ℝ} {x : ℝ → ℝ}

example (h : D.OptimalFeedback k δ) (hb : P.sys.IsCBFWith P.b D.α)
    (hk : LocallyLipschitz k) :
    IsForwardInvariant (P.sys.closedLoop k) (safeSet P.b) :=
  h.feasible.forwardInvariant hb hk

example (h : D.FeasibleFeedback k δ) (hb : P.sys.IsCBFWith P.b D.α)
    (hk : LocallyLipschitz k) (hx : IsSolution (P.sys.closedLoop k) x)
    (h₀ : x 0 ∈ safeSet P.b) (hδ : Tendsto (fun t ↦ δ (t, x t)) atTop (𝓝 0)) :
    (∀ t ≥ 0, x t ∈ safeSet P.b) ∧ Tendsto x atTop (𝓝 P.target) :=
  h.safe_and_tendsto hb hk hx h₀ hδ
```

第一例得到前向不变性。若还要为每个初值提供一条全局解，需另证 `IsForwardComplete`。第二例给出具体解 `hx`，并检查沿该解的松弛量趋零。有限维时 [OCP-011](TheoremIndex.md#ocp-011) 自动提供正定目标二次型的上下界。

按已知信息选择估计式。

* **只知道松弛有上界**。准备安全集上的二次下界和沿解的松弛上界，调用 [`h.safe_and_limsup`](TheoremIndex.md#fb-006)。需要某个时刻起一直落在稍大的球内时，使用 `(h.relaxedAlong hb hk hx h₀).eventually_error_le`。
* **知道松弛恒为零**。对同一 `RelaxedAlong` 证明调用 [`error_le_exp`](TheoremIndex.md#rclf-007)。[回归测试](../Tests/FeedbackSafety.lean)还演示了如何将定理 2.2 的硬约束转成零松弛情形。
* **只有有限时域的可行轨迹**。设 `g : D.Feasible x u d`，对 `g.relaxedAlong` 使用 [`value_le`](TheoremIndex.md#rclf-003) 或 [`error_le`](TheoremIndex.md#rclf-006)。先给出 `hat : a ≤ t`、`hI : Set.Icc a t ⊆ Set.Icc 0 P.T` 和 `hδ : ∀ s ∈ Set.Icc a t, d s ≤ M`，再调用 `g.relaxedAlong.value_le hat hI hδ`。跟踪误差界还需 $c_1>0$ 与终点的二次下界。允许 $a=t$，[反向区间](Assumptions.md#time-order)不能直接套用这两条估计。有限时域结论不包含无穷远极限。

[非零目标算例](../Tests/RelaxedCLF.lean)演示如何逐项构造这些证明。[反例十五](../Tests/Counterexamples/OptimalRelaxation.lean)展示了存在硬 CLF 控制但逐点最优反馈不收敛的情形。若要检验全程最优性，可参考[同一反例的两组代价比较](Assumptions.md#horizon-cost)。分别构造 `P.Feasible` 和 `P.CostIntegrable`，或 `D.Feasible` 和 `D.CostIntegrable`，再将对照轨迹代入对应的 `IsOptimal`。这组证明位于私有测试模块，可在仓库根目录用 `lake build Tests.Counterexamples.OptimalRelaxation` 复验。

<a id="sampled"></a>

### 证明零阶保持控制器的采样间安全

`SafeAutonomyCBF.SampledData` 命名空间将采样时钟、实际输入和轨迹分开。以下代码验证一个周期为 $h>0$ 的标量系统。已给出每段的解、输入合法性与端点衔接 `hx`，且在段初安全的条件下，保持输入使 $\alpha(r)=r$ 的 CBF 行在整段非负。由此可以推出拼接状态始终安全。

```lean
import ILeanSafeAutonomyCBF
open Set SafeAutonomyCBF SafeAutonomyCBF.SampledData

variable {h : ℝ} (hp : 0 < h) {S : ControlAffineSystem ℝ ℝ}
  {x : ℕ → ℝ → ℝ} {u : ℕ → ℝ} {b : ℝ → ℝ}

example (hx : IsHeldExecution (Schedule.periodic 0 h hp) S u x)
    (hb : ContDiff ℝ 1 b) (h₀ : 0 ≤ b (x 0 0))
    (hr : ∀ n, 0 ≤ b (x n (n * h)) →
      ∀ t ∈ Icc (n * h) ((n + 1 : ℕ) * h), 0 ≤ S.cbfValue b id (x n t) (u n)) :
    ∀ t ≥ 0, 0 ≤ b ((Schedule.periodic 0 h hp).stitch x t) := by
  have hc : (Schedule.periodic 0 h hp).Covers (Ici 0) := by
    simpa [Schedule.periodic] using
      (Schedule.periodic 0 h hp).covers_of_tendsto (Schedule.periodic_tendsto 0 h hp)
  refine hx.safe_of_cbf (α := id) hc hb (fun _ hneg ↦ hneg.le) ?_ ?_
  · simpa [safeSet, Schedule.periodic] using h₀
  · simpa [safeSet, Schedule.periodic] using hr
```

实际使用时按控制器提供的证据选取接口。

1. **从反馈取得命令**。用 `IsSampledFeedback τ k x u` 表示 $u_n=k(t_n,x_n(t_n))$。`hk.hold_eq` 给出该命令在半开段上的实际取值。`hx.solution_hold n` 给出使用保持信号的状态方程。若需要前一段在切换点的左导数，使用 `hx.execution.solution_stitch n`。
2. **取得时间覆盖**。非周期时给出 `hτ : Tendsto τ.tick atTop atTop`，调用 `τ.covers_of_tendsto hτ`。只验证有限个区间时可以调用 [`safe_prefix`](TheoremIndex.md#sd-010)，无需假设运行到无穷远。
3. **选择单段安全证据**。若已知每段向量场对同一集合前向不变，调用 `hx.execution.safe_of_invariant`。若只证明给定解的条件安全性，调用 `hx.execution.safe_of_step`。有独立的行值下降界和足够的初始裕度时，调用 [`hx.safe_of_margin`](TheoremIndex.md#sd-020)。
4. **核对适用范围**。必须先证明每段解满足所给系统、输入与衔接条件。时间覆盖、CBF 证书和逐点优化均不会自动提供这些解。见[区间与延拓](../Tests/Interval.lean)、[含导数跳变的正例](../Tests/SampledData.lean)和[单积分器精确周期界](#sampled-integrator)。

<a id="sampled-integrator"></a>

#### 如何调用单积分器的精确周期界

在仓库根目录运行 `lake build Examples.SampledIntegrator`，或运行包含全部示例的 `lake test`。在新的 Lean 文件中显式导入该示例即可使用。仅导入主库总入口不会加载这个模型。

```lean
import Examples.SampledIntegrator

open Examples.SampledIntegrator

example : SafePeriod 1 zero_lt_one :=
  (safe_period_iff zero_lt_one).mpr le_rfl

example : (∀ t ≥ 0, (grid 2 zero_lt_two).stitch (piece 2 0) t = 0) ∧
    ¬ SafePeriod 2 zero_lt_two :=
  ⟨zero_stays_zero (held zero_lt_two 0) (sampled zero_lt_two 0) (initial 2 0),
    mt (safe_period_iff zero_lt_two).mp one_lt_two.not_ge⟩
```

上面两条调用分别验证周期为 $1$ 时的统一安全性，以及周期为 $2$ 时零初值仍安全但统一保证已经失效。模型是 $\dot x=u$、$U=\mathbb R$、安全集 $[0,\infty)$，每隔固定时间 $T>0$ 采样一次，保持 $u_n=-x(nT)$。

| 想验证的结论 | 使用的声明 |
| --- | --- |
| 指定初值确有一条满足采样反馈的保持执行 | [`held`](../Examples/SampledIntegrator.lean#L64)、[`sampled`](../Examples/SampledIntegrator.lean#L74) 和 [`initial`](../Examples/SampledIntegrator.lean#L56) |
| 给定一条执行，初值 $z_0\ge0$ | [`safe_iff`](../Examples/SampledIntegrator.lean#L171) 给出全程安全等价于 $z_0=0$ 或 $T\le1$ |
| 同一周期能否保证所有非负初值安全 | [`safe_period_iff`](../Examples/SampledIntegrator.lean#L180) 给出 $T\le1$，严格正性已由参数提供 |

改变输入限幅、增益或采样方式后需要重新推导。详见[分段公式与边界情形](Assumptions.md#sampled-integrator)和[两秒保持反例](../Tests/Counterexamples/SampledData.lean#L123)。

<a id="relative-degree"></a>

### 从定义 3.1 推导沿轨迹的输出导数

第 3 章的接口自 [`v0.3.0`](#public-dependency) 起提供。构建主库后，将下例保存为 Lean 文件并用 `lake env lean` 检查。

用 [`S.iteratedLieF b i`](../ILeanSafeAutonomyCBF/Dynamics/RelativeDegree.lean) 表示 $L_f^i b$。证明 `hb : S.HasRelativeDegreeOn b D 2` 时，需给出非空状态集 $D$，并逐点验证 $b$ 和 $L_f b$ 可微、$L_g b=0$ 且 $L_g L_f b\ne 0$。这里的非零指输入空间上的线性映射非零，允许输入集内能否改变该项的值还要另查。

给定闭环解 `hx`，用 `hD` 证明整个时间段上的状态都在 $D$ 中，用 `hT` 保证沿时间集求导的唯一性。下面同时得到一阶和二阶导数，实际反馈值首次显式出现在第二个等式中。

```lean
import ILeanSafeAutonomyCBF
open Set SafeAutonomyCBF

example {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {S : ControlAffineSystem E U} {b : E → ℝ} {D : Set E}
    {k : ℝ × E → U} {x : ℝ → E} {T : Set ℝ} {t : ℝ}
    (hb : S.HasRelativeDegreeOn b D 2) (hx : IsSolutionOn (S.closedLoop k) x T)
    (hD : MapsTo x T D) (hT : UniqueDiffOn ℝ T) (ht : t ∈ T) :
    iteratedDerivWithin 1 (b ∘ x) T t = S.lieF b (x t) ∧
    iteratedDerivWithin 2 (b ∘ x) T t =
      S.lieF (S.lieF b) (x t) + S.lieG (S.lieF b) (x t) (k (t, x t)) :=
  ⟨hb.iteratedDerivWithin_eq hx hD hT (show 1 < 2 by decide) ht,
   hb.iteratedDerivWithin_leading hx hD hT ht⟩
```

若只有 `x t ∈ D`，可调用 `hb.hasDerivWithinAt_leading hx ht` 并补上该点的成员证明，得到 $L_f b$ 沿解的一阶导数。将它认作 $b\circ x$ 的二阶导数还需要额外依据。[反例三十二](Assumptions.md#isolated-degree)中，这两个值分别为 $4$ 和 $8$。

<a id="continuation"></a>

### 从指定初值取得全局安全解，或保留一段已有解

设 `hinv` 是[定理 3.1–3.3 的适用版本](Chapter3Coverage.md#continuation)或其他途径给出的时变交集不变性。先确定你要保留哪些数据。

- **指定初值 `z`。** 若已有 `hex : HasSolutionFrom F a z` 和 `hz : z ∈ C a`，直接写 `hinv.exists_safe_solution hex hz`。下面的第一个例子用完整闭环场的统一全局 Lipschitz 界和时间连续性构造 `hex`。
- **指定整段 `x`。** 第二个例子从终点 `(d, x d)` 继续求解。`EqOn x y (Icc a d)` 确保每个旧值都保留。若只关心能否延拓，直接用 `hx.exists_extension_iff had`，无需安全性假设。

```lean
import ILeanSafeAutonomyCBF

open Set SafeAutonomyCBF
open scoped NNReal

example {F : ℝ × (ℝ × ℝ) → ℝ × ℝ} {C : ℝ → Set (ℝ × ℝ)}
    {a : ℝ} {z : ℝ × ℝ} {K : ℝ≥0}
    (hinv : IsTimeVaryingInvariantFrom F C a) (hz : z ∈ C a)
    (hl : ∀ t ≥ a, LipschitzWith K (fun y ↦ F (t, y)))
    (ht : ∀ y, ContinuousOn (fun t ↦ F (t, y)) (Ici a)) :
    ∃ x, IsSolutionFrom F x a ∧ x a = z ∧ ∀ t ≥ a, x t ∈ C t :=
  hinv.exists_safe_solution (isForwardCompleteFrom_of_lipschitz hl ht z) hz

example {F : ℝ × ℝ → ℝ} {C : ℝ → Set ℝ} {a d : ℝ} {x : ℝ → ℝ}
    (hinv : IsTimeVaryingInvariantFrom F C a) (had : a ≤ d)
    (hx : IsSolutionOn F x (Icc a d)) (ha : x a ∈ C a)
    (hr : HasSolutionFrom F d (x d)) :
    ∃ y, IsSolutionFrom F y a ∧ EqOn x y (Icc a d) ∧ ∀ t ≥ a, y t ∈ C t :=
  hinv.exists_safe_extension had hx ha hr
```

只需验证给定有限段时，可直接调用 `IsHOBFWith.mem_on`、`HasHOCBFChain.mem_on` 或 `IntegralExtension.IsIHOCBFWith.stays_on`。参阅[三条定理的有限段测试](../Tests/Continuation.lean#L51)、[第三分量有限逃逸](Assumptions.md#finite-escape-49)和[前向完备对照](../Examples/CompleteChain.lean#L33)。可在项目根目录运行 `lake build Tests.Continuation Tests.Counterexamples.HOCBFEscape` 复验。

<a id="hobf"></a>

### 从定义 3.2 证明时变集合交的前向不变性

给定向量场 $F$ 和时变输出 $b$，用 [`IsHOBFWith F b α m a`](../ILeanSafeAutonomyCBF/HOCBF/HOBF.lean) 记录从时刻 $a$ 开始、阶数为 $m$ 的 HOBF 条件。若手中只有 `h : IsHOBF F b m a`，可用 `obtain ⟨α, hb⟩ := h` 取出增益。此后递推、集合交和初值检查须使用**同一组增益**。

Lean 中的 `hobfPsi F b α i (t, z)` 表示 $\psi_i(z,t)$，`α i` 对应书中的 $\alpha_{i+1}$。初值属于 `hobfIntersection F b α m a`，即 $\psi_0,\ldots,\psi_{m-1}$ 在初始时刻都非负。二阶时，除了 $b\ge 0$，还要检查 $\psi_1\ge 0$。

定理 3.1 的调用方式取决于能额外证明哪些条件。式 (3.5) 只给出交集内的 $\psi_m\ge 0$，单用这一条存在[反例](Assumptions.md#hobf)。

| 手中已有的证据 | 适用的接口 |
| --- | --- |
| 从交集内出发的每条解沿整个半轴都满足 $\psi_m\ge 0$，且对每个 $i<m$ 和 $r<0$ 有 `α i r ≤ 0` | `hb.forwardInvariant_of_along`。若只掌握一段解，使用 `hb.mem_on`，仅需核对该段实际遇到的负值。 |
| 对每个 $i<m-1$ 和 $r<0$ 有 `α i r ≤ 0`，且交集内 $\psi_{m-1}=0$ 时 $\psi_m>0$ | [严格充分条件](TheoremIndex.md#hobf-014)。只在最后一个受约束的层取零时要求严格正性。 |
| 保留上一行的低层增益条件，允许 $\psi_{m-1}=\psi_m=0$ | 用[切触处的充要判据](TheoremIndex.md#hobf-013)。对从交集内出发的每条解，在交集内的每个此类接触时刻 $t$，证明存在 $u>t$ 使 $\psi_{m-1}$ 沿解在 $[t,u]$ 内保持非负。 |
| 在全部增益对负值非正时，交集内每个两层同时为零的点都有未来时空邻域满足 $\psi_m\ge0$ | 用[邻域充分条件](TheoremIndex.md#hobf-015)，允许取等号并覆盖交集外的邻近状态。 |

下面采用严格充分条件。先用 `ha` 验证所有初始层，再把交集不变性用于给定解 `hx`，最后取第零层得到原始约束。解的存在性需要另证。

```lean
import ILeanSafeAutonomyCBF
open SafeAutonomyCBF

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × E → E} {b : ℝ × E → ℝ} {α : ℕ → ℝ → ℝ}
    {m : ℕ} {a : ℝ} {x : ℝ → E}
    (hb : IsHOBFWith F b α m a)
    (hsign : ∀ i < m - 1, ∀ r < (0 : ℝ), α i r ≤ 0)
    (hstrict : ∀ t ≥ a, ∀ z ∈ hobfIntersection F b α m t,
      hobfPsi F b α (m - 1) (t, z) = 0 → 0 < hobfPsi F b α m (t, z))
    (hx : IsSolutionFrom F x a)
    (ha : ∀ i < m, 0 ≤ hobfPsi F b α i (a, x a)) :
    ∀ t ≥ a, 0 ≤ b (t, x t) := by
  have hmem : x a ∈ hobfIntersection F b α m a := mem_hobfIntersection_iff.mpr ha
  have hinv := hb.forwardInvariant_of_strict hsign hstrict
  intro t ht
  exact hobf_nonneg_of_mem hb.pos (hinv x hx hmem t ht)
```

[两个二阶实例](../Tests/HOBF.lean)使用相同的 $b(t,z)=z-t$ 和恒等增益。对移动区间 $[t,t+1]$，只在上端点有 $\psi_1=0$，此时 $\psi_2=1$，可使用上述证明。对移动半直线 $[t,\infty)$，$\psi_1$ 与 $\psi_2$ 恒为零，仍能由切触判据证明前向不变性。

<a id="strict-initial"></a>

### 从严格初值获得指数下界，并为给定初值选择增益

**已有 HOBF 证书时**，检查 $t\ge a$ 和每个 $i<m$ 的 $\psi_i(t,x(t))>0$。这正是 [`hobfStrictIntersection`](../ILeanSafeAutonomyCBF/HOCBF/Strict.lean) 的成员条件。仅知道初值在非负交集的拓扑内部，未必能推出每层严格为正。满足逐层严格条件后，在给定解段 $[t,u]$ 上，`strict_on` 保持所有这些严格不等式，`exists_exp_lower_on` 为每层给出一个 $L_i>0$，使

$$
\psi_i(s,x(s))\ge e^{-L_i(s-t)}\psi_i(t,x(t)),\qquad t\le s\le u.
$$

**还在选择增益时**，设当前层的值为 $y>0$，沿向量场的全导数为 $d$。选线性增益 $r\mapsto kr$ 时，$k>0$ 且下一层 $d+ky>0$ 的充要条件是 $k>\max(0,-d/y)$。若 $y=0$，所有归零增益都使下一层等于 $d$，增大斜率无法补救负导数。

下面依次提取原始输出 $b=\psi_0$ 的下界，检查单层斜率，并在固定点 $(t,z)$ [逐层选择增益](../ILeanSafeAutonomyCBF/HOCBF/InitialGains.lean)。最后一个调用要求对任意正斜率序列，构造下一初始层所需的各层都在该点可微。

```lean
import ILeanSafeAutonomyCBF
open Set SafeAutonomyCBF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : ℝ × E → E} {b : ℝ × E → ℝ} {m : ℕ} {t : ℝ}

example {α : ℕ → ℝ → ℝ} {a u : ℝ} {x : ℝ → E}
    (hb : IsHOBFWith F b α m a) (hat : a ≤ t)
    (hx : IsSolutionOn F x (Icc t u))
    (ht : x t ∈ hobfStrictIntersection F b α m t) :
    (∀ s ∈ Icc t u, 0 < b (s, x s)) ∧
    ∃ L : ℝ, 0 < L ∧ ∀ s ∈ Icc t u,
      Real.exp (-L * (s - t)) * b (t, x t) ≤ b (s, x s) :=
  ⟨fun s hs ↦ hb.strict_on hat hx ht s hs 0 hb.pos,
    hb.exists_exp_lower_on hat hx ht hb.pos⟩

example {y d k : ℝ} (hy : 0 < y) (hk : max 0 (-d / y) < k) :
    0 < k ∧ 0 < d + k * y :=
  (linearGain_pos_iff hy).mp hk

example {z : E} (hz : 0 < b (t, z))
    (hd : ∀ k : ℕ → ℝ, (∀ j, 0 < k j) → ∀ i, i + 1 < m →
      DifferentiableAt ℝ (hobfPsi F b (fun j r ↦ k j * r) i) (t, z)) :
    ∃ k : ℕ → ℝ, (∀ j, 0 < k j) ∧
      z ∈ hobfStrictIntersection F b (fun j r ↦ k j * r) m t := by
  obtain ⟨k, hk, _, hpos⟩ := exists_strict_initial_gains (F := F) (b := b) (m := m) hz hd
  exact ⟨k, hk, hpos⟩
```

第一个例子不要求增益在负半轴上满足额外的符号条件。它只处理已有解，解的[存在与延拓](#continuation)需另证。最后一个例子得到的增益可以依赖初值和阶数。要用于第一个例子，还需用同一组增益验证完整的 `IsHOBFWith`，包括交集内的最高阶不等式。

[反例 57](Chapter3Coverage.md#ce-57)给出 $\dot x=-1$、$b=x$、$\psi_1=kx-1$。每个 $x>0$ 都可选 $k=2/x$，但任取固定的 $k>0$，初值 $x=1/(2k)$ 都会使 $\psi_1=-1/2$。若已知 $x\ge\varepsilon>0$，则可统一选 $k=2/\varepsilon$，保证初始时 $\psi_1\ge1$。

<a id="hocbf"></a>

### 从定义 3.3 验证高阶控制障碍函数和实际反馈

给定控制仿射系统 `S`、输出 `b`、增益 `α` 和起始时刻 $a$，先检查时变相对阶和递推所需的可微性。[`S.HasTimeRelativeDegreeOn`](../ILeanSafeAutonomyCBF/Dynamics/TimeVaryingRelativeDegree.lean) 用 `S.iteratedTotalF b i` 表示全漂移导数 $D_f^i b$，其中 $D_f=\partial_t+L_f$。若输出不显含时间，`hasTimeRelativeDegreeOn_autonomous_iff` 可直接复用状态投影上的[定义 3.1](#relative-degree)证书。

| 要验证的条件 | 选用的接口 |
| --- | --- |
| $\psi_0=b$，低阶递推不含输入，最后一阶的控制系数与相对阶计算一致 | [`S.HasHOCBFChain b α m a`](../ILeanSafeAutonomyCBF/HOCBF/Basic.lean)。相对阶在 $[a,\infty)\times E$ 上验证。增益 `α i` 对应 $\alpha_{i+1}$。 |
| 按全导数递推检验控制约束 | `S.hocbfValue` 计算最后一级的实际值，`S.hocbfInputs` 同时检查输入范围和非负性。用 `isHOCBFWith_of_inputs` 把交集内逐点存在的可行输入转成 `S.IsHOCBFWith` 证书。 |
| 按式 (3.6) 分别计算纯时间和纯空间导数 | [`S.IsBookHOCBFWith`](../ILeanSafeAutonomyCBF/HOCBF/Book.lean) 要求用 `S.HasBookDerivatives` 验证输出和各被求导增益项的纯空间、纯时间导数存在，另需在 $b=0$ 处验证空间输入系数非零。若各增益对负值非正，沿解所选输入满足 `bookInputs` 且 `bookValue ≤ hocbfValue`，可用 `forwardInvariant_of_le` 将比较结果用于安全性证明。 |

对时变输出，二阶展开可能遗漏 $\partial_t(L_f b)+L_f(\partial_t b)$。可用 [`hocbfValue_two_eq_bookValue_add_mixed`](../ILeanSafeAutonomyCBF/HOCBF/Expansion.lean) 核算这两项，使用前还须验证输入系数相等。[反例](../Tests/Counterexamples/HOCBF.lean)展示了按纯导数展开选择控制的风险。对自治输出，`hocbfValue_autonomous_eq_bookValue` 在可微性和输入系数条件下证明两式一致。已有 `IsBookHOCBFWith` 证书时，可用 `forwardInvariant_autonomous` 将增益符号条件和沿解的输入条件直接转成不变性结论。

**从证书到反馈。** 上确界非负不能保证存在实际可行输入。若输入集紧，可用 `hb.exists_isMaxOn` 取得逐点最大值。即使已有可行输入，还要验证所选反馈 `k`。下面用[定理 3.2 的充分条件](../ILeanSafeAutonomyCBF/HOCBF/ForwardInvariance.lean)证明给定解上的原始约束。假设 `hsel` 在整个状态空间成立，`hsign` 规定各增益在负半轴上的符号，`ha` 检查初始时刻的全部约束层。

```lean
import ILeanSafeAutonomyCBF
open SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

example {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {S : ControlAffineSystem E U} {b : ℝ × E → ℝ} {α : ℕ → ℝ → ℝ}
    {m : ℕ} {a : ℝ} {k : ℝ × E → U} {x : ℝ → E}
    (hb : S.IsHOCBFWith b α m a)
    (hsign : ∀ i < m, ∀ r < (0 : ℝ), α i r ≤ 0)
    (hsel : ∀ t ≥ a, ∀ z, k (t, z) ∈ S.hocbfInputs b α m (t, z))
    (hx : IsSolutionFrom (S.closedLoop k) x a)
    (ha : x a ∈ S.hocbfRegion b α m a) :
    ∀ t ≥ a, 0 ≤ b (t, x t) := by
  have hinv := hb.chain.forwardInvariant_of_feedback hsign hsel
  intro t ht
  exact mem_hocbfRegion_iff.mp (hinv x hx ha t ht) 0 hb.chain.degree.pos
```

若只能证明从交集内出发的每条解沿整个半轴满足输入条件，可改用 `hb.chain.forwardInvariant`。只在交集内检查反馈无法直接提供这一假设。上述接口均要求给出解，解的存在性需另证。

[双积分器正例](../Tests/HOCBFDoubleIntegrator.lean)以 $b=q$ 和正线性增益 $k_1,k_2$ 验证式 (3.8)–(3.9)。此时 $\psi_1=v+k_1q$，两种展开都给出 $u+(k_1+k_2)v+k_1k_2q$。输入无限制时，取 $u=-(k_1+k_2)v-k_1k_2q$ 即可使该式处处为零。`HOCBFDoubleIntegrator.safe` 证明，若初始时刻 $q\ge 0$ 且 $v+k_1q\ge 0$，这两个不等式沿给定闭环解持续成立。

**复用前请先检查初值。** [`inputs_equal`](../Tests/HOCBFDoubleIntegrator.lean#L111)比较同一组斜率的印刷行和递推行。换成另一组斜率后，即使两者给出同一可行输入集，仍须重新核对 $v+k_1q\ge0$。参见[交换斜率的 Lean 测试](../Tests/LinearGainOrder.lean#L32)和[注 3.3 的等价范围](Assumptions.md#ecbf-scope)。

<a id="book-inputs-from"></a>

### 定理 3.2 · 对所有合格初值出发的解检查式 (3.7)

[`S.SatisfiesBookInputsFrom b α m a k`](../ILeanSafeAutonomyCBF/HOCBF/ForwardInvariance.lean#L167) 固定反馈 `k` 和起始时刻 $a$。对每一条从高阶交集出发的已有半轴解，要求实际反馈在所有 $t\ge a$ 都属于式 (3.7) 的输入集，即使该时刻状态已离开交集。这个条件不保证[解存在](#continuation)。

- **只有一条解的验证结果，或只检查了交集中的状态。** 即使两者兼有，也不能据此得到上述全称条件。见[反例 37 的第二条轨迹](../Tests/Counterexamples/HOCBFOriginalScope.lean#L46)。
- **已对所有时刻 $t\ge a$ 和所有状态验证输入。** 可用 `satisfiesBookInputsFrom_of_forall` 得到全称条件。若直接证明了沿解条件，可在下面第一个例子中直接传入 `hsel`，无需覆盖不可达状态。

设 $P_m$ 为印刷值 `bookValue`，$R_m$ 为实际递推值 `hocbfValue`。在印刷版证书和增益负侧保号条件下，第一个例子额外检查沿同一解、同一输入的 $P_m\le R_m$，从而证明交集不变性。第二个例子从已知的越界事实反推两个值的符号差异。

```lean
import ILeanSafeAutonomyCBF

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {S : ControlAffineSystem E U} {b : ℝ × E → ℝ} {α : ℕ → ℝ → ℝ}
  {m : ℕ} {a : ℝ} {k : ℝ × E → U}

example (h : S.IsBookHOCBFWith b α m a)
    (hs : ∀ i < m, ∀ r < (0 : ℝ), α i r ≤ 0)
    (hall : ∀ t ≥ a, ∀ z, k (t, z) ∈ S.bookInputs b α m (t, z))
    (hle : ∀ x, IsSolutionFrom (S.closedLoop k) x a → x a ∈ S.hocbfRegion b α m a →
      ∀ t ≥ a, S.bookValue b α m (t, x t) (k (t, x t)) ≤
        S.hocbfValue b α m (t, x t) (k (t, x t))) :
    IsTimeVaryingInvariantFrom (S.closedLoop k) (S.hocbfRegion b α m) a := by
  have hsel : S.SatisfiesBookInputsFrom b α m a k := satisfiesBookInputsFrom_of_forall hall
  exact h.forwardInvariant_of_le hs hsel hle

example {x : ℝ → E} {d : ℝ} (h : S.IsBookHOCBFWith b α m a)
    (hs : ∀ i < m, ∀ r < (0 : ℝ), α i r ≤ 0)
    (hsel : S.SatisfiesBookInputsFrom b α m a k)
    (hx : IsSolutionFrom (S.closedLoop k) x a) (ha : x a ∈ S.hocbfRegion b α m a)
    (hd : a ≤ d) (hout : x d ∉ S.hocbfRegion b α m d) :
    ∃ s ∈ Icc a d, S.hocbfPsi b α (m - 1) (s, x s) < 0 ∧
      0 ≤ S.bookValue b α m (s, x s) (k (s, x s)) ∧
      S.hocbfValue b α m (s, x s) (k (s, x s)) < 0 :=
  h.exists_mismatch_of_exit hs hsel hx ha hd hout
```

第二个例子返回同一条解上的某个 $s\in[a,d]$，此时最后一个受约束层为负，且 $R_m<0\le P_m$。这里的 $d$ 可以是任意已观察到越界的时刻，结论不指定首次越界时刻。参阅[反例 50](Assumptions.md#all-solutions-50)和[定理 3.2 的量词核对](Chapter3Coverage.md#book-inputs-from)。

<a id="acc"></a>

### 自适应巡航控制的有界输入与沿解安全

下面的代码仅导入主库，独立项目可按[公开依赖配置](#public-dependency)使用 `v0.3.0`。仓库中的 ACC 专用模型和算例由 `Checks` 构建，可在仓库根目录运行 `lake test` 验证，主库总入口不导出这些算例。

| 验证步骤 | 在仓库中复核 |
| --- | --- |
| 建立系统与两组控制约束 | [车辆模型](../Examples/AdaptiveCruiseControl.lean)采用状态顺序 $(v,z)$。先用 $b=z-\delta$、$w=v_p-v$ 计算 $\psi_1$，再把二阶控制条件写为 $B(x)-u\ge0$。 |
| 核对高阶初值及当前可行性 | [区间判据](../Examples/ACCFeasibility.lean)和[原书参数测试](../Tests/ACC.lean)分开验证 $b,\psi_1\ge0$ 与控制输入是否存在。[反例三十九、四十](Assumptions.md#acc-linear-exit)说明前者不能推出后者。 |
| 证明给定轨迹的连续时间安全性 | [沿解定理](../Examples/ACCSafety.lean)中的 `linear_safe` 和 `quadratic_safe` 分别处理两种增益。[显式轨迹](../Tests/ACCTrajectory.lean)用 $u=(v_p-v)/2$ 检验从原书初值出发时的实际输入。 |
| 区分安全、速度跟踪与最优性 | [跟踪误差和加速度代价](../Examples/ACCTracking.lean)分别处理 $V=(v-v_d)^2$ 与 $J=\int_a^d u^2\,dt$。在恒速前车模型中，若要求无限时域安全，则[极限车速不能超过前车速度](Assumptions.md#acc-tracking)。安全本身不保证最小化代价。 |

**在其他模型中复用。** 第一个例子把实际控制约束 `score` 化为加速度上界，得到与上下限联合可行的充要条件。第二个例子取 $y=\psi_1$，将二次增益的比较引理使用两次。先由末级不等式证明 $y\ge0$，再利用 $b'+pb^2=y$ 证明 $b\ge0$。在 ACC 中 $p=0.02$，比较引理本身对任意实常数 $p$ 成立。

```lean
import ILeanSafeAutonomyCBF
open Set SafeAutonomyCBF

example {lo hi cap : ℝ} {score : ℝ → ℝ} (he : ∀ u, score u = cap - u) :
    (∃ u ∈ Icc lo hi, 0 ≤ score u) ↔ lo ≤ hi ∧ lo ≤ cap := by
  change {u ∈ Icc lo hi | 0 ≤ score u}.Nonempty ↔ _
  rw [inputs_sub_nonneg_Icc he, nonempty_Icc, le_min_iff]

example {a d p : ℝ} {b y db dy : ℝ → ℝ}
    (hb : ∀ t ∈ Icc a d, HasDerivWithinAt b (db t) (Icc a d) t)
    (hy : ∀ t ∈ Icc a d, HasDerivWithinAt y (dy t) (Icc a d) t)
    (hb₀ : 0 ≤ b a) (hy₀ : 0 ≤ y a)
    (hlink : ∀ t ∈ Icc a d, db t + p * (b t) ^ 2 = y t)
    (htop : ∀ t ∈ Icc a d, 0 ≤ dy t + p * (y t) ^ 2) :
    ∀ t ∈ Icc a d, 0 ≤ b t ∧ 0 ≤ y t := by
  have h₁ := nonneg_of_quadratic_deriv hy hy₀ htop
  have h₀ := nonneg_of_quadratic_deriv (p := p) hb hb₀
    (fun t ht ↦ (h₁ t ht).trans_eq (hlink t ht).symm)
  exact fun t ht ↦ ⟨h₀ t ht, h₁ t ht⟩
```

将两步连接起来时，须核对同一个实际输入在整段解上满足控制不等式和输入限制。第一步只在给定状态判断是否存在共同输入，不能保证后续时刻仍可行。已有闭环解、各层沿解可微及低阶输入系数为零的证明时，也可直接使用主库的 [`hocbf_mem_on_quadratic`](../ILeanSafeAutonomyCBF/HOCBF/AlongSolution.lean#L87) 处理任意阶二次递推。原书给出的 $0.1$ 秒采样间隔本身不足以推出采样间安全。

<a id="acc-speed"></a>

### ACC 的正速度域与联合可行性

在 `v0.3.0` 源码仓库根目录执行 `lake --no-cache build +Examples.ACCSpeed`。该示例模块引入 `Examples.ACCSpeedFeasibility`。以下代码可直接在仓库中编译，主库总入口不导出这些车辆专用声明。

```lean
import Examples.ACCSpeed

open Set SafeAutonomyCBF Examples.ACC

-- 同一加速度同时满足输入界、两种车距行和速度行的充要条件。
example (vp lo hi δ p q κ t : ℝ) (z : ℝ × ℝ) :
    {u ∈ (sys vp lo hi).hocbfInputs (output δ) (linear p) 2 (t, z) ∩
         (sys vp lo hi).hocbfInputs (output δ) (quadratic q) 2 (t, z) |
         SpeedRow κ z u}.Nonempty ↔
      max lo (-κ * z.1) ≤ min hi (min (linearBound vp δ p z) (quadraticBound vp δ q z)) :=
  both_speed_feasible_iff vp lo hi δ p q κ t z

-- 已有解的实际输入满足速度行时，任意有限时段都能得到严格正的下界。
example {vp lo hi κ a t : ℝ} {k : ℝ × ℝ × ℝ → ℝ} {x : ℝ → ℝ × ℝ}
    (hκ : 0 < κ) (ht : a ≤ t) (ha : 0 < (x a).1)
    (hx : IsSolutionOn ((sys vp lo hi).closedLoop k) x (Icc a t))
    (hu : ∀ s ∈ Icc a t, SpeedRow κ (x s) (k (s, x s))) :
    0 < Real.exp (-κ * (t - a)) * (x a).1 ∧
    Real.exp (-κ * (t - a)) * (x a).1 ≤ (x t).1 :=
  ⟨mul_pos (Real.exp_pos _) ha, speed_lower hκ hx hu ht (Subset.refl _)⟩
```

若选用一种车距增益，改用 [`linear_speed_feasible_iff`](../Examples/ACCSpeedFeasibility.lean#L39) 或 [`quadratic_speed_feasible_iff`](../Examples/ACCSpeedFeasibility.lean#L49)。只需速度正性时可直接调用 [`positiveSpeed_on`](../Examples/ACCSpeed.lean#L51) 或 [`positiveSpeed_from`](../Examples/ACCSpeed.lean#L61)。车距安全仍需要相应高阶初值和沿解输入证明。参见[同一反馈的两项保证](../Tests/ACCSpeed.lean#L59)与[停车前的输入对照](../Tests/ACCSpeed.lean#L81)。

<a id="channel-family"></a>

### 定义 3.4 · 从方向族证书读取区域与阶数

`S.HasRelativeDegreeSetOn b D dirs r` 表示给定的每个方向都有对应的阶。调用前先看手里有哪些见证。

| 可用证据 | 可取得的结论 |
| --- | --- |
| `IsEmpty ι` | [RD-025](TheoremIndex.md#rd-025) 证明全称条件，即使 $D=\varnothing$。没有可选出的方向。 |
| 方向族证书 `h` 和 `Nonempty ι` | [RD-026](TheoremIndex.md#rd-026) 的 `h.region_nonempty` 给出 `D.Nonempty`。 |
| `h` 和一个指标 `j` | `(h j).pos` 给出 `0 < r j`。知道 `hm : m ∈ Set.range r` 时可直接用 [RD-027](TheoremIndex.md#rd-027) 的 `h.order_pos hm`。 |
| `h` 和 `hmax : IsGreatest (Set.range r) m` | `hmax.1` 提供某个指标及该阶数的等式。仅有 `∀ j, r j ≤ m` 无法提取这个指标。 |

下面用公开总入口检查空区域、最大元以及定义 3.5 的直达通道。第二个例子无需预设 `Nonempty ι`。

```lean
import ILeanSafeAutonomyCBF

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

variable {S : ControlAffineSystem ℝ ℝ} {b : ℝ → ℝ} {D : Set ℝ} {m : ℕ}

example (dirs : Empty → ℝ) (r : Empty → ℕ) :
    S.HasRelativeDegreeSetOn b ∅ dirs r :=
  HasRelativeDegreeSetOn.of_isEmpty

example {ι : Type} {dirs : ι → ℝ} {r : ι → ℕ}
    (h : S.HasRelativeDegreeSetOn b D dirs r) (hmax : IsGreatest (range r) m) :
    Nonempty ι ∧ D.Nonempty ∧ 0 < m := by
  obtain ⟨j, _⟩ := hmax.1
  have : Nonempty ι := ⟨j⟩
  exact ⟨this, h.region_nonempty, h.order_pos hmax.1⟩

example {κ ι : Type} [Fintype κ] [Fintype ι] {dirs : κ ⊕ ι → ℝ} {a : ℝ}
    (h : S.IsIHOCBF ℝ ℝ ℝ b D dirs m a) :
    ∃ j : κ, S.HasChannelDegreeOn b D (dirs (.inl j)) m :=
  h.exists_direct_channel
```

最后一个例子用 [IHOCBF-042](TheoremIndex.md#ihocbf-042) 取得原系统的一个最高阶直达方向。若持有 `IsChannelPreservingIHOCBF`，可用 `h.toIsIHOCBF.exists_direct_channel`。验证给定扩展确实保留指定方向，仍需[逐列核对重构](#direct-channels)。

<a id="channel-family-demo"></a>

#### 独立下游 · 空族、单通道与固定扩展

[标量模型](../integration/Downstream/IntegralDemo/ChannelFamily.lean)中 $\dot x=u$、$b(x)=x$，唯一方向 $1$ 张成输入空间，最小和最大通道阶均为 1。把 $u$ 作为辅助状态 $z$ 并设 $\dot z=\nu$，固定扩展有二阶证书。若方向族只含一个积分指标，便没有能取得原系统最大阶的直达指标。按[下游示例配置](#downstream-examples)构建 `IntegralDemo` 后即可运行下例。

```lean
import IntegralDemo.ChannelFamily

open Set IntegralDemo

example (r : Empty → ℕ) :
    range r = ∅ ∧ ∀ m, ¬ IsLeast (range r) m ∧ ¬ IsGreatest (range r) m :=
  ChannelFamily.empty_orders r

example : plant.HasRelativeDegreeOn id univ 1 :=
  ChannelFamily.full_row

example (dirs : Empty ⊕ Unit → ℝ) (a : ℝ) :
    W.IsIHOCBFWith id gains 2 a ∧ ¬ plant.IsIHOCBF ℝ ℝ ℝ id univ dirs 2 a := by
  obtain ⟨hc, hn, _⟩ := ChannelFamily.extension_only dirs a
  exact ⟨hc, hn⟩
```

<a id="ihocbf"></a>

### 多输入与积分型高阶控制障碍函数

[`v0.3.0`](#public-dependency) 的主库总入口提供定义 3.4、3.5 和定理 3.3 的条件版。需要完整的紧域和全体原解提升见证时，参见[独立下游实例](#integral-demo)。

1. 用 [`HasRelativeDegreeSetOn`](../ILeanSafeAutonomyCBF/Dynamics/ChannelDegree.lean#L45) 指定每个输入方向、阶数及有效区域。分通道阶数需要保留输入顺序。要取得最小与最大阶并由最小阶恢复整行相对阶，可用 [RD-023](TheoremIndex.md#rd-023)，先核对[有限、非空和张成条件](#channel-family)。
2. 在 [`IntegralExtension`](../ILeanSafeAutonomyCBF/HOCBF/Integral.lean#L29) 中指定辅助动力学、重构映射和原输入界。构造完整定义时参考[混合阶次正例](../Tests/IntegralBarrier.lean#L57)。调用安全定理时保留同一增广系统、辅助链和主增益。
3. `W.domain` 检查直达输入及辅助允许集，`W.inputs` 还要检验主约束。定义 3.5 的上确界本身不提供实际选择。紧域下可用 [IHOCBF-008](TheoremIndex.md#ihocbf-008) 取得逐点最大值。
4. 用 `W.jointRegion` 初始化主链及每个辅助通道的上下界链。在已知半轴解上，`h.project` 返回原系统解和全程安全、输入合法两部分结论。

```lean
import ILeanSafeAutonomyCBF

open SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

variable {E U Z N V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {S : ControlAffineSystem E U}
  {W : IntegralExtension S Z N V ι} {b : E → ℝ} {α : ℕ → ℝ → ℝ}
  {m : ℕ} {a : ℝ} {k : ℝ × E × Z → N × V} {y : ℝ → E × Z}

example (h : W.IsIHOCBFWith b α m a)
    (hs : ∀ i < m, ∀ r < (0 : ℝ), α i r ≤ 0) (hb : W.bounds.SignCondition)
    (hy : IsSolutionFrom (W.system.closedLoop k) y a)
    (ha : y a ∈ W.jointRegion b α m a)
    (hu : ∀ t ≥ a, k (t, y t) ∈ W.inputs b α m (t, y t)) :
    ∀ t ≥ a, 0 ≤ b (y t).1 ∧ liftedInput W.R W.J k y (t, (y t).1) ∈ S.inputs :=
  (h.project hs hb hy ha hu).2
```

若需证明给定原反馈对所有安全初值都有效，可用 [IHOCBF-014](TheoremIndex.md#ihocbf-014)，补充每条原解都能与兼容的辅助轨迹配对的证明。[反例四十三](Assumptions.md#case-43)说明单向投影的局限。

**核对原书例 3.3 与例 3.4。** 在仓库中运行 `lake build Tests.Counterexamples.Unicycle`，查看[实际三阶导数](../Tests/Counterexamples/Unicycle.lean#L109)、[控制决策对照](../Tests/Counterexamples/Unicycle.lean#L136)和[独轮车投影](../Examples/UnicycleSafety.lean#L134)。距离函数在圆心不可微，宜使用该例的沿解证明。[完整推导](Assumptions.md#ihocbf)说明适用区域与补充条件。示例和反例由测试目标构建，不经主库总入口导出。

<a id="auxiliary-boundedness"></a>

### 式 (3.17)–(3.18) · 从物理输入界到辅助状态界

设辅助轨迹为 $y(t)=(z(t),w(t))$，物理输入取 $z(t)$。从双侧辅助链得到 `B.CoordinatesBoundedFrom y a`，即每个受约束坐标的绝对值都有自己的时间一致上界。若要同时控制 $w(t)$，目标应写为 `IsStateBoundedFrom y a`，即存在常数 $M$ 使所有 $t\ge a$ 满足 $\lVert y(t)\rVert\le M$。两者都针对给定的轨迹，解的存在性见[解与延拓](#continuation)。

**方法一 · 从各层余量重构状态。** 第一个例子先返回坐标有界性。初值 `ha` 要覆盖上下两侧的全部受约束层，`hu` 要求同一个实际辅助输入满足各行。若另有以下两项证据，还能得到完整辅助状态的界。

- `HasPairedLinearGains` 要求生成中间层的上下界增益为斜率相同的线性函数。斜率可随通道和层数变化。这一条件不限制末级增益。
- `HasLevelReconstruction` 要求同一个重构函数在整个闭层值盒 `B.levelBox c` 上连续，并能从交集内各状态的下侧余量恢复完整状态。层值盒紧，故它的连续像有界。例如，二阶积分器取 $z'=w$、物理盒 $[0,2]$ 和单位增益时，下侧两层为 $r_0=z,\ r_1=z+w$，可用 $(r_0,r_1-r_0)$ 重构 $(z,w)$。

**方法二 · 使用有界次水平集。** 第二个例子取 $V(z,w)=z^2+w^2$，证明 $V\le1$ 时两个坐标的绝对值都不超过 $1$。只需给出初始能量界、沿解的导数以及 $V>1$ 时导数非正的证据，无需构造层值重构函数。

```lean
import ILeanSafeAutonomyCBF

open Set SafeAutonomyCBF

example {B : AuxiliaryBounds (ℝ × ℝ) Unit}
    {A : ControlAffineSystem (ℝ × ℝ) ℝ}
    {k : ℝ × (ℝ × ℝ) → ℝ} {y : ℝ → ℝ × ℝ} {a : ℝ}
    (h : B.HasChains A a) (hs : B.SignCondition)
    (hy : IsSolutionFrom (A.closedLoop k) y a) (ha : y a ∈ B.region A a)
    (hu : ∀ t ≥ a, k (t, y t) ∈ B.inputs A (t, y t)) :
    B.CoordinatesBoundedFrom y a ∧
    (∀ c, B.HasPairedLinearGains c → B.HasLevelReconstruction A c a →
      IsStateBoundedFrom y a) :=
  ⟨h.coordinatesBoundedFrom hs hy ha hu,
   fun _ hc hr ↦ h.stateBoundedFrom_of_reconstruction hc hr hs hy ha hu⟩

noncomputable def energy (z : ℝ × ℝ) : ℝ := z.1 ^ 2 + z.2 ^ 2

example {y : ℝ → ℝ × ℝ} {d : ℝ → ℝ} {a : ℝ}
    (ha : energy (y a) ≤ 1)
    (hd : ∀ t ≥ a, HasDerivWithinAt (energy ∘ y) (d t) (Ici a) t)
    (hs : ∀ t ≥ a, 1 < energy (y t) → d t ≤ 0) :
    IsStateBoundedFrom y a := by
  refine isStateBoundedFrom_of_sublevel ?_ ha hd hs
  refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
  intro z hz
  change z.1 ^ 2 + z.2 ^ 2 ≤ 1 at hz
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff,
    ← sq_le_one_iff_abs_le_one, ← sq_le_one_iff_abs_le_one]
  exact ⟨(le_add_of_nonneg_right (sq_nonneg _)).trans hz,
    (le_add_of_nonneg_left (sq_nonneg _)).trans hz⟩
```

若已在[定理 3.3 的增广系统](#ihocbf)中证明联合初值和实际决策条件，可分别调用 `h.coordinatesBoundedFrom` 与 `h.auxiliaryStateBoundedFrom`。后者还需要配对增益与重构证据，所得界只针对辅助状态。参阅[假设与推导](Assumptions.md#auxiliary-boundedness)、[内部状态无界的反例 51](Assumptions.md#unbounded-51)及[原书覆盖表](Chapter3Coverage.md#auxiliary-boundedness)。

<a id="direct-channels"></a>

### 定义 3.5 · 逐个检查直达通道

当控制律需要使用某个物理输入时，先固定扩展 `W`。[通道保留条件](../ILeanSafeAutonomyCBF/HOCBF/DirectChannels.lean#L33)要求给出提升 `lift j`，证明它能重构物理方向 `d j`，且在实际增广末级行上系数非零。下面取两个直达方向、一个一阶辅助通道。把同一扩展的主链证书传给 [IHOCBF-017](TheoremIndex.md#ihocbf-017) 即可得到各通道的二阶相对阶。

```lean
import ILeanSafeAutonomyCBF

open SafeAutonomyCBF Set

example {S : ControlAffineSystem (ℝ × ℝ) ((ℝ × ℝ) × ℝ)}
    {W : IntegralExtension S ℝ (ℝ × ℝ) ℝ Unit}
    {b : ℝ × ℝ → ℝ} {α : ℕ → ℝ → ℝ} {a : ℝ}
    {d : Bool → (ℝ × ℝ) × ℝ} {lift : Bool → ℝ × ℝ}
    (hc : W.IsIHOCBFWith b α 2 a)
    (hp : W.PreservesDirectChannels b d lift 2) (j : Bool) :
    W.system.HasChannelDegreeOn (b ∘ Prod.fst) univ (lift j, 0) 2 :=
  hp.channelDegree hc j
```

要比较不同扰动下的实际末级值，用 `hp.value_ne`。若只允许在 `W.domain` 中调整直达输入，还须提供允许的非零步长，见 [IHOCBF-020](TheoremIndex.md#ihocbf-020)。即使保留两列，也可能[只能取第二个分量为零](../Tests/DirectChannels.lean#L98)。要获得属于 `W.inputs` 的决策，仍须验证主行非负。仅需通用接口时，对加强版使用 `.toIsIHOCBF`。

在 `v0.3.0` 源码仓库根目录运行 `lake build Tests.DirectChannels Tests.Counterexamples.DirectChannels`，可对照[标准嵌入](../Examples/DirectChannels.lean#L194)、[丢列反例](../Tests/Counterexamples/DirectChannels.lean#L55)与[一维决策空间](../Tests/DirectChannels.lean#L18)。主库总入口导出通道保留判据，示例和反例需单独构建。

<a id="direct-coefficient"></a>

### 式 (3.16) · 检查二阶直达系数

对具有一个实数辅助状态的扩展，指定原状态 `x` 与方向 `n`。下例调用 [IHOCBF-025](TheoremIndex.md#ihocbf-025)，用区间中的非零点 1 将全区间系数相等归结为一次混合导数检验。

```lean
import ILeanSafeAutonomyCBF

open SafeAutonomyCBF

example {S : ControlAffineSystem (ℝ × ℝ) (ℝ × ℝ)}
    (W : IntegralExtension S ℝ ℝ ℝ Unit) {b : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hb : Differentiable ℝ b) (hf : DifferentiableAt ℝ (S.lieF b) x)
    (hs : DifferentiableAt ℝ (W.shortGain b) x) (n : ℝ) :
    (∀ s ∈ Set.Icc (0 : ℝ) 1, W.augmentedDirect b x s n = W.originalDirect b x n) ↔
      W.mixedDirect b x n = 0 :=
  W.augmentedDirect_eq_original_on_iff (D := Set.Icc 0 1) hb hf hs
    ⟨1, ⟨zero_le_one, le_rfl⟩, one_ne_zero⟩ n
```

若只比较一个辅助状态，用 `W.augmentedDirect_eq_original_iff`。对实际末级不等式，还需给出同一扩展的二阶主链和时间条件，调用 `W.value_sub_originalDirectValue`。比较决策受限时，用 [IHOCBF-028](TheoremIndex.md#ihocbf-028) 选取域内基点。真正判断安全约束时仍使用 `W.inputs`。

运行 `lake build Tests.DirectCoefficient Tests.Counterexamples.DirectCoefficient`，对照[短通道恒定时的联合判据](../Tests/DirectCoefficient.lean#L67)与[状态相关时的反向判定](../Tests/Counterexamples/DirectCoefficient.lean#L75)。两者使用相同的积分器模型，后者在该状态上[两个上确界相同](../Tests/Counterexamples/DirectCoefficient.lean#L110)。

<a id="hocbf-qp"></a>

### 第 3.5 节 · 从高阶 QP 的最优解提取控制条件

独立项目可通过[正式标签 `v0.3.0`](#public-dependency)调用以下接口。示例把二阶安全行和带松弛的 CLF 行放入同一个逐点问题。对最优决策取出可行性证明即可提取两条条件。下一段证明单个保持区间上的行非负，所需的下降界和初始裕度由调用方提供。

```lean
import ILeanSafeAutonomyCBF

open SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

example (S : ControlAffineSystem ℝ ℝ) (b : ℝ × ℝ → ℝ)
    (α : ℕ → ℝ → ℝ) (p : ℝ × ℝ) (V : ℝ → ℝ) (c : ℝ) (z : ℝ × ℝ)
    (h : (S.hocbfQP b α 2 p (Empty.elim : Empty → AffineConstraint ℝ)
      (S.relaxedCLFRow V c p.2 0) (fun u ↦ u ^ 2) 1 zero_le_one).IsOptimal z) :
    z.1 ∈ S.hocbfInputs b α 2 p ∧ S.clfValue V c p.2 z.1 ≤ z.2 := by
  obtain ⟨hu, _, hs⟩ := hocbfQP_feasible_iff.mp h.1
  rw [relaxedCLFRow_residual] at hs
  exact ⟨hu, hs⟩

example {a d : ℝ} {r : ℝ → ℝ} (h : SampledData.HasHoldMargin a d r)
    {t : ℝ} (ht : t ∈ Set.Icc a d) : 0 ≤ r t :=
  h.nonneg ht
```

- **组装约束。** 示例的 `Empty.elim` 表示没有额外硬行。需要限制转向、速度或其他输出时，换成同一输入空间上的仿射行族。软行用 `relaxedCLFRow V c x 0`，避免重复加入松弛量。若只需可行性，用 [HQP-006](TheoremIndex.md#hqp-006)。若还要存在唯一最优解，另查 [HQP-021](TheoremIndex.md#hqp-021) 的紧性、凸性及罚权条件。
- **积分型控制。** 在 `W.ihocbfQP` 中输入原状态上的输出函数。用 [HQP-008](TheoremIndex.md#hqp-008) 提取同一对决策满足的主行、双侧辅助行及附加行。重构原输入前须另证当前辅助状态在盒内。可运行 `lake build Tests.HOCBFQP Tests.Robot` 检验[两类接口](../Tests/HOCBFQP.lean)和[机器人控制](../Tests/Robot.lean)。
- **逐段执行。** [普通链](TheoremIndex.md#hsd-007)需要完整初值、覆盖时间域的保持执行、传播条件及逐段裕度。[增广链](TheoremIndex.md#hsd-010)还要给每个辅助上下界分别留出裕度。[可运行示例](../Tests/HeldSafety.lean#L179)展示主、辅链同时成立且切换后重构物理输入合法。用其他硬行处理的速度等约束仍需单独验证。
- **比较目标。** [ACC 的首个最优解](../Examples/ACCHeldQP.lean#L129)以速度误差为软目标。[机器人积分代价](../Examples/RobotCost.lean#L65)计算保持期间的真实能量。将终端位置误差作为软目标时，先检查导数是否能影响决策，见[反例四十五](Assumptions.md#robot-objective)。

<a id="margin-results"></a>

### 第 3.5 节 · 从采样裕度分别取得状态和输入结论

先确定要证明的是拼接状态在时刻 $t$ 的性质，还是第 $n$ 段保持决策的性质。前者需要时间覆盖和逐段比较，后者可以在闭段内直接检查。

| 目标 | 使用的证据 | Lean 调用 |
| --- | --- | --- |
| 拼接状态属于主链交集 | 合法执行、覆盖、主链初值、逐段比较和三项采样估计 | [HSD-007](TheoremIndex.md#hsd-007) 返回 `∀ t ∈ I, τ.stitch x t ∈ S.hocbfRegion b α m t` |
| 拼接增广状态属于联合交集 | 合法增广执行、覆盖、联合初值、主链比较、辅助链证书与符号条件、主行和双侧辅助行各自的裕度 | [HSD-010](TheoremIndex.md#hsd-010) 返回 `∀ t ∈ I, τ.stitch y t ∈ W.jointRegion g α m t` |
| 第 $n$ 段某行非负 | 该行的 `HasHoldMargin` 与闭段成员关系 `ht` | [HSD-002](TheoremIndex.md#hsd-002) 的 `h.nonneg ht` |
| 第 $n$ 段决策属于输入集合 | 合法执行的 `hx.inputs n` 加相应各行非负 | 组装 [`S.hocbfInputs` 的成员证明](../Tests/HeldSafety.lean#L149) 或 [`W.inputs` 的成员证明](../Tests/HeldSafety.lean#L153) |

HSD-007 将下降率非负、初始裕度和下降界分开接收。要保留每行的非负证明，可把这三项估计打包后直接调用 HSD-002。下面只导入主库总入口，证明过程中无需拼接安全结论。

```lean
import ILeanSafeAutonomyCBF

open Set SafeAutonomyCBF SafeAutonomyCBF.SampledData

example {a d L t : ℝ} {row : ℝ → ℝ} (hL : 0 ≤ L)
    (reserve : L * (d - a) ≤ row a)
    (drop : ∀ s ∈ Icc a d, row a - L * (s - a) ≤ row s)
    (ht : t ∈ Icc a d) : 0 ≤ row t := by
  have hm : HasHoldMargin a d row := ⟨L, hL, reserve, drop⟩
  exact hm.nonneg ht
```

HSD-010 已将主行和辅助行裕度分别作为假设。对同一保持决策，在同一个 `ht` 上用 `(hmain n).nonneg ht` 和 `(haux n j side).nonneg ht`。再取 `(hx.inputs n).1` 和 `(hx.inputs n).2`，分别得到直达输入、辅助控制的基本约束。这样得到的 `W.inputs` 仍是增广决策的条件，重构物理输入时另查[正阶与执行投影](#covered-projection)。

<a id="margin-demo"></a>

#### 在独立下游检查同一段的三类证据

[下游模块](../integration/Downstream/IntegralDemo/Margins.lean)沿用 `IntegralDemo.Held` 的标量模型 $\dot x=z,\ \dot z=\nu$。主行为 $\nu+2z+x$，在每段上不减，下降率可取零。辅助行是 $z+\nu$ 和 $1-z-\nu$。首段 $z=t/2,\ \nu=1/2$，上界行 $(1-t)/2$ 在右端点恰好为零。下一段取 $\nu=0$，同一状态下上界行变成 $1/2$。闭段估计覆盖两端，执行信号在切换时取新决策。

按[下游示例配置](#downstream-examples)构建 `IntegralDemo` 后，在该工程中可分别调用以下结果。前两例使用两条安全定理的返回值，后两例分别读取裕度和输入条件。

```lean
import IntegralDemo.Margins

open Set SafeAutonomyCBF IntegralDemo IntegralDemo.Held

example : ∀ t ∈ Ici (clock.tick 0),
    clock.stitch piece t ∈ W.system.hocbfRegion (integralOutput id) gains 2 t :=
  Margins.main_region

example : ∀ t ∈ Ici (clock.tick 0), clock.stitch piece t ∈ W.jointRegion id gains 2 t :=
  Margins.joint_region

example (n : ℕ) (side : Bool) (t : ℝ)
    (ht : t ∈ Icc (clock.tick n) (clock.tick (n + 1))) :
    0 ≤ Margins.auxRow n () side t :=
  (Margins.aux_margin n () side).nonneg ht

example (n : ℕ) (t : ℝ) (ht : t ∈ Icc (clock.tick n) (clock.tick (n + 1))) :
    cmd n ∈ W.inputs id gains 2 (t, piece n t) :=
  Margins.joint_inputs n t ht
```

<a id="scalar-projection"></a>

### 标量区间最优控制与采样对照

若控制代价为 $(u-r)^2$，先把输入盒与全部硬行合并成区间 $[l,h]$。令 $p=\max(l,\min(h,r))$。当投影点满足软行残差不大于零时，取零松弛便能达到代价下界。[OPT-014](TheoremIndex.md#opt-014) 允许零罚权。[OPT-015](TheoremIndex.md#opt-015) 在正罚权下同时给出区间非空判据与唯一完整决策。

```lean
import ILeanSafeAutonomyCBF

open Set SafeAutonomyCBF

example {Q : PointProblem ℝ} {l h r : ℝ}
    (hd : Q.hard = Icc l h) (hle : l ≤ h)
    (he : ∀ u ∈ Q.hard, Q.effort u = (u - r) ^ 2)
    (hs : Q.residual (max l (min h r)) ≤ 0) :
    Q.IsOptimal (max l (min h r), 0) :=
  PointProblem.isOptimal_project_Icc hd hle he hs

example {Q : PointProblem ℝ} {l h r : ℝ}
    (hd : Q.hard = Icc l h) (hle : l ≤ h) (hp : 0 < Q.weight)
    (he : ∀ u ∈ Q.hard, Q.effort u = (u - r) ^ 2)
    (hs : Q.residual (max l (min h r)) ≤ 0) :
    Q.HasUniqueOptimum := by
  have opt := PointProblem.isOptimal_iff_project_Icc hd hp he hs
    (z := (max l (min h r), 0))
  exact ⟨_, opt.mpr ⟨hle, rfl⟩, fun _ hz ↦
    ((PointProblem.isOptimal_iff_project_Icc hd hp he hs).mp hz).2⟩
```

**如何核对采样影响。** 在[反例 54](Assumptions.md#held-comparison-54)中，参考值 $r=0$。令 $a=-160v-6400q$，实际硬输入区间为 $[\max(-1,a),1]$。若 $a>1$，区间为空，直接把控制截到 1 也无法满足硬行。若 $a\le1$，唯一最优决策为 $(\max(0,a),0)$。可依次检查以下声明。

1. [逐点最优性](../Tests/Counterexamples/HeldComparison.lean#L40)复用反例 44 的 QP。对连续解的每个时刻和采样解的每个采样点，分别调用[连续最优性](../Tests/Counterexamples/HeldComparison.lean#L51)和[采样最优性](../Tests/Counterexamples/HeldComparison.lean#L78)。
2. [同一控制律的采样实现](../Tests/Counterexamples/HeldComparison.lean#L75)用 `IsSampledFeedback` 将实际命令与当前采样状态联系起来。即便该控制律连续且有界，段内仍使用旧值。
3. [段内可行性检查](../Tests/Counterexamples/HeldComparison.lean#L84)表明中途重算 QP 可能已经无解。要援引采样间安全定理，还要给出保持轨迹上的约束或独立下降界。

两条区间定理从总入口公开。数值见证保留在测试目录，可在仓库根目录运行 `lake --no-cache build +Tests.Counterexamples.HeldComparison +Tests.ScalarInterval` 复核。

<a id="robot-effort-55"></a>

### 核对机器人保持段内的决策

[反例 55](Assumptions.md#robot-effort-55)是仓库内的数值专例。先在根目录执行 `lake --no-cache build +Tests.Counterexamples.RobotEffort`。以下片段仅用于本地测试，使用 `import all` 访问测试模块中的私有声明。对外引用主库时无需这些文件。

```lean
module
import all Tests.Counterexamples.RobotEffort
import all Tests.Counterexamples.RobotEffortFeasibility

open Set Examples.Robot RobotEffort

example {t : ℝ} (ht : t ∈ Ioc 0 step) :
    (∀ δ, ¬ (program (-2) t).Feasible ((0, -2), δ)) ∧
    (program (-2) t).Feasible ((0, 0), 0) := by
  obtain ⟨_, _, _, _, _, failure, _⟩ := counterexample
  exact ⟨(failure t ht).2.2, replacement (Ioc_subset_Icc_self ht)⟩

example (ν : ℝ) :
    (∀ t ∈ Icc 0 step, (program ν t).Feasible ((0, ν), 0)) ↔
    ν ∈ Icc (-420 / 241 : ℝ) (49490 / 11) := by
  simp only [feasible_zero]
  exact holds_iff ν
```

第一个例子固定原来 $\nu=-2$ 的轨迹，核对同一状态上两种决策的可行性。第二个例子让每个 $\nu$ 产生自己的轨迹，再检验整段。前者只回答能否在当前状态换一个决策，后者才可用来筛选从起点就保持的输入。具体量词见[两种零变化率对照](../Tests/Counterexamples/RobotEffort.lean#L71)。

<a id="robot-symmetry"></a>

### 从决策到整段轨迹，检查目标是否不可达

在本仓库执行 `lake --no-cache build +Tests.RobotSampled`，然后可用以下片段从[增广模型结论](../Examples/RobotSampled.lean#L135)提取目标距离。模块位于 `Examples`，不通过主库总入口导出。

```lean
import Examples.RobotSampled

open Set SafeAutonomyCBF SafeAutonomyCBF.SampledData Examples.Unicycle Examples.Robot

example {τ : Schedule} {u : ℕ → Input} {y : ℕ → ℝ → Aug} {I : Set ℝ}
    {soft : ℕ → AffineConstraint Input} {effort : ℕ → Input → ℝ}
    (hy : IsHeldExecution τ (augmented mass) u y)
    (h₀ : (y 0 (τ.tick 0)).1 = initial)
    (ho : SampleOptima τ integralQP soft effort u y)
    (hs : ClearHolds τ Prod.fst y) (hc : τ.Covers I) :
    ∀ t ∈ I, 30 ≤ terminalDistance (τ.stitch y t).1 := by
  intro t ht
  obtain ⟨_, _, _, hdist, _⟩ := integral_unreachable hy h₀ ho hs hc t ht
  exact hdist
```

- [SampleOptima](../Examples/RobotSampled.lean#L29)检查实际施加的决策、相应的松弛量、软约束对转向的独立性及代价对非零转向的严格惩罚。仅求解器报告可行不够。
- [ClearHolds](../Examples/RobotSampled.lean#L43)要求每个闭段上的真实障碍净距非负。它不证明所有速度和输入限制。若仅需直行结论，可用[采样点避开圆心的版本](../Examples/RobotSampled.lean#L115)。
- 普通模型用 [ordinary_unreachable](../Examples/RobotSampled.lean#L125)，将状态改为 `State`，取 `ordinaryQP`、`sys mass` 和 `ClearHolds τ id`。两种模型的[完整调用](../Tests/RobotSampled.lean#L58)覆盖非负半轴。另见[首段转向对照](Assumptions.md#robot-symmetry)。

<a id="covered-projection"></a>

### 从高阶交集读取输出，核对采样执行覆盖的时间

**提取原始输出。** 若已由 [HSD-007](TheoremIndex.md#hsd-007) 得到拼接状态在集合 $I$ 上属于高阶交集，传入正阶证明 $0<m$ 即可用 [HOCBF-042](TheoremIndex.md#hocbf-042) 取出第零层 $b(t,x(t))\ge0$。若已有交集前向不变性，使用 [HOCBF-043](TheoremIndex.md#hocbf-043) 时还要给出具体解和完整初值。[反例 52](Assumptions.md#zero-order-52) 中，$m=0$ 的交集是全空间。即使按 $m=0$ 计算的末级不等式和采样裕度检验都通过，输出仍可恒为 $-1$。

**投影增广执行。** [HSD-011](TheoremIndex.md#hsd-011) 的 `project_safe` 在主链和辅助链均为正阶时，由联合交集和决策合法性逐点推出输出安全与原输入合法性。要核实给定时刻确实落在某段执行中，向 [HSD-014](TheoremIndex.md#hsd-014) 的 `project_safe_on` 再传入 `τ.Covers I`。第一个例子提取普通高阶交集的输出。第二个例子取二阶主链和一个辅助通道，`v` 是保持决策，`y` 是各段增广状态。`hjoint` 可由 [HSD-010](TheoremIndex.md#hsd-010) 取得。

```lean
import ILeanSafeAutonomyCBF

open Set SafeAutonomyCBF SafeAutonomyCBF.SampledData

example {S : ControlAffineSystem ℝ ℝ} {b : ℝ × ℝ → ℝ} {α : ℕ → ℝ → ℝ}
    {m : ℕ} {I : Set ℝ} {x : ℝ → ℝ} (hm : 0 < m)
    (hx : ∀ t ∈ I, x t ∈ S.hocbfRegion b α m t) :
    ∀ t ∈ I, 0 ≤ b (t, x t) :=
  ControlAffineSystem.hocbf_nonneg_on hm hx

example {S : ControlAffineSystem (ℝ × ℝ) (ℝ × ℝ)}
    {W : IntegralExtension S ℝ ℝ ℝ Unit} {τ : Schedule} {I : Set ℝ}
    {v : ℕ → ℝ × ℝ} {y : ℕ → ℝ → (ℝ × ℝ) × ℝ} {α : ℕ → ℝ → ℝ}
    (hrun : IsHeldExecution τ W.system v y) (hcov : τ.Covers I)
    (hp : ∀ j, 0 < W.bounds.order j)
    (hjoint : ∀ t ∈ I, τ.stitch y t ∈ W.jointRegion Prod.fst α 2 t) :
    ∀ t ∈ I, t ∈ Ico (τ.tick (τ.index t)) (τ.tick (τ.index t + 1)) ∧
      (τ.stitch y t).1 ∈ safeSet Prod.fst ∧
      W.R (τ.hold v t).1 + W.J (τ.stitch y t).2 ∈ S.inputs :=
  hrun.project_safe_on hcov (by decide) hp hjoint
```

**核对切换。** [周期为 1 的正例](../Tests/HeldProjection.lean#L25)在首段保持决策 $(-1/2,1/2)$，实际原输入为 $(-1/2,t/2)$。到 $t=1$ 时，[HSD-013](TheoremIndex.md#hsd-013) 用前段末状态和新决策 $(0,0)$ 得到[原输入 $(0,1/2)$](../Tests/HeldProjection.lean#L45)。用 [SD-026](TheoremIndex.md#sd-026) 确认该时刻唯一的活动段，再用 [HSD-012](TheoremIndex.md#hsd-012) 取得[两条分量方程](../Tests/HeldProjection.lean#L56)，有效区间为 $[1,2)$。

**核对覆盖。** 周期为正时，可用 `τ.covers_of_tendsto` 和 `Schedule.periodic_tendsto` 证明覆盖整个前向半轴。[反例 53](Assumptions.md#accumulation-53) 的 $t_n=1-2^{-n}$ 只覆盖 $[0,1)$。两组轨迹在所有实际闭段完全相同，在 $t=1$ 却可因段外取值不同而读出 $1$ 和 $-1$。此时不能将 `stitch` 返回的值解释为实际执行状态。参阅[覆盖判据](Assumptions.md#covered-projection)和[原书对应范围](Chapter3Coverage.md#covered-projection)。

<a id="penalty"></a>

### 第 4.1 节 · 判断罚权与输入是否相容

本节的罚权接口随 [`v0.4.0`](#public-dependency) 发布。独立项目可参照[下游示例](#downstream-examples)编译。Lean 的 `p 0` 是原书第一权重，`penaltyGain p α i r` 计算 `p i * α i r`。

以下例子直接调用推论 4.1。在状态域上证明相对阶、零输入合法和漂移非负，再指定一个正上限。

```lean
import ILeanSafeAutonomyCBF

open SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

example {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {S : ControlAffineSystem E U} {c : E → ℝ} {m : ℕ} {X : Set E}
    (hd : S.HasRelativeDegreeOn c X m) (h0 : (0 : U) ∈ S.inputs)
    (hf : ∀ x ∈ X, 0 ≤ S.iteratedLieF c m x)
    (α : ℕ → ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℕ → ℝ, (∀ i < m, p i ∈ Set.Ico 0 ε) ∧ S.PenaltyCompatibleOn c α m X p :=
  exists_nonneg_penalty_of_zero_input hd h0 hf α hε
```

返回值依次给出统一权重、各权重的半开区间成员证明、在对应交集上的逐点相容性。若已有 `h : S.PenaltyCompatibleOn c α m X p`，可用 `obtain ⟨u, hrec, hbook⟩ := h x hx t hregion` 取出同一个合法输入、递推行和展开行证据。传入的 `hregion` 必须使用相同的 `p`。

| 已掌握的信息 | 推荐入口 |
| --- | --- |
| 已知全局上、下界及比较 | [定理 4.1](TheoremIndex.md#pen-012)及[独立下游证明](../integration/Downstream/IntegralDemo/Penalty.lean#L51)。上下界也可通过[跨状态比较](TheoremIndex.md#pen-008)来验证。 |
| 零输入合法且漂移非负 | [推论 4.1](TheoremIndex.md#pen-013)或[直接提取零输入见证](TheoremIndex.md#pen-011)。 |
| 已经选定权重，需要检查单行 | [紧输入集裕度](TheoremIndex.md#hqp-024)或[欧氏盒的最有利顶点](TheoremIndex.md#hqp-025)。 |
| 要求严格正权并保留指定初始点 | 先验证[紧域及严格性条件](TheoremIndex.md#pen-016)，参照[双积分器调用](../Tests/Positive.lean#L76)。该定理给出递推行证据。 |
| 二阶系统，原始增益均为恒等函数 | [二阶权重上界](TheoremIndex.md#pen-020)直接给出两种末行的相容性，再用[初值判据](TheoremIndex.md#pen-018)检查给定状态。 |

全零向量可以满足上例的存在结论，但不能提供第 3 章高阶增益证书。需要检查严格正权时，先读[反例 58、59](Assumptions.md#penalty-58)和[证明范围](Chapter4Coverage.md#positive)。

<a id="first-order"></a>

### 第 4.2 节引言与第 4.2.1 节 · 从可行输入到沿解保持

本节接口可通过 [`v0.4.0`](#public-dependency) 调用，具体模型见[独立下游](#first-order-demo)。原书对应关系和证明范围见[第 4 章覆盖表](Chapter4Coverage.md#first-order)。

**先明确要找的输入。** 在仓库中导入带阻力的 [`Examples.ACCResistance`](../Examples/ACCResistance.lean)，并用 `open Examples.ACCResistance` 打开命名空间。速度为正时，式 (4.6) 给出 $u/M\le R$。用 `Model.inputs` 读取力区间 $[-c_dMg,\min(c_aMg,MR)]$，或用 `Model.feasible_iff` 将非空性改写为 $-c_dg\le R$。下界取等时仍可全力制动。

对一般一阶系统，`S.safeInputs b α x` 已包含实际输入界。按目标选择以下接口。

| 目标 | 调用方法与适用条件 |
| --- | --- |
| 在每个状态找到一个同时满足各行的输入 | 用 [`isConflictFreeOn_iff`](../ILeanSafeAutonomyCBF/Constraints/ConflictFree.lean) 展开定义 4.2，得到 $\forall x\in X,\ \exists u\in D(x),\ \forall i,\ u\in C_i(x)$。允许输入随状态变化。 |
| 检查有界输入与单条安全行 | 对非空欧氏盒，用 [`safeInputs_nonempty_iff_slab`](../ILeanSafeAutonomyCBF/Feasibility/Invariant.lean) 应用引理 4.1。放宽前后的非空性等价，放宽后找到的特定输入仍须核对原盒。若系数变号，可用 [`margin_symmetric`](../ILeanSafeAutonomyCBF/Constraints/SymmetricBox.lean) 计算对称盒的精确裕度，再单独检查可微性。 |
| 沿给定解保持原行可行 | 用 [`safeInputs_nonempty_on_of_feasibilityBarrier`](../ILeanSafeAutonomyCBF/Feasibility/Invariant.lean) 应用定理 4.2。提供初始原行可行、固定极值输入、解留在域内、裕度光滑、增益在负半轴非正及整段式 (4.13)。结论是各时刻存在合法输入，实际反馈还需另验。 |
| 核查下一步及多步可行 | 在 [`IsFeasibilityConstraintOn`](../ILeanSafeAutonomyCBF/Feasibility/Recursive.lean) 中指定允许的后继关系，证明每个合格状态至少有一个后继且所有允许的后继均可行。使用 `.along` 归纳时还要保持状态域和辅助非负条件。在有限时域内用 [`Schedule.IsFeasibilityConstraintUntil`](#finite-horizon) 筛选有下一段的时刻。实际保持段的端点可用 `HasCertifiedHold.endpoint` 验证。 |

**提取共同输入。** 定义 4.3 的[残差](../ILeanSafeAutonomyCBF/Feasibility/Barrier.lean)若直接依赖输入，可用 [`residualRow`](../ILeanSafeAutonomyCBF/Synthesis/FeasibilityQP.lean) 加入式 (4.15)。这里只做代数转换。解释实际导数时另用[经典候选证书](#classical-candidate)。下面演示仅依赖状态的分支。已知原安全行可行，先把它转换成 $b_F(x)\ge0$，再由定理 4.3 的[共同输入结论](../ILeanSafeAutonomyCBF/Feasibility/Candidate.lean)取得同时满足原行、候选行与辅助行的同一个输入。将代码保存为 `tmp/UsageFirstOrder.lean`，在仓库根目录构建主库后运行 `lake env lean -DwarningAsError=true tmp/UsageFirstOrder.lean` 即可验证。

```lean
import ILeanSafeAutonomyCBF

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

example {S : ControlAffineSystem ℝ ℝ} {b α αf ψ αu : ℝ → ℝ}
    {X : Set ℝ} {lo γ x : ℝ}
    (h : S.CandidateConditions b α lo αf X ψ γ)
    (hc : S.IsFeasibilityCorner b X lo) (hx : x ∈ X)
    (hi : (S.safeInputs b α x).Nonempty) (hp : 0 ≤ ψ x)
    (hu : ClassKOn αu (Ici 0)) :
    ∃ u ∈ S.safeInputs b α x, u ∈ S.safeInputs ψ αu x ∧
      u ∈ S.safeInputs (S.feasibilityBarrier b α lo) αf x := by
  have hf := (hc.feasible_iff hx).mp hi
  obtain ⟨u, ⟨hk, hs⟩, hF⟩ := h.common_input hc hx hf hp hu
  exact ⟨u, hk, hs, hF⟩
```

`lo` 表示在整个 $X$ 上使原输入项最大的固定合法输入，可能位于输入区间上端。`h` 要求核对残差恒等式、候选函数自身的一阶相对阶、漂移非负、$\gamma>0$、$L_g\psi=\gamma L_g b$ 及零输入合法。若已指定控制器，用 `h.preserve` 验证它沿解满足两行时的保持结论。若选固定输入 `lo`，提供相应闭环解、初值及正则性条件后，可用 `h.corner_solution` 直接取得整段输入结论。仅在候选行中任选输入无法保证原行可行。

[式 (4.17) 的接口](../ILeanSafeAutonomyCBF/Synthesis/FeasibilityQP.lean)将增广逐点问题和有限时域问题分开。`pointwiseWithRow_isFeasible_iff` 检查当前状态的硬约束交集。`isFeasible_of_common_feedback` 在辅助 CBF 证书、合格初值、局部 Lipschitz 共同反馈和闭环前向完备性下证明原 OCP-CBF 可行。`exists_slack_of_candidate` 给出固定输入与指定解的增广问题松弛函数。若要证明最优性，还需验证 `IsOptimalWithRow` 中的二次代价形式、可积性及与所有可行竞争轨迹的代价比较。

<a id="first-order-demo"></a>

#### 独立下游 · 在同一条轨迹上复验定理 4.2 与定理 4.3

[单积分器示例](../integration/Downstream/IntegralDemo/Feasibility.lean)只经 [`IntegralDemo.Model`](../integration/Downstream/IntegralDemo/Model.lean) 从主库总入口取得控制理论接口。取 $\dot x=u,\ U=[0,1],\ b=\alpha=\mathrm{id},\ \alpha_f(r)=2r$。极值输入为 $1$，可行裕度为 $x+1$，残差为 $\psi(x)=x+2$。在仓库根目录按[下游配置](#downstream-examples)准备依赖后运行以下命令。

```powershell
lake -d integration/Downstream --no-cache build IntegralDemo.Feasibility
```

[`common`](../integration/Downstream/IntegralDemo/Feasibility.lean#L89) 处理所有 $x\ge-1$，包括只有 $u=1$ 满足原行的边界。对初值 $x(0)=0$ 和轨迹 $x(t)=t$，[`feasible`](../integration/Downstream/IntegralDemo/Feasibility.lean#L53) 证明每个 $t\ge0$ 都有合法输入，[`controller`](../integration/Downstream/IntegralDemo/Feasibility.lean#L99) 进一步证明同一个固定输入 $1$ 在全程满足三行。

<a id="finite-horizon"></a>

#### P3-01 · 终点是否仍需要求解 QP

若控制从时刻 0 开始，每隔两秒更新一次，在 $T=4$ 时只需在 $0,2$ 两个时刻求解。对 $i=0$ 要检验后继 $t_1=2$ 是否可行。对 $i=1$，下一时刻是终点 $t_2=4$，时域内没有新的输入段。若 $T=4.5$，还需为 $[4,4.5)$ 求解一次。

[`HasNextSolve T i`](../ILeanSafeAutonomyCBF/Feasibility/FiniteHorizon.lean#L25) 判断的是从 $i$ 到 $i+1$ 是否需要后继决策。给定一般严格递增时钟，下例把终点设为 $t_2$，从有限时域证书中提取第一次转移的存在性和全部后继的可行性。

```lean
module
import ILeanSafeAutonomyCBF

open SafeAutonomyCBF SafeAutonomyCBF.SampledData

example {Z : Type*} {X : Set Z} {F : Z → Prop} {B : Z → ℝ}
    {step : ℕ → Z → Z → Prop} {x : Z} (τ : Schedule) (h₀ : 0 ≤ τ.tick 0)
    (h : τ.IsFeasibilityConstraintUntil (τ.tick 2) X F step B)
    (hx : x ∈ X) (hf : F x) (hb : 0 ≤ B x) :
    (∃ z, step 0 x z) ∧ (∀ z, step 0 x z → F z) :=
  h 0 ((τ.hasNextSolve_tick_iff h₀ 0 2).mpr (by decide)) x hx hf hb

example (τ : Schedule) (h₀ : 0 ≤ τ.tick 0) :
    ¬ τ.HasNextSolve (τ.tick 2) 1 := by
  rw [τ.hasNextSolve_tick_iff h₀]
  decide
```

| 使用场景 | 需要检查的条件 |
| --- | --- |
| 终点落在两个采样时刻之间 | [FEAS-115](TheoremIndex.md#feas-115) 用截短的半开区间判断下一段是否非空。只要还剩正时长，就需按该模型求解。 |
| 控制规则随索引变化 | 在 `step i x z` 中写出第 $i$ 段实际使用的策略、时长和端点。可用 [FEAS-117](TheoremIndex.md#feas-117) 将状态扩展为 $(i,x)$，沿用原有定义。 |
| 每步使用同一规则 | [FEAS-118](TheoremIndex.md#feas-118) 把问题化为是否存在应检查的下一次求解，以及原有后继条件是否成立。 |
| 验证给定执行 | 用 [FEAS-119](TheoremIndex.md#feas-119) 归纳到 $t_n<T$。若还要求终点安全、整段满足约束或时钟覆盖全时域，需分别给出证明。 |

[主项目四秒算例](../Tests/FeasibilityHorizon.lean#L134)在 $t=2$ 无可行决策。[独立下游](../integration/Downstream/IntegralDemo/FiniteHorizon.lean#L94)换用 $\dot x=u,\ 0\le u\le1,\ b=1-x$，首段恒取零，以后允许采样点满足安全行的任意输入。该规则的后继条件成立当且仅当 $T\le4$。在 $T=4.5$ 时，第二段存在好、坏两个分支，允许坏分支就不能保证下一次求解可行，[删除全部分支](../integration/Downstream/IntegralDemo/FiniteHorizon.lean#L107)同样失败。[限定始终取零](../integration/Downstream/IntegralDemo/FiniteHorizon.lean#L147)则对任意时域成立。

<a id="classical-candidate"></a>

#### P1-01 · 从代数残差得到沿解导数

如果只要判断输入依赖或生成仿射系数，可继续用 `IsCandidateOn` 和 `residualRow`。若要比较实际轨迹上的导数，请先证明 `IsClassicalCandidateOn`。用 `import ILeanSafeAutonomyCBF` 即可取得以下接口。

| 要做的事 | 调用方式与实例 |
| --- | --- |
| 从旧证书 `h` 构造新证书 `hc` | [`h.classical_of_differentiable hb hf hg ha`](../integration/Downstream/IntegralDemo/Feasibility.lean#L113) 依次检查 $b,L_fb,L_gb\,\bar u$ 以及输出处的 $\alpha$。若已知 $b,B$ 各点可微，可直接使用 `⟨h, hb, hB⟩`。反向取 `hc.algebraic`。 |
| 在时刻 $t$ 取得两个区间导数 | [`hc.along hy hx ht`](../integration/Downstream/IntegralDemo/Feasibility.lean#L129) 使用实际解、该点留域和时间成员证明。用 `.1` 与 `.2` 分别提取原输出与辅助障碍的 `HasDerivWithinAt`。 |
| 证明两级安全并取回原行输入 | [`hc.safe_on hy hX hlo hib hiB hn hnf hk hr t ht`](../integration/Downstream/IntegralDemo/Feasibility.lean#L145) 要求全段留域、合法参考输入、两个非负初值、两个负半轴符号条件及实际控制的两行非负证明。结论的 `.2.2` 给出参考输入在该点可行。 |
| 将残差行与真实导数比较相互转换 | 给定 $a<c$，用 [`(hc.mem_residualRow_iff hy hx hac ht).mp`](../integration/Downstream/IntegralDemo/Feasibility.lean#L160) 从行成员得到不等式，用[`.mpr` 的调用](../Tests/ClassicalCandidate.lean#L63) 反向证明成员。 |

下面的最小调用只导入主库。已知原行沿解非负，且实际输入通过残差行，最后一行把两条不等式串联起来，得到实际辅助行非负。

```lean
import ILeanSafeAutonomyCBF

open Set SafeAutonomyCBF

example {S : ControlAffineSystem ℝ ℝ} {b α αf : ℝ → ℝ} {lo : ℝ}
    {φ : ℝ → ℝ → ℝ} {X : Set ℝ} {a c t : ℝ}
    {k : ℝ × ℝ → ℝ} {y : ℝ → ℝ}
    (hc : S.IsClassicalCandidateOn b α lo αf X φ)
    (hy : IsSolutionOn (S.closedLoop k) y (Icc a c))
    (hx : y t ∈ X) (hac : a < c) (ht : t ∈ Icc a c)
    (hb : 0 ≤ derivWithin (b ∘ y) (Icc a c) t + α (b (y t)))
    (hr : k (t, y t) ∈ (S.residualRow b α lo αf (y t)).inputs) :
    0 ≤ derivWithin (S.feasibilityBarrier b α lo ∘ y) (Icc a c) t +
      αf (S.feasibilityBarrier b α lo (y t)) :=
  hb.trans ((hc.mem_residualRow_iff hy hx hac ht).mp hr)
```

库内[直接分支示例](../Tests/ClassicalCandidate.lean#L75)实际取 $u=1$，可行参考输入是 $-1$。独立下游取 $y(t)=t$，两个导数都是 1，残差为 $t+2$。下游的状态候选还用 [`controller`](../integration/Downstream/IntegralDemo/Feasibility.lean#L99) 单独验证式 (4.16)。若 $\alpha$ 在某处有折点，应检查 $B$ 本身是否可微，参见[反例 69](Assumptions.md#candidate-kink-69)。

<a id="realized-input"></a>

#### P1-02 · 检验控制能否在整个时域上执行

先确定要证明的是哪个命题。`(D.pointwiseWithRow R z).IsFeasible` 只检查一个状态。给定路径时用 `D.FeasibleWithRow R y u δ`。要从指定初值构造整段路径，用 `D.IsFeasibleWithRow R`。后者会同时量化状态、输入及自由松弛量。

下面的调用只导入主库。已知一条从指定初值出发的闭环解，再提供同一实际控制全程通过两行的证明，便能直接构造增广问题的可行性，随后取得原 CBF 问题的可行性。

```lean
import ILeanSafeAutonomyCBF

open Set SafeAutonomyCBF

example {P : OCP ℝ ℝ Unit} (D : P.CBFData) (R : ℝ → AffineConstraint ℝ)
    {k : ℝ × ℝ → ℝ} {y : ℝ → ℝ} (hi : y 0 = P.initial)
    (hy : IsSolutionOn (P.sys.closedLoop k) y (Icc 0 P.T))
    (hr : ∀ t ∈ Icc 0 P.T,
      k (t, y t) ∈ P.sys.safeInputs P.b D.α (y t) ∩ (R (y t)).inputs) :
    D.IsFeasibleWithRow R ∧ D.IsFeasible := by
  have h := (D.isFeasibleWithRow_iff_realized R).mpr ⟨k, y, hi, hy, hr⟩
  exact ⟨h, h.isFeasible⟩
```

独立下游沿用单积分器 $\dot x=u,\ 0\le u\le1$，从 $x(0)=0$ 出发。取 $B=x+1,\ \psi=x+2$，控制 $u=1$，任意 $T>0$ 均可使用。

| 已有数据 | 直接调用 |
| --- | --- |
| 局部 Lipschitz 共同反馈、辅助证书及[前向完备性](../integration/Downstream/IntegralDemo/Feasibility.lean#L222) | [FEAS-022](../integration/Downstream/IntegralDemo/Feasibility.lean#L232) 得到 (2.20)。另行核查候选行后，[FEAS-066](../integration/Downstream/IntegralDemo/Feasibility.lean#L252) 得到 (4.17)。 |
| 指定顶点解 $x(t)=t$、候选条件及留域证明 | [FEAS-023](../integration/Downstream/IntegralDemo/Feasibility.lean#L237) 直接给出这条解上的松弛量。 |
| 已知 (4.17) 可行 | [FEAS-063](../integration/Downstream/IntegralDemo/Feasibility.lean#L261) 删去额外行。要取出实际控制和解，调用 [FEAS-064](../integration/Downstream/IntegralDemo/Feasibility.lean#L271) 的 `.mp`。 |
| 已知 (2.20) 可行，且候选行比原行多 2 个单位的裕度 | 初始安全和增益符号满足时，用 [FEAS-065](../integration/Downstream/IntegralDemo/Feasibility.lean#L265) 的 `.mpr` 保留原解。 |

只有逐点可行证据时，还需核查同一控制下的解能否延续到终点。参见[反例 70](Assumptions.md#candidate-escape-70)和[短时域可行正例](../Tests/Counterexamples/CandidateEscape.lean#L175)。

<a id="candidate-domain"></a>

#### P2-01 · 何时可以更换式 (4.16) 的状态函数

| 研究问题 | 建议使用 |
| --- | --- |
| 只关心工作域内的表示 | `IsLocalCandidateOn` 要求非空。用 `isLocalCandidateOn_iff` 分解为直接分支或指定延拓，`.congr` 更换域内同值的表示，`.mono` 限制到非空子域。 |
| 已有定理 4.3 的假设 | 对 `h : S.CandidateConditions … ψ γ`，用 `h.stateCandidateOn he` 接受任何满足 `EqOn φ (fun x _ ↦ ψ x) X` 的表达式。保留 `ψ` 来构造 `S.cbfRow ψ αu x`。 |
| 要把两条候选行互换 | 有两份指定延拓证书时，用 `.sameRow`。若只有函数本身，可用[邻域、开域、唯一微分或切向条件](Chapter4Coverage.md#candidate-domain)。若整个域满足 `UniqueDiffOn`，用 `h.congr he hd hu` 将 `CandidateConditions` 转移到另一个可微延拓。 |
| 需要直接复用原代数或经典接口 | 指定延拓证书的 `.candidate` 给出纯状态代表元的原代数证书。对 $b,B$ 的经典可微性要求仍按 [P1-01](#classical-candidate) 检查。 |

以下代码从总入口导入，用两份状态证书在同一域内点比较仿射行及其物理可行输入集。输入表达式 `φ` 和 `ρ` 可在域外不同。

```lean
module
import ILeanSafeAutonomyCBF

open SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

example {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {S : ControlAffineSystem E U} {b ψ χ : E → ℝ} {φ ρ : E → U → ℝ}
    {α αf : ℝ → ℝ} {lo : U} {X : Set E} {x : E}
    (h : S.IsStateCandidateOn b α lo αf X φ ψ)
    (h' : S.IsStateCandidateOn b α lo αf X ρ χ)
    (hx : x ∈ X) (hu : UniqueDiffWithinAt ℝ X x) (αu : ℝ → ℝ) :
    S.cbfRow ψ αu x = S.cbfRow χ αu x ∧ S.safeInputs ψ αu x = S.safeInputs χ αu x := by
  have row := h.sameRow h' hx hu
  exact ⟨(sameCandidateRowAt_iff_cbfRow_eq row.value).mp row, row.safeInputs αu⟩
```

[实际下游](../integration/Downstream/IntegralDemo/Feasibility.lean#L293)在 $X=[0,\infty)$ 比较 $\psi=x+2$ 和 $\chi=\psi+x\min(x,0)$。二者域内同值，在零点的[任意环境邻域内都能找到差异](../integration/Downstream/IntegralDemo/Feasibility.lean#L301)。半轴上的唯一微分性仍足以在边界[转移定理 4.3 的条件](../integration/Downstream/IntegralDemo/Feasibility.lean#L349)并[验证两行相等](../integration/Downstream/IntegralDemo/Feasibility.lean#L356)。若只知道单点域内同值，应先查看[反例 72](Assumptions.md#candidate-extension-72)。

<a id="certified-hold"></a>

#### P2-03 · 怎样核验实际施加的常输入

若只想证明后继状态合格，可继续使用 [`HasCertifiedHold`](../ILeanSafeAutonomyCBF/Feasibility/Recursive.lean#L60)。若要说明从 $a$ 到 $d$ **实际执行的这一段**留域且辅助水平非负，使用 [`S.IsCertifiedHoldOn B αf X a d u y`](../ILeanSafeAutonomyCBF/Feasibility/CertifiedHold.lean#L25)。`u` 是常输入，`y` 是实际轨迹，起点和终点分别由 `y a` 和 `y d` 确定。

1. 有整段数据时，依次提供 `a < d`、`u ∈ S.inputs`、解方程、逐时留域及逐时辅助行非负的证明。在已有 `IsHeldExecution` 上也可用 [`hx.certifiedHoldOn`](TheoremIndex.md#sd-030)，它从采样时钟读取该段的两个时刻和对应命令。
2. 若已有局部时钟下的合格轨迹 `w`，核对时长 `d - a`、同一个 `u`、同一初态 `w 0 = y a`。提供实际解后，可调用 [`isCertifiedHoldOn_iff_aligned`](TheoremIndex.md#feas-097)。以下示例还返回全段性质和原端点证书。
3. 使用 `h.along` 取得逐时结论，`h.endpoint` 取得终点结论。只在需要接入旧接口时使用 `h.forget`。若仅保留两端状态，通常无法重建实际执行，见[反例 74](Assumptions.md#rotation-hold-74)。

```lean
module
import ILeanSafeAutonomyCBF

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

example {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {S : ControlAffineSystem E U} {X : Set E} {B : E → ℝ} {αf : ℝ → ℝ}
    {u : U} {a d : ℝ} {y w : ℝ → E}
    (hy : IsSolutionOn (S.closedLoop fun _ ↦ u) y (Icc a d))
    (hw : S.IsCertifiedHoldOn B αf X 0 (d - a) u w) (h0 : w 0 = y a)
    (hs : ContDiff ℝ 1 B) (hn : ∀ r : ℝ, r < 0 → αf r ≤ 0)
    (hi : 0 ≤ B (y a)) :
    (∀ t ∈ Icc a d, y t ∈ X ∧ 0 ≤ B (y t)) ∧
      S.HasCertifiedHold B αf X (y a) (y d) := by
  have h := (isCertifiedHoldOn_iff_aligned hy).mpr ⟨w, hw, h0⟩
  exact ⟨h.along hs hn hi, h.forget⟩
```

**切换点的用法。** [独立下游](../integration/Downstream/IntegralDemo/Held.lean#L224)取 $\dot x=u$、$B=1-x$、$X=[0,\infty)$。每秒将剩余间距减半，前两段输入分别为 $1/2$ 和 $1/4$。在 $t=1$ 时，两段的状态同为 $1/2$。第一段末端按旧命令计算的比较行是 $0$，新命令已经生效，实际行值为 $1/4$。要读取当前保持信号，请在左闭右开区间上用 [`Schedule.hold_mem_of_certified`](TheoremIndex.md#sd-031)。[同初值的另一条解](../integration/Downstream/IntegralDemo/Held.lean#L265)在 $[1,2]$ 上使用相同命令时，仍能恢复全段证书和终点 $3/4$。

若每段只有匹配的局部轨迹，可用 [`hx.along_of_aligned_holds`](TheoremIndex.md#sd-032) 逐段转移，再由 `Schedule.Covers` 指定保证覆盖的时域。参见[周期时钟上的正反检验](../Tests/CertifiedHold.lean#L67)。

<a id="hold-endpoint"></a>

#### P2-04 · 只知道切换前的控制，怎样证明终点可行

先区分要证明的是输入集非空，还是手中这条命令合格。以下接口都能返回一个明确的合法见证 `lo`。切换时刻若换成别的命令，需要单独检查新命令。

| 已有资料 | 推荐接口 | 额外核对 |
| --- | --- | --- |
| 半开段内每点有合法见证，见证允许随时间变化 | [一阶](TheoremIndex.md#feas-098) 或 [高阶](TheoremIndex.md#feas-099) | 段长为正，段内有统一极大角点，角点余量的左极限等于终值 |
| 只有给定解上的行值和残差非负 | [一阶](TheoremIndex.md#feas-100) 或 [高阶](TheoremIndex.md#feas-101)，闭段解也可用 [FEAS-102](TheoremIndex.md#feas-102) | 固定输入合法，其余量初始非负、连续可微，增益在负半轴非正，半开段解在终点左连续 |
| 执行的是原行和状态候选行 | [沿解残差等式](TheoremIndex.md#feas-103) 或 [高阶候选](TheoremIndex.md#feas-104) | 再给候选初值、光滑性和增益符号。高阶接口只在切换前要求留域 |
| 已有 `IsHeldExecution`，只能检查实际信号的辅助行 | [一阶保持](TheoremIndex.md#sd-033) 或 [高阶保持](TheoremIndex.md#sd-034) | 拼接自动提供左极限。给出固定合法输入、初值、光滑性和增益符号即可 |

**从实际执行读出高阶终点见证。** 在下面的代码中，`hk` 的时间域是 `Ico a d`。最后一行取出的是 `lo` 的成员证明。即使不知道 `k (d, y d)`，也可以直接构造输入集非空的证明 `⟨lo, result⟩`。

```lean
module
import ILeanSafeAutonomyCBF

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

example {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {S : ControlAffineSystem E U} {b : E → ℝ} {α : ℕ → ℝ → ℝ} {n : ℕ}
    {X : Set E} {lo : U} {a d : ℝ} {y : ℝ → E} {k : ℝ × E → U}
    (hc : S.IsFeasibilityCorner (S.autonomousPsi b α n) X lo) (had : a < d)
    (hX : ∀ t ∈ Ico a d, y t ∈ X)
    (hl : ContinuousWithinAt (S.highFeasibilityBarrier b α n lo ∘ y) (Ico a d) d)
    (hk : ∀ t ∈ Ico a d, k (t, y t) ∈ S.hocbfInputs (b ∘ Prod.snd) α (n + 1) (t, y t)) :
    lo ∈ S.hocbfInputs (b ∘ Prod.snd) α (n + 1) (d, y d) :=
  (hc.high_endpoint_of_nonempty_Ico had hX hl (fun t ht ↦ ⟨k (t, y t), hk t ht⟩)).2
```

[独立下游二阶算例](../integration/Downstream/IntegralDemo/Comparison.lean#L223)在任意 $0<d<1$ 时由 $-1$ 切换至 $+1$。沿解有 $H_2(t,u)=t-u$。段内也可以选择 $0$ 作见证，留域条件 $y_2<d$ 在终点失效。终点仍可用 $-1$，但新命令对应的 $d-1<0$。下游同时证明了[实际闭环不能延伸为闭段解](../integration/Downstream/IntegralDemo/Comparison.lean#L232)及[两条路线的终点结果](../integration/Downstream/IntegralDemo/Comparison.lean#L311)。参见[反例 75](Assumptions.md#endpoint-switch-75)与[旧接口的推导](../Tests/Endpoint.lean#L40)。

<a id="lower-bound"></a>

#### P2-02 · 输入系数变号时，如何用下界保持可行性

设原行是 $H(x,u)\ge0$。先给出 `S.HasFeasibilityLowerBound b α X L σ`，再用控制器实际产生的闭环解核验 $L$ 的比较行。最直接的构造是给出 $\sigma\ge0$，并为每个 $x\in X$ 找到 $u\in U$ 使 $\sigma L(x)\le H(x,u)$。

- 有固定合法输入时用 [`.of_input`](TheoremIndex.md#feas-082)。有非空紧输入集时也可用 [`.compact_iff`](TheoremIndex.md#feas-085) 比较最大裕度，允许最大化输入切换。
- 只需某个状态可行时，给 `h.feasible` 传入域成员证明和下界非负证明。沿闭区间用 [`h.along`](TheoremIndex.md#feas-089)，返回值的 `.1` 是下界非负，`.2` 是可行输入集非空。只有沿解逐点可微时用 [`h.along_of_differentiable`](TheoremIndex.md#feas-088)。
- 对自治高阶末行，以 `S.autonomousPsi b γ n`、`γ n` 作为输出和增益，用 [`h.high_along`](TheoremIndex.md#feas-090)。实际输入是否属于返回的输入集需要另外证明。

以下片段从 `v0.4.0` 主库总入口调用一阶定理。`w` 可根据状态选取，`k` 决定实际轨迹。代码中只用到了 `w` 的合法性及行值下界。

```lean
module
import ILeanSafeAutonomyCBF

open Set SafeAutonomyCBF

example {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {S : ControlAffineSystem E U} {X : Set E} {b L : E → ℝ} {α : ℝ → ℝ}
    {k : ℝ × E → U} {y : ℝ → E} {a d : ℝ}
    (w : E → U) (hw : ∀ x ∈ X, w x ∈ S.inputs ∧ L x ≤ S.cbfValue b α x (w x))
    (hy : IsSolutionOn (S.closedLoop k) y (Icc a d))
    (hX : ∀ t ∈ Icc a d, y t ∈ X) (hi : 0 ≤ L (y a)) (hs : ContDiff ℝ 1 L)
    (hr : ∀ t ∈ Icc a d, 0 ≤ S.cbfValue L id (y t) (k (t, y t))) :
    ∀ t ∈ Icc a d, (S.safeInputs b α (y t)).Nonempty := by
  have h : S.HasFeasibilityLowerBound b α X L 1 := by
    refine ⟨zero_le_one, fun x hx ↦ ⟨w x, (hw x hx).1, ?_⟩⟩
    rw [one_mul]
    exact (hw x hx).2
  intro t ht
  exact (h.along hy hX hi hs (β := id) (fun _ hneg ↦ hneg.le) hr t ht).2
```

[反例 63 的二次下界](../Tests/LowerBoundCrossing.lean#L72)使用 $w(x)=(x,-1)$，实际输入始终为 $(0,-1)$。[独立下游](../integration/Downstream/IntegralDemo/Comparison.lean#L142)在 $y\le1/4$ 上取 $H=y-u$、$L=y+1/4$、$\sigma=2$。见证 $u=-3/4$ 给出 $2L\le y+3/4<y+1$，严格低于最大值。见[一阶移动轨迹](../integration/Downstream/IntegralDemo/Comparison.lean#L163)和[二阶平衡轨迹](../integration/Downstream/IntegralDemo/Comparison.lean#L184)。在 $x=y=-1/4$ 处，实际零输入满足比较行且 $L=0$，但其原行值为 $-1/4$。初始条件的独立检验见[反例 73](Assumptions.md#lower-initial-73)。

<a id="high-order"></a>

### 第 4.2.2 节一般理论 · 从高阶末行可行到实际轨迹安全

本节使用[主库总入口](../ILeanSafeAutonomyCBF.lean)，独立项目可固定 [`v0.4.0`](#public-dependency)。这里复核一般理论。若使用保守下界，见[例 4.4](#acc-example44)。

**先确定约束和阶数。** 对自治输出 $b$ 取 $m=n+1$，在 Lean 中用 `S.autonomousPsi b α n` 表示 $w=\psi_n$，用 `α n` 表示原书第 $m$ 个增益。由[末行等式](TheoremIndex.md#feas-024)和[输入集等式](TheoremIndex.md#feas-025)，判定原高阶末行可行可直接复用 $w$ 的一阶接口。若使用式 (4.22) 的展开式，另查[可微性和控制系数](TheoremIndex.md#feas-027)。

**再选控制输入。** 设 `hc : S.IsFeasibilityCorner (S.autonomousPsi b α n) X lo`，即合法输入 `lo` 在整个 $X$ 上使末行最大。令 $B$ 表示 `S.highFeasibilityBarrier b α n lo`。对 `hx : x ∈ X`，用 `(hc.high_iff hx t).mp` 将当前末行可行转为 $B(x)\ge0$，用 `.mpr` 从非负裕度恢复输入集非空。多条约束共用一个合法极值输入时，可用 [`jointlyFeasible_highRows_iff_of_common_corner`](../ILeanSafeAutonomyCBF/Synthesis/HighOrderFeasibility.lean) 合并各行判据。

| 手头的证据 | 可以调用的结论 |
| --- | --- |
| 初始末行可行，解全程留域，$B$ 连续可微，辅助增益在负半轴非正，实际控制整段满足式 (4.25) | [定理 4.4 的沿解版本](TheoremIndex.md#feas-035)给出每一时刻存在一个合法的原行输入。要验证实际控制，仍须核对它本身满足原行。 |
| 式 (4.26) 的残差直接依赖输入 | 在上述初值和正则性条件下，对同一合法输入验证原行及残差非负，用 [`highBarrier_on_of_residual`](TheoremIndex.md#feas-036) 保持 $B\ge0$。 |
| 残差只依赖状态，写作 $\varphi$ | 用 [`highCandidate_of_parallel`](TheoremIndex.md#feas-037) 核对高阶链、残差恒等式、候选的一阶相对阶、非负漂移、正比例控制系数和零输入合法性。给定 $B,\varphi\ge0$ 和候选增益条件后，[共同输入结论](TheoremIndex.md#feas-038)给出同时满足原行、候选行与辅助行的输入。 |
| 已选好反馈，或准备直接实施 `lo` | 前者按 [`high_preserve`](TheoremIndex.md#feas-039) 验证整段共同控制和两个初值。后者按 [`high_corner_solution`](TheoremIndex.md#feas-040) 提供固定输入解、留域、两个非负初值和可微性、增益条件，即可取得实际控制的三行证明。 |

[反例 64](Assumptions.md#high-degree-64) 中 $B\equiv1$，末行处处可行，$B$ 却没有一阶相对阶。需要该性质时可用[纯状态残差的充分条件](TheoremIndex.md#feas-033)或[线性末级增益的充要判据](TheoremIndex.md#feas-034)。[反例 65](Assumptions.md#high-candidate-65) 中实际控制遵守候选行，到 $6\log 2$ 时仍有 $b=3/2$ 和 $\varphi=3/4$，但 $B=-1/4$，此时原行已经无解。

**验证式 (4.27) 的整段轨迹。** 对状态型候选，下面先使用定理 4.5 的[固定输入构造](../ILeanSafeAutonomyCBF/Synthesis/HighOrderFeasibility.lean#L158)得到松弛函数与 `HighFeasible` 证明。再用高阶链、全部初值和增益符号，将同一条轨迹转成[原 OCP 的可行轨迹](../ILeanSafeAutonomyCBF/OptimalControl/HighOrder.lean#L72)。将片段保存为 `UsageHighOrder.lean`，在构建当前主库后运行 `lake env lean -DwarningAsError=true UsageHighOrder.lean`。

```lean
import ILeanSafeAutonomyCBF

open Set SafeAutonomyCBF

example {E U ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {P : OCP E U ι} (D : P.CBFData)
    {n : ℕ} {α : ℕ → ℝ → ℝ} {αf αu : ℝ → ℝ} {X : Set E} {φ : E → ℝ}
    {lo : U} {γ : ℝ} {y : ℝ → E}
    (h : P.sys.CandidateConditions (P.sys.autonomousPsi P.b α n) (α n) lo αf X φ γ)
    (hc : P.sys.IsFeasibilityCorner (P.sys.autonomousPsi P.b α n) X lo)
    (he : y 0 = P.initial)
    (hy : IsSolutionOn (P.sys.closedLoop fun _ ↦ lo) y (Icc 0 P.T))
    (hX : ∀ t ∈ Icc 0 P.T, y t ∈ X)
    (hi : 0 ≤ P.sys.highFeasibilityBarrier P.b α n lo P.initial)
    (hp : 0 ≤ φ P.initial)
    (hd : ∀ x ∈ X, DifferentiableAt ℝ (P.sys.highFeasibilityBarrier P.b α n lo) x)
    (hn : ∀ r : ℝ, r < 0 → αf r ≤ 0) (hu : ClassKOn αu (Ici 0))
    (chain : P.sys.HasHOCBFChain (P.b ∘ Prod.snd) α (n + 1) 0)
    (init : P.initial ∈ P.sys.hocbfRegion (P.b ∘ Prod.snd) α (n + 1) 0)
    (sign : ∀ i < n + 1, ∀ r < (0 : ℝ), α i r ≤ 0) :
    P.Feasible y (fun _ ↦ lo) := by
  obtain ⟨_, htraj⟩ := D.exists_highSlack_of_candidate h hc he hy hX hi hp hd hn hu
  exact (htraj.safe chain init sign).1
```

用 `(htraj.safe chain init sign).2` 取得高阶交集在整段上的成员关系。在 `ht : t ∈ Icc 0 P.T` 处，`htraj.pointwise ht` 给出同一输入和松弛值的[逐点可行性](../ILeanSafeAutonomyCBF/Synthesis/HighOrderFeasibility.lean)。若只验证当前状态，用 `highPointwise_isFeasible_iff` 检查高阶末行与全部附加硬行的共同输入。后继可行性还需 `highPointwise_successor_of_holds` 的保持段证书和兼容性等条件。要证明全程最优，另按 `HighOptimal` 检查目标、可积性和代价比较。

<a id="direct-residual"></a>

#### P2-05 · 如何判断直接残差是否排除了合法控制

使用 [`highResidualInputs`](../ILeanSafeAutonomyCBF/Synthesis/DirectResidual.lean#L29) 时，`n` 指末行之前的层数，高阶行的阶数为 `n + 1`。先在同一状态核对原行 $H$ 和辅助行 $H_F$。在输入盒 $[l,h]$ 内若 $H=r-u$、$H_F=s-2u$ 对所有实输入成立，可以直接消去逐点问题的软约束与物理输入。

```lean
module
import ILeanSafeAutonomyCBF

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

example {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : OCP E ℝ ι} (D : P.CBFData) (α : ℕ → ℝ → ℝ) (n : ℕ)
    (lo : ℝ) (αf : ℝ → ℝ) (t : ℝ) (x : E) {l h r s : ℝ}
    (box : P.sys.inputs = Icc l h)
    (orig : ∀ u, P.sys.hocbfValue (P.b ∘ Prod.snd) α (n + 1) (t, x) u = r - u)
    (aux : ∀ u, P.sys.cbfValue (P.sys.highFeasibilityBarrier P.b α n lo) αf x u =
      s - 2 * u) :
    (D.highPointwise α n (fun z (_ : Unit) ↦
      P.sys.residualRow (P.sys.autonomousPsi P.b α n) (α n) lo αf z) x).IsFeasible ↔
      l ≤ h ∧ l ≤ r ∧ l ≤ s - r :=
  (D.highPointwise_residual_iff α n lo αf t x).trans
    (highResidualInputs_nonempty_iff box orig aux)
```

- **检查实际输入。** [FEAS-105](TheoremIndex.md#feas-105) 同时要求输入合法和 $0\le H\le H_F$。若 $0\le H_F<H$，该输入通过原行与辅助行，但被直接残差排除。[FEAS-107](TheoremIndex.md#feas-107) 给出严格收缩的充要条件。
- **检查整条轨迹。** 可调用 [`D.highFeasible_residual_iff`](TheoremIndex.md#feas-112)。保留未增广问题的同一条解、控制和松弛，逐时检查 $H\le H_F$。初态的逐点问题冲突时可用 [FEAS-114](TheoremIndex.md#feas-114) 排除所有增广轨迹。
- **独立下游。** [`IntegralDemo.Direct` 中的区间证明](../integration/Downstream/IntegralDemo/Direct.lean#L105) 从系统定义重建两行，给出逐点充要条件、两端单点集和[初值冲突](../integration/Downstream/IntegralDemo/Direct.lean#L175)。主项目的[显式整段解](../Tests/DirectTrajectory.lean#L186)进一步验证本例的充分性。一般系统从逐点到整段还须证明解存在与约束保持。

参见[推导及适用范围](Chapter4Coverage.md#direct-residual)、[反例 76](Assumptions.md#direct-residual-76)和[联合验收](Chapter4Remediation.md#p2-first)。

<a id="high-order-demo"></a>

#### 独立下游 · 用真实二阶系统复验定理 4.4 与定理 4.5

[`IntegralDemo.HighOrder`](../integration/Downstream/IntegralDemo/HighOrder.lean) 仅经总入口导入主库，另按需导入 Mathlib。按[下游配置](#downstream-examples)准备依赖后，在仓库根目录运行以下命令。

```powershell
lake -d integration/Downstream --no-cache build IntegralDemo.HighOrder
```

取 $\dot x=y-x,\ \dot y=-u,\ u\in[-1,1]$ 和 $b=x$。输出具有[二阶相对阶](../integration/Downstream/IntegralDemo/HighOrder.lean#L61)。两级增益均取恒等映射，得到 $\psi_1=y$ 和末行 $y-u\ge0$。固定输入 $-1$ 使末行最大，故 $B=y+1$。取 $\alpha_f(s)=2s$，则 $\varphi=2(y+1)-u-(y-u)=y+2$。[残差与相对阶证明](../integration/Downstream/IntegralDemo/HighOrder.lean#L110)和[候选条件](../integration/Downstream/IntegralDemo/HighOrder.lean#L144)均由这个模型推导。

[`common`](../integration/Downstream/IntegralDemo/HighOrder.lean#L194) 处理所有 $y\ge-1$ 的状态，包括只有 $u=-1$ 可用的边界。要验证执行效果，取初值 $(0,0)$，持续实施 $u=-1$。[显式解](../integration/Downstream/IntegralDemo/HighOrder.lean#L125)为 $x(t)=t-1+e^{-t},\ y(t)=t$。沿这条解可分别提取三种结果。

1. [`feasible`](../integration/Downstream/IntegralDemo/HighOrder.lean#L183) 用定理 4.4 验证每个 $t\ge0$ 都存在满足输入界与原行的输入。
2. [`controller`](../integration/Downstream/IntegralDemo/HighOrder.lean#L204) 用定理 4.5 验证所选的 $-1$ 本身在全程满足三行。
3. [`safety`](../integration/Downstream/IntegralDemo/HighOrder.lean#L213) 提取 `(controller s hs.1).2.1.1` 中的原行及输入界证明，结合两层初值和增益符号调用 [`region_and_output_on`](TheoremIndex.md#feas-041)，得到高阶交集保持和 $x(t)\ge0$。

<a id="acc-example44"></a>

### 第 4.2.2 节例 4.4 · 用保守下界检验高阶可行性

**先区分可行裕度和速度上界。** 在[正速度 ACC 模型](Chapter4Coverage.md#acc-example44)中，设 $p_1,p_2>0$，$\sigma=p_1+p_2$。用式 (4.29) 的精确裕度 $B$ 判断[当前原行可行性](../Examples/ACCMargin.lean#L114)，判据是 $B\ge0$。式 (4.30) 去掉阻力项后得到 $\widehat B=B-F_r(v)/M$。以 $L=\widehat B/\sigma$ 为辅助障碍，[归一化后的辅助行](../Examples/ACCCandidate.lean#L142)为 $L_fL+L_gL\,u+\sigma L=H+\varphi$，其中 $H$ 是原 HOCBF 末行。因为 $\sigma L<B$，$L\ge0$ 足以保证当前原行可行。

式 (4.35) 的速度上界[等价于 $\varphi\ge0$](../Examples/ACCCandidate.lean#L177)，单独满足它仍可能失去原行可行性，见[反例 66](Assumptions.md#case-66)。完整的带松弛 QP 见[第 4.3 节](#acc-case)。

**复用到自己的模型。** 从 `v0.4.0` 主库总入口导入 [`HighFeasibilityComparison`](../ILeanSafeAutonomyCBF/Feasibility/Comparison.lean#L43)。在给定域 $X$ 上证明同一个合法输入 `lo` 最大化末行、$\sigma>0$、$\sigma L\le B$、上述辅助行恒等式以及 $L_f\varphi+L_g\varphi\,\mathrm{lo}\ge0$。给定此证书 `h` 后，按需要选择以下接口。

| 要证明什么 | 需要提供的条件及调用 |
| --- | --- |
| 已知原行可行，选哪个共同输入？ | 在 $\varphi\ge0$ 的域内点，用 [`h.corner_mem`](TheoremIndex.md#feas-055) 取得 `lo` 同时满足原行、候选行、辅助行和输入界的证明。给定候选增益在非负半轴上的 $\mathcal K$ 性质即可。 |
| 三行何时有共同输入？ | 在相同候选条件下，[`h.common_iff`](TheoremIndex.md#feas-056) 给出与 $B\ge0$ 的等价性，允许 $L<0$。 |
| 只执行辅助行能推出什么？ | [`hocbfInputs_nonempty_on_of_lower_bound`](TheoremIndex.md#feas-054) 从 $L$ 初始非负、缩放下界、极值输入和整段辅助行等条件推出逐时存在原行输入。可单独调用，无需候选条件。 |
| 已经执行原行和候选行，如何保持两项非负？ | [`h.preserve`](TheoremIndex.md#feas-057) 验证实际输入满足辅助行，并保持 $L,\varphi$ 非负。需给出这两项的非负初值、光滑性及候选增益在负半轴非正等条件。 |
| 固定 `lo` 能否全程满足各行？ | [`h.corner_solution`](TheoremIndex.md#feas-058) 从固定输入的留域解、两项初值非负、域内可微性及候选增益条件构造三行的共同证明。 |

后三条沿解结论都要求相应解在给定区间存在且留在 $X$ 内。若还需原输出安全，另验完整高阶初值、结构链与各级增益的符号，见[高阶安全调用](#high-order)。

下面从原行可行性 `hf` 选取共同输入。此例仅依赖 `v0.4.0` 主库总入口，可在已构建主库的项目中直接编译。

```lean
import ILeanSafeAutonomyCBF

open Set SafeAutonomyCBF

example {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {S : ControlAffineSystem E U}
    {b L φ : E → ℝ} {α : ℕ → ℝ → ℝ} {n : ℕ} {lo : U} {X : Set E}
    {σ t : ℝ} {x : E} {αu : ℝ → ℝ}
    (h : S.HighFeasibilityComparison b α n lo X L φ σ)
    (hx : x ∈ X) (hp : 0 ≤ φ x) (hu : ClassKOn αu (Ici 0))
    (hf : (S.hocbfInputs (b ∘ Prod.snd) α (n + 1) (t, x)).Nonempty) :
    lo ∈ S.hocbfInputs (b ∘ Prod.snd) α (n + 1) (t, x) ∩ S.safeInputs φ αu x ∧
      lo ∈ S.safeInputs L (fun r ↦ σ * r) x := by
  have hB := (h.corner.high_iff hx t).mp hf
  exact h.corner_mem hx hB hp hu t
```

<a id="acc-example44-demo"></a>

#### 独立下游 · 比较两种控制

[`IntegralDemo.Comparison`](../integration/Downstream/IntegralDemo/Comparison.lean) 复用[下游二阶系统](#high-order-demo)，取 $X=\{(x,y):y\le1/4\}$，$L=y+1/4$、$\varphi=y+1/2$、$\sigma=2$。先验证[严格下界和比较证书](../integration/Downstream/IntegralDemo/Comparison.lean#L38)。在 $(0,-1/2)$ 处，$L=-1/4$ 而 $B=1/2$，[三行仍有共同输入](../integration/Downstream/IntegralDemo/Comparison.lean#L62)，还能[明确取 $u=-1$](../integration/Downstream/IntegralDemo/Comparison.lean#L74)。

从 $(0,0)$ 出发，[固定 $u=-1$](../integration/Downstream/IntegralDemo/Comparison.lean#L83) 得到 $y=t$，在 $[0,1/4]$ 上可验证三行及[沿解输入集非空](../integration/Downstream/IntegralDemo/Comparison.lean#L93)。改用[平衡输入 $u=0$](../integration/Downstream/IntegralDemo/Comparison.lean#L104)，可在任意有限时域由两条实际执行的行恢复辅助行。如已按[正式标签](#downstream-examples)配置并复制示例，可在下游项目根目录运行 `lake build IntegralDemo.Comparison`。在本仓库根目录联调时，运行以下命令。

```powershell
lake -d integration/Downstream --no-cache build IntegralDemo.Comparison
```

<a id="acc-certificate"></a>

#### P2-06 · 怎样判断辅助障碍在哪些状态上能用

给定状态域 $X$，用 `S.IsCBFWithOn b α X` 表达受限证书。障碍仍须在整个状态空间上连续可微，`IsClassKFor` 仍覆盖全部安全函数值。只把上确界和边界正则性检验限制到 $X$。当 $X$ 为空时，两项逐点检验自动成立。实际使用时还需给出域内初态、轨迹留域的依据以及同时满足其它行的输入。

```lean
module
import ILeanSafeAutonomyCBF

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {S : ControlAffineSystem E U}
  {b : E → ℝ} {α : ℝ → ℝ} {X Y : Set E}

example (hs : ContDiff ℝ 1 b) (hk : IsClassKFor α b)
    (hr : ∀ x ∈ X, b x = 0 → S.lieG b x ≠ 0)
    (hw : ∀ x ∈ X, 0 ≤ b x → (S.safeInputs b α x).Nonempty)
    (hYX : Y ⊆ X) : S.IsCBFWithOn b α Y :=
  (IsCBFWithOn.of_witness hs hk hr hw).mono hYX

example (h : S.IsCBFWith b α) : S.IsCBFWithOn b α X := h.restrict X

example (h : S.IsCBFWithOn b α univ) : S.IsCBF b :=
  ⟨α, isCBFWithOn_univ_iff.mp h⟩

example {x : E} {c : ℝ} (hb : b x = 0) (hc : c < 0)
    (hu : ∀ u ∈ S.inputs, S.cbfValue b (fun _ ↦ 0) x u ≤ c) :
    ¬ S.IsCBF b :=
  not_isCBF_of_boundary_bound hb hc hu
```

- **已有证书时**，用 `h.restrict X` 从全域得到子域证书，用 `isCBFWithOn_univ_iff` 恢复原定义。若坏点 $x$ 落在域内，`h.boundary_bound` 可直接导出 $0\le c$。这里的零函数仅用于计算边界行，因为每个合法增益都满足 $\alpha(0)=0$。
- **独立下游验证**使用[平面系统](../integration/Downstream/IntegralDemo/Restricted.lean#L23) $\dot x=v+u,\ \dot v=0,\ |u|\le1$ 和 $b=x$。虽然 $L_g b=1$，在 $(0,-2)$ 行最大值却为 $-1$。对 $v\in V$、位置任意的域，[证书存在当且仅当](../integration/Downstream/IntegralDemo/Restricted.lean#L69) $V\subseteq[-1,\infty)$。正向构造可取恒定输入 $1$ 和恒等增益。
- **ACC 实例**中，[`restricted_iff`](../Examples/ACCRestricted.lean#L108)给出不限车距时的精确速度判据。[`common_braking`](../Examples/ACCRestricted.lean#L155)另要求式 (4.35) 和保守初值，显式选择同一合法力。[正例](../Tests/ACCRestricted.lean#L46)再用既有轨迹定理证明非零时长的安全制动。示例和反例不从库入口导出。

参阅[推导与符号](Chapter4Coverage.md#acc-certificate)、[全域证书失败](Assumptions.md#acc-boundary-77)与[精确裕度退化](Assumptions.md#acc-degree-78)。

<a id="acc-case"></a>

### 第 4.3 节 · 带偏移和尺度的区间 QP

令 $Q$ 的输入满足 $l\le u\le h$，松弛满足 $au+b\le\delta$，代价为 $((u-r)/m)^2+w\delta^2$。在固定状态下，把多条硬行先合并成一个区间，保留可能的空区间。在 ACC 中 $r=F_r(v)$、$m=M$，参见[上界合并](../Examples/ACCInterval.lean#L22)和[松弛残差](../Examples/ACCInterval.lean#L54)。

```lean
import ILeanSafeAutonomyCBF

open Set SafeAutonomyCBF

example {Q : PointProblem ℝ} {l h r m a b : ℝ}
    (hd : Q.hard = Icc l h)
    (he : ∀ u, Q.effort u = ((u - r) / m) ^ 2)
    (hs : ∀ u, Q.residual u = a * u + b)
    (hm : 0 < m) (hw : 0 < Q.weight) :
    Q.HasUniqueOptimum ↔ l ≤ h :=
  PointProblem.hasUniqueOptimum_iff_relaxed_Icc hd he hs hm hw
```

[OPT-020](TheoremIndex.md#opt-020)给出完整决策对的唯一性。只需取到最小时可用 [OPT-019](TheoremIndex.md#opt-019)，允许零罚权。零罚权时增大松弛不影响代价，不能推出决策对唯一。该模型不包含松弛上界。

[独立下游](../integration/Downstream/IntegralDemo/RelaxedInterval.lean#L27)仅导入主库，取 $-1\le u\le2$、$\delta\ge1-2u$，代价为 $((u+4)/2)^2+\delta^2/2$，验证唯一最优决策 $(0,1)$。从仓库根目录可单独构建。

```powershell
lake -d integration/Downstream --no-cache build IntegralDemo.RelaxedInterval
```

车辆特定接口需在本仓库导入 `Examples.ACCInterval`。先以 [`program_iff`](../Examples/ACCQP.lean#L73) 或 [`feasible_iff_lower`](../Examples/ACCInterval.lean#L48) 判断当前可行性，随后用 [`unique_iff`](../Examples/ACCInterval.lean#L74) 判断最优性。若选择保守的充分条件来验证零阶保持，导入 `Examples.ACCHoldExistence`，按[首步示例](../Tests/ACCFirstHold.lean#L41)提供速率界和 [`HoldCheck`](../Examples/ACCSampled.lean#L27) 的两条保守不等式。它们可以拒绝当前最优力，见[反例 68](Assumptions.md#acc-hold-68)。该检查不提供求解器，也不保证总能找到通过检查的输入。

<a id="acc-units"></a>

#### P3-02 · 从力界换算显示量

以牛顿为单位把同一个力 `u` 交给车辆模型。`A.forcePerMass u` 给出单位质量驱动力，`A.forceRatio u` 给出重力倍数。若记录的是实际加速度 `A.acceleration v u`，需要同时知道速度或阻力。下例演示把合法力换成重力倍数，从净加速度条件恢复物理力约束，并核对表 4.1 的推进上限。

```lean
import Examples.ACCUnits
import Examples.ACCTable
import Mathlib.Tactic.NormNum

open Set Examples.ACCResistance

example (A : Model) (u : ℝ) (hu : u ∈ A.system.inputs) :
    A.forceRatio u ∈ Icc (-A.cd) A.ca :=
  (A.input_iff_forceRatio u).mp hu

example (A : Model) (u v : ℝ)
    (ha : A.acceleration v u ∈
      Icc (-A.cd * A.gravity - A.resistance v / A.mass)
        (A.ca * A.gravity - A.resistance v / A.mass)) :
    u ∈ A.system.inputs :=
  (A.input_iff_acceleration v u).mpr ha

example : table.forceRatio table.upper = 2 / 5 := by
  rw [Model.forceRatio, limits.2]
  norm_num [table]

example :
    let A : Model := { table with
      mass := 1000, gravity := 10, cd := 1 / 2, ca := 3 / 10
      mass_pos := by norm_num
      gravity_pos := by norm_num
      cd_pos := by norm_num
      ca_pos := by norm_num }
    (-5000 : ℝ) ∈ A.system.inputs ∧ (3000 : ℝ) ∈ A.system.inputs ∧
      (4000 : ℝ) ∉ A.system.inputs := by
  intro A
  simp only [A.input_iff_forceRatio]
  norm_num [Model.forceRatio, mem_Icc, A]
```

最后一个测试自选 $M=1000$ kg、$g=10$ m/s²、$c_d=0.5$、$c_a=0.3$，检验不对称力界。两端 $-5000$ N 和 $3000$ N 都允许，$4000$ N 超出了推进上限。该组参数仅用于检验系数方向。

[`Examples.ACCUnits`](../Examples/ACCUnits.lean) 属于案例层。在本地检出本项目并运行 `lake build Checks` 后显式导入。仅导入 `ILeanSafeAutonomyCBF` 不会加载这些车辆专用声明。若已知 $u/M$，用 [`input_iff_forcePerMass`](../Examples/ACCUnits.lean#L38) 的 `.mpr` 反向推出力界。核查式 (4.36) 时，第一项决策始终是力，见[对任意松弛的等价式](../Tests/ACCUnits.lean#L21)。

例如，若仪表显示 0.4，先查它记录的变量。重力倍数对应 6474.6 N，单位质量驱动力对应 660 N，初速为 6 m/s 时的实际加速度读数则对应 699.1 N。见[精确反算](../Tests/ACCUnits.lean#L79)、[混用尺度的后果](Assumptions.md#acc-unit-checks)与[图 4.8 的核查](Chapter4Coverage.md#acc-units)。

<a id="optimal-holds"></a>

#### P1-03 · 怎样把最优采样接成一条执行

**只依赖主库。** 从总入口使用 [SD-029](TheoremIndex.md#sd-029)。先给出每步的决策关系 `select n y d`，再指定决策到实际输入的投影。例如决策还包含松弛时，可用 `Prod.fst`。对每个域内起点，需要同时交付合格决策、合法输入、当前时钟区间上的真实解及其终点留域证明。返回的执行保证每步起点相接，随后可由 `IsExecution.safe_of_step` 证明覆盖范围内的安全性。

[独立下游](../integration/Downstream/IntegralDemo/Held.lean#L145)取单位周期、单积分器和决策 $((1-x)/2,x)$，只保持第一分量。从零出发，前两次决策依次为 $(1/2,0)$ 和 $(1/4,1/2)$，对所有非负时刻证明拼接状态在 $[0,1]$ 内。

**在本仓库调用车辆案例。** 导入示例模块后，先用 `exists_run` 取得同一条执行，然后对它调用 `Run.safe` 和 `Run.decision`。下例证明增益 $(1,2)$ 的全程结论。

```lean
module
import Examples.ACCOptimalExecution
import Mathlib.Tactic.NormNum

open Examples.ACCResistance.Optimal

example : ∃ d r, Run 1 2 d r ∧
    (∀ t ≥ 0, Good 1 2 (clock.stitch r t) ∧
      (qp 1 2 (clock.stitch r t)).HasUniqueOptimum) ∧
    ∀ n v, (qp 1 2 (clock.stitch r (clock.tick n))).IsOptimal v ↔ v = d n := by
  have hg : Gains 1 2 := by constructor <;> norm_num
  obtain ⟨d, r, h⟩ := exists_run hg
  exact ⟨d, r, h, h.safe hg, h.decision hg⟩
```

[五组调用](../Tests/ACCOptimalExecution.lean#L63)展示如何检验两个指定时域与终点。`Good.distance` 给出车距，`Good.first` 给出第一层递推值，`Good.margin` 用于重新求解。段内存在最优决策不要求上一采样点的力在此刻仍最优。[反例 71](Assumptions.md#hold-conservative-71)说明，即便旧决策处处最优，保守检查也可能失败。

<a id="optimal-target"></a>

#### P2-07 · 从逐段估计推出目标不能提前触达

从主库调用 [`SampledData.TrackingError`](../ILeanSafeAutonomyCBF/SampledData/TrackingError.lean)，只需提供误差轨迹 $e$、时钟、两个常数 $L,K$ 和前 $N$ 段的估计。这里的 $e$ 是**有符号误差**，初值严格为正。单段条件只在段首误差为正时使用。由库定理把这一条件传给下一段。

```lean
module
import ILeanSafeAutonomyCBF

open Set SafeAutonomyCBF.SampledData

variable {τ : Schedule} {N : ℕ} {e : ℝ → ℝ} {L K t ε : ℝ}

example (he : 0 < e (τ.tick 0)) (hL : 0 ≤ L)
    (hk : ∀ i < N, 2 * L * (τ.tick (i + 1) - τ.tick i) ≤ K)
    (hs : ∀ i < N, 0 < e (τ.tick i) → ∀ s ∈ Icc (τ.tick i) (τ.tick (i + 1)),
      e (τ.tick i) - L * e (τ.tick i) ^ 3 / (1 + K * e (τ.tick i) ^ 2) *
        (s - τ.tick i) ≤ e s)
    (ht : t ∈ Icc (τ.tick 0) (τ.tick N)) :
    1 / Real.sqrt (1 / e (τ.tick 0) ^ 2 + 2 * L * (t - τ.tick 0)) ≤ e t ∧
    (e t ≤ ε → 1 / ε ^ 2 - 1 / e (τ.tick 0) ^ 2 ≤ 2 * L * (t - τ.tick 0)) :=
  ⟨Schedule.error_prefix he hL hk hs ht, Schedule.tolerance_time he hL hk hs ht⟩
```

- **只知道前几段。** 用 `Schedule.inv_sq_prefix` 提取正性和逆平方界，或用 `Schedule.error_horizon` 得到整个闭区间的统一下界。$N=0$ 时只检查初值。无需时钟发散或终点处的新决策。
- **已知车辆的分段解。** 仓库内导入 `Examples.ACCOptimalTarget`，由 [`OptimalPrefix`](../Examples/ACCOptimalTarget.lean#L28) 录入增益、初速、正速保持段、动力学及段首最优性。若已有 P1-03 的 `Run`，可用 `h.toPrefix hg N`，或直接调用 `h.error_time hg t ht` 和 `h.error_horizon hg N t ht`。车辆数据由示例层提供。
- **独立下游。** [单积分器](../integration/Downstream/IntegralDemo/TrackingError.lean#L64)从 $e_0=1$ 出发，每秒更新一次并保持 $u_i=-e_i^3/(1+2e_i^2)$。第一步到达 $2/3$，随后改变输入。取 $L=1,K=2$ 得[全过程下界](../integration/Downstream/IntegralDemo/TrackingError.lean#L101) $1/\sqrt{1+2t}$。若误差降至 $0.1$ 或以下，[所需时间](../integration/Downstream/IntegralDemo/TrackingError.lean#L115)至少为 $49.5$ 秒。这个估计没有承诺届时一定达到该精度。

**同一采样点合并两种估计。** 下面的示例在本仓库内编译。几何下界在最初几步更紧，因此同时取两个下界中的较大者。两界针对同一条执行和同一时刻。最后一个例子检验比较两界后得到的整数不等式，逆平方估计从第 7 步起严格更紧。

```lean
module
import Examples.ACCOptimalTarget
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

open Set SafeAutonomyCBF.SampledData Examples.ACCResistance.Optimal

example {p q : ℝ} {d : ℕ → ℝ × ℝ} {r : ℕ → ℝ → ℝ × ℝ}
    (h : Run p q d r) (hg : Gains p q) (n : ℕ) :
    max (18 * (1 / 2 : ℝ) ^ n) (1 / Real.sqrt (1 / 324 + 4 * (n : ℝ))) ≤
      24 - (clock.stitch r (clock.tick n)).1 := by
  have h₀ : 0 ≤ clock.tick n := by
    simpa [clock, Schedule.periodic] using clock.strict.monotone (Nat.zero_le n)
  refine max_le ?_ (h.error_horizon hg n _ ⟨h₀, le_rfl⟩)
  rw [h.held.execution.stitch_eq (left_mem_Icc.mpr (clock.strict n.lt_succ_self).le)]
  exact h.error hg n

-- Squared bounds reduce the crossover test to a natural-number inequality.
example (n : ℕ) : 1 + 1296 * n < 4 ^ n ↔ 7 ≤ n := by
  constructor
  · intro h
    by_contra! hn
    interval_cases n <;> norm_num at h
  · intro h
    induction n, h using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ]; omega
```

参阅[物理 QP 的三次误差界](Chapter4Coverage.md#optimal-target)、[反例 79](Assumptions.md#optimal-target-79)和[本地验收](Chapter4Remediation.md#p2-07)。

<a id="stopping-hold"></a>

#### P2-08 · 保持一段时间前，检查净间距能否覆盖制动需求

令 $w$ 为自车相对前车的闭合速度，$b$ 为扣除最小车距后的净间距。给定 $D>0$、预定时长 $h\ge0$ 以及整段相对加速度绝对值的上界 $C$，从当前状态计算

$$
G(q,C,h)=qh+\frac{Ch^2}{2}+\frac{(q+Ch)^2}{2D},\qquad q=\lvert w(0)\rvert .
$$

前两项估计可能损失的间距，末项覆盖段内最大的制动距离需求。以下调用用 $G\le b(0)$ 保证整段 $S\ge0$。若只关心下一采样点，取 $t=h$。这里使用区间内导数，允许控制在相邻两段切换。

```lean
module
import ILeanSafeAutonomyCBF

open Set SafeAutonomyCBF.SampledData

example {w b acc : ℝ → ℝ} {D C h : ℝ} (hD : 0 < D) (hC : 0 ≤ C)
    (hw : ∀ s ∈ Icc 0 h, HasDerivWithinAt w (acc s) (Icc 0 h) s)
    (hb : ∀ s ∈ Icc 0 h, HasDerivWithinAt b (-w s) (Icc 0 h) s)
    (ha : ∀ s ∈ Icc 0 h, |acc s| ≤ C)
    (hg : |w 0| * h + C * h ^ 2 / 2 + (|w 0| + C * h) ^ 2 / (2 * D) ≤ b 0)
    (t : ℝ) (ht : t ∈ Icc 0 h) : 0 ≤ b t - w t ^ 2 / (2 * D) :=
  stopping_safe_of_accel_bound hD hC hw hb ha (by rwa [sub_zero]) ht
```

- **固定车辆。** [`safe_segment`](../Examples/ACCStoppingHold.lean#L40) 还要求表 4.1 的实际恒力解、正速度和全段加速度界，由此得到每个状态重新求解的可行性与唯一最优性。仅测量采样点加速度不足以调用。若 $G>b(0)$，可以缩短时长或为所选控制证明更紧的上界，参见[两种执行](../Tests/ACCStoppingHold.lean#L24)。
- **所有标量轨迹。** 初始 $w(0)\ge0$ 且量词覆盖所有满足给定加速度界和运动学的轨迹时，[SD-044](TheoremIndex.md#sd-044)给出充要条件。[独立下游](../integration/Downstream/IntegralDemo/StoppingMargin.lean#L98)在 $D=C=1$、初值 $(0,1/2)$ 得到 $h^2\le1/2$。改成初值 $(-1,1/2)$ 时，即使 $G=7/2$，所有允许轨迹在 $[0,1]$ 上仍安全。
- **重算控制。** [下游换力例](../integration/Downstream/IntegralDemo/StoppingMargin.lean#L71)在 $t=1/2$ 仍可制动，而旧输入的行值已为 $-1/2$。若继续保持至 $t=1$，合法输入集为空。参见[反例 80](Assumptions.md#stopping-hold-80)及[适用条件](Chapter4Coverage.md#stopping-hold)。

<a id="acc-cost"></a>

#### P2-09 · 将固定状态的最优性与整段代价比较分开

从总入口打开 `SafeAutonomyCBF.OptimalControl`。先给出共同的可行轨迹集合 $S$。用 $F_y(t)$ 表示每条轨迹自身的运行代价，$R_y(t)$ 表示将要减去的平移量。若 $x$ 已经最小化原积分，且每个竞争者的平移积分都与它相同，就能沿用该最小点。下面的例子直接在可行轨迹上检查条件。

```lean
module
import ILeanSafeAutonomyCBF

open Set MeasureTheory SafeAutonomyCBF.OptimalControl

example {X : Type*} {S : Set X} {x : X} {a b : ℝ} {F R : X → ℝ → ℝ}
    (hx : x ∈ S)
    (hf : ∀ y ∈ S, IntervalIntegrable (F y) volume a b)
    (hr : ∀ y ∈ S, IntervalIntegrable (R y) volume a b)
    (hm : IsMinOn (fun y ↦ ∫ t in a..b, F y t) S x)
    (he : ∀ y ∈ S, (∫ t in a..b, R y t) = ∫ t in a..b, R x t) :
    IsMinOn (fun y ↦ ∫ t in a..b, F y t - R y t) S x := by
  apply (isMinOn_integral_sub_iff hx hf hr).mpr
  intro y hy
  rw [he y hy, sub_self]
  exact sub_nonneg.mpr (isMinOn_iff.mp hm y hy)
```

| 目的 | 推荐接口及核查点 |
| --- | --- |
| 比较固定状态下的决策 | [`isMinOn_iff_of_shift`](TheoremIndex.md#ocp-026) 要求在同一可行集上验证同一常数。可参考[矩阵 QP 调用](../Examples/ACCCost.lean#L28)。 |
| 两条轨迹的平移积分不等 | 用 [`integral_sub_le_iff`](TheoremIndex.md#ocp-027) 计算精确差值。若要保住某个最小点，按上面例子的 [OCP-029](TheoremIndex.md#ocp-029) 检查每个竞争者的额外平移是否超过原代价差。 |
| 用逐点比较推出积分最优 | [`isMinOn_integral_of_pointwise`](TheoremIndex.md#ocp-030) 要求在每个时刻比较所有可行轨迹各自的值。在当前车辆状态重算 QP 只比较该状态的决策。 |
| 检查纯平方积分 | 先用 [OCP-031](TheoremIndex.md#ocp-031) 证可积。对正时长、连续信号，使用 [OCP-033](TheoremIndex.md#ocp-033) 判定零代价，或用 [OCP-034](TheoremIndex.md#ocp-034) 从初值非零推出严格正性。 |

[独立下游工程](../integration/Downstream/IntegralDemo/CostComparison.lean#L41)只依赖主库及下游自己的单积分器。对 $\dot x=u$、$x(0)=0$，从全部 OCP 可行输入中验证零输入最小化纯平方积分，再限制到 $u\in[0,1]$ 的恒定执行检验状态移项。[临界值](../integration/Downstream/IntegralDemo/CostComparison.lean#L123) $c=3$ 时所有恒定输入的平移后积分相等。$c>3$ 时零输入失去最优性。参阅[车辆实例](Chapter4Coverage.md#acc-cost)和[反例 81](Assumptions.md#acc-cost-81)。

<a id="research"></a>

## 二、组合已有结果，证明新定理

考虑一个研究问题。若同一个反馈同时满足 CBF 与 CLF 条件，能否从任意安全初值出发，找到一条始终安全且指数收敛到原点的全局解？

下面给出一组充分条件。除第一节的三个前提外，`hV` 给出 CLF 及其常数，`hd` 要求同一反馈在每个非负时刻、每个状态满足对应的下降约束，`hc` 提供闭环前向完备性，`hz` 指明初值安全。

注意 `hs` 和 `hd` 使用同一个控制律 `k`。分别找到一个安全控制器和一个稳定控制器，仍需证明有一个控制器能同时满足两类约束。若 QP 用正松弛量放宽了 CLF 约束，还要核查实际输入能否满足这里要求的无松弛下降条件。参见[有界输入反例](../Tests/Counterexamples/BoundedCLF.lean)。

完整证明见 [Examples/SafeAndConvergent.lean](../Examples/SafeAndConvergent.lean) 中的 `UsageExample.safe_and_convergent`。该文件只导入主库总入口。`import ILeanSafeAutonomyCBF` 提供基础定理，组合定理保留在示例中。在本仓库根目录构建主库后，可单独检查此文件。

```powershell
lake env lean -DwarningAsError=true Examples/SafeAndConvergent.lean
```

证明的关键是**把两条定理应用到同一条解上**。先用 `stable.exists_convergent_solution hc z` 取得全局解 $x$、指数界和收敛性。再用 `safe x hx hx0 t ht` 证明这条解在每个非负时刻都安全。若只分别证明存在一条安全解和一条收敛解，在尚未证明解唯一时，就不能断言两者是同一条解。

研究新控制方法时，可以沿用这种分解方式。先列出能直接调用的结论，再集中证明新增的条件。例如研究高阶约束时，若原始障碍函数在边界上满足 $L_g b=0$，就需要另行处理相对阶、递推初值和最高阶输入条件。具备独立复用价值的新成果可按[定理入库流程与验收标准](TheoremAdmission.md)纳入公共库，并在[索引](TheoremIndex.md#maintenance)中登记。

<a id="controller"></a>

## 三、验证具体控制器

取单积分器 $\dot x=u$，输入集为 $\mathbb R$，安全集为 $C=[0,\infty)$。选择

$$
b(x)=x,\qquad \alpha(s)=s,\qquad V(x)=x^2,\qquad u=-x.
$$

[Examples/SingleIntegrator.lean](../Examples/SingleIntegrator.lean) 在 `Examples.SingleIntegrator` 命名空间中定义系统和函数，并给出以下证明。

| 检验内容 | 本例的计算或证明 | 示例中的声明 |
| --- | --- | --- |
| CBF 与实际输入 | $u+x=0$，在安全集边界也成立。反馈为线性函数，满足所需正则性。 | `barrier`、`value`、`neg_safe_input`、`neg_feedback_safe` |
| CLF 与实际输入 | 取 $(c_1,c_2,c_3)=(1,1,2)$，有 $2xu+2x^2=0$。 | `quadratic_clf`、`neg_clf_input` |
| 全局解 | 对任意初值 $z$，显式解为 $x(t)=e^{-t}z$。 | `neg_feedback_complete` |
| 指数界 | 增益 $\sqrt{c_2/c_1}=1$，衰减率 $c_3/2=1$。 | `neg_feedback_stable` |

[Tests/Chapter2.lean](../Tests/Chapter2.lean) 导入两个示例模块，在 `integrator_safe_and_convergent` 中用上述证明调用第二节的组合定理。对任意 $z\ge 0$，存在一条满足 $x(0)=z$ 的全局闭环解，同时满足

$$
\forall t\ge 0,\quad x(t)\ge 0,\qquad
|x(t)|\le e^{-t}|z|,\qquad
\lim_{t\to\infty}x(t)=0.
$$

**换一个控制器会怎样？** 保持模型、$b$ 和 $V$ 不变，改用 $u=0$。安全集依然前向不变，但从 $z=1$ 出发的解始终为 1。此时 $2xu+2x^2=2>0$，无法提供 `hd`。`zero_input_safe` 证明了安全性，测试中的 `inf_only_counterexample` 证明对这条解找不到任何一组正增益和正衰减率使指数界成立。

在本仓库根目录运行 `lake test` 可以一次复核示例、调用测试和反例。它会构建主库，递归编译 `Examples/` 和 `Tests/`，将这两个目录的警告视为错误，并检查三组模块中所有声明的传递公理依赖。若要在仓库内的其他测试中复用这些结果，可按需导入 `Examples.SingleIntegrator`、`Examples.SafeAndConvergent` 或 `Examples.SampledIntegrator`。主库不导入示例或测试。

<a id="paper"></a>

## 四、为学术论文提供可复核的证明

一篇论文可以同时提供数学推导、Lean 证明和数值实验。为便于同行复核，建议将每条论文主张关联到相应证据。

| 材料 | 需要交代的内容 |
| --- | --- |
| 论文正文 | 定理编号、数学假设、量词、结论及证明思路。列明形式化版本额外采用的前提。 |
| Lean 项目 | 声明全名、源码位置、依赖库提交号、工具链、依赖清单、验证命令与公理依赖。 |
| 仿真与实验 | 模型参数、输入限幅、采样周期、初值、求解器设置、失败处理和复现实验所需的数据。 |

例如，若 Lean 只证明了“给定可行且满足正则性的反馈，闭环安全”，论文应单独交代反馈如何构造、可行性如何保持。复核时先用 `#check` 对照论文与 Lean 命题，再运行构建、`lake test` 和内核重放。需要列出特定声明的公理依赖时，可用 `#print axioms`。具体步骤见[验证命令与检查范围](TheoremAdmission.md#verify)。

<a id="engineering"></a>

## 五、结合 MATLAB、Python 和实际控制系统

Lean 检查形式化模型下的数学推断。MATLAB、Simulink 或 Python 可以实现控制器、运行闭环仿真并记录轨迹。将证明用于实际系统时，还需逐项建立模型、算法、程序和设备之间的对应关系。

| 环节 | 应核查的问题 |
| --- | --- |
| 连续反馈与采样执行 | 控制器多久更新一次？两次更新之间保持的输入能否持续满足约束？ |
| 优化问题与求解器 | 多条约束能否由同一输入满足？数值容差、超时、不可行或回退控制会怎样改变实际输入？ |
| 数学实数与程序计算 | 浮点误差、饱和、延迟和离散积分误差是否会消耗安全裕度？ |
| 模型与设备 | 传感误差、外部扰动和动力学建模误差是否落在证明采用的范围内？ |

以第三节为例。从 $x(0)=1$ 出发，若在初始时刻计算 $u=-1$ 并保持两秒，则第一段实际轨迹为 $x(t)=1-t$，所以 $x(3/2)=-1/2$。[反例十七](../Tests/Counterexamples/SampledData.lean#L123)已验证这一执行。工程使用时还要核对采样周期、执行延迟、模型误差和真实输入能否满足[保持安全判据](#sampled)的全部条件。

<a id="package"></a>

## 六、在独立研究项目中使用

研究人员可以为不同论文或应用建立独立的 Lean 项目，通过 Lake 共享本库。配置时区分三个名称。

| 用途 | 名称 |
| --- | --- |
| [Lake 依赖包名](../lakefile.toml) | `iLean_safeAutonomyCBF` |
| [Lean 总入口](../ILeanSafeAutonomyCBF.lean) | `ILeanSafeAutonomyCBF` |
| 公共声明的命名空间 | `SafeAutonomyCBF` |

<a id="public-dependency"></a>

### 1. 通过 HTTPS 引用公开仓库

**读取依赖**　[本仓库](https://github.com/luigi1gpt/iLean_safeAutonomyCBF)已公开。个人和下游 CI 可通过下方的 HTTPS 地址匿名拉取源码和标签，无需协作者权限或 GitHub 令牌。请勿在地址中写入凭据。参见 [GitHub 的仓库可见性说明](https://docs.github.com/en/repositories/creating-and-managing-repositories/about-repositories#about-repository-visibility)。

**写入上游**　推送到本仓库仍需身份验证和[相应的写入权限](https://docs.github.com/en/repositories/managing-your-repositorys-settings-and-features/repository-access-and-collaboration/permission-levels-for-a-personal-account-repository)。`master` 受[分支保护](https://docs.github.com/en/repositories/configuring-branches-and-merges-in-your-repository/managing-protected-branches/about-protected-branches)，本项目通过 PR 和 CI 合并变更。正式标签和 Release 由获授权的维护者按[发布流程](Release.md)另行创建。

| 需要复现的内容 | 下游 `rev` | 解析后的提交 |
| --- | --- | --- |
| [第 7 章正式版](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/releases/tag/v0.7.0)的 1592 条公开定理与引理，含第 2–6 章的 1156 条及[第 7 章](Chapter7Coverage.md)新增的 436 条 | `"v0.7.0"` | [`04728be`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/04728bed677428065fa6bb4cdd22fdf8a4e0caef) |
| [第 6 章正式版](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/releases/tag/v0.6.0)的 1156 条公开定理与引理，含第 2–5 章的 883 条及[第 6 章](Chapter6Coverage.md)新增的 273 条 | `"v0.6.0"` | [`cfd7f5f`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/cfd7f5fd37bd3139ad81dcf95246db8fccc0e0c5) |
| [第 5 章正式版](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/releases/tag/v0.5.0)的 883 条公开定理与引理，含第 2–4 章的 579 条及[第 5 章](Chapter5Coverage.md)新增的 304 条 | `"v0.5.0"` | [`1b80410`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/1b80410d2423545b8bee7b10859a8435a62dcf09) |
| [第 4 章正式版](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/releases/tag/v0.4.0)的 579 条公开定理与引理，含第 2、3 章接口及[第 4 章](Chapter4Coverage.md)新增的 197 条结果 | `"v0.4.0"` | [`2027c3f`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/2027c3f10c8523db4437c9fc71184c00d9484672) |
| [第 3 章正式版](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/releases/tag/v0.3.0)的 382 条公开定理与引理，包括第 2 章接口及 [`IntegralDemo`](#integral-demo) 所用的高阶定理 | `"v0.3.0"` | [`555f12d`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/555f12db485a0e396b8e9678a80b4ad92c444dc0) |
| [第 2 章正式版](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/releases/tag/v0.2.0)的 155 条公开定理与引理，包括第 2.5 节及[采样水箱](#tank-sampled)所用的接口 | `"v0.2.0"` | [`b9c2037`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/b9c20371d8313f1d5cbcdbe2fb20682b1b81d377) |
| 首发版的 23 条公开定理与引理，包括定理 2.1、2.2 和[组合证明](../Examples/SafeAndConvergent.lean)所用的结论 | `"v0.1.0"` | [`b2a4970`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/b2a4970ccb94db99be8af383ce5040413f3b1093) |
| 第 2 章 P2 整改完成时的历史快照 | `"5f1059484325c9cfd6cbd50758763903ee080710"` | [`5f10594`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/5f1059484325c9cfd6cbd50758763903ee080710) |
| [第 2 章最终复审](Chapter2Remediation.md#final-review)所用的历史快照 | `"91edd4980c509e8ee6bf5263a23c917f732d9078"` | [`91edd49`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/91edd4980c509e8ee6bf5263a23c917f732d9078) |
| [第 4 章最终复审](Chapter4Remediation.md#final-review)的 579 条公开定理与引理 | `"6f3184f6f27cce64229952a45ec11fbfea114b98"` | [`6f3184f`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/6f3184f6f27cce64229952a45ec11fbfea114b98) |
| [第 3 章最终复审](Chapter3Remediation.md#final-review)所用快照，含 382 条公开定理与引理 | `"a4645ac902df58bf9b321233ea7b6de544bf4aa8"` | [`a4645ac`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/a4645ac902df58bf9b321233ea7b6de544bf4aa8) |
| [第 5 章最终复审](Chapter5Remediation.md#final-review)的 883 条公开定理与引理 | `"9a9d00c78ce0a5682b7bbe96e141c13878a6cefd"` | [`9a9d00c`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/9a9d00c78ce0a5682b7bbe96e141c13878a6cefd) |
| [第 6 章最终复审](Chapter6Remediation.md#final-review)的 1156 条公开定理与引理 | `"271b703746604f3d5d997442a294748c5118d6ca"` | [`271b703`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/271b703746604f3d5d997442a294748c5118d6ca) |
| [第 7 章最终复审](Chapter7Remediation.md#final-review)的 1592 条公开定理与引理 | `"8838bfba1dafa26734e6f10ae37f4708d8a72ab6"` | [`8838bfb`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/8838bfba1dafa26734e6f10ae37f4708d8a72ab6) |

<a id="chapter7-snapshot"></a>

**复用第 7 章**　请固定 [`v0.7.0`](Release.md#v0-7-0)。从 `v0.6.0` 升级时，原有 1156 条公开声明的编号和类型指纹均保留。新增的 436 条包括 22 条模型匹配结论和 414 条事件触发控制结论。复验[一次制动后永久静止](#brake-tail)等算例时，请按[独立 Lake 工程](#downstream-examples)配置[同一标签下的示例](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/tree/v0.7.0/integration/Downstream)。

**复现第 7 章最终复审**　[复审报告](第7章_最终复审与版本发布条件核查_8838bfb.pdf)对应 [`8838bfb`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/8838bfba1dafa26734e6f10ae37f4708d8a72ab6)。该快照的 Lake 项目版本为 `0.6.0`，Lean 源码与 `v0.7.0` 相同，正式版另含[复审修订](Chapter7Remediation.md#final-review)。若要复验当时的文档和脚本，请将下方配置的 `rev` 改为 `"8838bfba1dafa26734e6f10ae37f4708d8a72ab6"`，使用[同一提交的示例](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/tree/8838bfba1dafa26734e6f10ae37f4708d8a72ab6/integration/Downstream)。按完整提交号引用时，更新后的锁文件中 `inputRev` 和 `rev` 均应为该提交号。

<a id="chapter6-snapshot"></a>

**复用第 6 章**　请固定 [`v0.6.0`](Release.md#v0-6-0)，使用[同一标签下的 60 个下游模块](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/tree/v0.6.0/integration/Downstream)。从 `v0.5.0` 升级时，原有 883 条公开声明的编号和类型指纹均保留。示例构建方法见[独立 Lake 工程](#downstream-examples)。

**复现第 6 章最终复审**　[复审报告](第6章_最终复审与版本发布条件核查_271b703.pdf)对应 [`271b703`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/271b703746604f3d5d997442a294748c5118d6ca)。如需复验当时的文档和脚本，可将下方配置的 `rev` 改为 `"271b703746604f3d5d997442a294748c5118d6ca"`，并使用[同一提交的示例](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/tree/271b703746604f3d5d997442a294748c5118d6ca/integration/Downstream)。正式版与该快照的 Lean 源码相同，另含[复审修订](Chapter6Remediation.md#final-review)。

<a id="chapter5-snapshot"></a>

**复用第 5 章**　请固定 [`v0.5.0`](Release.md#v0-5-0)，并选用[同一标签下的 36 个下游模块](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/tree/v0.5.0/integration/Downstream)。正式版保留复审快照的 Lean 源码，另含[最终复审修订](Chapter5Remediation.md#final-review)。

**复现审查基线**　[复审快照](第5章_最终复审与版本发布条件核查_9a9d00c.pdf)对应 [`9a9d00c`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/9a9d00c78ce0a5682b7bbe96e141c13878a6cefd)。将本节 Git 依赖的 `rev` 设为上表中的 40 位提交号，更新后核对锁文件中的 `inputRev` 和 `rev` 均等于该提交号。若要重放 36 个下游模块，请选用[同一提交的示例](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/tree/9a9d00c78ce0a5682b7bbe96e141c13878a6cefd/integration/Downstream)。

**复用第 4 章**　推荐固定 [`v0.4.0`](Release.md#v0-4-0)。[最终复审报告](第4章_最终复审与版本发布条件核查_6f3184f.pdf)核查了 `6f3184f`。正式版与该快照的 Lean 源码相同，另含[复审修订](Chapter4Remediation.md#final-review)。若需重现复审快照，可将 `rev` 设为上表中的完整提交号，更新后核对 `inputRev` 和 `rev` 均为这一提交。

**复现第 3 章发布时的结果**　固定 [`v0.3.0`](Release.md#v0-3-0)。复审快照 `a4645ac` 与正式版的 Lean 源码一致。正式版还包含[最终复审报告](第3章_最终复审与版本发布条件核查_a4645ac.pdf)和[五项说明修订](Chapter3Remediation.md#final-review)。

以上提交使用相同的 [Lean 工具链](../lean-toolchain) `leanprover/lean4:v4.37.0-rc2` 和 Mathlib `v4.37.0-rc2`。先核对下游项目的工具链和直接依赖的 Mathlib 版本。引用 `v0.7.0` 时，将以下配置加入下游项目的 `lakefile.toml`。

```toml
[[require]]
name = "iLean_safeAutonomyCBF"
git = "https://github.com/luigi1gpt/iLean_safeAutonomyCBF.git"
rev = "v0.7.0"
```

从旧版升级时，直接修改已有依赖的 `rev`。如需复现历史版本，改用表中相应的标签或完整提交号。然后在**下游项目根目录**解析依赖并构建主库。

```powershell
lake update iLean_safeAutonomyCBF
lake build ILeanSafeAutonomyCBF
```

在下游的 `lake-manifest.json` 中找到 `iLean_safeAutonomyCBF`，核对 `type` 为 `git`、`url` 与上文相同。按上述配置安装时，`inputRev` 应为 `v0.7.0`，`rev` 应为标签指向的完整提交号 [`04728bed677428065fa6bb4cdd22fdf8a4e0caef`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/04728bed677428065fa6bb4cdd22fdf8a4e0caef)。[附注标签对象](Release.md#v0-7-0)的编号为 `045bde5cd8fd714cd7cce8a19f3a05bb705b5b94`，只用于核对标签本身。

在自己的 Lean 模块中写入 `import ILeanSafeAutonomyCBF`，即可按[第一节](#reuse)查询和调用全部 1592 条公开定理与引理。然后运行下游项目的 `lake build`。

总入口不导出示例和测试。调用 `Tank` 或 `IntegralDemo` 时，请[单独配置下游示例](#downstream-examples)。复验导入 `Examples` 或 `Tests` 的片段时，可在[同一标签的源码仓库](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/tree/v0.7.0)中运行 `lake build Checks`。若要复核第二节的组合证明，可把[首发版 SafeAndConvergent.lean](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/blob/b2a4970ccb94db99be8af383ce5040413f3b1093/Examples/SafeAndConvergent.lean) 复制到下游项目根目录，运行 `lake env lean -DwarningAsError=true SafeAndConvergent.lean`。

若两个仓库位于同一父目录，联调时可将 `git` 和 `rev` 两行一起换成 `path = "../iLean_safeAutonomyCBF"`。切换依赖来源后重新运行 `lake update iLean_safeAutonomyCBF`。本地路径使用当前工作区的源码，验证公开标签时请恢复 `git` 和 `rev` 并重新核对锁文件。论文归档时请记录实际使用的提交号，保存 `lean-toolchain` 和 `lake-manifest.json`。

<a id="replay-choice"></a>

### 同一初态存在多个最优输入时，如何使用标签

导入 `ILeanSafeAutonomyCBF.Learning.ReplayChoice` 或总入口。以下接口位于 `SafeAutonomyCBF.Learning.Online`。先固定系统、时钟、参数、旧模型及判定深度。旧模型 `none` 表示原问题，`some C` 表示加上学习行的增广问题。

| 使用目标 | 接口与条件 |
| --- | --- |
| 询问是否存在一条成功的原始路径 | `O.HasQPPath θ n x`。一条负记录无法排除其他路径，见[反例 102](Assumptions.md#choice-102)。 |
| 审核某个确定选择器 | 用 `O.ReplayLabel θ n old x (Online.useInput pick) ℓ q`。固定 `pick : ℕ → E → U`，另证被选输入来自原点问题的最优决策。 |
| 同时保留所有最优决策 | `Online.replayLabel_any_iff` 与原 `feedbackLabel` 双向转换。比较不同记录时提供 `UniqueReplayInputs`。 |
| 需要每个样本都有记录 | 正深度下可用 `CanAdvance`。不限制选解时，[canAdvance_of_compact](TheoremIndex.md#learn-125) 要求输入集紧、代价连续，每个可达非末步的每个最优输入均有闭段解。指定选择器时另证其选到最优输入且有对应解。 |
| 核验同批同状态的两个标识 | [recorded_agree](TheoremIndex.md#learn-124) 要求两个标识均在保留集内，同一协议下的标签均服从共同规则，且可达前缀满足 `UniqueReplayInputs`。使用 `useInput pick` 时可直接用 [LEARN-119](TheoremIndex.md#learn-119)。 |

以下调用直接使用[独立下游的证明](../integration/Downstream/IntegralDemo/ReplayChoice.lean#L41)中的假设。给定静止证书 `h`、正深度 `hn`，`advance h n` 与 `inputs h n` 分别证明可延拓和物理输入唯一。对原始、增广两类记录均可提取唯一结果。

```lean
obtain ⟨out, ho, hu⟩ := (advance h n).existsUnique (inputs h n) hn
exact ⟨out, ho.feedbackLabel, fun z hz ↦ hu z (Online.replayLabel_any_iff.mpr hz)⟩
```

若只需比较两条已有记录，用 [feedbackLabel_unique](TheoremIndex.md#learn-122)，无需先证明任何记录存在。若要断言“不存在正路径，因此一定能取得负记录”，请检查[完整条件](TheoremIndex.md#learn-128)。选择器在首步没有选到最优输入、极小值未取到、常输入解无法覆盖保持段，都可能导致没有可用标签。

<a id="regular-depth"></a>

### 判断规则障碍能否用一次 QP 代表整个窗口

导入 `ILeanSafeAutonomyCBF.Learning.RegularDepth` 或总入口。固定同一个 `O`、参数 `θ`、障碍 `j` 以及物理可行的比较域 `D`。给定 `h : O.IsRegularObstacle θ j D`，可由 `Online.labelDepth_one_iff.mpr h` 得到采样许可。若要把单步正标签解释成完整正路径，请先证明 `O.OneStepReliable θ j D`。

| 已有证据 | Lean 调用 |
| --- | --- |
| 域内一点 `hx : x ∈ D` 和完整见证 `hp : (O.isolated j).HasQPPath θ O.steps x` | `h.oneStepReliable_of_witness hx hp` |
| 所有起点的首个 QP 均不可行 | 先用 `Online.hasQPPath_one_iff` 逐点排除一步正路径，记为 `fails`。使用 `h.oneStepReliable_iff.mpr (.inr fails)`。 |
| 已知域内一点首步通过 `ho`，想将全域问题化成该点的完整判定 | `(h.oneStepReliable_iff_of_one hx ho).mpr` 接收该点的完整正见证，反向用 `.mp`。 |
| 已证全域可靠 `hr`，且该点首步通过 | `(hr x hx).mp ho` 给出完整正路径。没有规则性时也可以用 `Online.oneStepReliable_iff_no_false_positive` 直接证明可靠性。 |
| 需要把首步不可行转成一次真实负记录 | 对同一孤立问题证明可延拓 `ha` 与物理输入唯一 `hu`，再用 `(hr.negative_iff hx h.2.1 ha hu).mpr`。 |

[独立下游](../integration/Downstream/IntegralDemo/RegularDepth.lean)可用 `lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.RegularDepth` 检查。[无漂移积分器](../integration/Downstream/IntegralDemo/RegularDepth.lean#L61)在 $[0,\infty)$ 上从边界已有记录取得 60 次判定的正见证。[带漂移的积分器](../integration/Downstream/IntegralDemo/RegularDepth.lean#L83)在半秒内保持物理可行，采样周期为 $1/120$ 秒，在 $[1/2,3/4]$ 上[首步全失败](../integration/Downstream/IntegralDemo/RegularDepth.lean#L104)且[能取得负记录](../integration/Downstream/IntegralDemo/RegularDepth.lean#L117)。两种情形都能缩短判定。

**常见误用。** 仅有 `h`、一个物理可行控制或一条单步正记录都不够。参见[反例 103](Assumptions.md#depth-103)。从一次失败观测排除其他正回放时，仍需核对[选解语义](#replay-choice)。

<a id="stopping-rate"></a>

### 从调用次数判断样本失败率与模型可用性

导入 `ILeanSafeAutonomyCBF.Learning.StoppingRate` 或总入口，打开 `SafeAutonomyCBF.Learning.Feedback`。在批次 `b` 上，`b.HasRate r` 沿用原书的 $F/Q$，`b.HasSampleRate f` 表示保留样本中失败的比例 $F/N$。两者都要求各自的分母为正。首个无解的 QP 也计入调用数，同一编号至多记一次失败。

1. **核对记录。** 给出 `rec : P.Recorded old b` 和 `hne : b.rows.Nonempty`。由 `rec.rejected_iff` 确认退样原因。统一深度 `H` 为正，每个保留编号都具有相同问题的真实反馈记录 `labels` 时，令 `hd := Batch.atDepth_of_feedbackLabel hH labels`。参见[从协议提取记录](../integration/Downstream/IntegralDemo/StoppingRate.lean#L95)。
2. **读取计数。** `b.report H` 返回抽样数 `draws`、退样数 `rejected`、保留数 `retained`、失败数 `failed`、总调用数 `queries`、深度 `depth`、原书比例 `perCall`、样本率 `perSample`。零深度、无保留样本或无调用时返回 `none`。使用 `rec.report_spec hne hd` 将所有字段与原始记录对应。只读取报告不能验证深度和退样的正当性。[四抽两退示例](../Tests/StoppingRate.lean#L23)得到 $1/3$ 和 $1/2$。
3. **选择阈值。** 已有 `hr : b.HasRate r`、`hf : b.HasSampleRate f` 时，`hd.rate_bounds hr hf` 给出两侧界。需要固定阈值时，以 `δ / (H : ℝ)` 检查 `Stops`，由 `hd.sample_lt_of_stops hf hs` 得到 $f<\delta$。若能使用已知计数，则用 `(Batch.stops_rescaled_iff hf hr.1).mp hs`，此处 `hs` 的阈值为 $\delta N/Q$。两种判定在各自阈值处均不停止。
4. **读取模型。** 若 `run : P.Run model data n`，`run.has_model_iff` 给出当前模型存在与 `0 < n` 等价。要同时证明已有模型且达到样本目标，请使用 `run.model_and_sample hn hd he`，其中 `hn : 0 < n`，`hd` 针对终止批次 `data n`，且 `he : P.ε ≤ δ / (H : ℝ)`。模型取 `model n`，终止轮后的 `model (n+1)` 不受约束。[一次更新算例](../Tests/StoppingRate.lean#L104)与[首轮停止反例](Assumptions.md#rate-104)给出两种情况。

可在项目根目录运行 `lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.StoppingRate`。下游积分器使用同一带漂移系统的[成功样本](../integration/Downstream/IntegralDemo/StoppingRate.lean#L30)与[首步失败样本](../integration/Downstream/IntegralDemo/StoppingRate.lean#L63)，得到 $N=2,F=1,Q=61$。此时 $r=1/61$ 而 $f=1/2$，达到[理论下界](../integration/Downstream/IntegralDemo/StoppingRate.lean#L106)。在目标 2% 下，[原阈值满足、固定修正阈值不满足](../integration/Downstream/IntegralDemo/StoppingRate.lean#L118)。另一个[使用增广约束的正例](../integration/Downstream/IntegralDemo/StoppingRate.lean#L131)通过修正阈值。两种比例都只描述本批保留样本。

<a id="augmented-hold"></a>

### 增广 QP 的输入能安全保持多长时间

导入 `ILeanSafeAutonomyCBF.Learning.AugmentedHold` 或总入口，打开 `SafeAutonomyCBF.Learning`。固定 `O : Online P E U J`、参数 `θ` 与分类器 `C`。先确认要检查的是 `O.augmented θ C` 的最优决策。下表按已有的证据选择入口。

| 手头证据 | 直接调用 | 能提取的结果 |
| --- | --- | --- |
| 已知单段解和两组裕量 `hm` | `hm.next` [调用示例](../Tests/AugmentedHold.lean#L149) | 段末仍在学习核心，允许重新选择下一控制。 |
| 已给出最优窗口 `h` 和每段裕量 | `h.certify` [调用示例](../Tests/AugmentedHold.lean#L158) | 一条实际轨迹的闭段安全和全部采样点的取优保证。 |
| 有 `SafeAdvance` 和最优前缀或窗口 | [`h.next_of_advance`](TheoremIndex.md#learn-160) 或 [`h.certify_of_advance`](TheoremIndex.md#learn-161) | 前缀末端可行且可取优，或任意完整窗口都有安全证书。 |
| 只知道初值与局部延拓条件 | `Online.exists_augmented_safe` [调用示例](../integration/Downstream/IntegralDemo/AugmentedHold.lean#L69) | 构造实际最优窗口及其证书。 |

**准备条件。** 使用 [`Online.holdMargin_of_speed`](TheoremIndex.md#learn-155) 时，为各行分别提供位移界、单侧损失界和起点储备。`CoreWitness` 要求同一个允许输入同时满足所有学习行与物理行。`SafeAdvance` 中的 `D i` 可限制每个采样时刻需检查的状态域。若只核验指定选解，请走已有窗口路径。[完整假设](Chapter5Coverage.md#augmented-hold)包括各路径所需的初值、正则性和取优条件。

**读取证书。** `obtain ⟨r, h, hs⟩ := ...` 后，`h.optimal i hi` 和 `h.ode i hi` 需要 `i < O.steps`。`hs.safe t ht` 和 `hs.core t ht` 对闭区间上任意时刻成立。`hs.feasible i hi` 和 `hs.optimum i hi` 只需 `i ≤ O.steps`，所以 `hs.optimum O.steps le_rfl` 就给出终点最优解存在。终点的 `r.z O.steps` 本身未被要求取到最优。要执行下一段还须证明相应的保持条件。

**复现。** 运行 `lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.AugmentedHold`。[独立积分器](../integration/Downstream/IntegralDemo/AugmentedHold.lean#L43)用 $D_i=\{0\}$ 检查边界静止解，零损失允许零裕量。[下游结论](../integration/Downstream/IntegralDemo/AugmentedHold.lean#L95)同时提取 60 段连续安全与 61 个采样点的可行性及最优值可达性。对运动情形可参考[两段算例](../Tests/AugmentedHold.lean#L165)及[反例 105](Assumptions.md#hold-105)。

<a id="score-derivative"></a>

### 怎样确认式 (5.12) 使用的是真实评分的导数

用 `import ILeanSafeAutonomyCBF` 并打开 `SafeAutonomyCBF.Learning`。若按需导入，网格与导数传递使用 `ILeanSafeAutonomyCBF.Learning.ScoreDerivative`，实参数连续事件使用 `ILeanSafeAutonomyCBF.Learning.TransverseEvent`。

**先确定观测。** 对 `A : Offline P`，`A.RealizesNear D p` 表示在参数 $p$ 的某个邻域内，函数 `D` 始终返回 `A.observe` 的真实首触评分。它只检查观测。若要返回可行的搜索结果，还需核对参数域和在线试验成功，参见 `A.Verified`。

| 情形 | 调用方式与示例 |
| --- | --- |
| 网格首触索引在邻域内固定 | [`Offline.realizesNear_grid`](TheoremIndex.md#learn-172) 需要网格稳定、指定行持续取等及更早各行连续且非零。见[索引 1](../Tests/ActivationScore.lean#L109)和[索引 0](../integration/Downstream/IntegralDemo/ActivationScore.lean#L23)。 |
| 连续时刻的内部横截事件 | 用[紧前缀条件](TheoremIndex.md#learn-173)或直接证明 `EarlierFree`，再构造 `Observation.Transverse`。调用 `h.score_branch hm` 得到评分分支、参考点导数及邻域内的实际评分证据。见[真实积分轨迹](../Tests/TransverseEvent.lean#L122)。 |
| 已有两个真实局部实现 `h` 和 `g` | 若 `hg` 证明第二个实现的导数，则 `h.hasFDerivAt g hg` 将其传给第一个实现。`h.along_flow g hg hf ht` 对[参数流](../Tests/ActivationScore.lean#L148)求导，`h.exactGuided_iff g` 可在[精确方向最优化](../integration/Downstream/IntegralDemo/ActivationScore.lean#L41)中换用另一实现。 |
| 窗口端点或输入切换 | 先核对[左右极限与实际输入](../Tests/Counterexamples/ActivationScore.lean#L242)。只有单侧证据时使用 `HasDerivWithinAt`。见[区间端点](../Tests/ActivationScore.lean#L100)。 |
| 没有首触或仅有代理目标 | 无评分时用 `Offline.not_realizesNear`。代理斜率只能用于估计，若要解释为真实导数，需要另外证明它与真实评分的局部关系。 |

**独立下游复现。** 在项目根目录运行 `lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.ActivationScore`。边界上的静止最优试验评分恒为 0。取代理目标 $G(q)=q-1$，在 $q=1$ 处两者同值，但[代理导数为 1，真实导数为 0](../integration/Downstream/IntegralDemo/ActivationScore.lean#L50)。把初态和目标改为 1 后，零输入依然能完成试验，正增益下残差严格为正，[两种观测均无评分](../integration/Downstream/IntegralDemo/ActivationScore.lean#L94)。

<a id="search-priority"></a>

### 在算法 1 中区分停止、跳过和回退

如果只关心已验起点经过有限搜索后仍然有效且评分不增，可继续使用 `Search.Run.verified`。若还要核实零割线优先停机，请导入 `ILeanSafeAutonomyCBF.Learning.SearchPriority`，逐轮给出 `UsesSecants` 和 `StrictRun`。要核对真实 SP1 的失败原因，再导入 `ILeanSafeAutonomyCBF.Learning.ReplayDiagnosis`。两者均由总入口导出。

| 已有证据 | 可直接调用 |
| --- | --- |
| 记录轴、扰动和估计的契约 `m` | `m.none_iff` 解释全缺，`m.components live` 提取真实割线。已知轴能区分线性泛函时，用 `m.flat_iff live total` 检验全零。 |
| 严格运行 `hr`，正预算且估计为 `some 0` | `hr.zero_result flat` 给出参数与评分对不变。估计缺失时改用 `Search.missing_iff` 转到余下轮次。 |
| 带分起点证据 `hx`，或起点全局最优证据 `hb` | `hr.verified hx` 给出已验结果和评分界。`hr.preserve_best hb` 保留最优值。`hr.toRun` 可直接传给已有在线回放定理。 |
| 正负平衡的训练和测试样本、已验起点与严格运行 | 构成 [`Search.AlgorithmOne`](../ILeanSafeAutonomyCBF/Learning/SearchPriority.lean#L216)，如[两组样本的实测案例](../Tests/SearchRetry.lean#L136)，直接用 `h.verified`。是否拟合给定样本需要另证。 |
| 回放不成功或没有评分 | `Online.diagnosis_exists` 给出分类。用 `Online.retry_iff` 判定回退门槛，只有 `Online.diagnosis_qp_iff` 的无解分支提供必要 QP 不可行证据。 |

**独立下游复现。** 在根目录运行 `lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.SearchPriority`。令初始增益 $p>0$，初始评分为 0。预算为 2 时，扰动 $-p$ 使增益降至 0，未通过筛选，[消耗一轮](../integration/Downstream/IntegralDemo/SearchPriority.lean#L36)。预算为 1 时，扰动 $p$ 到达 $2p$，取得真实评分 0，故[零割线触发停止](../integration/Downstream/IntegralDemo/SearchPriority.lean#L56)。[同时得到原在线可行性与物理安全](../integration/Downstream/IntegralDemo/SearchPriority.lean#L67)。在这个模型中所有正预算的结果都[存在且唯一](../integration/Downstream/IntegralDemo/SearchPriority.lean#L90)。一般非零估计可能对应多个最优方向。

[严格更新与拒绝](../Tests/SearchRetry.lean) · [九种诊断](../Tests/ReplayDiagnosis.lean) · [旧接口反例 107](Assumptions.md#priority-107) · [分支顺序和证明范围](Chapter5Coverage.md#search-priority)

<a id="power-regularity"></a>

### 从参数筛选到沿解求导

总入口 `import ILeanSafeAutonomyCBF` 可直接使用下列声明。按需导入时，`ILeanSafeAutonomyCBF.Learning.PowerChain` 包含 `PowerSmooth`；保持段和式 (5.21) 的变化率判据由 `ILeanSafeAutonomyCBF.Learning.RowDerivative` 提供。

| 已有证据 | 调用及所得结论 |
| --- | --- |
| 已知尺度非零、指数为正，需要在零点求导 | [`differentiableAt_powerGain_zero_iff`](TheoremIndex.md#learn-205)把可微性转成 $q\ge1$。更高阶时根据实参、指数及目标阶数调用 [`contDiffAt_powerGain`](TheoremIndex.md#learn-203)。 |
| 输出、漂移和增益的局部光滑性 | 一般增益用 [`hocbfPsi_contDiffAt`](TheoremIndex.md#learn-206)。幂增益可先证明 `hg : O.PowerCondition θ j y`，再用 `hg.differentiableAt hb hf hi`。 |
| 已验参数 `hv : O.Valid θ` 且阶数至多为二 | `hv.regular_of_le_two hm hb hf hl`。仍需给出输出、漂移光滑性和低阶输入项消失。 |
| 更高阶，或要单独研究筛选域外的实验参数 | 以非负尺度、输出、漂移、逐层幂次和低阶输入证据调用 [`Online.regular_of_power`](TheoremIndex.md#learn-209)。取得的 `Regular` 不含 `Valid`。 |
| `hs : O.Solves θ r` 与 `hr : O.Regular θ r` | `hs.hasDerivWithinAt_value hr j hn ht` 给出本保持段最后被求导层的变化率。若需连续安全，仍需逐段核对非负行并使用 `hs.safe_of_rows hr`。 |
| `h : C.Regular S`，且有真实控制解 | `h.mem_inputs_iff_rate j hx ht ht0 hu` 在当前时刻把式 (5.21) 化成允许输入及导数不等式。在非退化闭区间可取 `hu := uniqueDiffOn_Icc hT _ ht`。 |

**独立下游复现。** 运行 `lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.PowerRegularity`。对一阶积分器的静止试验，[从合法参数构造正则证书](../integration/Downstream/IntegralDemo/PowerRegularity.lean#L24)，直接证明[边界导数为零](../integration/Downstream/IntegralDemo/PowerRegularity.lean#L32)。二阶模型中，沿路径的第一层为 $t$，[展开行对应的成员判据](../integration/Downstream/IntegralDemo/PowerRegularity.lean#L64)化为 $0\le1+t$。两个调用都允许从闭区间内部取端点导数。

在[三项联合调用](../integration/Downstream/IntegralDemo/PowerRegularity.lean#L42)中，正增益 $p$ 的首次扰动落到 0，下一轮扰动到 $2p$，严格搜索最终返回 $(p,0)$。评分关于参数的导数由真实局部实现推出。物理输出关于时间的导数由返回增益的正则性和实际最优保持推出。两者均为零，证明所用的自变量与假设各不相同。

碰到奇异点时，先查[反例 108](Assumptions.md#power-108)。[机器人算例](../Tests/RobotPower.lean#L220)提供另一种边界，试验本身通过保持段求解与安全检查，但不满足 `Online.offline` 所要求的统一参数筛选。

<a id="global-restarts"></a>

### 从定理 5.1 取得可重启的二阶全局轨迹

独立下游的[模型](../integration/Downstream/IntegralDemo/PositivePlant.lean)仅从 `ILeanSafeAutonomyCBF` 总入口取得主库声明。[调用文件](../integration/Downstream/IntegralDemo/SecondOrderRestarts.lean)另行定义物理 OCP。要核对该实例，可在仓库根目录执行

```sh
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.SecondOrderRestarts
```

先固定 $T>0$。对任意初态 $(q,v)$，用初值约束和一条显式零输入轨迹证明 `feasible_iff`。以 $H=q$ 分类，得到 `exact_region`。由 $\psi_1=e^v$ 证明 `higher`，由 $e^v(1+u)>0$ 证明 `joint`。二者都没有使用下一次计划的可行性。下游由此直接调用 LEARN-067，核心代码如下。

```lean
theorem invariant :
    IsFeasibilityForwardInvariant (S.closedLoop k) (problem T hT).feasibleStarts :=
  regular.forwardInvariant_of_exact (exact_region T hT) (fun z _ ↦ higher z)
    (fun x _ _ t _ ↦ joint t (x t))
```

接着依据所需的返回值选用接口。

| 已有条件 | 调用 | 可取出的事实 |
| --- | --- | --- |
| 给定全局解以及 $q(0)\ge0$ | [`restarts`](../integration/Downstream/IntegralDemo/SecondOrderRestarts.lean#L65) 使用 `OCP.feasibilityForwardInvariant_iff` | 对任意 $t\ge0$ 取得新的状态轨迹和输入。计划时长固定为原 $T$。 |
| 要按已知闭式解检查 | [`along_path`](../integration/Downstream/IntegralDemo/SecondOrderRestarts.lean#L73) | 在同一条显式解上取出两层初值和每次重启计划。 |
| 从任意可行起点开始，已知全局解存在 | [`run`](../integration/Downstream/IntegralDemo/SecondOrderRestarts.lean#L83) 使用 [LEARN-218](TheoremIndex.md#learn-218) | 解、初态等式、各时刻的两层不等式和重启见证。这里用 `complete.onSet`，实际只需域内有解。 |
| 只有从各核心状态出发的统一正时长解段，段上满足学习行 | [`run_from_segments`](../integration/Downstream/IntegralDemo/SecondOrderRestarts.lean#L114) 使用 [LEARN-219](TheoremIndex.md#learn-219) | 从闭段构造一条全局解。每个时刻保留整个高阶核心、共同输入和同长度的物理计划。 |

两条存在性证明共用[显式公式在指定时间集上的求导结果](../integration/Downstream/IntegralDemo/PositivePlant.lean#L163)。直接路线取时间集为整个非负半轴。拼接路线分别在 $[0,T]$ 上验证物理计划、在 $[0,\delta]$ 上验证局部动力学，再[平移到任意起始时刻](../integration/Downstream/IntegralDemo/SecondOrderRestarts.lean#L104)。后一条路线不调用模型的全局解存在定理。

例如在下游作用域内，已知 `hz : 0 ≤ z.1` 和 `ht : 0 ≤ t`，可以分两步拆出见证。

```lean
obtain ⟨x, hx, h0, hall⟩ := run T hT z hz
obtain ⟨hq, hψ, y, u, hplan⟩ := hall t ht
```

`x` 在取时刻之前选定。`y`、`u` 和 `hplan` 则属于从 `x t` 重新开始的计划。若只需给定起点集上的存在判据，可直接使用 [FEAS-120](TheoremIndex.md#feas-120) 或 [FEAS-121](TheoremIndex.md#feas-121)。[反例 109](Assumptions.md#escape-109)说明只给出 `invariant` 时为何还不能提取 `x`。

<a id="continuous-labels"></a>

### 如何判断精确标签能否由连续分数实现

先固定要比较的状态集合 $\Omega$。`FitsStates z H F Ω` 表示对每个 $x\in\Omega$，$H(z(x))\ge0$ 当且仅当 $F(x)$ 成立。零分也接受。若使用恒等特征，可以从闭性构造连续分数，也能从给定的精确分数推出相对闭性。

```lean
import ILeanSafeAutonomyCBF

open Set SafeAutonomyCBF.Learning

example {D : Set ℝ} (hD : IsClosed D) :
    ∃ H : ℝ → ℝ, Continuous H ∧ FitsStates id H (· ∈ D) univ :=
  exists_continuous_fitsStates_id_iff.mpr hD

example {D Ω : Set ℝ} {H : ℝ → ℝ} (hc : Continuous H)
    (h : FitsStates id H (· ∈ D) Ω) :
    IsClosed ((Subtype.val : Ω → ℝ) ⁻¹' D) :=
  exists_continuous_fitsStates_id_on_iff.mp ⟨H, hc, h⟩
```

[全域判据](TheoremIndex.md#learn-227)和[受限域判据](TheoremIndex.md#learn-228)都给出定义在整个状态空间上的分数。区别在于需要匹配哪些点。[反例 110](Assumptions.md#half-open-110) 的目标 $[0,1)$ 在 $\Omega=(-\infty,1)$ 上可以直接用 $H(x)=x$。若比较 $x=1$，这个分数会误收该点。只要比较域包含 $[0,1]$，就无法用连续复合分数精确分类。

**独立下游。** 在仓库根目录执行以下命令，可通过本地路径依赖验证[完整示例](../integration/Downstream/IntegralDemo/ContinuousLabels.lean)。

```powershell
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.ContinuousLabels
```

沿用 [P2-04 的二阶物理问题](#global-restarts)。对任意规划时长 $T>0$，可行标签都是 $q\ge0$。固定这一标签，只改变观察方式。

| 特征 | 已验证的结论 |
|---|---|
| [完整状态](../integration/Downstream/IntegralDemo/ContinuousLabels.lean#L26) | 从 `Regular` 和 `Exact` 得到物理域闭，再由恒等特征判据构造连续分数。 |
| [位置 $q$](../integration/Downstream/IntegralDemo/ContinuousLabels.lean#L35) | $H(q)=q$ 即可。任一连续精确分数均有 $H(0)=0$，且[可取 1-Lipschitz 分数](../integration/Downstream/IntegralDemo/ContinuousLabels.lean#L53)。 |
| [速度 $v$](../integration/Downstream/IntegralDemo/ContinuousLabels.lean#L65) | $(0,0)$ 与 $(-1,0)$ 的特征相同而标签相反。即使允许分数不连续，也无法精确分类。 |
| [光滑的二维特征](../integration/Downstream/IntegralDemo/ContinuousLabels.lean#L74) | $z(q,v)=((q+1)e^v,q(q+1))$。按 $w_1>0$ 且 $w_2\ge0$ 可精确判定，但不存在特征空间上的连续精确分数。 |

最后一行可用[一般判据](TheoremIndex.md#learn-226)定位问题。对每个 $r>0$，可行点 $(0,\log r)$ 的特征是 $(r,0)$。其极限 $(0,0)$ 恰好是不可行点 $(-1,0)$ 的特征。[下游证明](../integration/Downstream/IntegralDemo/ContinuousLabels.lean#L119)展示了如何用这一极限排除所有连续分数。若下一步需要求 Lie 导数，仍须独立检查可微性、相对阶与可行输入，参见[保守内域检验](Chapter5Coverage.md#continuous-labels)。

<a id="joint-restarts"></a>

### 如何从同一状态重启多行物理计划

将全部物理行写成 `b : J → E → ℝ`。一次重启可以选择一个新的控制函数。该函数和它产生的轨迹必须在整个闭段上同时满足全部物理行。

| 需要解决的问题 | 可用接口 |
|---|---|
| 已有轨迹和输入 | [`S.RowsPlan b T z x u`](../ILeanSafeAutonomyCBF/Feasibility/Family.lean#L28) 同时检查 `x 0 = z`、经典解、输入域和全部行。 |
| 仅要求存在共同计划 | [`S.RowsFeasible b T z`](../ILeanSafeAutonomyCBF/Feasibility/Family.lean#L33) 对同一对 `x,u` 取存在量词。直接调用时传入正时长。 |
| 要沿用经典 OCP 定理 | 对有限族和 `hb : ∀ j, ContDiff ℝ 1 (b j)`，使用 [`P.withRows b hb`](../ILeanSafeAutonomyCBF/Feasibility/RowBridge.lean#L55)。需保留的旧行也要放入 `b`。 |
| 只需执行原计划剩余部分 | 对 `hp : S.RowsPlan b T z x u` 和 `ha : a ∈ Set.Icc 0 T`，调用 [`hp.suffix ha`](TheoremIndex.md#feas-124)。其时长为 $T-a$。要从 `x a` 重启完整 $T$，需再证明 `S.RowsFeasible b T (x a)`。 |
| 轨迹由多段拼接 | [`PiecewiseAdmissible.rowsPlan_iff`](TheoremIndex.md#feas-128) 还要检查各物理行和切换速度。输入可不同，状态左右速度必须一致。 |

**联合调用示例。** 下面的代码只导入总入口。物理行的指标 `J` 和学习分数的指标 `K` 可以不同。假设学习分数精确分类的是联合物理域，并分别给出各层初值、沿解的共同输入以及域内全局解存在性。由 P2-05 得到闭性，由 P2-04 取得实际运行，最后用 P2-06 保留每次重启的同一对见证。

```lean
import ILeanSafeAutonomyCBF

open SafeAutonomyCBF SafeAutonomyCBF.Learning

variable {E U J K ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [Fintype J]
  (P : OCP E U ι) (b : J → E → ℝ) (hb : ∀ j, ContDiff ℝ 1 (b j))
  {C : StateClassifier E K} {k : ℝ × E → U}

example (hr : C.Regular P.sys) (he : C.Exact (P.withRows b hb).feasibleStarts)
    (hi : ∀ z ∈ (P.withRows b hb).feasibleStarts, ∀ j i, 0 < i → i < C.order j →
      0 ≤ P.sys.autonomousPsi (C.H j) (C.gain j) i z)
    (hu : ∀ y, IsSolution (P.sys.closedLoop k) y →
      y 0 ∈ (P.withRows b hb).feasibleStarts →
      ∀ s ≥ 0, k (s, y s) ∈ C.jointInputs P.sys (y s))
    (hc : IsForwardCompleteOn (P.sys.closedLoop k) (P.withRows b hb).feasibleStarts)
    {z : E} (hz : P.sys.RowsFeasible b P.T z) :
    IsClosed (P.withRows b hb).feasibleStarts ∧
    ∃ x, IsSolution (P.sys.closedLoop k) x ∧ x 0 = z ∧
      ∀ t ≥ 0, ∃ y u, P.sys.RowsPlan b P.T (x t) y u := by
  refine ⟨hr.isClosed_of_exact he, ?_⟩
  obtain ⟨x, hx, h0, hruns⟩ := hr.exists_restarts_of_exact
    (P := P.withRows b hb) (k := k) he hi hu hc ((P.mem_withRows_iff b hb z).mpr hz)
  refine ⟨x, hx, h0, ?_⟩
  intro t ht
  obtain ⟨_, _, y, u, hp⟩ := hruns t ht
  exact ⟨y, u, (P.withRows_feasible_iff b hb (x t) y u).mp hp⟩
```

**可直接构建的正例。** 在仓库根目录执行

```powershell
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.RowRestarts
lake build Tests.RobotRows Tests.RowBridge Tests.Counterexamples.JointHorizon
```

1. [独立下游二阶系统](../integration/Downstream/IntegralDemo/RowRestarts.lean#L61)沿用 $\dot q=e^v-q,\ \dot v=u$。对任意 $T>0$，增加 $v\ge0$ 后，联合域恰为非负象限。[连续精确分数存在](../integration/Downstream/IntegralDemo/RowRestarts.lean#L66)，但编码输出的梯度在象限内为零。对零反馈先用原有重启结论保持位置非负，再用速度恒定保持第二行。[最终调用](../integration/Downstream/IntegralDemo/RowRestarts.lean#L109)从每个象限内初态提取一条全局轨迹，并在每一时刻取得共同计划和对应的经典 OCP 证据。
2. [双圆盘机器人](../Tests/RobotRows.lean#L26)用两条平方距离约束与 $0\le v\le2$ 的上下界共四行。原有 `good` 和 `bad` 均物理可行。对 `bad` 的[制动轨迹](../Tests/RobotRows.lean#L77)，在任意 $a\ge0$ 同时平移状态和输入，验证新的完整六秒闭段。此处只比较物理约束。没有把到达目标、60 拍最优控制或 HOCBF 求导作为重启条件。

若程序把“继续执行剩余部分”当作“完成一次新规划”，可用[反例 111](Assumptions.md#joint-111)检验这一差别。

<a id="feedback-rounds"></a>

### 图 5.5 · 从实际运行提取训练证据，再核查目标域

从 [`Learning.FeedbackGuarantee`](../ILeanSafeAutonomyCBF/Learning/FeedbackGuarantee.lean) 开始检查训练。`Run models data 1` 表示两轮、下标 1 首次停止。对严格早于停止下标的轮次，`fit_at` 可提取解释该次模型替换的一组训练、测试编号及拟合见证。`Split` 要求两组均非空、互斥且来自保留集，协议另要求 `unbiased`。若需覆盖全部保留编号，须补充相应条件。这些存在性证据不保证能恢复唯一的训练日志。需要推广到新状态时，可另用 [`Learning.AugmentedMargin`](../ILeanSafeAutonomyCBF/Learning/AugmentedMargin.lean) 核验中心证书。两个接口均由总入口公开。

```lean
import ILeanSafeAutonomyCBF

open SafeAutonomyCBF.Learning SafeAutonomyCBF.Learning.Feedback

example {I X M : Type*} {P : Protocol I X M} {models : ℕ → Option M}
    {data : ℕ → Batch I X} (h : P.Run models data 1) :
    ∃ train test C, (data 0).Split train test ∧ P.unbiased (data 0) train test ∧
      P.fit ((data 0).observations train) C ∧ models 1 = some C :=
  h.fit_at Nat.zero_lt_one

example {P E U J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {O : Online P E U J} {θ : P} {C : StateClassifier E J}
    {t ρ : ℝ} {s x : E} {u : U} (hm : O.AugmentedMargin θ C t s ρ u)
    (hx : x ∈ Metric.closedBall s ρ) :
    (O.augmented θ C (t, x)).IsFeasible :=
  hm.feasible hx
```

| 手中的证据 | 可调用的结果 | 还需要确认的条件 |
| --- | --- | --- |
| 两轮记录或一条运行 | [`run_one_iff`](TheoremIndex.md#learn-232)、[`Run.unique_index`](TheoremIndex.md#learn-233)、[`Run.fit_at`](TheoremIndex.md#learn-234) | 同一协议、同一模型和批次序列。拟合只读取训练子集。 |
| 单步反馈记录 | [`stops_one_iff`](TheoremIndex.md#learn-237)、[`feasible_of_stopped_pool`](TheoremIndex.md#learn-238) | 标签与本轮 QP 对应，保留数 $N>0$ 且 $\varepsilon N\le1$。要应用到目标域，另证每一点均被接纳且命中。 |
| 有限个代表点 | [`augmented_of_cover`](TheoremIndex.md#learn-240) | 各球内所有硬行使用同一个中心输入。逐行给出 Lipschitz 常数与足够余量，再证球覆盖目标。不同中心可换输入。 |
| 一族趋近目标的已证成功点 | [`augmented_of_dense`](TheoremIndex.md#learn-242) | 同一模型、参数、时刻，输入集紧，硬行联合连续，成功集闭包包含目标。 |

**独立项目复验。** 从仓库根目录执行 `lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.FeedbackRounds`。此模块只从总入口获取主库接口，使用下游自己的漂移系统。按编号模 3 确定留出项，核对[训练与留出准确率](../integration/Downstream/IntegralDemo/FeedbackRounds.lean#L147)、[首停](../integration/Downstream/IntegralDemo/FeedbackRounds.lean#L185)、[保留点保证](../integration/Downstream/IntegralDemo/FeedbackRounds.lean#L197)、[未见点](../integration/Downstream/IntegralDemo/FeedbackRounds.lean#L208)及[由运行强制确定的替换模型](../integration/Downstream/IntegralDemo/FeedbackRounds.lean#L224)。

**部署时检查哪个量。** [反例 112](Assumptions.md#feedback-112)中 $H(3/2)>0$，却不存在共同输入。要判断未见点 $5/2$，可复用[有限覆盖正例](../Tests/AugmentedMargin.lean#L47)中的中心 3、半径 1 与输入 1。该证据支持 $[2,4]$ 内的点问题，不能延伸到 $3/2$。需要沿执行保持时，另查[闭段执行条件](Chapter5Coverage.md#augmented-hold)。

<a id="translated-replay"></a>

### 同类障碍换位置后，怎样复用增广控制器

先构造 [`Online.Translation`](../ILeanSafeAutonomyCBF/Learning/Generalization.lean#L104) 的证据 `h`。若本轮模型为空，可直接使用 `h.feedback_none`。若带有学习模型，再比较原始 QP 可行输入上的学习行合取，取得 `ha`。以下两段调用都可以从总入口编译。

```lean
import ILeanSafeAutonomyCBF

open SafeAutonomyCBF.Learning

variable {P E U J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {O O' : Online P E U J} {θ : P} {d : E}
  {C C' : StateClassifier E J}

example (h : O.Translation O' θ d)
    (ha : ∀ t x, O.RowsAgreeAt O' θ d C C' t x)
    (t : ℝ) (x : E) (z : U × ℝ) :
    (O'.augmented θ C' (t, x + d)).IsOptimal z ↔
      (O.augmented θ C (t, x)).IsOptimal z :=
  (h.feedback_some ha).isOptimal_iff t x z

example (h : O.Translation O' θ d)
    (ha : ∀ t x, O.RowsAgreeAt O' θ d C C' t x)
    (n : ℕ) (x : E) (ℓ : ℤ) (q : ℕ) :
    O'.feedbackLabel θ n (some C') (x + d) ℓ q ↔
      O.feedbackLabel θ n (some C) x ℓ q :=
  (h.feedback_some ha).feedbackLabel_iff n x ℓ q
```

令 `g := h.feedback_some ha`。定理方向统一为目标侧与源侧等价，`.mpr` 把源证据送到目标，`.mp` 从目标恢复源证据。

| 目标 | 推荐调用 | 需要注意 |
| --- | --- | --- |
| 只迁移可行性或最小值取到性 | `g.isFeasible_iff t x`、`g.hasOptimum_iff t x` | 若只掌握两侧都有解，不能推出逐决策的 `ha`。见[反例 113](Assumptions.md#translated-113)。 |
| 迁移一条完整轨迹 | `g.window_iff x r n` | 给出源端 `Window`，目标试验为 `r.translate d`，输入和松弛均保留。 |
| 迁移带选解规则的标签 | `g.replayLabel_iff`、`g.useInput_iff` | 若已知某条实际前缀，可用 `g.follows_useInput_iff` 只核查访问过的采样点。 |
| 迁移筛选记录与批次 | `g.checked_iff`、`g.recorded_iff` | 两侧初筛也须等价。保留原始抽样和退样，不能只平移正样本。 |

**正反测试。** [平移正例](../Tests/TranslatedReplay.lean#L71)从学习行算出输入对应，再迁移实际最优保持段。[条件边界](../Tests/TranslationChecks.lean#L62)表明原始约束已排除的输入无需再逐项比较。[选解测试](../Tests/TranslationChecks.lean#L104)展示同一个最优集合如何产生不同结果。

**独立下游。** 在仓库根目录执行 `lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.TranslatedReplay`。下游从总入口获取主库声明，对自己的标量漂移系统构造[两类平移证书](../integration/Downstream/IntegralDemo/TranslatedReplay.lean#L78)。当 $d=5$、深度为 60 时，目标位置 6 的原 QP 与位置 7 的增广 QP 都在第二次调用首次失败，位置 8 的原问题有[连续 60 次成功的标签](../integration/Downstream/IntegralDemo/TranslatedReplay.lean#L180)。[确定性选择器](../integration/Downstream/IntegralDemo/TranslatedReplay.lean#L146)也在对应状态选择相同输入。

从 [P2-07](#feedback-rounds) 的两批记录重做训练时，还要核查拟合。按编号划分不依赖位置，训练点从 0、2 变为 $d,2+d$，故分隔点为 $1+d$。[下游证明](../integration/Downstream/IntegralDemo/TranslatedReplay.lean#L214)先平移含退样的记录，再证明该学习器能拟合新模型，最后验证仍于下标 1 首次停止。其他训练器要单独给出替换模型的证据。详见[推导与范围](Chapter5Coverage.md#translated-replay)。

<a id="opposed-rows"></a>

## 两条硬约束的转向系数相反时，如何判断共同可行性？

先把两行归一为 $M+n(a+A)\pm k\omega\ge0$，输入顺序为转向、加速度。对称盒为 $|\omega|\le W$、$|a|\le A$，$n\le0$，$k\ge0$。取 $M$ 时要代入 $(0,-A)$。在[反例 114](Assumptions.md#pair-114)中，这一步包含曲率项。对一般两行若加速度系数或常数项不同，应使用 `jointInputs` 逐行求交。

```lean
import ILeanSafeAutonomyCBF

open SafeAutonomyCBF

example {M n k W A : ℝ} (hW : 0 ≤ W) (hA : 0 ≤ A) (hn : n ≤ 0) (hk : 0 ≤ k) :
    (IsIndividuallyFeasible (OpposedRows.box W A) (OpposedRows.rows M n k A) ∧
      ¬ IsJointlyFeasible (OpposedRows.box W A) (OpposedRows.rows M n k A)) ↔
      M ∈ Set.Ico (-(k * W)) 0 :=
  OpposedRows.conflict_iff hW hA hn hk
```

[CON-041](TheoremIndex.md#con-041) 左闭右开。$M=-kW<0$ 时分别可行，$M=0$ 时联合可行。$kW=0$ 时区间为空。需要检查指定控制时，用 [`mem_joint_iff`](TheoremIndex.md#con-035)。需判断改变加速度界的影响时，用 [`brake_bound_iff`](TheoremIndex.md#con-043) 并保留原残差中的 $A$，单独传入新界 $B$。

**独立下游。** [IntegralDemo.OpposedRows](../integration/Downstream/IntegralDemo/OpposedRows.lean#L27) 仅从公共库引入项目接口。取 $\dot x=(\omega,4+a)$、$|\omega|\le1$、$|a|\le3$，两条一阶障碍为 $2+s-2x_2\pm1.5x_1$。在 $(0,h)$ 处用单位增益，[直接计算 CBF 残差](../integration/Downstream/IntegralDemo/OpposedRows.lean#L43)得到 $M=s-2h,\ n=-2,\ k=1.5$。

- $s=0$ 时，[冲突区间](../integration/Downstream/IntegralDemo/OpposedRows.lean#L96)恰为 $0<h\le3/4$。整个区间两个障碍值都严格为正。$h=3/4$ 检验单行临界输入，$h=-1/2$ 检验共同可行的非零转向。
- [含松弛的 QP](../integration/Downstream/IntegralDemo/OpposedRows.lean#L122) 可行当且仅当 $s\ge2h$。固定 $s=0,\ h=1/2$，改变加速度界需要 $B\ge7/2$。
- $s=h=0$ 时，[唯一共同输入](../integration/Downstream/IntegralDemo/OpposedRows.lean#L171)为 $(0,-3)$。可行决策要求松弛量至少为 3，[代价最小](../integration/Downstream/IntegralDemo/OpposedRows.lean#L192)时恰取 3。硬约束冲突时无法靠增加这个松弛量解决。

<a id="braking-loss"></a>

## 两个回放都成功时，怎样量化行驶距离损失？

[`SampledData.BrakingLoss`](../ILeanSafeAutonomyCBF/SampledData/BrakingLoss.lean) 适用于纵向匀速参考和分段恒定制动的比较。先用正步长 $h$、非负制动量 $b_i=-a_i$ 和样本 $x_i,v_i$ 构造 `Run h x v b`。其位置递推包含 $-h^2 b_i/2$，不能只用前向欧拉位置更新。允许任意有限前缀的比较，定义要求递推序列在自然数上给出。若只关心有限窗口，可在此后把制动量延拓为零，按同一递推延拓样本。

```lean
import ILeanSafeAutonomyCBF

open SafeAutonomyCBF.BrakingLoss

example {h : ℝ} {x v b : ℕ → ℝ} (r : Run h x v b) (n : ℕ) :
    x n = x 0 + (n : ℝ) * h * v 0 ↔ energy h b n = 0 :=
  (r.distance_iff n).trans (r.energy_iff n).symm

example {h c : ℝ} {x v b : ℕ → ℝ} (r : Run h x v b)
    (hb : ∀ i, b i ≤ c) (n : ℕ) :
    x 0 + (n : ℝ) * h * v 0 - ((n : ℝ) * h) ^ 2 * c / 2 ≤ x n :=
  r.distance_lower hb n
```

[位移损失公式](TheoremIndex.md#sd-046)把每次制动的影响分为当段损失与后续速度下降造成的损失。等位条件与零能量条件可直接组合。若目标是约束损失预算，使用 [`distance_lower`](TheoremIndex.md#sd-052)。只有非负速度下，沿固定方向的位移才等于行程。上述接口不自动提供实际控制系统的最优性、ODE 或避障证明。

**独立下游验证。** [两段制动算例](../integration/Downstream/IntegralDemo/BrakingLoss.lean#L43)从位置 0、速度 2 开始，步长 0.5 秒，依次施加制动量 $p,q\ge0$。样本来自每段精确的常加速度解，$p+q\le4$ 时无倒退。[末速与能量](../integration/Downstream/IntegralDemo/BrakingLoss.lean#L102)只依赖两次制动的和、平方和，位移损失则是 $(3p+q)/8$。[交换时机](../integration/Downstream/IntegralDemo/BrakingLoss.lean#L138)后，较大的制动量若在前，损失严格较大。

| 制动量序列 | 末速 | 加速度平方加权和 | 一秒行程 |
| --- | ---: | ---: | ---: |
| $(1,0)$ | $3/2$ | $1/2$ | $13/8$ |
| $(0,1)$ | $3/2$ | $1/2$ | $15/8$ |

[脉冲对照](../integration/Downstream/IntegralDemo/BrakingLoss.lean#L147)说明只比较末速与能量会漏掉行程差。机器人模型由[实际控制记录](../Examples/RobotCapWindow.lean#L123)连接同一接口。另见[反例 115](Assumptions.md#cap-115)与[斜率预算](Chapter5Coverage.md#braking-loss)。

<a id="composite"></a>

### 检查第 5.2.6 节的多步可行性与目标触达

在主库根目录运行 `lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.Horizon`。[下游积分器](../integration/Downstream/IntegralDemo/Horizon.lean)复用已有模型和分类器，检验原问题及增广问题的 60 个完整保持段。

1. **比较初态。** 保留复合障碍的全部硬行，先证明比较域中的初态均有物理可行轨迹。若一个起点通过全部决策，另一个起点在较短前缀内失败，即可调用 `Online.irregularOn_of_prefix`。[双圆盘测试](../Tests/RobotComposite.lean)中，两个起点首步均可行。将检查深度设为 2 至 60 中的任一值，两个起点的标签都相反。
2. **检查末段。** `O.HasQPPath θ 60 x` 只要求前 59 个最优保持段和第 60 次 QP 可行。`O.Window θ none x r 60` 还要求末次最优决策和最后一段解。若有完整 SP1 执行，直接使用 `Online.Solves.window`。初值筛选和整段安全另查。即使完整六秒都安全，[下一次 QP 也可能无解](../Tests/Counterexamples/RobotDeadline.lean#L138)。
3. **保留原执行。** 对同一轨迹和决策逐次检查所有学习行。以下代码从原执行得到增广执行及其正标签，最后的 `1` 和 `60` 分别表示正类和实际 QP 调用次数。

```lean
import ILeanSafeAutonomyCBF

open SafeAutonomyCBF.Learning

example {P E U J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {O : Online P E U J} {θ : P} {x : E} {r : Trial E U} {C : StateClassifier E J}
    (w : O.Window θ none x r 60)
    (hu : ∀ i < 60, (r.z i).1 ∈ C.jointInputs O.S (r.x (O.τ.tick i))) :
    O.Window θ (some C) x r 60 ∧ O.feedbackLabel θ 60 (some C) x 1 60 := by
  have h := w.retained_iff.mpr hu
  exact ⟨h, h.label (by decide)⟩
```

4. **检查目标。** 给定目标集 $D$ 和函数 $V$，若 $\delta>0$、$V(x)/\delta<n$、末端 $V$ 非负，且每次采样状态在 $D$ 外时下一步 $V$ 至少下降 $\delta$，则 `Online.Window.hits_of_progress` 给出某个 $i\le n$ 的采样状态属于 $D$。若某状态在固定输入下平衡，每次求解均存在最优解，且所有最优解都采用该输入，可用 `Online.Stationary.fixed` 证明整段静止，包括采样间和末端。[下游验证](../integration/Downstream/IntegralDemo/Horizon.lean#L57)覆盖原问题和增广问题。

[双圆盘案例](Chapter5Coverage.md#composite)采用项目选取的单位增益和构造的分类分数 $H_k=1.5-v-k(x-1)$。[学习约束测试](../Tests/Counterexamples/RobotLearning.lean)中，两个起点的 60 步标签都拟合正确。参数 $k$ 取 $1/4$ 时，成功起点的首步最优代价增加 $9/64$。取 $k=1/2$ 时，该起点通过分数筛选，增广 QP 却无解。[图表测试](../Tests/RobotDiskTable.lean)单独核查图 5.6 和表 5.3 的报告值，没有重训原书的 SVM。

<a id="augmented"></a>

### 复用式 (5.22)、图 5.5 与域外验证

按本地路径依赖联调时，在主库根目录执行 `lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.AugmentedQP`。下游只需 `import ILeanSafeAutonomyCBF`，打开 `SafeAutonomyCBF` 和 `SafeAutonomyCBF.Learning`。

1. **准备实例。** 给定 `O : Online P E U J`、参数 `θ` 和学习模型 `C : StateClassifier E J`。同类障碍可用 [`O.byFamily`](../ILeanSafeAutonomyCBF/Learning/AugmentedQP.lean#L48)共享模型。各自保留相对特征，原输出与学习输出分别验阶。
2. **检查可行性。** 对 `(O.augmented θ C (t, x)).IsFeasible` 使用 `Online.augmented_isFeasible_iff.mpr`，给出同时满足所有学习行和原硬行的一个允许输入。若已有原最优对，可直接用 [`Online.optimal_augmented_iff` 的调用](../integration/Downstream/IntegralDemo/AugmentedQP.lean#L30)验证它是否保留。比较代价固定同一采样点。
3. **检查保持段。** [下游零输入正例](../integration/Downstream/IntegralDemo/AugmentedQP.lean#L40)用 `Online.augmented_next` 验证整段学习行和终点可用的共同输入。仅有初始分数或单步最优解时，请先查[反例 92](Assumptions.md#augmented-92)。
4. **记录训练。** 单个障碍用 `(O.isolated j).feedbackProtocol`，传入深度、初始安全谓词、抽样要求、拟合关系与正阈值。`none` 选择式 (5.3)，`some C` 选择当前式 (5.22)。[终止批次](../integration/Downstream/IntegralDemo/AugmentedQP.lean#L75)验证真实调用与停止，[多步回放](../Tests/AugmentedQP.lean#L70)核查成功与提前失败各用多少次求解。
5. **说明迁移范围。** [分数覆盖](../integration/Downstream/IntegralDemo/AugmentedQP.lean#L86)保证分类符号。要保证原 QP 的单步真值，使用 `Online.sound_one_of_cover`。要把多步成功路径迁至同类障碍，先验证 [平移关系 `Online.Translation` 的实例](../Tests/Generalization.lean#L52)，再用 `hasQPPath_iff` 或 `fitsStates`。

<a id="certified-region"></a>

### 验证学习约束能否保持可行性

在主库根目录执行 `lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.CertifiedRegion`。导入 `ILeanSafeAutonomyCBF` 后，打开 `SafeAutonomyCBF` 与 `SafeAutonomyCBF.Learning`。

1. 选择目标。单步用 `Online.hasQPPath_one_iff`。多步用 `Online.QPLabel` 检验一条执行，或用 `Online.HasQPPath` 量化成功执行存在。若目标为原 OCP，在 `P.feasibleStarts` 上工作，每次保留时长 `P.T`。
2. 把分数与相对坐标复合后填写 `StateClassifier.H`，为各实例提供阶数和增益。借助 `sound_iff_of_labels` 检查孤立标签能否推出联合可行。用 `Regular.inputs_eq_hocbfInputs` 把式 (5.21) 转成递推末行。
3. [一阶下游验证](../integration/Downstream/IntegralDemo/CertifiedRegion.lean#L50)在任意正时长上以零控制证明积分器的真实可行域恰为非负半轴。施加控制 1 时，用 `Regular.forwardInvariant_one` 证明所有可行初态保持可行。再由 [`exists_feasible` 的调用](../integration/Downstream/IntegralDemo/CertifiedRegion.lean#L80)给出全局解。
4. [二阶正例](../integration/Downstream/IntegralDemo/CertifiedRegion.lean#L94)先证 `C.core S` 的两个初始不等式，用 `Regular.core_on` 取出整段轨迹上的两层非负。对整个半轴，若能证明无假阳性、初态属于高阶域且实际控制逐时合格，就可用 `Regular.feasible_along` 或 `Regular.ocp_restarts`。
5. 若要对所有可行初态使用 [`Regular.forwardInvariant_of_exact`](TheoremIndex.md#learn-067)，还须证明所有可行初态的正阶初始层非负。检查[反例 90](Assumptions.md#ocp-90)可以看到，分数在全域准确也不自动提供此条件。

[逐式核查与证明边界](Chapter5Coverage.md#theorem51) · [标签测试](../Tests/StateLabels.lean) · [多障碍冲突](../Tests/Counterexamples/JointLabels.lean#L99)

<a id="experiment-evidence"></a>

### 如何复核第 5 章的实验数字

在仓库根目录构建三个测试模块。测试中对表值的推论与主库中的一般结论分开维护。

```powershell
lake build Tests.Counterexamples.TrainingTable Tests.ExperimentTiming Tests.ExperimentCounts
```

| 需求 | 复核入口 | 需要确认的假设 |
| --- | --- | --- |
| 比较不同训练量 | [反例 117](Assumptions.md#table-117)与[八列读数](Chapter5Coverage.md#table51) | 优于 GD 的比例、分类准确率和最小距离是三个不同量。 |
| 比较规划器计时 | [图 5.3、表 5.2](Chapter5Coverage.md#table52) | 在线时间的严格上界、预训练成本和环境知识条件各自记录。 |
| 从不可行率推算失败数 | [表 5.3 的三种条件](Chapter5Coverage.md#failure-counts) | 先区分保留行数 $N$、调用总数 $Q$ 与失败数 $F$，再确认比率是精确值还是舍入值。 |

在下游使用 `import ILeanSafeAutonomyCBF`。对自己的 `Feedback.Batch`，先证明 [`AtDepth`](../ILeanSafeAutonomyCBF/Learning/StoppingRate.lean#L31)。若已持有逐行回放证据，可调用 [`atDepth_of_feedbackLabel`](../ILeanSafeAutonomyCBF/Learning/StoppingRate.lean#L40)。再用 [`AtDepth.call_bounds`](TheoremIndex.md#learn-140) 得到调用界，由 [`HasRate`](../ILeanSafeAutonomyCBF/Learning/FeedbackTraining.lean#L62) 取得正分母及比率等式。下例返回原始整数不等式，适用于任意深度。

```lean
import ILeanSafeAutonomyCBF

open SafeAutonomyCBF.Learning.Feedback

example {I X : Type*} {b : Batch I X} {H : ℕ} (h : b.AtDepth H) :
    H * b.rows.card ≤ b.calls + (H - 1) * b.failures.card ∧
    b.calls ≤ H * b.rows.card :=
  h.call_bounds
```

[具体代入](../Tests/ExperimentCounts.lean#L55)使用 $N=100000$、$H=60$、$F/Q=0.0004$ 三项额外前提。[合成批次](../Tests/ExperimentCounts.lean#L104)只验证这些计数条件的相容性。若只有表格或投影图，请保留结论中的条件，不用合成批次代替实际运行日志。具体数据及其计算未通过主库总入口导出。

<a id="score-evidence"></a>

### 如何从一个采样分数查到对应的最优决策

使用 `v0.5.0` 的 `import ILeanSafeAutonomyCBF`，也可按需导入 `ILeanSafeAutonomyCBF.Learning.ScoreEvidence`。以下操作固定同一个试验、同一障碍和同一个观测窗口。分数 $d$ 是障碍值，行残差才是取等时为零的量。

| 手中已有的证明 | 可调用的结论 |
| --- | --- |
| 只有给定记录 | [`Online.sampled_score_iff`](TheoremIndex.md#learn-038) 检查是否有某个网格指令使行取等。若要验证给定的 $d$，用 [`sampled_score_iff_first_index`](TheoremIndex.md#learn-261)，还要排除更早取等。 |
| 每个记录决策都是所在点的最优解 | [`Online.sampled_score_iff_optimal hopt`](TheoremIndex.md#learn-262) 在同一记录中提取取等的最优决策。不要求状态已按动力学相连。 |
| `h : O.LegalPrefix p r n` 或 `hs : O.Solves p r` | `h.sampled_score_iff` 或 `hs.sampled_score_iff hn`。后者要提供 `hn : n ≤ O.steps`。由分数得到首次取等的保持段，见[两步示范](../Tests/ScoreEvidence.lean#L66)。 |
| 采样模式的 `Verified (p,d)` | 用 [`Online.sampled_verified_iff.mp`](TheoremIndex.md#learn-265) 解出参数有效、记录长度等于计划步数、完整最优执行、到达目标及首次保持段见证。用 `.mpr` 时这些条件必须一起传回。 |

下面用实数状态、实数输入和一个障碍表示一次调用。给定合法前缀及指定分数，可以取出同一个下标的最优决策和保持段 ODE 证据。

```lean
import ILeanSafeAutonomyCBF

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning

example {O : Online ℝ ℝ ℝ Unit} {p d : ℝ} {r : Trial ℝ ℝ} {n : ℕ}
    (h : O.LegalPrefix p r n) (hd : (O.sampled () p r n).Score d) :
    ∃ k < n, (O.problem p (O.τ.tick k, r.x (O.τ.tick k))).IsOptimal (r.z k) ∧
      IsSolutionOn (O.S.closedLoop (fun _ ↦ (r.z k).1)) r.x
        (Icc (O.τ.tick k) (O.τ.tick (k + 1))) := by
  obtain ⟨k, hk, e⟩ := h.sampled_score_iff.mp hd
  exact ⟨k, hk, e.optimal, e.ode⟩
```

`e.tight`、`e.earlier` 和 `e.margin` 分别给出当前取等、此前严格为正及障碍值等于 $d$。`e.held` 在 $[t_k,t_{k+1})$ 上读当前指令。取得一次评分不保证整个时段安全，也不表明所有选解都有相同分数。见[反例 116](Assumptions.md#score-116)和[多解时的选解问题](Assumptions.md#choice-102)。

**权重的选择。** `O.weight` 是式 (5.3) 中松弛平方项的固定非负系数。`O.reweight w hw` 要求 `hw : 0 ≤ w`，返回另一固定实例。用 `Online.reweight_feasibleSet hw` 比较同一点的可行集，用 `Online.reweight_sampled hw` 重写同一记录的观测。若已经分别证明两边最优，`Online.reweight_optimal_slack_sq_le` 在罚权严格增大时比较松弛平方。单次调用可以取 $w=p_{t_k}$，同一实例的 `Solves` 仍使用固定值。不得把逐时变权的序列直接作为一个固定实例的最优回放。见[代价和最优性比较](Chapter5Coverage.md#score-evidence)。

**独立下游。** 在仓库根目录执行 `lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.ScoreEvidence`。示例通过主库总入口复用下游自有的积分器，依次[取得首段](../integration/Downstream/IntegralDemo/ScoreEvidence.lean#L21)、[提取最优性和执行证据](../integration/Downstream/IntegralDemo/ScoreEvidence.lean#L29)、[反向构造验收](../integration/Downstream/IntegralDemo/ScoreEvidence.lean#L38)及[更换固定罚权后读取原记录](../integration/Downstream/IntegralDemo/ScoreEvidence.lean#L45)。[另一个调用](../integration/Downstream/IntegralDemo/ScoreEvidence.lean#L56)只改变两端之间的轨迹，展示逐点最优且有评分仍会在执行核验时失败。

<a id="learning"></a>

### 在 v0.5.0 核验第 5.1 节的返回值

使用本地路径依赖，在项目根目录执行 `lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.ParameterSearch`。独立示例通过公开入口导入学习模块。

1. 按[单积分器示例](../integration/Downstream/IntegralDemo/ParameterSearch.lean#L19)配置 `Learning.Online`。固定每个参数对应的试验、已完成段数、障碍及终点目标。选择 `Online.offline` 的最后一个布尔参数，`false` 只读采样点，`true` 读取物理时窗。
2. 证明[种子记录有效](../integration/Downstream/IntegralDemo/ParameterSearch.lean#L68)。未激活的轨迹没有原式评分。目标集取 `Set.univ` 时不检查到达误差。
3. 用 `Search.exists_run` 得到受检搜索的一次运行，或自行提交候选方向和 LP 证明。用 `Search.Run.verified` 提取返回点和评分界，再以 `Online.run_solves` 提取相同记录下的完整执行。
4. 对每个保持段和障碍另证行值损失上界及沿解正则性，调用 [`Online.run_safe`](../ILeanSafeAutonomyCBF/Learning/Replay.lean#L91)。[下游完整证明](../integration/Downstream/IntegralDemo/ParameterSearch.lean#L75)给出可行、安全和评分上界三项结论。

应区分估计梯度和真实导数。检验实际更新分支可参考[差商与 LP 两分支](../Tests/Counterexamples/ParameterSearch.lean#L338)，检验参数流能否转移到 SP1 可参考[覆盖正例](../Tests/Offline.lean#L64)。

<a id="pacbf"></a>

## 使用定义 6.1 和定理 6.1

本节使用[正式标签 `v0.6.0`](#chapter6-snapshot)。直接运行仓库内[独立下游](../integration/Downstream/IntegralDemo/PACBF.lean)时使用路径依赖，示例与主库来自同一工作区。

```powershell
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.PACBF
lake -d integration/Downstream --no-cache env leanchecker --verbose IntegralDemo.PACBF
```

### 1. 确定增广状态和辅助证书

从总入口查找以下接口。采用 `SafeAutonomyCBF.PACBF` 命名空间，避免与第 3 章的固定增益接口混用。

```lean
import ILeanSafeAutonomyCBF

open SafeAutonomyCBF.PACBF

#check IsPACBF
#check IsPACBFWith.mem_on
#check IsPACBFWith.forwardInvariant
#check IsBookPACBFWith.forwardInvariant
#check IsPACBFWith.project_on
```

[`Data E Z`](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L27) 依次装入阶数、原障碍、辅助输出、主链增益及每个辅助输出的增益族。`D.p j` 对应书中 $p_{j+1}$。只使用 `j + 1 < D.m` 的动态罚权，末权重作为单独参数传给控制行。

给定物理系统 `S` 和辅助系统 `A`，若在主链交集上检验，建立 `IsPACBFWith S A D (value S A D) a`。若还要求辅助低层合格，使用[受限域接口](#pacbf-safe-domain)。行证书记录相对阶、辅助 HOCBF、增益和上确界。若按式 (6.12) 列余项，使用 `IsBookPACBFWith S A D O a`。`Regular S A D` 核对全部受约束层在整个状态空间的可微性与最后一层之前的输入消失，`Signs D` 负责负侧符号。[二阶例子](../Tests/PACBFDouble.lean#L73)分别验证这些条件，并给出[同一决策的构造](../Tests/PACBFDouble.lean#L148)。

### 2. 选择与任务匹配的结论

| 已有数据 | 调用 | 得到的结果 |
| --- | --- | --- |
| 闭段联合解、完整初值、末权重非负、实际控制合规 | [`mem_on`](TheoremIndex.md#pacbf-011) | 主链与辅助链逐时安全 |
| 同一闭段上的物理执行需求 | [`project_on`](TheoremIndex.md#pacbf-014) | 物理解、原障碍与动态罚权非负 |
| 每条合格起点的全时解均执行真实行 | [`forwardInvariant`](TheoremIndex.md#pacbf-012) | 从给定初始时刻起的增广前向不变性 |
| 执行展开行，已核对漂移余项及输入系数 | [书式条件版](TheoremIndex.md#pacbf-016) | 同一前向不变性 |
| 只掌握沿实际决策的单侧误差 | [闭段下界版](TheoremIndex.md#pacbf-010)或[全时下界版](TheoremIndex.md#pacbf-015) | 执行行不超过真实末行时可转移安全性 |

[独立例子](../integration/Downstream/IntegralDemo/PACBF.lean#L23)取 $\dot x=u\in[0,1]$、$b=x$、$m=1$、空辅助块、$r=0$。选 $u=1$，直接构造[全时解](../integration/Downstream/IntegralDemo/PACBF.lean#L101) $x(t)=1+t$，分别调用[全时接口](../integration/Downstream/IntegralDemo/PACBF.lean#L120)和[闭段接口](../integration/Downstream/IntegralDemo/PACBF.lean#L132)。二阶时可参考[动态正权的投影](../Tests/PACBFDouble.lean#L271)。

### 3. 定位未满足的假设

若只知道 $p_i(0)>0$，先查[反例 118](Assumptions.md#pacbf-118)。若上确界为零却找不到输入，查[非紧决策域](../Tests/PACBFSelection.lean#L149)。若不同公式的结果不一致，按[逐式核查](Chapter6Coverage.md#rows)先核对实际联合导数，再核对末权重。所有调用均须区分给定解上的结论和构造解的任务。

<a id="pacbf-safe-domain"></a>

## 例 6.2 如何选用 PACBF 证书

先确定逐点检查的状态集合。令 $C$ 为全部主链初值合格的交集，$K(t)$ 再要求全部辅助低层合格。对固定增益和同一末行，有三种使用方式。

| 手中证据 | 可调用的接口 | 还要检查什么 |
| --- | --- | --- |
| 已在 $C$ 上验证定义 6.1 | [`h.onSafe`](TheoremIndex.md#pacbf-082) | 可直接限制到 $K(t)$。 |
| 只在 $K(t)$ 上验证 | [`cert.full_iff`](TheoremIndex.md#pacbf-083) | 若要扩展，需补上 $C\setminus K(t)$ 对每个非负末权的上确界。若只证沿解安全，可直接使用受限接口。 |
| 有实际解与真实执行证据 | [`regular.safe_on_of_le`](TheoremIndex.md#pacbf-084) | 还需正阶、辅助 HOCBF、符号、双链初值、非负末权及执行行不超过真实行。无需主行上确界证书。 |

[独立下游二阶例子](../integration/Downstream/IntegralDemo/PACBFSafeDomain.lean)只从项目总入口取库接口。令 $\dot x=v,\ \dot v=u\in[0,1],\ \dot p=\nu$。逐点取 $(0,p^2)$ 得到[受限域证书](../integration/Downstream/IntegralDemo/PACBFSafeDomain.lean#L155)。在 $(x,v,p)=(0,1,-2)$ 上，[相同增益的宽域证书失败](../integration/Downstream/IntegralDemo/PACBFSafeDomain.lean#L164)。

实际执行另取 $(u,\nu)=(1,1)$，从零初值得 $(x,v,p)=(t^2/2,t,t)$。以下[编译通过的调用](../integration/Downstream/IntegralDemo/PACBFSafeDomain.lean#L224)把给定解限制到闭区间，逐时提供执行证据。

```lean
theorem joint_safety (T : ℝ) : ∀ t ∈ Icc 0 T, path t ∈ safe S A D t :=
  certificate.mem_on (k := k) (r := fun _ ↦ 0) regular signs
    (IsSolutionOn.mono (T := Ici 0) solution Icc_subset_Ici_self) initial
    (fun _ _ ↦ le_rfl) (fun t ht ↦ executes t ht.1)
```

[`projected`](../integration/Downstream/IntegralDemo/PACBFSafeDomain.lean#L230) 用 `certificate.project_on` 同时返回物理解与输出非负性。若执行条件已对所有安全起始的全时解成立，可用 [`certificate.forwardInvariant`](TheoremIndex.md#pacbf-086)。调用时不能先假定轨迹始终属于 $K(t)$，前向不变性也不保证解存在。与原书例 6.2 直接对应的加速度模型及改选增益的判据见[逐式核查](Chapter6Coverage.md#pacbf-safe-domain)。

<a id="pacbf-strict"></a>

## 使用定理 6.2 的条件版

以下查询只需总入口，实际调用见[独立下游的严格性示例](../integration/Downstream/IntegralDemo/PACBFStrict.lean)。

```lean
import ILeanSafeAutonomyCBF

open SafeAutonomyCBF.PACBF

#check BoundedWeight
#check requiredWeight
#check weighted_exp_lower_on
#check positive_iff_continuous_weight
#check positive_iff_exists_constantChain
#check IsPACBFWith.physical_pos
#check IsPACBFWith.strict_iff
```

| 手头已有的数据 | 建议调用和结果 |
| --- | --- |
| 一条已执行的增广解，只需 $b>0$ | [`physical_pos`](TheoremIndex.md#pacbf-031) 接受非负的主链及辅助初值，单列 $b(a)>0$。一阶另交有限前缀上界，高阶时用阶数排除一阶分支。见[一阶零末权重](../integration/Downstream/IntegralDemo/PACBFStrict.lean#L23)和[二阶零第一层](../Tests/PACBFStrict.lean#L28) |
| 手里是展开行或保守下界 | [`level_pos_on_of_le`](TheoremIndex.md#pacbf-030) 逐层传入严格初值，另证执行行沿同一控制不超过真实行。见[二阶书式调用](../Tests/PACBFStrict.lean#L39) |
| 一条增广解已固定，需要为整条主链选末权重 | [`strict_iff`](TheoremIndex.md#pacbf-032) 的 `.mp` 从整条主链的严格性提取连续选择，`.mpr` 从可执行的连续选择推出严格性。见[两个方向的实参](../integration/Downstream/IntegralDemo/PACBFStrict.lean#L29) |
| 已知标量轨迹和导数，需检查给定上限 | 正水平用[最小罚权](TheoremIndex.md#pacbf-020)或[统一上界判据](TheoremIndex.md#pacbf-022)。水平为零时改用[零水平分支](TheoremIndex.md#pacbf-021)，勿直接除以增益。见[下游测试](../integration/Downstream/IntegralDemo/PACBFStrict.lean#L59) |
| 只给定闭段上的光滑输出，尚未确定辅助实现 | [`positive_iff_exists_constantChain`](TheoremIndex.md#pacbf-028) 对恒等增益给出一组时间常数以及每层可微性。再对所选模型核实这些权重能否实现 |
| 具体车辆的实际输入已经给定 | [例 6.2](Chapter6Coverage.md#sacc62) 的 `strict_gap_iff_selection` 给出有限闭段等价式。该算例在 `Examples.PACBFCruiseSelection`，不由主库总入口导出 |

```powershell
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.PACBFStrict
lake -d integration/Downstream --no-cache env leanchecker --verbose IntegralDemo.PACBFStrict
lake build Tests.PACBFStrict Tests.PACBFAdaptivity Tests.PACBFCruiseSelection
```

检查失败时先核对[有限时间触零](Assumptions.md#pacbf-119)、[统一上界失效](Assumptions.md#pacbf-120)与[主链初值缺失](Assumptions.md#pacbf-121)。`BoundedWeight a p` 只要求每个有限前缀有上界，非负性单独传入。

<a id="pacbf-qp"></a>

## 第 6.2.2 节的 PACBF-QP 与定理 6.3

使用主库总入口。给定正相对阶 `m`，令辅助输入和松弛向量分别为 `Fin (m - 1) → ℝ`。冻结决策 `z` 中，`z.1.1` 是物理输入，`z.1.2` 是辅助输入，`z.2.1` 是非负末权重，`z.2.2` 是松弛向量。下游项目已逐一检查以下声明。

```lean
import ILeanSafeAutonomyCBF

open SafeAutonomyCBF.PACBF

#check TimedBox
#check TimedProblem.OriginalFeasible
#check Objective.compensate_spec
#check auxBound_iff
#check trackingCLF_value
#check Design.point
#check Design.point_of_augmented
#check Program.isFeasible_iff
#check Program.exists_optimal
#check Program.retarget_iff
#check Program.robust_iff
#check Program.recursive_of_invariant
#check IsPACBFWith.held_successor
```

| 任务 | 建议调用 |
| --- | --- |
| 用同一设计构造两类问题 | [`Design`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveQP.lean#L142) 的 `point` 给出冻结程序，`horizon` 使用同一组执行行。对增广过程分别传入 `Objective.raw`、`Objective.normalized`，并另查 `Valid` 和 `CorrectScale`。 |
| 只知道硬约束 | [`Program.isFeasible_iff`](TheoremIndex.md#pacbf-050) 的 `.mpr` 接受联合输入、准入证明和两个分支之一。若当前盒收紧，请在交集上找见证。 |
| 需要最优控制 | 给一个可行点、该点的紧可行子水平集和连续性，调用 [`Program.exists_optimal`](TheoremIndex.md#pacbf-052)。也可像[下游正例](../integration/Downstream/IntegralDemo/AdaptiveQP.lean)那样直接比较代价。 |
| 从一次执行推到下一次 | [`held_successor`](TheoremIndex.md#pacbf-061) 使用实际保持解、半开段联合输入和硬行通过时刻集合的闭性。返回整段安全和终点可行性。 |
| 要求所有最优分支都可继续 | [`recursive_of_invariant`](TheoremIndex.md#pacbf-059) 需要各节点硬见证、最小值实取、转移存在和后继留域。检查 N 次转移须包含末端第 N+1 个节点。 |

```powershell
lake build Tests.PACBFObjective Tests.PACBFTracking Tests.AdaptiveFeasibility
lake build Tests.PACBFPhysical Tests.Counterexamples.PACBFActivation Tests.PACBFRemark
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.AdaptiveQP
lake -d integration/Downstream --no-cache env leanchecker --verbose IntegralDemo.AdaptiveQP
```

[反例 122](Assumptions.md#pacbf-122) 可用于识别仅查采样点的论证。[反例 123](Assumptions.md#pacbf-123) 检验改变目标导致后继状态不同的情形。两个例子都不能用来否定满足保持段假设的结论。若已知大目标的最优控制持续饱和，参见下节的[目标调整判据](#pacbf-retarget)。

<a id="pacbf-attainment"></a>

### 怎样从冻结可行性证明最优解存在

导入总入口 `import ILeanSafeAutonomyCBF`。给定 `PACBF.Design`，固定时间 $t$ 和状态 $y$，先核准该点的联合可行性，再区分以下需求。

| 需要的结论 | 调用与补充假设 |
| --- | --- |
| 已有一个非空紧子水平集 | 直接使用 [`Program.exists_optimal`](TheoremIndex.md#pacbf-052) 并提供代价在该集合上的连续性。 |
| 已知每个辅助输入的可行下界 | [`Design.exists_optimal_of_lower`](TheoremIndex.md#pacbf-127) 需要有效的目标参数、努力函数在非负实轴上连续、当前物理域紧和冻结可行。无需额外限制末权。 |
| 需要最小化所用的紧集 | $Q>0$ 时用 [`isCompact_sublevel_of_lower`](TheoremIndex.md#pacbf-125)。$Q=0$ 时用 [`isCompact_least_sublevel`](TheoremIndex.md#pacbf-126) 和 [`isLeast_terminal`](TheoremIndex.md#pacbf-123)。 |
| 要排除最优解 | 给出代价无实数下界的证明，调用 [`Program.no_optimal_of_not_bddBelow`](TheoremIndex.md#pacbf-122)。仅证明可行域无界还不够。 |

**独立下游调用**　[二阶 PACBF 过程](../integration/Downstream/IntegralDemo/AdaptiveAttainment.lean#L28)在 $0\le t\le2$ 时的物理域为 $[-3,3-t]$。辅助系统静态输入不受限，实际辅助行 $\nu_0+p\ge0$ 和 $p=1$ 给出[下界 $-1$](../integration/Downstream/IntegralDemo/AdaptiveAttainment.lean#L41)。从原过程提取可行决策后即可写出[完整调用](../integration/Downstream/IntegralDemo/AdaptiveAttainment.lean#L62)。

```lean
theorem attained {t : ℝ} (ht : t ∈ Icc 0 2) : ∃ z, (B.point t (y t)).IsOptimal z :=
  B.exists_optimal_of_lower (L := fun _ ↦ -1) valid effort (compact_box ht) (lower t)
    (feasible ht)
```

- 原设计 $Q=1/4$ 时，[所有可行子水平集紧](../integration/Downstream/IntegralDemo/AdaptiveAttainment.lean#L57)。
- 保留全部约束，改取 $Q=0,c_0=1/2$，其余权重仍为 $1/4$。主行斜率为 $\exp(-t)>0$，故可以任意增大可行末权而不改变代价。[每个非空可行子水平集都不紧](../integration/Downstream/IntegralDemo/AdaptiveAttainment.lean#L112)，但[存在最优解且最小末权截面紧](../integration/Downstream/IntegralDemo/AdaptiveAttainment.lean#L82)。
- [显式求解](../integration/Downstream/IntegralDemo/AdaptiveAttainment.lean#L159)得到 $(u,\nu_0,r,\delta_0)=(0,3/8,t,1/4)$，最小值为 $7/64$。把 $r$ 改为[最小可行值](../integration/Downstream/IntegralDemo/AdaptiveAttainment.lean#L175) $\max(0,(5t-3)/8)$ 后，[仍取到同一最小值](../integration/Downstream/IntegralDemo/AdaptiveAttainment.lean#L189)。原轨迹要求 $p\equiv1$，因而要求 $\nu_0=0$。不能把上述冻结最优指令直接拼成该轨迹的最优执行。

在仓库根目录执行以下命令，分别复验[负通道反例](Assumptions.md#pacbf-138)、[正向与换坐标对照](../Tests/PACBFAttainment.lean)和下游调用。

```powershell
lake --no-cache build Tests.Counterexamples.PACBFNegativeChannel Tests.PACBFAttainment
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.AdaptiveAttainment
```

<a id="tracking-convergence"></a>

### 怎样从实际软行得到跟踪保证

使用总入口 `import ILeanSafeAutonomyCBF`，打开 `SafeAutonomyCBF`。先确定手头证据能覆盖哪一段时间。

| 已有证据 | 可直接使用的结论 |
| --- | --- |
| PACBF 增广过程 `h`、通道 `i`、时刻证明 `ht` 和误差平方的可微性 `hd` | [`B.tracking_of_augmented h i ht hd`](TheoremIndex.md#pacbf-114) 返回区间内导数及其与同一通道松弛的关系。 |
| RACBF 的 `FeasibleOn` 证明 `h` | [`h.tracking ht hd`](TheoremIndex.md#racbf-074) 取得同样的逐点结论。两者都可用 `obtain ⟨d, hdV, hle⟩ := …` 提取导数、导数证明与不等式。 |
| 整条时间射线上有实际解、正衰减率、平方沿途可微、逐时执行且松弛趋零 | [`PACBF.trackingError_tendsto_of_row`](TheoremIndex.md#pacbf-115) 给出标量误差趋零。 |
| 另有四阶正规形和三个正速率 | 调用 [`PACBF.fourth_tendsto_of_row`](TheoremIndex.md#pacbf-118)。若已知误差趋零和前三个坐标的导数关系，可直接用 [`fourth_tendsto_of_error`](TheoremIndex.md#pacbf-117)，无需构造优化问题。 |

在[闭区间下游例](../integration/Downstream/IntegralDemo/TrackingConvergence.lean)中，固定状态轨迹，允许全部可行决策竞争。利用导数唯一性证明下界，再用一个可行过程取到它。

- [PACBF 二阶实例](../integration/Downstream/IntegralDemo/TrackingConvergence.lean#L30) 的 0 号通道误差恒为 $-1$，故 $[0,2]$ 内逐时最小松弛为 1。
- [RACBF 实例](../integration/Downstream/IntegralDemo/TrackingConvergence.lean#L90) 取 $x=t+2,r=t+1$，$e=|r-1|$。在初点误差不可微，但[平方光滑](../integration/Downstream/IntegralDemo/TrackingConvergence.lean#L64)。任给 $T>0$ 和 $t\in[0,T]$，最小松弛为 $2t+t^2$，由[同一过程](../integration/Downstream/IntegralDemo/TrackingConvergence.lean#L76)取到。两例均未比较不同轨迹的总成本。
- [全时四阶实例](../integration/Downstream/IntegralDemo/FourthTracking.lean#L52) 用 `Fin 4 → ℝ` 独立表示坐标。取速率 $(1,2,3)$，对应系数 $(6,11,6)$。$p=5+\exp(-t)$ 从 6 出发，[RACBF 移动误差恒零](../integration/Downstream/IntegralDemo/FourthTracking.lean#L43)。同一误差可直接交给 PACBF 的四阶定理，得到 $(5,0,0,0)$ 四个极限。
- 在同一[独立四阶积分器](../integration/Downstream/IntegralDemo/FourthTracking.lean#L71)上，[实际轨迹](../integration/Downstream/IntegralDemo/FourthTracking.lean#L95)不变，改用速率 $(2,3,4)$ 后，误差变为 $6\exp(-t)$。衰减率为 2 时，[零松弛软行取等](../integration/Downstream/IntegralDemo/FourthTracking.lean#L123)。[直接调用两条全时定理](../integration/Downstream/IntegralDemo/FourthTracking.lean#L133)分别证明误差从 6 趋零、四个坐标趋于 $(5,0,0,0)$。

在仓库根目录执行以下命令即可单独复验两个下游文件。完整的[推导和适用范围](Chapter6Coverage.md#tracking-convergence)说明了为什么还需稳定性条件。

```powershell
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.TrackingConvergence IntegralDemo.FourthTracking
```

<a id="pacbf-retarget"></a>

### 两个目标下如何复用递归可行性

先区分需要迁移的结论。仅在同一状态改变软行与代价，可用 [`retarget_iff`](TheoremIndex.md#pacbf-051)。要比较后续执行，须把每个最优解和它的每个实际后继都纳入检查。

| 已有条件 | 接口与用途 |
| --- | --- |
| 逐步验证 | [`recursive_succ_iff_next`](TheoremIndex.md#pacbf-108) 将非终端条件分为 `CanAdvance` 和 `Next` 包含。 |
| 两目标的后继都留在共同域中 | 用 [`InvariantThrough.retarget`](TheoremIndex.md#pacbf-109) 构造第二份保持证明，再用 [`switching_iff_exists_common`](TheoremIndex.md#pacbf-112) 证明任意切换，用 [`Switching.recursive_both`](TheoremIndex.md#pacbf-113) 取得两种固定目标的结论。 |
| 新目标的后继包含于原目标后继集 | [`Recursive.of_next_subset`](TheoremIndex.md#pacbf-110) 还需可执行性和终端可行性迁移。 |
| 所有可行决策给出相同的实际联合输入 | [`Recursive.retarget_of_forced`](TheoremIndex.md#pacbf-111) 另验转移只取决于该输入和新目标最优值实取。 |

**可运行正例**　[独立下游程序](../integration/Downstream/IntegralDemo/PACBFRetarget.lean#L24)对 $\dot x=u-1$ 采用精确恒输入更新，$0\le u\le1$，主行为 $u-1+rx\ge0$。代价取 $(u^2+(r-q)^2)/2$。首段长 1，其余每段长 $1/2$。对固定 $q\in[0,1]$ 和 $x\in[0,1]$，[最优输入](../integration/Downstream/IntegralDemo/PACBFRetarget.lean#L72)为
$$
u_q=\frac{1-qx}{1+x^2},\qquad r_q=q+xu_q .
$$

从 $x=1$ 出发，参考目标 1 的最优输入[先取下界，随后一直取上界](../integration/Downstream/IntegralDemo/PACBFRetarget.lean#L134)。换成 $1/2$ 后，首次后继为 $1/4$，参考目标首次后继为 0，所以[后继包含不成立](../integration/Downstream/IntegralDemo/PACBFRetarget.lean#L142)。但 $K_0=\{1\}$、$K_i=[0,1]$（$i>0$）对两种目标均[保持](../integration/Downstream/IntegralDemo/PACBFRetarget.lean#L85)。[实际调用](../integration/Downstream/IntegralDemo/PACBFRetarget.lean#L125)证明任意有限步内均可在 1 与给定 $q$ 之间任意切换。

```lean
theorem switching (N : ℕ) (hq : q ∈ Icc (0 : ℝ) 1) : Switching (Q 1) (Q q) step N 0 1 :=
  switching_iff_exists_common.mpr ⟨K, by simp [K], reference _, common _ hq⟩

theorem all_depths (N : ℕ) (hq : q ∈ Icc (0 : ℝ) 1) : Recursive (Q q) step N 0 1 :=
  (switching N hq).recursive_both.2
```

在边界 $x=0$，约束本身[强制 $u=1$](../integration/Downstream/IntegralDemo/PACBFRetarget.lean#L158)，可分别使用[后继包含](../integration/Downstream/IntegralDemo/PACBFRetarget.lean#L170)和[强制输入迁移](../integration/Downstream/IntegralDemo/PACBFRetarget.lean#L179)。该正例验证采样节点递归可行性。若还需保持段主行合格，应另行核查实际执行。对照[反例 135](Assumptions.md#pacbf-135)可见只检查输入是否饱和会遗漏后继差异。

```powershell
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.PACBFRetarget
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.PACBFRetarget
```

<a id="adaptive-existence"></a>

### 从联合闭环获得一条全时安全解

定理 6.1 与 6.4 在给定解上证明安全。若还需构造一条从指定初态出发的解，请先确认完整联合初值，再按已有的执行条件选择下表接口。两种接口都返回同一个见证 `y` 的解条件、初值等式、逐时联合安全性和物理输出非负性。

| 已知条件 | PACBF | RACBF |
| --- | --- | --- |
| 已取得该起点的 `HasSolutionFrom`，并知道从安全初态出发的每条全时解均执行约束 | [PACBF-106](TheoremIndex.md#pacbf-106) | [RACBF-072](TheoremIndex.md#racbf-072) |
| 完备状态空间上，联合闭环逐状态对时间连续，具有时间统一的状态 Lipschitz 常数，且逐状态执行约束 | [PACBF-107](TheoremIndex.md#pacbf-107) | [RACBF-073](TheoremIndex.md#racbf-073) |

**PACBF 示例**　[标量积分器](../integration/Downstream/IntegralDemo/AdaptiveExistence.lean#L25)取 $u(t,x)=\min(t,1)$。从 $x_0\ge0$ 出发，末权为零时闭环的状态 Lipschitz 常数为零。[下游代码](../integration/Downstream/IntegralDemo/AdaptiveExistence.lean#L63)使用受限域证书、正则性、符号与非负末权条件。

```lean
  certificate.onSafe.exists_safe_of_lipschitz (k := command) (r := fun _ ↦ 0)
    regular signs (fun _ _ ↦ le_rfl) allowed state_lipschitz time_continuous (start hx)
```

末权换成 1 时，[域外状态 $x=-1$ 在时刻 0 被拒绝](../integration/Downstream/IntegralDemo/AdaptiveExistence.lean#L70)。闭环未变，先用零末权的不变性得到安全起点的每条解均有 $x(t)\ge0$，据此独立核实[沿解执行](../integration/Downstream/IntegralDemo/AdaptiveExistence.lean#L80)。此时调用[指定初值版本](../integration/Downstream/IntegralDemo/AdaptiveExistence.lean#L89)。

```lean
  certificate.onSafe.exists_safe (k := command) (r := fun _ ↦ 1)
    regular signs (fun _ _ ↦ zero_le_one) along
    (isForwardCompleteFrom_of_lipschitz state_lipschitz time_continuous (x, 0)) (start hx)
```

**RACBF 示例**　[时变联合场](../integration/Downstream/IntegralDemo/AdaptiveExistence.lean#L104) $F(t,y)=(t+3,t+2)-y$ 的时间项无界，状态 Lipschitz 常数恒为 1。[指定初值版本](../integration/Downstream/IntegralDemo/AdaptiveExistence.lean#L126)适用于 $0\le r_0\le x_0$。另取[反例 134](Assumptions.md#racbf-134) 的输入盒、增益和反馈，仅将物理漂移改为 $-x$。此时 $F(t,y)=-y$，[两行均取等号](../integration/Downstream/IntegralDemo/AdaptiveExistence.lean#L156)。[直接调用](../integration/Downstream/IntegralDemo/AdaptiveExistence.lean#L199)同时覆盖[原初值 $(2,1)$](../integration/Downstream/IntegralDemo/AdaptiveExistence.lean#L206)。

```lean
  cert.exists_safe_of_lipschitz (k := command) signs (fun t _ ↦ allowed t)
    state_lipschitz time_continuous (start hr hx)
```

**没有统一常数时**　[线性增长](TheoremIndex.md#dyn-028)先给出所有起点的前向完备性，应用于 `z` 即得 `HasSolutionFrom`。[紧集保持](TheoremIndex.md#dyn-029)直接给出指定起点的见证。两者的正则性、重启要求和示例见[延拓论证](Chapter6Coverage.md#adaptive-existence)。

在仓库根目录复验四个接口，独立项目只依赖本地主库。

```powershell
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.AdaptiveExistence
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.AdaptiveExistence
```

<a id="pacbf-process"></a>

### 将 PACBF 增广过程投影到原问题

需要证明给定控制在整段上安全时，使用[过程投影定理](TheoremIndex.md#pacbf-105)。在 `P := B.horizon y₀ T hT` 上先验证 `augmented : P.AugmentedFeasible y w`。其中 `y` 是状态对，`w t` 按 `((u, ν), r, δ)` 排列。约束要从实际执行过程提取。只有各时刻存在某个可行决策时，尚不能进行这一步。

[独立下游二阶例子](../integration/Downstream/IntegralDemo/PACBFProcess.lean#L157)在导入主库总入口后，以同一个 `augmented` 调用四个接口。以下是在例子命名空间中的调用。

```lean
theorem joint_path :
    IsSolutionOn ((joint S A).closedLoop (fun p ↦ (w p.1).1)) y (Icc 0 2) :=
  augmented.joint_solution

theorem executed : ∀ t ∈ Icc (0 : ℝ) 2,
    (w t).1 ∈ PACBF.inputs S A D (value S A D) t (y t) (w t).2.1 :=
  B.inputs_of_augmented augmented

theorem joint_safe : ∀ t ∈ Icc (0 : ℝ) 2, y t ∈ safe S A D t :=
  B.safe_of_augmented certificate.aux regular signs initial augmented

theorem original : P.OriginalFeasible (fun t ↦ (y t).1) (fun t ↦ (w t).1.1) :=
  B.original_of_augmented certificate.onSafe regular signs initial augmented
```

`certificate.onSafe` 将[全域证书](../integration/Downstream/IntegralDemo/PACBFProcess.lean#L98)转换为受限域证书。已有受限域证书时直接传入即可。若只有辅助链证书，可直接使用 [`safe_of_augmented`](TheoremIndex.md#pacbf-104) 获得双链安全。需要指定物理时刻的安全性时，给 `original.safe t ht` 提供 $t\in[0,T]$ 的证明。

**正反例对照**　同一二阶系统 $\dot x=v,\ \dot v=u$ 取 $b=x$、$u=-x-2v$、$p=r=1$、$\nu_1=0$。在 $[0,2]$ 使用时变盒 $[-3,3-t]$，跟踪误差 $p-2$，松弛 $\delta_1=1$。两者初始物理输出为 1，末行均为零。

| 过程 | 初速度 | $\psi_1(0)$ | $x(t)$ | 物理投影 |
| --- | --- | --- | --- | --- |
| [下游正例](../integration/Downstream/IntegralDemo/PACBFProcess.lean#L169) | $0$ | $1$ | $(1+t)e^{-t}$ | [全段安全](../integration/Downstream/IntegralDemo/PACBFProcess.lean#L266) |
| [反例 133](Assumptions.md#pacbf-133) | $-2$ | $-1$ | $(1-t)e^{-t}$ | 终点为 $-e^{-2}<0$ |

正例的辅助输入空间是 `Fin 1 → ℝ`，实际输入为零，仍须检查辅助动力学、辅助 HOCBF 与跟踪行。先验证[完整初值](../integration/Downstream/IntegralDemo/PACBFProcess.lean#L173)、[增广可行过程](../integration/Downstream/IntegralDemo/PACBFProcess.lean#L213)及[三种代价的可积性](../integration/Downstream/IntegralDemo/PACBFProcess.lean#L233)，再[提取四项结论](../integration/Downstream/IntegralDemo/PACBFProcess.lean#L251)。可积性供积分问题使用，安全投影不使用代价比较。源文件可独立构建和重放。

```powershell
lake --no-cache build Tests.Counterexamples.PACBFProcess
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.PACBFProcess
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.PACBFProcess
```

<a id="pacbf-sampled"></a>

### 识别激活条件和检验实际后继

固定程序 `P`、决策 `z`、辅助行族 `aux` 和原上确界域 `B`。保留 `P.domain ⊆ B` 的证据。以下调用顺序对应[定理 6.3 的两种读法](Chapter6Coverage.md#sampled-activation)。

| 任务 | 入口与注意事项 |
| --- | --- |
| 判断激活 | `P.Active aux z` 检查执行行。`P.SupActive B aux z` 对同一末权另查上确界。[`supActive_iff`](TheoremIndex.md#pacbf-090) 可以将后者化为前者及所有竞争行非正。使用书式时还要给出[行恒等式](TheoremIndex.md#pacbf-092)。 |
| 标注时间 | `FirstSampleActive` 以采样序号为自变量。若需秒数，调用 [`FirstSampleActive.firstActive`](TheoremIndex.md#pacbf-089) 并保留网格限制。连续时间首次取等须另外证明。 |
| 检验下一步 | 用 [`Program.recursive_one_iff`](TheoremIndex.md#pacbf-093) 检查每个最优决策都有运行、所有实际后继均有硬见证。不要把后继可行性预先写进转移定义。 |
| 检验多步 | 提供随时间变化的集合族，套用 [`Program.recursive_iff_exists_invariant`](TheoremIndex.md#pacbf-094) 的充分方向。若已有整段硬行证据，直接调用 [`Design.recursive_of_holds`](TheoremIndex.md#pacbf-096)，见[积分器实例](../Tests/PACBFSampledHold.lean#L121)。 |

**独立下游**　[离散示例](../integration/Downstream/IntegralDemo/PACBFSampled.lean#L28) 仅从主库总入口引入项目接口。当前范围 $0\le u\le1$，原证书覆盖 $0\le u\le2$，辅助行 $\nu\ge0$。在最优解 $(u,\nu,r,\delta)=(0,0,1,0)$ 下，固定 $r=1$ 的候选主行为 $x((x-1)^2+u)$。取 $x=1$ 时，[实际输入取等但存在严格正的竞争行](../integration/Downstream/IntegralDemo/PACBFSampled.lean#L55)。取 $x=0$ 时两种激活同时成立。若改取 $\nu=1$，主行上确界仍为零，但[辅助行未取等](../integration/Downstream/IntegralDemo/PACBFSampled.lean#L73)。

从 $x_0=2$ 按 $x_{k+1}=\max(x_k-1,0)+u_k$ 执行。两种[首次激活序号](../integration/Downstream/IntegralDemo/PACBFSampled.lean#L93)分别为 1 和 2。以非负半轴为每个时刻的集合，得到以下[独立调用](../integration/Downstream/IntegralDemo/PACBFSampled.lean#L116)。

```lean
theorem all_depths (N k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    Program.Recursive Q step N k x := by
  apply (Program.recursive_iff_exists_invariant Q step).mpr
  refine ⟨fun _ ↦ Ici 0, hx, ?_, ?_, ?_, ?_⟩
  · exact fun i _ y hy ↦ (Q i y).isFeasible_iff.mp ⟨best, (optimal i y hy).1⟩
  · exact fun i _ y hy ↦ ⟨best, optimal i y hy⟩
  · exact fun _ _ _ _ _ _ ↦ ⟨_, rfl⟩
  · rintro i _ y _ w hw u rfl
    exact add_nonneg (le_max_right _ _) hw.1.1.1.1
```

只把转移改成 $x_{k+1}=x_k-1+u_k$，同一个双激活最优解就会把零状态送到 $-1$，[一步递归失败](../integration/Downstream/IntegralDemo/PACBFSampled.lean#L130)。此例检验离散程序接口。连续动力学和零阶保持的证据见[反例 130](Assumptions.md#pacbf-130)。

```sh
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.PACBFSampled
lake -d integration/Downstream --no-cache env leanchecker --verbose IntegralDemo.PACBFSampled
```

<a id="pacbf-acc"></a>

## 第 6.2.3 节的 ACC 时变力界、恢复与鲁棒安全

从总入口可查询以下声明。若要把采样点的决策保持到下一时刻，先找整段可用的力区间，再用它构造 `RobustGap.program`。单次程序可行后，仍须检查实际轨迹。

```lean
import ILeanSafeAutonomyCBF

open SafeAutonomyCBF.PACBF

#check ForceBounds.mem_iff
#check ForceBounds.exists_critical_times
#check ForceBounds.holds_iff_end
#check ForceBounds.holds_of_margin
#check RecoveryOn.recovered_iff
#check RecoveryOn.positive_iff
#check RecoveryOn.crossing
#check RobustGap.row_iff
#check RobustGap.safe_on
#check RobustGap.program
#check RobustGap.feasible_iff
#check RobustGap.isFeasible_iff
#check Program.robustRun_of_tube
#check Program.RobustRun.paths
```

| 需要回答的问题 | 如何调用 |
| --- | --- |
| 恒力能否保持到段末？ | [式 (6.23)](Chapter6Coverage.md#acc-force) 的 `mem_iff` 只查一个时刻。`exists_critical_times` 分别取下界最大值和上界最小值，二者可出现在不同时刻。若制动与驱动系数均不增，可用 `holds_iff_end` 只查终点。若只知道两个力界的 Lipschitz 常数，可用 `holds_of_margin` 在起点按段长收紧。 |
| 保持力相同能否复用原巡航守卫？ | 还需[检查实际辅助指令](#execution)。本例中重建一致当且仅当 $\nu=0$ 且 $r=1$，此时逐段 $p=1/10$。若使用其他指令，应在实际辅助状态上检验当前硬行并传递终点。 |
| 负初值何时恢复？ | 对 [`RecoveryOn`](Chapter6Coverage.md#acc-recovery) 给出实际导数并证明 $y'+py\ge0$。`recovered_iff` 和 `positive_iff` 分别检查加权残差积分是否不小于或严格大于初始缺口 $-y(a)$。当 $y(a)<0$、$p\ge0$、残差有统一正下界 $\varepsilon$ 且解覆盖到 $a-y(a)/\varepsilon$ 时，`crossing` 给出唯一过零时刻及其后在本段内的严格正性。 |
| 同一决策能否抵抗全部扰动？ | 在[车距模型](Chapter6Coverage.md#acc-robust)中取 $b'=s+w$、$s'=-\mathrm{acc}-e$、$p'=\nu$。给定非负扰动半径 $\rho,\sigma$ 和 $p\ge0$，用 `row_iff` 将最坏行展开到任意允许的 $w,e$。再向 `safe_on` 提交实际动力学、初始车距余量与罚权及收紧层非负、整段扰动界和执行行。 |
| 只想知道程序是否可行？ | 加速度关于力单调不减、$\nu\ge-p$ 与 $r\ge0$ 均无上限且松弛量自由时，按[判据示例](../integration/Downstream/IntegralDemo/AdaptiveCruise.lean#L62)调用 `isFeasible_iff`。已有具体决策时按[策略示例](../integration/Downstream/IntegralDemo/AdaptiveCruise.lean#L78)调用 `feasible_iff`。 |
| 能否沿同一策略连续执行多步？ | 对[指定策略](Chapter6Coverage.md#acc-policy)，逐步证明域内决策可行、每个扰动都有解、每条解在整段满足要求且终点进入下一步的域。用 `robustRun_of_tube` 归纳，再用 `RobustRun.paths` 对给定扰动序列提取可拼接的路径及末端可行性。 |

[反例 124](../Tests/Counterexamples/PACBFForce.lean#L43) 在自设的 $0.1$ 秒下降段上展示起点合法的制动力如何立即越界。[收紧正例](../Tests/Counterexamples/PACBFForce.lean#L59)验证修正后的常力。归一化时分别核对[权重和](../Tests/PACBFCalibration.lean#L23)与[单位质量输入力的平方上界](../Tests/PACBFCalibration.lean#L39)，扣除阻力后的净加速度须[另行估计](../Tests/PACBFCalibration.lean#L79)。[反例 121 的恢复检验](../Tests/PACBFRecovery.lean#L36)说明严格递增的负水平也可始终达不到零。

[独立下游](../integration/Downstream/IntegralDemo/AdaptiveCruise.lean)先单独验证[标量恢复](../integration/Downstream/IntegralDemo/AdaptiveCruise.lean#L38)，再取单位质量、单位重力加速度、零阻力，令两种扰动在每个单位保持段内分别取 $[-1,1]$ 中的常数。从 $(b,s)=(0,1)$ 出发，固定 $u=-1$，在 $b\ge0, s\ge1$ 内[验证策略](../integration/Downstream/IntegralDemo/AdaptiveCruise.lean#L106)，并对任意有限步数[提取安全轨迹](../integration/Downstream/IntegralDemo/AdaptiveCruise.lean#L116)。此例只验证所选可行策略，不主张其最优。

```powershell
lake build Tests.Counterexamples.PACBFForce Tests.PACBFCalibration Tests.PACBFRecovery
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.AdaptiveCruise
lake -d integration/Downstream --no-cache env leanchecker --verbose IntegralDemo.AdaptiveCruise
```

<a id="pacbf-hold"></a>

### P1-03 · 怎样用保持裕量验证一个采样段

[主库](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveHoldMargin.lean)从 `SafeAutonomyCBF.PACBF` 导出 `Program.reserve` 和 `RobustGap` 下的保持判据。按以下顺序使用，先对每段定义局部时间 $t\in[0,d]$。

1. 令 `Q.reserve m` 仅收紧主行。用 `Q.feasible_reserve_iff` 核对原决策及其初始裕量。物理力盒、代价、软约束保持原样。
2. 在预计的可达范围内，给出 $a(t)-a(0)\le At$、$s(0)-s(t)\le St$、$b(0)-b(t)\le Bt$ 与 $s(t)-\rho+r b(t)\ge L$。由 `row_increment` 检查符号，`row_lower_of_rates` 给出下界。参数含义见[保持裕量](Chapter6Coverage.md#hold-margin)。
3. 对非负 $p_0,\nu,r$，以 `row_on_of_reserve` 验证整段主行，以 `safe_on_of_reserve` 将实际导数、初值和扰动界接到安全结论。多段重复使用前还要重新核对后继状态、解存在性和选取规则。

[独立下游](../integration/Downstream/IntegralDemo/PACBFHold.lean)只导入总入口和 Mathlib。它取 $d=1$，$b=9/2-t-t^2/2$、$s=-t$、$a=2t$、$w=-1$、$e=1-2t$，扰动半径、初始罚权、速率和末权均为 1。取 $(A,S,B,L)=(2,1,3/2,1)$，采样时[同一决策可行当且仅当 $m\le6$](../integration/Downstream/IntegralDemo/PACBFHold.lean#L41)（限定 $m\ge0$）。[精确多项式](../integration/Downstream/IntegralDemo/PACBFHold.lean#L77)为 $6-5t/2-3t^2-t^3/2$，[线性下界](../integration/Downstream/IntegralDemo/PACBFHold.lean#L82)为 $6-6t$。两者在终点均取零。[实际安全](../integration/Downstream/IntegralDemo/PACBFHold.lean#L94)包括终点。以下为该文件中验证整段主行的代码。

```lean
theorem full_hold : (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ R t) ∧ R 1 = 0 := by
  refine ⟨row_on_of_reserve zero_le_one zero_le_one zero_le_one ha hs hb hl budget, ?_⟩
  rw [polynomial]
  norm_num
```

```powershell
lake --no-cache build Tests.Counterexamples.PACBFHold Tests.PACBFHoldReserve
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.PACBFHold
lake -d integration/Downstream --no-cache env leanchecker --verbose IntegralDemo.PACBFHold
```

<a id="racbf"></a>

## 第 6.3 节的 RACBF 与定理 6.4

使用 `v0.6.0` 时，只需导入总入口。先选定物理输出 $b$、辅助输出 $r$ 及两组增益。在同一条增广轨迹上分别检查余量 $b-r$ 和下界 $r$。

```lean
import ILeanSafeAutonomyCBF

open SafeAutonomyCBF.RACBF

#check Data
#check IsRACBFWith
#check IsRACBF
#check IsRACBFWith.expanded_iff
#check IsRACBFWith.exists_isMaxOn
#check IsRACBFWith.exists_isMaxOn_free
#check IsRACBFWith.add_rows
#check IsRACBFWith.inputs_iff
#check IsRACBFWith.exists_aux_iff
#check IsRACBFWith.region_on
#check IsRACBFWith.aux_on
#check IsRACBFWith.mem_on
#check IsRACBFWith.project_on
#check IsRACBFWith.physical_of_aux_nonneg
#check IsRACBFWith.forwardInvariant_of_feedback
#check IsRACBFWith.physical
```

| 需要回答的问题 | 如何调用 |
| --- | --- |
| 如何固定定义 6.2 的见证？ | [式 (6.24)–(6.30)](Chapter6Coverage.md#racbf-definition) 使用 `IsRACBFWith` 固定同一阶数、输出及增益。`region` 只检查余量链，`safe` 还要求辅助状态属于 `auxRegion`。式 (6.30) 的上确界条件覆盖整个 `region`。若实现使用 Lie 导数展开，提交两条链的 `Expandable` 假设后，用 `expanded_iff` 对照实际输入。 |
| 怎样从上确界得到输入？ | 若当前状态在 `region` 内且 `decisions` 紧，`exists_isMaxOn` 给出满足两行的最大值点。若辅助输入取遍全空间，则 `exists_isMaxOn_free` 只要求物理输入集紧，且可令辅助行取等。这些是逐点选择结论。已有反馈时，直接验证其输出属于 `inputs`，另行核查反馈正则性。 |
| 能否消去辅助输入？ | [备注 6.4](Chapter6Coverage.md#racbf-adapt) 的 `add_rows` 表明两行相加消去 $\nu$。用 `inputs_iff` 检查同一个 $\nu$ 满足辅助输入界，且辅助行值落在 $[0,\mathrm{combined}]$ 内。当辅助输入取遍全空间时，`exists_aux_iff` 将存在性化为物理输入合法且行值之和非负。该判据逐点使用，不能单凭它保证后继可行。 |
| 怎样证明实际轨迹安全？ | [定理 6.4 条件版](Chapter6Coverage.md#racbf-safety) 中，`region_on` 与 `aux_on` 分别保持余量链和辅助链。向 `mem_on` 提交负侧符号、实际增广解、完整初值与沿解执行证据。`project_on` 同时给出物理解及 $0\le r\le b$。若已另证 $r$ 全段非负，可用 `physical_of_aux_nonneg` 直接推出物理安全。 |
| 怎样使用全时结论？ | 对每个状态都能验证实际反馈时，`forwardInvariant_of_feedback` 给出两个集合交集的前向不变性。若已给出整条半轴上的解，用 `physical` 检验全程 $b\ge0$。全局解的存在性需另证。 |

**一阶下游示例。** [两个标量积分器](../integration/Downstream/IntegralDemo/RACBF.lean#L18) 取 $\dot x=u,\ \dot r=\nu$，输入均无界，输出和增益均为恒等函数。[辅助行](../integration/Downstream/IntegralDemo/RACBF.lean#L62)为 $\nu+r$，[余量行](../integration/Downstream/IntegralDemo/RACBF.lean#L69)为 $u-\nu+x-r$。取[全局 Lipschitz 反馈](../integration/Downstream/IntegralDemo/RACBF.lean#L82) $(u,\nu)=(t+3-x,t+2-r)$，两行分别为 $t+2$ 和 $1$，由[实际选择](../integration/Downstream/IntegralDemo/RACBF.lean#L89)构成[定义证书](../integration/Downstream/IntegralDemo/RACBF.lean#L100)。固定 $\nu$ 后还可增大 $u$，故此例[没有最大值点](../integration/Downstream/IntegralDemo/RACBF.lean#L114)。

从 $(x,r)=(2,1)$ 出发，[实际解](../integration/Downstream/IntegralDemo/RACBF.lean#L145)为 $(t+2,t+1)$，沿解[施加的输入](../integration/Downstream/IntegralDemo/RACBF.lean#L135)恒为 $(1,1)$。若起点改取 $(0,2)$，辅助行通过而余量行为 $-1$，[这对输入不合格](../integration/Downstream/IntegralDemo/RACBF.lean#L125)。示例分别调用[前向不变性](../integration/Downstream/IntegralDemo/RACBF.lean#L161)、[闭段投影](../integration/Downstream/IntegralDemo/RACBF.lean#L166)和[全时物理安全](../integration/Downstream/IntegralDemo/RACBF.lean#L176)。

**升至二阶时。** 一阶示例的辅助初值只需 $r(0)\ge0$。在[反例 125](Assumptions.md#racbf-125)中，恒等增益还要求 $\dot r(0)+r(0)\ge0$。其初值为 $(r,\dot r)=(1,-3)$，第二个条件失效。用[二阶对照](Chapter6Coverage.md#racbf-125)核查为什么保持全部余量层仍可能失去物理安全。

```powershell
lake build Tests.Counterexamples.RACBFInitial
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.RACBF
lake -d integration/Downstream --no-cache env leanchecker --verbose IntegralDemo.RACBF
```

<a id="racbf-qp"></a>

### 第 6.3.1 节 · 选择 RACBF 优化接口

[逐式核查](Chapter6Coverage.md#tracking631)给出式 (6.31)–(6.33) 和备注 6.5–6.6 的假设。若先前的证书基于静态输入，当前输入盒仍然要单独检验。

```lean
import ILeanSafeAutonomyCBF

open SafeAutonomyCBF.RACBF

#check SafeAutonomyCBF.RACBF.error
#check NormalAt.residual
#check NormalAt.degenerate_iff
#check Design.point
#check Design.command_iff
#check Design.projected_iff
#check Design.retarget_iff
#check Design.isQP_iff
#check Design.optimum_iff
#check Design.unique_optimum
#check Design.Admissible
#check Design.IsOptimal
#check Design.FeasibleOn.safe_on
#check Design.recursive_of_buffered
#check covers_linear
#check reserve_on
#check physical_of_reserve
```

| 想要的结论 | 调用与核验 |
| --- | --- |
| 构造跟踪行 | 用 [error](../ILeanSafeAutonomyCBF/Adaptive/RelaxationTracking.lean#L32) 和正规形坐标。检查 (6.31) 中的移动目标及零误差点退化。 |
| 检查一个物理输入 | [command_iff](../ILeanSafeAutonomyCBF/Synthesis/RelaxationQP.lean#L92) 在自由辅助输入下检验物理域、当前盒和合并行。辅助控制受限时改用 [feasible_iff](../ILeanSafeAutonomyCBF/Synthesis/RelaxationQP.lean#L78) 保留联合见证。 |
| 证明 QP 有唯一最优解 | [isQP_iff](../ILeanSafeAutonomyCBF/Synthesis/RelaxationGeometry.lean#L103) 检查二次目标及静态域。[unique_optimum](../ILeanSafeAutonomyCBF/Synthesis/RelaxationGeometry.lean#L183) 另需逐点可行、物理域紧、物理努力连续且严格凸、辅助域凸及证书。 |
| 从反馈得到闭段安全 | 用 [FeasibleOn](../ILeanSafeAutonomyCBF/Synthesis/RelaxationQP.lean#L56) 绑定共同轨迹和实际执行行，再调用定理 6.4 的过程推论。 |
| 按时间网格执行 | 按每一硬行给出损失上界。参照[实际调用](../Tests/RACBFRecursion.lean#L96)检验所有最优保持的解存在、损失预算、后继状态域与终点。 |
| 抵御有界动力学噪声 | [reserve_on](../ILeanSafeAutonomyCBF/Adaptive/RelaxationNoise.lean#L69) 使用平移后的辅助链。对相同解核实每层方向导数损失，再用 [physical_of_reserve](../ILeanSafeAutonomyCBF/Adaptive/RelaxationNoise.lean#L170)。 |

**独立下游实例**　[新的下游文件](../integration/Downstream/IntegralDemo/RelaxationQP.lean)从总入口取得主库接口，并复用下游自己构造的[一阶证书](../integration/Downstream/IntegralDemo/RACBF.lean#L100)。将物理输入限制到 $[1,2]$，从 $(2,1)$ 出发，取 $u=1,\nu=\delta_r=0$。得到 $x=t+2,r=1$。

- [逐点可行与实取](../integration/Downstream/IntegralDemo/RelaxationQP.lean#L52)分别调用投影与最优解实取接口。将平方努力改成标量恒等函数，即得到[非二次目标](../integration/Downstream/IntegralDemo/RelaxationQP.lean#L46)。
- [任意竞争者的运行成本下界](../integration/Downstream/IntegralDemo/RelaxationQP.lean#L96)只用 $u\ge1$ 和另外两项非负，因此对任意可行轨迹都成立。给定控制恰好达到 1。由此分别证明[逐点最优](../integration/Downstream/IntegralDemo/RelaxationQP.lean#L104)及[任意正时域的积分最优](../integration/Downstream/IntegralDemo/RelaxationQP.lean#L108)，并从同一过程推出[物理安全](../integration/Downstream/IntegralDemo/RelaxationQP.lean#L113)。
- 一般问题未必有与状态无关的共同下界及达到该界的可行过程。参见[反例 126](Assumptions.md#racbf-126)和[参考值比较](Chapter6Coverage.md#target631)。

```powershell
lake build Tests.Counterexamples.RACBFHorizon Tests.RACBFRecursion Tests.RACBFTracking
lake build Tests.RACBFTarget Tests.RACBFNoise Tests.RACBFScope
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.RelaxationQP
lake -d integration/Downstream --no-cache env leanchecker --verbose IntegralDemo.RelaxationQP
```

<a id="racbf-feedback"></a>

#### 如何从冻结最优解得到局部 Lipschitz 反馈

[反例 139](Assumptions.md#racbf-139) 说明，逐点取得唯一最优解后仍需估计不同参数下的解。对于两个标量输入，可以使用 [`SafeAutonomyCBF.RACBF.Halfspace`](../ILeanSafeAutonomyCBF/Synthesis/RelaxationFeedback.lean)。该接口接受 `PointProblem (ℝ × ℝ)`，因此也能直接用于 [`RACBF.Design.point`](../ILeanSafeAutonomyCBF/Synthesis/RelaxationQP.lean#L47)。

1. 写出参数域和主行 $a u+c\nu\ge d$，证明所有可行点都满足该行。检查输入努力代价为 $u^2+\nu^2$，松弛罚权严格为正。
2. 用 `Halfspace.project a c d` 生成决策。证明 $a^2+c^2>0$，再核验该决策满足**完整**程序，尤其是零松弛时的 CLF 行。调用 [`optimal_iff`](../ILeanSafeAutonomyCBF/Synthesis/RelaxationFeedback.lean#L66) 得到最优性的充要条件。
3. 若只需要投影公式的正则性，使用 [`locallyLipschitzOn`](../ILeanSafeAutonomyCBF/Synthesis/RelaxationFeedback.lean#L93)。若要证明任一逐点求解器的选择在指定域上局部 Lipschitz，使用 [`feedback`](../ILeanSafeAutonomyCBF/Synthesis/RelaxationFeedback.lean#L120)。紧域上可通过 `LocallyLipschitzOn.exists_lipschitzOnWith_of_compact` 得到共同常数，参见[一维切片](../Tests/RACBFFeedback.lean#L86)和[二维联合状态](../Tests/RACBFFeedback.lean#L269)。

**独立下游**　[两参数程序](../integration/Downstream/IntegralDemo/RACBFFeedback.lean#L22)取 $p\in\mathbb R,\ q\le1$。最小化 $u^2+\nu^2+2\delta^2$，约束为 $pu-2\nu\ge q,\ -1\le u\le1,\ \nu\ge-1,\ \delta\ge u-1/2$。由主行投影得到

$$
(u^*,\nu^*,\delta^*)=\left(\frac{p\max(0,q)}{p^2+4},\frac{-2\max(0,q)}{p^2+4},0\right).
$$

[额外约束的裕量](../integration/Downstream/IntegralDemo/RACBFFeedback.lean#L35)来自 $|u^*|\le1/4,\ \nu^*\ge-1/2,\ u^*-1/2\le-1/4$。据此验证[唯一最优](../integration/Downstream/IntegralDemo/RACBFFeedback.lean#L62)。主行[恰在 $q\ge0$ 时取等](../integration/Downstream/IntegralDemo/RACBFFeedback.lean#L80)。[任意最优选择](../integration/Downstream/IntegralDemo/RACBFFeedback.lean#L67)在整个参数域局部 Lipschitz，包括切换点。

下列调用节选自独立项目。`strip`、`program`、`normal_pos` 和 `feasible` 均由下游定义或证明。该文件只导入主库总入口及 Mathlib。

```lean
theorem optimal_feedback {k : ℝ × ℝ → (ℝ × ℝ) × ℝ}
    (hk : ∀ x ∈ strip, (program x).IsOptimal (k x)) : LocallyLipschitzOn strip k :=
  Halfspace.feedback (Q := program) (a := Prod.fst) (b := fun _ ↦ -2) (d := Prod.snd)
    LipschitzWith.prod_fst.locallyLipschitz.locallyLipschitzOn
    (LocallyLipschitz.const _).locallyLipschitzOn
    LipschitzWith.prod_snd.locallyLipschitz.locallyLipschitzOn
    (fun x _ ↦ normal_pos x) (fun _ _ _ ↦ rfl) (by norm_num [program])
    (fun _ _ _ hz ↦ hz.1.1) (fun _ hx ↦ feasible hx) hk
```

在仓库根目录复验反例、正例和独立下游。

```powershell
lake --no-cache build Tests.Counterexamples.RACBFFeedback Tests.RACBFFeedback
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.RACBFFeedback
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.RACBFFeedback
```

<a id="execution"></a>

#### 如何从采样递归证明实际指令在每条解上可行？

从总入口导入 [`AdaptiveExecution`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveExecution.lean) 和 [`AdaptiveConsistency`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveConsistency.lean) 的声明。先确定对象是任意最优决策，还是已给定的一条可行策略。

| 已有证据 | 下一步 |
| --- | --- |
| 给定端点关系 `step` 上的 `Program.Recursive` | 定义不带安全筛选的 `flow`，保留扰动和完整路径。用 `Sampled.along_of_invariant` 在实际前缀上分别证明 `Covers`、`AllValid`、`Realizable`，再用 [`robustOptimal_of_coverage`](TheoremIndex.md#ada-035)。 |
| 端点取所有实际路径的像 | 组合 [`penaltyRuns_iff`](TheoremIndex.md#ada-032) 和 [`robustOptimal_iff`](TheoremIndex.md#ada-033)。若缺少某扰动的解，全分支检查仍可能通过，见[反例 140](Assumptions.md#pacbf-140)。 |
| 有确定的最优选择 | 在可达的非终端节点证明选出的决策最优。将 `check` 写成起点正确与闭段逐时守卫的合取，调用 [`RobustOptimal.robustRun`](TheoremIndex.md#ada-036)。 |
| 直接给出可行备用策略 | 从其 `Program.RobustRun` 出发，在每条解上核实 `SameHard` 与重建可行。用 [`robustRun_checked_iff`](TheoremIndex.md#pacbf-132) 的反向，再用 [`RobustRun.heldFeasible`](TheoremIndex.md#pacbf-133)。若策略改变，须重验一致性，见[反例 141](Assumptions.md#pacbf-141)。 |

**独立下游**　[完整文件](../integration/Downstream/IntegralDemo/PACBFExecution.lean)只使用主库总入口和 Mathlib。自建两维状态 $(x,p)$ 与一条软行 $\delta\ge p$，在 $x\ge1,\ p\ge0$ 上[唯一最优决策](../integration/Downstream/IntegralDemo/PACBFExecution.lean#L45)为 $(u,\nu,r,\delta)=(0,1,1,p)$。实际模型用单位闭区间上的显式轨迹定义，允许区间外任意延拓。

$$
x(t)=x_0+ut+\omega t(1-t),\qquad p(t)=p_0+\nu t,\quad\omega\in\{-1,1\}.
$$

[导数](../integration/Downstream/IntegralDemo/PACBFExecution.lean#L71)为 $(u+\omega(1-2t),\nu)$。两条路径共用端点 $(x_0,p_0+1)$。从 $(1,0)$ 出发，[中点](../integration/Downstream/IntegralDemo/PACBFExecution.lean#L109)分别为 $x=5/4,3/4$。采样点下界 $1$ 无法直接搬到段内，整段下界 $3/4$ 对两条路径均成立。沿解重建保持 $\nu=r=1$，以 $p(t)$ 更新松弛。若一直使用起点松弛，[任何正时刻](../integration/Downstream/IntegralDemo/PACBFExecution.lean#L156)都会违反软行。下游证明覆盖[任意有限步](../integration/Downstream/IntegralDemo/PACBFExecution.lean#L128)，包含实际辅助状态向后继的传递。

下列是[下游最后一步](../integration/Downstream/IntegralDemo/PACBFExecution.lean#L151)，沿用该文件中对 `checked` 和模型的定义。

```lean
theorem execute (n : ℕ) :
    Program.RobustRun Q pick flow
      (fun i z t a ↦ good i z t a ∧ (current i t a).HeldFeasible z) 1 n 0 (1, 0) :=
  (checked ⟨le_rfl, le_rfl⟩ n).heldFeasible
```

在仓库根目录复验[两个 300 段保证](../Tests/PACBFCommand.lean#L115)、两个反例和独立下游。

```powershell
lake --no-cache build Tests.PACBFCommand Tests.Counterexamples.PACBFBranches Tests.Counterexamples.PACBFCommand
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.PACBFExecution
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.PACBFExecution
```

<a id="adaptive-boundary"></a>

#### 末罚权系数为零时，如何比较两个可行物理输入集合？

先用 `P.slope = 0` 识别高阶边界。末罚权集合 `G` 传给 `penaltyCommands`。若确有额外的动态辅助输入上限 $M$，才将 `P` 换成 `auxCap P M`。两项限制可以独立使用。计算中保留实际联合域和同一辅助输入，不从目标函数分母推定任何硬上限。

| 已知条件 | 可用定理 |
| --- | --- |
| 末罚权集合可能没有非负元素 | [`zero_slope_iff`](TheoremIndex.md#ada-037) 分别检查允许的非负末权和满足执行行的联合输入。若已知有非负元素，用 [`zero_slope_eq`](TheoremIndex.md#ada-038) 消去末权限制。 |
| 只知道联合域下界或两上限的次序 | [`auxCap_empty`](TheoremIndex.md#ada-040) 判定上下界冲突，[`auxCap_mono`](TheoremIndex.md#ada-039) 传递可行见证。 |
| 已把联合域化为 $u\in[l,h],\ \nu\ge L$，主行偏置化为 $u-a+c\nu$ | 辅助输入无上界且 $c>0$ 时用 [`zero_slope_full`](TheoremIndex.md#ada-041)。上限满足 $M\ge L$ 且 $c\ge0$ 时用 [`auxCap_projection`](TheoremIndex.md#ada-042)。 |
| 已证 $U_P(M)=[\max(l,a-cM),h]$，且 $c>0$ | 若对照投影为 $[b,h]$ 且 $l<b\le h$，用 [`auxCap_compare`](TheoremIndex.md#ada-043) 比较包含方向。若 $l\le h$，用 [`auxCap_full_iff`](TheoremIndex.md#ada-044) 判定是否覆盖全盒，后者不需要对照投影。 |

两条比较定理都要求传入投影等式 `hp`。在上表的限幅模型中，先比较 $M$ 和 $L$。若 $M<L$，用 `auxCap_empty` 得到空集。若 $M\ge L$，且末权集合含非负元素、$c>0$，可用 `auxCap_projection` 构造 `hp`，再应用门槛判据。跳过这一步可能颠倒包含方向，见[区间核查算例](Chapter6Coverage.md#adaptive-boundary)。

**独立下游示范**　[完整文件](../integration/Downstream/IntegralDemo/AdaptiveBoundary.lean)从总入口导入理论库，自行定义两个冻结程序，未导入项目示例或测试。物理盒为 $[-3,5]$，两侧均有 $\nu\ge1$ 和软行 $\delta\ge\nu+1$。PACBF 侧主行为 $u-5+2\nu\ge0$，末权集合为 $[3,5]$。对照程序要求 $\nu\le u$，[投影](../integration/Downstream/IntegralDemo/AdaptiveBoundary.lean#L34)为 $[1,5]$。

下列代码摘自[下游投影证明](../integration/Downstream/IntegralDemo/AdaptiveBoundary.lean#L62)，使用同文件的 `P`、`U`、`domain`、`offset` 和 `admissible`。

```lean
theorem invariant (M : ℝ) : U M = penaltyCommands (auxCap P M) univ :=
  zero_slope_eq (auxCap P M) rfl admissible

theorem increasing : Monotone U := fun _ _ h ↦ auxCap_mono P h

theorem below {M : ℝ} (hm : M < 1) : U M = ∅ :=
  auxCap_empty P (fun u ν h ↦ ((domain u ν).mp h).2) hm

theorem projection {M : ℝ} (hm : 1 ≤ M) : U M = cut (-3) 5 (5 - 2 * M) :=
  auxCap_projection P rfl domain offset (by norm_num) admissible hm
```

末权集合 $[3,5]$ 不含零，仍给出相同投影。若只允许[负末权](../integration/Downstream/IntegralDemo/AdaptiveBoundary.lean#L51)，投影为空。[对全部实数上限的比较](../integration/Downstream/IntegralDemo/AdaptiveBoundary.lean#L84)在 $M=2$ 处切换，[完整覆盖](../integration/Downstream/IntegralDemo/AdaptiveBoundary.lean#L73)当且仅当 $M\ge4$。该算例还[逐项验证](../integration/Downstream/IntegralDemo/AdaptiveBoundary.lean#L98)了 $M=1,2,3$ 三个实例。原书对应模型及其条件见[反例 142](Assumptions.md#adaptive-142)。

在仓库根目录复验两侧证书、比较定理与独立项目。

```powershell
lake --no-cache build Tests.PACBFBoundary Tests.RACBFBoundary Tests.Counterexamples.AdaptiveBoundary
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.AdaptiveBoundary
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.AdaptiveBoundary
```

<a id="adaptive-comparison"></a>

### 第 6.3.2 节 · 比较两个设计

先写清楚要比较的对象。以下接口位于 `SafeAutonomyCBF.AdaptiveComparison`，见[假设与证明](Chapter6Coverage.md#projection632)。

| 需要判断的内容 | 入口及使用条件 |
| --- | --- |
| 两种方法接受哪些物理输入 | 固定时刻和物理状态。把程序传给 `penaltyCommands` 和 `relaxationCommands`。前者取 `Set.univ` 对应自由末罚权，取 `Set.Iic M` 对应另加上界。若限制的是动态辅助输入，请用[辅助输入限幅](#adaptive-boundary)。调用 `comparison` 前核对[七项前提](Chapter6Coverage.md#projection632)。 |
| 同一轨迹是否可被接受 | 给出实际导数。有限段用 `finite_comparison`，无限域还需用 `relaxation_iff_bounded_penalty` 区分逐时选权和统一上界。 |
| 递归保证能否迁移 | `Sampled.penalty_iff` 只接回端点递归。真实扰动和保持段须[另验执行分支](#execution)。`Sampled.relaxation_iff` 接回原 RACBF 接口。`some_transfer` 沿一条执行正向匹配，`all_transfer` 需要反向覆盖全部目标最优执行。 |
| 维数较少是否有成本优势 | `dimension_order` 给出实际决策类型的维数比较。指定统一模型后用 `model_order`，有附加成本时用 `total_cost_iff`。 |
| 引入混合约束能保证什么 | `Hybrid.Rows` 是项目一阶扩展，`Hybrid.Execution` 要求真实导数和合格初值，`Hybrid.safe_on` 给出闭段安全。 |

<a id="ada-004-call"></a>

**直接比较两个冻结程序**　[ADA-004](TheoremIndex.md#ada-004) 允许两侧采用不同的辅助状态。令 `h` 为 `comparison` 的返回值。`h.1` 给出 $U_R\subseteq U_P$，`h.2.1.mpr` 把合并行的负值见证变为真包含，`h.2.2.mpr` 把整个投影上的非负性变为相等。末罚权非负且不另设上限。若另加上限，应重新使用 `capped_iff`。

- **真包含**　[反例 127 的独立测试](../Tests/AdaptiveComparisonPremises.lean#L38)用正斜率和联合硬域见证处理 PACBF 侧。RACBF 侧传入从零开始的证书，检查 $0\le t$ 和辅助输入自由。取 $u=-3$，合并行等于 $-1$。
- **相等**　[下游设计](../integration/Downstream/IntegralDemo/AdaptiveProjection.lean#L25)把原 PACBF 设计的物理系统和整套时变输入界都换成 RACBF 设计所用的数据。此时可用两个 `rfl` 提供对应等式，无需移用旧物理系统的 PACBF 证书。对 $t\ge0,\ x>0$，联合硬域见证为 $(1,0)$，末罚权系数为 $x$。在 $[1,2]$ 上有 $H(u)=u+x>0$，所以[两侧投影均为该区间](../integration/Downstream/IntegralDemo/AdaptiveProjection.lean#L31)。

**可直接运行的示例**　从总入口组合两条方向相反的等价式，消去严格正这一中间条件。固定物理路径和时间段以后再选增益。第二个例子按相对阶判断维数。

```lean
import ILeanSafeAutonomyCBF

open Set SafeAutonomyCBF.AdaptiveComparison

#check free_iff
#check capped_iff
#check comparison
#check relaxation_iff_bounded_penalty
#check Sampled.some_transfer
#check Sampled.all_transfer
#check Hybrid.positive_on

example {a d : ℝ} {x u : ℝ → ℝ}
    (h₀ : 0 < x a)
    (hd : ∀ t ∈ Icc a d, HasDerivWithinAt x (u t) (Icc a d) t)
    (hu : ContinuousOn u (Icc a d)) :
    PenaltyTrace (Icc a d) x u ↔
      ∃ k : ℝ, 0 < k ∧ RelaxationTrace (Icc a d) x u
        (fun z ↦ k * z) (fun z ↦ k * z) := by
  obtain ⟨hp, hr⟩ := finite_comparison h₀ hd hu
  exact hp.trans hr.symm

example (m : ℕ) (hm : 0 < m) :
    Module.finrank ℝ ((ℝ × ℝ) × ℝ) < Module.finrank ℝ (PenaltyDecision ℝ m) ↔
      2 ≤ m :=
  (dimension_order ℝ hm).1
```

[独立下游算例](../integration/Downstream/IntegralDemo/AdaptiveComparison.lean#L26)取 $x=2-t,\ u=-1,\ 0\le t\le1$，直接证明 PACBF 与单位增益 RACBF 都接受该路径。另取 $r=1/2,\ \nu=0,\ p=2,\ k=1$，验证[混合双行与严格正性](../integration/Downstream/IntegralDemo/AdaptiveComparison.lean#L40)。[反例 127](Assumptions.md#adaptive-127)展示改动罚权上界后应怎样重新判定。

```powershell
lake build Tests.Counterexamples.AdaptiveComparison Tests.AdaptiveComparison Tests.AdaptiveComparisonPremises
lake build Tests.AdaptiveTrajectory Tests.AdaptiveSimulation Tests.AdaptiveHybrid
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.AdaptiveComparison IntegralDemo.AdaptiveProjection
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.AdaptiveComparison
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.AdaptiveProjection
```

<a id="racbf-threshold"></a>

#### 怎样证明每个双链合格状态的冻结 QP 都有解？

从总入口导入 `SafeAutonomyCBF.RACBF.Gap`。记 `F v b r q` 为给定状态的完整冻结程序可行。各个状态可以分别选取物理输入、辅助输入及松弛。`Qualified` 只列两链的零层和一级条件。若要求这四个量都严格为正，选用 `StrictQualified`，保留相同的速度域。

| 要提供的证据 | 作用 |
| --- | --- |
| 逐点判据 `hf` | 将 `F v b r q` 证明为最小可用加速度 `a v` 不超过 `cap`。可从 [`box_iff`](TheoremIndex.md#racbf-059) 和软行的可行松弛入手。 |
| 速度条件 `hV`、`hd`、`hmin` | 指定域内的速度 $V$，验证 $v_p-V-\rho\le0$，并证明 `floorMargin` 在该点取最小值。不能直接假定车速越大越差。 |
| 合格域与严格域 | 将正增益和上述证据传给 [`uniform_iff`](TheoremIndex.md#racbf-087) 或 [`uniform_strict_iff`](TheoremIndex.md#racbf-088)，得到标量条件。若条件失败，用 [`strict_failure`](TheoremIndex.md#racbf-086) 在同一速度构造严格合格见证。 |

**独立下游**　[实例](../integration/Downstream/IntegralDemo/RACBFThreshold.lean)只导入主库总入口与 Mathlib。速度域为 $(0,10]$，前车速度 $6$，预留量 $2$，两链增益为 $(1/2,2)$，扰动预算为 $(1,1/2)$。自建物理加速度 $a(v,u)=u-v/10$、输入盒 $[-D,2]$ 和软行 $\delta\ge1+\nu$。取 $D\ge0$，使用[逐点消元](../integration/Downstream/IntegralDemo/RACBFThreshold.lean#L34)和[速度下界](../integration/Downstream/IntegralDemo/RACBFThreshold.lean#L47)得到 $g(10)=D-2$。

以下为该文件中对两条公共定理的实际调用，依赖同文件的 `available`、`point_iff`、`worst` 和 `critical`。

```lean
theorem threshold {D : ℝ} (hD : 0 ≤ D) :
    CoversDomain (Ioc 0 10) (1/2) 2 1 6 (available D) ↔ 2 ≤ D := by
  exact (uniform_iff (V := 10) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (worst D) (fun v _ ↦ point_iff hD v)).trans (critical D)

theorem strict_threshold {D : ℝ} (hD : 0 ≤ D) :
    CoversStrict (Ioc 0 10) (1/2) 2 1 6 (available D) ↔ 2 ≤ D := by
  exact (uniform_strict_iff (V := 10) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (worst D) (fun v _ ↦ point_iff hD v)).trans (critical D)
```

- $D=2$ 时，[临界状态](../integration/Downstream/IntegralDemo/RACBFThreshold.lean#L68)为 $(v,b,r,q)=(10,12,2,0)$，此点的[完整可行决策](../integration/Downstream/IntegralDemo/RACBFThreshold.lean#L77)恰好满足 $u=-2,\ \nu=0,\ \delta\ge1$。
- $D=1$ 时，$(v,b,r,q)=(10,25/2,9/4,0)$ 的四个低层值严格为正，两链一级值均为 $1/8$，[冻结程序无解](../integration/Downstream/IntegralDemo/RACBFThreshold.lean#L89)。

原书对应模型另见[制动门槛推导](Chapter6Coverage.md#racbf-threshold)、[三组预算](../Tests/RACBFThreshold.lean#L50)及[反例 143](Assumptions.md#racbf-143)。在仓库根目录复验。

```powershell
lake --no-cache build Tests.RACBFThreshold Tests.Counterexamples.RACBFThreshold
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.RACBFThreshold
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.RACBFThreshold
```

<a id="racbf-exit"></a>

#### 如何从余量变化率判定保持段末是否还有可行解？

[独立下游 RACBFExit](../integration/Downstream/IntegralDemo/RACBFExit.lean)仅导入库总入口和 Mathlib。设两条链的增益及预留量均为 1，扰动为零，物理输入 $u\in[-1/2,1]$，软行 $1+u\le\delta$。初态 $(b,s,r,q)=(9/2+p,-2,2,0)$。在区间 $[0,0.1]$ 保持 $u,\nu$，分别按 $b'=s,\ s'=-u,\ r'=q,\ q'=\nu$ [验证显式运动方程](../integration/Downstream/IntegralDemo/RACBFExit.lean#L41)。

1. 利用 `box_iff`、`matched` 及松弛见证建立[逐点判据](../integration/Downstream/IntegralDemo/RACBFExit.lean#L62)。每次可重新选择决策，可行当且仅当 $m=2s+b-1+1/2\ge0$，且 $m(0)=p$。
2. 调用 [`hasDerivWithinAt_margin`](TheoremIndex.md#racbf-089) 得到[沿程导数](../integration/Downstream/IntegralDemo/RACBFExit.lean#L78) $m'=-2u+s$。用 `margin_upper` 和 `margin_lower_on` 分别从导数上界和下界得到沿程估计。
3. 若导数上界为 $c$ 且 $m(0)+cT<0$，用 [`step_failure`](TheoremIndex.md#racbf-092) 排除重求解。若导数下界为 $c$ 且 $0\le m(0)+cT$，用 [`step_feasible`](TheoremIndex.md#racbf-093) 证明终点有解。应用形状见下方，两条分别使用各自方向的 `hb` 和 `h`。

```lean
open Set SafeAutonomyCBF.RACBF.Gap

example {m dm : ℝ → ℝ} {T c : ℝ} {F : Prop} (hT : 0 ≤ T)
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt m (dm t) (Icc 0 T) t)
    (hb : ∀ t ∈ Icc 0 T, dm t ≤ c) (h : m 0 + c * T < 0) (hf : F ↔ 0 ≤ m T) : ¬ F :=
  step_failure hT hd hb h hf

example {m dm : ℝ → ℝ} {T c : ℝ} {F : Prop} (hT : 0 ≤ T)
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt m (dm t) (Icc 0 T) t)
    (hb : ∀ t ∈ Icc 0 T, c ≤ dm t) (h : 0 ≤ m 0 + c * T) (hf : F ↔ 0 ≤ m T) : F :=
  step_feasible hT hd hb h hf
```

| 起始余量 | 所用估计与结论 |
| --- | --- |
| [$p=0.01$](../integration/Downstream/IntegralDemo/RACBFExit.lean#L131) | 起点有[可行决策](../integration/Downstream/IntegralDemo/RACBFExit.lean#L91)。所有起点可行决策沿显式路径均有 $m'\le-19/20$。四个低层值全段严格为正，终点 $m\le-17/200$，无法重求解。 |
| [$p=0.1$](../integration/Downstream/IntegralDemo/RACBFExit.lean#L146) | 取 $(u,\nu,\delta)=(-1/2,-1,1/2)$，有 $m'\ge-1$。全段余量非负，终点可以重新求解。 |

上述模型只验证一步判据。多步递归时，另需证明每种扰动有实际解且所有后继进入下一可延续集合。见[车辆的可延续子域](Chapter6Coverage.md#racbf-exit)及[反例 144](Assumptions.md#racbf-144)。在根目录复验。

```powershell
lake --no-cache build Tests.Counterexamples.RACBFExit Tests.RACBFContinuation
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.RACBFExit
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.RACBFExit
```

<a id="racbf-acc"></a>

### 第 6.3.3 节 · 判定二阶车辆间距约束

在依赖 `v0.6.0` 的工程中，只导入主库即可使用 `SafeAutonomyCBF.RACBF.Gap`。这里 $b=4$ 米是超出最小安全车距的余量，$s=0$，$(r,q)=(3,0)$，预留 1 米，两个噪声半径均取零。下列命题的参数 $a$ 是扣除阻力后的净加速度。

```lean
import ILeanSafeAutonomyCBF
import Mathlib.Tactic.NormNum

open SafeAutonomyCBF.RACBF.Gap

example (a : ℝ) :
    (∃ ν, 0 ≤ aux (1/10) 1 1 3 0 ν ∧ 0 ≤ main (1/10) 1 0 0 4 0 3 0 a ν) ↔
      a ≤ 3/10 := by
  rw [exists_iff, matched]
  norm_num
```

[独立工程](../integration/Downstream/IntegralDemo/RelaxationGap.lean#L18)还验证临界加速度 $0.30$ 对有界辅助输入也可行，而 $0.35$ 对自由辅助输入都不可行。[受扰轨迹调用](../integration/Downstream/IntegralDemo/RelaxationGap.lean#L34)取 $b(t)=4+t$，在最坏角点用 `safe_on` 提取两层距离下界。迁移到自己的控制器时，先用 `box_iff` 和真实力界判定当前可行性，再分别提供初值与实际导数、每个保持段的控制有效性和后继可行性。更多调用见[车辆程序](../Examples/RACBFProjection.lean#L43)及[最优反馈条件](Chapter6Coverage.md#optimal633)。

```sh
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.RelaxationGap
lake -d integration/Downstream --no-cache env leanchecker --verbose IntegralDemo.RelaxationGap
```

<a id="racbf-hold"></a>

### P1-04 · 怎样选择能在整个采样段共用的辅助输入

导入 `ILeanSafeAutonomyCBF`，打开 `SafeAutonomyCBF.RACBF.Gap`。先固定物理输入，给定一组对应的物理轨迹。把物理输入在时刻 $t$ 的合法性写成 `legal t`，把每条路径的间距、名义相对速度、名义加速度写成 `b i t`、`s i t` 和 `a i t`。

| 需要检查的性质 | 可调用接口 |
| --- | --- |
| 同一常数 $\nu$ 满足整个闭段的两行与力界 | `jointHold_iff`，逐个时刻和路径核对上下界 |
| 是否存在这样的 $\nu$ | `exists_jointHold_iff`，比较不同时刻的下界和上界，要求物理路径族非空 |
| 已知 $q_0=0$ 且 $r_0\ge r_a$ | `aux_on_iff` 和 `jointHold_rest_iff`，直接试终点辅助下界 |
| 实际四维车辆段是否合格 | 将给定力的实际解和速度范围接到[整段等价判据](../Examples/RACBFHoldJoint.lean#L61) |

[独立下游](../integration/Downstream/IntegralDemo/RACBFHold.lean)在 $[0,1]$ 固定物理输入 0，逐时检查它属于 $[-1,1-t]$。取两链增益均为 1，辅助初值 $(2,0)$，预留 1，$s=1/2,\ a=0,\ w\in[-1,1]$。每条路径具有[实际导数](../integration/Downstream/IntegralDemo/RACBFHold.lean#L31)，间距为 $b(t)=x+(1/2+w)t$。

当 $x=5/2$，对每个时刻单独试选从起点开始保持的输入，都有[一个选择](../integration/Downstream/IntegralDemo/RACBFHold.lean#L60)满足该时刻两行。然而 $L(1)=-2/7>U(0)=-1/2$，同一个输入无法兼顾首尾。以下证明直接实例化跨时刻判据。

```lean
theorem no_shared : ¬∃ ν, Test (5 / 2) ν := by
  let w : Error := ⟨0, by norm_num⟩
  have : Nonempty Error := ⟨w⟩
  intro h
  have hc := (exists_jointHold_iff 1 1 0 2 0 legal (b (5 / 2)) s a
    zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one).mp h
  have ht := hc.2 1 (by norm_num) 0 (by norm_num) w
  norm_num [lowerAt, upperAt, response, b, s, a, aux, main] at ht
```

把初始间距增加 1，取 $x=7/2$，[零辅助输入](../integration/Downstream/IntegralDemo/RACBFHold.lean#L83)及[终点下界 $-2/7$](../integration/Downstream/IntegralDemo/RACBFHold.lean#L95)都能覆盖全段。该示例独立验证八条公开结论，未引用仓库的示例或测试模块。

```powershell
lake --no-cache build Tests.Counterexamples.RACBFHold Tests.RACBFHoldReserve
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.RACBFHold
lake -d integration/Downstream --no-cache env leanchecker --verbose IntegralDemo.RACBFHold
```

<a id="high-recovery"></a>

## 第 8.2.3.2 节 · 高相对阶约束的有限时间恢复

[定义与式 (8.39)](Chapter8Coverage.md#degree8232) · [控制能力](Chapter8Coverage.md#authority8232) · [逐段证明](Chapter8Coverage.md#phase8232) · [时间上界](Chapter8Coverage.md#finite8232) · [二阶完整调用](../integration/Downstream/IntegralDemo/HighRecovery.lean)

使用开发版总入口。令 `y 0` 是实际安全输出，`y i` 是沿解的第 $i$ 阶导数。先明确手中的证据。

| 已具备的条件 | 建议接口 | 还要检查什么 |
| --- | --- | --- |
| 受扰动力学及一条实际轨迹 | [`jetOn_of_zero_lower`](TheoremIndex.md#foc-221)、[`jet_top_lower`](TheoremIndex.md#foc-222) | 低层扰动投影消去，所选输入在整段保有共同正下界。 |
| 已有每段固定阶递推及初值 | [`Phase.reach`](TheoremIndex.md#foc-231) 与 `Steps.segment` | 每段按正目标期限结束。物理低阶量要衔接，辅助函数在新阶段按新条件初始化。导数序列整段共用时可用 `Steps.cons`。 |
| 只知道从每个允许的起点能再走一段 | [`recovery_by`](TheoremIndex.md#foc-240) | 证 `CanAdvance`，给出重启集合、每段上界 `L` 及解时域 `T`。正阶已为零时无需新段。 |
| 已得到严格恢复 | [`Steps.first_contact`](TheoremIndex.md#foc-238) 与 [`Steps.safe_after`](TheoremIndex.md#foc-239) | 前者需要起始严格越界和终点为正。后者另需足够段数、普通高阶链的接合与初始化及后续导数条件。 |

下例第一段从局部延续规则取出正输出的到达时刻。第二段从已拼好的阶段取得首次零点。若实际发生跳阶，段数可能小于初始正阶，此时可直接把终点正性传给 `first_contact`。

```lean
import ILeanSafeAutonomyCBF

open SafeAutonomyCBF.Recovery

example {m : ℕ} {y : ℕ → ℝ → ℝ} {S : Set ℝ} {a T L : ℝ}
    (hm : 0 < m) (hL : 0 ≤ L) (h : CanAdvance m y S T L)
    (ha : a ∈ S) (ht : a + positiveDegree m y a * L ≤ T) :
    ∃ d ≤ T, 0 < y 0 d := by
  obtain ⟨d, _, _, _, _, _, _, hd, hp⟩ := recovery_by hm hL h ha ht
  exact ⟨d, hd, hp⟩

example {m n : ℕ} {y : ℕ → ℝ → ℝ} {a d B : ℝ}
    (s : Steps m y a d n B) (hm : 0 < m) (hn : positiveDegree m y a ≤ n)
    (h₀ : y 0 a < 0) : ∃ t ∈ Set.Ico a (a + B), y 0 t = 0 := by
  obtain ⟨t, ht, hz, _⟩ := s.first_contact hm h₀ (s.finish hm hn).1
  exact ⟨t, ht, hz⟩
```

[独立下游](../integration/Downstream/IntegralDemo/HighRecovery.lean#L129)用反例 179 的双积分器核对了切换时刻。$t=5/4$ 已测得正阶 1，但 $v=1/4$，还不能以 $\varepsilon=1/2$ 重启。延长第一阶段至 $3/2$ 就能满足新行初值。可直接对照[两段的拼接](../integration/Downstream/IntegralDemo/HighRecovery.lean#L237)、[统一时间上界](../integration/Downstream/IntegralDemo/HighRecovery.lean#L255)和[恢复后安全](../integration/Downstream/IntegralDemo/HighRecovery.lean#L279)。三阶版本见[三段递推](../Tests/ThirdOrderRecovery.lean#L227)。

<a id="first-order-recovery"></a>

## 第 8.2.3.1 节 · 一阶越界后何时能回到安全集

当问题只给出一条实际轨迹及其导数界，可以直接导入总入口，使用下面的[首次到达定理](TheoremIndex.md#foc-178)。这里 `dy` 必须是实际导数，`a` 是负初值重启时刻，`d` 是给定解的终点。

```lean
import ILeanSafeAutonomyCBF

open Set SafeAutonomyCBF.Recovery

example {y dy : ℝ → ℝ} {a d ε : ℝ} (h : Evolves y dy a d)
    (hε : 0 < ε) (h₀ : y a < 0)
    (hr : ∀ t ∈ Icc a d, y t < 0 → ε ≤ dy t)
    (hd : a + (-y a) / ε ≤ d) :
    ∃ s ∈ Icc a (a + (-y a) / ε), y s = 0 ∧ ∀ t ∈ Ico a s, y t < 0 :=
  h.hit_of_rate hε h₀ hr hd

example {U : Type*} (Q : Program U) (u : U) (δ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Q.Feasible ((u, δ), ε) ↔ ∃ c, Q.Guarded ε ((u, δ), c) := by
  constructor
  · exact fun h ↦ ⟨ε, h, le_rfl⟩
  · rintro ⟨c, h, hc⟩
    exact ⟨h.1, hε, hc.trans h.2.2⟩
```

第一个例子中的 `s` 是首个零点。若只有累计下界，改用 `Evolves.hit_of_budget`。若还需要到达后严格为正，应在整段核实统一正下界再用 `Evolves.crossing`。在零点立刻改用安全控制时，`Evolves.switch_safe` 允许左右导数不同。

第二个例子比较原书建议的固定 $c=\varepsilon>0$ 与另加 $c\ge\varepsilon$ 的优化问题。给定同一输入与松弛，二者的可行性等价。固定速率时 $-K\varepsilon$ 对所有可行输入都相同，允许更高速率时奖励仍随决策而变。

### 从恢复 QP 到受扰执行

1. 用 `D.recoveryQP C j K t x` 替换越界行 `j`。用 `D.recovery_feasible_iff` 拆开输入、保留行、软约束和标称速率。`Program.reward_gap_iff` 比较不同输入。若要求固定下限，先证明 `Guarded` 非空，再用 `D.recovery_guarded_optimum`。
2. 构造 `h : D.ValidRecovery C j K p δ c`，包含真实受扰解、时域、状态域、每时刻实际采用的决策与各项可积性。`h.integral` 展开目标，`h.optimal_iff_cost_gap` 用竞争执行比较整段最优性。
3. 用 `h.evolves` 取得标量导数。只有投影信息时用 `h.hit_of_net_rate` 或 `h.hit_of_integral`。有范数上界且全段留有正净增长时用 `h.crossing_of_ball`。切换时要提供从末状态开始的下一段解和鲁棒行，才能用 `h.safe_after`。
4. 若原本安全，直接用 `Recovery.safe_on`，由 `norm_cbf_iff` 或 `component_cbf_iff` 提供对整个扰动集的保证。相关定理见[两类裕量](Chapter8Coverage.md#robust8231)。

[独立下游完整示例](../integration/Downstream/IntegralDemo/FirstOrderRecovery.lean)取 $\dot x=u-1/4$、$x(0)=-1$、$0\le u\le1$、$b=x$。输入参考为 1，状态目标为 0，权重均为 1。选择 $(1,0,1)$ 后，实际净增长为 $3/4$。按下列顺序可单独检查每个结论。

| 检查点 | 直接调用与结果 |
| --- | --- |
| [逐时最优](../integration/Downstream/IntegralDemo/FirstOrderRecovery.lean#L122) | 可行性与奖励差额分别核实，另验[带正下限问题](../integration/Downstream/IntegralDemo/FirstOrderRecovery.lean#L143)有解。 |
| [恢复段代价](../integration/Downstream/IntegralDemo/FirstOrderRecovery.lean#L169) | $J=-4/3$。[全局最优](../integration/Downstream/IntegralDemo/FirstOrderRecovery.lean#L175)另用零基础代价及累计速率上界证明。 |
| [累计预算](../integration/Downstream/IntegralDemo/FirstOrderRecovery.lean#L204) | 到 $4/3$ 时累计补足 1。由[范数界与实际解](../integration/Downstream/IntegralDemo/FirstOrderRecovery.lean#L217)得到恰在段末首次到零。 |
| [恢复普通控制器](../integration/Downstream/IntegralDemo/FirstOrderRecovery.lean#L246) | 改用 $(u,\delta)=(1/4,0)$，原行重新可行。[后段安全](../integration/Downstream/IntegralDemo/FirstOrderRecovery.lean#L259)允许一直停在边界，未要求后段最优。 |

<a id="joint-controller"></a>

## 开发版 · 从共同输入到 OCBF 采样安全

使用 `efc51a8` 之后含本节的开发源码。`v0.7.0` 不含这些声明。[独立消费者](../integration/Downstream/IntegralDemo/JointController.lean)通过总入口取用主库，在自己的下游工程复用 [HardLimits](../integration/Downstream/IntegralDemo/HardLimits.lean) 的模型。

先指定 `OCBFSpec` 的硬行配置、输出、时变状态参考、正衰减率和非负松弛罚权，输入参考来自 `Tracking`。省略软、硬预算时二者均为零。加入非零预算时，分别证明误差导数的扰动投影和状态扰动的范数满足所用上界。对每个时刻按需调用以下接口。

```lean
import ILeanSafeAutonomyCBF

open SafeAutonomyCBF SafeAutonomyCBF.FreeOCP

variable {E U ι κ σ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {P : FreeOCP E U ι κ σ}
  (D : P.Tracking) (C : OCBFSpec E σ κ) (t : ℝ) (x : E)

example (u : U) (hu : u ∈ P.hardInputs C.rows (C.hardBudget t) t x)
    (hc : IsCompact P.sys.inputs) : (D.ocbf C t x).HasOptimum := by
  have hf := (D.ocbf_isFeasible_iff C t x).mpr ⟨u, hu⟩
  exact D.ocbf_hasOptimum C t x hc hf

example (hβ : 0 < C.weight)
    (h : (D.ocbf C t x).Feasible (D.reference t x, 0)) :
    (D.ocbf C t x).IsOptimal (D.reference t x, 0) :=
  (D.ocbf_exact_unique C t x hβ h _).mpr rfl
```

- [点态求解](Chapter8Coverage.md#geometry8223)中，给出硬域见证即可引入自由松弛。若输入为实内积空间且罚权为正，可在相同紧性与可行性条件下调用 `ocbf_hasUniqueOptimum`。矩阵接口 `ocbf_matrix_iff` 的 `.inr none` 是唯一带松弛的行。
- [整段比较](Chapter8Coverage.md#cost8223)中，先给出 `Execution`、定义域、逐时可行对和两个平方信号的可积性。以 `ValidJoint.optimal_iff` 比较所有竞争轨迹。若直接参考可执行且零松弛满足每一行，可以改用 `jointOptimal_exact`。
- [采样执行](Chapter8Coverage.md#hold8223)中，`ocbf_restart` 给出旧输入与新松弛的终点见证。构造 `OCBFRun` 后，`recursive` 证明直到终点的采样问题均可行，`active` 确认实际命令，`safe` 还需要高阶链、低层投影和扰动界。

下游实例以输入 1 抵消扰动 $-1$，状态目标固定为 1，允许输入在上界，安全函数 $x-1$ 沿程为零。两段各长 $1/2$，软硬预算均取 1。分别验证[联合决策与零代价](../integration/Downstream/IntegralDemo/JointController.lean#L34)和[重启与采样间安全](../integration/Downstream/IntegralDemo/JointController.lean#L88)。直接采用参考的依据是零松弛可行性，保持安全另有独立的逐行证明。

<a id="hard-limits"></a>

## 开发版 · 由受扰解和共同输入推出实际安全

本节使用 `fe042a9` 之后的开发源码。稳定标签 `v0.7.0` 不含这些接口。[独立下游](../integration/Downstream/IntegralDemo/HardLimits.lean)只通过主库总入口取得项目声明。

**选择证据。** 从 `D.Execution p` 开始，不需要提前证明整段状态盒合法。单位线性一阶场景先给出初始条件，再证明实际输入对所有行共同可用。下面的 `M` 是实际扰动的范数上界，允许随时间变化。

```lean
import ILeanSafeAutonomyCBF

open Set SafeAutonomyCBF SafeAutonomyCBF.FreeOCP

example {P : FreeOCP ℝ ℝ Unit Unit Unit} {D : P.Tracking}
    {p : Plan ℝ ℝ} {M : ℝ → ℝ}
    (hp : D.Execution p) (hs : ∀ j, 0 ≤ P.b j P.initial)
    (hb : P.initial ∈ P.states.inputs)
    (hd : ∀ t ∈ Icc P.t₀ p.T, p.x t ∈ P.X)
    (hw : ∀ t ∈ Icc P.t₀ p.T, ‖D.w t‖ ≤ M t)
    (hu : ∀ t ∈ Icc P.t₀ p.T, p.u t ∈ P.hardInputs HardSpec.unitLinear
      (M t) t (p.x t)) : D.Physical p :=
  hp.physical_of_unitLinear hs hb hd hw hu
```

[算例](../integration/Downstream/IntegralDemo/HardLimits.lean#L19)取状态盒 $[0,3]$、输入盒 $[-1,1]$，安全条件 $x-1\ge0$。初始 $x=1$，输入 1，扰动 $-1$，故实际位置不变。半径为 1 时三条标称残差依次为 1、1、2，前两行的收紧约束取等。依次查看[实际解](../integration/Downstream/IntegralDemo/HardLimits.lean#L49)、[共同输入](../integration/Downstream/IntegralDemo/HardLimits.lean#L73)、[所有允许扰动下的末行](../integration/Downstream/IntegralDemo/HardLimits.lean#L76)和[物理可行性](../integration/Downstream/IntegralDemo/HardLimits.lean#L83)。在仓库根目录可运行

```powershell
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.HardLimits
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.HardLimits
```

**高阶使用。** 选 `physical_of_hardInputs` 时另给出 `HardChainOn` 和 `LowerProjections`。如果必须先由状态反推输入幅值，可用 `bounds_of_projected`，再验证输入盒。见[逐层条件](Chapter8Coverage.md#disturbed8222)与[同一反馈保持可行的证明](../Tests/HardRows.lean#L93)。标量可通过 `scalar_hardInputs_iff` 判定当前是否存在控制，仍需证明选出的实际输入确实满足这些行。

<a id="moving-reference"></a>

## 式 (8.15)–(8.23) · 用受扰执行估计规划分量误差

以下用法针对本地开发版。`v0.7.0` 尚不含这些接口。仅导入总入口即可使用下列示例。

### 给定受扰解，怎样得到规划分量误差界

先在 $[t_0,t]$ 上检查实际解、参考可微性、含裕量的软行及有效扰动上界。`robust_estimate` 返回相对反馈目标的误差平方界。若要和计划状态比较，还要给出反馈目标与计划分量的偏差上界 `r`。

```lean
import ILeanSafeAutonomyCBF

open Set SafeAutonomyCBF SafeAutonomyCBF.FreeOCP.Tracking

example {P : FreeOCP ℝ ℝ Unit Unit Unit} {D : P.Tracking} {p : Plan ℝ ℝ}
    {L : ℝ →L[ℝ] ℝ} {F : ℝ → ℝ → ℝ} {δ : ℝ → ℝ} {t c W B r : ℝ}
    (hp : D.Execution p) (ht : t ∈ Icc P.t₀ p.T) (hc : 0 < c)
    (hr : ∀ s ∈ Icc P.t₀ t, DifferentiableAt ℝ (D.stateTarget F) (s, p.x s))
    (hu : ∀ s ∈ Icc P.t₀ t,
      p.u s ∈ softInputs (P := P) L (D.stateTarget F) c W δ s (p.x s))
    (hb : ∀ s ∈ Icc P.t₀ t, δ s ≤ B)
    (hw : ∀ s ∈ Icc P.t₀ t,
      |MovingTarget.perturbation L (D.stateTarget F) (s, p.x s) (D.w s)| ≤ W)
    (hg : |F (D.plan.x t) (p.x t) - L (D.plan.x t)| ≤ r) :
    |L (p.x t) - L (D.plan.x t)| ≤
      Real.sqrt (MovingError.envelope
        (MovingTarget.error L (D.stateTarget F) (P.t₀, P.initial)) c B (t - P.t₀)) + r :=
  plan_error_le (hp.robust_estimate ht hc hr hu hb hw) hg
```

这里 `W` 限制 $(L-D_xR)w$ 的绝对值，`B` 限制松弛量。已有物理扰动范数界时，可先用 [`effective_bound`](../ILeanSafeAutonomyCBF/OptimalControl/SoftTracking.lean#L51)。若当前控制只满足名义行，应改用 [`nominal_estimate`](../ILeanSafeAutonomyCBF/OptimalControl/SoftTracking.lean#L57) 并提供 $0<\eta<c$。若只有采样点检查，不能直接使用上述接口。

### 可重放的中点参考算例

[独立下游程序](../integration/Downstream/IntegralDemo/MovingReference.lean)复用单位位移模型。取 $x^*=t$、$u^*=1$，式 (8.19) 的反馈增益为 1。执行时给定 $u=1$、$w=-1/4$，实际 $x=3t/4$。状态参考取 $R(t,x)=(t+x)/2$。本例检查软行与跟踪误差，不要求给定输入是跟踪最优解。

| 调用 | 验证结果 |
| --- | --- |
| [`execution`](../integration/Downstream/IntegralDemo/MovingReference.lean#L38) 和 [`consistent`](../integration/Downstream/IntegralDemo/MovingReference.lean#L46) | 确认受扰执行及输入参考在一致点恢复计划控制。 |
| [`rate`](../integration/Downstream/IntegralDemo/MovingReference.lean#L59) 和 [`slope`](../integration/Downstream/IntegralDemo/MovingReference.lean#L66) | 名义速率为 0，扰动投影为 $-1/8$，沿解 $y=-t/8$，闭区间内导数为 $-1/8$。 |
| [`row`](../integration/Downstream/IntegralDemo/MovingReference.lean#L78) 和 [`estimate`](../integration/Downstream/IntegralDemo/MovingReference.lean#L84) | 取 $\epsilon=1$、$W=1/8$、$\delta=B=3/64$。鲁棒行左侧为 $(t^2+2t)/64$，在 $[0,1]$ 内不超过 $3/64$，故 $y^2\le 3(1-e^{-t})/64$。 |
| [`planned_gap`](../integration/Downstream/IntegralDemo/MovingReference.lean#L94) | 终点反馈目标与计划偏差为 $1/8$，实际状态与计划偏差为 $1/4$。规划误差界需在平方根外再加 $1/8$。 |

```powershell
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.MovingReference
lake -d integration/Downstream --keep-toolchain env leanchecker --verbose IntegralDemo.MovingReference
```

可对照[参考构造与适用域](Chapter8Coverage.md#feedback822)、[扰动和松弛估计](Chapter8Coverage.md#estimate822)及[反例 171](Assumptions.md#frozen-target-171)。

<a id="free-extremal"></a>

## 第 8.2.1 节 · 从自由终时最优值到协态与驻值条件

[下游算例](../integration/Downstream/IntegralDemo/FreeExtremal.lean)只导入主库总入口及 Mathlib。沿用[本地路径依赖](#free-reference)，在本仓库根目录可单独构建并重放该模块。

```powershell
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.FreeExtremal
lake -d integration/Downstream --keep-toolchain env leanchecker --verbose IntegralDemo.FreeExtremal
```

### 只导入总入口的两种用法

第一段从单积分器的全局最优性和速度上界的严格余量推出终时平衡。第二段适用于一般的实数状态与实数输入模型。变分族中心可以是另一条同终时的过程，只要它的代价不高于候选代价，`sameTime` 就能补出反向不等式，随后 `variation_zero` 给出导数为零。

```lean
import ILeanSafeAutonomyCBF

open SafeAutonomyCBF

theorem price_test {r : ℝ → ℝ} {hr : ∀ t, 0 ≤ r t} {c β : ℝ} {p : Plan ℝ ℝ}
    (h : (QuadraticTrip.P r hr c).IsOptimal β p) (hc : Continuous r)
    (hi : 1 / p.T < c) : β + r p.T = (1 / p.T) ^ 2 :=
  QuadraticTrip.time_balance h.timeLocal hc hi

open Filter Topology

theorem variation_test {ι κ σ : Type} {P : FreeOCP ℝ ℝ ι κ σ} {p : Plan ℝ ℝ}
    {β s d : ℝ} (h : P.TimeLocal β p) (γ : ℝ → Plan ℝ ℝ)
    (ht : (γ s).T = p.T) (hle : P.cost β (γ s) ≤ P.cost β p)
    (hc : ContinuousAt (fun z ↦ (γ z).T) s)
    (hf : ∀ᶠ z in 𝓝 s, P.Valid (γ z))
    (hd : HasDerivAt (fun z ↦ P.cost β (γ z)) d s) : d = 0 := by
  have he := le_antisymm hle (h.sameTime hf.self_of_nhds ht)
  exact h.variation_zero γ ht he hc hf hd
```

这里的 `TimeLocal` 比较附近终时的所有有效过程。若变分族只能向一侧延伸，就不能直接套用第二段。见[饱和上界与单侧条件](Chapter8Coverage.md#saturation)。

### 具体算例与下游调用

取 $\dot x=u$、$x(0)=0$、$x(T)=1$、$|u|\le3$、$|x|\le2$、$b=x+1$。代价为 $J=4T+\int_0^T u(t)^2\,dt$。下游采用不同于第 8.1 节算例的输入上界和时间权重，最优终时也随之改变。

| 要解决的问题 | 调用与结果 |
|---|---|
| 所有可能的终时和代价下界是什么？ | [`fixed_time`](../integration/Downstream/IntegralDemo/FreeExtremal.lean#L43) 使用 `QuadraticTrip.profile`，证明可达终时集为 $[1/3,\infty)$，各终时的最小总代价为 $F(T)=4T+1/T$。比较范围包括时变输入。 |
| 如何由驻值得到全局最优？ | [`derivative` 和 `convex`](../integration/Downstream/IntegralDemo/FreeExtremal.lean#L50) 由 `hasDerivAt_value` 得到 $F'(T)=4-1/T^2$ 并证明它单调不减。[`optimal`](../integration/Downstream/IntegralDemo/FreeExtremal.lean#L73) 核对 $T=1/2$ 是内点、匀速过程取到该终时下界、导数为零，再调用 `TimeProfile.optimal_iff_stationary` 得到全局最优，最小代价为 4。 |
| 任意最优过程都满足什么？ | [`required`、`duration` 与 `path`](../integration/Downstream/IntegralDemo/FreeExtremal.lean#L83) 直接使用 `QuadraticTrip.necessary` 和 `timeLocal_path`。从最优值等式得到 $T=1/2$，随后得到整个闭时域内的 $x(t)=2t$ 和 $u(t)=2$。区间外取值不影响这项结论。 |
| 如何恢复协态？ | [`extremal`](../integration/Downstream/IntegralDemo/FreeExtremal.lean#L103) 从已证最优性和严格输入裕量调用 `timeLocal_extremal`，得到常协态及终端乘子 $\lambda=\nu=-4$，并满足式 (8.12)–(8.14)。 |
| 可行过程也一定满足必要条件吗？ | [一秒匀速过程](../integration/Downstream/IntegralDemo/FreeExtremal.lean#L110)可行，代价为 5。输入驻值要求终端协态为 $-2$，横截条件却要求它为 $-5$。故没有任何协态和终端乘子能同时满足全部方程。再用 `required` 排除其全局最优性。 |

这里的充分性来自逐终时最小值、内点和凸性。更换运行代价时应重新检查这些条件，特别是最优值关于终时的凸性。

<a id="free-reference"></a>

## 第 8.1 节 · 自由终时规划与参考跟踪

**使用本地开发版。** `v0.7.0` 是稳定基线，标签内尚无本节接口。可在当前仓库根目录运行以下命令，单独构建[下游模块](../integration/Downstream/IntegralDemo/FreeReference.lean)并重放其证明。

```powershell
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.FreeReference
lake -d integration/Downstream --keep-toolchain env leanchecker --verbose IntegralDemo.FreeReference
```

在另一个使用相同 `lean-toolchain` 的 Lake 项目中，也可将以下依赖加入 `lakefile.toml`。示例假定两个工程为相邻目录。在下游目录运行 `lake update iLean_safeAutonomyCBF`，将示例放入构建目标后运行 `lake build`。

```toml
[[require]]
name = "iLean_safeAutonomyCBF"
path = "../iLean_safeAutonomyCBF"
```

**给定时间罚权，怎样选择归一化参数？** 以下推导先把 $\beta$ 换成 $\alpha$，再用所有有效终时共用的正尺度证明最优解集相同。这里只需要导入总入口。

```lean
import ILeanSafeAutonomyCBF

open SafeAutonomyCBF

example (P : FreeOCP ℝ ℝ Unit Unit Unit) (p : Plan ℝ ℝ)
    (M : ℝ → ℝ) {β m : ℝ} (hb : 0 ≤ β) (hm : 0 < m)
    (hc : ∀ q, P.Valid q → M q.T = m) :
    P.Minimizes (P.normalized (β / (β + m)) M) p ↔ P.IsOptimal β p := by
  obtain ⟨ha, hw⟩ := FreeOCP.tradeoff_of_weight hb hm
  simpa only [hw] using
    FreeOCP.normalized_optimal_iff (P := P) (p := p) (M := M) ha hm hc
```

若要把 $M$ 解释为式 (8.5) 的上确界，还要证明 `P.IsScale M`。若不同终时的尺度不同，先用 `FreeOCP.normalized_min_iff_cross` 检验单个候选。已有原目标最优解时，用 `FreeOCP.normalized_argmin_iff` 检查原来并列的最优解和其余过程，详见[判据及反例 169](Chapter8Coverage.md#normalization)。

**完整算例。** [`IntegralDemo.FreeReference`](../integration/Downstream/IntegralDemo/FreeReference.lean) 从 $\dot x=u$、$x(0)=0$、$x(T)=1$ 出发，取 $|u|\le2$、$|x|\le1$、$b(x)=x$、$C=u^2$。下游代码只使用主库总入口和 Mathlib，不依赖仓库内的测试证明。

| 要验证的结果 | 可直接查阅的证明 |
|---|---|
| 对任意有效过程，$T I\ge1$，从而 $T(J_1-2)\ge(T-1)^2$。一秒匀速达到全局最优，所有最优过程的终时均为 1。 | [`effort_bound` 至 `optimal_time`](../integration/Downstream/IntegralDemo/FreeReference.lean#L73) |
| 每个有效终时都能在 $u=2$ 取到尺度 4。取 $\alpha=1/5$、$\beta=1$，最优解集完全相同，归一化最小值为 $2/5$。 | [`scale`、`equivalent` 与 `normalized`](../integration/Downstream/IntegralDemo/FreeReference.lean#L115) |
| 无扰动时，参考输入为 $1+t-x$。安全行是 $u+x\ge0$，CLF 用固定目标 $V=(x-1)^2$。直接回放最优，任意可行执行均安全。 | [`D`、`replay` 与 `safe`](../integration/Downstream/IntegralDemo/FreeReference.lean#L138) |
| 已知跟踪最优且输入误差连续，由闭环方程得到全段 $x(t)=t,\ u(t)=1$，进而恢复自由终时规划的最优性。 | [`follows` 与 `planning_of_tracking`](../integration/Downstream/IntegralDemo/FreeReference.lean#L181) |

[执行条件](Chapter8Coverage.md#execution)也给出了零跟踪代价但原规划可以改进的情形。更换反馈、扰动或终端目标后，应分别验证安全、目标命中和原代价相等。

<a id="model-matching"></a>

## 第 7.1 节 · 用已知相对阶检查模型

在[依赖 `v0.7.0` 的项目](#chapter7-snapshot)中导入 `ILeanSafeAutonomyCBF`，打开 `SafeAutonomyCBF.ModelMatching`。本章带 `-d integration/Downstream` 的命令在本仓库根目录运行，使用本地路径依赖。按标签复验时，请先[配置同一版本的下游示例](#downstream-examples)。以下命令构建[模型匹配示例](../integration/Downstream/IntegralDemo/ModelMatching.lean)。

```powershell
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.ModelMatching
```

- 手里有坐标表时，以 `KnownCoordinateDegrees` 验证真实场。再查模型的每一项，得到 `CoordinatesMatch`。如果输出恰为坐标 `c i`，用 `h.output i`。若输出是两个坐标之差，先排查[输入抵消](Assumptions.md#coordinate-145)。
- 对指定安全函数，已知真实输出的阶后，可以逐行检验模型并使用 [`matches_iff_rows`](TheoremIndex.md#mdl-008)。对非仿射场，可参考[三次输入正例](../Examples/UnknownPlant.lean#L129)，用 `of_velocity_range` 迁移已知阶数。
- 如果两系统均为仿射，漂移相等且各点的输入像相同，可以直接得到模型侧证书。以下示例只需要总入口。

```lean
import ILeanSafeAutonomyCBF

open Set SafeAutonomyCBF SafeAutonomyCBF.ModelMatching

example {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {S A : ControlAffineSystem E U} {b : E → ℝ} {D : Set E} {m : ℕ}
    (h : S.HasRelativeDegreeOn b D m) (hf : S.f = A.f)
    (hg : ∀ z ∈ D, range (S.g z) = range (A.g z)) :
    A.HasRelativeDegreeOn b D m :=
  (of_same_drift h hf hg).2
```

独立下游对[速度](../integration/Downstream/IntegralDemo/ModelMatching.lean#L70)和[位置](../integration/Downstream/IntegralDemo/ModelMatching.lean#L74)分别调用这一判据，再用 [`leading_on`](TheoremIndex.md#mdl-011) 将证书应用于同一输入驱动的两条轨迹。输出同为二阶时，[实际二阶导数](../integration/Downstream/IntegralDemo/ModelMatching.lean#L125)仍可一正一负。

<a id="boundary-transfer"></a>

## 第 7.1 节 · 受限输入下怎样复用模型的可行性证明

导入 `ILeanSafeAutonomyCBF`，打开 `SafeAutonomyCBF.ModelMatching`。根据控制器是否保留原指令来选择[迁移定理](TheoremIndex.md#boundary-transfer)。

- **可以重选。** 在同一点已知受限速度像包含时，用 `boundary_nonempty_of_velocity_subset`。只比较输出方向时，可用 `boundary_nonempty_of_rate_dominance`，或者在真实输入集非空紧、场对输入连续、模型速率有上界时使用 `boundary_nonempty_of_compact`。后者还需要两侧上确界的次序和模型可行见证。
- **必须执行原指令。** 用 `boundaryInputs_subset_of_rate` 证明模型通过的每条指令也通过真实侧，再把当前指令的成员证明交给这个包含关系。已有速度失配界时，可改用 `mem_boundaryInputs_of_margin` 核查单条指令。若需要导数结论，再将两条解及可微性证据交给 `IsJointRunOn.boundary_deriv`。

下例仅用总入口，允许真实状态和模型状态不同。参数 `hu` 代表控制器实际选出的指令。

```lean
import ILeanSafeAutonomyCBF

open Set SafeAutonomyCBF.ModelMatching

example {F G : ℝ → ℝ → ℝ} {S T : Set ℝ} {x y u : ℝ}
    (hadm : S ⊆ T)
    (h : ∀ v ∈ boundaryInputs G id y S, rate G id y v ≤ rate F id x v)
    (hu : u ∈ boundaryInputs G id y S) :
    u ∈ boundaryInputs F id x T :=
  boundaryInputs_subset_of_rate hadm h hu
```

[独立下游](../integration/Downstream/IntegralDemo/BoundaryTransfer.lean)采用与[反例 157](Assumptions.md#restricted-cubic-157)相同的模型 $G=u-1/4$ 和输入界 $[-1/2,1/2]$，另设真实场 $F=2u-1/4$。输出取恒等函数，初值均为零。

1. [模型通过区间](../integration/Downstream/IntegralDemo/BoundaryTransfer.lean#L37)为 $[1/4,1/2]$，[真实通过区间](../integration/Downstream/IntegralDemo/BoundaryTransfer.lean#L45)为 $[1/8,1/2]$。仅在模型区间上比较速率即可证明[真包含](../integration/Downstream/IntegralDemo/BoundaryTransfer.lean#L55)。负输入处比较方向相反。
2. [常指令联合解](../integration/Downstream/IntegralDemo/BoundaryTransfer.lean#L71)对任意允许常指令成立。进一步限制到模型通过区间，便能对每个 $t\ge0$ 使用[沿解导数迁移](../integration/Downstream/IntegralDemo/BoundaryTransfer.lean#L85)。
3. [取最小模型指令 $u=1/4$](../integration/Downstream/IntegralDemo/BoundaryTransfer.lean#L99)，有 $y(t)=0$、$x(t)=t/4\ge0$。全时非负来自该例的显式解。一般系统的单点速率检验只说明当前边界行通过。

在仓库根目录可单独构建并重放这个下游模块。

```powershell
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.BoundaryTransfer
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.BoundaryTransfer
```

<a id="shared-ego"></a>

## 第 7.2.3 节 · 从多份相对记录还原同一辆自车

[判据和高阶安全定理](Chapter7Coverage.md#shared-ego) · [反例 165](Assumptions.md#projection-165) · [双邻车下游示例](../integration/Downstream/IntegralDemo/SharedConvoy.lean)

导入主库总入口 `ILeanSafeAutonomyCBF`。`d i t` 表示自车减去第 `i` 个邻居的完整状态差。若证书已经扣除安全间距，应先把偏置加回去。下面三个调用分别从相容性构造共同自车，加入给定向量场，或用一个冲突时刻拒绝重构。

```lean
import ILeanSafeAutonomyCBF

open Set SafeAutonomyCBF SafeAutonomyCBF.EventDriven

variable {N : Type} {I : Set ℝ}
  (d y : N → ℝ → ℝ × ℝ) (F : ℝ × (ℝ × ℝ) → ℝ × ℝ)

example (h : ConsistentOn d y I) : ∃ z, IsRelativeOn d y z I :=
  (exists_relative_iff d y I).mpr h

example (j : N) (h : ConsistentOn d y I)
    (run : IsSolutionOn F (fun t ↦ d j t + y j t) I) :
    ∃ z, IsRelativeOn d y z I ∧ IsSolutionOn F z I :=
  (exists_relative_solution_iff d y I F j).mpr ⟨h, run⟩

example (i j : N) (t : ℝ) (ht : t ∈ I)
    (conflict : d i t + y i t ≠ d j t + y j t) :
    ¬ ∃ z, IsRelativeOn d y z I :=
  fun witness ↦ conflict ((exists_relative_iff d y I).mp witness i j t ht)
```

**如何选择接口。** 已知自车轨迹和每对的坐标映射时，用 [`seven_high`](TheoremIndex.md#evt-356)。只有相对数据且需要证明存在物理自车时，用 [`relative_high_iff`](TheoremIndex.md#evt-357)。若每对直接使用同一自车和邻车的乘积状态，并且全体同阶，见 [`seven_high_pair` 的调用](../Tests/HighPairNetwork.lean#L88)。

[独立下游](../integration/Downstream/IntegralDemo/SharedConvoy.lean#L33)取自车 $(t,1)$、静止邻居 $(-1,0),(-2,0)$，证书的相对位置已减去 1。[投影和输入方向](../integration/Downstream/IntegralDemo/SharedConvoy.lean#L50)对任意指令成立。随后对同一执行[直接证明全时间距至少为 1](../integration/Downstream/IntegralDemo/SharedConvoy.lean#L119)，再[由相对数据重构](../integration/Downstream/IntegralDemo/SharedConvoy.lean#L144)满足每段动力学的共同自车。

```powershell
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.SharedConvoy
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.SharedConvoy
```

<a id="sign-restart"></a>

## 第 7.2.3 节 · 输入系数触零后如何选择监测信号

导入主库总入口 `ILeanSafeAutonomyCBF`。下面两段调用使用同一个起点 $a=1$，两列分别为 $t-1$ 和 1。第一段只监测第二列，第二段保留两列并对第一列改用带内剩余距离。`HasNextOrNone` 表示存在最早事件或未来一直静默。

```lean
import ILeanSafeAutonomyCBF

open Set SafeAutonomyCBF.EventDriven

noncomputable section

def coeff (j : Bool) (t : ℝ) : ℝ := if j then 1 else t - 1
def keep : Set Bool := {j | j = true}

variable {M B : Monitor Unit}
  (hm : M.Regular (Ici 1)) (hi : M.Inside 1)
  (hb : B.Regular (Ici 1)) (hj : B.Inside 1)

include hm hi hb hj

example : HasNextOrNone
    (seven M (fun _ : Unit ↦ B) (watchCols keep coeff) 1) 1 := by
  refine selected_next hm hi (fun _ ↦ hb) (fun _ ↦ hj) ?_ ?_
  · intro j h
    change j = true at h
    subst j
    exact continuousOn_const
  · intro j h
    change j = true at h
    subst j
    exact one_ne_zero

example : HasNextOrNone
    (seven M (fun _ : Unit ↦ B) (fun j ↦ SignBand.signal 1 (coeff j) 1) 1) 1 := by
  refine SignBand.seven_next (cols := coeff) hm hi (fun _ ↦ hb) (fun _ ↦ hj)
    zero_lt_one ?_
  rintro (_ | _)
  · exact (continuous_id.sub continuous_const).continuousOn
  · exact continuousOn_const

end
```

**怎样接入安全定理？** 对每对邻居保留 `LowPiece`，以相同物理指令实现所有成对约束。即使只监测部分列，`LowPiece.bound` 仍要求给出全部输入列在搜索域上的上下界。

| 需要的结论 | 接口和调用 |
| --- | --- |
| 单次更新及终点残差 | [`watched_hold`](TheoremIndex.md#evt-340)接收完整的首次事件，包括盒面与符号事件。[反例 164 的同例对照](../Tests/SignPolicies.lean#L67)给出两种闭段证明。 |
| 永久没有事件 | 提供半轴上的运行、驻域、双端证书和静默证明，再用 [`watched_forever`](TheoremIndex.md#evt-341)。 |
| 每段选择要监测的列 | [`selected_low`](TheoremIndex.md#evt-342)以邻居和输入列编号的集合为参数。[下游调用](../integration/Downstream/IntegralDemo/SignPolicies.lean#L66)首段选空集，以后仅监测移动邻居的列。 |
| 使用迟滞带 | [`band_low`](TheoremIndex.md#evt-343)需要新段带宽、剩余距离、物理列增长界及首达证据。[下游调用](../integration/Downstream/IntegralDemo/SignPolicies.lean#L83)两列均为 1，带宽为 2，位移事件先触发。 |
| 核对恢复和退化情况 | [下游斜坡](../integration/Downstream/IntegralDemo/SignPolicies.lean#L32)在 2 恢复原列监测。[边界测试](../Tests/SignBand.lean#L67)检验剩余裕量、恒零列和零带宽。 |

若想核对触零后的每一次首达，可参见[反例 164 的两条完整时钟](../Tests/SignClocks.lean)与[全时安全调用](../Tests/SignExecution.lean)。

下游的两种多段调用均复用[双邻居场景](../integration/Downstream/IntegralDemo/MultiAgent.lean)，物理指令为 1，统一裕量 $1/2$，增长界 1，逐段驻留下界之和发散。由此得到公共时钟覆盖和两对间距安全。案例只引用总入口和下游自己的模型，不依赖主库测试模块。详见[适用范围及证明](Chapter7Coverage.md#sign-restart)。

<a id="highest-tower"></a>

## 第 7.2.2 节 · 如何检查规范层的最高阶误差系数

导入主库总入口 `ILeanSafeAutonomyCBF`。先确认候选层和 `P.tower` 是函数相等。若只知道两者在一条实际轨迹上数值相同，不能据此调用下面的接口，见[反例 163](Assumptions.md#flat-163)。若最后一层只在当前点的一个邻域内相同，可改用 [`highest_eq_of_local_tower`](TheoremIndex.md#evt-324)。

**直接使用输出微分，或从相对阶出发。** 第一个例子适用于能直接取得输出微分非零证据的情形。第二个例子以控制仿射系统的结构相对阶为起点，需要重建状态处于相对阶域内部，并核实输出、漂移和输入增益的光滑性。

```lean
import ILeanSafeAutonomyCBF

open Set SafeAutonomyCBF SafeAutonomyCBF.EventDriven

variable {E U ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {m : ℕ}
    {P : HighData E U ι κ m} {z : Jet E m}

example (hm : 0 < m) (levels : ∀ i < m, P.level i = P.tower i)
    (smooth : ∀ i < m, DifferentiableAt ℝ (P.level i) z)
    (regular : fderiv ℝ P.b (z.1 + errorZero z) ≠ 0) : P.highest z ≠ 0 :=
  P.highest_ne_zero_of_tower hm levels smooth regular

example {S : ControlAffineSystem E U} {D : Set E}
    (degree : S.HasRelativeDegreeOn P.b D m)
    (inside : z.1 + errorZero z ∈ interior D)
    (hb : ContDiffAt ℝ m P.b (z.1 + errorZero z))
    (hf : ContDiffAt ℝ m S.f (z.1 + errorZero z))
    (hg : ContDiffAt ℝ m S.g (z.1 + errorZero z))
    (levels : ∀ i < m, P.level i = P.tower i)
    (smooth : ∀ i < m, DifferentiableAt ℝ (P.level i) z) : P.highest z ≠ 0 :=
  P.highest_ne_zero_of_degree degree inside hb hf hg levels smooth
```

**从系数到安全。** [`HighBound.on_hold_of_tower`](TheoremIndex.md#evt-329) 可直接接收半开段上的严格行或真实状态处输出微分非零的证据。还要独立核实实际输入下的低层一致性。即使规范层让系数非零，改变层后也要重新计算搜索域和界，不能沿用原来的可行性判断。

**下游调用。** [`IntegralDemo.HighestTower`](../integration/Downstream/IntegralDemo/HighestTower.lean) 复用双积分器，真实加速度较模型多 $1/8$。在零指令下 $x(t)=(3+t^2/16,t/8)$，$y(t)=(3,0)$。首次触界发生于 $t=1$，此时模型误差非零。应用包通过主库总入口取得项目定理，并复用下游自己的系统定义与极值证明。

| 检查 | 具体调用 |
| --- | --- |
| 规范层与系数 | 验证[前两层函数等式](../integration/Downstream/IntegralDemo/HighestTower.lean#L26)和可微性，再由[系数恒等式](../integration/Downstream/IntegralDemo/HighestTower.lean#L47)得到位置投影。也可由[开域上的二阶相对阶](../integration/Downstream/IntegralDemo/HighestTower.lean#L102)证明非零。 |
| 鲁棒行取等 | 保留输入列界，将基项下界从 $3/2$ 保守放宽到 0。零输入对应的行恰为零，直接调用 [EVT-097](../integration/Downstream/IntegralDemo/HighestTower.lean#L68) 的非零系数分支。 |
| 原极值和首次触界 | 用原始精确极值直接调用 [EVT-098](../integration/Downstream/IntegralDemo/HighestTower.lean#L82)，同时核验[三个物理层及终点](../integration/Downstream/IntegralDemo/HighestTower.lean#L90)。 |
| 真实输出微分 | [调用 EVT-329](../integration/Downstream/IntegralDemo/HighestTower.lean#L109) 时直接提供位置输出的微分非零证明，得到同一闭段上的三项结论。 |

```powershell
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.HighestTower
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.HighestTower
```

[规范层与严格改善的推导](Chapter7Coverage.md#highest-tower)还给出了只在单点满足二阶相对阶的边界案例。

<a id="sample-guard"></a>

## 第 7.2.1 节 · 如何保证检查间隔和响应期内的安全

导入 `ILeanSafeAutonomyCBF`。对每个监测通道，给出半径 $r$、读数误差上界 $d$、实际时间变化界 $L$、最大检查间隔 $\Delta$ 和最大响应延迟 $\tau$。所有上界都应非负。若 $r-d-L(\Delta+\tau)\le0$，没有能通过严格判据的读数。

**一个授权样本。** 先从系统和解给出[触发面变化界](#rate-dwell)，再检验读数。第一个例子用段首读数证明整个短段严格在界内，第二个例子直接处理两个独立区间中的真值和后续值。

```lean
import ILeanSafeAutonomyCBF

open Set SafeAutonomyCBF.EventDriven

example {f : ℝ → ℝ} {a b Δ τ η L d m r : ℝ}
    (face : FaceDwell f r a b η L)
    (step : 0 ≤ Δ) (lag : 0 ≤ τ) (growth : 0 ≤ L)
    (duration : b - a ≤ Δ + τ) (sensor : |f a - m| ≤ d)
    (margin : |m| + d + L * (Δ + τ) < r) :
    ∀ t ∈ Icc a b, |f t| < r := by
  obtain ⟨g, ok⟩ := face.sampled_strict step lag growth duration sensor
    (lt_earlyThreshold_iff.mpr margin)
  exact fun _ ht ↦ ok.inside ht

example {m d L Δ τ r : ℝ} (hd : 0 ≤ d) (hL : 0 ≤ L) (hΔ : 0 ≤ Δ) (hτ : 0 ≤ τ)
    (ok : |m| < earlyThreshold r d L Δ τ) (z w : ℝ)
    (meas : |z - m| ≤ d) (change : |w - z| ≤ L * (Δ + τ)) : |w| < r :=
  (earlyThreshold_robust_iff hd hL hΔ hτ).mp ok z w meas change
```

**多次检查。** 用 `SampleGuard.of_schedule` 给出检查时钟、授权样本的最后编号 $N$、测量误差界和时间 Lipschitz 界。检查第 0 至 $N$ 个读数是否满足阈值，按 [`strict_of_schedule`](TheoremIndex.md#evt-314) 和 `Strict.inside` 取得连续时间的严格界。允许第 $N+1$ 个读数报警，旧输入必须在限定响应时间内结束。[具体调用](../Tests/SampleWindow.lean#L38)使用两个授权样本。闭判据取等时，先核对[最后一个样本距终点的时间](TheoremIndex.md#evt-312)。

**接入控制器。** 构造 `Monitor.Sampled`，状态误差和模型位移使用 `Closed`，速差使用 `Strict`。向 [`Bound.sampled_on_hold`](TheoremIndex.md#evt-309) 传入真实系统一阶条件、初始安全、鲁棒行、实际闭段上的驻域和共同解等证据。切换时分别检验旧输入的左侧和新输入的右侧。旧速差读数需要重新测量，或在失配已知时用 [`IsModelReset.sampled_rate`](TheoremIndex.md#evt-316) 修正。[新输入为 1](../Tests/SampleRestart.lean#L70)时沿用旧读数会误放行，[新输入为 $1/2$](../Tests/SampleRestart.lean#L95)时修正后可严格通过。

**独立下游。** [`IntegralDemo.SampleGuard`](../integration/Downstream/IntegralDemo/SampleGuard.lean) 仅从总入口引用项目声明。在指令 $u=1$ 下，真实轨迹为 $3t$，模型轨迹为 $2t$。时刻 0、2 的读数均偏低 $1/4$，取 $\Delta=2,\ \tau=1$，延迟预算覆盖至 $t=5$。以状态误差、速差、模型位移为序，三组半径为 $(5,2,10)$，时间变化界为 $(1,1/4,2)$，对应[提前阈值](../integration/Downstream/IntegralDemo/SampleGuard.lean#L127)为 $(7/4,1,15/4)$。[终点](../integration/Downstream/IntegralDemo/SampleGuard.lean#L142)没有两秒以内的授权样本，两项闭界同时取等，速差仍严格受限。[安全结论](../integration/Downstream/IntegralDemo/SampleGuard.lean#L153)涵盖整个 $[0,5]$。

```powershell
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.SampleGuard
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.SampleGuard
```

[反例 162](Assumptions.md#late-162)说明允许迟检的容差不能替代提前判据。[完整假设和适用范围](Chapter7Coverage.md#sample-guard)列出了从测量到响应的各项要求。

<a id="rate-dwell"></a>

## 第 7.2.1 节 · 如何估计事件 2 的驻留时间

从[主库总入口](../ILeanSafeAutonomyCBF.lean)导入。先确定读数的起点。重置发生在 $a$ 时，用新模型和实际指令计算 $d(a)$，以 $r-|d(a)|$ 为剩余裕量。仅有状态同步时，切勿默认速差归零。

**已知时间变化界。** 令 `p` 和 `q` 分别是同一坐标上的真实速度、模型速度。下例从两条相对起点的变化界出发。段末触界且段首严格在内，就能从实际触界推得分母为正。

```lean
import ILeanSafeAutonomyCBF

open Set SafeAutonomyCBF.EventDriven

example {p q : ℝ → ℝ} {a b r P Q : ℝ}
    (hp : ∀ t ∈ Icc a b, |p t - p a| ≤ P * (t - a))
    (hq : ∀ t ∈ Icc a b, |q t - q a| ≤ Q * (t - a))
    (hi : |p a - q a| < r) (hab : a ≤ b) (hit : |p b - q b| = r) :
    0 < P + Q ∧ (r - |p a - q a|) / (P + Q) ≤ b - a := by
  have face := FaceDwell.of_sub_growth r hp hq
  have hk := face.pos_of_hit (sub_pos.mpr hi) hab hit
  exact ⟨hk, face.dwell_le hk hab hit⟩
```

**只有空间常数。** 在 `IsJointRunOn` 的常值输入解 `run` 上，依次提供投影、状态域包含关系、两侧投影速度的空间 Lipschitz 界及两侧速度范数界。

| 目标 | 调用 |
| --- | --- |
| 取得段内任意两时刻之间的变化界 | [`run.rate_lipschitzOnWith`](TheoremIndex.md#evt-296) |
| 给后续证明保留 `FaceDwell` 证书 | [`run.rate_face`](TheoremIndex.md#evt-297)，再用 `face.growth` 或 `face.dwell_le` |
| 给定实际触界，直接取得正下界 | [`run.rate_dwell_le`](TheoremIndex.md#evt-298)，须给段首严格裕量与段末触界等式 |
| 有零增长坐标或其他事件竞争 | [`face.no_hit_of_nonpos`](TheoremIndex.md#evt-292) 排除常值面，或用 [`Monitor.dwell_le_of_faces`](TheoremIndex.md#evt-294) 按各分量核对同一个时间预算 |

**独立下游。** [新算例](../integration/Downstream/IntegralDemo/RateDwell.lean#L25)使用乘积空间的最大范数、两个坐标和保持输入 $u=1$。初始状态均为零，真实场为 $(1/2+x_2,u)$，模型场为 $(0,u)$。[共同解](../integration/Downstream/IntegralDemo/RateDwell.lean#L44)为 $x(t)=(t/2+t^2/2,t)$、$y(t)=(0,t)$。状态误差、速差和模型位移阈值依次为 $2,1,2$。

第一速差分量为 $1/2+t$，[初始幅度](../integration/Downstream/IntegralDemo/RateDwell.lean#L81)为 $1/2$。两侧空间常数可取 $1,0$，在 $[0,1/2]$ 上速度范数均至多为 $1$，故 $K=1$。[空间估计的具体调用](../integration/Downstream/IntegralDemo/RateDwell.lean#L114)与[接触定理的直接调用](../integration/Downstream/IntegralDemo/RateDwell.lean#L126)都给出正下界。[其余五项严格在界内](../integration/Downstream/IntegralDemo/RateDwell.lean#L60)，[首次触界](../integration/Downstream/IntegralDemo/RateDwell.lean#L88)恰好发生在 $1/2$ 秒。[取等与对照](../integration/Downstream/IntegralDemo/RateDwell.lean#L137)同时证明

$$
\frac{1-|d(0)|}{1}=\frac12=\Delta t<\frac{1}{1}.
$$

```sh
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.RateDwell
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.RateDwell
```

[反例 161](Assumptions.md#rate-161)单独检验空间常数的相减问题。[逐式核查](Chapter7Coverage.md#rate-dwell)说明怎样给出三类触发面共同有效的下界，以及跨段使用还需要哪些条件。

<a id="drift-history"></a>

## 第 7.2.1 节 · 如何选择漂移更新与检查重启

使用[主库总入口](../ILeanSafeAutonomyCBF.lean)。`b` 是更新前的固定基线，`d 1` 起是逐次观测的速差。比较同一份样本时，`incremental` 只加本次速差，`rebuild` 从基线重算，二者逐步相等。若复用从下标零开始的 `driftSum`，要显式提供 `d 0 = 0`。下例还检查在第 $k$ 步将整个历史再加到上次漂移上的 `cumulative` 是否碰巧得到相同结果。

```lean
import ILeanSafeAutonomyCBF

open SafeAutonomyCBF.EventDriven SafeAutonomyCBF.EventDriven.DriftHistory

example {E : Type*} [NormedAddCommGroup E] (b : E) (d : ℕ → E)
    (h₀ : d 0 = 0) (k : ℕ) :
    incremental b d k = b + driftSum d k := by
  rw [incremental_eq_rebuild, rebuild_eq_driftSum b h₀]

example {E : Type*} [NormedAddCommGroup E] (b : E) (d : ℕ → E) (k : ℕ) :
    cumulative b d k = rebuild b d k ↔
      (∑ i ∈ Finset.range k, driftSum d i) = 0 :=
  cumulative_eq_rebuild_iff b d k
```

**接入实际轨迹。** 对状态相关的漂移，先在旧模型的重置前状态、新模型的重置后状态分别核实漂移值，再用 [EVT-283 至 EVT-285](TheoremIndex.md#evt-283) 构造 `IsModelReset`。若保留指令且增益项一致，`innovation_zero` 给出零速差。若换指令，用 `innovation_strict` 验证各坐标的失配严格小于阈值，另查状态误差与模型位移。改变漂移可能改变下次事件与样本，不能把一种实现的时刻表直接交给另一种。见[反例 160](Assumptions.md#drift-160)和[逐式核查](Chapter7Coverage.md#drift-history)。

**独立下游复验。** [标量系统](../integration/Downstream/IntegralDemo/DriftHistory.lean#L23)取实际速度 $2+2u$、模型速度 $a+u$，初始漂移 $2$，输入 $[-1,1]$。状态误差、速差和位移半径依次为 $2,5/4,3$，每段都用从零开始的局部时间。

| 核对点 | 可直接复用的证据 |
| --- | --- |
| 两次触发 | 指令依次为 $1,0$，两段均在第 1 秒[首次触及位移面](../integration/Downstream/IntegralDemo/DriftHistory.lean#L73)。重置前的实际与模型状态对为 $(4,3),(6,7)$，[读数](../integration/Downstream/IntegralDemo/DriftHistory.lean#L81)为 $+1,-1$。 |
| 比较三种规则 | [漂移序列](../integration/Downstream/IntegralDemo/DriftHistory.lean#L86)分别为 $2→3→3$ 和两组 $2→3→2$。两种修正都给出[第二次重置](../integration/Downstream/IntegralDemo/DriftHistory.lean#L103)的证明。 |
| 保持或切换指令 | 第二次重置后保留 $0$ 时修正速差为零，切换至 $-1/2$ 时为 $-1/2$，[仍严格在盒内](../integration/Downstream/IntegralDemo/DriftHistory.lean#L123)。同样切换时重复累加得到 $-3/2$，[超出闭界](../integration/Downstream/IntegralDemo/DriftHistory.lean#L145)。 |
| 下一段 | 修正模型有[共同解](../integration/Downstream/IntegralDemo/DriftHistory.lean#L138)，[下一次首次接触](../integration/Downstream/IntegralDemo/DriftHistory.lean#L168)发生在 2 秒后。 |

```sh
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.DriftHistory
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.DriftHistory
```

<a id="objective-transfer"></a>

## 第 7.2.1 节 · 如何从事件求解结果证明原始 OCP 最优性

[判据与量词](Chapter7Coverage.md#objective-transfer) · [主库](../ILeanSafeAutonomyCBF/EventDriven/ObjectiveTransfer.lean) · [反例 159](Assumptions.md#objective-159) · [独立下游](../integration/Downstream/IntegralDemo/ObjectiveTransfer.lean)

先确定希望比较的决策范围。把一条轨迹的原始终端罚项减去松弛积分罚项，得到 `Q.penaltyGap P x δ`。当原始运行代价为平方范数时，可以直接比较各轨迹的罚项差。

| 已有证据 | 使用接口 | 注意事项 |
| --- | --- | --- |
| 冻结最优且能执行整个保持段 | `Q.const_hold_le_of_optimal` | 仅比较同程序、同初态、同长的常值决策对。 |
| 两组原始和事件代价可积 | `Q.ocp_le_iff_gap`、`Q.ocp_reverse_iff_gap` | 逐组使用实际终点。相同罚项差可直接用 `Q.ocp_le_iff_of_gap_eq`。 |
| 已为所有原始竞争者选取可比较的松弛 | `Q.ocp_isOptimal_iff_gap` | 竞争者覆盖原始可行且运行代价可积的全部经典解。 |
| 可从原始竞争者构造带代价下界的冻结可行对 | `Q.ocp_isOptimal_of_lower_bound` | 检查候选原始可行、可积，并验证下界在候选处取到。 |
| 已证实际保持段对可变松弛最优 | `Q.ocp_isOptimal_of_hold_bound` | 下界改用完整保持段的积分代价，不能直接用起点最优代替。 |

**最小调用片段。** 只需导入总入口。下面用 `cover` 表示构造竞争决策的证明，用 `ht` 表示候选恰好达到下界。

```lean
import ILeanSafeAutonomyCBF

open SafeAutonomyCBF SafeAutonomyCBF.EventDriven

example {E U κ ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [Fintype κ]
    (P : OCP E U ι) (Q : Program E U κ) {x : ℝ → E} {u : ℝ → U}
    {z : (κ → ℝ) × ℝ} {a c : ℝ} (ha : 0 < a) (ho : Q.point.IsOptimal z)
    (hx : P.Feasible x u) (hi : P.CostIntegrable u)
    (ht : P.cost x u = a * Q.point.cost z + c)
    (cover : ∀ y v, P.Feasible y v → P.CostIntegrable v →
      ∃ w, Q.point.Feasible w ∧ a * Q.point.cost w + c ≤ P.cost y v) :
    P.IsOptimal x u :=
  Q.ocp_isOptimal_of_lower_bound ha ho hx hi ht.le cover
```

**具体正例。** 沿用反例 159 的[原问题](../integration/Downstream/IntegralDemo/ObjectiveTransfer.lean#L34)，只把[事件程序](../integration/Downstream/IntegralDemo/ObjectiveTransfer.lean#L49)的 CLF 衰减系数从 $1$ 改为 $5/4$。冻结最优对为 $(1/2,1/4)$，点代价为 $5/16$。分别证明[冻结最优](../integration/Downstream/IntegralDemo/ObjectiveTransfer.lean#L93)、[原始执行可行](../integration/Downstream/IntegralDemo/ObjectiveTransfer.lean#L102)、[整段 CLF 可行](../integration/Downstream/IntegralDemo/ObjectiveTransfer.lean#L112)和[候选取等](../integration/Downstream/IntegralDemo/ObjectiveTransfer.lean#L125)。核心工作是构造 `cover`。

1. 对任意可行且运行代价可积的原始轨迹 $z$ 和控制 $v$，令 $m=z(1)$。由中值定理和输入界得 [$m\in[-1,1]$](../integration/Downstream/IntegralDemo/ObjectiveTransfer.lean#L137)。
2. 令 $g(t)=2mz(t)-m^2t$。由 $(v(t)-m)^2\ge0$ 得 $g'(t)\le v(t)^2$。应用[积分估计](../integration/Downstream/IntegralDemo/ObjectiveTransfer.lean#L146)得到 $m^2=g(1)-g(0)\le\int_0^1 v(t)^2\,dt$。证明未额外假设控制连续。
3. 选择[冻结可行对](../integration/Downstream/IntegralDemo/ObjectiveTransfer.lean#L80) $w=(m,5/4-2m)$。松弛允许为负，且在冻结 CLF 行上取等。这个决策仅用于比较，无须让原始控制在整段取常值。[下界证明](../integration/Downstream/IntegralDemo/ObjectiveTransfer.lean#L171)给出

$$
\frac25 j(w)+\frac38
=\frac25\left(m^2+\left(\frac54-2m\right)^2\right)+\frac38
=m^2+(1-m)^2\le J(z,v).
$$

候选 $u=1/2$ 对应 $m=1/2$，原始代价和下界都等于 $1/2$。[调用迁移定理](../integration/Downstream/IntegralDemo/ObjectiveTransfer.lean#L184)即得[原始全局最优性](../integration/Downstream/IntegralDemo/ObjectiveTransfer.lean#L188)。这个正例依赖给定系统、时域和目标，不把 $5/4$ 当作通用调参规则，也不推出常松弛在允许时变松弛的事件问题中最优。

在项目根目录复验独立客户端。

```powershell
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.ObjectiveTransfer
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.ObjectiveTransfer
```

**如何确认反例中的 B 也是原始全局最优解。** 上面的独立下游只依赖总入口和 Mathlib。另在本仓库内做一次交叉核验，下列片段同时查看两份测试的局部定义。前两条等式由 `rfl` 验证原问题相同、事件程序只改变了衰减系数。于是下游的原问题最优性证明可以直接用在反例的 B 上。B 在反例中的松弛为 $0$，下游选用 $1/4$，两者物理控制相同，原始目标不含松弛。

```lean
module
import all IntegralDemo.ObjectiveTransfer
import all Tests.Counterexamples.ObjectiveReversal
import Mathlib.Tactic.NormNum

open Counterexamples.ObjectiveReversal

example : IntegralDemo.ObjectiveTransfer.P = P := rfl

example : IntegralDemo.ObjectiveTransfer.Q =
    {Q with ε := 5/4, ε_pos := by norm_num} := rfl

theorem competitor_B : P.IsOptimal (path (1 / 2)) (fun _ ↦ 1 / 2) :=
  IntegralDemo.ObjectiveTransfer.original_optimum

#print axioms competitor_B
#print axioms IntegralDemo.ObjectiveTransfer.optima
```

这段交叉核验同时导入 `IntegralDemo.ObjectiveTransfer` 和 `Tests.Counterexamples.ObjectiveReversal`，只用于核查数据一致性。复验时在仓库根目录将片段保存为 `tmp/Compare.lean`，先构建 `Checks` 和上面的独立客户端，再运行

```powershell
lake -d integration/Downstream --keep-toolchain --no-cache env lean (Resolve-Path -LiteralPath tmp/Compare.lean).Path
```

<a id="model-clf"></a>

## 第 7.2.1 节 · 如何把式 (7.8) 的代数约束换成模型轨迹上的导数约束

[主库接口](../ILeanSafeAutonomyCBF/EventDriven/ModelCLF.lean) · [条件与证明](Chapter7Coverage.md#model-clf) · [反例 158](Assumptions.md#max-norm-158) · [独立下游源码](../integration/Downstream/IntegralDemo/ModelCLF.lean)

先给出共同输入下的解 `run`。真实轨迹为 $x$，模型轨迹为 $y$。下列接口计算 $V\circ y$ 的导数。要得到真实系统的衰减估计，还需单独证明相应的迁移条件。

| 用途 | 方案 A · 实内积状态空间，$V(z)=\lVert z-K\rVert^2$ | 方案 B · 一般实赋范状态空间 |
| --- | --- | --- |
| 轨迹上一点 | `run.relaxed_iff_inner ht hd K ε d` | `run.relaxed_iff_of_differentiableAt ht hd hV ε d`，允许一般 $V$ |
| 事件决策 | `Q.feasible_iff_deriv_inner hT hy run d` | `Q.feasible_iff_deriv_of_differentiableAt hT hy run hV₀ d` |
| 闭保持段 | `Q.feasibleOn_iff_deriv_inner hT hx hy run` | `Q.feasibleOn_iff_deriv_of_differentiableAt hT hx hy run hV` |

两条事件接口都使用固定指令、正时长 `hT` 和模型起点等式 `hy`。闭段接口还核对真实起点 `hx`。方案 B 在事件决策时验证起点可微，在闭段上验证每个访问点可微。[最大范数正例](../Tests/ModelCLF.lean#L71)通过坐标严格占优取得此证据，得到[首尾松弛界 $8$ 与 $15$](../Tests/ModelCLF.lean#L112)。

下面的片段只需导入总入口。`ht` 表示考察时刻属于时间集，`hd` 保证该处的时间导数唯一。若只需 `HasDerivWithinAt`，调用 `run.hasDerivWithinAt_model ht hV` 即可。

```lean
import ILeanSafeAutonomyCBF

open Set SafeAutonomyCBF SafeAutonomyCBF.ModelMatching

example {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {F : E → U → E} {A : ControlAffineSystem E U}
    {u : ℝ → U} {x y : ℝ → E} {I : Set ℝ} {t : ℝ} {V : E → ℝ}
    (run : IsJointRunOn F A u x y I) (ht : t ∈ I)
    (hd : UniqueDiffWithinAt ℝ I t) (hV : DifferentiableAt ℝ V (y t)) (ε d : ℝ) :
    A.clfValue V ε (y t) (u t) ≤ d ↔ derivWithin (V ∘ y) I t + ε * V (y t) ≤ d :=
  run.relaxed_iff_of_differentiableAt ht hd hV ε d
```

**独立下游如何使用方案 A。** [标量模型和真实系统](../integration/Downstream/IntegralDemo/ModelCLF.lean#L56)在 $[0,2]$ 共享指令 $1$。模型 $y(t)=t$，真实轨迹 $x(t)=2t$，取 $K=1$ 和 $\epsilon=3$。模型在 $t=1$ 穿过目标，平方误差在 $0,1,2$ 的[导数依次为 $-2,0,2$](../integration/Downstream/IntegralDemo/ModelCLF.lean#L83)。

- [事件决策](../integration/Downstream/IntegralDemo/ModelCLF.lean#L92)的最小松弛为 $1$。[整段可行](../integration/Downstream/IntegralDemo/ModelCLF.lean#L100)要求对每个 $t$ 都有 $\delta(t)\ge (3t-1)(t-1)$。[仿射松弛 $1+2t$](../integration/Downstream/IntegralDemo/ModelCLF.lean#L109)可行，若使用常数，则[最小值为 $5$](../integration/Downstream/IntegralDemo/ModelCLF.lean#L115)。
- [`event_only_slacks`](../integration/Downstream/IntegralDemo/ModelCLF.lean#L144)把 [EVT-053](TheoremIndex.md#evt-053) 的三个代数条件与整段判据放在一起验证。常松弛 $d=1$ 恰好通过事件点，却不能覆盖末端。$d=5$ 已能覆盖整段。用 `(Q.feasible_iff v d).mp h` 从事件点可行证明 `h` 提取三项时，第三项只给出模型当前状态的 CLF 代数界。
- 由 `h : Q.FeasibleOn …` 得到 `h.model_relaxedAlong`，再调用第 2 章的 `value_le`。[子区间估计](../integration/Downstream/IntegralDemo/ModelCLF.lean#L135)对任意 $0\le a\le t\le 2$ 使用上界 $1+2t$。
- 如需[二次代价](../integration/Downstream/IntegralDemo/ModelCLF.lean#L128)，单独验证物理输入空间的内积结构，再用 `Q.quadratic_cost_inner` 或 `Q.lifted_quadratic_cost_inner`。这一步不涉及状态空间的内积结构。约束的仿射表示仍需另验。

在仓库根目录运行以下命令即可构建并重放 `IntegralDemo.ModelCLF`。

```powershell
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.ModelCLF
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.ModelCLF
```

<a id="event-hold"></a>

## 第 7.2.1 节 · 检查单个事件区间

使用 `import ILeanSafeAutonomyCBF` 调用本节接口。在仓库根目录运行以下命令，构建单段事件示例。

```powershell
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.EventHold
```

1. **先核实监测量的来源。** 若已有两条共同执行的轨迹，以 [`observe`](../ILeanSafeAutonomyCBF/EventDriven/Hold.lean#L40) 提供同一输入和本段起点。由 [`regular_observe`](TheoremIndex.md#evt-024) 验证连续性，另给出真实速度沿段连续的证据。要验证全状态界，传入完整坐标系。只传入部分投影时，结论也只覆盖这些投影。直接使用 `Monitor` 可以研究纯信号问题，此时没有自动获得的动力学含义。
2. **检查重置后的起点。** [`inside_reset_iff`](TheoremIndex.md#evt-025) 在同步后把初始条件化成新速差的严格界。若在选择新输入之前就要检查，用 [`strict_for_inputs`](TheoremIndex.md#evt-022) 对全部允许指令留出裕量。若已选定指令，用 [`strict_iff`](TheoremIndex.md#evt-020) 做精确判定。
3. **按第一个分量触界截断。** `FirstAfter M.Hit a b` 记录从 $a$ 起首次触界是 $b$。整组向量等号可能错过更早的接触，见[反例 146](Assumptions.md#vector-trigger-146)。下面的代码在只知道某个有限时域内发生过触界时，提取第一次触界及直到该时刻的闭界。

```lean
import ILeanSafeAutonomyCBF

open Set SafeAutonomyCBF.EventDriven

example {ι : Type*} [Finite ι] {M : Monitor ι} {a T : ℝ}
    (hc : M.Regular (Icc a T)) (ha : M.Inside a)
    (hit : ∃ q ∈ Ioc a T, M.Hit q) :
    ∃ b ≤ T, FirstAfter M.Hit a b ∧ ∀ q ∈ Icc a b, M.Within q := by
  obtain ⟨b, hb, first⟩ := Monitor.exists_first hc ha hit
  have sub : Icc a b ⊆ Icc a T := Icc_subset_Icc le_rfl hb
  have reg : M.Regular (Icc a b) :=
    ⟨fun i ↦ (hc.1 i).mono sub, fun i ↦ (hc.2.1 i).mono sub,
      fun i ↦ (hc.2.2 i).mono sub⟩
  exact ⟨b, hb, first, (Monitor.bounds_until_first reg ha first).2⟩
```

**两条实际分支**　[下游模型](../integration/Downstream/IntegralDemo/EventHold.lean#L19)从同一次重置出发。选 $u=1$ 时，先证明[首次触界时刻](../integration/Downstream/IntegralDemo/EventHold.lean#L74)，再调用 [`bounds_after_reset`](TheoremIndex.md#evt-027) 核实[实际误差导数界](../integration/Downstream/IntegralDemo/EventHold.lean#L92)。选 $u=0$ 时，调用 [`first_or_forever`](TheoremIndex.md#evt-015) 处理[永久无触界](../integration/Downstream/IntegralDemo/EventHold.lean#L105)。如果解仅给到某个有限终点，则用 [`inside_of_no_hit`](TheoremIndex.md#evt-013)，不能推断终点之后的行为。

<a id="robust-hold"></a>

## 第 7.2.1 节 · 如何调用单段安全定理

本节只需 `import ILeanSafeAutonomyCBF`。在命名空间 `SafeAutonomyCBF.EventDriven` 下，按已经掌握的证据选择接口。

| 手头的证据 | 调用入口 |
| --- | --- |
| 满足[域与执行条件](Chapter7Coverage.md#hold-domains)，有精确分项极值、非负鲁棒行和任一分量首次触界 | [`theorem71_on_hold`](TheoremIndex.md#evt-051) |
| 只掌握有效的保守下界，或使用备注 7.1 的联合极值 | [`Bound.on_hold`](TheoremIndex.md#evt-050)，输入整段闭界和半开段严格速差界。精确证书可用 [`Exact.separate`](TheoremIndex.md#evt-039) 或 [`Exact.joint`](TheoremIndex.md#evt-040) 转换。 |
| 已知有限时域内没有触界 | [`Bound.no_hit`](TheoremIndex.md#evt-052) |
| 要求模型 CLF 约束沿整段成立 | [`Program.feasibleOn_iff`](TheoremIndex.md#evt-059) 用同一个辅助量，逐时核对变化的模型状态及松弛。 |
| 求解器输出辅助变量 | [`Program.lifted_feasible_iff`](TheoremIndex.md#evt-055) 消去辅助量，随后以 [`Program.feasible_iff`](TheoremIndex.md#evt-053) 提取非负鲁棒行。 |

[独立下游文件](../integration/Downstream/IntegralDemo/RobustHold.lean)构造 $\dot x=\dot y=u$，取 $u=1$，$x(t)=y(t)=t$。令 $b=\alpha_1=\mathrm{id}$，三组半径均为 1，安全输出在初始时刻为零。该例依次验证[输出匹配](../integration/Downstream/IntegralDemo/RobustHold.lean#L40)、[共同执行](../integration/Downstream/IntegralDemo/RobustHold.lean#L49)、[首次触界](../integration/Downstream/IntegralDemo/RobustHold.lean#L57)与[精确极值](../integration/Downstream/IntegralDemo/RobustHold.lean#L64)。由于速差项最低为 $-1$，而输入项为 1，式 (7.16) 恰取等号。

[实际调用](../integration/Downstream/IntegralDemo/RobustHold.lean#L96)的结果是一个合取。给定 `ht : t ∈ Icc (0 : ℝ) 1`，`(confirmed t ht).1` 得 $0\le t$，`(confirmed t ht).2` 得 $0\le 1+t$。后者验证真实一阶 CBF 表达式。右端点仍使用旧指令，下一次重置需重新确认所有证据。

[`distinct_domains`](../integration/Downstream/IntegralDemo/RobustHold.lean#L108)将同一算例的真实证书限制到 $D=[0,1]$，模型证书限制到 $B=\{0\}$，保留 `C.X = univ`。传给 `theorem71_on_hold` 的两项 `MapsTo` 分别针对 `D` 和 `C.X`。调用 `distinct_domains.1` 可验证模型在正时间已离开 $B$，`distinct_domains.2` 仍给出包括右端点在内的安全性。

```powershell
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.RobustHold IntegralDemo.ModelCLF
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.RobustHold IntegralDemo.ModelCLF
```

若从优化问题出发，要把同一模型、同一极值域、同一时刻和实际执行输入连接起来。点决策最优性本身不能提供首次触界、执行解或重置裕量，见[逐式核查](Chapter7Coverage.md#program721)。

<a id="high-hold"></a>

## 第 7.2.2 节 · 从高阶鲁棒行到真实输出安全

导入 `ILeanSafeAutonomyCBF`，打开 `SafeAutonomyCBF.EventDriven`。下面的下游案例只通过主库公共入口取得项目接口。

| 步骤 | 双积分器实例 | 换成自己的系统时需提供 |
| --- | --- | --- |
| 定义 [`HighData`](../ILeanSafeAutonomyCBF/EventDriven/HighJet.lean#L25) 实例 [`P`](../integration/Downstream/IntegralDemo/HighModel.lean#L34) | $m=2$，$b(z)=z_1$，恒等增益，$H_1=y_2+e'_1+H_0$ | 模型、输出、输入方向、观测、环境域、中心、各阶半径及候选层 |
| 验证[低层等式](../integration/Downstream/IntegralDemo/HighHold.lean#L53) | 直接验证每个输入及最高误差导数都满足递推，另证[输出同阶](../integration/Downstream/IntegralDemo/HighHold.lean#L30) | 仅同阶不足以消去混合点输入项。可从 `HighData.consistent_of_tower` 开始。 |
| 核实[分项极值](../integration/Downstream/IntegralDemo/HighExtrema.lean#L66) | 漂移、比较项、最高误差项、余项下界依次为 $0,0,-1/4,-3/4$，输入列恒为 1 | `HighExact` 的各项上下界与取到见证，或改用 `HighBound` 的全域不等式 |
| 核实[共同执行](../integration/Downstream/IntegralDemo/HighHold.lean#L73)和[首次触界](../integration/Downstream/IntegralDemo/HighHold.lean#L107) | 取 $u=1$，$x(t)=y(t)=(t^2/2,t)$，在 $t=1/2$ 模型速度位移率先触界 | 同一输入下的共同解、误差光滑性、各层初值、增益条件与观测证据 |
| 调用 [`theorem72_on_hold`](../ILeanSafeAutonomyCBF/EventDriven/HighSafety.lean#L106) 得到 [`confirmed`](../integration/Downstream/IntegralDemo/HighHold.lean#L134) | 鲁棒行 $u-1=0$，最高误差系数非零，末行[精确为](../integration/Downstream/IntegralDemo/HighHold.lean#L124) $1+2t+t^2/2$ | 在实际段上识别所验证的行、中心、输入及递推 |

给定 `ht : t ∈ T`，`(confirmed t ht).1` 返回真实输出非负，`(confirmed t ht).2.1` 返回所有低层非负，`(confirmed t ht).2.2` 返回末行非负。若需要直接用段内导数书写结论，可用 [`HighData.physical_iff`](TheoremIndex.md#evt-096) 的反向蕴含。

已知全域下界但未证明取到时，用 [`HighBound.on_hold`](TheoremIndex.md#evt-097) 配闭段与半开段监测证据。未触界的有限段用 [`theorem72_no_hit`](TheoremIndex.md#evt-099)。[`before_contact`](../integration/Downstream/IntegralDemo/HighHold.lean#L145) 对任意 $0<c<1/2$ 将共同解限制到 $[0,c]$，在新域上重新核实各阶误差和监测界，继而用 `physical_iff` 得到包括新终点的三层非负性。仅需点态决策时，用 [`HighExact.program_hasOptimum_iff`](TheoremIndex.md#evt-093)。点态最优性不能代替共同执行或重置后的裕量。

```powershell
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.HighHold
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.HighModel
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.HighExtrema
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.HighHold
```

<a id="multi-hold"></a>

#### 从逐段证书得到目标时间域上的安全性

导入 `ILeanSafeAutonomyCBF`，打开 `SafeAutonomyCBF.EventDriven` 与 `SafeAutonomyCBF.SampledData`。先固定真实轨迹和安全输出，再按实际执行选择接口。以下调用均不需要预先假设每个事件点安全。

| 需要证明的结论 | 一阶 | 高阶 |
| --- | --- | --- |
| 已完成的有限闭前缀 | [`theorem71_prefix`](TheoremIndex.md#evt-117) 取事件数 $N$ | [`theorem72_prefix`](TheoremIndex.md#evt-130) 取末段下标 $N$，共 $N+1$ 段 |
| 无限段覆盖集合 $I$ 上的输出安全 | [`theorem71_multi`](TheoremIndex.md#evt-118) | [`theorem72_multi`](TheoremIndex.md#evt-132) |
| 覆盖半轴时，按切换后的新指令读取当前段的全部物理层 | 可在指定闭段用 [`LowPiece.contact`](TheoremIndex.md#evt-115) | [`theorem72_active`](TheoremIndex.md#evt-131) |
| 有限次事件后永久保持 | [`theorem71_tail`](TheoremIndex.md#evt-119)，允许零次事件 | [`theorem72_tail`](TheoremIndex.md#evt-133)，零次事件直接用 [`HighPiece.forever`](TheoremIndex.md#evt-128) |

1. **按段准备执行证据。** 为该段实际采用的模型与指令构造 `LowPiece` 或 `HighPiece`，另外证明该段末端是 `FirstAfter`。在每次重置后按新输入验算监测量。高阶情形可用 [`high_inside_reset_iff`](TheoremIndex.md#evt-124) 将检查化为各阶导数不等式。
2. **传递安全初值。** 一阶只提供首段初值。高阶给出首段 $0\le i<m$ 各层非负，并提供 `LayerLink`。若用同一组状态函数表示物理低层，可用 [`StateLayers.link`](TheoremIndex.md#evt-122)。二阶还可直接用 [`LayerLink.two`](TheoremIndex.md#evt-123)。无需令切换前后的末行残差相等。
3. **选择时间域。** 对无限段，传入 `τ.Covers I`。要覆盖半轴，可用 [`Monitor.inside_and_covers`](TheoremIndex.md#evt-113) 或 [`HighMonitor.inside_and_covers`](TheoremIndex.md#evt-114) 证明驻留时间下界之和发散。若事件终止，须为剩余半轴提供同一保持指令的执行证书和无后续触界证明。

**可运行示例。** [一阶积分器](../integration/Downstream/IntegralDemo/EventSequence.lean#L55)以 $u=1$ 沿 $x(t)=t$ 运动，模型每移动一个单位触发。用[统一裕量与增长界](../integration/Downstream/IntegralDemo/EventSequence.lean#L128)证明覆盖，得到[持续运动安全](../integration/Downstream/IntegralDemo/EventSequence.lean#L171)。若在第三次触发后改用 $u=0$，[永久保持](../integration/Downstream/IntegralDemo/EventSequence.lean#L211)给出 $x(t)=\min(t,3)$ 的全时安全。

[二阶积分器](../integration/Downstream/IntegralDemo/HighSequence.lean#L40)沿 $(t,1)$ 匀速运动，每隔 $1/2$ 触发。先验证[物理状态层](../integration/Downstream/IntegralDemo/HighSequence.lean#L111)、[换段衔接](../integration/Downstream/IntegralDemo/HighSequence.lean#L123)和[严格重启](../integration/Downstream/IntegralDemo/HighSequence.lean#L134)，再分别证明[输出安全](../integration/Downstream/IntegralDemo/HighSequence.lean#L169)与[活动段全部物理层非负](../integration/Downstream/IntegralDemo/HighSequence.lean#L177)。另有[从起点静止](../integration/Downstream/IntegralDemo/HighSequence.lean#L241)的无事件分支。

```powershell
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.EventSequence IntegralDemo.HighSequence
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.EventSequence
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.HighSequence
```

<a id="brake-tail"></a>

### 一次制动后如何直接调用 EVT-133

[`v0.7.0`](#chapter7-snapshot) 的主库总入口导出 [`SafeAutonomyCBF.EventDriven.theorem72_tail`](TheoremIndex.md#evt-133)。[`IntegralDemo.BrakeTail.confirmed`](../integration/Downstream/IntegralDemo/BrakeTail.lean#L111) 是独立下游给出的具体证明。其证明项直接使用该原定理，取 $m=2,N=0$。从库外复用算例时，在下游工程中保留 `IntegralDemo` 下的 `HighModel`、`HighExtrema`、`BrakePath`、`BrakeBounds` 和 `BrakeTail` 五个模块。只使用一般定理的工程直接导入 `ILeanSafeAutonomyCBF` 即可。

```lean
import ILeanSafeAutonomyCBF
import IntegralDemo.BrakeTail

open Set SafeAutonomyCBF.EventDriven
open IntegralDemo.HighHold IntegralDemo.BrakeTail

example (t : ℝ) (ht : 0 ≤ t) : 0 ≤ (path t).1 :=
  confirmed t ht

example : LayerLink (Prod.fst ∘ path) P.α 2 (Icc 0 1) (Ici 1) 1 := link

example : ∀ t ∈ Ioi (1 : ℝ), ¬ rest.monitor.Hit t := no_hit

example : 0 ≤ (path 1).1 ∧ ∀ t ≥ (1 : ℝ), path t = (9/2, 0) :=
  ⟨confirmed 1 (mem_Ici.mpr zero_le_one), fun _ ht ↦ on_rest ht⟩
```

前两行 `import` 分别提供主库与算例。`confirmed` 给出全时输出安全，静止状态来自 `on_rest`。当 $N=0$ 时仍有一个有限窗口和一次触界，向半轴的 `link` 与 `no_hit` 都必须证明。对照[低层跳变反例](../Tests/EventTailLink.lean#L39)，输出连续仍可使第一层从 $2$ 跳到 $-1$。详细计算见[两段的鲁棒行与物理层](Chapter7Coverage.md#brake-tail)。

从仓库根目录复验下游正例及主工程中的负向回归。

```powershell
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.BrakeTail
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.BrakePath IntegralDemo.BrakeBounds IntegralDemo.BrakeTail
lake --no-cache build Tests.EventTailLink
```

<a id="multi-agent"></a>

#### 第 7.2.3 节 · 验证一条共同控制指令

通过 `import ILeanSafeAutonomyCBF` 使用下列 `SafeAutonomyCBF.EventDriven` 接口。完整调用集中在[多智能体下游模块](../integration/Downstream/IntegralDemo/MultiAgent.lean)，其高阶部分复用同一客户端的[双积分器示例](../integration/Downstream/IntegralDemo/HighSequence.lean)。

| 已有证据或需要检查的问题 | 推荐接口 |
| --- | --- |
| 各方模型、误差和速差盒 | 用 `AgentBox` 构造 `pairCell` 和 `jointPoints`。先用 [`jointPoints_nonempty_iff`](TheoremIndex.md#evt-141) 核实自车样本能否共用。 |
| 不同邻居给出不同的输入条件 | 先建 `pairInputs`。向量输入用 [`joint_rows_lift_iff`](TheoremIndex.md#evt-146)，标量区间用 [`scalar_rows_feasible_iff`](TheoremIndex.md#evt-149)。 |
| 需要从多个监测器选时间 | `seven` 合并全部事件。[`seven_next`](TheoremIndex.md#evt-158) 要求被监测列非零起步、各方严格在盒内且监测连续。初始与重启风险见[反例 150](Assumptions.md#sign-150)、[反例 164](Assumptions.md#restart-164)。可改用[选择性监测或迟滞监测](#sign-restart)。 |
| 已知所有对的实际指令及共同首触 | 提供 `LowPiece` 或 `HighPiece`，用 [`multi_low_hold`](TheoremIndex.md#evt-163) 或 [`multi_high_hold`](TheoremIndex.md#evt-164)。未先触发的邻居不必另找一个虚拟触界。 |
| 需要覆盖一个给定时间集 | 将 `τ.Covers I` 和逐段证书交给 [`multi_low`](TheoremIndex.md#evt-165) 或 [`multi_high`](TheoremIndex.md#evt-166)。高阶分支须为每对核实初始低层和切换衔接。 |
| 一阶系统，同一自车状态并已知各段变化上界 | [`seven_low`](TheoremIndex.md#evt-168) 同时返回时间覆盖和共同安全，两项分别从结果的 `.1` 和 `.2` 读取。 |

**一阶示例。** [两对实际状态](../integration/Downstream/IntegralDemo/MultiAgent.lean#L43)分别为 $(t,-3-t)$ 和 $(t,-2)$，安全函数为 $x-y-1$。先验证[联合域非空](../integration/Downstream/IntegralDemo/MultiAgent.lean#L66)与[共同指令 1](../integration/Downstream/IntegralDemo/MultiAgent.lean#L108)。移动邻居的位移每 1 秒触界，静止邻居与自车这一对若继续保持则在 2 秒后触界，因此每次都[提前结束](../integration/Downstream/IntegralDemo/MultiAgent.lean#L187)。实际输入列恒为 1。将[共用自车监测](../integration/Downstream/IntegralDemo/MultiAgent.lean#L266)、[七类事件的首个时刻](../integration/Downstream/IntegralDemo/MultiAgent.lean#L286)和 $\eta=1/2,L=1$ 送入[全时定理](../integration/Downstream/IntegralDemo/MultiAgent.lean#L300)，也可将[覆盖证明](../integration/Downstream/IntegralDemo/MultiAgent.lean#L245)单独交给[一阶多段定理](../integration/Downstream/IntegralDemo/MultiAgent.lean#L312)。

**二阶示例。** 自车沿 $x=t$ 运动，两名邻居静止在 $-1,-2$。取[相对安全余量和速度](../integration/Downstream/IntegralDemo/MultiAgent.lean#L340)为状态，两条轨迹为 $(t,1)$ 与 $(t+1,1)$，共同加速度为 0。两对每隔 $1/2$ 秒[同时触界](../integration/Downstream/IntegralDemo/MultiAgent.lean#L408)。先用 $\eta=1/4,L=1$ 给出[共同时间覆盖](../integration/Downstream/IntegralDemo/MultiAgent.lean#L449)，再验证[物理低层衔接](../integration/Downstream/IntegralDemo/MultiAgent.lean#L470)并调用[高阶多段定理](../integration/Downstream/IntegralDemo/MultiAgent.lean#L480)。两个示例都证明所有 $t\ge0$ 的两条间距约束，均未要求所选指令是某个目标函数的最优解。

```powershell
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.MultiAgent
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.MultiAgent
```

<a id="unknown-acc"></a>

#### 第 7.3 节 · 从车距读数到采样间安全

导入 `ILeanSafeAutonomyCBF`。下列接口属于 `SafeAutonomyCBF.EventDriven.Gap`，双通道重置单列在 `SafeAutonomyCBF.EventDriven.GapReset`。

| 已掌握的数据 | 调用方式 | 应先核对 |
| --- | --- | --- |
| 真实和名义车辆的同一段解 | 对照[从车辆方程构造的读数](../Examples/ACCGapTrace.lean#L56)，提供 `Follows` | `Reading.z` 存名义车距减安全距离，`Reading.e` 存真实与名义车距之差。误差的速率和加速度分开提供。 |
| 名义速度区间及阻力系数 | [quadratic_minimum](TheoremIndex.md#evt-182) 计算最坏速度，再构造 [Decision](../ILeanSafeAutonomyCBF/EventDriven/GapProgram.lean#L97) | 二次正支必须覆盖整个速度区间。指定跟踪目标、松弛罚权和参考力。 |
| 冻结决策 | [feasible_iff](TheoremIndex.md#evt-186) 检验最小力，[unique_iff](TheoremIndex.md#evt-188) 获取最优解唯一存在 | 使用力而非加速度作为输入，检查实际执行同一力。 |
| 同步前后力与创新 | [同步速度后换力](TheoremIndex.md#evt-180)或[累加校正](TheoremIndex.md#evt-178) | 先确定历史求和约定及导数在何处求值，再核对新误差。 |
| 采样值和量测、变化界 | 构造 [Guard](../ILeanSafeAutonomyCBF/EventDriven/GapHold.lean#L41)，调用 [safe_hold](TheoremIndex.md#evt-190) | 对所有实际时刻要有足够近的已知样本，五通道逐个验裕量。 |
| 多段及下一次求解 | [Execution.recursive](TheoremIndex.md#evt-192) 对任意有限段数使用归纳 | 终点仍需独立的制动预算。只验证首步不能排除[后继失效](../Tests/GapSuccessor.lean#L236)。 |

**独立下游。** 复验下面的片段前，请先按[下游示例配置](#downstream-examples)构建 `IntegralDemo.UnknownACC`。[该文件](../integration/Downstream/IntegralDemo/UnknownACC.lean)只导入总入口及 Mathlib。示例中的真实与名义阻力不同，在车速 1 时用同一物理力 3 保持恒速，车距每秒增大 1。先验[重启](../integration/Downstream/IntegralDemo/UnknownACC.lean#L36)和[最坏速度](../integration/Downstream/IntegralDemo/UnknownACC.lean#L43)，再证[最优对](../integration/Downstream/IntegralDemo/UnknownACC.lean#L55)为 $(3,0)$。每段只有一个起点读数。车距变化率界为 1，其他通道为零，[0.05 秒的裕量](../integration/Downstream/IntegralDemo/UnknownACC.lean#L79)在右端恰好用完。

```lean
module
import all IntegralDemo.UnknownACC

open IntegralDemo.UnknownACC

example : (Q 600).qp.HasUniqueOptimum :=
  (thirty_seconds.1 600 le_rfl).2
```

请将 `module` 放在文件首行。这里用 `import all` 读取下游示例模块的私有声明，主库仍通过公开入口使用。这段调用取出第 600 个保持段结束后的新决策。完整的[执行条件](../integration/Downstream/IntegralDemo/UnknownACC.lean#L99)与[三项返回值](../integration/Downstream/IntegralDemo/UnknownACC.lean#L108)还包括全部已执行决策的最优性和整段两层安全性。若应用需要连续监测的首次事件，请另参阅[定理 7.2 的车辆实例](../Examples/ACCEventHold.lean#L257)。车辆案例保存在项目的 Examples 目录，主库不导入它们。

```powershell
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.UnknownACC
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.UnknownACC
```

<a id="restart-program"></a>

#### 算法 1 · 用可验证的速差上界决定能否换指令

导入 `ILeanSafeAutonomyCBF` 或 `ILeanSafeAutonomyCBF.EventDriven.RestartProgram`。完整调用见[独立项目](../integration/Downstream/IntegralDemo/Restart.lean)。

1. 给定冻结问题 `Q` 和监测盒 `C`。若只研究真实场的严格重启可行性，可用 `Q.canRestart_iff`。对实际未知系统，先证明 `Q.Certifies C F G`。下游正例取 $\dot x=ku,\ \dot y=u$，$3/4\le k\le5/4$ 且 $\lvert u\rvert\le2$。由 $\lvert(k-1)u\rvert\le1/2$，调用 [`certifies_of_reset` 的下游调用](../integration/Downstream/IntegralDemo/Restart.lean#L156) 得到与未知 $k$ 无关的常数上界。
2. 取 $\eta=1/2$，阈值 1。使用 `Q.guarded C G η`，通过 [`guarded_optimal_of_optimal` 的下游调用](../integration/Downstream/IntegralDemo/Restart.lean#L167) 复用原最优解。此例[唯一最优对](../integration/Downstream/IntegralDemo/Restart.lean#L171)仍为 $(1,0)$。若原最优对不通过，检查新问题是否有共同输入。若没有，不应直接下发原指令。
3. 以同一指令构造 $x(t)=kt,\ y(t)=t$。实际速差幅值至多 $1/4$，状态误差至多 $t/4$，首次触界是 $t=1$ 时模型位移达到 1。[`guarded_safe_on_hold` 的调用](../integration/Downstream/IntegralDemo/Restart.lean#L179)证明整个 $[0,1]$ 上 $0\le kt$ 且 $0\le k+kt$。同文件还[直接调用单段定理](../integration/Downstream/IntegralDemo/Restart.lean#L144)作对照。

```sh
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.Restart
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.Restart
```

[反例 152](Assumptions.md#restart-conflict-152)展示输入方向相反时的空交集。[闭裕量取优条件](Chapter7Coverage.md#restart-program)还解释了为什么直接用严格不等式求最优解可能失败。

<a id="high-uniform"></a>

#### 高阶单段安全 · 在求解前验证递推

可导入 `ILeanSafeAutonomyCBF.EventDriven.HighFamily` 或总入口。只使用固定层时，也可单独导入 `ILeanSafeAutonomyCBF.EventDriven.HighUniform`。

**二阶正例。** [独立下游](../integration/Downstream/IntegralDemo/BiasedHigh.lean)使用位置输出和恒等增益。模型加速度为 $u$，真实加速度为 $u+1/8$。两侧初态和目标均为 $(3,0)$，输入区间取 $[-1,1]$，CLF 系数和松弛罚权均取 1。共同保持 $u=0$ 时

$$
y(t)=(3,0),\qquad x(t)=(3+t^2/16,t/8),\qquad
e(t)=(t^2/16,t/8).
$$

误差在每个正时刻非零。位置误差的一阶导数半径为 $1/8$，其余监测半径均为 $1/4$。在 $t=1$ 前所有通道严格入盒，$\dot e_1(1)=1/8$ 首次触界。以下调用在独立 Lake 项目内完成。

| 调用顺序 | 需要提供的证据 | 实际结果 |
| --- | --- | --- |
| 1. 固定层与极值 | [模型及阈值](../integration/Downstream/IntegralDemo/BiasedHighExtrema.lean#L23)，[独立盒上的界](../integration/Downstream/IntegralDemo/BiasedHighExtrema.lean#L52)与[极值见证](../integration/Downstream/IntegralDemo/BiasedHighExtrema.lean#L65) | 漂移、比较、余项、最高误差项下界为 $0,17/8,-3/8,-1/4$，输入列为 1，故行值为 $u+3/2$。 |
| 2. 验证全部输入 | [逐列消去输入与最高误差项](../integration/Downstream/IntegralDemo/BiasedHigh.lean#L174) | 得到 `Q.UniformOn univ`，不依赖待选输入。 |
| 3. 转入实际轨迹 | [共同解](../integration/Downstream/IntegralDemo/BiasedHigh.lean#L79)、[首次触界](../integration/Downstream/IntegralDemo/BiasedHigh.lean#L152)及 [`UniformOn.on_hold` 的调用](../integration/Downstream/IntegralDemo/BiasedHigh.lean#L189) | 得到实际闭段一致性，直接[调用 EVT-098](../integration/Downstream/IntegralDemo/BiasedHigh.lean#L196)。 |
| 4. 从优化结果调用 | [原冻结最优对](../integration/Downstream/IntegralDemo/BiasedHigh.lean#L237)的可行性与硬约束集上的统一证明 | [EVT-210 的调用](../integration/Downstream/IntegralDemo/BiasedHigh.lean#L245)证明最优对 $(0,0)$ 所执行的指令安全。 |
| 5. 用公共界复查 | [将比较项下界降到 $11/8$](../integration/Downstream/IntegralDemo/BiasedHigh.lean#L258)，令各指令共用相同层函数 | 鲁棒行变为 $u+3/4$，[排除原有指令 $-1$](../integration/Downstream/IntegralDemo/BiasedHigh.lean#L282)，仍以 $(0,0)$ 取优并[调用 EVT-218](../integration/Downstream/IntegralDemo/BiasedHigh.lean#L304)。 |

[物理层验证](../integration/Downstream/IntegralDemo/BiasedHigh.lean#L205)覆盖 $[0,1]$ 上的第 0、1、2 层。[实际末行](../integration/Downstream/IntegralDemo/BiasedHigh.lean#L215)为 $3+t^2/16+t/4+1/8$。它和零输入下的认证下界 $3/2$ 含义不同。

如果低层随指令变化，使用 `P.forInput L v`。先验证每个 $v$ 对其自身层的一致性，再给出共同界与所选层的初值。见[反例 153 的递推族](../Tests/HighUniform.lean#L59)及[扩大搜索域后可行性消失的测试](../Tests/HighOuterBox.lean#L211)。

```sh
lake --no-cache build Tests.HighUniform Tests.HighOuterBox Tests.Counterexamples.MovingSearch
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.BiasedHigh
```

<a id="full-execution"></a>

### 如何从事件控制器得到一条全时执行

在独立 Lake 项目中使用 `import ILeanSafeAutonomyCBF` 即可调用以下接口。

| 已掌握的数据 | 选择的接口 |
| --- | --- |
| 有初态以及从每个就绪安全状态走一步的构造 | [exists_fullExecution](TheoremIndex.md#evt-228) 要求给出安全段解。一阶证书可用 [exists_low_full_of_step](TheoremIndex.md#evt-232) 从首次触界推导本段安全。 |
| 已有每段真实解与事件证书 | 物理端点须相接。按已知的[时长下界](Chapter7Coverage.md#full-execution)选用 `low_full_of_uniform`、`low_full_of_sum` 或 `low_full_of_localDwell`。二阶及以上另证层传递，使用同名的 `high_` 系列。 |
| 只有每次求解器返回的最优值 | 核对实际指令、可行解、重启和首次触界，再检验时间覆盖。参见[反例 154](Assumptions.md#optimal-zeno-154)与[反例 155](Assumptions.md#fixed-escape-155)。 |

**一阶，从初始状态构造。** [独立调用](../integration/Downstream/IntegralDemo/FullExecution.lean#L302)给定任意 $a_0\ge0$，初时与初态同为 $a_0$。真实场和模型都是 $\dot x=u$，物理输入属于 $[1,2]$，输出为恒等函数，三个阈值均为 1。从当前同步点 $a$ 开始，鲁棒行是 $u-1+\max(0,a-2)$。原问题的[唯一最优决策](../integration/Downstream/IntegralDemo/FullExecution.lean#L159)为 $(1,2a+a^2)$，附加单位重启裕量后[仍然最优](../integration/Downstream/IntegralDemo/FullExecution.lean#L175)。令 $x(t)=y(t)=t$，速差为零，模型位移在 $a+1$ 首次触界。每步可用 $\eta=L=1$。

[后继关系 Step](../integration/Downstream/IntegralDemo/FullExecution.lean#L291)保留同步、累计校正、精确界、最优解、共同轨迹和段末创新。将该关系交给 `exists_low_full_of_step`，只需构造下一次更新，不预先给出无限时钟。另有[给定时钟的调用](../integration/Downstream/IntegralDemo/FullExecution.lean#L263)，可直接读取 [活动段上的导数](../integration/Downstream/IntegralDemo/FullExecution.lean#L278)。

**二阶，复用已验证的分段解。** [二阶下游](../integration/Downstream/IntegralDemo/FullExecutionHigh.lean#L45)复用[双积分器](../integration/Downstream/IntegralDemo/HighSequence.lean)，真实与模型状态均为 $(t,1)$，输入为零，位置位移每 $1/2$ 秒触发。误差及其一、二阶导数为零。先用统一监测裕量 $1/4$、增长界 1，再将证明所用裕量减小到 $1/[4(n+1)]$。后者[趋于零](../integration/Downstream/IntegralDemo/FullExecutionHigh.lean#L62)，但总和发散，[仍可证明全时执行](../integration/Downstream/IntegralDemo/FullExecutionHigh.lean#L72)。这两个证明使用同一个实际周期。

另有[调和时钟测试](../Tests/FullExecution.lean#L77)，积分器第 $n$ 段使用 $u_n=n+1$，位移达到 1 即触发。实际段长恰为 $1/(n+1)$，不存在统一正下界。此例允许输入无界，仅检验监测、时间与物理拼接。

拿到 `h : FullExecution τ F g u x` 后，`h.active ht` 给出活动半开段、实际指令下的段内导数和安全结论。`h.continuous` 与 `h.bounded_prefix T` 分别给出轨迹连续性和任意给定有限时域上的范数界。全时安全未包含输入最优性，需从指定的后继关系另取。

从项目根目录复验两个下游调用。

```sh
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.FullExecution IntegralDemo.FullExecutionHigh
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.FullExecution
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.FullExecutionHigh
```

<a id="speed-floor"></a>

## 如何在速度盒接近零时建立 ACC 决策

[数学依据](Chapter7Coverage.md#speed-floor) · [反例 167](Assumptions.md#speed-167) · [反例 168](Assumptions.md#rest-168) · [可编译下游示例](../integration/Downstream/IntegralDemo/GapEnvelope.lean)

1. 能证明整个速度盒严格为正时，用 `signed_quadratic_minimum` 构造原 `Decision`。监测给出模型速度范围，真车速度用 `Guard.positive_speeds` 或 `speed_pos_of_deceleration` 单独验证。
2. 若保留带符号阻力且无最小点，改用 `FloorDecision`。输入 `L` 表示 $F_n(v)/M-2v$ 的下界。一般下界用 `robust`，需要完整力集合时用 `hard_iff` 并提供 `IsGLB`。满足 `CrossingDrag` 的跨零盒可用 `CrossingDrag.isGLB`，单位系数用 `unit_signed_infimum`。
3. 求出可行力后核查该力的保持解。零初速的冻结场可先查 `signed_rest_iff` 或 `signed_gap_rest_iff`。已有保持解、监测和初值时，用 `safe_hold` 得到两层安全。下面的片段只依赖主库总入口。

```lean
import ILeanSafeAutonomyCBF

open Set SafeAutonomyCBF.EventDriven.Gap

example (Q : Decision) :
    Q.asFloor.qp (Q.A.drag Q.vertex / Q.A.mass - 2 * Q.vertex) = Q.qp :=
  Q.asFloor_qp

example (Q : FloorDecision) {u L : ℝ} (h : IsGLB (Q.A.speedTerms Q.B) L) :
    u ∈ (Q.qp L).hard ↔ u ∈ Icc Q.lo Q.hi ∧ ∀ p, Q.B.Contains p → 0 ≤ Q.A.row p u :=
  Q.hard_iff h

example (Q : FloorDecision) {u L a b : ℝ} {x : ℝ → Reading}
    (h : L ∈ lowerBounds (Q.A.speedTerms Q.B))
    (g : Guard Q.B x (Icc a b)) (run : Follows Q.A u x (Icc a b))
    (hu : u ∈ (Q.qp L).hard) (hg : 0 ≤ (x a).gap)
    (hp : 0 ≤ Q.A.rate (x a) + (x a).gap) :
    ∀ t ∈ Icc a b, 0 ≤ (x t).gap ∧ 0 ≤ Q.A.rate (x t) + (x t).gap :=
  FloorDecision.safe_hold (Q := Q) h g run hu hg hp
```

[独立工程中的对照](../integration/Downstream/IntegralDemo/GapEnvelope.lean#L47)使用同一辆单位车、力区间 $[-1/2,10]$ 和相同代价。正速时验证新旧问题相等，静止时取精确下确界 $-1$。

| 模型余量中心 | 力与松弛 | 能否执行 |
| --- | --- | --- |
| 1 | 最优对 $(0,1)$ | [静止解与监测](../integration/Downstream/IntegralDemo/GapEnvelope.lean#L91)给出 $[0,1/4]$ 上两层安全。若改用保守下界 $-2$，QP 不可行。 |
| 2 | 唯一最优对 $(1/2,0)$ | [零速平衡失败](../integration/Downstream/IntegralDemo/GapEnvelope.lean#L118)，没有正时长经典保持解。 |

在仓库根目录运行 `lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.GapEnvelope IntegralDemo.GapNoise IntegralDemo.UnknownACC` 可同时验证两个新客户端和原 600 段回归。单独创建工程时，请使用 [`v0.7.0`](#chapter7-snapshot) 及[同一标签的下游示例](#downstream-examples)。

<a id="gap-jump"></a>

## 第 7.3 节 · 检查切换后的第一层与重启条件

[证明与假设](Chapter7Coverage.md#gap-jump) · [反例 166](Assumptions.md#flip-166) · [独立下游](../integration/Downstream/IntegralDemo/GapNoise.lean) · [P2-10 验收](Chapter7Remediation.md#p2-10)

先确认输入记录中的 $q^-$ 和 $q^+$ 是否代表相同端点值。若记录的是同一个物理车距变化率，可沿用 `LimitedExecution`。若两侧值不同，用 `JumpExecution` 分段保存速率，物理余量 $b$ 仍共用。以下三个调用只导入主库总入口。

```lean
import ILeanSafeAutonomyCBF

open SafeAutonomyCBF.EventDriven.Gap

example {b v vp σ₀ σ₁ q₀ q₁ : ℝ} (left : q₀ = σ₀ + vp - v)
    (right : q₁ = σ₁ + vp - v) :
    0 ≤ q₁ + b ↔ -(q₀ + b) ≤ σ₁ - σ₀ :=
  layer_jump_iff (physical_rate_jump left right)

example {b q R : ℝ} (hR : 0 ≤ R) (reserve : R ≤ q + b) :
    ∀ δ : ℝ, |δ| ≤ R → 0 ≤ (q + δ) + b :=
  (all_jumps_iff hR b q).mpr reserve

example {σ v dσ dv : ℝ → ℝ} {T : Set ℝ} {Lσ Lv : ℝ}
    (reg : RegularRate σ v dσ dv T Lσ Lv) (vp : ℝ) :
    ContinuousOn (pathRate σ v vp) T :=
  reg.continuous vp
```

| 已有数据 | 下一步 |
| --- | --- |
| 连续扰动、车速与段内导数界 | [`RegularRate.change`](TheoremIndex.md#evt-364) 约束物理速率变化。再由 [`Follows.guard`](../ILeanSafeAutonomyCBF/EventDriven/GapRegular.lean#L120) 把实际保持方程、误差加速度变化及五个通道的预算转成采样证书。 |
| 可在换力前读取右侧扰动 | [`resample_eq`](TheoremIndex.md#evt-378) 使用旧力更新右侧模型。求解新闭窗问题后，[`resampled_restart`](TheoremIndex.md#evt-381) 检验两项误差导数是否严格入盒。另须核实模型、盒和所选输入与实际执行一致。 |
| 已有每次切换的左右值 | [`recursive_iff`](TheoremIndex.md#evt-383) 可用实际跳量逐点判定是否满足联合结论。该判据以保持、求解与制动预算为前提。 |
| 预先知道向下跳变的界 | [`of_jump_bound`](TheoremIndex.md#evt-384) 用指数下界认证段首预算。若预算不足，仍可在切换时检验精确阈值。 |

**可运行的双路线示例。** [`GapNoise`](../integration/Downstream/IntegralDemo/GapNoise.lean) 在第一个 50 毫秒后切换一次。质量、自车速度和输入增益为 1，前车速度为 2，阻力恒为 3。下表为项目自选的确定性数据。参考力随工况主动改变，最优力的改变也取决于这个选择。

| 量 | 左侧 | 右侧 |
| --- | ---: | ---: |
| 加速度扰动 | 0 | 0.1 |
| 车距速率扰动 | 0 | −1 |
| 车距余量 | 5.05 | 5.05 |
| 物理速率 | 1 | 0 |
| 第一层 | 6.05 | 5.05 |
| 参考力和最优力 | 3 | 2.9 |

[重采样](../integration/Downstream/IntegralDemo/GapNoise.lean#L36)先使用旧力 3 计算模型，随后按新力 2.9 计算读数。[实际动力学](../integration/Downstream/IntegralDemo/GapNoise.lean#L206)证明两侧车速均保持 1。[段首预算](../integration/Downstream/IntegralDemo/GapNoise.lean#L173)足以覆盖第一次下降 1，后续跳量为零。[600 段证书](../integration/Downstream/IntegralDemo/GapNoise.lean#L191)同时证明 30 秒内余量安全、两侧第一层非负以及末点可重新求解。另见[原共同速率的 600 段回归](../integration/Downstream/IntegralDemo/GapNoise.lean#L224)和[连续路线的监测构造](../integration/Downstream/IntegralDemo/GapNoise.lean#L236)。

```powershell
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.GapNoise IntegralDemo.UnknownACC
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.GapNoise IntegralDemo.UnknownACC
```

<a id="gap-margin"></a>

### ACC 闭裕量与 600 段独立下游验证

导入 `ILeanSafeAutonomyCBF`，打开 `SafeAutonomyCBF.EventDriven.Gap`。建立车距决策 `Q` 后，`Q.limited old radius` 给出限制相邻力之差的闭窗口问题。

1. 使用 `Q.limited_iff` 判断非空，用 `Q.limited_unique_iff` 取得唯一最优对。若只掌握预算，可以使用 `WindowReserve.feasible`。窗口内能施加的最小力可能比原力下限大，须重新核算制动能力。
2. 用 `GapReset.Data.limited_restart` 检查新指令。累计更新时以更新后的状态和旧力重新计算基线，或用 `cumulative_bound` 从历史创新估算。
3. 给同一个力构造 `Follows` 和 `HoldBudget` 后，调用 `Decision.limited_safe_hold`。有多段数据时使用 `LimitedExecution.recursive` 和 `LimitedExecution.restarts`。见[条件与适用范围](Chapter7Coverage.md#gap-margin)。

**独立正例。** 为逐项验证，另设单位质量、前车速度 2、初速 1、初始余量 5、两侧常阻力 3。取 $\sigma_1=3/20$、$\sigma_2=0$、$\sigma_3=19/20$，五个半径均为 $1/20$，周期 $1/20$ 秒。这是项目自设的周期采样算例，与[反例 156](Assumptions.md#force-jump-156)的非线性阻力不同。没有假设这些采样时刻恰为首次触界，也没有复现原书的随机仿真。

| 复用环节 | 可复核结果 |
| --- | --- |
| [物理解与误差](../integration/Downstream/IntegralDemo/GapMarginPath.lean#L82) | 前 599 段维持力 3。最后一段令 $s$ 为段内时间，真实速度 $1+19s/40$，名义速度 $1+s/2$，车距误差 $s^2/80$。 |
| [修正求解](../integration/Downstream/IntegralDemo/GapMarginDecision.lean#L104) | 最后一段把参考力从 3 改为 4，原最优对 $(4,0)$ 被半径 $1/2$ 的窗口排除。修正最优对为 $(7/2,0)$。 |
| [五个增长界](../integration/Downstream/IntegralDemo/GapMargin.lean#L42) | 最后一段速度、车距、误差及两阶误差导数的界依次为 $1/2,1,1/1600,1/40,0$。实际二阶误差为 $1/40$。 |
| [有限步执行](../integration/Downstream/IntegralDemo/GapMargin.lean#L111) | 对任意有限个匀速段接一次非零换力，给出修正预算、求解与保持证明。旧力取上一段实际输入。 |
| [600 段结论](../integration/Downstream/IntegralDemo/GapMargin.lean#L169) | 共 601 个决策点可行且各有唯一最优对。前 600 个保持段均取优，段首两阶监测严格合格，$[0,30]$ 内两层物理安全量非负。 |
| [终点更新](../integration/Downstream/IntegralDemo/GapMarginPath.lean#L138) | 累计创新为 $(1/800,1/40)$，新偏移为 $(-1/40,1/800)$。仅在终点把窗口半径改为 $19/20$。[终点最优对](../integration/Downstream/IntegralDemo/GapMargin.lean#L147)存在，且[任意终点可行对](../integration/Downstream/IntegralDemo/GapMarginDecision.lean#L114)都满足两阶严格重启。未执行第 601 段。 |

从仓库根目录复验。

```sh
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.GapMargin
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.GapMarginPath
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.GapMarginDecision
lake -d integration/Downstream --keep-toolchain --no-cache env leanchecker --verbose IntegralDemo.GapMargin
```

<a id="downstream-examples"></a>

### 2. 用独立 Lake 项目验证公共接口

**通过正式标签复现。** 只调用主库定理时，完成[上面的依赖配置](#public-dependency)即可。`Tank` 和 `IntegralDemo` 是独立下游工程的两个构建目标。要复验这些示例，请从 [`v0.7.0` 的下游目录](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/tree/v0.7.0/integration/Downstream)复制 [`Tank.lean`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/blob/v0.7.0/integration/Downstream/Tank.lean) 和整个 [`IntegralDemo/`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/tree/v0.7.0/integration/Downstream/IntegralDemo) 到下游项目根目录，保持相对目录结构。

请保留下游项目已有的 `lakefile.toml` 和 `lake-manifest.json`。仓库示例的 `lakefile.toml` 使用相对路径引用本地主库，直接复制该配置会改变依赖来源。

在下游的 `lakefile.toml` 中保留 `v0.7.0` 的 `[[require]]` 配置，追加这两个构建目标。

```toml
[[lean_lib]]
name = "Tank"

[[lean_lib]]
name = "IntegralDemo"
globs = ["IntegralDemo.+"]
```

在**下游项目根目录**运行以下命令，构建并重放两个目标。[`v0.7.0`](#chapter7-snapshot) 共 92 个下游模块，含 `Tank` 和 91 个 `IntegralDemo` 模块。[发布验证](Release.md#v0-7-0)使用同一标签的主库和示例，全部 92 个模块均通过编译与内核重放。

```powershell
lake build Tank IntegralDemo
lake env leanchecker --verbose Tank
lake env leanchecker --verbose IntegralDemo
```

**按版本选择示例。** [`v0.3.0` 的下游目录](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/tree/v0.3.0/integration/Downstream)包含 `Tank` 和 `IntegralDemo` 中的 `Model`、`Held`、`Margins`、`ChannelFamily`，合计 5 个模块。复现该版时，请同时固定 `rev = "v0.3.0"` 并使用该标签的示例。[`v0.4.0` 的下游目录](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/tree/v0.4.0/integration/Downstream)扩展了 `Held`，另增 11 个模块，合计 16 个。[`v0.5.0` 的下游目录](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/tree/v0.5.0/integration/Downstream)在此基础上新增 20 个模块，包含 [`IntegralDemo.ParameterSearch`](../integration/Downstream/IntegralDemo/ParameterSearch.lean)、[`IntegralDemo.CertifiedRegion`](../integration/Downstream/IntegralDemo/CertifiedRegion.lean)、[`IntegralDemo.AugmentedQP`](../integration/Downstream/IntegralDemo/AugmentedQP.lean)、[`IntegralDemo.Horizon`](../integration/Downstream/IntegralDemo/Horizon.lean) 和 [`IntegralDemo.ScoreEvidence`](../integration/Downstream/IntegralDemo/ScoreEvidence.lean) 等示例，合计 36 个下游模块。[`v0.6.0`](#chapter6-snapshot) 再新增 24 个，共 60 个模块，含 `Tank` 和 59 个 `IntegralDemo` 模块。`v0.7.0` 新增 32 个模块。

- [`IntegralDemo.Penalty`](../integration/Downstream/IntegralDemo/Penalty.lean) 调用定理 4.1、推论 4.1 及单行裕度判据，[`IntegralDemo.Feasibility`](#first-order-demo) 验证一阶共同输入、沿解保持、[经典导数](#classical-candidate)及[整段解构造](#realized-input)，[`IntegralDemo.HighOrder`](#high-order-demo) 验证二阶系统上的定理 4.4–4.5 及输出安全，[`IntegralDemo.Comparison`](#acc-example44-demo) 在同一系统上验证带缩放的保守下界和两种输入，[`IntegralDemo.RelaxedInterval`](#acc-case) 验证正松弛下的唯一最优决策。
- [`IntegralDemo.Direct`](#direct-residual) 检验直接残差引起的收缩和冲突，[`IntegralDemo.Restricted`](#acc-certificate) 判定速度域上能否取得证书。
- [`IntegralDemo.TrackingError`](#optimal-target) 检验有限前缀下界和容差所需时间。[`IntegralDemo.StoppingMargin`](#stopping-hold) 检验加速度界、保持时长和重新选力。
- [`IntegralDemo.CostComparison`](#acc-cost) 检验积分代价和状态移项。[`IntegralDemo.FiniteHorizon`](#finite-horizon) 检验截短的末段、后继量词和带时钟的状态。

**在仓库内联调。** [仓库自带的独立工程](../integration/Downstream/lakefile.toml)默认构建同样的两个目标，通过 `path = "../.."` 使用本地主库，并复用本仓库已下载的依赖。在**本仓库根目录**按 [README 的下游验证说明](../README.md#独立下游验证)运行即可。这种方式只验证本地源码。

[Tank.lean](../integration/Downstream/Tank.lean) 只导入主库总入口。水箱模型为 $\dot x=-1+u$，允许输入为 $u\in[0,1]$。取 $b(x)=x$、$\alpha(s)=s$ 和恒定输入 $u=1$，安全约束化为 $-1+1+x=x\ge 0$。

1. `Tank.full_inflow` 和 `Tank.barrier` 验证实际输入及 CBF 条件。`Tank.invariant` 调用 [CBF-001](TheoremIndex.md#cbf-001)，证明每条从非负水位出发的全局闭环解都保持非负。
2. `Tank.complete` 用常值解 $x(t)=x(0)$ 证明前向完备性。`Tank.exists_nonnegative_solution` 再将两项结果合并，得到每个非负初值都存在全局非负解。该证明只考虑下界，未建模水箱容量或流量扰动。

<a id="tank-sampled"></a>

### 3. 用同一水箱验证第 2.5 节的采样控制

按[下游示例配置](#downstream-examples)构建 `Tank` 后，即可检查本节结论。若需复现第 2 章发布时的结果，可固定 `v0.2.0` 并单独使用[该版本的 Tank.lean](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/blob/v0.2.0/integration/Downstream/Tank.lean)，运行 `lake env lean -DwarningAsError=true Tank.lean`。首发版 `v0.1.0` 尚未包含所需的逐点优化和采样接口。

[`Tank.Sampled` 的采样示例](../integration/Downstream/Tank.lean#L70) 仍只导入 `ILeanSafeAutonomyCBF`。设初始水位和目标均为 $1$，每隔一个时间单位重算一次式 (2.21)。取 $V(x)=(x-1)^2$、$\varepsilon=p=1$，逐点最小化 $u^2+\delta^2$。`OCP` 结构提供模型数据，这里只求解采样状态上的逐点问题。

$$
0\le u\le1,\quad -1+u+x\ge0,\quad
2(x-1)(-1+u)+(x-1)^2\le\delta.
$$

[二次规划判据](../integration/Downstream/Tank.lean#L93)调用 [QP-007](TheoremIndex.md#qp-007)。紧输入盒和已有的水箱 CBF 证书通过 [QP-008](TheoremIndex.md#qp-008) 给出可行性，正罚权和平方代价再由 [QP-010](TheoremIndex.md#qp-010) 给出[每个非负水位上的唯一最优决策](../integration/Downstream/Tank.lean#L96)。

| 采样时刻 | 水位 | 唯一最优决策 $(u,\delta)$ | 本段水位 |
| --- | ---: | ---: | --- |
| $t=0$ | $1$ | [$(0,0)$](../integration/Downstream/Tank.lean#L111) | $1-t$ |
| 整数 $t=n\ge1$ | $0$ | [$(1,1)$](../integration/Downstream/Tank.lean#L127) | $0$ |

初始状态允许两个决策量都取零，目标函数达到下界零。在零水位，CBF 行要求 $u\ge1$，输入上界迫使 $u=1$，松弛 CLF 行于是要求 $\delta\ge1$。[逐次最优性](../integration/Downstream/Tank.lean#L157)给出了每段输入的合法性，配合分段解和端点一致性构造[零阶保持执行](../integration/Downstream/Tank.lean#L163)。

- [`first_update`](../integration/Downstream/Tank.lean#L222) 验证 $t=1$ 时水位恰为零，输入从 $0$ 切到 $1$。[`actual_dynamics`](../integration/Downstream/Tank.lean#L181) 调用 [SD-018](TheoremIndex.md#sd-018) 验证半开区间上的实际方程。[`hold_optimal`](../integration/Downstream/Tank.lean#L208) 将保持输入和该次松弛与**最近一次采样状态**上的唯一最优解对应起来。
- 在 $0<t<1$ 期间，实际 CBF 行的值为 $-1+0+(1-t)=-t<0$。[这一结论](../integration/Downstream/Tank.lean#L199)说明不能套用要求整段 CBF 行非负的 [SD-019](TheoremIndex.md#sd-019)。首段有 $1-t\ge0$，其后水位恒为零。[`safe`](../integration/Downstream/Tank.lean#L187) 使用周期时钟的时间覆盖和 [SD-015](TheoremIndex.md#sd-015)，由每段的显式解证明拼接水位全程非负。

这组结果限于上述初值、模型和采样周期。水位最终停在 $0$，没有返回目标 $1$。证明没有假设保持输入在每个中间状态都最优，也未给出一般的采样周期界。

<a id="integral-demo"></a>

### 4. 用独立项目调用三条第 3 章定理

[P2-09](Chapter3Remediation.md#p2-09-evidence) 验证的三条定理已随 `v0.3.0` 发布。按[下游示例配置](#downstream-examples)构建 `IntegralDemo` 后，可在同一工程中检查以下调用。示例从 `ILeanSafeAutonomyCBF` 总入口取得控制理论接口，按需导入 Mathlib，无需上游的 `Examples` 或 `Tests`。

[`IntegralDemo.Model`](../integration/Downstream/IntegralDemo/Model.lean) 定义 $\dot x=u$，其中 $0\le u\le1$。取 $u=z$、$\dot z=\nu$，把直达决策固定为零。令 $b=x$，两级增益都取恒等映射。主交集要求 $x\ge0$ 且 $z+x\ge0$，辅助初值另需 $z\in[0,1]$。这与[库内双通道模型](Assumptions.md#integral-witnesses)的动力学不同。

| 目标 | 直接调用及可检查的结果 |
| --- | --- |
| [IHOCBF-008](TheoremIndex.md#ihocbf-008) | [`maximum`](../integration/Downstream/IntegralDemo/Model.lean#L228) 在 $\{0\}\times[-z,1-z]$ 上取到 $(0,1-z)$，同时证明其满足全部输入条件且主行值为 $1+z+x$。 |
| [IHOCBF-014](TheoremIndex.md#ihocbf-014) | [`invariant`](../integration/Downstream/IntegralDemo/Model.lean#L267) 对每个固定 $r\in[0,1]$，逐解取 $z=r,\nu=0$。利用 $\dot x=r\ge0$ 核对沿解主行，再由提升定理得到 $x\ge0$ 的前向不变性与控制合法性。[`trajectory`](../integration/Downstream/IntegralDemo/Model.lean#L258) 另给出任意初值的解 $x(t)=x_0+(t-a)r$。 |
| [HSD-008](TheoremIndex.md#hsd-008) | [`Held.equations`](../integration/Downstream/IntegralDemo/Held.lean#L72) 证明半开段上的两条微分方程。首段 $\nu=1/2$，$z=t/2$、$x=t^2/4$。$t=1$ 起 $\nu=0$，$z=1/2$、$x=t/2-1/4$。每段的[输入合法性和联合约束](../integration/Downstream/IntegralDemo/Held.lean#L57)另证。 |

将以下片段保存为下游项目根目录中的 `CheckIntegral.lean`，再运行 `lake env lean -DwarningAsError=true CheckIntegral.lean`。三个例子分别读取最大值、安全性和切换后的辅助导数。

```lean
import IntegralDemo.Held

open Set SafeAutonomyCBF IntegralDemo

example {t x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z + x) :
    W.system.hocbfValue (integralOutput id) gains 2 (t, x, z) (0, 1 - z) = 1 + z + x :=
  (IntegralDemo.maximum (a := t) le_rfl hx hz).2.2

example (a : ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    IsForwardInvariantFrom (plant.closedLoop (IntegralDemo.control r)) (safeSet id) a :=
  (IntegralDemo.invariant a hr).1

example : HasDerivWithinAt Held.input 0 (Ico 1 2) 1 :=
  Held.switch.2.2.2
```

[切换时刻](../integration/Downstream/IntegralDemo/Held.lean#L92)的增广状态为 $(1/4,1/2)$。新指令将 $\dot z$ 改为零，物理输入 $z$ 保持连续。库内另一算例还含直达通道，因而[切换时的物理输入](../Tests/HeldEquations.lean#L75)可以发生跳变。

<a id="vision"></a>

## 七、长期定位与发展方向

**以 Lean 4 和 Mathlib 为数学基础，持续建设一个独立、可扩展、经过机器验证的安全控制理论库。** 项目首先沿 Xiao、Cassandras、Belta 所著《Safe Autonomy with Control Barrier Functions》的理论脉络推进。完成原书形式化后，其他文献中的结论、原创定理和有复用价值的反例仍可继续纳入。

1. **巩固共同基础。** 统一轨迹、Lie 导数、比较引理、前向不变性与指数稳定性的接口，使不同研究可以共享证明。
2. **发展专门理论。** 按[数学依赖关系](Architecture.md#layers)推进 CBF–CLF–QP、HOCBF、可行性保证、AdaCBF 和事件触发控制，分别记录连续时间、采样执行和不确定模型的适用条件。
3. **支持独立研究与长期复现。** 让无人机、机器人和多智能体项目分别维护各自的模型与实验，共享已验证的公共定理。后续通过稳定版本、变更记录和持续集成，支持不同论文长期复核所用的证明。

衡量理论库价值的一项直接标准是，研究者更换系统、控制器或研究问题后，能够明确指出哪些证明可以原样复用，哪些新条件仍需自己验证。

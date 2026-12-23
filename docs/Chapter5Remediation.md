# 第 5 章只读审查整改台账

[初审报告](第5章_机器学习与可行性理论库只读审查报告_7fd4b10.pdf) · [第 5 章逐式核查](Chapter5Coverage.md) · [原书清单](BookMap.md#step-9a) · [P1-01 验收](#p1-01) · [P1-02 验收](#p1-02) · [P1-03 验收](#p1-03) · [P1-04 验收](#p1-04) · [P1 联合验收](#joint-p1) · [P2-01 验收](#p2-01) · [P2-02 验收](#p2-02) · [P2-03 验收](#p2-03) · [前三项 P2 联合验收](#joint-p2-01-03)

**进度 7/17。** 初审基线为 `7fd4b10`，报告随 [PR #44](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/44) 合并至 [6fa3d86](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/6fa3d86f4652a66379472cb326b371ef4b4c758f)。该提交只新增 PDF。[分支推送](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/51097314943)、[合并请求](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/51097428414)和[主分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/51101047843)的 `build`、`release-check-tests` 均通过。下列 P1 各节保留各自完成时的验收记录。四项合并后的统计见[P1 联合验收](#joint-p1)。P2 以 [e739762](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/e7397622b4c5c5c3e8741757ced20edd630e1629) 为整改基线。

| 等级 | 完成 / 总数 | 范围 |
| --- | --- | --- |
| P0 | 0 / 0 | 初审未发现阻断性问题。 |
| P1 | 4 / 4 | [P1-01 选解与记录](#p1-01)、[P1-02 规则性与窗口](#p1-02)、[P1-03 停止指标](#p1-03)、[P1-04 采样执行](#p1-04)均已完成。 |
| P2 | 3 / 10 | [P2-01 首次激活评分](#p2-01)、[P2-02 算法 1](#p2-02)、[P2-03 逐层正则性](#p2-03)已完成。P2-04 至 P2-10 待处理，详见报告第 4–5、13–22 页。 |
| P3 | 0 / 3 | P3-01 至 P3-03 待处理，详见报告第 27–28 页。 |

<a id="p1-01"></a>

## P1-01 · 同一初态的不同最优回放

**审查结论。** 报告第 9 页的候选反例成立，已独立登记为[反例 102](Assumptions.md#choice-102)。`QPLabel.not_positive` 的互斥结论仍限于同一条试验。不同合法回放可在相同起点取到相反符号，或在相同符号下消耗不同调用次数。该问题涉及 §5.2.3–5.2.4 的标签含义，不改变原有可行集、代价或既有声明。

| 验收对象 | Lean 证据与结果 |
| --- | --- |
| 最优集合与状态 | [最优区间](../Tests/Counterexamples/ReplayAmbiguity.lean#L103)完整刻画 $w=1, 3/4≤a≤1, δ=0$。[实际闭段解](../Tests/Counterexamples/ReplayAmbiguity.lean#L135)在两个端点给出 $15/16$ 和 $1$。 |
| 正负记录 | [深度 2](../Tests/Counterexamples/ReplayAmbiguity.lean#L174)同一初态有正有负，[同批两个编号](../Tests/Counterexamples/ReplayAmbiguity.lean#L205)可以同时有效。[深度 3](../Tests/Counterexamples/ReplayAmbiguity.lean#L233)两次和三次调用均可报负。 |
| 共用选择器 | [固定首控区间](../Tests/ReplayChoice.lean#L32)内恰在 $a=1$ 判正。各自存在的选择器[不能合为同一规则](../Tests/ReplayChoice.lean#L61)。[无效选择器](../Tests/ReplayChoice.lean#L174)不给出判定。 |
| 唯一性 | [共同闭段一致](TheoremIndex.md#learn-120)推出[记录值唯一](TheoremIndex.md#learn-121)。在 $x=1$、零罚权下，[松弛量可以不同](../Tests/ReplayChoice.lean#L95)，仍强制物理输入为 $(1,1)$，[第二次调用必为负](../Tests/ReplayChoice.lean#L136)。 |
| 存在性与逻辑边界 | [按步拼接](TheoremIndex.md#learn-126)得到正深度判定存在。分别验证[常输入解缺失](../Tests/ReplayMissing.lean#L61)与[没有最优解](../Tests/ReplayMissing.lean#L178)。两者深度 1 均为正，更长窗口均无记录。 |
| 独立下游 | [原始和增广问题](../integration/Downstream/IntegralDemo/ReplayChoice.lean#L46)使用积分器，证明深度 60 的有效记录存在且唯一，结果为 $(+1,60)$。 |

**复用条件。** 可直接构造一条实际记录。使用 `CanAdvance.exists_label` 时，一组充分条件是在每条符合规则的可达前缀上，若非末次决策可行，就给出一个合规最优决策和对应的整段解。需要跨记录唯一性时，只需在规则允许且实际可达的非末次判定处核对物理输入唯一。完整决策唯一、强凸性和全局解存在都没有作为统一的必要条件。详见[逐项证明与 14 条公开结果](Chapter5Coverage.md#replay-choice)及[调用方法](LibraryUsage.md#replay-choice)。

**本地验证。** 主库新增 `Learning.ReplayChoice`，测试新增三个模块，独立下游新增一个模块。公开编号 LEARN-117–130 追加至索引与历史表。主库含总入口 131 个模块、示例 73 个、测试 202 个，共 406 个模块，公理审计覆盖 9,263 个声明。709 条公开结果通过索引、可见性及历史检查。内核按模块名重放主项目 406 个模块和独立下游 21 个模块。路线、文档证据与架构检查及既有故障回归通过。报告检查点的远端 CI 不覆盖本地整改。

<a id="p1-02"></a>

## P1-02 · 规则障碍的单步判定能否代表完整窗口

**审查结论。** 报告第 10 页的推导成立，已独立登记为[反例 103](Assumptions.md#depth-103)。规则性只比较同一深度下的不同起点。若完整判定恒假，首步可能仍然全真。项目保留定义 5.1 和 §5.2.3 对应的原接口，另用 [OneStepReliable](../ILeanSafeAutonomyCBF/Learning/RegularDepth.lean#L26) 表示同一起点上两个深度的正路径存在性相同。

| 验收项 | 核验结果 |
| --- | --- |
| 1. 原书与前提 | [逐式核查](Chapter5Coverage.md#regular-depth)说明物理可行域、固定参数、同一孤立障碍及完整查询数。完整窗口按判定次数计，最后一次只查可行性。 |
| 2. 采样与可靠性 | [采样许可](TheoremIndex.md#learn-131)等价于规则性。可靠性独立定义，允许在无规则性假设时单独验证。 |
| 3. 完整到单步 | [前缀](TheoremIndex.md#learn-132)排除正深度下的假阴性。故只需[排除假阳性](TheoremIndex.md#learn-133)。 |
| 4. 反例 103 | 固定反例 89 的控制器，限制到 $[1,5/4]$。全部起点物理可行，首步全正。任意最优保持后[第二次最大余量](../Tests/Counterexamples/RegularDepth.lean#L43)不超过 $-1/16$。有[实际负记录](../Tests/Counterexamples/RegularDepth.lean#L62)，[所有点均被误收](../Tests/Counterexamples/RegularDepth.lean#L85)。 |
| 5. 正见证 | 规则域上[一个完整正见证](TheoremIndex.md#learn-134)即可推广到全域。在非规则原域中，[这一推断失败](../Tests/RegularDepth.lean#L78)。 |
| 6. 充要条件 | [单步可靠](TheoremIndex.md#learn-135)等价于存在完整正见证或首步全域失败。另有[失效条件](TheoremIndex.md#learn-136)、[通过点检验](TheoremIndex.md#learn-137)与沿用 P1-01 前提的[负记录判据](TheoremIndex.md#learn-138)。 |
| 7. 边界与复用 | [全正](../Tests/RegularDepth.lean#L29)、[全负](../Tests/RegularDepth.lean#L45)、[精确误收带](../Tests/RegularDepth.lean#L73)、[空域和零深度](../Tests/RegularDepth.lean#L87)、[深度一](../Tests/RegularDepth.lean#L94)均已核验。独立下游覆盖 60 次判定的[成功](../integration/Downstream/IntegralDemo/RegularDepth.lean#L61)及[首步失败](../integration/Downstream/IntegralDemo/RegularDepth.lean#L104)两支。 |
| 8. 入库与验收 | 沿用 `6fa3d86` 整改基线，保留 P1-01 的模块、测试、下游与公开声明。新增 `Learning.RegularDepth`、两个测试模块与一个独立下游模块。索引及历史表按 LEARN-131–138 追加。 |

**适用范围。** 物理 OCP 的可行性仍由调用者另证。等价关系针对存在一条正回放，不允许从单条负记录直接推断不存在正路径。实际使用方法见[单步判定](LibraryUsage.md#regular-depth)。

**本地联合验证。** `lake build`、`lake test` 和独立下游构建通过。主库含总入口 132 个模块、示例 73 个、测试 204 个，共 409 个模块，公理审计覆盖 9,307 个声明。717 条公开定理与引理的索引、总入口可见性及历史检查均通过。内核按模块名逐项核对主项目 409 个模块与下游 22 个模块，合计 431 个，无漏项或重复。文档证据、依赖架构、路线一致性和 6 项故障回归均通过。与本轮开始时的文件摘要比对，P1-01 的 5 个 Lean 文件逐字节一致。总入口经新模块继续公开导出 `Learning.ReplayChoice`。本轮未提交或推送，项目版本保持 `0.4.0`。

<a id="p1-03"></a>

## P1-03 · 反馈训练停止指标与保留样本失败率

**审查结论。** 报告第 11 页的候选反例成立，已独立登记为[反例 104](Assumptions.md#rate-104)。当多步回放在末次才遇到不可行的 QP 时，按调用次数计算的不可行率可以很低，即使全部保留样本都失败。原有 `Batch.HasRate`、`Batch.Stops` 和 `Protocol.Run` 未改变。新模块 [Learning.StoppingRate](../ILeanSafeAutonomyCBF/Learning/StoppingRate.lean) 给出样本指标、阈值换算和模型存在条件。

| 验收项 | 核验结果 |
| --- | --- |
| 1. 原书口径 | 核对图 5.5、印刷 69–70 / PDF 85–86。按调用计算 $r=F/Q$，包含首次无解的调用，严格小于阈值才停止。 |
| 2. 批次统计 | [报告](TheoremIndex.md#learn-152)记录抽样数、退样数、保留数 $N$、失败数 $F$、调用数 $Q$、深度 $H$、$r$ 和 $f=F/N$。核验[四抽两退](../Tests/StoppingRate.lean#L23)与[空批次](../Tests/StoppingRate.lean#L77)。 |
| 3. 调用界 | [真实回放](TheoremIndex.md#learn-139)导出逐行条件。[总次数](TheoremIndex.md#learn-140)介于 $HN-(H-1)F$ 与 $HN$，两端分别对应每次失败都发生在首个或末个判定。 |
| 4. 比例换算 | 已证[两个比例相等的充要条件](TheoremIndex.md#learn-144)和[两侧界](TheoremIndex.md#learn-145)。额外验证[上界截断到 1 后的取等情形](TheoremIndex.md#learn-148)。 |
| 5. 真实反例 | [原起点](../Tests/Counterexamples/RobotStopping.lean#L58)第 61 次失败。沿首个零输入段前移到 $x=4.05$，严格证明[第 60 次失败](../Tests/Counterexamples/RobotStopping.lean#L186)及[通过截止点](../Tests/Counterexamples/RobotStopping.lean#L189)。 |
| 6. 首轮与模型 | 显式构造[双障碍联合协议](../Tests/Counterexamples/StoppingRate.lean#L28)，两种深度均首轮停止且没有训练模型。另证[当前模型存在恰好要求已替换至少一次](TheoremIndex.md#learn-153)。 |
| 7. 停止保证与复用 | [固定阈值](TheoremIndex.md#learn-149)给出充分条件，[按当批计数换算](TheoremIndex.md#learn-150)给出充要条件。[一次替换](../Tests/StoppingRate.lean#L125)同时验证模型与样本目标。下游核验[混合批次](../integration/Downstream/IntegralDemo/StoppingRate.lean#L118)和[增广成功批次](../integration/Downstream/IntegralDemo/StoppingRate.lean#L131)。 |
| 8. 入库 | 沿用 `6fa3d86`，保留 P1-01、P1-02 本地成果。新增 1 个主库模块、3 个测试模块、1 个下游模块，公开结果按 LEARN-139–154 登记。 |

**适用边界。** 所有比例均为当批保留样本或实际调用的经验比率。没有证明抽样无偏、未知总体的风险上界、训练最终必停或部署后的闭环安全。详见[数学推导](Chapter5Coverage.md#stopping-rate)和[调用方法](LibraryUsage.md#stopping-rate)。

**内核复验。** 首次整组重放在机器人时间平移证明上耗时异常。保持原命题，先把目标函数写为与时刻无关的形式，再由[可行集和代价相同推出最优性保持](../Tests/Counterexamples/RobotStopping.lean#L77)。修订后重新编译两个反例模块，完整重跑 `lake test` 和 `leanchecker --verbose Tests`，全部通过。

**本地联合验证。** 主库含总入口 133 个模块、示例 73 个、测试 207 个，共 413 个模块。公理审计覆盖 9,478 个声明。733 条公开定理与引理的索引、总入口可见性及历史检查通过。独立下游 23 个模块构建通过。按模块名核对内核重放结果，主项目和下游合计 436 个模块均已覆盖，无重复。文档证据、架构依赖、路线一致性与 6 项故障回归通过。P1-01 和 P1-02 的 9 个 Lean 文件逐字节保持原样，原有历史表内容完整保留。项目版本仍为 `0.4.0`，本轮未提交或推送。

<a id="p1-04"></a>

## P1-04 · 增广最优输入的保持与后继可行性

**审查结论。** 报告第 12 页的候选反例成立，已独立登记为[反例 105](Assumptions.md#hold-105)。保持同一个输入时，起点的行约束、保持段安全与段末重新求解具有不同的判据。保留式 (5.22) 的增广问题及既有静态结论，增加[有限步条件与证明](Chapter5Coverage.md#augmented-hold)。

| 验收项 | Lean 证据与结果 |
| --- | --- |
| 1. 既有前提 | [单步结论](TheoremIndex.md#learn-081)要求沿实际解通过所有学习行。当前采样点通过约束无法代替这个假设。 |
| 2. 起始最优解 | [目标差界](../Tests/Counterexamples/AugmentedHold.lean#L195)与[初态筛选](../Tests/Counterexamples/AugmentedHold.lean#L246)给出 $x_0=0.04$ 时唯一决策 $(-1,1)$，核心内另有[静态共同输入](../Tests/Counterexamples/AugmentedHold.lean#L366)。 |
| 3. 反例与边界 | [所有最优回放](../Tests/Counterexamples/AugmentedHold.lean#L260)在首段沿 $x=0.04-t$ 运动。整段安全阈值为 0.04 秒，后继可行阈值为 0.08 秒。[0.1 秒终点](../Tests/Counterexamples/AugmentedHold.lean#L340)两类行最大残差同为 $-0.5$。 |
| 4. 可检验裕量 | 分别估计物理行与学习行的下降。每行可用[时间、状态灵敏度和位移界](TheoremIndex.md#learn-155)计算起点储备，允许恰好取等。 |
| 5. 单段与给定窗口 | [直接调用单步定理](../Tests/AugmentedHold.lean#L149)，证明核心保持和后继可行。对给定窗口，[逐段归纳](TheoremIndex.md#learn-159)同时给出物理安全、核心隶属、可行性和最优值可达。 |
| 6. 有限多步构造 | [任意最优前缀](TheoremIndex.md#learn-160)均可在末端取优。用 P1-01 的进展条件[拼接实际解](TheoremIndex.md#learn-163)，$N$ 段对应 $N+1$ 次查询，终点无额外保持要求。 |
| 7. 正例与保守性 | [两段运动](../Tests/AugmentedHold.lean#L42)从 0.08 经过 0.06 到达 0.04。第二段恰好耗尽裕量，额外[第三段](../Tests/AugmentedHold.lean#L199)两行失效仍保持物理安全。[独立下游](../integration/Downstream/IntegralDemo/AugmentedHold.lean#L95)核验 60 段及全部 61 个采样点。 |
| 8. 联合验收 | 追加 LEARN-155–163 和反例 105。同步[调用文档](LibraryUsage.md#augmented-hold)、[架构](Architecture.md#augmented-hold)、路线、入库规则、定理索引及声明历史。 |

**适用范围。** 已有窗口可以单独验算。要由局部条件构造执行，需在指定域内覆盖每种增广最优选择，并单独保证最优值可达。没有把安全性作为递归可行性的同义条件，也未将有限时域结果延伸到无限时域。

<a id="joint-p1"></a>

## 第 5 章四项 P1 联合验收

整改基线 `6fa3d86`，稳定版 `v0.4.0`。与 `6fa3d86` 相比，新增 4 个主库模块、10 个测试模块和 4 个独立下游模块。测试模块从 199 个增至 209 个，其中 5 个位于 `Tests/Counterexamples/`。合计追加 47 条公开结果，原有声明和证明保留。四项整改分别约束同一条执行的不同环节。

| 问题 | 公开结果 | 反例 | 联合核对 |
| --- | --- | --- | --- |
| [P1-01](#p1-01) | LEARN-117–130 | [102](Assumptions.md#choice-102) | 记录存在与唯一性分开。P1-04 复用实际解的拼接条件，不预设最优解唯一。 |
| [P1-02](#p1-02) | LEARN-131–138 | [103](Assumptions.md#depth-103) | 规则性与跨深度可靠性分开。反例 105 也检查深度 1 判正、深度 2 判负的实际回放。 |
| [P1-03](#p1-03) | LEARN-139–154 | [104](Assumptions.md#rate-104) | 求解调用数与保留样本数分开。达到停止阈值仍需单独检查部署条件。 |
| [P1-04](#p1-04) | LEARN-155–163 | [105](Assumptions.md#hold-105) | 时间段与查询次数分开。分别检验已知窗口、任意最优窗口及实际窗口存在性。 |

**本地验收结果。** 从整改基线到本次联合验收，主库含总入口共 134 个模块、示例 73 个、测试 209 个。`lake build` 和 `lake test` 均通过。公理审计覆盖 416 个模块、9,612 个声明（含自动生成的声明），742 条公开定理与引理通过索引、总入口可见性和历史检查。独立下游 24 个模块构建通过。以模块名逐项比对 `leanchecker --verbose` 记录，主项目与下游共 440 个模块，均通过 Lean 内核重放，无遗漏或重复。

**保留与范围。** 逐文件比对 P1-04 开始前的本地快照，P1-01 至 P1-03 的 14 个 Lean 文件逐字节一致，含 3 个主库模块、8 个测试模块、3 个独立下游模块。相较于前三项完成时，总入口仅追加 `Learning.AugmentedHold`，此前定理索引正文、历史表和验收记录均保留。文档证据、模块依赖图、路线一致性、6 项证据回归和 13 项发布检查脚本测试通过。项目版本仍为 `0.4.0`。

**GitHub 检查点。** 四项 P1 在 [PR #45](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/45) 统一提交，合并至 [bcfb3e9](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/bcfb3e90ba3602b72e4f0f7fdfa7ff38663dd700)。[工作分支推送](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/51156747189)、[合并请求](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/51156795611)和[主分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/51159308970)分别记录 `build` 与 `release-check-tests` 的结果。

<a id="p2-01"></a>

## P2-01 · 首次激活评分的跳跃与可微条件

**审查结论。** 报告第 13 页提出的区间加强版成立，独立登记为[反例 106](Assumptions.md#score-106)。初次取等决定的评分即使唯一，也可能在可行参数域内不连续。网格与连续观测必须分别检查。保留反例 82、既有搜索接口和原有单点结论。本次新增 LEARN-164–175。

| 验收项 | Lean 证据与结果 |
| --- | --- |
| 1. 原书与接口 | [逐式核查](Chapter5Coverage.md#score-derivative)对应式 (5.2)、(5.5)–(5.6)、(5.11)–(5.12)。固定实际试验，区分评分偏函数、真实局部实现和代理目标。 |
| 2. 三步取优 | 对 $p\in[1/2,3/4]$，[三步最优决策唯一](../Tests/Counterexamples/ActivationScore.lean#L63)，[所有最优试验](../Tests/Counterexamples/ActivationScore.lean#L84)在整个闭时域状态一致。 |
| 3. 网格首触 | [首触索引](../Tests/Counterexamples/ActivationScore.lean#L121)由 0 跳到 1，[网格评分](../Tests/Counterexamples/ActivationScore.lean#L153)由 2 跳到 1。 |
| 4. 差商与失效 | [右差商](../Tests/ActivationScore.lean#L32)为 $-1/h$ 并[趋于负无穷](../Tests/ActivationScore.lean#L43)。在左端点，即使限定在测试区间内也[不可微](../Tests/ActivationScore.lean#L69)，无法使用[真实评分的精确方向 LP](../Tests/ActivationScore.lean#L75)。 |
| 5. 连续首触 | [首次时刻](../Tests/Counterexamples/ActivationScore.lean#L203)为 $2-1/p$，[评分](../Tests/Counterexamples/ActivationScore.lean#L223)为 $1/p$。核验[两处切换](../Tests/Counterexamples/ActivationScore.lean#L242)及[末端](../Tests/Counterexamples/ActivationScore.lean#L259)。在区间内部由[横截条件](../Tests/TransverseEvent.lean#L73)推出评分导数 $-1/p^2$，左端点单独证明[右导数](../Tests/ActivationScore.lean#L100)为 $-4$。 |
| 6. 输入自由度 | [同一时刻比较](../Tests/Counterexamples/ActivationScore.lean#L299)两增益各自轨迹，评分下降时可行输入集由 $[3/4,13/16]$ 缩至单点。再证[消去 CLF 松弛后的投影](../Tests/ActivationScore.lean#L163)对区间内[任意严格递增的参数对](../Tests/ActivationScore.lean#L177)均严格缩小。 |
| 7. 补充条件 | 证明[网格首触稳定](TheoremIndex.md#learn-171)、[排除更早零点](TheoremIndex.md#learn-173)与[连续首触可微](TheoremIndex.md#learn-175)。把真实导数用于[参数流链式法则](TheoremIndex.md#learn-170)及[精确方向优化](TheoremIndex.md#learn-169)。 |
| 8. 复用与入库 | [独立下游](LibraryUsage.md#score-derivative)同时验证固定网格索引、代理目标同值异斜率和成功执行却无评分。同步定理索引、声明历史、架构、路线与入库标准。 |

**适用范围。** 条件给出充分保证，未要求所有可微评分都满足横截条件或固定首触索引。横截分支定理针对单个实参数的窗口内部事件，网格稳定性与真实评分的导数传递适用于实赋范参数空间。无评分、仅有单侧导数和使用代理目标的情形分别记录。

**本地验收。** 以 `e739762` 为基线，新增 2 个主库模块、3 个测试模块和 1 个独立下游模块。总入口追加两条公开导入。除总入口外，原有 442 个 Lean 文件与基线逐字节一致。`lake build`、`lake test` 和独立下游构建通过。主库含总入口 136 个模块、示例 73 个、测试 212 个，公理审计共覆盖 421 个模块、9,715 个声明（含自动生成的声明）。754 条公开定理与引理通过索引、可见性及追加历史检查。

`leanchecker --verbose` 按名称核对主项目 421 个模块与独立下游 25 个模块，共 446 个。补充全区间严格包含证明后，又单独重放 `Tests.ActivationScore`。文档证据、架构依赖、路线一致性和 6 项故障回归均通过。版本保持 `0.4.0`。本项在本地验收，按计划与 P2-02、P2-03 一并同步。

<a id="p2-02"></a>

## P2-02 · 算法 1 的停止与回退

**审查结论。** 报告第 14 页的分支重叠成立，独立登记为[反例 107](Assumptions.md#priority-107)。已验结果和评分不增不能决定分支优先级。新增 LEARN-176–199，在保留原 `Run` 的同时，提供逐轮有测量证据的 `StrictRun`、含两组平衡样本和已验起点的 `AlgorithmOne`，以及固定试验的回放诊断。

| 验收项 | Lean 证据与结果 |
| --- | --- |
| 1. 原书与旧接口 | 对照正文第 59 页和算法框第 60 页，列出[原文及明确补充的优先级](Chapter5Coverage.md#search-priority)。原 `ParameterSearch` 和 `Replay` 保留。 |
| 2. 独立反例 | [同一实测零割线](../Tests/Counterexamples/SearchPriority.lean#L101)既能保留 $(3,1)$ 又能改进至 $(2,0)$。两者均通过旧接口的复验，严格版本[排除更新](../Tests/SearchPriority.lean#L30)。 |
| 3. 数据与差商 | 分开核验训练及测试标签，证明[扰动来源](TheoremIndex.md#learn-187)、全缺与部分补零的判据，并用[二维扰动](../Tests/SearchPriority.lean#L81)和[区分泛函的轴族](TheoremIndex.md#learn-190)检查边界。 |
| 4. 失败诊断 | [九种结果](../Tests/ReplayDiagnosis.lean)分别有具体见证。证明诊断存在且唯一，只有合法前缀上的[必要决策无解](TheoremIndex.md#learn-181)才给出该 QP 不可行。 |
| 5. 严格分支 | [全缺跳过](TheoremIndex.md#learn-195)、[零估计先停](TheoremIndex.md#learn-194)，非零且无提案时扣一轮。检查[同分更新](../Tests/SearchPriority.lean#L108)、[变差拒绝](../Tests/SearchPriority.lean#L145)与[无评分拒绝](../Tests/SearchPriority.lean#L153)。 |
| 6. 盒回退 | [导向到 3/2 失败，回退到 2 成功](../Tests/SearchRetry.lean#L94)。[反例 83 的失败回退](../Tests/SearchRetry.lean#L124)虽有较低前缀评分，仍保留原点。 |
| 7. 证明与兼容 | 由[相同端点的投影](TheoremIndex.md#learn-193)继承复验、评分不增和全局最优值保持。在所有已验点的估计满足测量契约时证明[任意有限预算的运行存在](TheoremIndex.md#learn-198)。 |
| 8. 复用与入库 | [独立下游](LibraryUsage.md#search-priority)从正增益出发先跳过、再停止，复用原物理安全证书。已同步定理索引、声明历史、架构、路线及入库标准。 |

**适用范围。** 选择的优先级限于本项目明确化的算法。允许多重最优方向。回退从当前点重解去掉式 (5.10) 的方向 LP，不放宽 SP1 的验收。样本平衡不保证泛化，零割线不保证真实导数为零，严格运行不保证一般问题收敛到全局最优。

**本地验收。** 在 `e739762` 及 P2-01 工作树上新增 2 个主库模块、4 个测试模块和 1 个独立下游模块。总入口增加两条公开导入，其余已有 448 个 Lean 文件逐字节保留。`lake build`、`lake build Checks`、`lake test` 和独立下游构建通过。主库含总入口 138 个模块、示例 73 个、测试 216 个，公理审计共覆盖 427 个模块、9,980 个声明（含自动生成的声明）。778 条公开定理与引理通过索引、可见性及追加历史检查。

`leanchecker --verbose` 分别重放主库、示例、测试和独立下游的两个库。按模块名与源码清单核对，主项目 427 个、独立下游 26 个，共 453 个模块，未发现遗漏或重复。文档证据检查覆盖 17 份文档、10,258 个本地链接和 3,666 处 Lean 行号引用。架构依赖检查、6 项故障回归、路线一致性及 `git diff --check` 均通过。

项目版本保持 `0.4.0`。本轮仅在本地验收，P2-01 至 P2-03 全部完成后统一同步 GitHub。

<a id="p2-03"></a>

## P2-03 · 合法幂次与高阶导数

**审查结论。** 第 15 页的三阶候选成立，并加强为[反例 108](Assumptions.md#power-108)。已验证相对阶、参数、初值、最优求解及整段安全，仍缺少第二层的有限右导数。新增 LEARN-200–216，保留原 `Valid`、`Regular` 及既有安全定理。

| 验收项 | Lean 证据与结果 |
| --- | --- |
| 1. 原文和假设 | [式 (5.4)、(5.21)](Chapter5Coverage.md#power-regularity)分开核验幂次、正阶、低阶输入消失、可微性和分项展开。 |
| 2. 三阶模型 | [三阶积分器](../Tests/Counterexamples/PowerRegularity.lean#L34)取 $q_1=3/2$，证明[相对阶 3](../Tests/Counterexamples/PowerRegularity.lean#L103)及 $\psi_0,\psi_1,\psi_2$ 的初值分别为 $0,1,1$。 |
| 3. 独立反例 | [沿真实轨迹的右差商](../Tests/FractionalPower.lean#L63)趋于正无穷。真实单段最优回放不满足两种正则证书，见[反例汇总](../Tests/Counterexamples/PowerRegularity.lean#L318)。 |
| 4. 末行含义 | 在失效点，递推值为 1，展开值为 $u+1$，[允许输入 $-2$ 的判定相反](../Tests/Counterexamples/PowerRegularity.lean#L270)。补充[沿解求导](TheoremIndex.md#learn-211)和[展开式的实际判据](TheoremIndex.md#learn-216)。 |
| 5. 零阶与正阶 | [零阶裸行](../Tests/RowDerivative.lean#L42)可接纳零输入，真实一阶导数为 $-1$。三阶系统改用线性增益后[取得正则证书并通过整段安全定理](../Tests/PowerChain.lean#L167)。 |
| 6. 修正条件 | 证明非零尺度、正指数下[零点可微的充要条件](TheoremIndex.md#learn-205)，并按剩余导数阶数[归纳证明逐层光滑性](TheoremIndex.md#learn-206)，沿回放构造原 `Regular`。 |
| 7. 机器人参数 | 保留 $q_2=0.7024$。核对[速度奇点](../Tests/RobotPower.lean#L43)和[保持段界](../Tests/RobotPower.lean#L125)。该段最优且安全，实验参数仍在算法 1 的统一筛选域外。 |
| 8. 独立复用与入库 | [下游保持段与二阶运动模型](LibraryUsage.md#power-regularity)直接调用公开声明。同步反例、定理索引、声明历史、使用说明、入库标准、架构和路线。 |

**适用范围。** 对标量增益在零点的一阶可微性给出精确判据。逐层高阶条件是一组充分条件，未声称对每种非线性复合都是必要的。该项不改变安全定理的前提，也没有把单段保证外推到无限时域。

<a id="joint-p2-01-03"></a>

## 第 5 章 P2-01 至 P2-03 联合验收

稳定版 `v0.4.0`，整改基线 [e739762](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/e7397622b4c5c5c3e8741757ced20edd630e1629)。三项合计新增 7 个主库模块、12 个测试模块、3 个独立下游模块，追加 53 条公开结果及 3 个独立反例。

| 项目 | 公开结果 | 独立反例 | 三项之间的关系 |
| --- | --- | --- | --- |
| [P2-01](#p2-01) | LEARN-164–175 | [106](Assumptions.md#score-106) | 给定参数，先明确试验与观测窗口。首触评分可能跳跃，求参数导数要有局部证据。 |
| [P2-02](#p2-02) | LEARN-176–199 | [107](Assumptions.md#priority-107) | 实测割线可以为零，严格规则据此停机。真实导数或最优性均不能由停机推出。 |
| [P2-03](#p2-03) | LEARN-200–216 | [108](Assumptions.md#power-108) | 即使有最优回放，HOCBF 层沿时间的可微性仍需独立核查。这里的时间导数与 P2-01 的参数导数是两种不同对象。 |

在[同一个下游积分器上联合调用](../integration/Downstream/IntegralDemo/PowerRegularity.lean#L42)三组接口。对任意正增益，严格搜索跳过全缺轮并在下一轮停止。对返回点先提取已验记录，再从真实局部实现得到评分的参数导数，由实际保持段得到物理输出的时间导数和安全性。两条导数结论各自有独立依据。

**保留与版本。** 与 P2-03 开始前的快照相比，P2-01 和 P2-02 的 13 个 Lean 文件逐字节保留。除总入口只增加三条导入外，其余 455 个已有 Lean 文件未改。三项均沿用既有定理编号，在声明历史中追加新记录。项目版本保留为 `0.4.0`，原书清单和审查整改进度分别计数。

**联合验收。** `lake build`、`lake build Checks`、`lake test` 与独立下游构建通过。主库含总入口 141 个模块、示例 73 个、测试 221 个。公理审计共覆盖 435 个模块和 10,197 个声明（含自动生成的声明）。795 条公开定理与引理均通过索引、可见性及声明历史检查。

**内核重放与工程检查。** 主库、示例和独立下游使用 `leanchecker --verbose`。本次测试重放使用同一工具链的 `LeanChecker` 模块，按源码清单分 19 组调用 `replayFromImports`，控制本地内存占用。按名称核对主项目 435 个模块和下游 27 个模块，共 462 个，无遗漏或重复。三阶线性正例直接利用二次代价非负和零输入达到下界证明最优性，避免内核展开另一组幂次的约束。文档证据、架构依赖、路线一致性、6 项故障回归、13 项发布检查脚本测试及 `git diff --check` 均通过。

**GitHub 检查点。** 三项整改通过[同一份合并请求](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pulls?q=is%3Apr+head%3Acodex%2Fch5-p2-01)提交。工作分支和合并请求的检查结果见[本批 Actions 记录](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions?query=branch%3Acodex%2Fch5-p2-01)。主分支按实际合并提交核验。

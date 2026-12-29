# 第 5 章只读审查整改台账

[初审报告](第5章_机器学习与可行性理论库只读审查报告_7fd4b10.pdf) · [最终复审与修订](#final-review) · [v0.5.0 发布验证](Release.md#v0-5-0) · [第 5 章逐式核查](Chapter5Coverage.md) · [原书清单](BookMap.md#step-9a) · [P1-01 验收](#p1-01) · [P1-02 验收](#p1-02) · [P1-03 验收](#p1-03) · [P1-04 验收](#p1-04) · [P1 联合验收](#joint-p1) · [P2-01 验收](#p2-01) · [P2-02 验收](#p2-02) · [P2-03 验收](#p2-03) · [前三项 P2 联合验收](#joint-p2-01-03) · [P2-04 验收](#p2-04) · [P2-05 验收](#p2-05) · [P2-06 验收](#p2-06) · [P2-04 至 P2-06 联合验收](#joint-p2-04-06) · [P2-07 验收](#p2-07) · [P2-08 验收](#p2-08) · [P2-09 验收](#p2-09) · [P2-10 验收](#p2-10) · [P2-07 至 P2-10 联合验收](#joint-p2-07-10) · [P3-01 验收](#p3-01) · [P3-02 验收](#p3-02) · [P3-03 验收](#p3-03) · [三项 P3 联合验收](#joint-p3)

**进度 17/17。** 初审基线为 `7fd4b10`，报告随 [PR #44](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/44) 合并至 [6fa3d86](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/6fa3d86f4652a66379472cb326b371ef4b4c758f)。该提交只新增 PDF。[分支推送](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/51097314943)、[合并请求](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/51097428414)和[主分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/51101047843)的 `build`、`release-check-tests` 均通过。下列 P1 各节保留各自完成时的验收记录。四项合并后的统计见[P1 联合验收](#joint-p1)。P2-01 至 P2-03 以 [e739762](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/e7397622b4c5c5c3e8741757ced20edd630e1629) 为整改基线。P2-04 至 P2-06 从 [0a3598e](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/0a3598e701766fe1b2ad2b396fd16a64ec6c91a8) 开始。最后四项 P2 从 [6d7a04e](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/6d7a04ea8ac737682d138d74b54bf06b0bd9ab07) 开始，P2-07 至 P2-10 的结果见[联合验收](#joint-p2-07-10)。三项 P3 从 [32ce31d](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/32ce31d948d0e1292bed42c30778c4119dc61b6b) 开始。

| 等级 | 完成 / 总数 | 范围 |
| --- | --- | --- |
| P0 | 0 / 0 | 初审未发现阻断性问题。 |
| P1 | 4 / 4 | [P1-01 选解与记录](#p1-01)、[P1-02 规则性与窗口](#p1-02)、[P1-03 停止指标](#p1-03)、[P1-04 采样执行](#p1-04)均已完成。 |
| P2 | 10 / 10 | [P2-01 首次激活评分](#p2-01)、[P2-02 算法 1](#p2-02)、[P2-03 逐层正则性](#p2-03)、[P2-04 全局解与二阶重启](#p2-04)、[P2-05 连续精确分类](#p2-05)、[P2-06 多行共同重启](#p2-06)、[P2-07 两轮反馈训练](#p2-07)、[P2-08 增广回放平移](#p2-08)、[P2-09 双盘冲突](#p2-09)、[P2-10 完整 60 步比较](#p2-10)已完成。详见[最后四项联合验收](#joint-p2-07-10)。 |
| P3 | 3 / 3 | [P3-01 章节归属及双向链接](#p3-01)、[P3-02 采样评分与罚权](#p3-02)及 [P3-03 实验数据与复杂度](#p3-03)已完成。见[联合验收](#joint-p3)。 |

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

**GitHub 检查点。** [PR #47](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/47) 合并到 [0a3598e](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/0a3598e701766fe1b2ad2b396fd16a64ec6c91a8)。[工作分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/51361781329)、[合并请求](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/51361887467)和[主分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/51364605695)的 `build` 与 `release-check-tests` 均通过。这些记录只覆盖前三项 P2。

<a id="p2-04"></a>

## P2-04 · 全局解存在性与二阶重启

**结论。** [初审第 16 页](第5章_机器学习与可行性理论库只读审查报告_7fd4b10.pdf#page=16)的候选经验证成立，已独立登记为[反例 109](Assumptions.md#escape-109)。已有的定理 5.1 条件版继续有效。新增的存在性判据说明何时能从任一指定可行起点得到实际运行。独立下游同时验证直接调用与逐段拼接。

| 验收项 | 证明与证据 |
| --- | --- |
| 1. 量词审查 | 区分[所有全局解上的可行性保持](TheoremIndex.md#learn-067)、每个可行起点有解及每个时刻有新计划。 |
| 2. 域内存在性 | 由 [FEAS-120](TheoremIndex.md#feas-120)、[FEAS-121](TheoremIndex.md#feas-121) 证明不变性成立时的等价判据。用[多项式向量场](../Tests/DomainExistence.lean#L24)验证相对全空间前向完备的严格弱化。 |
| 3. 反例 109 | [精确解时限](../Tests/Counterexamples/FeasibilityEscape.lean#L161)、[全称条件空真及越域](../Tests/Counterexamples/FeasibilityEscape.lean#L202)、[无实际重启运行](../Tests/Counterexamples/FeasibilityEscape.lean#L219)及[仅改变反馈的对照](../Tests/Counterexamples/FeasibilityEscape.lean#L229)。 |
| 4. 二阶模型 | [输入系数与相对阶](../integration/Downstream/IntegralDemo/PositivePlant.lean#L73)、[高阶初值](../integration/Downstream/IntegralDemo/PositivePlant.lean#L87)、[分类器正则性](../integration/Downstream/IntegralDemo/PositivePlant.lean#L126)和[展开末行](../integration/Downstream/IntegralDemo/PositivePlant.lean#L142)。 |
| 5. 物理计划 | 独立证明任意固定 $T>0$ 的[可行初态判据](../integration/Downstream/IntegralDemo/SecondOrderRestarts.lean#L45)恰为 $q\ge0$。 |
| 6. 有解与沿解输入 | [显式全局解](../integration/Downstream/IntegralDemo/PositivePlant.lean#L173)及[全平面学习行](../integration/Downstream/IntegralDemo/SecondOrderRestarts.lean#L55)均独立于待证重启。另由 [DYN-025](TheoremIndex.md#dyn-025) 构造保留逐时条件的全局解。 |
| 7. 独立下游 | [直接调用一般二阶定理](../integration/Downstream/IntegralDemo/SecondOrderRestarts.lean#L59)和[原 OCP 重启等价式](../integration/Downstream/IntegralDemo/SecondOrderRestarts.lean#L65)。[实际运行](../integration/Downstream/IntegralDemo/SecondOrderRestarts.lean#L83)与[局部段构造](../integration/Downstream/IntegralDemo/SecondOrderRestarts.lean#L114)均提取同一解上的各时刻证据。 |
| 8. 入库与回归 | [推导与适用域](Chapter5Coverage.md#global-restarts) · [下游用法](LibraryUsage.md#global-restarts) · [架构](Architecture.md#global-restarts) · [入库标准](TheoremAdmission.md#verify)。 |

**本地验收。** 基线 `0a3598e`，新增 2 个主库模块、2 个测试模块、2 个独立下游模块。新增 DYN-025–026、FEAS-120–121 和 LEARN-217–219，原有 795 条公开结果的编号和类型指纹保留。`lake build`、`lake build Checks`、`lake test` 与独立下游构建通过。公理审计覆盖 439 个模块和 10,274 个声明（含自动生成项）。802 条公开定理与引理均通过索引、总入口可见性和历史验证。

**内核与独立复用。** 使用 `leanchecker --verbose` 分别重放主库含总入口 143 个模块、示例 73 个、测试 223 个及独立下游 29 个，共 468 个，按源码名称核对无遗漏、无重复。[下游用法](LibraryUsage.md#global-restarts)的两段 Lean 示例已在对应作用域中编译核验。另检查编译后的证明依赖。直接路线调用 LEARN-067 与原 OCP 重启等价式。拼接路线使用有限段求导和 LEARN-219，不调用模型的全局解、前向完备或直接路线的重启结论。

**工程检查。** 文档与架构检查、路线一致性、6 项故障回归、13 项发布检查脚本测试及 `git diff --check` 通过。版本保持 `0.4.0`。本项按计划本地验收，待 P2-04 至 P2-06 完成后统一同步 GitHub。

<a id="p2-05"></a>

## P2-05 · 连续精确分类器与可行域闭性

[初审第 17 页](第5章_机器学习与可行性理论库只读审查报告_7fd4b10.pdf#page=17)提出的半开可行域候选已验证，独立登记为[反例 110](Assumptions.md#half-open-110)。对恒等特征和非负阈值，在伪度量空间上存在连续精确分数的充要条件是目标在比较域中相对闭。精确分类、无误收和闭环保持分别需要证明。

| 验收项 | 证明与证据 |
| --- | --- |
| 1. 基线与原书语义 | 以 `0a3598e` 为基线，沿用 [P2-04](#p2-04) 的二阶问题。核对[定义 5.1–5.2 与式 (5.20)–(5.21)](Chapter5Coverage.md#continuous-labels)的标签、接受阈值、评分正则性与控制执行要求。 |
| 2. 连续性必要条件 | [复合分数在比较域上连续](TheoremIndex.md#learn-220)推出正类相对闭。[任意正则分数族](TheoremIndex.md#learn-231)若全域精确，则目标闭。 |
| 3. 充分性及特征推广 | 由[距离分数](TheoremIndex.md#learn-224)证明[恒等特征全域](TheoremIndex.md#learn-227)和[受限域](TheoremIndex.md#learn-228)的充要条件。对一般特征，[连续与 1-Lipschitz 实现](TheoremIndex.md#learn-226)均等价于负类特征避开正类特征的闭包。覆盖[空集、全空间和单点](../Tests/ContinuousLabels.lean)。 |
| 4. 求物理可行域 | 对 $\dot x=x^2+u$、$u\in[0,1]$、$x\ge0$ 证明[任意闭段可行判据](../Tests/Counterexamples/HalfOpenOCP.lean#L133)。非负起点 $z$ 和时长 $d$ 满足 $zd<1$ 恰好可行，故一秒可行域为 $[0,1)$。 |
| 5. 反例 110 | [零输入的有限逃逸](../Tests/Counterexamples/ContinuousClassifier.lean#L69)与任意输入的时限共同排除右端点。标签有任意函数解，但全域上无连续、可微的恒等特征精确分数，也无[精确正则分数族](../Tests/Counterexamples/ContinuousClassifier.lean#L80)。 |
| 6. 保守内域 | 对 $0<a<1$，[光滑分数](../Tests/ConservativeScore.lean#L148)接受 $[0,a]$ 且无误收。中点输入系数消失，上界处共同输入为空。从上界出发的零输入计划立即越域，但沿整个一秒闭段能逐时重新规划一秒[当且仅当](../Tests/ConservativeScore.lean#L139) $a<1/2$。 |
| 7. 独立复用 | [同一二阶系统](LibraryUsage.md#continuous-labels)验证完整状态、位置、速度及光滑二维特征的分类能力。最后一组特征可区分标签，却[无法连续精确分类](../integration/Downstream/IntegralDemo/ContinuousLabels.lean#L119)。另验证[只在 $x<1$ 上比较](../integration/Downstream/IntegralDemo/ContinuousLabels.lean#L127)可恢复半开目标的精确分类。 |
| 8. 登记与回归 | [架构](Architecture.md#continuous-labels) · [逐式核查](Chapter5Coverage.md#continuous-labels) · [定理索引](TheoremIndex.md#learn-220) · [类型历史](TheoremHistory.tsv) · [入库标准](TheoremAdmission.md) · [反例清单](Assumptions.md#half-open-110)。 |

**本地验收。** 本项新增 2 个主库模块、4 个测试模块和 1 个独立下游模块。LEARN-220–231 共 12 条，原有 802 条公开结果的编号和类型指纹保留。`lake build`、`lake build Checks`、`lake test` 与独立下游构建通过。公理审计覆盖 445 个模块和 10,362 个声明（含自动生成项）。814 条公开定理与引理均通过索引、总入口可见性和历史验证。

**内核与独立复用。** `leanchecker --verbose` 重放主库含总入口 145 个模块、示例 73 个、测试 227 个、独立下游 30 个，共 475 个。逐一比对模块名，无遗漏、无重复。[使用说明中的 Lean 示例](LibraryUsage.md#continuous-labels)已在独立下游环境按警告视为错误进行编译。另核对完整状态、位置 Lipschitz 分数、光滑特征障碍和受限域四个证明的公理依赖，仅涉及 `propext`、`Classical.choice`、`Quot.sound`。

**工程检查。** 文档链接、定理覆盖、架构、路线一致性、6 项故障回归、13 项发布脚本测试与 `git diff --check` 通过。对照本项开始时的工作树，原有 Lean 文件中仅总入口增加两条公开导入，P2-04 的实现与测试均保留。项目版本仍为 `0.4.0`。按计划待 P2-04 至 P2-06 全部完成后统一同步 GitHub。

<a id="p2-06"></a>

## P2-06 · 多行物理可行域与固定时域重启

[初审第 18 页](第5章_机器学习与可行性理论库只读审查报告_7fd4b10.pdf#page=18)的候选已验证，独立登记为[反例 111](Assumptions.md#joint-111)。每行各有计划、同一时刻满足联合硬约束、同一计划覆盖全部物理行，三者的判据已有严格区分。

| 验收项 | 证明与证据 |
|---|---|
| 1. 基线与原书 | 保留 P2-04 和 P2-05 的工作树。核对[式 (5.1)、定义 5.2 和定理 5.1](Chapter5Coverage.md#joint-restarts)的时间域、联合标签和控制量词。 |
| 2. 共同物理计划 | [`RowsPlan` 与 `RowsFeasible`](../ILeanSafeAutonomyCBF/Feasibility/Family.lean#L28)让全体约束共用一条经典轨迹和一个输入。重排指标、提取单行时保留同一对见证。 |
| 3. 双向转换 | [有限族标量编码](TheoremIndex.md#ocp-035)保持物理集合和连续可微性。可行点处导数为零。证明[计划等价](TheoremIndex.md#feas-129)和[起点集等价](TheoremIndex.md#feas-130)。另核对[空族、单行与分段速度匹配](../Tests/RowBridge.lean)。 |
| 4. 重启等价定理 | [平移后缀](TheoremIndex.md#feas-124)只保留剩余时长。分别证明[完整时域重启量词](TheoremIndex.md#feas-125)、[域内实际运行判据](TheoremIndex.md#feas-126)及[经典 OCP 等价式](TheoremIndex.md#feas-131)。 |
| 5. 三类判据 | 复用反例 91 的实际行。证明[单行物理与 QP 标签](../Tests/Counterexamples/JointHorizon.lean#L83)均等价于对应初始分量非负。非负初态下，[联合 QP](../Tests/Counterexamples/JointHorizon.lean#L43)及[物理计划](../Tests/Counterexamples/JointHorizon.lean#L135)分别要求两分量之和至少为 $2$ 和 $2T$，且均充分。 |
| 6. 反例 111 | [半秒和两秒实例](../Tests/Counterexamples/JointHorizon.lean#L234)验证两个方向的分离。沿任意原计划，在时刻 $t$ 重启正时长 $R$ 的阈值为 $2(t+R)$。沿原闭段逐时重启完整 $T$ [当且仅当](../Tests/Counterexamples/JointHorizon.lean#L163)初态和不低于 $4T$。 |
| 7. 正例与独立下游 | [双圆盘四行](../Tests/RobotRows.lean#L110)精确覆盖原物理起点集，制动轨迹从任意非负时刻可重启六秒。[独立下游](../integration/Downstream/IntegralDemo/RowRestarts.lean#L109)给出二阶双行系统在整个象限内的全局运行和联合重启。 |
| 8. 索引与回归 | 更新[架构](Architecture.md#joint-restarts)、[使用说明](LibraryUsage.md#joint-restarts)、[反例清单](Assumptions.md#joint-111)、[入库要求](TheoremAdmission.md)、[声明历史](TheoremHistory.tsv)和[定理索引](TheoremIndex.md#ocp-035)。核验结果见下表。 |

<a id="joint-p2-04-06"></a>

## P2-04 至 P2-06 联合验收

稳定版 `v0.4.0`，整改基线 [0a3598e](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/0a3598e701766fe1b2ad2b396fd16a64ec6c91a8)。三项合计新增 7 个主库模块、9 个测试模块、4 个独立下游模块、32 条公开结果和 3 个编号反例。P2-04 还扩展了既有的 `Dynamics.Continuation` 与 `Learning.CertifiedRegion`。各节统计保留该项完成时的数值。

| 项目 | 新增公开结果 | 反例 | 联合验收要点 |
|---|---|---|---|
| [P2-04](#p2-04) | DYN-025–026、FEAS-120–121、LEARN-217–219 | [109](Assumptions.md#escape-109) | 排除无全局解时的空真，先取得真实执行。 |
| [P2-05](#p2-05) | LEARN-220–231 | [110](Assumptions.md#half-open-110) | 核对联合物理域的闭性和连续精确分数的存在条件。 |
| [P2-06](#p2-06) | OCP-035–037、FEAS-122–131 | [111](Assumptions.md#joint-111) | 每个未来状态均须用完整时域和共同控制检验全部行。 |

[联合调用代码](LibraryUsage.md#joint-restarts)只导入总入口，在独立下游以警告视为错误进行编译。示例从精确正则分数、各层初值、实际输入和域内有解推得联合域闭性，以及每个可行初态的实际全局运行和逐时共同计划。[二阶具体实例](../integration/Downstream/IntegralDemo/RowRestarts.lean#L90)另行证明象限的联合可行性，未假定未来可行。新计划的状态与输入同时见证两行和经典 OCP。

**保留与验证。** 相较 P2-06 开始前的工作树，除总入口仅新增 `Feasibility.RowBridge` 的公开导入，其他 477 个既有 Lean 文件逐字节保留，其中包括 P2-04、P2-05 的 15 个实现、测试与下游文件。原有声明历史完整保留。`lake build`、`lake build Checks`、`lake test` 及独立下游构建均通过。公理审计覆盖 451 个模块、10,475 个声明（含自动生成项），827 条公开定理与引理通过索引、总入口可见性和追加历史核查。

**内核与公理。** `leanchecker --verbose` 重放共 482 个模块，按源码文件逐名核对无遗漏、无重复。主库含总入口 148 个、示例 73 个、测试 230 个、独立下游 31 个。另核查本批 32 条公开结果、反例 109–111、5 个关键测试和 4 个独立下游证明的公理依赖，均只用到 `propext`、`Classical.choice`、`Quot.sound`。

**工程检查。** 17 份文档的链接、定理覆盖、模块拓扑及路线一致性检查通过。6 项证据检查回归、13 项发布脚本测试及 `git diff --check` 均通过。主库现有 147 个专题模块、225 条项目内直接依赖和 67 个直接公开导入。当前版本保持 `0.4.0`。

**GitHub 检查点。** [PR #48](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/48) 合并到 [6d7a04e](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/6d7a04ea8ac737682d138d74b54bf06b0bd9ab07)。[工作分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/51400020815)、[合并请求](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/51400068051)和[主分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/51402624047)的 `build` 与 `release-check-tests` 均通过。这些记录对应 P2-04 至 P2-06。

<a id="p2-07"></a>

## P2-07 · 图 5.5 两轮实际反馈训练和首次停止

**审查范围。** 初审报告第 19 页。稳定版 `v0.4.0`，本地整改基线 `6d7a04e`。完整结果见[逐式核查](Chapter5Coverage.md#feedback-rounds)和[反例 112](Assumptions.md#feedback-112)。

| 步骤 | 核验及证据 |
| --- | --- |
| 1. 基线与语义 | 核对图 5.5、式 (5.22) 和印刷第 70 页的分母。保留 [P1-03](#p1-03) 的多步计数规则，本例固定为单步真实标签。 |
| 2. 两个点问题 | [同一标量系统](../Tests/FeedbackPlant.lean#L28)中，原 QP 的阈值为 1，加入学习行 $H_a=x-a$ 后阈值为 $\max(1,a+1)$。给出共同输入并证明最优解存在的对应判据。 |
| 3. 首轮记录 | [从空模型起步](../Tests/FeedbackRounds.lean#L88)，0、2、3 分别得到负、正、正标签。首轮失败率恰等于阈值 $1/3$，不得停止。 |
| 4. 划分、拟合与替换 | [训练与留出](../Tests/FeedbackRounds.lean#L61)按编号互斥。只用前两条观测取中点，得到 $H=x-1$，留出点 3 判对。外部划分条件不提供概率保证。 |
| 5. 第二轮 | [同状态、新编号](../Tests/FeedbackRounds.lean#L41)，当前模型拒绝 0，保留 2、3。使用增广硬行，实际调用 2 次，失败 0 次。 |
| 6. 首次停止 | [两轮记录](../Tests/FeedbackRounds.lean#L150)与[唯一首停下标](../Tests/Counterexamples/FeedbackGeneralization.lean#L25)均经核验。新增 [LEARN-232–238](TheoremIndex.md#learn-232) 提取实际更新，刻画小阈值下的单步停止保证。 |
| 7. 反例与补充条件 | [反例 112](../Tests/Counterexamples/FeedbackGeneralization.lean#L76)证明失效区间为 $[1,2)$，补抽 $3/2$ 后不再达标。核验[最小部署余量](../Tests/FeedbackPlant.lean#L164)、[有限覆盖和稠密延拓](../Tests/AugmentedMargin.lean#L47)，新增 [LEARN-239–242](TheoremIndex.md#learn-239)。 |
| 8. 下游和工程 | [独立下游](../integration/Downstream/IntegralDemo/FeedbackRounds.lean#L185)通过主库总入口重建训练与首停，提取唯一替换，复核未见点。同步[调用方法](LibraryUsage.md#feedback-rounds)、索引、历史与依赖图。 |

**本地验证。** 新增 2 个主库模块、4 个测试模块和 1 个独立下游模块。`lake build`、`lake build Checks`、`lake test`、独立下游构建及使用文档示例通过。主库含总入口、案例与测试合计 457 个模块，公理审计覆盖 10,585 个声明（含自动生成）。公开定理与引理、总入口可见性及历史活动编号均为 838 项。

**内核与公理。** `leanchecker --verbose` 逐名核对 489 个模块，主库含总入口 150 个、案例 73 个、测试 234 个、独立下游 32 个。无遗漏或重复。另以 `#print axioms` 检查 11 条公开结果、47 条测试定理及 17 条下游定理，依赖均限于 `propext`、`Classical.choice` 和 `Quot.sound`。

**工程与保留。** 核查 17 份文档的链接、定理覆盖、模块依赖和路线一致性，通过 6 项证据检查回归、13 项发布脚本测试及 `git diff --check`。主库当前有 149 个专题模块、228 条项目内直接依赖和 69 个直接公开导入。相较基线，总入口仅增加两个公开导入，原有其余 484 个 Lean 文件逐字节不变。

**同步安排。** 本项保留在本地工作树。按计划待 P2-07 至 P2-10 全部完成后统一同步 GitHub。项目版本保持 `0.4.0`。

<a id="p2-08"></a>

## P2-08 · 平移后的学习行、增广最优解与真实回放

**审查范围。** 初审报告第 20 页。稳定版 `v0.4.0`，整改基线 `6d7a04e`。完整保留 [P2-07](#p2-07) 的本地成果。见[证明与原书对应](Chapter5Coverage.md#translated-replay)、[反例 113](Assumptions.md#translated-113)和[复用方法](LibraryUsage.md#translated-replay)。

| 步骤 | 核验及证据 |
| --- | --- |
| 1. 复核原书与基线 | 对照第 5.2.5 节、式 (5.21)–(5.22) 及已有[物理平移](../ILeanSafeAutonomyCBF/Learning/Generalization.lean#L104)。核对上次验收的 18 个文件，保留原有空模型和两轮训练接口。 |
| 2. 区分等价层次 | [LEARN-243–246](TheoremIndex.md#learn-243) 对应分类、初始层、逐决策可行与非空判据。在原可行决策上比较学习行合取即可，[冗余行](../Tests/TranslationChecks.lean#L77)可在域外不同。 |
| 3. 零平移复验 | [复用反例 92 的同阶版本](../Tests/TranslationChecks.lean#L41)，验证分类和一阶初值等价，但已有模型的实际标签反转。 |
| 4. 非零平移反例 | [反例 113](../Tests/Counterexamples/TranslatedScore.lean#L142) 取 $d=2$。精确失效区间为 $[2,r+1)$，$r$ 是 $z^3-3z^2+z-1$ 的唯一实根。另证 $4\mapsto6$ 处双方均可行，最优代价由 0 变为 $169/196$。 |
| 5. 点问题迁移 | [LEARN-247–252](TheoremIndex.md#learn-247) 覆盖空模型和已有模型，双向保留可行性、固定决策的目标、所有最优解以及最小值取到性。[边界回归](../Tests/TranslationBoundary.lean#L36)区分非空和逐决策等价。 |
| 6. 轨迹与标签 | [LEARN-253–260](TheoremIndex.md#learn-253) 在整条试验上正向平移与逆向恢复，保留闭段最优窗口、首次失败下标、实际调用数及筛选相容的批次。 |
| 7. 正例与选解 | [非零平移](../Tests/TranslatedReplay.lean#L192)下，三次预算的空模型结果为 $(+1,3)$，带学习模型的结果为 $(-1,2)$。给出[沿实际前缀选解相容的充要条件](TheoremIndex.md#learn-255)，并[复验反例 102](../Tests/TranslationChecks.lean#L104)。 |
| 8. 独立下游与工程 | [下游标量模型](../integration/Downstream/IntegralDemo/TranslatedReplay.lean#L180)验证 60 次预算和 $d=5$ 的实际结果。另证任意平移下[中点重新拟合与两轮首停](../integration/Downstream/IntegralDemo/TranslatedReplay.lean#L220)。更新入口、架构、索引及历史。 |

**本地验证。** 新增主库模块 2 个、测试模块 5 个、独立下游模块 1 个、公开定理与引理 18 条。`lake build`、`lake build Checks`、`lake test`、独立下游构建及文档中的 Lean 示例通过。主库含总入口、案例和测试共 464 个模块，公理审计覆盖 10,733 个声明（含自动生成）。定理索引、总入口可见性和历史活动编号均为 856 项。

**内核与公理。** `leanchecker --verbose` 逐名重放并核对 497 个模块，主库含总入口 152 个、案例 73 个、测试 239 个、独立下游 33 个。清单无遗漏或重复。另用 `#print axioms` 检查 18 条新增公开结果、63 条具名测试定理和 18 条具名下游定理，依赖限于 `propext`、`Classical.choice`、`Quot.sound`。

**工程与保留。** 17 份文档的链接、定理覆盖、模块拓扑和路线一致性验证通过。6 项证据检查回归、13 项发布脚本测试和 `git diff --check` 通过。主库现有 151 个专题模块、232 条项目内直接依赖和 70 个直接公开导入。相较 P2-07 验收快照，总入口仅增加 `Learning.TranslatedReplay` 一行公开导入，原有其余 491 个 Lean 文件逐字节不变。P2-07 的定理历史、反例及验收记录均保留。

**同步安排。** 本项与 P2-07 均保留在本地，待 P2-07 至 P2-10 全部完成后统一同步 GitHub。项目版本保持 `0.4.0`。

<a id="p2-09"></a>

## P2-09 · 两个单盘 QP 各有最优解，联合 QP 无解

**审查范围。** 初审报告第 21 页，第 5.2.6 节。稳定版 `v0.4.0`，整改基线 `6d7a04e`。保留 [P2-07](#p2-07) 和 [P2-08](#p2-08) 的本地成果。[完整推导](Chapter5Coverage.md#opposed-rows) · [反例 114](Assumptions.md#pair-114) · [复用示例](LibraryUsage.md#opposed-rows)

| 步骤 | 核验及证据 |
| --- | --- |
| 1. 固定模型 | 复核[原盘分离与膨胀后重叠](../Examples/RobotDiskGeometry.lean#L26)，沿用既有输入盒与单位增益。对比[反例 97](Assumptions.md#horizon-97)的单盘后继失效。 |
| 2. 核验初态 | 在 $(23.5,20.5,\pi/4,1)$ 计算[距离、法向速度、转向系数和曲率](../Examples/RobotDiskPair.lean#L48)。两盘相对阶在此点均为 2，初始两层都严格为正。 |
| 3. 分别可行 | 对两盘分别取 $(-0.2,-0.5)$、$(0.2,-0.5)$，最大残差均大于 0.0734041。另证[单盘 QP 取到最优值](../Examples/RobotDiskPairQP.lean#L57)和首轮正标签。 |
| 4. 联合不可行 | 转向项符号相反，较小残差[只在零转向、最大制动时达到最大值](../Examples/RobotDiskPairQP.lean#L81)，仍小于 $-0.0930058$。对应通用结果 [CON-034–041](TheoremIndex.md#con-034)。 |
| 5. 物理轨迹 | [六秒经典解](../Examples/RobotDiskPairBrake.lean#L75)在 2.5 秒停车，累计路程 $49/48$ 米。两盘最小净空均大于 0.133 米。[四行计划与经典 OCP](../Tests/Counterexamples/RobotDiskPair.lean#L71)共用这一轨迹。 |
| 6. 独立登记 | [`counterexample114`](../Tests/Counterexamples/RobotDiskPair.lean#L79) 证明物理可行但 60 次预算首调失败。初筛前任意模型、任意正预算都只给出 $(-1,1)$。 |
| 7. 补充条件 | [CON-042–043](TheoremIndex.md#con-042) 区分同步修改硬行和改变输入盒。只增大转向界无效。[制动界](../Examples/RobotDiskPairQP.lean#L131)或[第二层增益](../Tests/RobotDiskPairGain.lean#L59)各有精确临界值。只保证当前点可行。 |
| 8. 独立调用 | [下游一阶系统](../integration/Downstream/IntegralDemo/OpposedRows.lean#L96)验证冲突区间、两端点、非零转向正例和最优松弛。更新总入口、定理索引、历史、架构和使用说明。 |

**本地验证。** 新增主库模块 1 个、案例 3 个、测试 2 个、独立下游模块 1 个。`lake build`、`lake build Checks`、`lake test`、独立下游构建和文档示例编译通过。公理审计覆盖 470 个模块、10,874 个声明（含自动生成）。866 条公开定理与引理全部通过索引、总入口可见性和历史检查。另用 `#print axioms` 检查 10 条新增公开结果、54 条案例定理、16 条测试定理、17 条下游定理，所用公理限于 `propext`、`Classical.choice`、`Quot.sound`。

**内核回放。** `leanchecker --verbose` 重放主库含总入口 153 个模块、案例 76 个、测试 241 个和独立下游 34 个。将日志与源码清单逐名比较，504 个模块均通过，无重复或遗漏。

**工程与保留。** 17 份文档的证据检查、路线一致性、6 项证据回归、13 项发布脚本测试和 `git diff --check` 通过。当前公开入口直接导入 71 个模块，覆盖 152 个专题模块和 233 条项目内直接依赖。与 P2-08 验收后的工作树逐文件比较，总入口只增加 `Constraints.OpposedRows` 的一行公开导入，其余 499 个原有 Lean 文件逐字节一致。P2-07、P2-08 的验收记录、反例和定理历史均保留。

**同步安排。** 本批待 P2-07 至 P2-10 全部完成后统一同步 GitHub。本次保持项目版本 `0.4.0`。

<a id="p2-10"></a>

## P2-10 · 学习约束下完整 60 步的最优回放及其行程损失

**审查范围。** 初审报告第 22 页，第 5.2.6 节图 5.8。稳定版 `v0.4.0`，整改基线 `6d7a04e`。[完整推导](Chapter5Coverage.md#braking-loss) · [反例 115](Assumptions.md#cap-115) · [公共接口与下游示例](LibraryUsage.md#braking-loss)

| 步骤 | 核验及证据 |
| --- | --- |
| 1. 固定比较对象 | 沿用[反例 101](Assumptions.md#conservative-101)的起点、两盘、输入盒与代价。学习分数由项目构造，复用既有的两点拟合证明。 |
| 2. 建立递推 | [精确位置与速度更新](../Examples/RobotCapSteps.lean#L39)给出 $H,B$ 的递推和加速度平方加权和。斜率 $1/4$ 时首个制动量为 $3/8$。 |
| 3. 核验不变性 | [归纳证明](../Examples/RobotCapInvariant.lean#L23)覆盖所有 $0\le k\le1/3$。保持 $H,B\ge0$、$0<v\le1.5$ 和 $B\le1.5k$，并单独给出 $k=1/4$ 的速度变化界。 |
| 4. 核验逐点 QP | 检验两条物理硬行、学习行与软 CLF。[代价差](../Examples/RobotCapQP.lean#L52)控制转向、加速度和松弛偏差，三者同时为零才达到最优。 |
| 5. 拼接与采样间安全 | [常输入解](../Examples/RobotCapStitch.lean#L23)在切换点相接。[完整回放](../Examples/RobotCapWindow.lean#L33)存在且在给定窗口内唯一。验证[每个闭段的安全性](../Examples/RobotCapWindow.lean#L67)和终点覆盖。 |
| 6. 严格终点界 | [整数证书](../Examples/RobotCapBounds.lean#L44)经内核验证，再与实数轨迹对应。末位置、末速度和加速度平方加权和均给出宽度 $10^{-6}$ 的开区间。 |
| 7. 反例与补充条件 | [反例 115](../Tests/Counterexamples/RobotCap.lean#L58)中两次判定均为 $(+1,60)$，但增广行程损失率严格在 48.28% 与 48.29% 之间。对任意正预算，给出[保留两点拟合的正斜率](../Tests/Counterexamples/RobotCap.lean#L84)。 |
| 8. 下游与入库 | [SD-045–052](TheoremIndex.md#sd-045) 进入公共库。[下游两段制动](../integration/Downstream/IntegralDemo/BrakingLoss.lean#L147)产生相同末速和加速度能量，却分别行驶 $13/8$ 和 $15/8$ 米。 |

**结论范围。** 以上结果比较逐次最优控制在固定窗口中的进展。未假定六秒累计代价最优，未给原书训练数据或其他初态作性能保证。

<a id="joint-p2-07-10"></a>

## P2-07 至 P2-10 联合验收

以 [6d7a04e](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/6d7a04ea8ac737682d138d74b54bf06b0bd9ab07) 为共同基线。四项合计新增 6 个主库模块、9 个案例模块、12 个测试模块、4 个独立下游模块、47 条公开定理与引理、4 个编号反例。各项的本地验收数据与同步安排保留当时记录。

| 整改项 | 新增公开结果 | 编号反例 | 交叉检查 |
| --- | --- | --- | --- |
| [P2-07](#p2-07) | LEARN-232–242 | [112](Assumptions.md#feedback-112) | 两轮训练、首次停止、未见输入区间与泛化所需裕度。 |
| [P2-08](#p2-08) | LEARN-243–260 | [113](Assumptions.md#translated-113) | 分类一致、学习行可行性、增广最优解与整段回放的平移条件。 |
| [P2-09](#p2-09) | CON-034–043 | [114](Assumptions.md#pair-114) | 物理制动可行，两盘各自有解，联合问题首次即失败。 |
| [P2-10](#p2-10) | SD-045–052 | [115](Assumptions.md#cap-115) | 首筛、可行判定、闭段安全、决策唯一性与行程损失分别核验。 |

**构建与索引。** `lake build`、`lake build Checks`、`lake test` 和独立下游构建通过。公理审计覆盖主库、案例和测试的 478 个模块、11,021 个声明（含自动生成）。874 条公开定理与引理均通过索引、总入口可见性和历史检查。主库现有 153 个专题模块、233 条项目内直接依赖、72 个直接公开导入。项目版本保持 `0.4.0`。

**交叉验证。** 本批 47 条公开定理与引理、93 条案例定理、132 条测试定理及 60 条独立下游定理合并进行 `#print axioms` 核查，共 332 条，所用公理限于 `propext`、`Classical.choice`、`Quot.sound`。四项使用示例在独立下游同时编译，均只导入公共总入口。17 份文档的链接、定理覆盖、模块拓扑与路线一致性核验通过。6 项证据检查回归和 13 项发布脚本测试均通过。

**保留范围。** 开始 P2-10 时逐文件核对 P2-09 验收快照，共 551 个文件。除总入口增加 `SampledData.BrakingLoss` 的公开导入外，原有 506 个 Lean 文件内容逐字节一致。P2-07 至 P2-09 的编号、定理类型历史和反例均保留。

**内核回放。** 按文件清单逐名核对 `leanchecker --verbose` 日志，主库含总入口 154 个模块、案例 82 个、测试 242 个、独立下游 35 个，共 513 个模块全部通过，无重复或遗漏。四个反例主命题 `counterexample112` 至 `counterexample115` 均在本次检查范围内。

**GitHub 检查点。** [PR #49](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/49) 合并到 [32ce31d](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/32ce31d948d0e1292bed42c30778c4119dc61b6b)。[工作分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/51436020205)、[合并请求](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/51436082815)和[主分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/51438383452)的验证均通过。这些记录对应 P2-07 至 P2-10。

<a id="p3-01"></a>

## P3-01 · 第 5 章双向链接同时缺失的检测

**审查范围。** 初审报告第 27 页。初审时第 5 章有 116 个编号。到整改基线 `32ce31d`，已有 295 个在用编号。双删指保留定理条目和可见文字，同时移除索引指向章节的来源链接及章节指向索引的回链。

### 独立核定章节归属

逐批核对[编号历史](TheoremHistory.tsv)相对 `586fab9` 的追加记录和实际入库内容。第 5 章原始四批 `c48706d`、`af9eb4a`、`3549726`、`617754f` 各新增 41、28、36、11 条。整改四批 `0f6bd31`、`4e3dd72`、`2c4a72b`、`7f095f3` 各新增 47、53、32、47 条。按核定归属写入[章节清单](TheoremChapters.tsv)，再与两份 Markdown 分别比较。

| 核定范围 | 在用编号数 |
| --- | ---: |
| LEARN-001–260 | 260 |
| DYN-025–026 | 2 |
| FEAS-120–131 | 12 |
| OCP-035–037 | 3 |
| CON-034–043 | 10 |
| SD-045–052 | 8 |
| **第 5 章合计** | **295** |

设 $E$ 为该章应覆盖的在用编号集合，$S$ 为索引中带该章来源的编号集合，$B$ 为该章实际回链的编号集合。原检查在同一个编号同时退出 $S$ 和 $B$ 时会漏报。[修正后的检查器](../scripts/check_evidence.py)另查 $E\setminus(S\cup B)$，同时保留原来按小节检查回链的规则。当前三个集合逐项相同。

### 九组故障及恢复

[回归测试](../scripts/test_evidence.py)在隔离副本中逐组注入故障。表格每格表示一组，箭头左、右分别是修复前、修复后检出的错误数。每次都核对具体编号，按原字节恢复，然后重新执行检查并比较完整正常输出。

| 编号 | 仅删索引来源 | 仅删章节回链 | 两者同时删除 | 每组恢复后的编号数 / 来源数 |
| --- | ---: | ---: | ---: | ---: |
| [LEARN-038](TheoremIndex.md#learn-038) | 1 → 1 | 1 → 1 | 0 → 1 | 295 / 295 |
| [LEARN-116](TheoremIndex.md#learn-116) | 1 → 1 | 1 → 1 | 0 → 1 | 295 / 295 |
| [FEAS-115](TheoremIndex.md#feas-115)（第 4 章对照） | 1 → 1 | 1 → 1 | 1 → 1 | 197 / 197 |

**扩展复验。** 另在内存副本中逐个删除第 5 章每个编号的两向链接，每轮从完整文档开始。295 次试验全部检出唯一的目标编号，即使两侧均剩 294 条也能定位。恢复后第 5 章为 295/295，零错误。

**边界。** 测试覆盖同版不同章、一号多章、改名及修订、退役、临时新增编号、漏登记、重复登记、未知编号和无效章号。对照第 4 章验证另一章的完整链接不能替代本章链接。若独立清单本身也被改动，应根据[入库记录与复核边界](TheoremAdmission.md#chapter-membership)审阅清单差异。

**本地验收。** `lake build`、`lake build Checks`、`lake test` 和独立下游构建通过。公理审计覆盖 478 个模块、11,021 个声明（含自动生成），874 条公开定理与引理均通过索引、总入口可见性及历史检查。用 `leanchecker --verbose` 逐名对照主库含总入口 154 个模块、案例 82 个、测试 242 个和独立下游 35 个，合计 513 个，均通过且无重复或遗漏。[反例清单](Assumptions.md)引用的 108 个反例测试模块全部在内。与 `32ce31d` 比较，516 个 Lean 源文件逐字节一致，115 个编号反例保留。

**工程复核。** 17 份文档的本地链接、Lean 声明行、章节覆盖、模块依赖和路线一致性检查通过。证据检查的 9 项回归测试（其中一项含上表九组故障）及 13 项发布脚本测试通过。新增内容仅涉及章节清单、检查与回归脚本和文档。

**同步安排。** P3-01 在本地验收。待三项 P3 全部完成后再统一同步 GitHub，项目版本保持 `0.4.0`。

<a id="p3-02"></a>

## P3-02 · 给定记录、最优求解与实际执行的区别

**基线及范围。** 对照初审报告第 28 页及原书第 55–56 页（PDF 71–72 页）。以 `32ce31d` 为基线，开始时对照 P3-01 验收快照核实全部 561 个文件。完整保留独立章节登记和九组故障回归。原来的 [LEARN-038](TheoremIndex.md#learn-038) 对任意给定试验成立。已修正标题、假设、结论和适用限制，原 Lean 声明、指纹及既有入库历史均不变。

**[反例 116](Assumptions.md#score-116)。** 同一初态、同一时钟、同一 QP 下，安全制动满足输入约束和动力学，首个指令使行取等，得分 1，代价 1。已构造最优轨迹并证明唯一最优决策为 $(-2/5,1/5)$，代价 $1/5$。所有最优回放在唯一决策点的行值为 $3/5$，因而均无评分。另有同分的错误轨迹违反 ODE。否定的是把给定记录的评分当作最优求解或真实执行的凭据。

| 新增结果 | 验收内容 |
| --- | --- |
| [LEARN-261、262](Chapter5Coverage.md#score-evidence) | 对给定分数定位首次取等。另给逐点最优性才能据此指明取等的最优决策。 |
| [LEARN-263 至 265](LibraryUsage.md#score-evidence) | 对合法前缀、完整回放的有界前缀及通过采样验收的记录，分别证明充要条件。[两段回放](../Tests/ScoreEvidence.lean#L24)的空前缀和一步前缀都没有评分，两步时取得分数 1。 |
| [LEARN-266 至 269](Chapter5Coverage.md#score-evidence) | 限定式 (5.3) 的固定非负罚权。同一点的可行集、同一记录的观测不变。给出代价差，证明增大罚权后最优松弛平方不增。[对照](../Tests/ScoreEvidence.lean#L107)验证从 0 改为 1 可以改变最优控制。 |

**边界。** 未将 `Online` 改为时变罚权模型。未从观测推出轨迹真实性，未把采样首次取等扩展到连续时间的首次取等，也未从逐点最优推出采样间安全。[下游示例](../integration/Downstream/IntegralDemo/ScoreEvidence.lean)用同一条回放正反两向核验离线接受，并单独验证改权后原记录的评分。[只改保持段内部](../integration/Downstream/IntegralDemo/ScoreEvidence.lean#L56)的对照保持首尾状态、最优决策及评分不变，却违反执行条件。

**变更与复用。** [主库新模块](../ILeanSafeAutonomyCBF/Learning/ScoreEvidence.lean)新增 3 个定义或结构及 9 条公开定理，直接依赖 `Learning.ReplayDiagnosis`。总入口增加一个公开导入。新增两个测试模块和一个独立下游模块。按 P3-01 规则追加 9 条[历史事件](TheoremHistory.tsv)与 9 条[章节登记](TheoremChapters.tsv)，第 5 章的在用编号、索引来源和章节回链各为 304。P3-01 的 295 项是当时验收数。

**本地验证。** `lake build`、`lake build Checks`、`lake test` 及独立下游构建通过。公理审计覆盖 481 个模块和 11,103 个声明（含自动生成）。883 条公开定理与引理均通过索引、公共入口及历史检查。开发版现有 154 个专题模块、234 条项目内直接依赖、73 个直接公开导入和 116 个编号反例。

**交叉复核。** 单独检查 9 条主库定理、21 条测试定理和 5 条下游定理的 `#print axioms` 输出，35 条证明均只使用项目准许的公理。已将[调用说明](LibraryUsage.md#score-evidence)中的示例单独编译。与 P3-01 快照逐字节比较，原有 516 个 Lean 源文件中，515 个未变，总入口只新增一行公开导入。P3-01 的检查器和回归脚本未改，两份登记表各自保留原有内容并仅在末尾追加。九组链接故障逐一检出，另对 304 个在用编号逐一双删，全部定位到对应编号，恢复后无错误。

**内核与工程验收。** 用 `leanchecker --verbose` 输出与源文件清单逐名比对。主库含总入口 155 个模块、案例 82 个、测试 244 个、独立下游 36 个，共 517 个，全部通过，无重复或遗漏。17 份文档的本地链接、声明行、覆盖关系、模块架构和路线检查通过。9 项证据回归测试与 13 项发布脚本测试均通过。

**同步安排。** 本项与 P3-01 一起保留在本地。待三项 P3 全部完成后再统一同步 GitHub，版本保持 `0.4.0`。

<a id="p3-03"></a>

## P3-03 · 实验表、图示与复杂度的证据范围

**基线。** 对照初审报告第 28、32 页，逐页核对原书印刷 61–65、69–72 页（PDF 77–81、85–88 页）。开始时逐项复核 P3-02 保存的 565 个文件。在同一工作树上追加本项，不变更原来的主库、已登记定理、测试或独立下游代码。

**表 5.1 与图 5.2。** [反例 117](Assumptions.md#table-117)否定表内的两种单调性推断。从 3500 到 4000 个训练样本，分类准确率增加 0.4 个百分点，优于 GD 的比例下降 2.2 个百分点。若允许每项读数有半个末位单位的误差，两个方向均保持。从 1500 到 2000 个训练样本，准确率增加而最小距离由 4.6 米升至 4.8 米。未将路径图用作全局收敛证明，也未据此判断过拟合或因果关系。

**注 5.1、图 5.3 与表 5.2。** [逐项复核](Chapter5Coverage.md#experiment-evidence)区分一次 QP、一次方向 LP 与整次搜索。对给定在线计时证明数值排序，另在给定一次性开销及固定单次成本的模型下证明[总耗时比较条件](../Tests/ExperimentTiming.lean#L26)。未从单次读数推出跨平台速度、安全性或规划优劣。

**表 5.3 与图 5.6–5.8。** 区分首次及增广求解，保留测试准确率的空栏。以 $F$ 记失败样本数、$Q$ 记 QP 调用数。若保留 100000 行、每行满足深度 60 的调用规则且 $F/Q=0.0004$ 精确，则 $Q=2500F$。调用总数界给出 $6000000\le2559F$ 和 $2500F\le6000000$，所以 [`failure_bounds`](../Tests/ExperimentCounts.lean#L55) 得到 $2345\le F\le2400$。[`attainable_iff`](../Tests/ExperimentCounts.lean#L104) 证明仅在这些计数假设下所有 56 个整数均相容。合成行不代表求解器的实际日志。原有 40 和 35–44 的结果对应另一分母假设，[三种口径](Chapter5Coverage.md#failure-counts)各自保留。图示案例及项目模型的定理分别标注，未复现训练或从图片恢复控制序列。

**实现与范围。** 新增 3 个测试模块、16 条具名证明（含一条私有求和引理）。数据为项目对照原书手工录入，Lean 验证输入后的数学推论。使用公开的 [LEARN-140](TheoremIndex.md#learn-140)，本项无新增公开定理。[复核命令与下游示例](LibraryUsage.md#experiment-evidence)已单独编译。

<a id="joint-p3"></a>

## P3-01 至 P3-03 联合验收

相对 `32ce31d`，三项共同新增 1 个主库专题模块、5 个测试模块、1 个独立下游模块、9 条公开定理和反例 116–117。P3-01、P3-02 各节保留完成当时的数据，以下按本次合并范围统计。

| 检查对象 | 本批验收结果 |
| --- | --- |
| 编号与源码 | 883 条公开定理与引理均通过索引、总入口可见性和历史检查。保留原 874 条公开声明，新增 LEARN-261 至 LEARN-269。 |
| 全库构建与公理 | `lake build`、`lake build Checks`、`lake test` 通过。公理审计覆盖 484 个模块和 11,167 个声明（含自动生成）。 |
| 结构与下游 | 154 个专题模块、234 条直接依赖、73 个总入口直接导入。独立下游采用本地路径，构建及内核回放覆盖 36 个模块。 |
| 章节与反例 | 第 5 章 304 个在用编号与 304 条来源，反例清单累计 117 项。 |
| 链接与回归 | 17 份文档通过章节覆盖、声明行、架构与路线检查。九组故障及 304 个编号的逐项双删均检出，恢复后零错误。9 项证据回归、13 项发布脚本测试通过。 |
| 内核回放 | 逐名比对 `leanchecker --verbose` 日志，主库含总入口 155 个、案例 82 个、测试 247 个、独立下游 36 个，共 520 个模块全部通过，无重复或漏项。 |
| 新增证明复核 | 三项 P3 新增 51 条具名证明，其中主库 9 条、测试 37 条、下游 5 条。单独运行 `#print axioms`，依赖均限于 `propext`、`Classical.choice`、`Quot.sound`。 |

**保留与复核。** P3-02 验收时的 520 个 Lean 文件在本项均逐字节保留。本项只新增 3 个测试模块并补充文档。重新从参考书提取表 5.1 的八列与 GD 基准、表 5.2 的三个计时值和表 5.3 的五行数字，与 Lean 录入值及文档逐项一致。

**关闭范围。** 本批对应第 5 章初审的最后三项整改。至此 P1 为 4/4、P2 为 10/10、P3 为 3/3，共 17/17。各分项中的同步安排保留当时记录。该批提交时项目版本仍为 `0.4.0`。

<a id="final-review"></a>

## 第 5 章最终复审与 v0.5.0 正式发布

[最终复审报告](第5章_最终复审与版本发布条件核查_9a9d00c.pdf)核查了 [`9a9d00c`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/9a9d00c78ce0a5682b7bbe96e141c13878a6cefd)，确认初审 17/17 项可关闭。下表单独记录最终复审的 7 项 P3 和两项版本准备。复审报告保留当时的结论和行号，修订后的说明以对应条目为准。

| 编号 | 处理结果与复核依据 |
| --- | --- |
| F3-01 | [采样评分](Chapter5Coverage.md#score-evidence)和 [LEARN-263](TheoremIndex.md#learn-263) 限定为指定行更早各拍严格为正，合法前缀另证。七次核的 [Lean 证明](../Examples/RobotLearning.lean#L148)固定第二参数后给出第一参数的连续一阶可微性。 |
| F3-02 | [LEARN-166](TheoremIndex.md#learn-166) 区分邻域上的实现和参考点的可微性。[LEARN-174](TheoremIndex.md#learn-174) 明确[参数与时间的联合窗口](../ILeanSafeAutonomyCBF/Learning/TransverseEvent.lean#L31)内部条件。 |
| F3-03 | [LEARN-158](TheoremIndex.md#learn-158) 补齐段下标和终点见证范围。[SD-048](TheoremIndex.md#sd-048) 明确[正步长、非负制动与精确递推](../ILeanSafeAutonomyCBF/SampledData/BrakingLoss.lean#L26)。 |
| F3-04 | [LEARN-234](TheoremIndex.md#learn-234) 和[下游说明](LibraryUsage.md#feedback-rounds)区分拟合见证与划分覆盖。[LEARN-243](TheoremIndex.md#learn-243) 和[平移说明](Chapter5Coverage.md#translated-replay)区分分类分数符号与输入约束。 |
| F3-05 | [反例 97](Assumptions.md#horizon-97) 加强版在索引 55 处速度等于 1.5。两种制动力度的最小松弛均为零，最优输入由加速度平方代价区分。见[取优证明](../Examples/RobotDiskPolicy.lean#L26)。 |
| F3-06 | [架构说明](Architecture.md#modules)移除第 5.1 节过时的模块数量，表内保留含 `ScoreEvidence` 的六个模块。复查实际导入图，历史批次统计保持原样。 |
| F3-07 | [Git 属性](../.gitattributes)将 PDF 按二进制处理。对比 `v0.4.0` 至复审基线的文本差异，原先来自初审 PDF 的 516 处空白提示消失。两份报告内容均保持不变。[文档回归测试](../scripts/test_evidence.py)同步复制属性文件，在隔离目录中核对链接。 |
| V-01 | [Lake 项目版本](../lakefile.toml)为 `0.5.0`。不更改 Lean 源码、工具链、依赖锁、[章节登记](TheoremChapters.tsv)或[编号历史](TheoremHistory.tsv)。 |
| V-02 | [版本记录](../CHANGELOG.md)新增唯一的 `v0.5.0 · 2026-12-24` 条目，汇总第 5 章新增结果、适用条件、反例与复审修订。 |

**验证范围。** 主库含总入口 155 个模块，示例 82 个，测试 247 个，独立下游 36 个。复审快照已有 883 条公开定理与引理和 117 个编号反例。本次调整说明、Git 属性、测试使用的文件清单与版本信息，并归档报告。[PR #51](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/51) 合并后，主分支 CI、只读发布预检及标签 CI 均已通过。

**正式发布。** [`v0.5.0`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/releases/tag/v0.5.0) 指向 [`1b80410`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/1b80410d2423545b8bee7b10859a8435a62dcf09)。按正式标签拉取的[独立下游](Release.md#v0-5-0)核对了 883 条公开声明并完成 36 个模块的内核重放。

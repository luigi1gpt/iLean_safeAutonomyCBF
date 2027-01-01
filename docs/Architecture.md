# CBF 理论库的数学依赖与 Lean 4 文件组织方案

[查看当前进度](../README.md#形式化路线) · [按原书逐项验收](BookMap.md) · [数学假设与反例](Assumptions.md)　本文的七个阶段按数学依赖划分。路线表按原书编号列出研究任务，每项注明所属的架构阶段。

**[第 8.2.3.2 节 · 开发版](Chapter8Coverage.md#degree8232)**　主库共 [305 个专题模块](#modules)、482 条项目内直接依赖、[1832 条公开定理与引理](TheoremIndex.md)，总入口直接公开导入 165 个模块。`Recovery.Authority` 处理实际受扰导数与输入能力，`Recovery.FiniteTime` 导出分段恢复和时限结论。见[定理边界](Chapter8Coverage.md#finite8232)及[下游用法](LibraryUsage.md#high-recovery)。

**[第 7 章最终复审](Chapter7Remediation.md#final-review) · [v0.7.0 正式版](Release.md#v0-7-0)**　主库有 269 个专题模块、419 条项目内直接依赖，总入口直接公开导入 150 个模块。相对 [`8838bfb`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/8838bfba1dafa26734e6f10ae37f4708d8a72ab6) 保留全部 Lean 模块与导入关系。辅助证据的[用途核验](TheoremAdmission.md#case-sources)在文档检查阶段执行。

**[第 7 章 P3 联合验收](Chapter7Remediation.md#p3-joint) · [P3-03](Chapter7Remediation.md#p3-03) · [P3-02](Chapter7Remediation.md#p3-02) · [P3-01](Chapter7Remediation.md#p3-01) · [P2 联合验收](Chapter7Remediation.md#p2-final)**　[单段安全](Chapter7Coverage.md#hold-domains)和[事件决策](Chapter7Coverage.md#program721)沿用现有接口，回归用例保留在独立下游。当时主库共 [269 个专题模块](#modules)、419 条项目内直接依赖、[1592 条公开定理与引理](TheoremIndex.md)，其中第 7 章占 436 条。[低速阻力与鲁棒力界](TheoremIndex.md#speed-floor)新增 30 条结论。[扰动路径与切换](TheoremIndex.md#gap-jump)新增 23 条结论。[高阶证书与共同自车](TheoremIndex.md#shared-ego)新增 18 条结论。[符号事件重启](TheoremIndex.md#sign-restart)新增 14 条结论。[规范递推与严格改善](TheoremIndex.md#highest-tower)新增 13 条结论。[采样监测与提前触发](TheoremIndex.md#sample-guard)新增 18 条结论。`EventDriven.RateDwell` 新增 [9 条结论](TheoremIndex.md#rate-dwell)。反例已登记至 [168](Assumptions.md#rest-168)。保留 [P2-04 的漂移更新判据](Chapter7Remediation.md#p2-04)、[P2-03 的最优性迁移](Chapter7Remediation.md#p2-03)、[P2-02 的模型导数判据](Chapter7Remediation.md#p2-02)、[P2-01 的受限输入判据](Chapter7Remediation.md#p2-01)与[四项 P1](Chapter7Remediation.md#p1-joint)。

**[v0.6.0 正式版](Release.md#v0-6-0) · [第 6 章](Chapter6Coverage.md)**　发布时主库共 [198 个专题模块](Release.md#v0-6-0)、305 条项目内直接依赖、[1156 条公开定理与引理](TheoremIndex.md)。[反例清单](Assumptions.md#pacbf-118)共 144 项。另列 16 个规划模块。第 6 章以 `v0.5.0` 为稳定基线，已覆盖[带权比较、选权、PACBF、逐步可行性与 ACC 鲁棒安全](#pacbf)，并新增 [RACBF 双链安全、输入消元、跟踪、优化与鲁棒保持](#racbf)、[两种自适应方法的比较](#compare632)和[二阶 RACBF-ACC](#acc633)。

**[v0.5.0 正式版](Release.md#v0-5-0) · [第 5 章最终复审](Chapter5Remediation.md#final-review)**　保持 `9a9d00c` 的 Lean 模块和导入关系。[章节归属](TheoremAdmission.md#chapter-membership)独立于索引来源和章节回链。该版主库共 [154 个专题模块](#migration)、234 条项目内直接依赖、[883 条公开定理与引理](TheoremIndex.md)。[反例清单](Assumptions.md#table-117)共 117 项。[实验数据的条件推论](#experiment-evidence)单列在测试层。[采样评分](#score-evidence)区分试验、逐点求解与保持段执行。[制动损失](#braking-loss)比较等长回放的位移和加速度投入。[双盘约束](#opposed-rows)给出分别可行与联合不可行的精确条件。[平移迁移](#translated-replay)区分初筛、增广决策与最优回放。[两轮反馈](#feedback-rounds)划分批次停止与部署域保证。发布时另列 20 个规划模块。[Learning.ReplayChoice](#replay-choice) 复用完整窗口和常输入解唯一性。[Learning.RegularDepth](#regular-depth) 比较单步与完整判定。[Learning.StoppingRate](#stopping-rate) 给出失败率换算与停止保证。[Learning.AugmentedHold](#augmented-hold) 给出增广最优保持的递归可行性与采样间安全证书。[首次激活评分](#score-derivative)区分网格上的索引稳定与连续事件的横截条件。[算法 1](#search-priority)区分回放诊断、停止优先级与回退复验。[逐层正则性](#power-regularity)给出幂增益的光滑条件及沿解的导数判据。[全局解与重启](#global-restarts)区分域内存在、沿解保持和逐时计划。[连续分类](#continuous-labels)给出接受域的闭性要求与精确分数的构造。[多行计划](#joint-restarts)连接物理约束、经典 OCP 与固定时域重启。

**[v0.4.0](Release.md#v0-4-0) · 2026-12-19**　第 4 章可行性保证以 `v0.3.0` 为开发基线，初审报告检查点为 `836dd73`。[最终复审及修订](Chapter4Remediation.md#final-review)完成后，以 `2027c3f` 发布。[路线 9](BookMap.md#step-9)完成 3/3 项，[审查整改](Chapter4Remediation.md)完成 15/15 项。[P1-01](Chapter4Coverage.md#classical-candidate) 在原有三个模块内新增经典候选证书及四条公开定理。[P1-02](Chapter4Coverage.md#realized-input) 在 `Synthesis.DirectResidual`、`Synthesis.FeasibilityQP` 中加入增广问题整段可行性和四条公开定理。[P1-03](Chapter4Coverage.md#optimal-holds) 在 `SampledData.IntervalSafety` 中补充由逐段解构造完整执行的公开定理。[P2-01](Chapter4Coverage.md#candidate-domain) 新增一个专题模块和 15 条公开结果。[P2-02](Chapter4Coverage.md#lower-bound) 新增一个专题模块和 9 条公开结果。[P2-03](Chapter4Coverage.md#certified-hold) 新增三个专题模块和 12 条公开结果。[P2-04](Chapter4Coverage.md#hold-endpoint) 新增三个专题模块和 11 条公开结果。[P2-05](Chapter4Coverage.md#direct-residual) 新增一个专题模块和 10 条公开结果。[P2-06](Chapter4Coverage.md#acc-certificate) 新增一个专题模块和 6 条公开结果。[P2-07](Chapter4Coverage.md#optimal-target) 新增一个专题模块和 6 条公开结果。[P2-08](Chapter4Coverage.md#stopping-hold) 新增一个专题模块和 4 条公开结果。[P2-09](Chapter4Coverage.md#acc-cost) 新增两个专题模块和 9 条公开结果。[P3-01](Chapter4Coverage.md#finite-horizon) 新增一个专题模块和 5 条公开结果。[P3-02](Chapter4Coverage.md#acc-units) 在车辆案例层增加一个示例模块和两个测试模块。[P3-03](Chapter4Remediation.md#p3-03) 接入来源回链、声明位置与实际依赖检查。该标签的主库共 [116 个专题模块](#migration)、184 条项目内直接依赖、[579 条公开定理与引理](TheoremIndex.md)。[反例清单](Assumptions.md)共 81 项。[附录](#modules)另列 22 个规划模块。

**[v0.3.0](Release.md#v0-3-0) · 2026-12-18**　[路线 8](BookMap.md#step-8)已完成 7/7 项，覆盖[定义 3.1 · 相对阶](#relative-degree)、[定义 3.2 · HOBF](#hobf)、[定义 3.3 · HOCBF](#hocbf)、[第 3.3 节 ACC](#acc)、[定义 3.4–3.5 · 分通道相对阶和 iHOCBF](#ihocbf)与[第 3.5 节 · 高阶 QP、采样间安全和机器人案例](#hocbf-qp)。定理 3.1–3.3 均有条件证明。第 3.5 节新增 3 个专题模块、33 条公开定理与引理。[P1-02](Chapter3Remediation.md#p1-02) 为定义 3.5 增加[直达通道保留条件](#direct-channels)及 7 条公开定理。[P1-03](Chapter3Remediation.md#p1-03) 补充[二阶直达系数](#direct-coefficient)的 9 条公开定理。[P2-01](Chapter3Remediation.md#p2-01) 增补[有限段保持、解延拓与安全解存在性](#continuation)的 14 条公开定理。[P2-02](Chapter3Remediation.md#p2-02) 在[定理 3.2 的沿解条件](#book-inputs-from)中新增一个定义和两条公开定理。[P2-03](Chapter3Remediation.md#p2-03-evidence) 用两个模块、13 条公开定理区分[物理输入与完整辅助状态有界](#auxiliary-boundedness)。[P2-04](Chapter3Remediation.md#p2-04) 新增 3 个模块、11 条公开定理，处理[正阶输出提取与时间覆盖下的执行投影](#covered-projection)。[P2-05](Chapter3Remediation.md#p2-05) 为[标量区间投影与采样对照](#scalar-projection)新增 1 个模块、2 条公开定理。[P2-06](Chapter3Remediation.md#p2-06-evidence) 的[机器人保持段验证](#robot-effort-55)限定在测试层。[P2-07](Chapter3Remediation.md#p2-07-evidence) 的[对称性与目标不可达性](#robot-symmetry)由示例和测试承载。[P2-08](Chapter3Remediation.md#p2-08-evidence) 在案例层补充[ACC 正速度域](#acc-speed)。[P2-09](Chapter3Remediation.md#p2-09-evidence) 在库内与下游[独立调用三条定理](#integral-witnesses)。[P2-10](Chapter3Remediation.md#p2-10-evidence) 新增[初值增益与严格保持](#strict-initial)两个模块和 11 条公开定理。[P3-02](Chapter3Remediation.md#p3-02-evidence) 在原有模块中补充[方向族与最大元见证](#channel-family)的 4 条公开定理。该标签包含 81 个专题模块、125 条项目内直接依赖和 382 条公开定理与引理。

**版本沿革**　第一阶段的 14 个专题模块已随 `v0.1.0` 发布。[`v0.2.0`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/releases/tag/v0.2.0) 发布了第二阶段新增的 31 个模块，其中包括[式 (2.6) 的正则边界充要条件](Assumptions.md#nagumo)和[有限分段 OCP](#piecewise)。[路线 7 · 第 2.5 节](BookMap.md#step-7)已完成 5/5，包括点态联合可行性、[有限时域问题](#ocp)、[逐点优化](#pointwise)、[可行反馈安全](#feedback)与[松弛 CLF 估计](#relaxed)，以及[区间不变性](#interval)与[采样执行](#sampled)。`v0.2.0` 共包含 45 个专题模块和 155 条公开定理与引理。[v0.3.0](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/releases/tag/v0.3.0) 新增 36 个专题模块和 227 条公开定理与引理，保留第 2 章的公开接口与编号。[v0.4.0](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/releases/tag/v0.4.0) 新增 35 个专题模块和 197 条公开定理与引理，保留前一版本全部 382 个编号。[v0.5.0](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/releases/tag/v0.5.0) 新增 38 个专题模块和 304 条公开定理与引理。总入口的直接公开导入从 51 个增至 73 个，保留 `v0.4.0` 的 579 个编号。[v0.6.0](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/releases/tag/v0.6.0) 新增 44 个专题模块和 273 条公开定理与引理。总入口的直接公开导入从 73 个增至 104 个，保留 `v0.5.0` 的 883 个编号及类型指纹。[v0.7.0](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/releases/tag/v0.7.0) 新增 71 个专题模块，其中 `EventDriven` 66 个、`Dynamics` 4 个、`Robust` 1 个。新增 436 条公开定理与引理，总入口的直接公开导入从 104 个增至 150 个。

**核心决策**　以 Xiao、Cassandras、Belta 的 *Safe Autonomy with Control Barrier Functions: Theory and Applications* 为阅读主线。Lean 代码按证明实际需要的定义与引理拆分。保留库入口 `ILeanSafeAutonomyCBF` 和命名空间 `SafeAutonomyCBF`。研究人员应当可以只使用高阶不变性证明，无须引入二次规划、机器学习或交通模型。

- [一、全书与理论库](#book)
- [二、依赖图与分支](#layers)
- [三、关键数学接口与检验例](#contracts)
- [四、目标目录](#layout)
- [五、迁移与实施路线](#migration)
- [附录、逐文件依赖清单](#modules)

<a id="book"></a>

## 一、全书与理论库

依据项目中的 `ref/1234978-3-031-27576-0.pdf`，共 228 页。下表按文件中的实际顺序计数，封面算第 1 页。前置材料在 PDF 第 1–18 页，参考文献在第 219–224 页，索引在第 225–228 页。**不同章节的印刷页与 PDF 页偏移不同**，下表用阅读器页码定位。前言第 9–12 页给出原书路线，特别说明第 8 章可以直接接在第 2、3 章之后。

| 章 | PDF 页 | 要提取的数学对象与命题 | 在理论库中的位置 |
|---|---:|---|---|
| 1 自主性与安全 | 19–23 | 式 (1.1)–(1.5) 的区间代价、终端代价、硬约束、软约束与多主体状态 | `Dynamics`、`OptimalControl/Problem`，允许指定时刻与全区间两种约束 |
| 2 控制障碍函数 | 24–35 | 式 (2.6) 的边界判据，定义 2.1–2.4，定理 2.1–2.2，式 (2.17)–(2.20) 的有限时域最优控制与式 (2.21) 的逐点优化 | `Invariance`、`CBF`、`CLF`、`Constraints`、`OptimalControl`、`Optimization`、`Synthesis`、`SampledData`。§2.5 是一节，章内最后一个编号定义为 2.4 |
| 3 高阶控制障碍函数 | 36–46 | 定义 3.1–3.5、定理 3.1–3.3。相对阶、时变交集、HOBF、HOCBF、ACC、多输入、积分型扩展与机器人案例 | `Dynamics` 提供相对阶、通道与增广解，`HOCBF` 处理递推、辅助输入界、完整辅助状态有界性和安全投影。式 (3.21) 的非仿射系统可单独增广。`Optimization` 提供标量区间投影判据，`SampledData` 判定采样时钟覆盖的时间，`Synthesis` 处理高阶 QP、采样间安全和执行投影。ACC、独轮车及混合相对阶的检验模型放在 `Examples` |
| 4 可行性保证 | 47–68 | 定义 4.1–4.3、引理 4.1、定理 4.1–4.5、推论 4.1。罚权、输入盒、可行裕度和候选函数 | §4.1 处理罚权及点态可行性。§4.2 由 `Constraints` 处理共同输入与盒约束，`Feasibility` 处理一阶与高阶行的可行裕度、候选函数、沿解保持与后继条件。`OptimalControl` 表达高阶有限时域问题，`Synthesis` 连接增广逐点问题与有限时域问题。带阻力的 ACC 留在案例层 |
| 5 学习与可行性 | 69–88 | §5.1 的在线 SP1 与离线 SP2、首次激活指标和 FGO。§5.2 的分类区域、定义 5.1–5.2、定理 5.1、增广 QP、训练、泛化与复合障碍 | `Learning/ParameterSearch` 与 `Learning/CertifiedRegion` 分支独立。定义 5.2 由 `Feasibility/Forward` 连接已有不变性与 OCP 接口。`Learning/Horizon` 处理多行联合执行，双圆盘模型放在案例层 |
| 6 自适应 CBF | 89–110 | 定义 6.1–6.2，定理 6.1、6.4 的不变性，定理 6.2–6.3 的严格正性、等价性与可行性 | `Adaptive/PACBF` 与 `Adaptive/RACBF` 并列。自适应 QP 和更强的可行性主张单列 |
| 7 未知动力学下的事件触发 | 111–124 | 已实现[假设 7.1 与式 (7.1)](#model-matching)、[误差、分量触界与重置](#event-hold)、[一阶](#robust-hold)与[高阶](#high-hold)鲁棒约束及定理 7.1、7.2 的单段修正版。[单智能体多段版](#multi-hold)在满足衔接与覆盖条件时给出目标时域安全。[多智能体推广](#multi-agent)按同一物理指令和全局首次时刻证明。[第 7.3 节](#unknown-acc)区分连续事件与带裕量的采样监测 | `Dynamics` 定义共同输入下的两侧轨迹条件，`Robust` 处理系数界，`EventDriven` 分别验证监测、事件决策与实际保持段的安全性。高阶分支复用 `HOCBF.Chain` 的标量递推 |
| 8 分层最优控制 | 125–136 | 自由终止时间、参考规划、软跟踪、硬安全、OCBF、扰动和定义 8.1 的正阶 | `OptimalControl`、`Synthesis/OCBF`、`Recovery`。越界后的恢复与始终安全各有命题 |
| 9 交通网络 | 137–188 | §9.1 汇流、§9.2 环岛、§9.3 多车道无信号交叉口。跟车、冲突车选择、排序、条件切换和终端约束 | `Applications/Traffic` 组合参考规划与实时控制。交通事件更新和第 7 章的误差触发有不同前提 |
| 10 机器人 | 189–218 | §10.1 地面机器人，§10.2 定义 10.1–10.4、定理 10.1 与算法 5，§10.3 四旋翼 | `Specifications/TORQ`、`Geometry/DiskCover` 独立于控制器。三个机器人场景按需组合不同分支 |

文献与案例的作用不同。原书所引 [42]、[71]、[72]、[77]、[78]、[79]、[80] 可作为后续核对原始命题的线索。本次依据为书内正文和项目源代码，未对所引论文另作独立复核。仿真曲线、训练精度和控制器运行时间作为案例记录保存，数学命题仍需在对应假设下证明。

<a id="layers"></a>

## 二、依赖图与分支

保留参考图的层次感。将仿射约束放在基础层旁边，优化与不变性分别发展，最后由控制器构造模块连接。**箭头从提供结论的模块指向使用结论的模块**。例如 `A → B` 表示 `B` 可以导入 `A`。图中只画主要依赖，文件级关系见附录。图的上下位置表示依赖方向，不能当成章节先后。

```mermaid
flowchart BT
  M["Mathlib"]
  F["标量分析<br/>K 类、保号、比较、指数界与极限"]
  D["动力系统<br/>轨迹、延拓、全导数、分通道相对阶、增广"]
  X["约束几何<br/>仿射行、输入盒、单行裕度、公共输入与凸性"]
  B["正则边界、交集与时变集合的前向不变性"]
  Z["一阶 CBF、违反量与集合距离"]
  L["CLF、指数界、松弛与跟踪"]
  H["HOBF、HOCBF 与正阶输出提取"]
  I["iHOCBF<br/>辅助输入界、有限段保持、联合不变性与投影"]
  AD["自适应扩展"]
  R["CBF 与 CLF 的输入极值、仿射约束与松弛"]
  O["有限时域 OCP、OCP-CBF 与可行性"]
  P["逐点优化<br/>最优松弛量、区间投影、解的存在唯一性与二次规划"]
  S["采样、时间覆盖、保持与区间安全"]
  J["保持期间的一阶与高阶约束行、安全性与执行投影"]
  K["第 4.1 节<br/>零罚权、正罚权与加权初值"]
  N["第 4.1 节<br/>HOCBF 末行的精确裕度"]
  V["第 4.2.1 节<br/>一阶可行裕度、候选函数与后继条件"]
  Q["附加硬约束的逐点问题与式 (4.17)"]
  VH["第 4.2.2 节<br/>高阶末行、可行裕度与共同控制"]
  VC["例 4.4<br/>保守辅助障碍、归一化与共同输入"]
  OH["式 (4.27)<br/>高阶有限时域问题与原输出安全"]
  QH["高阶逐点问题、后继可行与多行共同输入"]
  A["CBF-QP、HOCBF-QP、iHOCBF-QP 与 OCBF"]
  G["连续时间反馈<br/>闭环安全、交集与固定目标跟踪"]
  E["第 7.2.1 节<br/>保持段监测与鲁棒约束"]
  ES["定理 7.1 修正版<br/>严格边界条件与单段安全"]
  EP["式 (7.17)<br/>事件决策与固定时长比较"]
  EH["第 7.2.2 节<br/>逐阶误差监测、物理递推与高阶鲁棒行"]
  EHS["定理 7.2 修正版<br/>高阶交集的单段安全"]
  EHP["式 (7.30)<br/>高阶事件决策的可行性与最优解存在性"]
  ED["逐分量裕量与变化率<br/>驻留时间和非 Zeno 条件"]
  EC["单智能体多段安全<br/>有限前缀、时间覆盖和永久保持"]
  W["第 5.1 节<br/>在线 SP1、参数搜索与实际回放"]
  WR["第 5.2.1–5.2.3 节<br/>状态标签与可行域认证"]
  WA["式 (5.22) 与第 5.2.4–5.2.5 节<br/>增广 QP、训练回放与泛化"]
  WR --> WA
  WH["第 5.2.6 节<br/>复合障碍、完整保持段与目标触达"]
  WA -->|反馈回放| WH
  D -->|恒定输入解的唯一性| WH
  T["规则优先级与覆盖几何"]
  Y["按场景组合的交通与机器人应用"]
  M --> F
  M --> D
  M --> X
  M --> T
  D --> B
  F --> Z
  B --> Z
  D --> L
  F --> L
  F --> H
  D --> H
  H --> AD
  D --> AD
  B --> H
  H --> I
  D --> I
  X --> R
  Z --> R
  L --> R
  R --> O
  D --> O
  Z --> O
  X --> O
  M --> P
  X --> P
  X --> A
  D --> S
  B --> S
  S --> J
  H --> J
  I --> J
  J --> Y
  Z --> J
  D --> K
  H --> K
  X --> N
  A -->|HOCBFQP| N
  X --> V
  R --> V
  Z --> V
  D --> V
  V --> Q
  A -->|CBFQP| Q
  Q --> Y
  H --> VH
  V --> VH
  VH --> VC
  VC --> Y
  VH --> OH
  O --> OH
  OH --> QH
  A -->|HOCBFQPGeometry| QH
  Q --> QH
  V -->|Recursive| QH
  QH --> Y
  P --> A
  O --> A
  B --> A
  Z --> A
  L --> A
  H --> A
  I --> A
  S --> A
  A --> G
  Z --> G
  B --> G
  L --> G
  O --> G
  D -->|共同输入与误差| E
  M -->|带符号的输入项下界| E
  E --> ES
  B -->|右侧局部保持| ES
  E --> EP
  L --> EP
  P --> EP
  X --> EP
  E -->|保持段与系数界| EH
  EH --> EHS
  H -->|标量递推| EHS
  B -->|右侧局部保持| EHS
  EH -->|式 7.29| EHP
  EP -->|决策与松弛| EHP
  E --> ED
  EH --> ED
  S --> ED
  ED -->|时间覆盖| EC
  S -->|前缀拼接| EC
  ES --> EC
  EHS -->|重置后低层初值| EC
  O --> WR
  B --> WR
  W -->|在线问题| WR
  H --> WR
  A --> W
  J --> W
  F --> W
  X --> W
  A --> Y
  H --> Y
  W --> Y
  WR --> Y
  WA --> Y
  WH --> Y
  T --> Y
```

上图是多条路线的合并。`CBFQP` 可以独立于高阶定理使用，`HOCBFQP` 把高阶递推的末级行接入逐点决策。第 6、7 章的理论可以分别用 ACC 验证，不要求第 9、10 章的每个场景都使用它们。连续时间反馈分支可分别使用 `FeedbackSafety` 和 `FeedbackTracking`。采样分支将分段解与控制证书分开。时间覆盖、端点衔接和区间安全性足以完成拼接。`HeldCBF` 处理一阶约束，`HeldSafety` 处理时变高阶交集和辅助界。两个模块均允许调用者自行提供沿保持段的行约束证明。`HeldProjection` 将 `HeldSafety` 与 `Coverage` 的结论结合，给出[覆盖时刻所在段的投影方程与安全结论](#covered-projection)。

### 两张参考图如何落地

1. **保留基础控制的两条证明路线**。一阶 CBF 的前向不变性证明调用正则边界判据，CLF 的指数稳定性证明调用标量指数估计。二者共享动力系统、Lie 导数和轨迹，彼此不导入。[违反量估计](#violation)也复用标量指数估计。
2. **把定义和证明按对象拆开**。普通的标量分析归入 `Foundations`。现有 `S.lieF`、`S.lieG` 的类型依赖 `ControlAffineSystem`，因此放在 `Dynamics/LieDerivative`。将来若提取与系统无关的方向导数，只把那个通用版本放到底层。
3. **区分不变性判据与其控制应用**。`Invariance/RegularBoundary` 给出正则边界充分条件，`Invariance/Nagumo` 结合区间与半轴解，证明必要性以及自治场、时变场的充要条件。两者均针对固定的光滑超水平集，不含一般闭集切锥判据。
4. **拆开优化与可行性**。输入盒与半空间的交集无需控制理论。最优解的存在和性质属于优化。沿轨迹保持可行、一步后仍可行属于控制问题。`Synthesis` 只负责把具体约束、控制选择和执行前提连起来。
5. **按用途组织案例**。短小的模型及回归例放在 `Examples` 和 `Tests`。跨模块的完整场景放入 `Applications`。理论内核不导入这些目录。新理论按真实使用者拆分，避免预建空模块。

<a id="contracts"></a>

## 三、关键数学接口与检验例

### 1. 先定义解，再证明解的性质

- 用 `IsSolutionOn` 表达给定时间区间内的解。保留 `IsSolutionFrom F x t₀` 与 `IsSolution F x`，维持以零为起点时已有的定义等价。有限闭区间端点取区间内的单侧导数。
- 将安全和稳定统一表述为对**已有解**的条件命题。要推出“每个初值存在一条全局安全解”，再加入 `IsForwardComplete` 或相应的存在性定理。对时变集合显式写出 $x(t_0)\in C(t_0)$ 和 $x(t)\in C(t)$。
- 每个时段可采用不同控制输入。[区间不变性与拼接](#interval)说明何时可拼接安全性。
- 现有系统保留固定闭输入集 `S.inputs`。时变或状态相关限制增加一个外部集合族 $U(t,x)$，统一取与 `S.inputs` 的交。若将来加入时变动力学，优先从一般的 $F(t,x)$ 解出发，给自治系统提供特例，避免扩大旧定义的字段。

<a id="attainment"></a>

#### 极值条件与实际输入（已实现）

[Constraints.Attainment](../ILeanSafeAutonomyCBF/Constraints/Attainment.lean) 仅导入项目中的 `CBF.Basic` 和 `CLF.Basic`，不依赖输入盒、目标函数或最优控制问题。固定状态后，两行都关于输入连续。紧性在此用来取到极值，得到满足相应约束的输入和 `IsMaxOn` 或 `IsMinOn` 证明。

[CBF-011](TheoremIndex.md#cbf-011) 要求给定安全状态，[CLF-005](TheoremIndex.md#clf-005) 适用于任意状态。二者都不要求输入集为凸集。联合可行性和反馈正则性在后续模块中另行处理。仅假设输入集闭时，见[反例二十八、二十九](Assumptions.md#unattained-cbf)。

<a id="violation"></a>

#### 集外初值与安全集距离（已实现）

[CBF.Violation](../ILeanSafeAutonomyCBF/CBF/Violation.lean) 直接依赖 `Foundations.ExponentialBound` 和 `Invariance.Basic`。前者提供沿轨迹的积分因子估计，后者定义 `safeSet`。式 (2.9) 的标量条件可直接从 $b\circ x$ 和它的导数给出，无需构造控制仿射系统或 CBF 证书。

[CBF-007](TheoremIndex.md#cbf-007) 对有符号函数 $-b$ 建立估计后取正部。[CBF-008](TheoremIndex.md#cbf-008) 在衰减率为正时得到违反量趋零。随后可另选[误差界](TheoremIndex.md#cbf-009)或[紧集条件](TheoremIndex.md#cbf-010)推出集合距离趋零。这两个比较定理只使用违反量的极限，因而也适用于其他衰减律。推论的适用范围与[有限时间进入](Assumptions.md#asymptotic-entry)分开记录。

<a id="interval"></a>

#### 任意起点的区间不变性与拼接（已实现）

[区间模块](../ILeanSafeAutonomyCBF/Invariance/Interval.lean)沿用[轨迹模块](../ILeanSafeAutonomyCBF/Dynamics/Trajectory.lean)的区间内导数。给定向量场 $F$ 和固定集合 $C$，下列两个谓词都量化时间域上的**每条解**。

- `IsForwardInvariantOn F C a b` 考虑区间 $[a,b]$，其中 $a\le b$。若 $x$ 在 $[a,b]$ 上满足解方程且 $x(a)\in C$，则所有 $t\in[a,b]$ 都有 $x(t)\in C$。退化区间 $a=b$ 只需初值条件。对同一向量场的两个相邻区间，`IsForwardInvariantOn.trans` 将两个不变性结论合并。
- `IsForwardInvariantFrom F C a` 要求从 $a$ 出发、定义在 $[a,\infty)$ 上的解在初值安全时始终安全。取 $a=0$ 与原有的 `IsForwardInvariant` 等价。

**限制与延拓。** 若从 $a$ 开始的每个有限区间都满足不变性，便可把半轴解限制到待查询时刻，得到半轴上的结论。反向使用 `IsForwardInvariantFrom.on_of_extension` 时须另给出延拓证明，要求每条安全初值的区间解都能延拓到半轴且在原区间上一致。对于一条给定的安全解，`restrict_solution` 可把解与安全性限制到子区间。该结论只涉及原解，不能用来判定从较晚时刻任意安全状态出发的所有解。

**标量判据。** [`nonneg_of_deriv_nonneg_of_neg_on`](../ILeanSafeAutonomyCBF/Foundations/Nonnegative.lean)把式 (2.20) 用到的保号引理推广到 $[a,b]$。若 $y(a)\ge0$，且整个区间内凡是 $y(s)<0$ 都有 $y'(s)\ge0$，则 $y$ 在该区间上非负。原引理保留为 $a=0$ 的特例。将 $y$ 取为每段轨迹上的障碍函数值后，可按[采样时刻](#sampled)逐段验证安全性。

<a id="continuation"></a>

#### 有限段保持、解延拓与安全解存在性（P2-01）

定理 3.1–3.3 的条件版使用同一套时间域约定。若某个初值没有半轴解，关于该初值所有半轴解的蕴含式仍成立。以下模块把每条解的保持性质与指定初值的存在性分开验证。

```mermaid
flowchart LR
  T["Dynamics.Trajectory"] --> C["Dynamics.Continuation"]
  C --> G["Dynamics.GlobalExistence"]
  C --> L["Dynamics.LocalGrowth"]
  C --> S["Invariance.SafeExistence"]
  V["Invariance.TimeVarying"] --> S
```

| 需要的结论 | 核对条件与调用方式 |
| --- | --- |
| 已知有限段解保持安全 | 定理 3.1、3.2 复用 `mem_on`。定理 3.3 的[有限段接口](../ILeanSafeAutonomyCBF/HOCBF/Interval.lean)在给定的增广解上检查联合初值、主链与辅助链保号条件，以及段内每一时刻的实际联合决策。区间起点可以晚于证书起点。 |
| 指定初值存在安全解 | [时变安全解](../ILeanSafeAutonomyCBF/Invariance/SafeExistence.lean)将半轴不变性、$z\in C(a)$ 和 `HasSolutionFrom F a z` 合用，得到一条满足 $x(a)=z$ 且全程留在 $C(t)$ 内的解。仅知另一个安全初值有解，不能给出所求解。 |
| 延拓原有的解 | 对 $a\le d$，[延拓判据](../ILeanSafeAutonomyCBF/Dynamics/Continuation.lean)证明，给定解 $x$ 在 $[a,d]$ 上可原样延拓到半轴，当且仅当同一向量场从 $(d,x(d))$ 有半轴解。拼接只需两解在公共部分相等，无需唯一性。 |

**两类不变性的关系。** 每个有限段上的时变不变性蕴含对已有半轴解的不变性。反向只需能从每个安全起点解的实际端点继续求解，无须预先假设端点安全。若对全部 $d\ge a$ 有 `IsForwardCompleteFrom F d`，两类不变性等价。只在 $a$ 具有前向完备性时，不能直接把该条件用于较晚的端点。

**前向完备的充分条件。** 若任意 $t\ge a$、任意初态都能求出同样长度 $\delta>0$ 的解段，逐段拼接可覆盖整个半轴。[全局存在定理](../ILeanSafeAutonomyCBF/Dynamics/GlobalExistence.lean)在完备实赋范空间上给出一种具体保证。要求每个固定状态处的向量场对时间连续，且所有 $t\ge a$ 共用状态方向的全局 Lipschitz 常数 $K$。取 $\delta=1/(K+1)$，从 $(t,z)$ 出发时可用半径 $1+\max_{s\in[t,t+\delta]}\lVert F(s,z)\rVert$ 的闭球应用 Picard–Lindelöf 定理。球半径可以逐段改变。该结论保证解存在，使用安全结论仍需要相应的初值与控制条件。

### 2. 一阶安全、稳定与控制器选择

对给定状态单独定义输入集合，再证明某个控制器的值落在集合中。现有 `safeInputs`、`clfInputs` 正好是这一接口的起点。保留 `IsCBFWith` 和 `IsCLFWith` 的固定见证。跨定理复用时不能悄悄改变 $\alpha$ 或 $c_3$。

| 命题 | 还要证明什么 |
|---|---|
| 上确界非负或下确界非正 | [紧集上的极值](#attainment)可以给出满足单行的输入。闭性本身不足，也可直接给出合格输入 |
| 每一条约束各自可行 | 同一个输入是否满足所有硬约束。见[联合可行性反例](#joint) |
| 对每个状态存在可行输入 | 被使用的控制律是否实际选中可行输入，以及是否满足所用闭环定理的正则性 |
| 控制律满足安全条件 | 所需的解是否存在并覆盖目标时域，所给初值是否落在定理规定的集合中 |
| 求得一个可行点 | 目标值是否最小、是否有最小点、选择是否唯一及其参数依赖性分别处理 |

定理 2.1 现有证明用 $L_gb\ne0$ 推出边界上有一个使 $Db$ 增大的方向，再验证闭环在零水平集向内或相切。只在某条轨迹尚安全时检查约束会遭遇 `path_only_counterexample`。定理 2.2 沿给定解在整个区间检查实际下降条件，单有下确界条件会遭遇 `inf_only_counterexample`。两个反例是不同量词错误的回归测试。

#### 同一闭环的交集（已实现）

式 (2.11) 中的状态域 $X$ 由应用指定。[INV-017](TheoremIndex.md#inv-017) 从 $C$ 不变和 $C\subseteq X$ 得到从 $C$ 出发的解满足状态约束。保留环境空间上的动力学，便于对同一个闭环检查不同的约束集并构造[越界反例](Assumptions.md#state-domain)。

[交集模块](../ILeanSafeAutonomyCBF/Invariance/Intersection.lean)证明，固定同一个 $F$，若每个 $C_i$ 都对 $F$ 前向不变，则 $\bigcap_i C_i$ 也前向不变。证明只需对同一条解调用各集合的结论。允许任意指标族，包括空族。

[`forwardInvariant_iInter_of_feasibleFeedback`](../ILeanSafeAutonomyCBF/Synthesis/FeedbackSafety.lean) 逐个应用定理 2.1。在同一个系统上，要求同一反馈 $k$ 对每个 $C_i$ 内的所有状态都选取可行决策。各约束可使用不同的松弛函数。仅在交集上同时满足多条 CBF 不等式时，仍需独立的几何条件与证明。[二维反例](Assumptions.md#intersection)中，交集只有原点，控制器在该点满足两条约束，轨迹仍立即越界。

<a id="relaxed"></a>

#### 松弛下降估计与固定目标跟踪（已实现）

[`RelaxedAlong`](../ILeanSafeAutonomyCBF/CLF/Relaxed.lean) 在同一个时间集 $I$ 上记录 $V\in C^1$、$c>0$、闭环解、实际输入的允许性和松弛下降式。对控制输入只要求沿解满足上述条件，无须假设定义 2.4 的全局下确界条件。见[有界输入反例](Assumptions.md#relaxation)，同一点上的松弛约束可行，硬下降条件却可能无法满足。

取 $a\le t$ 和 $[a,t]\subseteq I$，令 $v(s)=V(x(s))$，链式法则给出

$$
v'(s)+c\,v(s)\le\delta(s),\qquad s\in[a,t].
$$

**有限区间估计。** 若这一段上 $\delta(s)\le D$，则[标量比较引理](../ILeanSafeAutonomyCBF/Foundations/RelaxedBound.lean)对 $v-D/c$ 使用积分因子。端点采用区间内导数。对 $\Delta=t-a\ge0$，得到

$$
v(t)\le e^{-c\Delta}v(a)+\frac{D}{c}\bigl(1-e^{-c\Delta}\bigr).
$$

改用新起点 $a'$ 时，要核对 $a'\le t$、$[a',t]\subseteq I$ 以及新段上每个时刻的松弛上界。仅有区间包含关系不能排除[反向空区间](Assumptions.md#time-order)。此步允许任意实数上界 $D$，不要求 $\delta$ 连续或非负。若已验证定义 2.4 并沿解选取硬下降输入，`IsCLFWith.relaxedAlong_zero` 提供 $\delta=0$ 的实例。取 $D=0$ 可恢复定理 2.2 的函数值估计。若 $c_1,c_2>0$，在终点有 $c_1\lVert x(t)-K\rVert^2\le v(t)$，在起点有 $v(a)\le c_2\lVert x(a)-K\rVert^2$，零松弛时还得到

$$
\lVert x(t)-K\rVert\le\sqrt{c_2/c_1}\,e^{-c\Delta/2}\lVert x(a)-K\rVert.
$$

**半轴上的跟踪。** 对固定目标 $K$，[跟踪模块](../ILeanSafeAutonomyCBF/CLF/Tracking.lean)将上述估计接入[误差极限引理](../ILeanSafeAutonomyCBF/Foundations/TrackingBound.lean)。假定在 $[a,\infty)$ 有解且沿解始终有上述二次下界。

- 若 $\delta(s)\le D$ 且 $D\ge0$，则对任意 $R>\sqrt{D/(c c_1)}$，误差最终持续满足 $\lVert x(t)-K\rVert\le R$，并有 $\limsup_{t\to\infty}\lVert x(t)-K\rVert\le\sqrt{D/(c c_1)}$。并未声称在有限时间内进入恰好取该半径的闭球。
- 若 $\delta(t)\to0$，对任意给定正容差，取足够晚的起点，使此后的松弛上界足够小。重启比较估计，结合 $v\ge0$ 得 $v(t)\to0$。二次下界再给出 $x(t)\to K$。证明无需全时域统一的松弛上界。

**二次界的来源。** 对式 (2.20) 的候选函数 $V(z)=B(z-K,z-K)$，[`exists_quadratic_bounds`](../ILeanSafeAutonomyCBF/OptimalControl/QuadraticBounds.lean)在有限维状态空间上从连续双线性型的正定性取得统一的 $c_1,c_2>0$。非平凡空间的证明在紧单位球面上取极值，再按误差范数缩放。零维情形单独处理。在一般赋范空间复用跟踪估计时，调用方可以直接给出所需的二次界。

**时变参考留待后续。** 若目标为可微的 $K(t)$ 且候选函数为 $V(t,e)$，需要对 $\partial_t V+D_eV\,(F(t,x)-\dot K(t))$ 核实下降式。常目标跟踪定理未覆盖这一项。

### 3. 相对阶与高阶不变性

<a id="relative-degree"></a>

#### 定义 3.1 · 状态输出的相对阶（已实现）

[全导数模块](../ILeanSafeAutonomyCBF/Dynamics/TotalDerivative.lean)将时变输出沿向量场 $F$ 的全导数定义为 $Db(t,x)(1,F(t,x))$。在联合可微的点，它等于 $\partial_t b+D_x b\,F$。沿给定解，链式法则给出时间域内的导数，包括区间端点的单侧导数。对式 (2.11) 的状态输出 $b(x)$，沿闭环解得到 $L_f b+L_g b\,u$，其中 $u=k(t,x(t))$。

[相对阶模块](../ILeanSafeAutonomyCBF/Dynamics/RelativeDegree.lean)处理原书定义 3.1（印刷第 20 页，PDF 第 37 页）的状态输出。记 $b_0=b$、$b_{i+1}=L_f b_i$。在非空区域 $D$ 上，`S.HasRelativeDegreeOn b D m` 要求 $m>0$，每个 $b_i$（$0\le i<m$）在 $D$ 的每一点可微，且对每个 $x\in D$ 都有

$$
L_g b_i(x)=0\quad(0\le i<m-1),\qquad L_g b_{m-1}(x)\ne 0.
$$

可微性在整个状态空间的意义下判定，避免借用 `fderiv` 在不可微点的默认值。末行非零指它作为输入空间上的线性映射非零，等价于仿射表达式能区分该空间中的两个输入。这一结论未要求这两个输入都属于 `S.inputs`。证书可以限制到任意非空子集，两个区域只要有公共点，证书给出的阶数就相同。

**从结构到沿解导数**　若给定解在 $t\in T$ 时满足 $x(t)\in D$，可直接对 $b_i\circ x$（$0\le i<m$）使用链式法则。要把这些等式逐阶接成输出 $y=b\circ x$ 的实际时间导数，库中要求整段解满足 `MapsTo x T D`，且时间域满足 `UniqueDiffOn ℝ T`。此时对 $t\in T$，`iteratedDerivWithin` 给出

$$
y^{(i)}(t)=b_i(x(t))\quad(0\le i<m),\qquad
y^{(m)}(t)=b_m(x(t))+L_g b_{m-1}(x(t))\,k(t,x(t)).
$$

这里无需对反馈律求导。仅在某个时刻落入 $D$ 时，逐阶代入可能失败，见[反例三十二](../Tests/Counterexamples/RelativeDegree.lean#L144)。

<a id="hobf"></a>

#### 定义 3.2 · 高阶障碍函数（HOBF）

[HOBF 模块](../ILeanSafeAutonomyCBF/HOCBF/HOBF.lean)处理原书印刷第 20 页（PDF 第 37 页）的式 (3.3)–(3.5)。给定向量场 $F$、初始时刻 $a$ 和正整数 $m$。对式 (2.4) 的自治场可取 $F(t,z)=f(z)$。递推使用已有的时间全导数，无需假设控制通道或相对阶。令 $p=(t,z)$，增益 `α i` 对应书中 $\alpha_{i+1}$。递推为

$$
\psi_0=b,\qquad
\psi_{i+1}(p)=D\psi_i(p)(1,F(p))+\alpha_{i+1}(\psi_i(p)),\quad 0\le i<m.
$$

`hobfSet F b α i t` 表示 $C_{i+1}(t)=\{z\mid\psi_i(t,z)\ge0\}$，`hobfIntersection F b α m t` 表示 $C(t)=\bigcap_{i=1}^{m}C_i(t)$。交集只约束 $\psi_0,\dots,\psi_{m-1}$。`IsHOBFWith F b α m a` 在 $t\ge a$ 要求 $b$ 具有 $C^m$ 正则性，逐点检查每个被求导的 $\psi_i$ 可微，增益在覆盖相应非负取值的 $[0,d)$ 或 $[0,\infty)$ 上是可微 K 类函数。式 (3.5) 只在 $z\in C(t)$ 时要求 $\psi_m(t,z)\ge0$。`IsHOBF` 对增益作存在量化，讨论交集时须保留同一组增益。

#### 定理 3.1 · 已证明的条件与原书版本的反例

[时变前向不变性](../ILeanSafeAutonomyCBF/Invariance/TimeVarying.lean)对每条从 $a$ 开始且 $x(a)\in C(a)$ 的半轴解要求 $x(t)\in C(t)$。初值必须满足所有 $m$ 层约束。解的存在性与初始交集非空性须另行检查。[反例三十四](../Tests/Counterexamples/HOBF.lean#L219)满足上述 HOBF 条件，仍有一条从交集内点出发的全局解离开交集，故不能单凭式 (3.5) 得到原书结论。

<a id="strict-initial"></a>

**严格正初值（P2-10）。** 两个模块分别以 `HOCBF.HOBF` 为基础。`InitialGains` 只使用递推式，在指定点选斜率并保持已构造的前缀。`Strict` 接受给定的 `IsHOBFWith`，适用于两种 K 类定义域和非线性增益。在首次触零之前及触零时，交集内的最高阶条件足够用。对每个受约束量的相反数应用 `Foundations.RelaxedBound` 的零强迫项估计，即得严格正的指数下界，排除首次触零。两模块无相互依赖。由初值选择转入保持证明时，调用者须另行验证同一组增益的证书与解方程。

[逐级选择和零值测试](../Tests/InitialGains.lean) · [移动带与反例 34–36 对照](../Tests/HOBFStrict.lean) · [反例 57](../Tests/Counterexamples/InitialGains.lean) · [下游调用](LibraryUsage.md#strict-initial)

**沿解递推。** 沿给定解记 $y_i(t)=\psi_i(t,x(t))$。时间全导数的链式法则给出 $\dot y_i=y_{i+1}-\alpha_{i+1}(y_i)$。[标量比较](../ILeanSafeAutonomyCBF/Foundations/Comparison.lean)在 $y_i<0$ 时用 $y_{i+1}\ge0$ 和 $\alpha_{i+1}(y_i)\le0$ 推出 $\dot y_i\ge0$。[有限递推](../ILeanSafeAutonomyCBF/HOCBF/Chain.lean)从最高层向下归纳，无需对 $y_m$ 求导。在闭区间上，`mem_on` 只对轨迹实际遇到的负值检查增益符号。普通 K 类条件没有规定负值处的延拓。

**从局部到全程。** 每个有限时间段内，轨迹属于交集的时刻构成闭集。只需证明每次属于交集时都能向右保持一段时间。若 $y_{m-1}>0$，可用连续性。若 $y_{m-1}=0$ 且 $y_m>0$，由增益在零点归零，末个受约束量的右导数为正。当 $y_{m-1}=y_m=0$ 时，单看一阶导数无法判断下一刻的符号。各行均假设 `IsHOBFWith` 成立，增益保号指对所列每个 $j$ 和所有 $r<0$ 都有 $\alpha_j(r)\le0$。

| `IsHOBFWith` 的定理 | 增益保号范围（原书下标） | 可验证的条件 |
|---|---|---|
| `forwardInvariant_of_along`、`forwardInvariant_iff_along` | $1\le j\le m$ | 交集不变当且仅当每条从交集出发的解在整条半轴上满足 $y_m\ge0$。反向使用递推，正向由式 (3.5) 得到。 |
| `forwardInvariant_iff_tangency` | $1\le j<m$ | 交集不变当且仅当上述每条解在 $x(t)\in C(t)$ 且 $y_{m-1}(t)=y_m(t)=0$ 时，都存在 $u>t$ 使 $y_{m-1}$ 在 $[t,u]$ 上非负。这是沿轨迹的判据。 |
| `forwardInvariant_of_strict` | $1\le j<m$ | 在交集内 $\psi_{m-1}=0$ 处要求 $\psi_m>0$ 即足够。该条件排除了末两层同时为零的情形，允许在其他点取等号。 |
| `forwardInvariant_of_local` | $1\le j\le m$ | 对每个交集内满足 $\psi_{m-1}=\psi_m=0$ 的点 $(t,z)$，存在时空邻域，使其中所有 $s\ge t$ 的点 $(s,w)$ 均满足 $\psi_m(s,w)\ge0$。此充分条件允许等号，检查范围可超出交集。 |

[假设与反例](Assumptions.md#hobf)记录各版本的适用范围，[调用示例](LibraryUsage.md#hobf)给出使用方法。

<a id="hocbf"></a>

#### 定义 3.3 · 高阶控制障碍函数（HOCBF）

原书定义 3.3 与定理 3.2 见 PDF 第 38–39 页。以下用零起点的 Lean 下标 `α i` 表示书中的 $\alpha_{i+1}$。

**时变相对阶。** [时变相对阶模块](../ILeanSafeAutonomyCBF/Dynamics/TimeVaryingRelativeDegree.lean)把定义 3.1 中的 $L_f$ 换成全漂移导数 $\mathcal D=\partial_t+L_f$。$L_g$ 仍只对状态求导。`HasTimeRelativeDegreeOn` 在非空时空区域内检查 $\mathcal D^i b$ 的可微性及输入行，低阶输入系数均为零，首个非零输入系数为 $L_g\mathcal D^{m-1}b$。沿解应用时，轨迹图须落在该区域内。对自治输出，时变相对阶等价于状态投影上的原相对阶。

**保留两种末级约束。** [递推模块](../ILeanSafeAutonomyCBF/HOCBF/Basic.lean)沿 $(1,f)$ 复用 HOBF 的 $\psi_i$ 与交集。`HasHOCBFChain` 在 $[a,\infty)\times E$ 上检查相对阶、输出与增益的正则性、低阶 $L_g\psi_i=0$ 以及 $L_g\psi_{m-1}=L_g\mathcal D^{m-1}b$。若固定时刻下 $\psi_i-\mathcal D^i b$ 能写成较低阶全漂移导数的可微函数，`row_of_lower_terms` 就能证明该层输入行不变。实际输入 $u$ 只在末级进入。记

$$
R_m(t,z,u)=\psi_m(t,z)+L_g\psi_{m-1}(t,z)\,u.
$$

| 版本 | 约束值 | 定义 3.3 的证书 | 式 (3.7) 对应的输入集 |
|---|---|---|---|
| [全导数递推](../ILeanSafeAutonomyCBF/HOCBF/Basic.lean) | `hocbfValue`，即 $R_m$ | `IsHOCBFWith` | `hocbfInputs` |
| [按式 (3.6) 分别求纯空间、纯时间导数](../ILeanSafeAutonomyCBF/HOCBF/Book.lean) | `bookValue`，记为 $P_m$ | `IsBookHOCBFWith` | `bookInputs` |

两种证书都固定同一组增益，在交集内要求约束值对 `S.inputs` 的扩展实数上确界非负。第二种证书还检查各项纯导数存在，以及 $b=0$ 处的空间输入行非零。输入集只保留满足相应非负不等式的允许输入。若 `S.inputs` 紧，两种证书都能在交集内逐点给出达到最大值的允许输入。该结论不保证这些选择组成正则反馈。

#### 式 (3.6) 的时间混合项与自治特例

[展开模块](../ILeanSafeAutonomyCBF/HOCBF/Expansion.lean)把约束值的代数比较与安全证明分开。一阶时，只需 $b$ 在该点可微，就有 $R_1=P_1$。二阶时，假设 $b$ 处处可微，$\partial_t b$、$L_f b$、$\alpha_1\circ b$ 在该点可微，且 $L_g\psi_1=L_gL_fb$。逐项求导得到

$$
R_2-P_2=\partial_t(L_fb)+L_f(\partial_t b).
$$

该式无需交换混合导数次序。若输入行不一致，差值还要计入输入项，不能直接套用此式。[单点检验](../Tests/HOCBFExpansion.lean)采用双积分器 $\dot q=v,\ \dot v=u$，取 $b=(1+t)q$ 和两个恒等增益。两个混合项各为 $v$。当 $t=0,\ q=1,\ v=-2,\ u=1$ 时，$b=1,\ \psi_1=0$，而 $P_2=0,\ R_2=-4$。这只检验同一点的公式差异。

**自治式 (3.8)。** 对 $b(t,z)=c(z)$ 和任意正阶 $m$，`bookValue_autonomous` 证明所有纯时间导数消失，$P_m$ 化为 `autonomousValue`。要进一步证明 $R_m=P_m$，`autonomousPsi_expansion` 对各增益项逐次分配 Lie 导数，要求 $L_f^j c$ 在 $j<m$ 时可微，$L_f^j(\alpha_{i+1}\circ\psi_i)$ 在 $i+j+1<m$ 时可微。`hocbfValue_autonomous_eq_bookValue` 再使用末级输入行一致性。式 (3.9) 的线性增益递推见 `autonomousPsi_linear_succ`。一阶自治输出的约束值与输入集分别还原为第 2 章的 `cbfValue` 和 `safeInputs`，`IsHOCBFWith.toCBFWith` 给出定义 2.3 的证书。

#### 定理 3.2 · 修正条件与反例

[反例三十七](../Tests/Counterexamples/HOCBF.lean)检验整条解。双积分器取 $|u|\le1$、$b=e^t(q+t)+2-t$ 和两个恒等增益。常反馈 $u=0$ 在交集内处处满足原式的输入约束，且在整条解 $(q,v)=(-t,-1)$ 上也满足。沿此解 $P_2=2e^t-t>0$，但 $R_2=-t$。初值满足 $b=2,\ \psi_1=1$，随后 $\psi_1=1-t$、$b=2-t$ 先后变负。因此按上述纯导数解读，式 (3.7) 即使在整条解上成立也不足以保证交集不变。

<a id="book-inputs-from"></a>

#### 式 (3.7) 的沿解条件与定理 3.2（P2-02）

[`SatisfiesBookInputsFrom`](../ILeanSafeAutonomyCBF/HOCBF/ForwardInvariance.lean#L167) 单独记录固定反馈在每条合格起点解上全程满足 `bookInputs`。它与 `IsBookHOCBFWith` 的逐点上确界条件分开，也不承担解的存在性证明。[HOCBF-038](TheoremIndex.md#hocbf-038) 由全状态通过推出该条件。若已知一条解越界，[HOCBF-039](TheoremIndex.md#hocbf-039) 结合印刷版证书和增益保号条件，在不晚于观测时刻的同一条解上找出 $R_m<0\le P_m$ 的时刻。见[反例五十](Assumptions.md#all-solutions-50)。

[不变性模块](../ILeanSafeAutonomyCBF/HOCBF/ForwardInvariance.lean)先计算各层沿解导数，再用 `HOCBF.Chain` 逐层保号。对从交集出发的已有解，有以下充分条件。

- **有限区间**　`mem_on` 只在 $\psi_i<0$ 时要求 $\alpha_{i+1}(\psi_i)\le0$，只在 $\psi_{m-1}<0$ 时要求实际输入满足 $R_m\ge0$。
- **半轴**　`forwardInvariant` 要求每个增益在负半轴非正，每条从交集出发的解在所有后续时刻都选择 `hocbfInputs` 中的实际输入。若反馈在交集内已经满足该条件，`forwardInvariant_iff_along` 给出交集不变与沿整条解满足该条件的等价性。
- **由原式转入递推**　保留增益符号条件，用 `bookInputs` 检验沿解实际输入时，`forwardInvariant_of_le` 另要求沿这些解和所选输入有 $P_m\le R_m$。自治情形可由上述逐项可微性与证书推出等式，见 `forwardInvariant_autonomous`。

解的存在性另行验证。

<a id="acc"></a>

#### 第 3.3 节 · 自适应巡航控制（ACC）

[例 2.1、例 3.1 与例 3.2 的模型](../Examples/AdaptiveCruiseControl.lean)统一使用状态 $(v,z)$、常数前车速度 $v_p$、间距余量 $b=z-\delta$ 和相对速度 $w=v_p-v$。由式 (2.8) 可得 $\dot b=w,\ \dot w=-u$。在整个状态平面有 $L_g b=0$、$L_g L_f b=-1$。式 (3.2) 因而不能选择加速度，输入首次出现在二阶导数中。书中速度为正的物理条件应与环境空间上的导数计算分开核查。

**增益与输入边界。** 同一正权重 $p$ 用于两步递推。由自治展开，包含实际输入的两个末级值满足 $P_2=R_2=B-u$。式 (3.10) 对应二次增益取 $p=1$。第 3.3 节的线性增益取 $p=1$，二次增益取 $p=0.02$。

| 增益 | 初值须非负的两层 | HOCBF 给出的输入上界 $B$ |
|---|---|---|
| $\alpha(r)=pr$ | $b,\ \psi_1=w+pb$ | $2pw+p^2b$ |
| $\alpha(r)=pr^2$ | $b,\ \psi_1=w+pb^2$ | $2pbw+p\psi_1^2$ |

[标量约束模块](../ILeanSafeAutonomyCBF/Constraints/ScalarBounds.lean)给出有界实输入与任意一族上界联合可行的充要条件，输入下端点即可作共同见证。[ACC 可行性](../Examples/ACCFeasibility.lean)将此结论用于两种增益。对每种增益和给定状态，实际允许输入集为 $[\ell,\min(h,B)]$，它非空当且仅当 $\ell\le h$ 且 $\ell\le B$。在非空输入区间 $[\ell,h]$ 上，末级表达式的上确界为 $B-\ell$。交集内的所有状态未必满足该判据，见[反例三十九、四十](../Tests/Counterexamples/ACC.lean)。

**二次增益保号。** 对 $p>0$，$pr^2$ 在任意有限区间 $[0,d)$（$d>0$）上满足 K 类条件，但在整个非负半轴上没有统一的 Lipschitz 常数，且负值处为正。[二次比较引理](../ILeanSafeAutonomyCBF/Foundations/QuadraticComparison.lean)直接处理 $\dot y+py^2\ge0$。在给定的每段紧时间区间上取 $py$ 的下界 $c$，则 $y<0$ 时有 $\dot y+cy\ge\dot y+py^2\ge0$。对 $e^{ct}y$ 使用已有的负值区间保号引理即可保持 $y\ge0$。此比较论证本身不限制 $p$ 的符号。对于正的二次增益，`quadratic_not_global_chain` 还证明了现有全域 `HasHOCBFChain` 条件无法成立。首层 $b$ 在环境状态空间上没有有限上界，因而不能选一个固定的有限 K 类区间覆盖其取值。

[沿解接口](../ILeanSafeAutonomyCBF/HOCBF/AlongSolution.lean)允许每一层使用合适的标量比较引理，在实际轨迹上核对可微性与低阶输入行。它不要求预先证明全部交集点均有允许输入。[ACC 安全证明](../Examples/ACCSafety.lean)将末级不等式、各层沿解导数与初始交集成员条件组合，先证 $\psi_1\ge0$，再证 $b\ge0$。证明针对满足相应约束的已有连续时间解，不从单点可行性推出未来时刻仍有可用控制。

**跟踪与代价。** [ACC 跟踪模块](../Examples/ACCTracking.lean)单独处理 $V=(v-v_d)^2$ 及 $J(u)=\int_{t_0}^{t_f}u^2(t)\,dt$。当 $v=v_d$ 时任意间距都使 $V=0$，因此不能套用要求对完整状态有正二次下界的定义 2.4。平方控制代价通过时间平移和零终端权重接入第 2 章 OCP。此处没有求解最优反馈，也不依据图 3.1 的采样结果推断采样间安全。

**给定初态下的显式解。** [轨迹验证](../Tests/ACCTrajectory.lean)采用反馈 $u=(13.89-v)/2$。令 $E(t)=e^{-t/2}$，则 $v(t)=13.89+6.11E(t)$、$z(t)=100-12.22(1-E(t))$ 满足原书初值和式 (2.8)。在 $t\ge0$ 上，加速度 $u(t)=-3.055E(t)$ 满足输入限制和两种增益的末级条件，间距余量在 $[77.78,90]$ 内。该反馈用来验证连续时间安全性，不主张其为原书 QP 的最优反馈。车速始终低于目标速度 $24$。更一般地，[速度极限上界](../Examples/ACCTracking.lean#L120)说明在恒速前车模型中，任何无限时域安全解若车速收敛，极限就不超过前车速度。

<a id="acc-speed"></a>

**正速度域与联合可行性。** [P2-08](Chapter3Remediation.md#p2-08-evidence)保留环境空间 $\mathbb R^2$ 上的动力学和两种车距证明。新增模块均位于案例层，不改变主库总入口。

| 模块 | 依赖及职责 |
| --- | --- |
| [`Examples.ACCSpeedFeasibility`](../Examples/ACCSpeedFeasibility.lean) | 复用 `ACCFeasibility`。`SpeedRow` 将下端点提高至 $\max(\ell,-\kappa v)$。支持任意一族上界，以及线性、二次或两种车距行的精确输入区间。 |
| [`Examples.ACCSpeed`](../Examples/ACCSpeed.lean) | 复用速度约束、`Foundations.RelaxedBound` 与 `Invariance.Interval`。通过 $-v$ 的指数比较得到有限段和半轴严格正性，对全状态反馈给出开集前向不变性。 |
| [模块 `Tests.Counterexamples.ACCSpeed`](../Tests/Counterexamples/ACCSpeed.lean#L142) | 仅依赖原有 ACC 可行性模块和 Mathlib。独立证明[反例 56](Assumptions.md#acc-speed-56)，不预设新增速度约束。 |
| [`Tests.ACCSpeed`](../Tests/ACCSpeed.lean) | 汇合新接口、原有轨迹和制动反例，检验沿解正性、联合可行性与停车前失效的精确时刻范围。 |

<a id="ihocbf"></a>

#### 第 3.4 节 · 分通道相对阶、增广系统与 iHOCBF

原书印刷第 23–28 页（PDF 第 40–45 页）。本节先按通道比较输入首次出现的阶数，再把需要求导的输入变成状态。安全证明同时检查原系统的输出与这些新增状态的上下界。详细假设与反例见[数学假设清单](Assumptions.md#ihocbf)，调用方式见[使用示例](LibraryUsage.md#ihocbf)。

```mermaid
flowchart LR
  RD["Dynamics.RelativeDegree"] --> C["Dynamics.ChannelDegree"]
  CA["Dynamics.ControlAffine"] --> A["Dynamics.Augmentation"]
  T["Dynamics.Trajectory"] --> A
  F["HOCBF.ForwardInvariance"] --> B["HOCBF.AuxiliaryBounds"]
  C --> I["HOCBF.Integral"]
  A --> I
  B --> I
  I --> D["HOCBF.DirectChannels"]
  D --> K["HOCBF.DirectCoefficient"]
  I --> S["HOCBF.IntegralSafety"]
  S --> Q["HOCBF.Interval"]
  N["Foundations.Nonnegative"] --> L["Dynamics.Boundedness"]
  L --> H["HOCBF.AuxiliaryBoundedness"]
  S --> H
```

**定义 3.4。** [分通道相对阶](../ILeanSafeAutonomyCBF/Dynamics/ChannelDegree.lean)用输入方向 $e_j$ 和阶数 $r_j$ 两个同下标的函数保留顺序与重复值。在非空区域 $D$ 上，要求 $r_j>0$，相应漂移迭代可微，每一点都满足

$$
L_gL_f^i b(x)e_j=0\quad(i+1<r_j),\qquad
L_gL_f^{r_j-1}b(x)e_j\ne 0.
$$

`HasChannelDegreeOn` 检验单一方向，`HasRelativeDegreeSetOn` 检验所选方向族。非空方向族张成输入空间时，定义 3.1 的相对阶恰为最小通道阶。对有限非空族，记最大阶为 $\bar m$，则 $\bar m-r_j$ 给出候选积分阶数。这个算术关系无法证明增广输出的相对阶。单通道沿解公式假定控制始终沿该方向，多通道共同作用时需要重新求全导数。

**式 (3.15)–(3.19)。** [增广模块](../ILeanSafeAutonomyCBF/Dynamics/Augmentation.lean)将辅助状态记为 $z$、直接控制记为 $n$、辅助控制记为 $\nu$。线性映射 $R,J$ 按原通道顺序重组 $u=Rn+Jz$。若辅助动力学为 $\dot z=f_a(z)+g_a(z)\nu$，则增广漂移的第一分量为 $f(x)+g(x)Jz$，控制项为 $g(x)Rn$。式 (3.21) 还允许将输入整体作为状态，对局部 Lipschitz 的非仿射向量场 $F(x,u)$ 验证增广方程与两个分量方程之间的等价性。

| 对象 | 检查内容 |
|---|---|
| `AuxiliaryBounds.box` 与 `region` | [输入上下界](../ILeanSafeAutonomyCBF/HOCBF/AuxiliaryBounds.lean)对每个坐标分别建立下、上两条链。`box` 只检查原始界，`region` 要求两侧全部初始层非负。各通道均为一阶时两者相等。 |
| `AuxiliaryBounds.inputs` 与 `IntegralExtension.domain` | 同一 $\nu$ 必须落在辅助系统固定输入集内，且通过所有式 (3.18)。式 (3.19) 的决策域为 $U_n\times U_a(z)$，随辅助状态变化。 |
| `IntegralExtension.inputs` 与 `IsIHOCBFWith` | [定义 3.5](../ILeanSafeAutonomyCBF/HOCBF/Integral.lean)在增广场上计算完整递推值。`inputs` 检查实际选择的 $(n,\nu)$，证书检查主链、辅助链、阶数限制和上确界。若该点的决策域紧，则能从上确界条件取得可行最大点。 |
| `ControlAffineSystem.IsIHOCBF` | 对通道阶、增广配置和增益作存在量化，核对最大阶、直接通道与积分通道的阶数差、输入重组及证书。调用安全定理时固定这些见证。 |

<a id="channel-family"></a>

**方向族与最大元见证（P3-02）。** `Dynamics.ChannelDegree` 保留对任意指标类型的全称定义。在需要区域非空时取出通道指标，在需要阶数正性时取出阶数值域成员。`HOCBF.Integral` 对原系统使用 `IsGreatest`，由最大元见证和辅助链正阶提取一个原直达方向。加强版沿用 `toIsIHOCBF`，固定扩展的 `IsIHOCBFWith` 不要求提供原方向族。[库内量词测试](../Tests/ChannelFamily.lean)、[最大阶测试](../Tests/ChannelMaximum.lean)与[独立下游](../integration/Downstream/IntegralDemo/ChannelFamily.lean)分别覆盖这些条件。未引入新的主库模块或依赖。

<a id="direct-channels"></a>

**定义 3.5 的加强条件。** 原接口要求 $Rn$ 是指定直达方向 $d_j$ 的线性组合，允许某个方向的系数恒为零。[直达通道模块](../ILeanSafeAutonomyCBF/HOCBF/DirectChannels.lean)在同一个增广配置 $W$ 上用 `PreservesDirectChannels` 为每个 $d_j$ 指定提升 $\ell_j$。记增广漂移与控制场为 $\tilde f,\tilde g$，输出为 $\tilde b(x,z)=b(x)$，要求

$$
R\ell_j=d_j,\qquad
L_{\tilde g}L_{\tilde f}^{m-1}\tilde b(y)(\ell_j,0)\ne0
\quad (y\in E\times Z).
$$

结合 $W$ 的 `IsIHOCBFWith` 证书，主链给出低阶行消失，从而每个提升方向的相对阶均为 $m$，递推输入行也恰在末层首次非零。`IsChannelPreservingIHOCBF` 将这些条件与原有见证一起量化，可由 `toIsIHOCBF` 沿用原接口。

取 $t\ge a$，设 $(n,\nu)$ 属于式 (3.19) 的决策域。若直达输入域允许从 $n$ 沿 $\ell_j$ 移动非零步长，保持 $\nu$ 不变即可在域内得到不同的末级值。两组决策是否满足主约束还须分别检查。

<a id="direct-coefficient"></a>

**式 (3.16) 的二阶直达系数。** [直达系数模块](../ILeanSafeAutonomyCBF/HOCBF/DirectCoefficient.lean)限定辅助状态 $s\in\mathbb R$，重构为 $Rn+Js$。令短通道增益 $h(x)=L_g b(x)(J1)$，沿原漂移得到的直达项为 $A_0(x)n=L_gL_f b(x)(Rn)$。设 $b$ 可微，$L_f b$ 与 $h$ 在 $x$ 可微。对增广漂移的一阶结果 $L_f b(x)+s h(x)$ 沿直达方向求导，得到

$$
A_{\mathrm{aug}}(x,s)n-A_0(x)n=s\,L_g h(x)(Rn).
$$

固定 $x,n$，两种直达系数沿该方向相等，当且仅当 $s=0$ 或混合导数为零。若要求在包含非零值的辅助状态集合上处处相等，条件化为 $L_g h(x)(Rn)=0$。这个计算不要求每一列都非零。

有二阶 `HasHOCBFChain` 且 $t\ge a$ 时，`recursiveDirect_eq` 给出实际递推行沿直达方向的系数。固定 $t,x,s,\nu$，`originalDirectValue` 保留 $n=0$ 时的真实末级值，只把直达项换成 $A_0(x)n$。要在非空决策集合上将实际末级值写成 $r+A_0(x)n$ 且保持 $r$ 与 $n$ 无关，充要条件是修正项在该集合上为常数。在整个决策空间上，这等价于修正项恒为零。允许余项依赖 $n$ 时可把修正项计入其中。一般阶仍按 `IntegralExtension.value_split` 使用完整增广递推。

**定理 3.3 的条件版。** [安全性模块](../ILeanSafeAutonomyCBF/HOCBF/IntegralSafety.lean)复用定理 3.2 的逐层比较证明。在所用链的增益满足负值侧符号条件、实际控制沿有关解全程通过联合约束时，按以下范围给出结论。

1. `forwardInvariant` 要求所有从主交集出发的解满足控制条件，证明主交集不变。`stays` 和 `jointInvariant` 另检查两侧辅助链初值，分别对给定解和所有从联合交集出发的解保持联合条件。
2. `project` 将同一条增广解投影为原系统解，证明 $b(x(t))\ge0$，并由输入重组条件保证 $u(t)$ 合法。该证明不建立解的存在性。
3. `forwardInvariant_of_lifts` 针对另外给定的原系统反馈。若其每条从 $C_1$ 出发的解均能提升为满足联合初值和控制条件的增广解，而且原状态和实际输入沿半轴一致，则 $C_1$ 前向不变，原输入界也全程成立。

**例 3.3 与例 3.4。** [独轮车模型](../Examples/Unicycle.lean)采用相对障碍物中心的坐标。记 $N,K$ 为径向单位向量在车身纵向、横向上的投影。质量为正且非空区域避开障碍物中心时，[通道阶数对](../Examples/UnicycleDegree.lean)为 $(3,2)$ 当且仅当区域上处处 $vK\ne0$ 且 $N\ne0$。[三阶导数](../Examples/UnicycleIntegral.lean)对实际力 $u_2$ 求导并以 $\nu=\dot u_2$ 增广。单位增益下完整末级值等于式 (3.14)、(3.20) 的印刷值加上 $L_{g_2}L_f^2b\,u_2$。这项来自对 $L_f^2b$ 求导，与印刷式已有的 $L_f(L_{g_2}L_fb)\,u_2$ 分属两项。单点的符号差异检验公式是否等价，无法凭此判定整条轨迹是否离开安全集。

**增广后的独轮车。** [增广相对阶](../Examples/UnicycleLiftedDegree.lean)区分两个结论。在上述非退化区域，两个新输入的阶数都为 3。要证明整行三阶，只需每一点至少一个系数非零，即 $vK\ne0$ 或 $N\ne0$。[沿解安全证明](../Examples/UnicycleSafety.lean)处理圆心处距离不可微的问题。对正半径 $r$，若轨迹到达圆心，连续性保证此前首次到达距离 $r/2$ 的位置。在此之前连同该时刻，距离均非零，逐层比较却给出距离至少为 $r$。由此排除到达圆心。结合三层主初值、初始力界、修正末级约束和双边辅助约束，可以将给定解投影为保持距离与力界的原系统解。

**混合相对阶的验证模型。** [一阶辅助界](../Examples/IntegralBounds.lean)在 $\dot z=\nu$ 和恒等增益下将原输入区间 $[\ell,h]$ 转成 $\nu\in[\ell-z,h-z]$。[混合系统](../Examples/IntegralBarrier.lean)取 $\dot q=p+z,\ \dot p=n,\ 0\le z\le1$，输出 $b=q$。将 $z$ 作为状态后，实际控制对须同时满足 $-z\le\nu\le1-z$ 和 $n+\nu+2(p+z)+q\ge0$。该例以全域证书检验定理 3.3 的调用条件。

<a id="integral-witnesses"></a>

**紧域与兼容提升的调用测试（P2-09）。** 原混合系统允许任意直达输入，其决策域不紧。[模块 `Examples.CompactIntegral`](../Examples/CompactIntegral.lean#L39) 复用 `Examples.IntegralBounds` 的双侧辅助链，另取有界直达输入并修改漂移，得到当前紧域和对全部原安全初值解有效的提升。两个模型分别保留，见[假设和计算](Assumptions.md#integral-witnesses)。

| 入口 | 使用边界 |
| --- | --- |
| [模块 `Tests.CompactIntegral`](../Tests/CompactIntegral.lean#L45) | 通过示例证书验证最大点、辅助初值限制，并对任意安全初值给出显式全局解。 |
| [模块 `Tests.HeldEquations`](../Tests/HeldEquations.lean#L28) | 复用 `Tests.HeldSafety` 和 `Tests.HeldProjection` 的执行及状态拼接，直接验证 HSD-008 和切换点的左右导数。 |
| [`IntegralDemo.Model`](../integration/Downstream/IntegralDemo/Model.lean) 与 [`IntegralDemo.Held`](../integration/Downstream/IntegralDemo/Held.lean) | 独立 Lake 工程仅通过主库总入口取得项目接口，重新构造标量系统。`Held` 依赖下游的 `Model`。两者都不引用上游示例或测试模块。 |
| [`IntegralDemo.Margins`](../integration/Downstream/IntegralDemo/Margins.lean) | [P3-01](Chapter3Remediation.md#p3-01-evidence) 复用下游 `Held` 的轨迹及 `Model` 的辅助行公式。以主库公开接口分别验证 HSD-007、HSD-010 的直接返回值，以及由 HSD-002 和输入约束得到的逐段决策条件。 |
| [`IntegralDemo.ChannelFamily`](../integration/Downstream/IntegralDemo/ChannelFamily.lean) | 只导入下游 `Model`，验证空方向族和单通道的量词，以及固定扩展与原系统证书对通道指标的不同要求。 |

库内文件由 `Checks` 和公理审查覆盖。下游文件由[独立构建目标](../integration/Downstream/lakefile.toml)编译，和既有水箱分开重放。两条路径都进入[持续集成](../.github/workflows/lean_action_ci.yml)，不向主库引入应用层依赖。

<a id="auxiliary-boundedness"></a>

#### 式 (3.17)–(3.18) 的物理坐标与完整辅助状态有界性（P2-03）

对已有辅助轨迹 $y:[a,\infty)\to Z$，`B.box` 只检查 `B.coord j` 指定的物理量。[辅助有界性模块](../ILeanSafeAutonomyCBF/HOCBF/AuxiliaryBoundedness.lean)复用 `HasChains.bounds`。在两侧各层初值、增益负侧保号和全程实际输入条件下，每个被检查的坐标都在各自区间内。`CoordinatesBoundedFrom` 允许坐标各有一个时间一致的界。若要控制完整状态，须另证 `IsStateBoundedFrom y a`，即存在同一个 $M$ 使所有 $t\ge a$ 都有 $\lVert y(t)\rVert\le M$。该界可以依赖初值和轨迹。

| 完整状态有界的充分条件 | 调用与证明 |
| --- | --- |
| 轨迹落在固定紧集内 | [通用有界性模块](../ILeanSafeAutonomyCBF/Dynamics/Boundedness.lean)通过 `isStateBoundedFrom_iff_isBounded_image` 将范数界转化为像集有界性。`isStateBoundedFrom_of_compact` 用固定紧集给出此界。 |
| 标量函数的次水平集有界 | `isStateBoundedFrom_of_sublevel` 要求完整状态空间中的 $\{y:V(y)\le c\}$ 有界，初值在其中，且沿半轴存在相对导数。只在 $V(y(t))>c$ 时要求该导数非正。对 $c-V(y(t))$ 使用标量保号引理即可保持次水平集。 |
| 各层余量能连续重构完整状态 | `HasChains.stateBoundedFrom_of_reconstruction` 在双侧链保持的基础上，另用 `HasPairedLinearGains` 和 `HasLevelReconstruction`。两侧每个用于生成受约束层的增益须为同斜率线性函数。该配对要求不涉及末级增益。 |

**重构条件如何起作用。** 对通道 $j$，用 $h_j,\ell_j$ 表示物理坐标的上下界，$c_{j,i}$ 表示由第 $i$ 层构造下一层时两侧共有的斜率。令 $D_{j,0}=h_j-\ell_j$，$D_{j,i+1}=c_{j,i}D_{j,i}$。两侧第 $i$ 层余量之和恒为 $D_{j,i}$，故检查所有受约束层的两侧余量，等价于对每个通道和每层要求下界余量落在 $[0,D_{j,i}]$ 内。`levelBox` 是这些闭区间的乘积，在乘积拓扑下紧致。若存在一个在整个 `levelBox` 上连续、对所有 $t\ge a$ 都能从这些余量恢复交集内状态的映射，其像就是包含轨迹的固定紧集。仅在实际达到的余量上逐点可逆，无法排除接近极限时逆映射无界。

**与定理 3.3 的衔接。** 对已给出的增广解，`IsIHOCBFWith.coordinatesBoundedFrom` 从联合保持推出物理坐标有界。`IsIHOCBFWith.auxiliaryStateBoundedFrom` 在配对增益及连续重构条件下再给出完整辅助状态界。两个结论都不提供原系统状态的范数界或半轴解存在性。参阅[原书覆盖表](Chapter3Coverage.md#auxiliary-boundedness)、[补充条件](Assumptions.md#auxiliary-boundedness)与[反例五十一](Assumptions.md#unbounded-51)。

<a id="hocbf-qp"></a>

#### 第 3.5 节 · 高阶 QP、采样间安全与机器人案例

**三个可独立调用的接口。** [逐点约束](../ILeanSafeAutonomyCBF/Synthesis/HOCBFQP.lean)给出固定时刻和状态下的可行决策。[几何与最优性](../ILeanSafeAutonomyCBF/Synthesis/HOCBFQPGeometry.lean)研究这个点态问题。[保持执行](../ILeanSafeAutonomyCBF/Synthesis/HeldSafety.lean)检验实际施加的决策在每段上产生的轨迹。三者分别回答能否选到输入、能否达到最优值、选定输入后能否保持安全。

| 接口 | 证明所需的数据 | 可用结论 |
|---|---|---|
| `hocbfQP`、`ihocbfQP` | 同一个决策满足固定输入域、完整递推末级行及额外硬行。增广问题还要对每个辅助通道核验下界与上界。 | 可行决策等价于上述共同输入与一条可松弛仿射行同时成立。自由松弛量只能放宽软行。原控制合法性另需当前辅助状态位于允许盒内。 |
| `BarrierQP` | 有限维、有限仿射约束和二次目标给出 QP 表示。凸域与凸代价用于凸性，非空紧硬输入集和连续代价用于最优解存在性。 | 固定域本身可以无界。若控制代价在固定域上严格凸且松弛权重为正，在上述存在条件下得到完整决策唯一性。 |
| `PreservesHOCBF`、`HasHoldMargin` | 所有低层约束初始化，保持段端点相接且时钟覆盖目标时间集。逐段提供比较规则并验证实际末级行。 | 拼接状态始终属于时变交集。增广执行还需两侧辅助链初值、证书与比较条件。各链均为正阶时，联合安全可投影为原输出安全和输入合法。 |

**从采样选择到全段约束。** 对每个保持段 $[t_n,t_{n+1}]$，用该段决策计算实际约束行 $r_n(t)$。可直接验证全段非负，也可证明下式，其中 $L_n\ge0$ 可按行、按段选取。

$$
r_n(t_n)\ge L_n(t_{n+1}-t_n),\qquad
r_n(t)\ge r_n(t_n)-L_n(t-t_n).
$$

第二个条件可由行值沿实际轨迹的时间 Lipschitz 界推出。比较规则允许沿解检查可微性和低层输入系数消失，也可复用既有高阶链。末级输入系数为零时，仍须检验剩余行值的符号。在共享端点处，两段分别用自己的输入验证单侧导数，实际保持信号在左闭右开区间取值。增广输入 $(u_n,\nu)$ 保持不变时，原系统使用 $R u_n+Jz(t)$，积分通道继续演化。

**机器人相对阶与输入。** [算例](../Examples/Robot.lean)按图选取圆心 $(40,15)$，取初始力为零，采用单位线性增益。初态 $(5,15)$ 处静止且 $N=-1$。角加速度列的三阶系数 $vK=0$，因此含该点的区域不满足原通道阶数对 $(3,2)$，也不满足增广通道阶数对 $(3,3)$。力列和力变化率列仍使该点的整行相对阶分别为 2 和 3。记质量为 $M$，实际力为 $s$，角加速度为 $w$。两条初始避障行分别为 $30-s/M$ 与 $30-\nu/M$。[两种 QP](../Examples/RobotQP.lean)还核验速度、角速度、角加速度和力的约束。[沿解界](../Examples/RobotLimits.lean)要求相应初值与沿段行约束。[零转向判据](../Examples/RobotSteering.lean)还要求避开圆心、角速度在界内、软行与 $w$ 无关且目标严格惩罚非零转向。此时普通问题的最优解有 $w=0$，增广问题在 $vK=0$ 处也有此结论。

**代价选择。** [机器人代价模块](../Examples/RobotCost.lean)保留原问题的物理控制平方积分与终端距离罚项。力成为状态后，冻结当前力的瞬时代价 $w^2+s^2$ 不区分不同的 $\nu$。取 $w^2+\nu^2$ 会直接惩罚变化率。若在长度 $h$ 的区间内保持 $(w,\nu)$，则实际力为 $s+t\nu$，该段的运行代价精确等于

$$
\int_0^h \bigl(w^2+(s+t\nu)^2\bigr)\,dt
= h(w^2+s^2)+h^2s\nu+\frac{h^3}{3}\nu^2.
$$

[最优性示例](../Examples/RobotAttainment.lean)利用硬行给出的界证明可行时的最优解存在性，并对初态上的决策平方代价证明唯一性。单段运行代价未包含终端罚项，逐点最优也不推出有限时域最优。[保持段示例](../Examples/RobotHold.lean)验证给定输入在首个 $0.1$ 秒区间的可行性和安全性，不据此推断完整避障或到达目标。

<a id="covered-projection"></a>

#### 正阶输出提取与时间覆盖下的执行投影（P2-04）

从交集保持推到实际执行的安全性，需要分别检查障碍函数的阶数和采样时钟的覆盖范围。前者决定交集中有没有输出约束，后者决定拼接值能否代表实际执行。

| 模块 | 输入条件与可复用结论 |
|---|---|
| [`HOCBF.OutputSafety`](../ILeanSafeAutonomyCBF/HOCBF/OutputSafety.lean) · [HOCBF-040 至 043](TheoremIndex.md#hocbf-040) | $m=0$ 时低层交集为全空间。$m>0$ 时复用 `hobf_nonneg_of_mem`，可从单点或给定时间集上的交集成员关系提取 $b(t,x(t))\ge0$。从时变不变性调用时，还需给定解与完整交集初值。 |
| [`SampledData.Coverage`](../ILeanSafeAutonomyCBF/SampledData/Coverage.lean) · [SD-025 至 028](TheoremIndex.md#sd-025) | 对任意时间集 $I$，`τ.Covers I` 等价于每个 $t\in I$ 恰好属于一个 $[t_n,t_{n+1})$。两组轨迹在所有对应闭段上一致时，其拼接值在 $I$ 上一致。要求后一性质对所有实值轨迹族成立，也可反推出覆盖。这些结论只用时钟和轨迹的取值。 |
| [`Synthesis.HeldProjection`](../ILeanSafeAutonomyCBF/Synthesis/HeldProjection.lean) · [HSD-012 至 014](TheoremIndex.md#hsd-012) | 对给定增广保持执行，`solution_project_on` 用覆盖从 [HSD-008](TheoremIndex.md#hsd-008) 取得包含查询时刻的半开段和两条投影方程。`project_at_switch` 将前一段的末状态与新决策组合。`project_safe_on` 还要求主链与各辅助链为正阶、目标时域上联合交集保持，给出所在段、原输出安全及重构输入合法性。 |

**调用边界。** [HSD-011](TheoremIndex.md#hsd-011) 的点态结论只需核对给定拼接值的联合交集条件、正阶与合法执行。要说明该值来自某个实际保持段，再用 `project_safe_on` 核实覆盖。切换时刻采用新决策，积分通道继续使用实时辅助状态。两段端点状态相等不要求左右导数相等。完整半轴的覆盖可由采样时刻趋于正无穷得到，局部时间集只需验证自身的覆盖，参阅[采样时钟与端点衔接](#sampled)。

<a id="scalar-projection"></a>

#### 标量区间投影与连续、采样执行对照（P2-05）

[标量优化模块](../ILeanSafeAutonomyCBF/Optimization/ScalarInterval.lean)对 `PointProblem ℝ` 给出可以直接计算的最优决策。令硬输入集为 $[\ell,h]$，输入代价在该区间上等于 $(u-r)^2$，置 $u_*=\max(\ell,\min(h,r))$。两条定理均要求软行在 $u_*$ 处允许零松弛。

| 接口 | 条件与结论 |
|---|---|
| [OPT-014](TheoremIndex.md#opt-014) · `isOptimal_project_Icc` | 若 $\ell\le h$，则 $(u_*,0)$ 最优。松弛罚权只需非负。 |
| [OPT-015](TheoremIndex.md#opt-015) · `isOptimal_iff_project_Icc` | 当罚权严格为正时，决策对最优当且仅当 $\ell\le h$ 且该决策对等于 $(u_*,0)$。若端点反向，硬输入集为空。 |

**如何用于采样对照。** [反例 54](../Tests/Counterexamples/HeldComparison.lean)复用[反例 44](../Tests/Counterexamples/HeldHOCBF.lean)的双积分器、两级增益 80、输入盒 $[-1,1]$ 与同一个逐点 QP。此时 $\ell=\max(-1,-160v-6400q)$、$h=1$、$r=0$。硬输入集非空时，零参考值的投影等于[共同控制律](../Tests/Counterexamples/HeldComparisonLaw.lean) $k(q,v)=\max(0,\min(1,-160v-6400q))$。连续控制随状态更新，采样控制仅在采样点求值，段内保持该决策。闭环解的唯一性和每次优化的唯一性分别验证。硬输入集为空时，控制律仍可求值，所得值无法满足原 QP。

**适用范围。** [制动距离检验](../Tests/Counterexamples/HeldBraking.lean)表明，反例 44 的原初态在最大允许加速度下也会越界。为单独检验采样影响，反例 54 从共同初态 $(7/12800,-1/40)$ 出发。[连续解](../Tests/Counterexamples/HeldComparisonFlow.lean)的两层余量始终严格为正，[周期 $1/10$ 的保持执行](../Tests/Counterexamples/HeldComparisonSampled.lean)在 $t=1/20$ 时达到最小位置 $-1/12800$。这一对照只针对给定初态与两条执行。交集中的 $(2/6400,-1/40)$ 使末级行最大值为 $-1$，不足以满足整域可行性要求。详见[反例推导](Assumptions.md#held-comparison-54)与[接口调用](LibraryUsage.md#scalar-projection)。

<a id="robot-effort-55"></a>

#### 机器人保持段上的硬约束与段能量（P2-06）

[反例 55](Assumptions.md#robot-effort-55)复用原有机器人、[增广 QP](../Examples/RobotQP.lean#L66)、[精确段能量](../Examples/RobotCost.lean#L65)及[反例 45 的初值和软行](../Tests/Counterexamples/RobotObjective.lean#L26)。证明中的数值界依赖该初态、直行选择与固定周期，因此保留在测试层，主库和示例均不依赖这些文件。

1. [RobotEffortFlow](../Tests/Counterexamples/RobotEffortFlow.lean)构造解析轨迹并核对增广解与物理解。[RobotEffortRows](../Tests/Counterexamples/RobotEffortRows.lean)从轨迹独立估计物理量和障碍行，[RobotEffortInterval](../Tests/Counterexamples/RobotEffortInterval.lean)推导两条约束的精确阈值。
2. [RobotEffortFeasibility](../Tests/Counterexamples/RobotEffortFeasibility.lean)将两项结果代入原硬输入集，得到整段可行区间及其能量最优点。[RobotEffort](../Tests/Counterexamples/RobotEffort.lean#L90)用原始逐点最优解验证反例，区分同一状态改选决策与从起点换一条轨迹。

<a id="robot-symmetry"></a>

#### 机器人对称性与目标不可达性（P2-07）

控制律的假设、执行拼接和几何界分开验证。下面三个模块只涉及第 3.5 节的机器人模型，沿用主库的采样时钟、分段解与投影，不增加主库依赖。

- [RobotSymmetry](../Examples/RobotSymmetry.lean#L24)调用逐点零转向判据，证明普通与增广的单个保持段均保持对称。横向动力学的证明允许纵向加速度随时间变化。
- [RobotReachability](../Examples/RobotReachability.lean#L50)直接使用相对横坐标的连续性、轨迹所在直线和避障净距，独立于采样方式及 QP。
- [RobotSampled](../Examples/RobotSampled.lean#L29)将各时刻实际最优决策接到 `IsHeldExecution`，用闭段端点衔接和 `Schedule.Covers` 证明拼接结论。几何推论另用 `ClearHolds`。调用方式见[使用说明](LibraryUsage.md#robot-symmetry)。

[两套采样测试](../Tests/RobotSampled.lean#L58)构造半轴执行，另用反例 55 验证运动中的单段对称性。[改变软行的对照](../Tests/RobotTurn.lean#L52)同时验证唯一取优和首段旋转。结论的强弱见[适用范围](Assumptions.md#robot-symmetry)。

### 4. 优化、可行性与分段执行

<a id="joint"></a>

#### 固定时刻与状态的联合可行性（已实现）

原书 §2.5.2（印刷第 17 页，PDF 第 34 页）讨论了 CBF 条件与输入限制发生冲突的可能性。本库提取其中的点态问题。固定 $(t,x)$ 后，令 $D$ 为允许输入集，$C_i$ 为第 $i$ 条约束容许的输入集。下列定义对任意指标族成立。

| Lean 接口 | 数学含义 |
|---|---|
| `jointInputs D C` | 公共输入集 $K(t,x)=D\cap\bigcap_i C_i$ |
| `IsJointlyFeasible D C` | $K(t,x)\ne\varnothing$，即 $\exists u\in D,\ \forall i,\ u\in C_i$ |
| `IsIndividuallyFeasible D C` | $\forall i,\ \exists u\in D,\ u\in C_i$，各条约束可以使用不同输入 |

[联合可行性模块](../ILeanSafeAutonomyCBF/Constraints/JointFeasibility.lean)证明，给出一个公共输入就能逐条证明可行。逆推一般不成立。[项目反例](../Tests/Counterexamples/JointFeasibility.lean)取 $D=[-1,1]$，用 $u=1$ 满足 $u\ge1$，用 $u=0$ 满足 $u\le0$。两条约束同时成立将推出 $1\le0$。这是检验存在量词位置的自建例子。

[仿射约束模块](../ILeanSafeAutonomyCBF/Constraints/Affine.lean)用连续线性泛函 $a$ 和实数上界 $b$ 表示 $a(u)\le b$。上例第一条写成 $-u\le-1$。[输入盒](../ILeanSafeAutonomyCBF/Constraints/InputBox.lean)给定连续线性坐标及各自的上下界。允许集是闭集，可以为空。`InputBox.euclidean` 取有限维欧氏空间的标准坐标，逐分量实现式 (2.19)。[约束行](../ILeanSafeAutonomyCBF/Constraints/BarrierRows.lean)复用 `jointInputs`，用同一个允许输入同时满足 CBF 硬约束和带给定松弛值的 CLF 约束。

<a id="ocp"></a>

#### 有限时域 OCP 与 OCP-CBF（式 (2.17)–(2.20)，已实现）

原书印刷第 14–15 页（PDF 第 31–32 页）的两个问题共享固定初值、时域 $[0,T]$、动力学与输入盒。`OCP` 要求 $T>0$ 且系统的允许输入集恰为给定输入盒。`OCP.Admissible` 要求初值匹配、经典解覆盖整个闭区间、实际输入逐时满足输入界。用欧氏空间实例化状态和输入即可取得原书的二范数。

| 问题 | 可行轨迹 | 最小化的代价 |
|---|---|---|
| [原始 OCP](../ILeanSafeAutonomyCBF/OptimalControl/Problem.lean) | `P.Feasible x u` 另要求式 (2.18) 在每个时刻成立，含两端点 | $\int_0^T \mathcal C(\lVert u(t)\rVert)\,dt+p_t\lVert x(T)-K\rVert^2$ |
| [OCP-CBF](../ILeanSafeAutonomyCBF/OptimalControl/CBF.lean) | `D.Feasible x u δ` 另要求全程满足 $\dot b+\alpha(b)\ge0$ 与 $\dot V+\epsilon V\le\delta_r$ | $\int_0^T [\mathcal C(\lVert u(t)\rVert)+p_t\delta_r(t)^2]\,dt$ |

其中 $P$ 是 `OCP` 数据，$D$ 是 `P.CBFData`。$\mathcal C$ 在非负半轴严格递增，$p_t\ge0$。式 (2.17) 中到达 $K$ 是终端代价的目标，无须满足终端等式。式 (2.20) 用正定连续双线性型取值 $V(x)=B(x-K,x-K)$ 表达原书的矩阵二次型，$\epsilon>0$。该问题只要求实际输入沿给定轨迹满足两行不等式。对定义 2.3、2.4 的全域证书须另行核实。

两个模块分别用 `IsFeasible` 量化满足约束的轨迹和输入，用 `CostIntegrable` 指定实际被积函数在区间上可积。`IsOptimal` 要求候选解可行、代价可积，并且代价不大于任何同样可行且代价可积的候选解。这样可避免把积分对不可积函数的默认值当成可用的目标值。两个问题都已定义最小点谓词，最小点的存在性、唯一性及两个目标的最优值关系仍需另证。

**可行性蕴含。** `exists_slack_iff` 表明，固定 $x,u$ 后，自由实值松弛量可以逐时选为 CLF 行的左端。消去它后仅剩 `P.Admissible x u` 与全程 CBF 硬约束。此处只讨论满足约束，未推断所选松弛量的代价可积或最优。若 $b(x_0)\ge0$ 且对任意 $r<0$ 都有 $\alpha(r)\le0$，[可行性模块](../ILeanSafeAutonomyCBF/OptimalControl/Feasibility.lean)给出更明确的等价关系

$$
D.\mathrm{IsFeasible}\iff
\exists x,u,\quad P.\mathrm{Feasible}(x,u)\land
\bigl(\forall t\in[0,T],\ L_f b(x(t))+L_g b(x(t))u(t)+\alpha(b(x(t)))\ge0\bigr).
$$

[区间判据](../ILeanSafeAutonomyCBF/CBF/Interval.lean) `IsSolutionOn.safe_of_cbf` 同时服务于有限时域问题和[采样执行](#sampled)。证明取 $y(t)=b(x(t))$，由链式法则和 CBF 行得到 $y<0$ 时 $\dot y\ge0$，再用[标量非负性引理](../ILeanSafeAutonomyCBF/Foundations/Nonnegative.lean)排除越界。因此式 (2.20) 的任一可行轨迹和输入在原问题中仍可行。普通 K 类条件只约束非负区间，负值处的符号另作假设。反向推断需要找到一条全程满足 CBF 行的原问题可行轨迹。给定轨迹的条件与问题层面的存在性分开验证，见[回归测试](#validation)。

<a id="piecewise"></a>

#### 有限分段执行、经典解和代价

沿用 [OCP 的初值、时域、控制盒和目标](#ocp)。[分段模块](../ILeanSafeAutonomyCBF/OptimalControl/Piecewise.lean)把采样时钟与段内解接入原问题及 OCP-CBF。末段编号为 $N$，末端取第 $N$ 段的值。状态只在前 $N$ 个内部接点要求衔接。各闭段的方程、输入界和两行条件使用该段自己的端点数据。安全性依次调用 CBF-006、SD-010，不要求后续段有解。

两个分支独立导入分段模块。应用可以分别使用它们。

- [经典解转换](../ILeanSafeAutonomyCBF/OptimalControl/PiecewiseClassical.lean)利用闭段解的拼接引理和单侧导数的唯一性，证明内部速度匹配与原 `Admissible` 等价。连续性、实际控制与实际约束行均无需速度匹配。
- [目标代价](../ILeanSafeAutonomyCBF/OptimalControl/PiecewiseCost.lean)依赖[有限前缀积分](../ILeanSafeAutonomyCBF/SampledData/PrefixIntegral.lean)，按段核对可积性，先在开段上比较实际信号与局部数据，再加和。原目标只计一次终端项。代价等式不依赖经典解转换。

详见[数学条件与反例](Assumptions.md#piecewise)。此扩展没有改变旧的 `Admissible`、`Feasible` 或 `IsOptimal` 定义。

<a id="pointwise"></a>

#### 逐点优化与二次规划（式 (2.21)，已实现）

原书印刷第 16 页（PDF 第 33 页）在每次更新时固定当前状态 $x$。用 `D.pointwise x` 表示这一状态下的问题。决策为一对 $(u,\delta_r)$，目标为 $\mathcal C(\lVert u\rVert)+p_t\delta_r^2$。令

$$
H_x=\{u\in U\mid L_f b(x)+L_g b(x)u+\alpha(b(x))\ge0\},
\qquad R_x(u)=L_f V(x)+L_g V(x)u+\epsilon V(x).
$$

可行性要求 $u\in H_x$ 且 $\delta_r\ge R_x(u)$。松弛量取实数，原式没有给它额外的上下界。由此可以按以下分工复用各层结果。

| 模块 | 职责与适用条件 |
|---|---|
| [约束几何](../ILeanSafeAutonomyCBF/Constraints/InputGeometry.lean) | 每个仿射半空间闭且凸，输入盒凸。标量盒和有限维标准欧氏盒紧，允许为空。一般坐标泛函可能遗漏某些方向，因而不预设任意盒有界。 |
| [逐点优化](../ILeanSafeAutonomyCBF/Optimization/QuadraticProgram.lean) | `PointProblem` 记录硬约束集、软约束左端、输入代价和非负权重。分别定义可行点、可行集、最小点、存在性和唯一性。消去松弛量后，将最小点的存在性归结为硬约束集上的最小化问题。 |
| [二次代价](../ILeanSafeAutonomyCBF/Optimization/QuadraticCost.lean) | 对实内积输入空间，$\lVert u\rVert^2+p_t\delta_r^2$ 在 $p_t\ge0$ 时凸，在 $p_t>0$ 时关于整个决策对严格凸。证明分别处理两个分量，无须为乘积空间指定欧氏范数。 |
| [CBF 与 CLF 的逐点决策](../ILeanSafeAutonomyCBF/Synthesis/CBFQP.lean) | 将式 (2.20) 的数据代入通用问题，按同一对决策变量组织盒约束、CBF 硬约束和松弛 CLF 约束。在有限维、有限行和二次目标条件下得到 QP。 |

**决策对的仿射表示。** `decisionRow` 以 `Option ι × Bool` 编号。每个输入分量对应上下界两行，另有 CBF 和 CLF 各一行。松弛量在 CLF 行左端的系数为 $-1$，在其余行均为零。`pointwise_feasibleSet_eq` 将可行集写为这些半空间的交，因此无论代价函数如何，决策的可行集总是凸集。`pointwise_isQP` 还要求输入空间有限维、坐标数有限且控制代价关于 $u$ 为二次函数。`IsQuadraticObjective` 允许附加线性项与常数项，凸性需另证。

**消去松弛量。** 固定 $u$ 时，把零投影到射线 $[R_x(u),\infty)$，得到 $\delta_r^*(u)=\max(0,R_x(u))$。任意 $u\in H_x$ 都可以配上该松弛量，故式 (2.21) 可行当且仅当 $H_x$ 非空。若 $p_t>0$，每个最优决策都必须采用这个值。若 $p_t=0$，该选择仍然最优，但同一个最优输入可以配上不同的可行松弛量。

**连接 CBF 证书与轨迹。** 在安全状态下，若障碍函数满足定义 2.3 且输入盒紧，则连续的 CBF 左端关于输入可取到最大值。`pointwise_isFeasible_of_cbf` 复用 [CBF-011](TheoremIndex.md#cbf-011) 取得安全输入，再用 [QP-002](TheoremIndex.md#qp-002) 证明存在可行决策对。另一方面，给出式 (2.20) 的任一可行轨迹，`Feasible.pointwise_feasible` 可直接在每个时刻取出实际的可行决策 $(u(t),\delta_r(t))$。反向拼接仍需证明这些控制选择产生覆盖整个时域的解，见[有限时间逃逸反例](../Tests/Counterexamples/FiniteEscape.lean)。

**存在性与唯一性。** 只要 $H_x$ 非空紧，且输入代价和 $R_x$ 在该集上连续，约化代价 $u\mapsto\mathcal C(\lVert u\rVert)+p_t(\delta_r^*(u))^2$ 即可在 $H_x$ 上取得最小值。包含自由松弛量的非空可行集沿松弛方向无界，不能直接假设整个决策集紧。已有最小点时，可行集上的严格凸性给出唯一性。具体到式 (2.21)，`pointwise_hasUniqueOptimum` 假定输入空间为实内积空间、输入盒紧、问题可行、$\mathcal C(\lVert u\rVert)=\lVert u\rVert^2$ 且 $p_t>0$，结论是最优决策对唯一。原书所取 $\mathcal C$ 的严格递增性本身不保证连续性、凸性或二次结构，应逐项核对。

<a id="feedback"></a>

#### 可行反馈的安全与跟踪（已实现）

[`FeasibleFeedback`](../ILeanSafeAutonomyCBF/Synthesis/FeedbackSafety.lean) 要求在每个 $t\ge0$ 和每个安全状态 $z$ 上，同一对 $(k(t,z),\delta(t,z))$ 满足式 (2.21) 的全部约束。`OptimalFeedback` 还要求选到最小点，`OptimalFeedback.feasible` 可直接提供所需的可行性。

1. **先证安全。** 另给出同一个 $b,\alpha$ 的定义 2.3 证书与实际控制律 $k$ 关于时间和状态的联合局部 Lipschitz 性。`FeasibleFeedback.forwardInvariant` 把输入允许性与 CBF 硬约束交给定理 2.1，从而得到每条已有全局解的安全性。此步无需松弛函数连续。[反例三十](Assumptions.md#case-30)证明逐点唯一最优性不足以保证反馈正则性。
2. **再沿安全解估计。** 初值安全时，`FeasibleFeedback.along` 允许在每个 $t\ge0$ 将选择条件代入实际状态 $x(t)$。[反馈跟踪模块](../ILeanSafeAutonomyCBF/Synthesis/FeedbackTracking.lean)使用同一个控制输入和沿解的 $\delta(t,x(t))$，把 CLF 行交给[松弛下降估计](#relaxed)。所需的松弛上界或趋零条件应按这条解核实。
3. **选择跟踪结论。** `safe_and_limsup` 还需要安全集上的统一二次下界，以及一个非负常数作为沿解松弛的上界。`safe_and_tendsto` 在有限维情形自动取得二次下界，另要求沿解松弛趋零。对式 (2.20) 的有限时域可行解，`Feasible.relaxedAlong` 可直接在 $[0,T]$ 上使用区间估计。
4. **核对结论范围。** 证明全局解存在仍需前向完备性或其他存在性依据。仅给出有界正松弛一般不能推出精确收敛。[反例十五](../Tests/Counterexamples/OptimalRelaxation.lean)还表明，即便存在零松弛的联合可行输入，逐点唯一最优决策仍可能持续选择正松弛。

<a id="sampled"></a>

#### 从连续时间反馈到采样执行（已实现）

[采样与保持模块](../ILeanSafeAutonomyCBF/SampledData/Schedule.lean)把实际输入、每段解方程及其时间域分别表示。记采样时刻为 $t_n$，第 $n$ 段的状态为 $x_n(t)$，反馈律为 $k$。

1. **更新时刻。** `Schedule` 只要求 $t_n$ 严格递增，起点可以是任意实数。`Schedule.periodic` 取 $t_n=a+nT$ 且 $T>0$，可推出 $t_n\to+\infty$。`covers_ray_iff` 证明对严格递增的序列，覆盖整个起始半轴的充要条件是采样时刻趋于正无穷。严格递增本身无法排除有限时间内的聚积。
2. **零阶保持。** `IsSampledFeedback` 要求 $u_n=k(t_n,x_n(t_n))$。`hold` 在 $[t_n,t_{n+1})$ 取常值 $u_n$，切换时刻采用新输入。在未覆盖的时刻，`index` 的默认值没有控制意义。[时间覆盖判据](#covered-projection)给出能从实际保持段读取状态的充要条件。
3. **分段解。** `IsExecution` 允许各段使用不同的向量场，并要求 $x_n(t_{n+1})=x_{n+1}(t_{n+1})$。`IsHeldExecution` 还要求 $u_n\in U$，用 $\dot x_n=f(x_n)+g(x_n)u_n$ 验证每个闭区间 $[t_n,t_{n+1}]$ 上的解。上一段的终点取左导数，下一段的起点取右导数，二者可以不同。
4. **全程安全。** [区间安全模块](../ILeanSafeAutonomyCBF/SampledData/IntervalSafety.lean)的 `safe_of_step` 要求每段满足“起点安全则此段始终安全”。从首段的安全初值出发，利用端点相等逐段传递安全性。若已知各段向量场的[区间不变性](#interval)，可直接用 `safe_of_invariant` 完成这一步。`Covers` 保证目标时间域中的每个时刻都落入某个闭段，`stitch_eq` 保证拼接状态在端点处与前后两段均一致。

有限时域上，`safe_prefix` 只要求第 $0$ 至第 $N$ 段安全并有端点衔接。拼接状态在 $t_{N+1}$ 取下一段的初值，因此仍需该点的状态相等，无需第 $N+1$ 段的解方程。无限时域上，若 $t_n\to+\infty$，则 `safe_iff_of_tendsto` 给出全程安全与各闭段安全的等价性。现有拼接使用固定安全集 $C$。若约束在切换时改变，还需另证切换状态属于下一段的安全集。

**状态连续性。** `continuousOn_prefix` 和 `continuousOn_of_tendsto` 分别证明拼接状态在任意有限段前缀上连续，以及采样时刻趋于无穷时在整个半轴上连续。`solution_stitch` 沿闭段使用本段向量场，`solution_hold` 沿半开段使用实际保持信号。切换点处的状态连续性不保证拼接状态在该点可微。

**保持期间的 CBF 充分条件。** [`Synthesis.HeldCBF`](../ILeanSafeAutonomyCBF/Synthesis/HeldCBF.lean)设 $b$ 一阶连续可微，且当 $r<0$ 时 $\alpha(r)\le0$。记本段使用同一保持输入时的 CBF 表达式为

$$
B_n(t)=L_f b(x_n(t))+L_g b(x_n(t))u_n+\alpha(b(x_n(t))).
$$

若已知段首安全，且在整个闭段中都有 $B_n(t)\ge0$，则可用[标量保号引理](#interval)和链式法则证明本段安全。`IsHeldExecution.safe_of_cbf` 把上述条件与初值安全和时间覆盖合并，得到拼接后的安全性。`safe_of_margin` 提供另一种检验方式。令 $\Delta_n=t_{n+1}-t_n$，选取 $L_n\ge0$，验证

$$
B_n(t_n)\ge L_n\Delta_n,\qquad
B_n(t)\ge B_n(t_n)-L_n(t-t_n)\quad(t_n\le t\le t_{n+1}).
$$

两式保证整段 CBF 行非负。第二式的下降界需要独立证明，仅在采样点求得可行决策不会自动给出 $L_n$。核对两式时只可假设段首安全，避免预先假定整段安全。

[裕度正例](../Tests/SampledData.lean)取 $\dot x=u$、$b(x)=x$、$\alpha(r)=r$、$x(0)=2$，每隔一秒更新 $u_n=1-x_n(t_n)$。首段解为 $2-t$，其 CBF 行 $B_0(t)=1-t$ 恰好用尽单位裕度。此后输入为零、状态恒为 $1$。各段均可取 $L_n=1$。在 $t=1$ 处左右导数分别为 $-1$ 和 $0$，状态连续且安全，但在该点不可微。

**与可行性的关系。** 令 $\mathcal D(t)=\{x\mid K(t,x)\ne\varnothing\}$ 表示可行状态域。若决策变量还包括松弛量或辅助输入，要说明投影和量词。下列四个命题需要分别验证。[第 4.2.1 节](#first-order)和[第 4.2.2 节一般理论](#high-order)分别给出一阶行与高阶行的沿解保持和一步后继可行的充分条件。

1. **点态可行**要求 $x\in\mathcal D(t)$。对盒约束与单条仿射行，可按每个系数的符号选择对应端点。多行需要共同可行点。
2. **可行域保持**要求沿指定闭环，初始属于 $\mathcal D(t_0)$ 的解在后续仍属于 $\mathcal D(t)$。若只证明了一个内近似集合的不变性，初值也限于该内近似。
3. **递归可行**要求在明确的控制选择与后继关系下，由 $x_k\in\mathcal D(t_k)$ 推出 $x_{k+1}\in\mathcal D(t_{k+1})$。扰动、后继不唯一和求解器多解时，分别说明是对某个还是对所有允许的选择成立。
4. **采样间安全**要求每个保持区间内原安全约束都成立，再拼接区间。还须说明更新时刻覆盖整个时间域，例如排除有限时间内无限次触发。

**单积分器的精确周期界。** [可导入的采样示例](../Examples/SampledIntegrator.lean)取 $\dot x=u$、$U=\mathbb R$、$b(x)=x$、$\alpha(s)=s$ 和 $u_n=-x_n(t_n)$。若用 $z_n=x_n(t_n)$ 表示采样值，则对 $0\le s\le T$ 有

$$
x_n(t_n+s)=(1-s)z_n,\qquad z_{n+1}=(1-T)z_n.
$$

示例为每个初值构造分段执行，并用导数为零的差函数证明任意符合该反馈的执行在各段上都满足此公式。对固定的非负初值，`safe_iff` 把全程安全刻画为 $z_0=0$ 或 $T\le1$。因此 `safe_period_iff` 给出的统一条件是 $0<T\le1$。当 $T=1$ 时第一段终点达到零，此后保持为零。若 $T>1$，从 $z_0=1$ 出发就在首段终点得到 $1-T<0$。该周期界只适用于上述模型和控制律。取 $T=1,z_0=1$，首段 $t=1/2$ 的状态为 $1/2$，保持输入为 $-1$，CBF 行等于 $-1/2$。此时系统仍然全程安全，说明系统保持安全时，整段 CBF 行也可能有负值。

**反例十七 · 两秒保持。** 把输入集收紧到 $[-1,1]$，令 $t_0=0$、$T=2$、$z_0=1$。采样值在 $1$ 与 $-1$ 间交替，各次更新的输入都满足 $u_n+z_n=0$，且 $u_n\in[-1,1]$。然而首段 $x_0(3/2)=-1/2$、$x_0(2)=-1$。在 $t=2$ 输入切换到 $1$ 时，状态已经越界。

**反例十八 · 所有采样状态均安全。** 保持同一条轨迹，改取 $b(x)=x^2-1/4$ 和 $\alpha(s)=3s$。各采样时刻都有 $b(z_n)=3/4$，并且 $2z_nu_n+3b(z_n)=-2+9/4=1/4>0$。然而 $x_0(1)=0$，此时 $b(x_0(1))=-1/4<0$。因此，即便每次更新时都同时核对了状态安全与 CBF 行，仍可能遗漏两次更新之间的越界。

**反例十九 · 时间覆盖不足。** [聚积时刻序列](../Tests/SampledData.lean)取 $t_n=1-1/(n+1)$。它从零开始严格递增，但对所有 $n$ 都有 $t_{n+1}<1$。每个有限前缀都包含其最后一个采样点，却没有任何一段覆盖时刻 $1$。

<a id="penalty"></a>

#### 第 4.1 节 · 罚函数方法与点态可行性

[第 4 章覆盖表](Chapter4Coverage.md#penalty)对应原书式 (4.1)、定理 4.1、推论 4.1 和例 4.1–4.2。两个分支分别回答“给定罚权是否有输入”和“能否对整个状态域选定同一组罚权”。

**给定罚权。** 对单条仿射行 $a(u)\le d$，`Constraints.BoxSupport` 在非空紧输入集上证明可行当且仅当 $\max_{u\in U}(d-a(u))\ge0$。在有限维欧氏输入盒上，先检查各分量下界不高于上界，再对非负系数取下端、负系数取上端。`Synthesis.HOCBFMargin` 证明该行的松弛值恰为 `hocbfValue`。不同硬行可以选出不同顶点，整组约束仍需共同输入。

**统一选权。** `Feasibility.Penalty` 将原书 $p_{i+1}$ 记为 `p i`。全零权把递推末行和自治展开同时化为 $L_f^m b+L_gL_f^{m-1}b\,u$。`Feasibility.Extrema` 为实数上下确界显式检查非空性及所用方向的有界性。`Feasibility.Zero` 先选罚权再遍历加权初值域。定理 4.1 的 $U_{\max}\le F_{\min}$ 使任意合法输入通过零权行，推论 4.1 在 $0\in U$、$L_f^m b\ge0$ 时直接取 $u=0$。任何参与递推的零权都会破坏第 3 章证书要求的严格递增性。

**严格正权。** [反例 58](Assumptions.md#penalty-58)和[反例 59](Assumptions.md#penalty-59)分别检验推论与定理的统一严格正权加强版。可证的修正条件有三种。

| 模块 | 假设与可复用结果 |
|---|---|
| `Feasibility.Positive`，紧域 | 低阶层值和固定输入的递推末行在零权处联合连续，紧域内零权初值交集的各点有严格可行输入，则零权附近的各组罚权在各自交集上均可行。指定初值的全部初始层在零权时严格为正，还可选任意小的统一正权并保留该初值 |
| `Feasibility.Positive`，定量界 | 若零权时每点有裕度至少 $\delta>0$ 的输入，同一输入在 $0<r\le\eta$ 时的递推行损失至多 $Cr$，$C>0$，则相等罚权 $0<r\le\min(\eta,\delta/C)$ 可用。无需紧性 |
| `Feasibility.SecondOrder` | 二阶线性增益的两种末行都在零权值上增加 $(p_1+p_2)\psi_1-p_1^2 b$。若 $b\le B$、零权逐点裕度至少为 $\delta$ 且 $p_1,p_2\ge0$，则 $p_1^2 B\le\delta$ 足以保证加权交集内可行，允许边界取等 |

这三种结果只涉及点态可行。递推行的正权结果若用于原书展开，还需证明两种表达一致。指定初值的保留、闭环安全与递归可行各有独立前提。

<a id="first-order"></a>

#### 第 4.2 节引言与第 4.2.1 节 · 一阶约束的可行性保持

[逐式覆盖表](Chapter4Coverage.md#first-order)记录定义 4.1–4.3、引理 4.1 及定理 4.2–4.3 的适用范围。实现将四种量词分开。

| 层次 | 能够推出的结论 | 需要单独核查的条件 |
|---|---|---|
| 同一状态 | 定义 4.2 要求 $\forall x\in X,\ \exists u\in D(x),\ \forall i,\ u\in C_i(x)$。引理 4.1 对单条仿射行证明输入盒和对应的放宽区域有相同的可行性 | 输入盒非空。系数变号时逐坐标选取极值端点。放宽区域内给定的输入可能越出盒，额外硬行仍需共同见证 |
| 给定闭环解 | 定理 4.2 由初始可行及全段式 (4.13) 保持各时刻原安全行的可行性 | 在状态域内使用同一个极值输入、$C^1$ 可行裕度及负半轴保号的增益延拓。还要另证实际控制满足输入界与原安全行 |
| 允许的后继 | 定义 4.1 在合格状态要求至少有一个后继，并对每个允许的后继验证原问题可行 | 归纳还需保持状态域与辅助非负条件。`HasCertifiedHold.endpoint` 只需要存在合格的连接。要证明给定执行的段内性质，使用 `IsCertifiedHoldOn` |
| 整段共同控制 | 定理 4.3 先给出原行与候选行的点态共同见证，再用固定极值输入构造沿解满足两行的控制律 | 状态型候选函数须单独验证一阶相对阶、非负漂移、$L_g\psi=\gamma L_g b$（$\gamma>0$）及零输入可用。还需 $b_F,\psi$ 初值均非负、增益条件、可行裕度可微及留在域内的解 |

**从式 (4.14) 到式 (4.17)。** 定义 4.3 把候选量写成辅助行与原安全行之差。`IsCandidateOn` 负责代数判别，`IsClassicalCandidateOn` 另要求原输出和辅助障碍在指定域的每一点可微。后者通过 `Feasibility.Invariant` 与真实闭环解相连，再由 `Synthesis.FeasibilityQP` 解释残差行，见[定理与反例](Chapter4Coverage.md#classical-candidate)。若残差直接依赖输入，`residualRow` 把式 (4.15) 作为附加仿射行。若它仅依赖状态且具有一阶相对阶，式 (4.16) 使用候选函数自己的 CBF 行。两种情形都要与原行共享控制。`Synthesis.FeasibilityQP` 保留式 (4.17) 的动力学、初值及 CLF 松弛，区分逐点可行、全时域可行与最优解存在。共同反馈途径还要验证辅助 CBF、局部 Lipschitz 反馈和闭环前向完备性。

**局部表示与状态延拓。** [`Feasibility.CandidateDomain`](../ILeanSafeAutonomyCBF/Feasibility/CandidateDomain.lean) 只直接依赖 `Feasibility.Candidate` 这一项项目模块，由总入口单独公开导入。沿用 `IsCandidateOn` 的既有语义，`IsLocalCandidateOn` 允许替换工作域外的表示，`IsStateCandidateOn` 显式指定用于求导的环境空间函数。`SameCandidateRowAt` 对比状态值和系统使用的两个 Lie 项。域内导数的唯一性、方向相切等判据均不引入额外优化依赖。见[来源与适用条件](Chapter4Coverage.md#candidate-domain)。

[`IsFeasibleWithRow`](../ILeanSafeAutonomyCBF/Synthesis/FeasibilityQP.lean#L186) 对 `FeasibleWithRow` 中的状态、控制和松弛函数作存在量化。它与给定状态的 `pointwiseWithRow` 共用硬行，分别检查整段轨迹与单点输入。[FEAS-064](TheoremIndex.md#feas-064) 要求选择的输入在同一条解上实际执行。[FEAS-066](TheoremIndex.md#feas-066) 复用 CBF 前向不变性和前向完备性来产生这条解。

**变号与对称输入。** 式 (4.18)–(4.21) 将含零输入区间 $[l_i,h_i]$ 缩到半径 $r_i=\min(|l_i|,h_i)$ 的对称子区间。行 $a(u)\le d$ 在所得盒中的精确裕度为 $d+\sum_i |a_i|r_i$。[反例 63](Assumptions.md#symmetric-63) 中输入行 $(x,-1)$ 处处非零，裕度 $x+2+|x|$ 在零点不可微。应用沿解定理前，须另证所需正则性，或给出满足相同正则性与辅助行条件的下界并核对初值。

**光滑可行下界。** [`Feasibility.LowerBound`](../ILeanSafeAutonomyCBF/Feasibility/LowerBound.lean) 通过 `Feasibility.HighOrder` 同时取得一阶行、自治末行、沿解链式法则和紧输入集裕度判据。`HasFeasibilityLowerBound` 只存放非负缩放与逐点合法见证。沿实际闭环解的推论另行要求可微性、初值、解留域及比较条件。旧的 `Invariant` 与 `Comparison` 保留原接口。[回归验证](../Tests/LowerBound.lean#L24)从新判据重建两个原有结论。

**保持过程和端点。** [`Dynamics.ConstantInput`](../ILeanSafeAutonomyCBF/Dynamics/ConstantInput.lean) 给出时间平移和闭区间常输入解的唯一性。它只用动力系统的已有局部 Lipschitz 条件。[`Feasibility.CertifiedHold`](../ILeanSafeAutonomyCBF/Feasibility/CertifiedHold.lean) 将时钟、输入和轨迹列作显式参数，依赖原 `Recursive` 端点定义，可通过 `.forget` 将新证书用于原一阶和高阶后继定理。[`Synthesis.HeldFeasibility`](../ILeanSafeAutonomyCBF/Synthesis/HeldFeasibility.lean) 再接入采样时钟和拼接状态，区分闭段旧命令与半开区间上的实际信号。见[定理及依赖](Chapter4Coverage.md#certified-hold)。

**半开区间的两条证明路线。** `CBF.HalfOpen` 把闭段比较限制到每个短区间，利用左极限补足终点。`Feasibility.Endpoint` 将这一引理用于数值行和状态候选，又独立给出从逐点见证到终点见证的极限证明。`Synthesis.HeldEndpoint` 只依赖这组结果和采样解，使用实际信号在半开段上的辅助行。[与指定保持段的组合](../Tests/Endpoint.lean#L98)在使用层完成，证书类型没有成为数值比较的前提。见[反例 75](Assumptions.md#endpoint-switch-75)。

<a id="high-order"></a>

#### 第 4.2.2 节一般理论 · 高相对阶约束的可行性保持

[逐式覆盖表](Chapter4Coverage.md#high-order)列出式 (4.22)–(4.27)、定理 4.4–4.5 及注 4.1 的证据。对自治输出和正阶 $m=n+1$，令 $w=\psi_n$。把实际递推末行写成 $H_m(x,u)=L_fw(x)+L_gw(x)u+\alpha_m(w(x))$，就可以在 $w$ 上复用一阶的盒约束、可行裕度与候选函数结论。Lean 从零编号，末级增益为 `α n`。将该行改写为原书式 (4.22) 还需验证展开中各项的可微性和末行控制系数一致性。

| 结论 | 证明路径和适用范围 |
|---|---|
| 式 (4.23)–(4.24) | 对非空输入盒，单行可行性等价于放宽后的可行性。若 $\bar u$ 在整个状态域内都使末行最大，则 $B(x)=H_m(x,\bar u)\ge0$ 等价于该行可行。结构链和逐坐标非正的控制系数保证可以取盒下端点。 |
| $B$ 的相对阶 | [反例 64](Assumptions.md#high-degree-64)中 $H_2=-u$，故 $B\equiv1$。在线性末级增益下单独检查控制项是否抵消。另一充分条件是在非空域内有结构链、$B$ 可微，并且辅助行与原行之差对任意输入取值相同。 |
| 定理 4.4 | 给定留在域内的闭环解、固定极值输入、初始可行性、$C^1$ 裕度和负半轴保号的增益延拓，沿解落实式 (4.25) 即可保持末行输入集非空。要保持高阶交集和原输出安全，另需高阶初值、结构链、逐级保号及实际控制全程满足末行。 |
| 定理 4.5 | 若式 (4.26) 的残差依赖输入，要求同一个控制使末行和残差均非负。若残差仅依赖状态，则在候选条件下分别给出三行的共同输入、实际执行原行和候选行时的保持结论，以及固定极值输入解上的构造。后者需给定域内解、裕度与候选函数的非负初值、裕度可微性及增益条件。[反例 65](Assumptions.md#high-candidate-65)排除了任意满足候选行与输入界的控制都能保持末行可行的推断。 |

**式 (4.27) 的两种时域。** `OptimalControl.HighOrder` 用高阶末行替换式 (2.20) 的一阶行，保留初值、动力学、输入界和 CLF 松弛，并允许一族附加硬行。取一阶、相同增益和空附加族就得到原可行性条件。`HighOptimal` 另要求平方输入代价、代价可积和全局比较。`Synthesis.HighOrderFeasibility` 把整段可行解接到各时刻的逐点可行决策。在有限维实内积输入空间内，有限个盒指标和附加行给出有限 QP。由共同反馈构造整段可行解还须核实辅助 CBF、初值、反馈选择、局部 Lipschitz 性和前向完备性。

**直接残差分支。** [`Synthesis.DirectResidual`](../ILeanSafeAutonomyCBF/Synthesis/DirectResidual.lean) 复用 `HighOrderFeasibility` 的单行与逐点判据，先比较两个行值，再接入整段问题。对斜率分别为 $-1,-2$ 的两条标量行提供区间精确解。二阶模型、显式轨迹和整段存在的逆向推论留在测试层。见[条件与结论](Chapter4Coverage.md#direct-residual)。

**多行和后继。** 注 4.1 允许各原约束阶数不同。若共用一个允许的极值输入，各行裕度同时非负等价于联合可行。增广问题还需核查附加行与原行有公共输入。要接入定义 4.1，须提供后继存在性，并为每个允许的后继给出验证了辅助行的实际保持段。

<a id="acc-example44"></a>

#### 第 4.2.2 节例 4.4 · 含阻力 ACC 的可行性与速度上界

[式 (4.28)–(4.35)](Chapter4Coverage.md#acc-example44)沿用[例 4.3 的力输入模型](../Examples/ACCResistance.lean)。对 $v>0$ 和 $p_1,p_2>0$，记 $H$ 为实际二阶末行，$B=H(x,u_{\min})$ 为精确最大裕度。删去阻力项得到的 $\widehat B=B-F_r(v)/M$ 是下界。取 $\sigma=p_1+p_2$，以 $L=\widehat B/\sigma$ 作为辅助障碍，对应式 (4.31) 的归一化。沿解有

$$
\sigma L\le B,\qquad \dot L+\sigma L=H(x,u)+\varphi(x).
$$

两个关系在证明中的用途不同。由下界可从 $L\ge0$ 推出 $B\ge0$。若实际输入满足 $H(x,u)\ge0$ 且 $\varphi(x)\ge0$，行等式保证辅助行也成立。直接对 $B$ 求导还会引入阻力导数，使用原有精确残差接口前须另证其假设。

| 复用层次 | 实现与适用条件 |
|---|---|
| 通用比较 | [`HighFeasibilityComparison`](../ILeanSafeAutonomyCBF/Feasibility/Comparison.lean#L43) 要求 $\sigma>0$、统一最大化输入 $\bar u$ 和上述下界。其 `row`、`rate` 按 Lie 行值核对等式和 $L_f\varphi+L_g\varphi\,\bar u\ge0$。当 $\varphi\ge0$ 且候选增益在非负半轴上为 K 类时，三行有共同合法输入当且仅当 $B\ge0$。[FEAS-055、FEAS-056](Chapter4Coverage.md#acc-comparison) 的逐点判定无需 $L\ge0$，也未假设 $L,\varphi$ 可微。 |
| 沿解保持 | 将 Lie 行值解释为沿解的经典导数须核对可微性。单用辅助行保持原行可行时，检查 $L$ 的初值、光滑性及增益符号。要同时保持 $L,\varphi$ 非负，两者初值都应非负，解须留域。[FEAS-057](TheoremIndex.md#feas-057) 对实际共同执行要求两者均为 $C^1$。[FEAS-058](TheoremIndex.md#feas-058) 对固定最大化输入的解将这一正则性要求放宽为域内各点可微。 |
| ACC 实例 | [`ACCMargin`](../Examples/ACCMargin.lean)联系力界、精确裕度与保守裕度。[`ACCCandidate`](../Examples/ACCCandidate.lean)处理辅助行、系数匹配、候选函数及速度上界。[`ACCComparison`](../Examples/ACCComparison.lean)在正速度域实例化通用比较条件。[`ACCExactDegree`](../Examples/ACCExactDegree.lean)求出精确裕度的相对阶与残差判据。[`ACCRestricted`](../Examples/ACCRestricted.lean)把制动极值与受限域证书联系起来。 |

[反例 66](Assumptions.md#case-66)中，满足式 (4.35) 且全程执行候选行的反馈仍会耗尽原行的可行裕度。失效时的状态仍在高阶交集内，因此也排除了该组增益在整个交集上的有界输入 HOCBF 证书。正速度域之外的原始符号阻力模型和第 4.3 节的控制问题不在本例验证范围内。

<a id="acc-case"></a>

#### 第 4.3 节 · 可复用的优化结论与车辆案例分开维护

[`Optimization.RelaxedInterval`](../ILeanSafeAutonomyCBF/Optimization/RelaxedInterval.lean)从逐点问题、输入几何、二次代价三个模块导入证明所需的接口。其变量是区间端点、参考值、尺度、仿射松弛行与权重。质量、阻力和具体增益只在案例层实例化。`ScalarInterval` 的投影定理可以在不需要松弛时直接给出解，新增结果也覆盖最优松弛严格为正的情形。

| 证明对象 | 依赖关系与职责 |
|---|---|
| [力与加速度换算](../Examples/ACCUnits.lean) | 只导入 `Examples.ACCMargin`，复用 `Model.force_iff`。表 4.1、QP 输入块及首步最优性在[测试层](../Tests/ACCUnits.lean)实例化。[误判测试](../Tests/ACCUnitMismatch.lean)直接用原物理输入集和实际加速度作对照。 |
| [物理 QP](../Examples/ACCQP.lean) | 复用例 4.4 的联合判据、速度跟踪输出及通用 `hocbfQP`。加速度代价使用含阻力的实际输入关系。 |
| [矩阵](../Examples/ACCMatrix.lean)和[区间](../Examples/ACCInterval.lean) | 保留原印刷行，用显式坐标验证两个符号。约化后通过主库接口证明最优解存在、唯一的条件。 |
| [增益](../Examples/ACCGains.lean)与[制动距离](../Examples/ACCStopping.lean) | 复用导数比较、实际保持执行和相对阶定义，检查速度上界与独立的制动距离约束。 |
| [单独制动 QP](../Examples/ACCStoppingQP.lean)、[恒力解](../Examples/ACCStoppingFlow.lean)和[保持条件](../Examples/ACCStoppingHold.lean) | 分别处理点态最优、连续动力学和由制动距离推出的后继可行性。[反例 80](Assumptions.md#stopping-hold-80)将三者用于同一初态。 |
| [共同可行域](../Examples/ACCCostFlow.lean)与[积分代价](../Examples/ACCCost.lean) | 表 4.1 车辆的所有合法恒力均有一段可行解。分别检验固定状态的目标平移、实际移项积分及纯加速度平方积分的全局最小点。 |
| [保持段包络](../Examples/ACCHoldBounds.lean)和[递归](../Examples/ACCSampled.lean) | 在零阶保持下由采样时数据界定整段状态，调用高阶链和采样前缀归纳。 |
| [解存在性](../Examples/ACCHoldExistence.lean) | 将向量场的速度参数截断到紧区间，调用全局 Lipschitz 存在定理，证明实际段上截断不起作用。 |
| [最优力](../Examples/ACCOptimalForce.lean)和[恒力解](../Examples/ACCOptimalFlow.lean) | 对同一个物理 QP 和同一段真实解分别给出采样时加速度约束、阻力斜率界与加速度保号。 |
| [速度](../Examples/ACCOptimalSpeed.lean)、[安全层](../Examples/ACCOptimalLevels.lean)和[裕度](../Examples/ACCOptimalMargin.lean) | 从初始最优性和实际流分别推出速度与候选值、两层距离条件、重新求解的精确裕度。 |
| [多步执行](../Examples/ACCOptimalExecution.lean) | 组合三条闭段估计，先证后继存在且留域，再调用 [SD-029](TheoremIndex.md#sd-029) 构造执行。时钟覆盖与任意执行的全程保证单独证明。 |
| [误差估计](../Examples/ACCOptimalRate.lean)与[目标触达](../Examples/ACCOptimalTarget.lean) | 比较力与松弛的联合代价，由阻力单调性得到段内误差估计。对有限前缀调用 SD-035–040，再用 `Run.toPrefix` 接入表 4.1 的执行。 |

模型、表中数据和反例均不从主库总入口导出。参见[第 4.3 节覆盖](Chapter4Coverage.md#acc-case)与[独立下游](LibraryUsage.md#acc-case)。

### 5. 第 4–10 章的复用条件

| 方向 | 可共享的结果 | 接入前独立核查的条件 |
|---|---|---|
| 第 4 章可行性 | [单行裕度与罚权可行条件](#penalty)、[一阶可行域保持与后继条件](#first-order)、[高阶末行与共同控制](#high-order)、[保守辅助障碍比较](#acc-example44) | 新增硬行须共用输入。原 OCP 初始可行、强化后的末行初始可行、高阶初值、闭环沿解保持及实际采样后继可行分别核查 |
| 第 5.1 节参数学习 | 标准 SP1、搜索 LP、实际回放 | [评分与回放](Chapter5Coverage.md#replay)沿同一轨迹，区分预测域、方向可行集和物理输入集 |
| 第 5.2.1–5.2.3 节 | 定理 3.2、固定时长 OCP、可行域内近似 | [定理 5.1 条件版](Chapter5Coverage.md#theorem51)核对高阶初值与共同控制。全体起点的结论另需覆盖。有限样本准确率不提供全域前提 |
| 式 (5.22) 与第 5.2.4–5.2.5 节 | 原问题、学习行、实际执行前缀 | [增广决策](Chapter5Coverage.md#augmented)复用原目标和 CLF。训练替换与真实重放分开验证。平移标签先检查物理对称性 |
| 第 5.2.6 节 | 多步标签、完整保持段、平衡点与目标触达 | [复合障碍](Chapter5Coverage.md#composite)保留全部硬行，在物理可行初态域上比较。正标签要求前面各段最优执行、末次 QP 可行。完整执行另需末次最优解和末段轨迹。核验目标触达时还要证明进展条件或直接给出到达时刻 |
| 第 6 章自适应 | 非负标量递推、增广与投影 | PACBF 允许 $p_i=0$ 时证明带权比较。RACBF 同时维持 $b-r\ge0$ 和 $r\ge0$。严格正性、必要性和每步 QP 可行性分别核验 |
| 第 7 章事件触发 | 共同输入、递推一致性、监测界与鲁棒行 | [一阶单段安全](#robust-hold)在输出为零时利用严格速差界。[高阶单段安全](#high-hold)在全部约束成立且末个受约束层为零时验证严格进入，再向低阶逐层传递。[多段延续](#multi-hold)只拼接物理状态。每次更新须核实新段证书，另证目标时域覆盖 |
| 第 8 章 OCBF | 参考输入与在线 QP、跟踪误差 | 计入参考信号的时间导数。软 CLF 下降式保留松弛项。逐点 QP 最优不蕴含原轨迹全局最优。有限时间恢复需要定量增长界 |
| 第 9 章交通 | 跟车间距、冲突搜索、规划与执行 | $b=x_p-x_i-\varphi v_i-\delta$ 对自车输入的系数为 $-\varphi$。$\varphi=0$ 时检查二阶初值，若前车也加速，应显式处理其加速度。更换冲突对象后重新验证初始条件 |
| 第 10 章机器人 | TORQ、覆盖几何、HOCBF、软跟踪 | 定理 10.1 只需覆盖与圆盘对间距，等号允许相切。算法 5 的找到可行轨迹与定义 10.4 的不存在更优轨迹要分开。式 (10.40) 印为 $(z-y_o)^2$，与球心 $(x_o,y_o,z_o)$ 的记号不一致，应保留对照并核定模型 |

<a id="layout"></a>

## 四、目标目录

下图包括已实现的文件和长期规划。花括号列出同一目录下的文件，省略的文件后缀均为 `.lean`。后续模块在有实际声明、可编译且有测试时再创建。

```text
iLean_safeAutonomyCBF/
├─ ILeanSafeAutonomyCBF.lean             # 库总入口，导出控制、优化、采样、高阶安全与可行性保持结论
├─ ILeanSafeAutonomyCBF/
│  ├─ Foundations/
│  │  ├─ {ClassK, ExponentialBound, Nonnegative, RelaxedBound, TrackingBound}
│  │  └─ {Comparison, QuadraticComparison}
│  ├─ Dynamics/
│  │  ├─ {ControlAffine, ClosedLoop, Trajectory, ConstantInput, Continuation, GlobalExistence, LocalGrowth}
│  │  ├─ {LieDerivative, TotalDerivative, RelativeDegree, TimeVaryingRelativeDegree}
│  │  ├─ {InputDegree, ModelMatching}
│  │  └─ {ChannelDegree, Augmentation, Boundedness}
│  ├─ Invariance/
│  │  ├─ {Basic, Intersection, RegularBoundary, Interval, Nagumo}
│  │  └─ {TimeVarying, SafeExistence}
│  ├─ Stability/Exponential
│  ├─ CBF/{Basic, Restricted, ForwardInvariance, Interval, HalfOpen, Violation, Reciprocal}
│  ├─ CLF/{Basic, ExponentialStability, Relaxed, Tracking}
│  ├─ HOCBF/
│  │  ├─ {Chain, HOBF, InitialGains, Strict, Basic, OutputSafety, Expansion}
│  │  ├─ {Book, ForwardInvariance, AlongSolution}
│  │  ├─ {AuxiliaryBounds, Integral, DirectChannels, DirectCoefficient}
│  │  └─ {IntegralSafety, Interval, AuxiliaryBoundedness}
│  ├─ Constraints/
│  │  ├─ {Affine, JointFeasibility, OpposedRows, ScalarBounds, InputBox}
│  │  ├─ {InputGeometry, Attainment, BarrierRows, BoxSupport}
│  │  └─ {ConflictFree, SymmetricBox}
│  ├─ Optimization/{QuadraticCost, QuadraticProgram, ScalarInterval, RelaxedInterval}
│  ├─ Feasibility/
│  │  ├─ {Penalty, Extrema, Zero, Positive, SecondOrder}
│  │  ├─ {Barrier, Invariant, Forward, Existence, Family, RowBridge, Recursive, FiniteHorizon, CertifiedHold, Candidate, CandidateDomain}
│  │  └─ {HighOrder, HighOrderControl, Endpoint, Comparison, LowerBound}
│  ├─ SampledData/{Schedule, BrakingLoss, StoppingMargin, TrackingError, Coverage, IntervalSafety, PrefixIntegral}
│  ├─ Adaptive/{WeightedChain, PACBF, WeightSelection, ConstantChain, Strict, Objective, ObjectiveSublevel, Tracking, TimedForce, Recovery, RobustGap, RACBF, Relaxation, RelaxationInput, RelaxationTracking, TrackingConvergence, RelaxationNoise, RelaxationGap, RelaxationProjection, RelaxationStep, RelaxationThreshold, RelaxationHold, Existence, ComparisonTrajectory, Hybrid}
│  ├─ Robust/Bounds
│  ├─ EventDriven/
│  │  ├─ {Error, Trigger, Reset, Hold}
│  │  ├─ {Envelope, Extrema, StrictBoundary, RobustRow, Safety, Program}
│  │  ├─ {SecondOrder, HighTrigger, HighJet, HighChain, HighBoundary}
│  │  ├─ {HighExtrema, HighRow, HighSafety, HighProgram}
│  │  ├─ {Dwell, Coverage, LowSequence}
│  │  └─ {Restart, HighPiece, HighSequence}
│  ├─ OptimalControl/{Problem, Conjunction, CBF, Feasibility, QuadraticBounds, HighOrder, Reference}
│  ├─ OptimalControl/{Piecewise, PiecewiseClassical, PiecewiseCost}
│  ├─ OptimalControl/{CostShift, SquaredEffort}  # 轨迹目标比较与平方积分
│  ├─ Synthesis/
│  │  ├─ {CBFQP, FeedbackSafety, FeedbackTracking, HeldCBF, HeldEndpoint, HeldFeasibility, FeasibilityQP}
│  │  ├─ {HOCBFQP, HOCBFQPGeometry, HOCBFMargin, HeldSafety, HeldProjection}
│  │  ├─ {HighOrderFeasibility, DirectResidual}
│  │  ├─ {AdaptiveQP, AdaptiveAttainment, AdaptiveProcess, AdaptiveFeasibility, AdaptiveRetarget, DisturbedHold, AdaptiveConsistency, AdaptiveHoldMargin}
│  │  ├─ {RelaxationQP, RelaxationGeometry, RelaxationFeasibility, RelaxationFeedback}
│  │  ├─ {AdaptiveComparison, AdaptiveBoundary, AdaptiveSimulation, AdaptiveExecution, AdaptiveDimension, AdaptiveTracking}
│  │  ├─ {OCBF, OCBFContinuous, OCBFGeometry, OCBFHold}
│  │  └─ {RecoveryQP, RecoveryOptimum, RecoveryCost, RecoveryExecution}
│  ├─ Recovery/{Robust, Deadline, PositiveDegree, Recursion, Authority, Phase, FiniteTime}
│  ├─ Learning/
│  │  ├─ {Online, Activation, GuidedStep, ParameterSearch, Replay}
│  │  ├─ {StateLabels, CertifiedRegion, GlobalRestarts, AugmentedQP}
│  │  ├─ {ContinuousLabels, ClosedRegion}
│  │  ├─ {FeedbackTraining, FeedbackReplay, Generalization, Horizon}
│  │  ├─ {ReplayChoice, RegularDepth, StoppingRate, AugmentedHold}
│  │  ├─ {FeedbackGuarantee, AugmentedMargin}
│  │  ├─ {FeedbackTranslation, TranslatedReplay}
│  │  ├─ {ScoreDerivative, TransverseEvent}
│  │  ├─ {ReplayDiagnosis, SearchPriority}
│  │  ├─ ScoreEvidence                 # 首次取等及执行证据
│  │  └─ {PowerSmooth, PowerChain, RowDerivative}
│  ├─ Specifications/TORQ
│  ├─ Geometry/DiskCover
│  ├─ Applications/Traffic/{Headway, Coordination, Scenarios}
│  └─ Applications/Robotics/{GroundRobot, RuleDriving, Quadrotor}
├─ Examples/
│  ├─ RobotLearning.lean                 # 式 (5.13)–(5.19)，学习参数的适用域
│  ├─ {RobotDisks, RobotDiskGeometry, RobotDiskRows}.lean  # 双圆盘模型、几何和二阶行
│  ├─ {RobotDiskOCP, RobotDiskDetour}.lean  # 物理可行初态和分段绕行
│  ├─ {RobotDiskPair, RobotDiskPairQP, RobotDiskPairBrake}.lean  # 双盘几何、联合 QP 和连续制动
│  ├─ {RobotCapSteps, RobotCapInvariant, RobotCapBounds}.lean  # 样本递推与整数证书
│  ├─ {RobotCapQP, RobotCapStitch, RobotCapWindow}.lean  # 逐点最优、拼接与连续安全
│  ├─ {RobotDiskHold, RobotDiskPolicy, RobotDiskPrefix}.lean  # 精确保持、最优策略和闭段拼接
│  ├─ {RobotDiskStop, RobotDiskLearning}.lean  # 静止最优解和学习约束
│  ├─ SingleIntegrator.lean             # 单积分器模型、证书与显式解
│  ├─ SafeAndConvergent.lean            # 同一条解上的安全性与收敛性
│  ├─ SampledIntegrator.lean            # 采样单积分器的执行与精确周期界
│  ├─ UnknownPlant.lean                 # 非仿射真实场与双积分模型
│  ├─ DoubleIntegrator.lean             # 位置二阶、速度一阶与沿解求导
│  ├─ AdaptiveCruiseControl.lean        # 例 2.1、3.1、3.2 的动力学和两类约束
│  ├─ ACCFeasibility.lean               # 原书参数、初值交集与有界输入判据
│  ├─ ACCSpeedFeasibility.lean          # 加入速度下界后的精确输入区间
│  ├─ ACCSpeed.lean                     # 速度指数下界及正速度域的保持
│  ├─ ACCSafety.lean                    # 线性与二次增益的沿解安全性
│  ├─ ACCTracking.lean                  # 速度误差与平方控制代价
│  ├─ ACCResistance.lean                # 例 4.3 的正速度阻力与力限幅
│  ├─ ACCMargin.lean                    # 例 4.4 的力界、精确裕度与保守裕度
│  ├─ ACCCandidate.lean                 # 归一化辅助行、候选函数与速度上界
│  ├─ ACCComparison.lean                # 正速度域中的共同输入与沿解保持
│  ├─ ACCExactDegree.lean               # 正速域的精确裕度与残差输入系数
│  ├─ ACCRestricted.lean                # 受限证书、速度判据与共同制动力
│  ├─ ACCUnits.lean                     # 力、两种归一化和净加速度区间
│  ├─ {ACCTable, ACCQP, ACCMatrix, ACCInterval}  # 表 4.1 和式 (4.36)
│  ├─ {ACCGains, ACCStopping}            # 式 (4.37)–(4.38)
│  ├─ {ACCStoppingQP, ACCStoppingFlow, ACCStoppingHold}  # 制动行、恒力解和后继可行
│  ├─ {ACCCostFlow, ACCCost}              # 恒力解、可积性、平移积分和纯积分最优力
│  ├─ {ACCHoldBounds, ACCSampled, ACCHoldExistence}  # 采样、保持解与递归
│  ├─ {ACCOptimalForce, ACCOptimalFlow, ACCOptimalSpeed}  # 最优输入与速度
│  ├─ {ACCOptimalLevels, ACCOptimalMargin, ACCOptimalExecution}  # 安全与递归
│  ├─ {ACCOptimalRate, ACCOptimalTarget}  # 物理最优加速度与实际误差下界
│  ├─ Unicycle.lean                     # 独轮车动力学、距离余量与方向导数
│  ├─ UnicycleDegree.lean               # 两通道相对阶及退化条件
│  ├─ UnicycleIntegral.lean             # 力的增广、印刷式与全导数
│  ├─ UnicycleLiftedDegree.lean         # 增广后分通道与整行的相对阶
│  ├─ UnicycleSafety.lean               # 距离奇点、沿解安全与力界保持
│  ├─ IntegralBounds.lean               # 一阶辅助系统的双边界与允许输入
│  ├─ IntegralBarrier.lean              # 混合相对阶系统、实际选择与联合不变性
│  ├─ CompactIntegral.lean              # 有界直达输入、联合最大值与兼容提升
│  ├─ DirectChannels.lean               # 两个直达通道的标准嵌入与加强证书
│  ├─ ShortChannel.lean                 # 状态相关的短通道增益与实际二阶递推
│  ├─ EscapeChain.lean                  # 未观测状态有限时间逃逸的二阶 HOCBF 模型
│  ├─ CompleteChain.lean                # 同一反馈下的前向完备对照
│  ├─ ACCHeldQP.lean                   # ACC 的逐点决策与保持段
│  ├─ Robot.lean                       # 第 3.5 节初态、相对阶退化与避障行
│  ├─ RobotQP.lean                     # 原系统与增广系统的仿射行
│  ├─ RobotCost.lean                   # 实际力、力变化率与保持段积分代价
│  ├─ RobotAttainment.lean             # 硬输入紧性与最优解
│  ├─ RobotSteering.lean               # 最优角加速度为零的附加条件
│  ├─ RobotLimits.lean                 # 速度、角速度与原输入界
│  ├─ RobotHold.lean                   # 给定保持段的显式解与安全余量
│  ├─ RobotSymmetry.lean               # 逐点零转向与闭段对称性
│  ├─ RobotReachability.lean           # 连续安全直线轨迹的距离界
│  └─ RobotSampled.lean                # 采样点取优、段间归纳与目标不可达
├─ Tests/
│  ├─ {ReplayChoice, ReplayMissing}.lean  # 选解、重复样本与缺记录的边界
│  ├─ RegularDepth.lean                # 单步充要条件与阈值边界
│  ├─ StoppingRate.lean                # 两种分母、严格阈值与模型存在性
│  ├─ AugmentedHold.lean               # 运动轨迹、裕量等号与第三段检验
│  ├─ {ActivationScore, TransverseEvent}.lean  # 右差商、网格稳定与真实首触导数
│  ├─ {ReplayDiagnosis, SearchPriority, SearchRetry}.lean  # 算法 1 的诊断与分支
│  ├─ ScoreEvidence.lean              # 两段最优执行和固定罚权比较
│  ├─ {ExperimentTiming, ExperimentCounts}.lean  # 计时条件与失败计数
│  ├─ {FractionalPower, PowerChain, RowDerivative, RobotPower}.lean  # 幂增益与正则性
│  ├─ DomainExistence.lean             # 域内有全局解与全空间完备的区别
│  ├─ {ConservativeScore, ContinuousLabels}.lean  # 保守内域与空类、单点测试
│  ├─ {RowBridge, RobotRows}.lean      # 分段切换及双圆盘四行计划
│  ├─ {FeedbackPlant, FeedbackRounds}.lean  # 标量判据、拟合与两轮记录
│  ├─ {ShiftedPlant, TranslationBoundary}.lean  # 平移与逐决策等价的边界
│  ├─ {TranslationChecks, TranslatedReplay}.lean  # 冗余行、选解与多步迁移
│  ├─ RobotDiskPairGain.lean           # 第二层增益的点态临界值
│  ├─ AugmentedMargin.lean             # 未见点上的共同余量与稠密推广
│  ├─ {RobotComposite, RobotDiskTable}.lean  # 复合障碍、多步判据、表 5.3 和二维投影
│  ├─ {AugmentedQP, FeedbackTraining, Generalization}.lean  # 学习行、协议与泛化验证
│  ├─ {StateLabels, CertifiedRegion}.lean            # 状态标签与可行性保持
│  ├─ {Online, Offline, GuidedStep, RobotLearning}.lean  # 第 5.1 节的执行、搜索及机器人
│  ├─ Chapter2.lean                     # 实例调用、组合回归与原有两个反例
│  ├─ Intersection.lean                 # 二元交、任意交和空族
│  ├─ Interval.lean                     # 区间与半轴不变性、解的限制与延拓
│  ├─ Continuation.lean                 # 指定初值的安全解、区间延拓与前向完备
│  ├─ StateBoundedness.lean             # 次水平集界与物理输入越界的对照
│  ├─ StateDomain.lean                  # 状态约束、闭环交集与初值范围
│  ├─ Nagumo.lean                       # 正则边界的必要性与充分性
│  ├─ Attainment.lean                   # 输入极值、紧盒与式 (2.21) 的可行性
│  ├─ JointFeasibility.lean             # 联合可行性与仿射约束的调用测试
│  ├─ BarrierRows.lean                  # 输入盒、两行约束与零松弛
│  ├─ Piecewise.lean                    # 有限段接回经典解的正例与接口测试
│  ├─ PiecewiseCost.lean                # 可积性、终端代价与松弛罚项
│  ├─ OptimalControl.lean               # 式 (2.17)–(2.20) 的调用测试
│  ├─ Pointwise.lean                    # 式 (2.21) 的可行性与最优性测试
│  ├─ FeedbackSafety.lean               # 零松弛与安全集交集
│  ├─ RelaxedCLF.lean                   # 连续反馈与松弛下降估计
│  ├─ SampledData.lean                  # 零阶保持、时间覆盖与分段安全
│  ├─ TotalDerivative.lean              # 时变输出的两项导数与端点
│  ├─ UnknownPlant.lean                 # 坐标表、逐行判据和真实时间导数
│  ├─ ModelError.lean                   # 非仿射共同执行与误差链式法则
│  ├─ EventObjective.lean               # 平方代价、罚权和模型的 CLF 行
│  ├─ TriggerLimits.lean                # 连续性、初始触界、无最小元与相切
│  ├─ ModelReset.lean                   # 输入切换、更新残差与全输入裕量
│  ├─ SignedBounds.lean                 # 正负输入、系数耦合与辅助变量
│  ├─ JointExtrema.lean                 # 分项和合并约束允许的输入区间
│  ├─ RobustExtrema.lean                # 极值取到、共同见证与开域限制
│  ├─ StrictBoundary.lean               # 严格进入、零导数穿越和速差边界
│  ├─ RobustHold.lean                   # 定理 7.1 的首触段与截短段
│  ├─ EventProgram.lean                 # 事件决策最优性、积分比较与不可行性
│  ├─ EventHorizon.lean                 # 固定保持段上的时变松弛与轨迹优化
│  ├─ SecondOrder.lean                  # 输出微分与误差加速度、两个混合项
│  ├─ HighTrigger.lean                  # 只有最高阶导数触界、截短段和永久无触界
│  ├─ HighBoundary.lean                 # 逐层保持与缺少中间层初值的风险
│  ├─ HighJoint.lean                    # 四项联合取界与分项取界的严格差距
│  ├─ HighProgram.lean                  # 非零余项与冻结问题的可行门槛
│  ├─ EventDwell.lean                   # 递减间隔仍覆盖半轴及二阶负向触界
│  ├─ EventRestart.lean                 # 重置后高阶约束与起步条件
│  ├─ RelativeDegree.lean               # 相对阶、输入依赖与实际轨迹
│  ├─ TimeVaryingRelativeDegree.lean    # 移动参考轨迹与时变相对阶
│  ├─ TimeVarying.lean                  # 时变集合交与向右局部保持
│  ├─ HOBFChain.lean                    # 标量递推、初值与增益延拓
│  ├─ HOBF.lean                         # 时变半轴和带状集合的不变性
│  ├─ InitialGains.lean                 # 逐层选取初始增益
│  ├─ HOBFStrict.lean                   # 严格初值的保持与定量下界
│  ├─ HOCBFExpansion.lean               # 一阶、二阶混合项与自治展开
│  ├─ HOCBFDoubleIntegrator.lean        # 二阶线性增益与交集不变性
│  ├─ LinearGainOrder.lean              # 交换增益后的末行、可行输入与初始交集
│  ├─ HOCBF.lean                        # 总入口、输入选择和定理 3.2
│  ├─ QuadraticComparison.lean          # 二次增益与标量比较
│  ├─ ACC.lean                          # 第 3.3 节原始参数和输入端点
│  ├─ ACCSafety.lean                    # 高阶初值、沿解输入与安全结论
│  ├─ ACCTrajectory.lean                # 原书初态下的显式闭环解与有界加速度
│  ├─ ACCSpeed.lean                     # 原有反馈与最大制动的正速度对照
│  ├─ ChannelDegree.lean                # 通道重复、缺失与沿解导数
│  ├─ ChannelFamily.lean                # 空方向族与非空方向族
│  ├─ ChannelMaximum.lean               # 最大阶及其见证
│  ├─ Augmentation.lean                 # 增广解分量与非仿射系统投影
│  ├─ IntegralBarrier.lean              # 定义 3.5 的见证与定理 3.3 的应用
│  ├─ CompactIntegral.lean              # 最大决策及任意安全初值的显式解
│  ├─ AuxiliaryInitial.lean             # 二阶初值与反例 42 的正对照
│  ├─ AuxiliaryBoundedness.lean         # 层值重构、物理输入界与辅助状态界
│  ├─ DirectChannels.lean               # 直达方向的提升、通道阶与末级响应
│  ├─ DirectCoefficient.lean            # 常增益下的直达系数与联合决策对照
│  ├─ HOCBFQP.lean                     # 高阶硬约束、松弛与二次规划
│  ├─ ScalarInterval.lean               # 标量区间投影
│  ├─ RelaxedInterval.lean              # 松弛区间 QP 的五条公开定理
│  ├─ HeldSafety.lean                  # 采样间主行与辅助行的独立裕度
│  ├─ HeldProjection.lean              # 切换时的输入与覆盖段上的投影方程
│  ├─ HeldEquations.lean                # 保持段双系统方程与切换点的单侧导数
│  ├─ ACCHeldQP.lean                   # ACC 的高阶 QP 调用
│  ├─ Robot.lean                       # 第 3.5 节的机器人检验
│  ├─ RobotTurn.lean                   # 软行改变后的唯一最优决策及原地旋转
│  ├─ RobotSampled.lean                # 两套跨段定理与运动、转向对照
│  ├─ BoxMargin.lean                    # 显式顶点、零裕度及反向区间
│  ├─ Penalty.lean                      # 加权 K 类、上界与实际 HOCBF 行
│  ├─ Positive.lean                     # 紧域和非紧域上的正罚权可行性
│  ├─ ACCPenalty.lean                   # 例 4.1–4.2 的初值阈值与输入区间
│  ├─ ACCResistance.lean                # 正速度域内的力上下界与冲突阈值
│  ├─ ConflictFree.lean                 # 共同见证、盒放宽和有符号投影
│  ├─ Candidate.lean                    # 反例 62 的同初值正例与沿解保持
│  ├─ FeasibilityStep.lean              # 保持段后继与仅检查采样点的对照
│  ├─ FeasibilityHorizon.lean           # 终点及内部求解时刻的两秒和四秒对照
│  ├─ FeasibilityQP.lean                # 增广逐点问题与式 (4.17) 的实例
│  ├─ HighOrderControl.lean             # 定理 4.4–4.5 的二阶模型与控制对照
│  ├─ HighOrderFeasibility.lean         # 式 (4.27) 与高阶逐点问题
│  ├─ HighOrderFamily.lean              # 注 4.1 的多行共同输入
│  ├─ ACCBraking.lean                   # 反例 66 的同初值制动与超出速度界的可行轨迹
│  ├─ ACCComparison.lean                # 例 4.4 的通用比较接口调用
│  ├─ ACCRestricted.lean                # 例 4.4 的共同制动、局部安全与扩大域检验
│  ├─ {ACCUnits, ACCUnitMismatch}       # 表 4.1 的界值、图 4.8 读数和误判
│  ├─ {ACCQP, ACCVariants, ACCFirstHold}  # 饱和力、约束对照及真实首步
│  ├─ {ACCTracking, ACCStopping, ACCSampled}  # 速度、制动距离与多步可行
│  ├─ ClassicalCandidate.lean           # 经典候选的直接分支
│  ├─ {CandidateDomain, CandidateTangent}  # 域内判定、切向比较
│  ├─ {LowerBound, LowerBoundCrossing}   # 下界判据及跨变号点验证
│  ├─ {CertifiedHold, CertifiedHoldQP}   # 采样执行、一阶及高阶后继
│  ├─ {Endpoint, EndpointValues}        # 旧定理推导与行值前提检验
│  ├─ {DirectPlant, DirectTrajectory}   # 直接分支的二阶模型与显式解
│  ├─ ACCOptimalExecution.lean          # 五组增益及两种后继的对照
│  ├─ ACCOptimalPrefix.lean             # 零段、单段及任意后续数据
│  ├─ ACCOptimalTarget.lean             # 目标触达、有限精度与长期限制
│  ├─ ACCStoppingHold.lean              # 缩短周期和阻力补偿
│  ├─ ACCCost.lean                      # 同一物理可行集上的两种比较
│  ├─ PublicAPI.lean                    # 仅从总入口检验公开声明
│  ├─ Foundations.lean                  # 直接导入轨迹与指数估计模块
│  ├─ HighOrder.lean                    # 二阶、时变与多输入测试
│  └─ Counterexamples/
│     ├─ CoordinateDegree.lean          # 反例 145，输入抵消与同阶充要条件
│     ├─ VectorTrigger.lean             # 反例 146，分量触界与整组等号
│     ├─ RobustVectorTrigger.lean       # 反例 147，鲁棒行成立而整组触发漏报
│     ├─ MixedEvaluation.lean           # 反例 148，同点消项与异点评价
│     ├─ EventZeno.lean                 # 反例 149，首次分量触界生成有限聚积
│     ├─ ReplayAmbiguity.lean            # 反例 102，同初态不同最优输入
│     ├─ RegularDepth.lean               # 反例 103，规则域上每点被误收
│     ├─ {RobotStopping, StoppingRate}.lean  # 反例 104，真实回放与首轮停止
│     ├─ AugmentedHold.lean             # 反例 105，唯一最优输入下越界与后继不可行
│     ├─ ActivationScore.lean           # 反例 106，反例 82 的区间加强版
│     ├─ SearchPriority.lean            # 反例 107，同一零割线的两种旧运行
│     ├─ PowerRegularity.lean           # 反例 108，三阶回放与奇异层
│     ├─ FeasibilityEscape.lean         # 反例 109，有限逃逸、空真与修正反馈
│     ├─ {HalfOpenOCP, ContinuousClassifier}.lean  # 反例 110 的物理计划与分类障碍
│     ├─ JointHorizon.lean             # 反例 111，联合阈值和固定时域重启失效
│     ├─ FeedbackGeneralization.lean    # 反例 112，首停后的失效区间与补抽
│     ├─ TranslatedScore.lean           # 反例 113，非零平移下的增广失效区间
│     ├─ {RobotHorizon, RobotDeadline, RobotStationary, RobotLearning}.lean  # 反例 97、100、101
│     ├─ RobotDiskPair.lean            # 反例 114，双盘首次联合冲突
│     ├─ RobotCap.lean                 # 反例 115，完整回放与正斜率预算
│     ├─ SampledScore.lean              # 反例 116，安全制动与最优回放的评分差异
│     ├─ TrainingTable.lean             # 反例 117，准确率与优化表现
│     ├─ {AugmentedQP, EqualOrderQP, FeedbackTraining, Generalization}.lean  # 反例 92–96
│     ├─ {LearnedInitial, StateLabels, FeasibilityOCP, JointLabels}.lean  # 反例 88–91
│     ├─ ParameterSearch.lean           # 错误接受、GD 回退与缩步修正
│     ├─ {Intersection, BoundedCLF, JointFeasibility}
│     ├─ {OCP, CBFExtension, FiniteEscape, Pointwise}
│     ├─ {RelaxedCLF, OptimalRelaxation, SampledData}
│     ├─ {DegenerateBoundary, InitialTime, StateDomain, Piecewise, ReversedInterval}
│     ├─ {BarrierDistance, AsymptoticEntry, Unattained, JumpingFeedback}
│     ├─ {RelativeDegree, RestrictedInputs, HOBF, InitialGains, HOCBF, HOCBFEscape}
│     ├─ {HOCBFOrbit, HOCBFAllSolutions, HOCBFOriginalScope, ACC, ACCSpeed}
│     ├─ {Unicycle, AuxiliaryBounds, AuxiliaryUnbounded, IntegralProjection}
│     ├─ {DirectChannels, DirectCoefficient}
│     ├─ {ZeroOrder, AccumulatingSchedule}
│     ├─ {HeldHOCBF, HeldBraking, HeldComparisonFlow, HeldComparisonSampled}
│     ├─ {HeldComparisonLaw, HeldComparison}
│     ├─ {RobotObjective, HOCBFQP}
│     ├─ {RobotEffortFlow, RobotEffortRows, RobotEffortInterval}
│     ├─ {RobotEffortFeasibility, RobotEffort}
│     ├─ Penalty.lean                   # 反例 58、59 与正罚权边界判据
│     ├─ {ACCUnits, BarrierDegree, Candidate, SymmetricBox}  # 反例 60–63
│     ├─ {HighOrderDegree, HighOrderPlant, HighOrderCandidate}  # 反例 64–65
│     ├─ ACCCandidate.lean              # 反例 66 的候选控制与可行力集失效
│     ├─ {ACCMatrix, ACCHold}            # 反例 67–68
│     ├─ CandidateKink.lean             # 反例 69
│     ├─ {CandidateEscapeModel, CandidateEscapeAux, CandidateEscapeBound, CandidateEscape}
│     │                                 # 反例 70
│     ├─ ACCHoldConservative.lean       # 反例 71
│     ├─ RestrictedCandidate.lean       # 反例 65 的限制版本
│     ├─ CandidateExtension.lean        # 反例 72
│     ├─ LowerBound.lean                # 反例 73
│     ├─ RotationHold.lean              # 反例 74
│     ├─ EndpointSwitch.lean            # 反例 75
│     ├─ DirectResidual.lean            # 反例 76
│     ├─ ACCBarrierBoundary.lean        # 反例 77
│     ├─ ACCMarginDegree.lean           # 反例 78
│     ├─ ACCOptimalTarget.lean          # 反例 79
│     ├─ ACCStoppingHold.lean           # 反例 80
│     └─ ACCCost.lean                   # 反例 81
├─ integration/Downstream/              # 独立 Lake 下游工程
│  ├─ Tank.lean                         # 第 2 章水箱与采样控制
│  └─ IntegralDemo/
│     ├─ ModelMatching.lean             # 一阶与二阶匹配、共同输入和不同加速度
│     ├─ EventHold.lean                 # 同一次重置后的两种保持指令
│     ├─ RobustHold.lean                # 从总入口验证单积分器的首次触界段
│     ├─ HighModel.lean                 # 双积分器与二阶递推
│     ├─ HighExtrema.lean               # 同一见证取得全部极值，鲁棒约束为 u−1 ≥ 0
│     ├─ HighHold.lean                  # 双积分器的首次触界与物理递推
│     ├─ EventSequence.lean             # 一阶多段安全
│     ├─ HighSequence.lean              # 高阶多段安全
│     ├─ ReplayChoice.lean              # 原始和增广回放的记录唯一性
│     ├─ RegularDepth.lean              # 单步替代 60 次查询的两种可靠情形
│     ├─ StoppingRate.lean              # 混合批次与增广正回放的停止判定
│     ├─ FeedbackRounds.lean            # 两轮反馈、唯一替换与未见点
│     ├─ TranslatedReplay.lean          # 实际标签与两轮训练的平移
│     ├─ OpposedRows.lean              # 一阶系统的硬行冲突与 QP 边界
│     ├─ BrakingLoss.lean              # 两段制动时机与位移损失
│     ├─ AugmentedHold.lean             # 60 段安全和 61 次可行且达到最优值
│     ├─ ActivationScore.lean           # 静止最优解、代理失配和无首触试验
│     ├─ SearchPriority.lean            # 缺失后实测零割线、返回值与物理安全
│     ├─ PowerRegularity.lean           # 保持段与移动状态的实际导数
│     ├─ PositivePlant.lean             # 二阶相对阶、学习行和显式解
│     ├─ SecondOrderRestarts.lean       # 定理 5.1 的全局解和逐时新计划
│     ├─ ContinuousLabels.lean          # 二阶可行域与不同特征的连续分类
│     ├─ RowRestarts.lean               # 二阶双行共同重启
│     ├─ Horizon.lean                   # 原问题与增广问题的 60 段执行
│     ├─ AugmentedQP.lean               # 增广决策、保持段与反馈批次
│     ├─ CertifiedRegion.lean           # 一阶 OCP 重启、二阶轨迹
│     ├─ ParameterSearch.lean           # 受检搜索与实际安全
│     ├─ ScoreEvidence.lean             # 已验回放中的最优决策与保持段
│     ├─ Model.lean                     # 标量积分扩展、紧域与逐解提升
│     ├─ Held.lean                      # 保持段、切换点和同初态转移
│     ├─ Margins.lean                   # 保持段的中间裕度
│     ├─ ChannelFamily.lean             # 方向族的下游调用
│     ├─ Penalty.lean                   # 第 4.1 节的下游调用
│     ├─ Feasibility.lean               # 定理 4.2–4.3 的单积分器调用
│     ├─ HighOrder.lean                 # 定理 4.4–4.5 的二阶系统调用
│     ├─ Comparison.lean                # 次优见证、沿解保持与切换点可行性
│     ├─ Direct.lean                    # 直接残差的可行区间与冲突
│     ├─ Restricted.lean                # 受限证书、速度判据与全域反证
│     ├─ TrackingError.lean             # 单积分器误差下界和达到容差所需时间
│     ├─ StoppingMargin.lean            # 双积分器制动距离与保持时长
│     ├─ CostComparison.lean            # 单积分器的积分比较与目标逆序
│     ├─ FiniteHorizon.lean             # 截短的末段、后继量词与有限前缀
│     └─ RelaxedInterval.lean           # 非零松弛下的唯一最优解
├─ docs/
│  ├─ Architecture.md                   # 模块职责与导入方向
│  ├─ BookMap.md                        # 按原书组织的验收清单与 Lean 证据
│  ├─ Chapter2Coverage.md               # 第 2 章原书覆盖范围与证据
│  ├─ Chapter2Remediation.md            # 审查发现、优先级与复验进度
│  ├─ Chapter3Coverage.md               # 第 3 章原书覆盖范围与证据
│  ├─ Chapter3Remediation.md            # 第 3 章整改记录
│  ├─ Chapter4Coverage.md               # 第 4 章已开展部分的证据与范围
│  ├─ Chapter4Remediation.md            # 第 4 章审查整改、验收与检查点
│  ├─ Chapter5Coverage.md               # 从首次激活评分到复合障碍与目标触达
│  ├─ Chapter6Coverage.md               # 两类自适应障碍函数与巡航控制
│  ├─ Chapter6Remediation.md            # 第 6 章整改记录
│  ├─ Chapter7Coverage.md               # 输出相对阶、监测与一阶单段鲁棒安全
│  ├─ TheoremIndex.md                   # 主库定理的稳定编号、适用条件与源码链接
│  ├─ TheoremHistory.tsv                # 编号、声明名与类型修订历史
│  ├─ TheoremChapters.tsv               # 独立登记编号与章节的对应关系
│  ├─ Assumptions.md                    # 假设差异、反例与适用域
│  ├─ CounterexampleLinks.tsv           # 反例直链的编号、用途、路径及声明
│  ├─ LibraryUsage.md                   # 使用方式、跨项目调用与长期定位
│  ├─ Release.md                        # 工具链升级、项目发布与只读预检
│  └─ TheoremAdmission.md               # 定理入库流程与验收标准
├─ ref/                                 # 原始文献
├─ output/                              # 保留已有报告
├─ scripts/
│  ├─ CheckAxioms.lean                  # 测试入口、传递公理审查与索引核对
│  ├─ TheoremHistory.lean               # 编号历史重放和版本基线比对
│  ├─ Roadmap.lean                      # 从清单更新或检查 README 进度表
│  ├─ check_evidence.py                 # 文档检查入口与来源回链
│  ├─ check_lean_source.py              # Lean 注释与声明起始行
│  ├─ check_architecture.py             # 直接依赖、总入口与架构附录
│  └─ test_evidence.py                  # 隔离故障测试
├─ .github/
│  ├─ scripts/                          # 磁盘用量、发布预检与离线回归
│  └─ workflows/                        # Lean CI、依赖更新与手动只读预检
├─ CHANGELOG.md
├─ README.md
├─ lakefile.toml
├─ lake-manifest.json
└─ lean-toolchain
```

<a id="pacbf"></a>

### 参数自适应与带权比较

[P1-01](Chapter6Remediation.md#p1-01) 在原 `Adaptive.PACBF` 模块内增加[受限域证书](Chapter6Coverage.md#pacbf-safe-domain)。`IsPACBFWith.onSafe` 只缩小检验域，`IsPACBFOnSafeWith.full_iff` 给出反向扩展所需的剩余检验。两套安全接口共用 `Regular.safe_on_of_le`，将实际执行与上确界检验分开。二阶 SACC 的两种增益、反例和下游二阶系统分别留在示例、测试和独立消费项目中，主库依赖图不变。

[WeightedChain](../ILeanSafeAutonomyCBF/Adaptive/WeightedChain.lean) 只依赖标量非负性保持。权重是时间函数，末层可以触零或切换。该引理不依赖输入集或控制器。[PACBF](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean) 联合物理与辅助动力学，复用 `Dynamics.Augmentation` 的解分解和 `HOCBF.ForwardInvariance` 的辅助链保持。主链先沿联合漂移递推，再在末行代入同一物理与辅助决策。真实导数、显式余项和上确界分别建模，不依赖优化器。

[定义 6.1 及定理 6.1](Chapter6Coverage.md#safety) 的行证书、链正则性、负侧符号、联合初值和执行条件分别传入。二阶[完整见证](../Tests/PACBFDouble.lean#L159)、三阶[乘积法则](../Tests/PACBFThird.lean#L29)和[下游调用](../integration/Downstream/IntegralDemo/PACBF.lean#L120)在主库之外。

[严格保持与选权](Chapter6Coverage.md#theorem62) 共用 [WeightSelection](../ILeanSafeAutonomyCBF/Adaptive/WeightSelection.lean) 的标量比较、最小罚权和闭段常数选择。[ConstantChain](../ILeanSafeAutonomyCBF/Adaptive/ConstantChain.lean) 只处理恒等增益下的时间导数链。[Strict](../ILeanSafeAutonomyCBF/Adaptive/Strict.lean) 从增广解推出动态罚权连续，区分物理输出与整条主链的严格正性。[例 6.2](../Examples/PACBFCruiseSelection.lean#L79) 另证所选罚权能由辅助输入实现，主库不依赖车辆算例。

[P1-02](Chapter6Remediation.md#p1-02) 在原 `Synthesis.AdaptiveFeasibility` 模块中区分执行行与上确界取等，分别建模首次采样和连续首次事件。抽象程序层用 `Program.InvariantThrough` 描述时变集合族，动力学层用 `IsHold` 和 `holdStep` 保留全部真实后继。`Regular.safe_hold` 复用 P1-01 的 `Regular.safe_on_of_le`，原 `IsPACBFWith.held_successor` 保持签名。`Design.recursive_of_holds` 将端点可行性接到多步归纳。具体反例分为[动力学与证书](../Examples/PACBFSampledModel.lean)、[代价与可行域](../Examples/PACBFSampledQP.lean)、[真实路径](../Examples/PACBFSampledPaths.lean)、[边界修正](../Examples/PACBFSampledBoundary.lean)和[修正后的多步延续](../Examples/PACBFSampledContinuation.lean)，由[反例 130](../Tests/Counterexamples/PACBFSampled.lean)汇总采样失效证据。未增加主库模块或依赖。

[第 6.2.2 节](Chapter6Coverage.md#program63) 将时变输入盒、有限时域问题和代价标定放在 [Objective](../ILeanSafeAutonomyCBF/Adaptive/Objective.lean)，将辅助输入界和跟踪放在 [Tracking](../ILeanSafeAutonomyCBF/Adaptive/Tracking.lean)。[AdaptiveQP](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveQP.lean) 组合上述模块与 PACBF 真实末行，分别提供冻结程序和积分问题。[AdaptiveFeasibility](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveFeasibility.lean) 将可行输入、最优解实取与后继保持分开，有限步递归对所有最优分支成立。[AdaptiveProcess](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveProcess.lean) 仅依赖 `Synthesis.AdaptiveQP`，复用动力学层的增广解等价式与定理 6.1 的沿解证明。[反例 133](../Tests/Counterexamples/PACBFProcess.lean)和[独立下游正例](../integration/Downstream/IntegralDemo/PACBFProcess.lean)分别构造两条实际过程，具体系统和参数不进入主库。

[第 6.2.3 节](Chapter6Coverage.md#acc-force) 把与车辆无关的部分留在主库。[TimedForce](../ILeanSafeAutonomyCBF/Adaptive/TimedForce.lean) 把物理力嵌入时变输入盒。[Recovery](../ILeanSafeAutonomyCBF/Adaptive/Recovery.lean) 只依赖 Mathlib。[RobustGap](../ILeanSafeAutonomyCBF/Adaptive/RobustGap.lean) 通过带权比较处理两个扰动通道。[DisturbedHold](../ILeanSafeAutonomyCBF/Synthesis/DisturbedHold.lean) 接入冻结程序，并把选定策略、每段存在性、所有解的安全性和后继可行性分开。带阻力的[车辆模型](../Examples/PACBFVehicle.lean)、[微分方程解](../Examples/PACBFNoiseFlow.lean)和[反馈策略](../Examples/PACBFPolicy.lean)只在案例层组合。下游从[总入口验证另一套动力学](../integration/Downstream/IntegralDemo/AdaptiveCruise.lean)。

[P1-03](Chapter6Remediation.md#p1-03) 在 [AdaptiveHoldMargin](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveHoldMargin.lean) 复用 `DisturbedHold`，新增主行收紧、动态罚权下的精确增量与整段安全判据。原 `DisturbedHold` 仍可直接导入。总入口通过新模块公开导入它，直接导入总数不变。

车辆常数和[冻结决策](../Examples/PACBFHoldData.lean)留在示例层。[最优解](../Examples/PACBFHoldOptimum.lean)与[物理解](../Examples/PACBFHoldFlow.lean)分别证明。[演化行](../Examples/PACBFHoldRow.lean)同时供[右导数](../Examples/PACBFHoldDerivative.lean)和[裕量估计](../Examples/PACBFHoldReserve.lean)使用。[临界裕量](../Examples/PACBFHoldThreshold.lean)利用最优物理力不变的性质，对所有实际路径取上确界。[备用反馈](../Examples/PACBFHoldBackup.lean)沿用已有状态管。[反例 131](../Tests/Counterexamples/PACBFHold.lean)与[首段、备用正例](../Tests/PACBFHoldReserve.lean)分别汇总。独立下游[一秒保持](LibraryUsage.md#pacbf-hold)只依赖总入口和 Mathlib。

<a id="racbf"></a>

[第 6.3 节](Chapter6Coverage.md#racbf-definition) 沿用独立的增广动力学和两条 HOCBF 链。[RACBF](../ILeanSafeAutonomyCBF/Adaptive/RACBF.lean) 定义余量、辅助输出、两类初始集合及共用同一控制对的执行条件。[Relaxation](../ILeanSafeAutonomyCBF/Adaptive/Relaxation.lean) 负责定理 6.4 的闭段保持、前向不变性和物理投影。[RelaxationInput](../ILeanSafeAutonomyCBF/Adaptive/RelaxationInput.lean) 负责备注 6.4 的输入消元与最大值实取。后两者分别依赖 RACBF。具体二阶系统留在[案例层](../Examples/RACBFSecondOrder.lean)。主链交集与双链交集的差别由[反例 125](Assumptions.md#racbf-125)和[独立下游](../integration/Downstream/IntegralDemo/RACBF.lean)复核。

[第 6.3.1 节](Chapter6Coverage.md#program631)将 [RelaxationTracking](../ILeanSafeAutonomyCBF/Adaptive/RelaxationTracking.lean) 的误差和 CLF 行用于 [RelaxationQP](../ILeanSafeAutonomyCBF/Synthesis/RelaxationQP.lean) 的通用设计，复用式 (6.17) 的时变盒和第 2 章的单松弛优化。设计允许直接传入其他误差函数。[RelaxationGeometry](../ILeanSafeAutonomyCBF/Synthesis/RelaxationGeometry.lean) 把当前点还原为第 3 章的仿射行程序。[RelaxationFeasibility](../ILeanSafeAutonomyCBF/Synthesis/RelaxationFeasibility.lean) 将最优决策、实际保持解和逐段可延续性关联起来。[RelaxationNoise](../ILeanSafeAutonomyCBF/Adaptive/RelaxationNoise.lean) 只依赖 RACBF 与非负比较，可独立验证受扰轨迹。参见[反例 126](Assumptions.md#racbf-126)和[独立下游](LibraryUsage.md#racbf-qp)。

<a id="compare632"></a>

[第 6.3.2 节](Chapter6Coverage.md#projection632)把同一物理任务下的比较分为三层。`Synthesis/AdaptiveComparison` 消去两个冻结程序各自的辅助决策。`Adaptive/ComparisonTrajectory` 在整条物理轨迹上选择罚权或辅助解，`Adaptive/Hybrid` 单独研究一阶混合扩展。`Synthesis/AdaptiveSimulation` 将不同最优决策和保持解关联到同一物理状态，分别迁移一条成功分支和所有最优执行。`Synthesis/AdaptiveDimension` 直接计算两种决策空间的维数，将求解成本模型列为额外假设。主库不依赖[反例 127](Assumptions.md#adaptive-127)或[独立下游](LibraryUsage.md#adaptive-comparison)。

[P3-02](Chapter6Remediation.md#p3-02) 在两个位置检查 [ADA-004](TheoremIndex.md#ada-004)。[库内测试](../Tests/AdaptiveComparisonPremises.lean)复用反例 127 的物理设计和标量 RACBF 证书，单独检验真包含的前提。[下游示例](../integration/Downstream/IntegralDemo/AdaptiveProjection.lean)从总入口调用同一声明，仅复用下游自己的设计及证书，证明相等。两者都不向主库增加依赖。

<a id="acc633"></a>

[第 6.3.3 节](Chapter6Coverage.md#acc633)将通用二阶双链放在 `Adaptive/RelaxationGap`，由 `Adaptive/RelaxationProjection` 公开导出。前者处理实际解与扰动，后者消去辅助输入并刻画物理力域。两个模块都不含车辆参数。车辆的 [Lie 导数](../Examples/RACBFVehicle.lean)、[冻结优化](../Examples/RACBFACC.lean)与[最优解存在性](../Examples/RACBFOptimal.lean)留在案例层。半幅反馈复用已有车辆路径，全幅反馈证明[新速度界及解存在](../Examples/RACBFFullFlow.lean)。[指定反馈](../Examples/RACBFFullPolicy.lean)与[所有最优命令的条件定理](../Examples/RACBFOptimalRun.lean)分别陈述，避免在归纳时替换控制器。主库与下游均不依赖测试。

[P2-10](Chapter6Remediation.md#p2-10) 新增 [Adaptive/RelaxationStep](../ILeanSafeAutonomyCBF/Adaptive/RelaxationStep.lean)，直接复用 `Adaptive/RelaxationProjection` 的不同增益上限。主库给出导数、比较及重求解判据。[车辆保持解](../Examples/RACBFExitFlow.lean)、[起点与输入界](../Examples/RACBFExitData.lean)、[余量估计](../Examples/RACBFExit.lean)及[备用反馈子域](../Examples/RACBFContinuation.lean)位于示例层。测试层核对[反例 144](../Tests/Counterexamples/RACBFExit.lean#L46)和[真子集](../Tests/RACBFContinuation.lean#L34)。[独立下游](../integration/Downstream/IntegralDemo/RACBFExit.lean)仅依赖主库和 Mathlib。

[P2-09](Chapter6Remediation.md#p2-09) 新增 [Adaptive/RelaxationThreshold](../ILeanSafeAutonomyCBF/Adaptive/RelaxationThreshold.lean)，只依赖 `Adaptive/RelaxationProjection`。将双链低层条件、速度项和逐点可行判据分开，证明最小余量及两类合格域的全域门槛。车辆参数、阻力与力盒在 [RACBFBraking](../Examples/RACBFBraking.lean) 中实例化，[RACBFThreshold](../Examples/RACBFThreshold.lean) 将结果接回完整冻结程序。测试层验证[临界值](../Tests/RACBFThreshold.lean#L42)和[反例 143](../Tests/Counterexamples/RACBFThreshold.lean#L97)。[独立下游](../integration/Downstream/IntegralDemo/RACBFThreshold.lean)采用不同的加速度模型。

[P2-08](Chapter6Remediation.md#p2-08) 新增 [Synthesis/AdaptiveBoundary](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveBoundary.lean)，只依赖 `Synthesis/AdaptiveComparison`。在同一冻结程序上分别限制末权集合与动态辅助输入，复用 `cut` 比较投影。主库不依赖具体增益或数值。测试层分别核验 [PACBF](../Tests/PACBFBoundary.lean#L35) 和 [RACBF](../Tests/RACBFBoundary.lean#L139) 证书，再在[反例 142](../Tests/Counterexamples/AdaptiveBoundary.lean#L101)中共用物理系统与输入盒。[独立下游](../integration/Downstream/IntegralDemo/AdaptiveBoundary.lean)以另一组参数检验所有新增定理。

[P2-07](Chapter6Remediation.md#p2-07) 保留原端点递归与巡航实例。[Synthesis/AdaptiveExecution](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveExecution.lean) 把 `Sampled` 中的执行见证扩展为扰动与路径，给出端点覆盖的证明条件，并将最优策略送入 `Program.RobustRun`。[Synthesis/AdaptiveConsistency](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveConsistency.lean) 只依赖受扰保持接口，按实际指令加强守卫，也适用于未主张最优的备用策略。两条路线在[下游](../integration/Downstream/IntegralDemo/PACBFExecution.lean)组合。[巡航回归](../Tests/PACBFCommand.lean#L115)与反例 [140](Assumptions.md#pacbf-140)、[141](Assumptions.md#pacbf-141) 均留在测试层。

[P2-06](Chapter6Remediation.md#p2-06) 的 [Synthesis/RelaxationFeedback](../ILeanSafeAutonomyCBF/Synthesis/RelaxationFeedback.lean) 只依赖 [PointProblem](../ILeanSafeAutonomyCBF/Optimization/QuadraticProgram.lean#L40)。它从主行投影和完整可行性推出唯一最优决策，再用参数域上的行系数和阈值证明[最优反馈局部 Lipschitz](Chapter6Coverage.md#racbf-feedback)。[一阶模型](../Examples/RACBFMoving.lean)负责把真实的 `RACBF.Design.point` 化为所需的行，供[反例 139](../Tests/Counterexamples/RACBFFeedback.lean#L190)和[正例](../Tests/RACBFFeedback.lean#L99)共用。[下游](../integration/Downstream/IntegralDemo/RACBFFeedback.lean)从总入口复用投影定理，自行给出两参数约束。

[P2-05](Chapter6Remediation.md#p2-05) 将目标函数的界与具体约束分开。[Adaptive/ObjectiveSublevel](../ILeanSafeAutonomyCBF/Adaptive/ObjectiveSublevel.lean) 对归一化目标证明连续性和两种紧性条件。[Synthesis/AdaptiveAttainment](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveAttainment.lean) 组合已有冻结程序，证明可行集闭性、最小可行末权及[最优解存在性](Chapter6Coverage.md#pacbf-attainment)。总入口通过后者同时导出这两个专题。[二阶模型](../Examples/PACBFOrientation.lean)、[反例 138](../Tests/Counterexamples/PACBFNegativeChannel.lean)和[通道方向对照](../Tests/PACBFAttainment.lean)只在主库之外依赖具体坐标和参数。

[P2-04](Chapter6Remediation.md#p2-04) 将[跟踪的分析条件](Chapter6Coverage.md#tracking-convergence)与具体优化过程分开。[Adaptive/TrackingConvergence](../ILeanSafeAutonomyCBF/Adaptive/TrackingConvergence.lean) 复用两类跟踪误差的共同定义和一阶滤波引理，给出全时误差衰减与四阶坐标收敛。[Synthesis/AdaptiveTracking](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveTracking.lean) 从原有两种可行过程取出实际软行及区间内导数，无需改变 `Design` 的字段或构造方式。[四阶积分链](../Examples/PACBFTrackingFourth.lean)及其[正例](../Tests/PACBFTrackingStable.lean)、[周期反例](../Tests/Counterexamples/PACBFTrackingCycle.lean)和[不可微的 RACBF 检验](../Tests/Counterexamples/RACBFNonsmooth.lean)均留在主库之外。

[P2-03](Chapter6Remediation.md#p2-03) 的 [AdaptiveRetarget](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveRetarget.lean) 仅依赖 `AdaptiveFeasibility`。它复用 `Program.Recursive` 与 `InvariantThrough`，分开检查最优解存在性、所有最优解的可执行性、最优后继与终端可行性。切换结果适用于同一状态、决策类型和转移关系下的两个程序。比较不同辅助系统的执行仍使用 `AdaptiveSimulation`。[反例 135 的模型](../Examples/PACBFSaturation.lean)、[采样递归检验](../Tests/PACBFSaturationRecursive.lean)和[连续重求解](../Tests/PACBFSaturationScope.lean)保留在主库之外。

[P2-02](Chapter6Remediation.md#p2-02) 将两类证书的安全结论与解的延拓分开。[Adaptive.Existence](../ILeanSafeAutonomyCBF/Adaptive/Existence.lean)接收指定起点的全时解，或从联合闭环的统一状态 Lipschitz 界和时间连续性构造解。[Dynamics.LocalGrowth](../ILeanSafeAutonomyCBF/Dynamics/LocalGrowth.lean)仅依赖通用的解拼接模块，允许各时间窗使用不同步长。应用方可用线性增长或紧集保持取得 `HasSolutionFrom` 后再调用两类 `exists_safe`。这保留了通用延拓结论在其他动力系统中的可复用性。[反例 134](Assumptions.md#racbf-134)的阈值和精确逃逸时间只针对其指定闭环，保留在 `Examples` 和 `Tests`。

[P1-04](Chapter6Remediation.md#p1-04) 新增 [RelaxationHold](../ILeanSafeAutonomyCBF/Adaptive/RelaxationHold.lean)，只依赖 `Adaptive.RelaxationGap`。与原先的逐点投影并列，提供实际辅助双积分器的恒输入响应、逐时上下界及全段共同输入消元。下游[跨时刻比较](LibraryUsage.md#racbf-hold)只导入总入口与 Mathlib。

车辆层从[冻结数据](../Examples/RACBFHoldData.lean)分别证明[最优性](../Examples/RACBFHoldOptimum.lean)和[四维实际解存在](../Examples/RACBFHoldFlow.lean)，再检验[终点重选](../Examples/RACBFHoldEndpoint.lean)、[两行联合保持](../Examples/RACBFHoldJoint.lean)、[只收紧辅助行](../Examples/RACBFHoldAuxOnly.lean)与[双裕量程序](../Examples/RACBFHoldReserve.lean)。[备用反馈](../Examples/RACBFHoldBackup.lean)使用同一四维状态与执行条件。测试分别汇总[反例 132](../Tests/Counterexamples/RACBFHold.lean)和[修正对照](../Tests/RACBFHoldReserve.lean)。

<a id="model-matching"></a>

### 已知坐标表和安全输出匹配

[第 7.1 节](Chapter7Coverage.md)的模型匹配与边界可行性判据按依赖顺序放在 `Dynamics`。首先由 [InputDegree](../ILeanSafeAutonomyCBF/Dynamics/InputDegree.lean) 定义一般输入律的参考链，证明沿解导数和仿射特例与 [RelativeDegree](../ILeanSafeAutonomyCBF/Dynamics/RelativeDegree.lean) 一致。然后由 [ModelMatching](../ILeanSafeAutonomyCBF/Dynamics/ModelMatching.lean) 记录坐标数据、式 (7.1) 的共同输入和指定输出匹配。它不依赖控制器求解、误差界或事件时刻。

[反例 145](Assumptions.md#coordinate-145)检验从坐标表推到安全输出时的抵消。[非仿射正例](../Examples/UnknownPlant.lean)及[独立下游](../integration/Downstream/IntegralDemo/ModelMatching.lean)分别验证速度集合迁移和仿射增益同像。事件控制模块在此基础上独立核对误差和执行条件。

[BoundaryTransfer](../ILeanSafeAutonomyCBF/Dynamics/BoundaryTransfer.lean) 复用 `ModelMatching.rate` 和 `IsJointRunOn`。存在性迁移允许两侧使用不同的输入类型。同一指令的判据使用共同输入类型，并在给定解上把代数行与实际导数联系起来。底层模块不依赖 CBF。与第 2 章 `safeInputs` 在零水平集上的对应关系由[跨模块测试](../Tests/BoundaryTransfer.lean#L126)检验。[反例 157](Assumptions.md#restricted-cubic-157)和[独立下游](LibraryUsage.md#boundary-transfer)分别检验失效与修正。

<a id="event-hold"></a>

### 误差、触发与重置

[`EventDriven`](Chapter7Coverage.md#event721) 采用单个保持段作为证明单位。共同输入的两侧轨迹由调用者给出。触发时刻是证明结果或显式执行条件，不预设一列无限且严格递增的事件时刻。

| 模块 | 责任 |
| --- | --- |
| [Error](../ILeanSafeAutonomyCBF/EventDriven/Error.lean) | 复用 `ModelMatching.IsJointRunOn`，从给定执行得到误差的段内导数和输出展开。 |
| [Trigger](../ILeanSafeAutonomyCBF/EventDriven/Trigger.lean) | 仅依赖 Mathlib。在抽象监测轨迹上定义两类触界、首次出现和闭界。由此可以单独检验[不连续与初始边界](../Tests/TriggerLimits.lean)。 |
| [Reset](../ILeanSafeAutonomyCBF/EventDriven/Reset.lean) | 复用仿射场，在一个物理状态处比较旧模型、旧指令与更新后的模型、新指令，分析累计修正。 |
| [DriftHistory](../ILeanSafeAutonomyCBF/EventDriven/DriftHistory.lean) | 从 `Reset` 的单次重置扩展到三种漂移序列。给出[历史重复计入的偏差](Chapter7Coverage.md#drift-history)，用真实段末和同步点的漂移值构造 `IsModelReset`，再检查实际新指令的速差。 |
| [Hold](../ILeanSafeAutonomyCBF/EventDriven/Hold.lean) | 汇合上述模块，从实际轨迹构造监测量，给出[截至首次分量触界的闭界](TheoremIndex.md#evt-027)。 |

一次事件的左、右段可以有不同模型状态和不同输入。`SampledData.Schedule.IsExecution` 要求相邻段端点相同，因此不能直接对重置模型使用该拼接条件。`Hold` 提供监测界。[多段接口](#multi-hold)使用相同的物理轨迹，允许不同保持段选择各自的模型和监测量。

<a id="robust-hold"></a>

### 一阶鲁棒约束与单段安全

总入口直接公开导入 `EventDriven.Extrema`、`EventDriven.Program` 和 `EventDriven.Safety`。三者经 `Envelope` 公开导入 `Hold`，原来的单模块路径仍可使用。极值存在、决策可行和给定轨迹的安全性分别证明。

[换指令后的严格重启](../ILeanSafeAutonomyCBF/EventDriven/RestartProgram.lean)在 `Program` 和 `Safety` 上增加一层。先把同步点新指令的速差估计写入点问题，证明闭约束下的取优条件。再由返回的可行对推出严格入盒，复用原单段安全定理。`Program.point`、原条件版定理和积分接口保持不变。该筛选只处理一次决策，参见[下游用法](LibraryUsage.md#restart-program)。

| 模块 | 责任 |
| --- | --- |
| [Robust.Bounds](../ILeanSafeAutonomyCBF/Robust/Bounds.lean) | 仅依赖 Mathlib。在各列下界不超过上界时，按输入符号选取最不利端点，证明对系数盒的鲁棒约束等价于存在满足线性不等式组的辅助变量。[系数耦合测试](../Tests/SignedBounds.lean)说明独立取界可能偏保守。 |
| [Envelope](../ILeanSafeAutonomyCBF/EventDriven/Envelope.lean) | 用模型状态、状态误差和速差定义共同搜索域 `Cell.points`，其中包含重建状态的安全条件。`Exact` 要求式 (7.12)–(7.15) 的各个极值均取到。`Envelope.row` 表示式 (7.16)。 |
| [Extrema](../ILeanSafeAutonomyCBF/EventDriven/Extrema.lean) | 给出速差变量的投影、搜索域非空与紧性的充分条件。在非空紧域、输出连续可微、比较函数在非负半轴连续的条件下证明分项和合并极值存在。[开域测试](../Tests/RobustExtrema.lean)检验取不到下确界的情形。 |
| [StrictBoundary](../ILeanSafeAutonomyCBF/EventDriven/StrictBoundary.lean) | 对有限个测量定义的速差盒，非零连续线性泛函在严格内点的值大于其在闭盒上的任一下界。另复用 `Invariance.TimeVarying` 的右侧局部保持引理，证明连续标量轨迹从非负初值出发、在半开段的每个零点导数严格为正时，整个闭段非负。[零导数穿越](../Tests/StrictBoundary.lean)检验严格性。 |
| [RobustRow](../ILeanSafeAutonomyCBF/EventDriven/RobustRow.lean) | 用 `Bound` 接收在全搜索域有效的界，允许下界取不到。在搜索域内把式 (7.16) 与式 (7.6) 比较，并在速差严格位于盒内、输出微分非零时加强为严格不等式。 |
| [Safety](../ILeanSafeAutonomyCBF/EventDriven/Safety.lean) | `theorem71_on_hold` 处理首次分量触界，`Bound.no_hit` 处理截至给定时刻未触界的截短段。两者复用 `Bound.on_hold`，结论同时给出整段物理安全和实际一阶 CBF 不等式。 |
| [Program](../ILeanSafeAutonomyCBF/EventDriven/Program.lean) | 组合输入盒、鲁棒硬约束和模型的松弛 CLF 行。辅助变量投影保持可行性和最优性。式 (7.17) 区分[冻结数据的积分比较](../Tests/EventProgram.lean)和[沿模型轨迹复查 CLF 的单段问题](../Tests/EventHorizon.lean)，后者允许时变松弛。 |
| [ModelCLF](../ILeanSafeAutonomyCBF/EventDriven/ModelCLF.lean) | 在 `Program` 上补充[逐点可微和实内积两种接口](Chapter7Coverage.md#model-clf)。内积状态空间下将可行保持段接入 [CLF.Relaxed](../ILeanSafeAutonomyCBF/CLF/Relaxed.lean) 的沿解估计。另用物理输入的内积结构证明原目标及提升目标的二次性。 |
| [ObjectiveTransfer](../ILeanSafeAutonomyCBF/EventDriven/ObjectiveTransfer.lean) | 在 `Program` 与 `OptimalControl.Problem` 之间比较代价。用终端罚项与松弛积分之差刻画[同长轨迹的排序](Chapter7Coverage.md#objective-transfer)，另用对全体原始竞争者有效的下界证明[最优性迁移](LibraryUsage.md#objective-transfer)。 |
| [RestartProgram](../ILeanSafeAutonomyCBF/EventDriven/RestartProgram.lean) | 在原冻结问题上加入速差裕量，将满足筛选条件的同一指令传给 `Safety`。验证[空交集](../Tests/Counterexamples/RestartConflict.lean)、[严格可行但无最优解](../Tests/RestartProgram.lean)与[增益不确定时的正例](../integration/Downstream/IntegralDemo/Restart.lean)。 |

**定理 7.1 的单段修正。** [反例 147](../Tests/Counterexamples/RobustVectorTrigger.lean)中，式 (7.16) 取等号。速差在 $t=1/2$ 首次分量触界，整组等号到 $t=2$ 才触发。继续保持原输入会在 $1<t<2$ 越界。[保持段测试](../Tests/RobustHold.lean)在同一执行上验证首触前缀及更短的无触界段。[独立下游](../integration/Downstream/IntegralDemo/RobustHold.lean)仅导入总入口，用单积分器直接调用修正版。

`theorem71_on_hold` 要求精确极值、非负鲁棒行与安全初值。还需核对恒定共同输入下的实际执行、模型盒中心等于模型初态、两侧轨迹所在域、一阶输出匹配、真实速度沿段连续、初始严格界与首次分量触界。对半开段内输出为零的时刻，安全条件自动成立，此时才把实际三元组代入搜索域。由真实输出的相对阶为一得到非零微分，再由严格速差界、鲁棒行的严格比较及 $\alpha(0)=0$ 得到严格正的输出导数。先证闭段安全，再对全段使用普通下界，避免预设整段安全。右端点仍用原指令。结论不保证下一次决策可行、多段覆盖或全时安全。

**备注 7.1。** 在同一搜索域、同一组输入列界下，三项之和的最小值不小于三个最小值之和。两边极值均取到时，等号等价于三项有共同的最小点。[严格保守算例](../Tests/JointExtrema.lean)中合并行与逐点检查均等价于 $u\ge2$，分项行等价于 $u\ge3$，额外排除的输入恰为 $[2,3)$。

<a id="high-hold"></a>

### 高阶鲁棒约束与单段安全

[第 7.2.2 节](Chapter7Coverage.md#high-hold)把三个问题分开验证。逐阶监测给出误差范围，鲁棒约束在指定搜索域内给出末行下界，沿实际执行的微分递推与边界判据再推出整段安全。优化模块只使用约束和决策数据，安全性证明无需选取最优输入。

| 模块 | 证明职责 |
| --- | --- |
| [SecondOrder](../ILeanSafeAutonomyCBF/EventDriven/SecondOrder.lean) | 单独核查式 (7.21) 的二阶情形。在真实状态处求输出的空间导数，在模型状态处求模型加速度。[线性与二次输出测试](../Tests/SecondOrder.lean)分别核查误差加速度的系数和两个有序混合项。 |
| [HighTrigger](../ILeanSafeAutonomyCBF/EventDriven/HighTrigger.lean) | 监测模型位移、状态误差和第 1 至第 $m$ 阶误差导数。任一分量首次触界即结束当前保持段。[测试](../Tests/HighTrigger.lean)覆盖仅最高阶触界、无触界截短段与始终无触界。 |
| [HighJet](../ILeanSafeAutonomyCBF/EventDriven/HighJet.lean) | 用模型状态及第 0 至第 $m-1$ 阶误差组成扩展状态，单列第 $m$ 阶导数。`P.points` 还要求受约束的各层均非负。`P.Consistent` 单独检查重建输出、逐层可微性和低层递推。 |
| [HighChain](../ILeanSafeAutonomyCBF/EventDriven/HighChain.lean) | 用段内导数证明扩展状态的速度式。`trace_eq_physical` 在一致性等条件下把各层与末行对应到实际输出的微分递推。该等式无需整段安全。 |
| [HighExtrema](../ILeanSafeAutonomyCBF/EventDriven/HighExtrema.lean) | 给出式 (7.23) 搜索域非空及紧性的充分条件。在非空紧域上，四个标量项与各输入列分别连续时，式 (7.24)–(7.28) 的极值均可取到。 |
| [HighRow](../ILeanSafeAutonomyCBF/EventDriven/HighRow.lean) | 由末个受约束层的完整微分展开末行。使用冻结系数时需分别核对最高阶误差系数与输入列。`HighExact` 可导出 `HighBound`，后者允许使用未取到的有效界。四个标量项的分项下界与合并下界相等，当且仅当有共同最小点，前提是各最小值均取到。 |
| [HighBoundary](../ILeanSafeAutonomyCBF/EventDriven/HighBoundary.lean) | 用右侧局部保持与 `HOCBF.Chain` 的标量比较把末个受约束层的严格进入传至所有低层。[中间初值测试](../Tests/HighBoundary.lean)展示三阶递推中仅有首尾两层初值和正末行仍会越界。 |
| [HighSafety](../ILeanSafeAutonomyCBF/EventDriven/HighSafety.lean) | `theorem72_on_hold` 处理首次分量触界段，`theorem72_no_hit` 处理无触界的有限截短段。二者复用 `HighBound.on_hold`，同时得到物理安全、各层非负和实际末行非负。 |
| [DegreeBracket](../ILeanSafeAutonomyCBF/Dynamics/DegreeBracket.lean) | 动力系统层的通用引理。仅依赖相对阶与 Mathlib 的向量场 Lie 括号。消去低阶输入项需局部恒等式。 |
| [HighestTower](../ILeanSafeAutonomyCBF/EventDriven/HighestTower.lean) | 在 `HighData.tower` 上分别平移每阶误差，证明最高阶误差系数与重建输出微分相等。 |
| [TowerSafety](../ILeanSafeAutonomyCBF/EventDriven/TowerSafety.lean) | 组合前两项，用真实输出微分核对 `HighBound.on_hold` 的严格改善条件。保留沿解低层一致性，见[定理 7.2 条件版](Chapter7Coverage.md#highest-tower)。 |
| [HighProgram](../ILeanSafeAutonomyCBF/EventDriven/HighProgram.lean) | 将余项下界计入式 (7.29) 一次，复用一阶的事件决策和自由 CLF 松弛。式 (7.30) 的冻结问题可行当且仅当存在满足输入盒与鲁棒行的同一输入。若指令的盒坐标可还原决策变量，可行也等价于最优解存在。 |
| [HighUniform](../ILeanSafeAutonomyCBF/EventDriven/HighUniform.lean) | 给定固定的层函数，`UniformOn` 对独立监测盒和候选指令集量化。由严格起步和首次触界得出真实数据的盒内一致性，再由 `HighExact.safe_of_feasible` 直接调用原单段定理。 |
| [HighFamily](../ILeanSafeAutonomyCBF/EventDriven/HighFamily.lean) | `forInput` 保持模型和监测条件不变，按所选指令指定递推。`CommonBound` 在输入域与监测盒的乘积上统一取界，限制到相应的安全域后复用 `HighBound.on_hold`。参见[保守性边界](../Tests/HighOuterBox.lean)与[下游示例](LibraryUsage.md#high-uniform)。 |
| [Execution](../ILeanSafeAutonomyCBF/EventDriven/Execution.lean) | `LocalDwell` 刻画有限时域内时钟的间隔。`FullExecution` 复用 `SampledData.IsExecution` 描述相接物理解。局部后继关系可携带控制器记忆、输入限制和重置条件。 |
| [FullSafety](../ILeanSafeAutonomyCBF/EventDriven/FullSafety.lean) | 将 `LowPiece`、`HighPiece` 接到物理执行。保持段独立给出，切换点单独检查物理衔接和高阶低层传递。另可从一阶后继构造事件序列，见[下游调用](LibraryUsage.md#full-execution)。 |

**异点评价。** [反例 148](../Tests/Counterexamples/MixedEvaluation.lean)的真实系统和模型对同一安全函数均具有二阶相对阶。同点输入项均为零，但 $Db(x(t))g_a(y(t))=t$。取 $u=1/2$ 时，仅按漂移递推得到的第一层比实际值少 $t/2$。对该递推层求完整微分得到输入列 $2+t$，冻结误差后对模型求 Lie 导数得到的列为 $1$。两条轨迹在检验区间内均保持安全。反例排除了由同点相对阶直接推出异点消项的推理，未否定定理 7.2 的安全结论。

**分项取界的代价。** [阻尼系统测试](../Tests/HighJoint.lean#L199)证明同一搜索域上，分项方法要求 $u\ge2$，联合方法只要求 $u\ge-2$。

**可行性与安全性分开检验。** [冻结决策测试](../Tests/HighProgram.lean)从 $(b,-b)$ 出发，取 $b\ge 0$ 和输入盒 $[-2,2]$。余项下界为 $-b$，使鲁棒约束变为 $u\ge b$，提升问题存在最优解当且仅当 $b\le 2$。测试使用单点搜索域，无法提供保持段所需的严格初始裕量。

**定理 7.2 的单段修正。** 首触版要求 $m>1$、各受约束层初值非负、恒定共同输入下的实际执行、误差在本段内 $m$ 阶连续可微、模型域与中心条件、逐层一致性及增益符号条件。对有限个监测分量和输入列，用精确极值构造鲁棒行，并要求所选输入使该行非负。监测量初始严格在盒内，首次分量触界前最高阶误差导数仍严格在盒内。其系数在半开段上非零时，实际末行在当前安全点严格大于鲁棒行。仅在这些点使用搜索域的下界，即可先证明交集安全，再复查整个闭段的末行。通用版也允许用严格为正的鲁棒行取得所需的严格性。结论止于本段终点，下一次求解、重置后各层初值和多段时间覆盖仍需分别证明。

**独立下游。** [双积分器模型](../integration/Downstream/IntegralDemo/HighModel.lean)给出二阶链。[极值计算](../integration/Downstream/IntegralDemo/HighExtrema.lean)得到鲁棒行 $u-1$。[实际执行](../integration/Downstream/IntegralDemo/HighHold.lean)取 $u=1$，模型与真实状态均为 $(t^2/2,t)$，在 $t=1/2$ 首次触界。此时鲁棒行取等号，而整个闭段上的物理末行为 $1+2t+t^2/2$。

<a id="multi-hold"></a>

### 单智能体多段安全与时间覆盖

[定理 7.1 和 7.2 的多段条件版](Chapter7Coverage.md#multi-hold)对同一条真实轨迹逐段检验共同执行。旧指令对应的闭段保留终点，下一段使用新模型、新指令和各自的单侧导数。相邻两段共享真实状态，模型状态可以跳变。单段解、事件时刻和每次更新后的可行决策仍须提供。

| 模块 | 职责 |
| --- | --- |
| [Coverage](../ILeanSafeAutonomyCBF/EventDriven/Coverage.lean) | 分开陈述段内保持、端点传递、物理结论三项条件。有限前缀只使用截至目标段的证据。给定覆盖时，只归纳到包含目标时刻的那一段。 |
| [Dwell](../ILeanSafeAutonomyCBF/EventDriven/Dwell.lean) | 由首次触界得到时长下界。比较实际时长与下界的部分和，复用 `SampledData.Schedule` 的半轴覆盖判据。 |
| [RateDwell](../ILeanSafeAutonomyCBF/EventDriven/RateDwell.lean) | 将 `Hold` 中的共同解、沿解速度范数及分量空间常数转换成 `Dwell` 中的驻留证书。允许各面有独立变化界，按初始剩余裕量验证[共同时间预算](Chapter7Coverage.md#rate-dwell)。 |
| [SampleGuard](../ILeanSafeAutonomyCBF/EventDriven/SampleGuard.lean) | 在 `Safety` 之上分开处理闭判据与严格判据。由三组逐坐标证书推出[一阶采样间安全](TheoremIndex.md#evt-309)。 |
| [SampleWindow](../ILeanSafeAutonomyCBF/EventDriven/SampleWindow.lean) | 将 `SampledData.Schedule` 有限前缀和 `RateDwell` 所用的 `FaceDwell` 分别接入采样证书，核对[响应终点与重启](Chapter7Coverage.md#sample-guard)。 |
| [LowSequence](../ILeanSafeAutonomyCBF/EventDriven/LowSequence.lean) | 在一阶输出不变时，将前段终点的非负性传给下一段。给出有限前缀、无限事件序列和有限次事件后永久保持的结论。 |
| [Restart](../ILeanSafeAutonomyCBF/EventDriven/Restart.lean) | 分别检验物理低层初值和新段监测条件。模型状态同步只消去状态误差，其他各阶需单独核实。 |
| [HighPiece](../ILeanSafeAutonomyCBF/EventDriven/HighPiece.lean) | 记录当前段的输入、误差导数与递推证据，区分事件前后的高阶量。 |
| [HighSequence](../ILeanSafeAutonomyCBF/EventDriven/HighSequence.lean) | 对任意已覆盖时刻证明物理输出安全。覆盖整个半轴时，[活动段定理](../ILeanSafeAutonomyCBF/EventDriven/HighSequence.lean#L58)还给出该段各物理层及末行非负，切换时采用新指令。 |

**怎样传递高阶初值。** `LayerLink` 要求切换时各受约束物理层的新值不低于旧值。这是传递非负性的充分条件，末行残差允许随指令变化。若能用 `StateLayers` 将各低层都表示为同一组真实状态函数，旧段和新段的值自然相等。二阶输出还可用 `LayerLink.two` 直接从真实系统的输入阶得到衔接关系。新指令的监测裕量仍要另验。

**如何核实覆盖。** 对每个有限保持段 $[t_n,t_{n+1}]$，设全部监测分量在重置后的初始裕量至少为 $\eta_n>0$。若每个观测量 $f$ 在这一段满足 $|f(t)-f(t_n)|\le L_n(t-t_n)$ 且 $L_n>0$，则任意分量首次触界都需要至少 $\eta_n/L_n$ 的时间。最高阶误差导数也需要这样的变化界。仅给出它的幅值上界不能推出变化界。

- 对无限多个有限保持段，全半轴覆盖等价于**实际时长**的部分和趋于正无穷。只要可证下界 $\eta_n/L_n$ 的部分和趋于正无穷就足够。统一正下界是一个特例。[调和间隔测试](../Tests/EventDwell.lean#L74)用 $1/(n+1)$ 验证没有统一正下界时仍可覆盖半轴。
- [反例 149](Assumptions.md#event-zeno-149)保持模型场固定，每次同步模型状态。速差分量首次触界生成 $t_n=1-2^{-n}$，各段均严格起步，却只覆盖 $[0,1)$。该构造核实鲁棒可行输入，不主张所选输入在包含松弛罚项的优化中取优，也不满足式 (7.20) 的累计漂移修正。
- 对有限次事件后的永久保持，需给出覆盖剩余半轴的共同解，并检验监测量不再触界。无需添加虚拟事件，也不由无触界推断解全时存在。

**两种重启风险。** [重启测试](../Tests/EventRestart.lean)在状态与速差同时归零的情形下得到严格起步的精确条件，二阶半径必须大于 2。另一个测试把一阶系统的输入从 1 切换为 $-2$，状态仍连续，但额外计算的第一层从 2 变为 $-1$。该例说明仅凭状态连续性不能传递任意高阶层，未满足二阶输入阶假设。

**独立调用。** [一阶算例](../integration/Downstream/IntegralDemo/EventSequence.lean)验证单位时长的重复触发，以及三次事件后切换至永久静止的轨迹。[高阶算例](../integration/Downstream/IntegralDemo/HighSequence.lean)取双积分器轨迹 $(t,1)$，每隔半秒模型位置触界，检验各段的物理低层衔接。参阅[本批定理索引](TheoremIndex.md#multi-hold)。

**二阶有限前缀与永久末段。** [`BrakePath`](../integration/Downstream/IntegralDemo/BrakePath.lean) 复用 `HighModel` 构造两个闭域上的同一条解并计算物理层。[`BrakeBounds`](../integration/Downstream/IntegralDemo/BrakeBounds.lean) 复用 `HighExtrema` 验证搜索域下界及其可达性。[`BrakeTail.confirmed`](../integration/Downstream/IntegralDemo/BrakeTail.lean#L111) 组合二者，由主库总入口直接调用 [EVT-133](TheoremIndex.md#evt-133)。[负向回归](../Tests/EventTailLink.lean#L39)只在测试目标中复用 `Tests.EventRestart`，下游不依赖测试或示例，主库不反向导入下游。见[调用方法](LibraryUsage.md#brake-tail)。

<a id="multi-agent"></a>

### 多智能体事件的搜索域、决策和执行

第 7.2.3 节有两个直接导入入口。[JointControl](../ILeanSafeAutonomyCBF/EventDriven/JointControl.lean)处理同时满足全部硬约束的输入，[Network](../ILeanSafeAutonomyCBF/EventDriven/Network.lean)处理给定执行的共同更新和物理安全。将两者分开，便于使用其他求解器或直接提供经检验的输入。

1. **构造决策问题。** [PairDomain](../ILeanSafeAutonomyCBF/EventDriven/PairDomain.lean)将式 (7.32) 重排为一阶 `Cell` 的搜索点，并保留联合域中自车样本必须相同的约束。`JointControl` 复用 `Constraints.JointFeasibility` 和 `RobustRow`。求解时每对可以有不同辅助变量，所有对共用物理指令。
2. **选择事件时刻。** [SignEvent](../ILeanSafeAutonomyCBF/EventDriven/SignEvent.lean)分清三种符号事件。[Race](../ILeanSafeAutonomyCBF/EventDriven/Race.lean)只依赖事件谓词与时钟，区分每个局部事件是首次发生还是尚未发生。[Seven](../ILeanSafeAutonomyCBF/EventDriven/Seven.lean)把三类自车监测、三类邻居监测和输入列事件合并，核验驻留时间下界能否覆盖所有触发原因。[SignBand](../ILeanSafeAutonomyCBF/EventDriven/SignBand.lean)在每段起点选择原列或剩余带宽作为监测信号。[SignSafety](../ILeanSafeAutonomyCBF/EventDriven/SignSafety.lean)允许逐段选择监测列或使用迟滞规则。替换信号只影响事件时刻，`LowPiece` 的控制维数和全域双端证书保持完整。
3. **证明实际安全。** [MultiSafety](../ILeanSafeAutonomyCBF/EventDriven/MultiSafety.lean)将每对的 `LowPiece` 或 `HighPiece` 限制到共同段上，复用首次触界与提前结束的证明分支。`Network` 显式要求每对包含同一自车轨迹，验证物理监测分解并组合全时覆盖与共同安全。[Compatibility](../ILeanSafeAutonomyCBF/EventDriven/Compatibility.lean)处理位置、速度与给定向量场的重构判据。[HighNetwork](../ILeanSafeAutonomyCBF/EventDriven/HighNetwork.lean)在 `multi_high` 上加入共同投影和时间覆盖，保留不同阶次。[PairColumn](../ILeanSafeAutonomyCBF/EventDriven/PairColumn.lean)分解自车与邻车方向。[HighPair](../ILeanSafeAutonomyCBF/EventDriven/HighPair.lean)使用直接成对状态、共用自车监测与完整输入列。

**ACC 切换接口。** [GapRegular](../ILeanSafeAutonomyCBF/EventDriven/GapRegular.lean)沿用 `GapHold` 的公共速率，引入逐段导数和监测预算。[GapJump](../ILeanSafeAutonomyCBF/EventDriven/GapJump.lean)刻画第一层跳量并复用标量指数估计。[GapResample](../ILeanSafeAutonomyCBF/EventDriven/GapResample.lean)按右侧信息更新偏置并验证换力裕量。[GapSwitch](../ILeanSafeAutonomyCBF/EventDriven/GapSwitch.lean)复用已有力窗、制动预算和保持证书，允许同一物理余量在切换点有两个单侧速率。概率分布与特定车辆轨迹保留在[反例测试](../Tests/Counterexamples/GapFlip.lean)中。

**ACC 低速接口。** [GapPositive](../ILeanSafeAutonomyCBF/EventDriven/GapPositive.lean)在严格正速盒内复用 `Minimum` 和 `Decision`。[GapInfimum](../ILeanSafeAutonomyCBF/EventDriven/GapInfimum.lean)给出一类跨零阻力的精确下确界及取得判据。[GapFloor](../ILeanSafeAutonomyCBF/EventDriven/GapFloor.lean)将一般速度项下界传给鲁棒行。[GapFloorProgram](../ILeanSafeAutonomyCBF/EventDriven/GapFloorProgram.lean)的 `FloorDecision` 保留原目标及软约束，安全性需要有效下界和同一保持力的执行证据。[GapRest](../ILeanSafeAutonomyCBF/EventDriven/GapRest.lean)直接依赖轨迹层，独立审查静止初值的经典解。见[两种修正与适用范围](Chapter7Coverage.md#speed-floor)。

[双邻居算例](LibraryUsage.md#multi-agent)分别验证不同步触界和同时触界，两者均在全局事件发生时统一更新。异步保持的旧指令、旧中心及局部重置规则不属于这一接口。原书只提出推广思路，索引将[相应安全结果](Chapter7Coverage.md#safety723)登记为项目推广定理。

<a id="unknown-acc"></a>

### 未知动力学下的 ACC

[车距通道](../ILeanSafeAutonomyCBF/EventDriven/GapRow.lean)只要求标量导数，避免把时变扰动强行解释为自治场。其上先由[冻结优化](../ILeanSafeAutonomyCBF/EventDriven/GapProgram.lean)消去独立误差盒，再由[采样保持](../ILeanSafeAutonomyCBF/EventDriven/GapHold.lean)把量测误差、读数年龄和增长界接入物理安全。独立的[重置模块](../ILeanSafeAutonomyCBF/EventDriven/GapReset.lean)复用历史和，不将重置后的零位置误差当作导数清零。总入口保留 `GapHold` 和 `GapReset`。在它们之上，[GapMargin](../ILeanSafeAutonomyCBF/EventDriven/GapMargin.lean) 把换力闭窗口加入原硬力区间，仍使用原目标与松弛行。[GapContinuation](../ILeanSafeAutonomyCBF/EventDriven/GapContinuation.lean) 用 `HoldBudget` 构造 `Guard`，通过 `LimitedExecution` 跟踪实际旧力并证明有限步递归可行性。参见[600 段调用](LibraryUsage.md#gap-margin)。

具体车辆参数和符号阻力保留在[车辆模型](../Examples/UnknownACC.lean)。[车辆解](../Examples/ACCGapTrace.lean#L104)可生成标量导数证书。[连续触发正例](../Examples/ACCEventHold.lean#L205)另走 `HighPiece` 与定理 7.2 的证明路径。离散采样需要覆盖和裕量，无需声称传感器找到了真实首次触界。两条路径的适用条件见[第 7 章覆盖记录](Chapter7Coverage.md#hold73)。

### 导入规则

- [总入口](../ILeanSafeAutonomyCBF.lean)通过 `public import` 直接导入 165 个专题模块，传递覆盖全部 305 个专题模块。使用 `import ILeanSafeAutonomyCBF` 即可访问全部公开声明。直接导入的模块为`Adaptive.ComparisonTrajectory`、`Adaptive.ConstantChain`、`Adaptive.Existence`、`Adaptive.Hybrid`、`Adaptive.Recovery`、`Adaptive.Relaxation`、`Adaptive.RelaxationHold`、`Adaptive.RelaxationInput`、`Adaptive.RelaxationNoise`、`Adaptive.RelaxationProjection`、`Adaptive.RelaxationStep`、`Adaptive.RelaxationThreshold`、`Adaptive.RelaxationTracking`、`Adaptive.Strict`、`Adaptive.TimedForce`、`Adaptive.TrackingConvergence`、`CBF.ForwardInvariance`、`CBF.Restricted`、`CBF.Violation`、`CLF.ExponentialStability`、`Constraints.JointFeasibility`、`Constraints.OpposedRows`、`Constraints.ScalarBounds`、`Constraints.SymmetricBox`、`Dynamics.BoundaryTransfer`、`Dynamics.GlobalExistence`、`Dynamics.LocalGrowth`、`Dynamics.ModelMatching`、`Dynamics.RelativeDegree`、`EventDriven.Compatibility`、`EventDriven.DriftHistory`、`EventDriven.Dwell`、`EventDriven.Execution`、`EventDriven.Extrema`、`EventDriven.FullSafety`、`EventDriven.GapContinuation`、`EventDriven.GapFloor`、`EventDriven.GapFloorProgram`、`EventDriven.GapHold`、`EventDriven.GapInfimum`、`EventDriven.GapJump`、`EventDriven.GapMargin`、`EventDriven.GapPositive`、`EventDriven.GapRegular`、`EventDriven.GapResample`、`EventDriven.GapReset`、`EventDriven.GapRest`、`EventDriven.GapSwitch`、`EventDriven.HighExtrema`、`EventDriven.HighFamily`、`EventDriven.HighNetwork`、`EventDriven.HighPair`、`EventDriven.HighProgram`、`EventDriven.HighSafety`、`EventDriven.HighSequence`、`EventDriven.HighUniform`、`EventDriven.HighestTower`、`EventDriven.JointControl`、`EventDriven.LowSequence`、`EventDriven.ModelCLF`、`EventDriven.Network`、`EventDriven.ObjectiveTransfer`、`EventDriven.PairColumn`、`EventDriven.Program`、`EventDriven.RateDwell`、`EventDriven.RestartProgram`、`EventDriven.Safety`、`EventDriven.SampleGuard`、`EventDriven.SampleWindow`、`EventDriven.SecondOrder`、`EventDriven.SignBand`、`EventDriven.SignSafety`、`EventDriven.TowerSafety`、`Feasibility.CandidateDomain`、`Feasibility.Comparison`、`Feasibility.FiniteHorizon`、`Feasibility.LowerBound`、`Feasibility.Positive`、`Feasibility.RowBridge`、`Feasibility.SecondOrder`、`HOCBF.AlongSolution`、`HOCBF.AuxiliaryBoundedness`、`HOCBF.DirectChannels`、`HOCBF.DirectCoefficient`、`HOCBF.ForwardInvariance`、`HOCBF.HOBF`、`HOCBF.InitialGains`、`HOCBF.IntegralSafety`、`HOCBF.Interval`、`HOCBF.OutputSafety`、`HOCBF.Strict`、`Invariance.Intersection`、`Invariance.Nagumo`、`Invariance.SafeExistence`、`Learning.AugmentedHold`、`Learning.AugmentedMargin`、`Learning.ClosedRegion`、`Learning.ContinuousLabels`、`Learning.FeedbackGuarantee`、`Learning.Generalization`、`Learning.GlobalRestarts`、`Learning.PowerChain`、`Learning.PowerSmooth`、`Learning.Replay`、`Learning.ReplayDiagnosis`、`Learning.RegularDepth`、`Learning.RowDerivative`、`Learning.ScoreDerivative`、`Learning.ScoreEvidence`、`Learning.SearchPriority`、`Learning.StoppingRate`、`Learning.TransverseEvent`、`Learning.TranslatedReplay`、`OptimalControl.CostShift`、`OptimalControl.Feasibility`、`OptimalControl.PiecewiseClassical`、`OptimalControl.PiecewiseCost`、`OptimalControl.SquaredEffort`、`Optimization.RelaxedInterval`、`Optimization.ScalarInterval`、`Recovery.Authority`、`Recovery.FiniteTime`、`SampledData.BrakingLoss`、`SampledData.StoppingMargin`、`SampledData.TrackingError`、`Synthesis.AdaptiveAttainment`、`Synthesis.AdaptiveBoundary`、`Synthesis.AdaptiveComparison`、`Synthesis.AdaptiveConsistency`、`Synthesis.AdaptiveDimension`、`Synthesis.AdaptiveExecution`、`Synthesis.AdaptiveFeasibility`、`Synthesis.AdaptiveHoldMargin`、`Synthesis.AdaptiveProcess`、`Synthesis.AdaptiveRetarget`、`Synthesis.AdaptiveSimulation`、`Synthesis.AdaptiveTracking`、`Synthesis.CBFQP`、`Synthesis.DirectResidual`、`Synthesis.FeasibilityQP`、`Synthesis.FeedbackTracking`、`Synthesis.HeldCBF`、`Synthesis.HeldEndpoint`、`Synthesis.HeldFeasibility`、`Synthesis.HeldProjection`、`Synthesis.HeldSafety`、`Synthesis.HighOrderFeasibility`、`Synthesis.HOCBFMargin`、`Synthesis.HOCBFQP`、`Synthesis.HOCBFQPGeometry`、`Synthesis.OCBFContinuous`、`Synthesis.OCBFGeometry`、`Synthesis.OCBFHold`、`Synthesis.RecoveryExecution`、`Synthesis.RecoveryOptimum`、`Synthesis.RelaxationFeasibility`、`Synthesis.RelaxationFeedback`、`OptimalControl.FreePlanning`、`OptimalControl.Normalization`、`OptimalControl.ReferenceTracking`、`OptimalControl.TripBoundary`、`OptimalControl.FeedbackReference` 和 `OptimalControl.SoftTracking`、`OptimalControl.HardSafety`、`OptimalControl.HardFeasibility`。
- [第 5.2.6 节](#composite)可单独导入 `ILeanSafeAutonomyCBF.Learning.Horizon`。该模块公开导入 `Dynamics.ConstantInput` 和 `Learning.FeedbackReplay`，总入口依次经 `Learning.RegularDepth` 和 `Learning.ReplayChoice` 公开导入该模块，继续导出反馈回放。域外泛化仍由 `Learning.Generalization` 独立导出。
- [第 4.1 节](#penalty)可按用途独立导入。`Feasibility.Zero` 汇合 `Extrema` 与 `Penalty`，`Feasibility.SecondOrder` 经它导出定理和推论。`Feasibility.Positive` 只依赖 `Feasibility.Penalty`，两条罚权分支都无需引入 QP。只需约束几何时使用 `Constraints.BoxSupport`，通过 `Synthesis.HOCBFMargin` 可将其用于 `Synthesis.HOCBFQP` 中的实际主行。
- [第 4.2.1 节](#first-order)有两条几何分支。`Constraints.ConflictFree` 经 `Feasibility.Invariant` 接入实际 CBF 行。`Constraints.SymmetricBox` 直接从总入口导出。只需给定闭环解上的一阶结论时导入 `Feasibility.Invariant`，在它之上分别导入 `Feasibility.Candidate` 或 `Feasibility.Recursive`。需要连接第 2 章逐点问题或式 (4.17) 时再导入 `Synthesis.FeasibilityQP`。 [变号点的可行性保持](Chapter4Coverage.md#lower-bound)可单独导入 `Feasibility.LowerBound`，无需依赖 QP。 若要检查哪些采样点还需验证下一次求解，导入 `Feasibility.FiniteHorizon` 即可。它将 `SampledData.Schedule` 的时钟和 `Feasibility.Recursive` 的允许转移结合起来。
- [第 4.2.2 节一般理论](#high-order)在 `Feasibility.HighOrder` 把自治高阶末行接入一阶可行性判据，`Feasibility.HighOrderControl` 另引入候选函数和第 3 章沿解结论。二者均可独立于 QP 与最优控制导入。只需式 (4.27) 的有限时域接口时导入 `OptimalControl.HighOrder`，需要逐点问题、后继证明或多行判据时导入 `Synthesis.HighOrderFeasibility`。
- [例 4.4](#acc-example44)引出的 `Feasibility.Comparison` 只直接导入 `Feasibility.HighOrderControl`。比较定理不依赖车辆参数、阻力模型或最优控制。具体车辆数据与轨迹留在 `Examples` 和 `Tests` 中。
- [定义 3.1](#relative-degree)可单独导入 `ILeanSafeAutonomyCBF.Dynamics.RelativeDegree`。它公开导入 `Dynamics.TotalDerivative`，后者复用 `Dynamics.LieDerivative` 和 `Dynamics.Trajectory`。这条分支不依赖 CBF、CLF 或优化模块。
- [定义 3.2 与定理 3.1](#hobf)可单独导入 `ILeanSafeAutonomyCBF.HOCBF.HOBF`。它公开导入 `Dynamics.TotalDerivative`、`HOCBF.Chain` 与 `Invariance.TimeVarying`。只需标量递推时导入 `HOCBF.Chain` 即可，无需引入具体向量场或相对阶。
- [定义 3.3 与定理 3.2](#hocbf)可单独导入 `ILeanSafeAutonomyCBF.HOCBF.ForwardInvariance`，它依次经 `HOCBF.Book`、`HOCBF.Expansion` 导出 `HOCBF.Basic`。后者只依赖 `Dynamics.TimeVaryingRelativeDegree` 与 `HOCBF.HOBF` 两个项目内模块。只检验混合项时可直接导入 `HOCBF.Expansion`。`HOCBF.Book` 另导入 `CBF.Basic`，用于一阶自治特例。
- [第 3.3 节](#acc)的车距证明复用三个通用模块。`HOCBF.AlongSolution` 只依赖 `HOCBF.Basic` 和 `Foundations.QuadraticComparison`。只需比较二次增益时可以直接导入后者。`Constraints.ScalarBounds` 只依赖 `Constraints.JointFeasibility`，不依赖具体的 ACC 动力学。
- [第 3.4 节](#ihocbf)中，`HOCBF.DirectChannels` 检查指定直达通道，`HOCBF.IntegralSafety` 证明定理 3.3 的条件版。二者各自只公开导入 `HOCBF.Integral`，后者汇合 `Dynamics.ChannelDegree`、`Dynamics.Augmentation` 和 `HOCBF.AuxiliaryBounds`。`HOCBF.DirectCoefficient` 只从 `HOCBF.DirectChannels` 导入项目内声明，复用 `directRow_eq` 衔接自治行与时变递推。按需导入上述模块即可分别处理分通道相对阶、解的投影和辅助输入界，无需依赖优化模块或具体模型。
- [第 3.5 节](#hocbf-qp)中，构造高阶决策只需导入 `Synthesis.HOCBFQP`。证明有限行表示、凸性及最优性时可导入 `Synthesis.HOCBFQPGeometry`，它公开导入前者。`Synthesis.HeldSafety` 只依赖 `HOCBF.AlongSolution`、`HOCBF.IntegralSafety` 和 `SampledData.IntervalSafety`，无需导入 QP 模块。
- [正阶输出与执行投影](#covered-projection)可分别导入。`HOCBF.OutputSafety` 只依赖 `HOCBF.Basic`。`SampledData.Coverage` 只依赖 `SampledData.Schedule`。`Synthesis.HeldProjection` 公开导入 `SampledData.Coverage` 和 `Synthesis.HeldSafety`，总入口通过它导出覆盖判据。
- 只需约束几何时可单独导入 `Constraints.InputBox` 或 `Constraints.JointFeasibility`，后者公开导入 `Constraints.Affine`。使用 `Constraints.BarrierRows` 可在不引入积分代价的情况下核对两条仿射约束。
- 逐点优化可单独导入 `Optimization.QuadraticProgram`，不依赖动力学。[区间投影](#scalar-projection)可单独导入 `Optimization.ScalarInterval`，它只公开导入前者。只需平方代价的凸性时导入 `Optimization.QuadraticCost`，只需输入盒和半空间的几何结论时导入 `Constraints.InputGeometry`。`Synthesis.CBFQP` 汇合这些分支，并公开导入 `OptimalControl.CBF` 和 [Constraints.Attainment](#attainment)。
- 给定一条解时，可单独导入 `CLF.Relaxed` 或 `CLF.Tracking`，两者都不依赖优化问题。只需从式 (2.21) 导出安全性时导入 `Synthesis.FeedbackSafety`。`Synthesis.FeedbackTracking` 公开导入后者、`CLF.Tracking` 和 `OptimalControl.QuadraticBounds`，把两种时域上的可行解接到同一套估计。
- [区间模块](#interval)可单独导入 `Invariance.Interval`。[采样分支](#sampled)的 `SampledData.Schedule` 只依赖轨迹与控制仿射系统，`SampledData.IntervalSafety` 再引入区间不变性。`Synthesis.HeldCBF` 将 `CBF.Interval` 中的轨迹安全判据应用于保持执行，这些模块均不要求先建立优化问题。
- [延拓与存在性](#continuation)分开导入。已有同初值解时用 `Invariance.SafeExistence`，需从统一 Lipschitz 条件证明前向完备时用 `Dynamics.GlobalExistence`。两者均复用 `Dynamics.Continuation`。只检验有限段增广解时可单独导入 `HOCBF.Interval`。
- [辅助有界性](#auxiliary-boundedness)按需导入。`Dynamics.Boundedness` 只从项目内导入 `Foundations.Nonnegative`，可独立处理任意轨迹。`HOCBF.AuxiliaryBoundedness` 将其与 `HOCBF.IntegralSafety` 结合，分别提供辅助系统与增广系统的推论。
- 原有六个转发文件已删除。依赖旧路径的代码可统一改用总入口，或根据[第五节](#migration)按需导入。公开声明的命名空间和点记号保持不变。库内模块只导入所需的下层模块，避免循环依赖。
- `Applications` 允许按场景单独导入。`Examples` 和 `Tests` 在主库之外，由 [Lake 配置](../lakefile.toml)中的 `Checks` 目标递归纳入。测试可以导入示例，主库不依赖测试和示例。
- 原书编号、页码与验收状态见[原书清单](BookMap.md)。[定理索引](TheoremIndex.md)按要证明的结论定位公开声明，[数学假设清单](Assumptions.md)解释量词与反例。[使用指南](LibraryUsage.md)给出调用方法，[入库标准](TheoremAdmission.md)列出验收依据。

<a id="migration"></a>

## 五、迁移与实施路线

### 现有声明的归属

下表链接到目前已实现的源文件。导入时在模块名前加 `ILeanSafeAutonomyCBF.`，例如 `import ILeanSafeAutonomyCBF.Dynamics.Trajectory`。声明名省略公共命名空间 `SafeAutonomyCBF` 。在适用时还会省略 `ControlAffineSystem` 或 `SampledData` 前缀。

| 模块 | 数学内容 | 公开声明 |
|---|---|---|
| [`Foundations.ClassK`](../ILeanSafeAutonomyCBF/Foundations/ClassK.lean) | K 类与扩展 K 类函数 | `ClassKOn`、`IsClassK`、`IsExtendedClassK`、`IsExtendedClassK.restrict`、`IsClassK.mapsTo` |
| [`Foundations.ExponentialBound`](../ILeanSafeAutonomyCBF/Foundations/ExponentialBound.lean) | 标量指数估计及二次界推论 | `exp_bound_of_deriv`、`exp_bound_of_sq_bound` |
| [`Foundations.Nonnegative`](../ILeanSafeAutonomyCBF/Foundations/Nonnegative.lean) | 任意起点和时刻零起点的标量非负性 | `nonneg_of_deriv_nonneg_of_neg_on`、`nonneg_of_deriv_nonneg_of_neg` |
| [`Foundations.Comparison`](../ILeanSafeAutonomyCBF/Foundations/Comparison.lean) | 扩展 K 类的负半轴区间符号与受迫标量比较 | `IsExtendedClassK.nonpos_of_nonpos`、`nonneg_of_forcing_nonneg_on_neg` |
| [`Foundations.QuadraticComparison`](../ILeanSafeAutonomyCBF/Foundations/QuadraticComparison.lean) | 有限区间上的 K 类、负值延拓、半轴上的 Lipschitz 限制与二次保号 | `isClassK_quadratic`、`quadratic_not_lipschitzOn_ray`、`quadratic_pos_of_neg`、`nonneg_of_quadratic_deriv` |
| [`Foundations.RelaxedBound`](../ILeanSafeAutonomyCBF/Foundations/RelaxedBound.lean) | 松弛下降式的区间上界与半轴极限 | `relaxed_bound_of_deriv`、`tendsto_zero_of_relaxed_deriv` |
| [`Foundations.TrackingBound`](../ILeanSafeAutonomyCBF/Foundations/TrackingBound.lean) | 固定目标误差最终有界、上极限与收敛 | `tracking_eventually_le`、`tracking_limsup_le`、`tracking_tendsto_of_value` |
| [`Dynamics.ControlAffine`](../ILeanSafeAutonomyCBF/Dynamics/ControlAffine.lean) | 控制仿射系统与闭环向量场 | `ControlAffineSystem`、`closedLoop` |
| [`Dynamics.ClosedLoop`](../ILeanSafeAutonomyCBF/Dynamics/ClosedLoop.lean) | 闭环局部 Lipschitz 性 | `locallyLipschitz_closedLoop` |
| [`Dynamics.Trajectory`](../ILeanSafeAutonomyCBF/Dynamics/Trajectory.lean) | 时间域上的解、限制与前向完备性 | `IsSolutionOn`、`IsSolutionOn.mono`、`IsSolutionFrom`、`IsSolution`、`IsSolution.fromTime`、`IsForwardComplete` |
| [`Dynamics.ConstantInput`](../ILeanSafeAutonomyCBF/Dynamics/ConstantInput.lean) | 常输入解的局部时钟与唯一性 | `constantInput_shift`、`constantInput_unique` |
| [`Dynamics.Continuation`](../ILeanSafeAutonomyCBF/Dynamics/Continuation.lean) | 同初值解、闭集拼接、延拓与统一步长（DYN-013–017、025–026） | `HasSolutionFrom`、`IsForwardCompleteFrom`、`isForwardCompleteFrom_zero_iff`、`isSolutionFrom_iff_forall_on`、`IsSolutionOn.exists_union`、`IsSolutionOn.exists_extension_iff`、`isForwardCompleteFrom_of_uniform_step`、`exists_solutionFrom_of_uniform_step`、`IsForwardCompleteOn`、`IsForwardComplete.onSet` |
| [`Dynamics.GlobalExistence`](../ILeanSafeAutonomyCBF/Dynamics/GlobalExistence.lean) | 由时间连续与统一状态 Lipschitz 界证明前向完备（DYN-018） | `isForwardCompleteFrom_of_lipschitz` |
| [`Dynamics.Boundedness`](../ILeanSafeAutonomyCBF/Dynamics/Boundedness.lean) | 半轴上完整状态的范数界与次水平集判据（DYN-019–022） | `IsStateBoundedFrom`、`isStateBoundedFrom_iff_isBounded_image`、`isStateBoundedFrom_of_compact`、`sublevel_stays_of_deriv_nonpos`、`isStateBoundedFrom_of_sublevel` |
| [`Dynamics.LieDerivative`](../ILeanSafeAutonomyCBF/Dynamics/LieDerivative.lean) | CBF、CLF 和相对阶共用的 Lie 导数 | `lieF`、`lieG` |
| [`Dynamics.TotalDerivative`](../ILeanSafeAutonomyCBF/Dynamics/TotalDerivative.lean) | 时变全导数、链式法则与状态输出的仿射导数 | `totalDerivative`、`totalDerivative_eq`、`IsSolutionOn.hasDerivWithinAt_totalDerivative`、`hasDerivWithinAt_output` |
| [`Dynamics.RelativeDegree`](../ILeanSafeAutonomyCBF/Dynamics/RelativeDegree.lean) | 定义 3.1、区域限制、唯一性及沿解高阶导数 | `iteratedLieF`、`iteratedLieF_zero`、`iteratedLieF_succ`、`lieG_ne_zero_iff_exists_inputs`、`hasRelativeDegreeOn_one_iff`、`HasRelativeDegreeOn` 及其 `mono`、`input_ne_zero_iff`、`unique_of_mem`、`unique`、`hasDerivWithinAt_lower`、`hasDerivWithinAt_leading`、`iteratedDerivWithin_eq`、`iteratedDerivWithin_leading` |
| [`Dynamics.TimeVaryingRelativeDegree`](../ILeanSafeAutonomyCBF/Dynamics/TimeVaryingRelativeDegree.lean) | 时变相对阶、自治退化与实际输出导数 | `timeDrift`、`timeLieF`、`timeLieG`、`iteratedTotalF`、`totalDerivative_closedLoop`、`iteratedTotalF_zero`、`iteratedTotalF_succ`、`iteratedTotalF_autonomous`、`hasTimeRelativeDegreeOn_autonomous_iff`、`HasTimeRelativeDegreeOn` 及其 `mono`、`unique_of_mem`、`iteratedDerivWithin_eq`、`iteratedDerivWithin_leading` |
| [`Dynamics.ChannelDegree`](../ILeanSafeAutonomyCBF/Dynamics/ChannelDegree.lean) | 定义 3.4、方向扰动、单通道沿解导数、极值与空族（RD-013–027） | `HasChannelDegreeOn` 及其 `mono`、`input_ne_zero_iff`、`perturb_iff`、`unique_of_mem`、`unique`、`iteratedDerivWithin_eq`、`iteratedDerivWithin_leading`，`HasRelativeDegreeOn.le_channel_degree`，`HasRelativeDegreeSetOn` 及其 `unique`、`hasRelativeDegreeOn_iff_isLeast`、`extrema`、`auxiliary_depth`、`of_isEmpty`、`region_nonempty`、`order_pos` |
| [`Dynamics.Augmentation`](../ILeanSafeAutonomyCBF/Dynamics/Augmentation.lean) | 式 (3.15)、(3.21) 的增广、分量方程与原输入重组（DYN-008–012） | `augment`、`liftedInput`、`auxFeedback`、`solutionOn_augment_iff`、`solutionOn_augment_fst`、`solutionOn_augment_snd`、`liftedInput_mem`、`augmentNonAffine`、`solutionOn_augmentNonAffine_iff` |
| [`Invariance.Basic`](../ILeanSafeAutonomyCBF/Invariance/Basic.lean) | 安全集、前向不变性、沿解的状态约束及安全解存在性 | `safeSet`、`IsForwardInvariant`、`IsForwardInvariant.mem_of_subset`、`IsForwardInvariant.exists_safe_solution` |
| [`Invariance.Intersection`](../ILeanSafeAutonomyCBF/Invariance/Intersection.lean) | 同一向量场下的二元交与任意交 | `IsForwardInvariant.inter`、`IsForwardInvariant.iInter` |
| [`Invariance.Interval`](../ILeanSafeAutonomyCBF/Invariance/Interval.lean) | 区间与半轴不变性、解的限制、两段合并与延拓 | `IsForwardInvariantOn`、`IsForwardInvariantFrom`、`isForwardInvariantFrom_zero_iff`、`isForwardInvariantOn_self`、`IsForwardInvariantOn.restrict_solution`、`IsForwardInvariantOn.trans`、`isForwardInvariantFrom_of_forall_on`、`IsForwardInvariantFrom.on_of_extension` |
| [`Invariance.TimeVarying`](../ILeanSafeAutonomyCBF/Invariance/TimeVarying.lean) | 时变集合、固定集合特例、逐时交集与右侧局部保持 | `IsTimeVaryingInvariantFrom`、`isTimeVaryingInvariantFrom_const_iff`、`IsTimeVaryingInvariantFrom.inter`、`IsTimeVaryingInvariantFrom.iInter`、`mem_of_closed_of_right_local`、`isTimeVaryingInvariantFrom_iff_right_local` |
| [`Invariance.SafeExistence`](../ILeanSafeAutonomyCBF/Invariance/SafeExistence.lean) | 时变区间不变性与安全解存在条件（INV-023–028） | `IsTimeVaryingInvariantOn`、`isTimeVaryingInvariantOn_const_iff`、`isTimeVaryingInvariantFrom_of_forall_on`、`IsTimeVaryingInvariantFrom.exists_safe_solution`、`IsTimeVaryingInvariantFrom.exists_safe_extension`、`IsTimeVaryingInvariantFrom.on_of_restart`、`isTimeVaryingInvariantFrom_iff_forall_on_of_complete` |
| [`Invariance.RegularBoundary`](../ILeanSafeAutonomyCBF/Invariance/RegularBoundary.lean) | 正则边界充分性 | `forwardInvariant_of_boundary` |
| [`Invariance.Nagumo`](../ILeanSafeAutonomyCBF/Invariance/Nagumo.lean) | 式 (2.6) 的必要性、任意起点充分性及两种充要条件 | `IsSolutionOn.boundary_nonneg`、`IsForwardInvariantOn.boundary_nonneg`、`IsForwardInvariantFrom.boundary_nonneg`、`forwardInvariantFrom_of_boundary`、`forall_forwardInvariantFrom_iff_boundary`、`forwardInvariant_iff_boundary_autonomous` |
| [`Stability.Exponential`](../ILeanSafeAutonomyCBF/Stability/Exponential.lean) | 指数稳定性、零解、收敛与存在性 | `IsExponentiallyStableFrom` 及其 `eq_zero`、`tendsto_zero`、`exists_convergent_solution` |
| [`CBF.Basic`](../ILeanSafeAutonomyCBF/CBF/Basic.lean) | 障碍函数、值域与安全输入集 | `IsClassKFor`、`IsClassKFor.zero`、`cbfValue`、`safeInputs`、`IsCBFWith`、`IsCBF` |
| [`CBF.Restricted`](../ILeanSafeAutonomyCBF/CBF/Restricted.lean) | 受限域证书、全空间等价性与边界反证 | `IsCBFWithOn`、`IsCBFWith.restrict`、`IsCBFWithOn.mono`、`isCBFWithOn_univ_iff`、`IsCBFWithOn.of_witness`、`IsCBFWithOn.boundary_bound`、`not_isCBF_of_boundary_bound` |
| [`CBF.ForwardInvariance`](../ILeanSafeAutonomyCBF/CBF/ForwardInvariance.lean) | 定理 2.1 的边界判据、反馈版与时间信号版 | `IsCBFWith.inwardDirection`、`IsCBF.forwardInvariant_of_boundary`、`IsCBFWith.forwardInvariant`、`IsCBFWith.forwardInvariant_input` |
| [`CBF.Violation`](../ILeanSafeAutonomyCBF/CBF/Violation.lean) | 障碍违反量、半轴衰减和安全集距离 | `barrierViolation`、`barrierViolation_le_exp`、`tendsto_barrierViolation`、`tendsto_infDist_of_errorBound`、`tendsto_infDist_of_compact` |
| [`CBF.Interval`](../ILeanSafeAutonomyCBF/CBF/Interval.lean) | 给定闭区间解的 CBF 安全判据 | `IsSolutionOn.safe_of_cbf` |
| [`CBF.HalfOpen`](../ILeanSafeAutonomyCBF/CBF/HalfOpen.lean) | 左极限与半开段上的障碍比较 | `nonneg_endpoint_of_Ico`、`IsSolutionOn.safe_of_cbf_Ico` |
| [`HOCBF.Chain`](../ILeanSafeAutonomyCBF/HOCBF/Chain.lean) | 闭区间上的任意有限阶标量递推 | `hobf_chain_nonneg_of_top_on_neg`、`hobf_chain_nonneg` |
| [`HOCBF.HOBF`](../ILeanSafeAutonomyCBF/HOCBF/HOBF.lean) | 定义 3.2、定理 3.1 条件版、整段与切触判据 | `hobfPsi`、`hobfPsi_zero`、`hobfPsi_succ`、`hobfSet`、`hobfIntersection`、`mem_hobfIntersection_iff`、`hobf_nonneg_of_mem`、`IsHOBF`、`IsHOBFWith` 及其 `gain_zero`、`hasDerivWithinAt`、`mem_on`、`forwardInvariant_of_along`、`forwardInvariant_iff_along`、`isClosed_membership`、`forwardInvariant_iff_tangency`、`forwardInvariant_of_strict`、`forwardInvariant_of_local` |
| [`HOCBF.InitialGains`](../ILeanSafeAutonomyCBF/HOCBF/InitialGains.lean) | 注 3.1 逐点构造与限制 | `hobfPsi_congr_of_lt`、`hobfPsi_succ_of_eq_zero`、`notMem_hobfIntersection_of_zero_of_neg`、`linearGain_pos_iff`、`classKOn_linearGain`、`exists_strict_initial_gains` |
| [`HOCBF.Strict`](../ILeanSafeAutonomyCBF/HOCBF/Strict.lean) | 定理 3.1 严格正初值版本 | `hobfStrictIntersection`、`hobfStrictIntersection_subset` 与 `IsHOBFWith` 的 `strict_on`、`exp_lower_on`、`exists_exp_lower_on`、`strictInvariant` |
| [`HOCBF.Basic`](../ILeanSafeAutonomyCBF/HOCBF/Basic.lean) | 定义 3.3 的全导数递推、输入行与上确界 | `hocbfPsi`、`hocbfPsi_zero`、`hocbfPsi_succ`、`hocbfRegion`、`mem_hocbfRegion_iff`、`hocbfValue`、`hocbfInputs`、`mem_hocbfInputs_iff`、`HasHOCBFChain` 及其 `last_ne_zero`、`HasTimeRelativeDegreeOn.row_of_lower_terms`、`IsHOCBF`、`IsHOCBFWith` 及其 `exists_isMaxOn`、`isHOCBFWith_of_inputs` |
| [`HOCBF.OutputSafety`](../ILeanSafeAutonomyCBF/HOCBF/OutputSafety.lean) | 零阶交集与正阶输出提取（HOCBF-040–043） | `hocbfRegion_zero`、`hocbf_nonneg_of_mem`、`hocbf_nonneg_on`、`IsTimeVaryingInvariantFrom.hocbf_nonneg` |
| [`HOCBF.Expansion`](../ILeanSafeAutonomyCBF/HOCBF/Expansion.lean) | 式 (3.6) 的纯导数展开、二阶混合项、式 (3.8)–(3.9) | `timePartial`、`bookValue`、`bookValue_one`、`bookValue_two`、`hocbfValue_one_eq_bookValue`、`hocbfValue_two_eq_bookValue_add_mixed`、`autonomousPsi`、`autonomousValue`、`autonomousPsi_linear_succ`、`hocbfPsi_autonomous`、`bookValue_autonomous`、`autonomousPsi_expansion`、`hocbfValue_autonomous_eq_bookValue` |
| [`HOCBF.Book`](../ILeanSafeAutonomyCBF/HOCBF/Book.lean) | 式 (3.6)–(3.7) 的纯导数证书、实际输入集与证书转换 | `HasPureDerivatives`、`HasBookDerivatives`、`bookInputs`、`mem_bookInputs_iff`、`IsBookHOCBF`、`IsBookHOCBFWith` 及其 `exists_isMaxOn`、`toHOCBFWith_of_le`、`isBookHOCBFWith_of_inputs`、`bookInputs_eq_hocbfInputs_of_eq`、`bookValue_one_autonomous`、`hocbfInputs_one_autonomous`、`IsHOCBFWith.toCBFWith` |
| [`HOCBF.ForwardInvariance`](../ILeanSafeAutonomyCBF/HOCBF/ForwardInvariance.lean) | 定理 3.2 条件版、沿解与自治推论 | `HasHOCBFChain` 的 `hasDerivWithinAt`、`hasDerivWithinAt_lower`、`hasDerivWithinAt_last`、`mem_on`、`forwardInvariant`、`forwardInvariant_of_feedback`、`forwardInvariant_iff_along`，`IsBookHOCBFWith` 的 `forwardInvariant_of_le`、`forwardInvariant_autonomous`、`exists_mismatch_of_exit`，以及 `SatisfiesBookInputsFrom` 和 `satisfiesBookInputsFrom_of_forall` |
| [`HOCBF.AlongSolution`](../ILeanSafeAutonomyCBF/HOCBF/AlongSolution.lean) | 给定解上的逐层比较、负侧保号与任意阶二次增益 | `hocbf_mem_on_of_comparison`、`hocbf_mem_on_of_sign`、`hocbf_mem_on_quadratic` |
| [`HOCBF.AuxiliaryBounds`](../ILeanSafeAutonomyCBF/HOCBF/AuxiliaryBounds.lean) | 式 (3.17)–(3.18) 的双边约束与保持（IHOCBF-001–004） | `AuxiliaryBounds` 及其 `box`、`margin`、`region`、`inputs`、`HasChains`、`SignCondition`、`region_subset_box`、`region_eq_box_of_one`、`HasChains.stays`、`HasChains.bounds` |
| [`HOCBF.Integral`](../ILeanSafeAutonomyCBF/HOCBF/Integral.lean) | 定义 3.5、动态决策域、上确界与直达通道见证（IHOCBF-005–009、042） | `integralOutput`、`IsIHOCBF` 及其 `exists_direct_channel`、`IntegralExtension` 及其 `system`、`domain`、`inputs`、`inputs_subset`、`value_split`、`IsIHOCBFWith`、`isIHOCBFWith_of_inputs`、`IsIHOCBFWith.exists_isMaxOn`、`IsIHOCBFWith.toHOCBFWith` |
| [`HOCBF.IntegralSafety`](../ILeanSafeAutonomyCBF/HOCBF/IntegralSafety.lean) | 定理 3.3 的条件版、联合不变性、安全投影及解的提升（IHOCBF-010–014） | `IntegralExtension.region`、`IntegralExtension.jointRegion`，`IntegralExtension.IsIHOCBFWith` 的 `forwardInvariant`、`stays`、`jointInvariant`、`project`、`forwardInvariant_of_lifts` |
| [`HOCBF.Interval`](../ILeanSafeAutonomyCBF/HOCBF/Interval.lean) | 有限段上的双侧辅助界和联合交集保持（IHOCBF-031–032） | `AuxiliaryBounds.HasChains.stays_on`、`IntegralExtension.IsIHOCBFWith.stays_on` |
| [`HOCBF.AuxiliaryBoundedness`](../ILeanSafeAutonomyCBF/HOCBF/AuxiliaryBoundedness.lean) | 物理坐标有界、成对线性增益与层值重构（IHOCBF-033–041） | `AuxiliaryBounds` 中的 `CoordinatesBoundedFrom`、`HasPairedLinearGains`、`levelWidth`、`levels`、`levelBox`、`HasLevelReconstruction`，`HasChains` 的 `coordinatesBoundedFrom` 和 `stateBoundedFrom_of_reconstruction`，`IsIHOCBFWith` 的 `coordinatesBoundedFrom` 和 `auxiliaryStateBoundedFrom` |
| [`HOCBF.DirectChannels`](../ILeanSafeAutonomyCBF/HOCBF/DirectChannels.lean) | 指定直达方向的提升、逐列相对阶和决策域内的变化（IHOCBF-015–021） | `IntegralExtension.directRow_eq`，`IntegralExtension.PreservesDirectChannels` 及其 `reconstruct_add`、`channelDegree`、`recursive_ne_zero_iff`、`value_ne`、`exists_domain_variation`，`ControlAffineSystem.IsChannelPreservingIHOCBF` 及其 `toIsIHOCBF` |
| [`HOCBF.DirectCoefficient`](../ILeanSafeAutonomyCBF/HOCBF/DirectCoefficient.lean) | 二阶直达系数、混合导数修正和独立余项条件（IHOCBF-022–030） | `IntegralExtension` 下的 `shortGain`、`originalDirect`、`mixedDirect`、`augmentedDirect`、`originalDirectValue`、`lieF_integralOutput`、`augmentedDirect_eq`、`augmentedDirect_eq_original_iff`、`augmentedDirect_eq_original_on_iff`、`recursiveDirect_eq`、`value_sub_originalDirectValue`、`exists_directIndependentOn_iff`、`exists_directIndependent_iff`、`value_eq_of_shortGain_const` |
| [`CLF.Basic`](../ILeanSafeAutonomyCBF/CLF/Basic.lean) | 控制 Lyapunov 函数与下降输入集 | `clfValue`、`clfInputs`、`IsCLFWith`、`IsCLF` |
| [`CLF.ExponentialStability`](../ILeanSafeAutonomyCBF/CLF/ExponentialStability.lean) | 定理 2.2 的轨迹估计、反馈版与时间信号版 | `IsCLFWith` 的 `value_le_exp`、`norm_le_exp`、`exponentiallyStable`、`exponentiallyStable_input` |
| [`CLF.Relaxed`](../ILeanSafeAutonomyCBF/CLF/Relaxed.lean) | 任意时间集上的松弛下降式、链式法则与函数值估计 | `IsCLFWith.relaxedAlong_zero`，`RelaxedAlong` 及其 `hasDerivWithinAt`、`value_le`、`value_le_exp`、`tendsto_value_zero` |
| [`CLF.Tracking`](../ILeanSafeAutonomyCBF/CLF/Tracking.lean) | 固定目标的区间误差界、最终有界性与收敛 | `RelaxedAlong` 下的 `error_le`、`error_le_exp`、`eventually_error_le`、`limsup_error_le`、`tendsto_target` |
| [`Constraints.Affine`](../ILeanSafeAutonomyCBF/Constraints/Affine.lean) | 单条仿射不等式与容许输入半空间 | `AffineConstraint`、`AffineConstraint.inputs` |
| [`Constraints.JointFeasibility`](../ILeanSafeAutonomyCBF/Constraints/JointFeasibility.lean) | 公共输入集、联合与逐条可行性 | `jointInputs`、`IsJointlyFeasible`、`IsIndividuallyFeasible`、`mem_jointInputs`、`isJointlyFeasible_iff`、`IsJointlyFeasible.individually`、`isJointlyFeasible_affine_iff` |
| [`Constraints.ScalarBounds`](../ILeanSafeAutonomyCBF/Constraints/ScalarBounds.lean) | 标量区间与一族上界的公共输入、单行可行集与精确上确界 | `isJointlyFeasible_Icc_upper_iff`、`inputs_sub_nonneg_Icc`、`iSup_sub_input_Icc` |
| [`Constraints.InputBox`](../ILeanSafeAutonomyCBF/Constraints/InputBox.lean) | 输入盒、闭集性及标量与欧氏空间实例 | `InputBox` 及其 `inputs`、`isClosed_inputs`、`scalar`、`mem_scalar`、`euclidean`、`mem_euclidean` |
| [`Constraints.InputGeometry`](../ILeanSafeAutonomyCBF/Constraints/InputGeometry.lean) | 仿射行与输入盒的几何性质 | `AffineConstraint.isClosed_inputs`、`AffineConstraint.convex_inputs`、`InputBox.convex_inputs`、`InputBox.isCompact_scalar`、`InputBox.isCompact_euclidean` |
| [`Constraints.Attainment`](../ILeanSafeAutonomyCBF/Constraints/Attainment.lean) | 紧输入集上 CBF 和 CLF 的实际输入与极值 | `IsCBFWith.exists_isMaxOn`、`IsCLFWith.exists_isMinOn` |
| [`Constraints.BarrierRows`](../ILeanSafeAutonomyCBF/Constraints/BarrierRows.lean) | CBF 硬约束和松弛 CLF 约束 | `cbfRow`、`relaxedCLFRow`、`barrierInputs`、`mem_cbfRow_iff`、`mem_relaxedCLFRow_iff`、`mem_barrierInputs_iff` |
| [`OptimalControl.Problem`](../ILeanSafeAutonomyCBF/OptimalControl/Problem.lean) | 式 (2.17)–(2.19) 的原始问题 | `OCP` 及其 `cost`、`CostIntegrable`、`Admissible`、`Feasible`、`IsFeasible`、`IsOptimal`、`Admissible.bounds`、`IsFeasible.initial_safe` |
| [`OptimalControl.CBF`](../ILeanSafeAutonomyCBF/OptimalControl/CBF.lean) | 式 (2.20) 的目标二次型、代价、可行性与自由松弛量消去 | `OCP.CBFData` 及其 `V`、`cost`、`CostIntegrable`、`Feasible`、`IsFeasible`、`IsOptimal`、`V_eq_zero_iff`、`contDiff_V`、`Feasible.mem_barrierInputs`、`exists_slack_iff` |
| [`OptimalControl.Feasibility`](../ILeanSafeAutonomyCBF/OptimalControl/Feasibility.lean) | 两种可行性的关系与附加假设 | `OCP.CBFData` 下的 `Feasible.toOCP`、`IsFeasible.toOCP`、`isFeasible_iff_exists_safe_path` |
| [`SampledData.PrefixIntegral`](../ILeanSafeAutonomyCBF/SampledData/PrefixIntegral.lean) | 有限前缀的可积性与积分加和 | `integrable_prefix_iff`、`integral_prefix_sum` |
| [`OptimalControl.Piecewise`](../ILeanSafeAutonomyCBF/OptimalControl/Piecewise.lean) | 有限分段执行、两套约束和安全传递 | `prefixStitch`、`prefixStitch_eq`、`prefixStitch_end`、`PiecewiseAdmissible`、`stitch_eq`、`solution_stitch`、`PiecewiseFeasible`、`CBFData.PiecewiseFeasible.toOCP` |
| [`OptimalControl.PiecewiseClassical`](../ILeanSafeAutonomyCBF/OptimalControl/PiecewiseClassical.lean) | 经典解判据与约束传递 | `union_Icc`、`MatchingVelocities`、`inputs_stitch`、`continuousOn`、`admissible_iff`、`rows` 及两个 `toClassical` |
| [`OptimalControl.PiecewiseCost`](../ILeanSafeAutonomyCBF/OptimalControl/PiecewiseCost.lean) | 两种目标的分段计算 | `costIntegrable_iff`、`cost_eq_sum`、`cbfCostIntegrable_iff`、`cbfCost_eq_sum` |
| [`OptimalControl.CostShift`](../ILeanSafeAutonomyCBF/OptimalControl/CostShift.lean) | 最小点、轨迹平移和逐时刻支配 | `isMinOn_iff_of_shift`、`integral_sub_le_iff`、`integral_sub_le_iff_of_eq`、`isMinOn_integral_sub_iff`、`isMinOn_integral_of_pointwise` |
| [`OptimalControl.SquaredEffort`](../ILeanSafeAutonomyCBF/OptimalControl/SquaredEffort.lean) | 连续实信号平方积分 | `sq_intervalIntegrable`、`integral_sq_nonneg`、`integral_sq_eq_zero_iff`、`integral_sq_pos_of_left` |
| [`OptimalControl.QuadraticBounds`](../ILeanSafeAutonomyCBF/OptimalControl/QuadraticBounds.lean) | 目标二次型的非负性与有限维统一二次界 | `OCP.CBFData` 下的 `V_nonneg`、`exists_quadratic_bounds` |
| [`Optimization.QuadraticCost`](../ILeanSafeAutonomyCBF/Optimization/QuadraticCost.lean) | 平方输入代价与松弛惩罚的连续性和凸性 | `continuous_quadraticCost`、`convexOn_quadraticCost`、`strictConvexOn_quadraticCost` |
| [`Optimization.QuadraticProgram`](../ILeanSafeAutonomyCBF/Optimization/QuadraticProgram.lean) | 自由松弛下的逐点问题及二次规划判据 | `IsQuadraticObjective`、`isQuadraticObjective_norm_sq`、`PointProblem` 及其 `cost`、`Feasible`、`feasibleSet`、`IsFeasible`、`IsOptimal`、`HasOptimum`、`HasUniqueOptimum`、`bestSlack`、`reducedCost`、`IsQuadraticProgram`、`exists_slack_iff`、`isFeasible_iff`、`reducedCost_le`、`cost_eq_reducedCost_iff`、`isOptimal_bestSlack_iff`、`IsOptimal.slack`、`hasOptimum_of_compact`、`HasOptimum.unique_of_strictConvexOn`、`quadratic_cost` |
| [`Optimization.ScalarInterval`](../ILeanSafeAutonomyCBF/Optimization/ScalarInterval.lean) | 标量参考值的区间投影与零松弛最优决策 | `PointProblem.isOptimal_project_Icc`、`PointProblem.isOptimal_iff_project_Icc` |
| [`SampledData.Schedule`](../ILeanSafeAutonomyCBF/SampledData/Schedule.lean) | 采样时刻、时间覆盖、零阶保持、分段执行 | `Schedule` 及其 `periodic`、`periodic_tendsto`、`Covers`、`index`、`index_eq`、`mem_active`、`covers_of_tendsto`、`covers_ray_iff`、`hold`、`hold_eq`、`hold_tick`、`stitch`，以及 `IsSampledFeedback`、`IsSampledFeedback.hold_eq`、`IsExecution`、`IsHeldExecution` |
| [`SampledData.StoppingMargin`](../ILeanSafeAutonomyCBF/SampledData/StoppingMargin.lean) | 由相对加速度界得到整段制动距离保证和初始闭合时的全轨迹判据 | `closing_speed_bound`、`gap_lower_of_accel_bound`、`stopping_safe_of_accel_bound`、`stopping_robust_iff` |
| [`SampledData.BrakingLoss`](../ILeanSafeAutonomyCBF/SampledData/BrakingLoss.lean) | 计算分段恒定制动下的位移损失，给出严格落后与零能量条件 | `BrakingLoss.Run.distance_sum`、`distance_lt_iff`、`energy_iff`、`distance_lower` |
| [`SampledData.TrackingError`](../ILeanSafeAutonomyCBF/SampledData/TrackingError.lean) | 从逐段变化约束累加逆平方误差，给出容差必要条件 | `inv_sq_step`、`error_of_inv_sq`、`Schedule.inv_sq_prefix`、`Schedule.error_prefix`、`Schedule.error_horizon`、`Schedule.tolerance_time` |
| [`SampledData.Coverage`](../ILeanSafeAutonomyCBF/SampledData/Coverage.lean) | 时间覆盖、唯一活动段及拼接值的确定性（SD-025–028） | `Schedule` 下的 `Covers.mem_active`、`covers_iff_unique_active`、`Covers.stitch_eqOn`、`covers_iff_stitch_eqOn` |
| [`SampledData.IntervalSafety`](../ILeanSafeAutonomyCBF/SampledData/IntervalSafety.lean) | 有限时域覆盖、端点衔接、解与安全性拼接 | `exists_heldExecution_of_step`、`Schedule.cover_prefix`、`safe_prefix`、`IsHeldExecution.solution_hold`，以及 `IsExecution` 下的 `stitch_eq`、`solution_stitch`、`continuousOn_prefix`、`continuousOn_of_tendsto`、`safe_of_step`、`safe_of_invariant`、`safe_iff_of_tendsto` |
| [`Synthesis.CBFQP`](../ILeanSafeAutonomyCBF/Synthesis/CBFQP.lean) | 式 (2.21) 的联合约束、可行性及最优性 | `OCP.CBFData` 下的 `pointwise`、`decisionRow`、`pointwise_feasible_iff`、`pointwise_isFeasible_iff`、`Feasible.pointwise_feasible`、`pointwise_mem_iff`、`pointwise_feasibleSet_eq`、`pointwise_convex`、`pointwise_isQP`、`pointwise_isFeasible_of_cbf`、`pointwise_hasOptimum`、`pointwise_hasUniqueOptimum` |
| [`Synthesis.FeedbackSafety`](../ILeanSafeAutonomyCBF/Synthesis/FeedbackSafety.lean) | 式 (2.21) 的反馈选择、单个安全集与任意交集的不变性 | `OCP.CBFData` 下的 `FeasibleFeedback`、`OptimalFeedback`、`OptimalFeedback.feasible`、`FeasibleFeedback.forwardInvariant`、`FeasibleFeedback.along`、`forwardInvariant_iInter_of_feasibleFeedback` |
| [`Synthesis.FeedbackTracking`](../ILeanSafeAutonomyCBF/Synthesis/FeedbackTracking.lean) | 式 (2.20) 的区间估计与式 (2.21) 的闭环安全和跟踪 | `OCP.CBFData` 下的 `Feasible.relaxedAlong`、`FeasibleFeedback.relaxedAlong`、`FeasibleFeedback.safe_and_limsup`、`FeasibleFeedback.safe_and_tendsto` |
| [`Synthesis.HeldCBF`](../ILeanSafeAutonomyCBF/Synthesis/HeldCBF.lean) | 保持期间的安全性与采样点裕度 | `IsHeldExecution.safe_of_cbf`、`IsHeldExecution.safe_of_margin` |
| [`Synthesis.HeldFeasibility`](../ILeanSafeAutonomyCBF/Synthesis/HeldFeasibility.lean) | 由逐段证明到实际零阶保持信号和拼接轨迹 | `IsHeldExecution.certifiedHoldOn`、`Schedule.hold_mem_of_certified`、`IsHeldExecution.along_of_aligned_holds` |
| [`Synthesis.HeldEndpoint`](../ILeanSafeAutonomyCBF/Synthesis/HeldEndpoint.lean) | 在切换前检查实际辅助行，恢复直至切换点的原行见证 | `IsHeldExecution.feasible_of_hold_Ico`、`high_feasible_of_hold_Ico` |
| [`Synthesis.HOCBFQP`](../ILeanSafeAutonomyCBF/Synthesis/HOCBFQP.lean) | 高阶主行、辅助行和联合决策（HQP-001–010） | `BarrierQP.problem`、`feasible_iff`、`isFeasible_iff`，`hocbfRow`、`mem_hocbfRow_iff`、`relaxedCLFRow_residual`、`hocbfQP`、`hocbfQP_feasible_iff`、`hocbfQP_isFeasible_iff`，`IntegralExtension.auxiliaryRow`、`mem_auxiliaryRow_iff`、`ihocbfQP`、`ihocbfQP_feasible_iff`、`ihocbfQP_isFeasible_iff`、`ihocbfQP_admissible` |
| [`Synthesis.HOCBFQPGeometry`](../ILeanSafeAutonomyCBF/Synthesis/HOCBFQPGeometry.lean) | 逐点问题的几何与最优解（HQP-011–022） | `BarrierQP` 下的 `decisionRow`、`feasibleSet_eq`、`convex`、`isQP`、`isQP_univ`、`isQP_box`、`isClosed_hard`、`hasOptimum_of_compact_hard`、`hasOptimum`、`convexOn_cost`、`strictConvexOn_cost`、`hasUniqueOptimum_of_compact_hard`、`hasUniqueOptimum` |
| [`Synthesis.HeldSafety`](../ILeanSafeAutonomyCBF/Synthesis/HeldSafety.lean) | 分段比较、逐行裕度及投影（HSD-001–011） | `HasHoldMargin` 及其 `of_lipschitz`、`nonneg`，`IsExecution.safe_of_time_step`，`PreservesHOCBF` 及其 `of_sign`、`of_chain`，`IsHeldExecution` 下的 `safe_of_hocbf`、`safe_of_hocbf_margin`、`solution_hold_project`、`safe_of_ihocbf`、`safe_of_ihocbf_margin`、`project_safe` |
| [`Synthesis.HeldProjection`](../ILeanSafeAutonomyCBF/Synthesis/HeldProjection.lean) | 覆盖时刻的执行投影及切换输入（HSD-012–014） | `IsHeldExecution` 下的 `solution_project_on`、`project_at_switch`、`project_safe_on` |

第 4.1 节的七个模块沿用上述命名空间约定。

| 模块 | 职责 | 声明 |
|---|---|---|
| [`Constraints.BoxSupport`](../ILeanSafeAutonomyCBF/Constraints/BoxSupport.lean) | 仿射行的松弛值、最大裕度与欧氏盒的显式顶点 | `AffineConstraint` 下的 `slack`、`margin`、`le_margin_iff`、`feasible_iff_margin_nonneg`、`minCorner`、`minCorner_mem`、`margin_euclidean`、`feasible_euclidean_iff` |
| [`Synthesis.HOCBFMargin`](../ILeanSafeAutonomyCBF/Synthesis/HOCBFMargin.lean) | 递推主行与单行几何的对应 | `hocbfRow_slack`、`hocbfInputs_nonempty_iff_margin`、`hocbfInputs_euclidean_iff` |
| [`Feasibility.Extrema`](../ILeanSafeAutonomyCBF/Feasibility/Extrema.lean) | 输入项与漂移项的实数极值界 | `penaltyLoads`、`penaltyDrifts`、`penaltyUmin`、`penaltyUmax`、`penaltyFmin`、`penaltyLoad_bounds`、`penaltyUmax_le_Fmin_iff` |
| [`Feasibility.Penalty`](../ILeanSafeAutonomyCBF/Feasibility/Penalty.lean) | 式 (4.1)、K 类与零权公式 | `penaltyGain`、`ClassKOn.penaltyGain_iff`、`autonomousPsi_penalty_succ`、`not_hasHOCBFChain_of_zero_penalty`、`hocbfPsi_zero_penalty`、`hocbfValue_zero_penalty`、`autonomousValue_zero_penalty` |
| [`Feasibility.Zero`](../ILeanSafeAutonomyCBF/Feasibility/Zero.lean) | 定理 4.1、推论 4.1 的非负权存在性与输入见证 | `PenaltyCompatibleOn`、`zero_penalty_input_iff`、`zero_penalty_of_extrema`、`zero_penalty_of_zero_input`、`exists_nonneg_penalty_of_extrema`、`exists_nonneg_penalty_of_zero_input` |
| [`Feasibility.Positive`](../ILeanSafeAutonomyCBF/Feasibility/Positive.lean) | 紧域与统一误差界下的正罚权 | `PenaltyContinuousAtZero`、`eventually_penalty_feasible`、`eventually_mem_penalty_region`、`exists_positive_penalty`、`penalty_feasible_of_error_bound` |
| [`Feasibility.SecondOrder`](../ILeanSafeAutonomyCBF/Feasibility/SecondOrder.lean) | 二阶线性增益的定量修正 | `mem_linear_penalty_region_iff`、`linear_penalty_values`、`compatible_linear_penalty_of_margin` |

第 4.2 节引言与第 4.2.1 节新增七个模块。

| 模块 | 职责 | 声明 |
|---|---|---|
| [`Constraints.ConflictFree`](../ILeanSafeAutonomyCBF/Constraints/ConflictFree.lean) | 定义 4.2、引理 4.1 的共同见证与单行放宽 | `IsConflictFreeOn`、`isConflictFreeOn_iff`、`boxSlab`、`minCorner_of_nonneg`、`boxSlab_of_nonneg`、`euclidean_subset_boxSlab`、`boxSlab_feasible_iff` |
| [`Constraints.SymmetricBox`](../ILeanSafeAutonomyCBF/Constraints/SymmetricBox.lean) | 对称内盒、投影与精确裕度 | `symmetricRadius`、`symmetricRadius_spec`、`euclidean_symmetric_subset`、`neg_mul_mem_symmetric`、`symmetric_projection_subset`、`margin_symmetric` |
| [`Feasibility.Barrier`](../ILeanSafeAutonomyCBF/Feasibility/Barrier.lean) | 极值输入、式 (4.12)、(4.14) 和定义 4.3 | `IsFeasibilityCorner`、`feasibilityBarrier`、`feasibilityResidual`、`IsCandidateOn`、`IsClassicalCandidateOn`、`IsCandidateOn.classical_of_differentiable`、`IsFeasibilityCorner.feasible_iff`、`cbfValue_feasibilityBarrier_nonneg`、`feasibilityResidual_direct_iff`、`feasibilityResidual_linear` |
| [`Feasibility.Invariant`](../ILeanSafeAutonomyCBF/Feasibility/Invariant.lean) | 实际 CBF 行的盒判据与定理 4.2 的沿解版本 | `safeInputs_nonempty_iff_slab`、`isFeasibilityCorner_of_nonpos`、`safeInputs_nonempty_on_of_feasibilityBarrier`、`feasible_on_of_residual`、`IsClassicalCandidateOn.along`、`IsClassicalCandidateOn.safe_on` |
| [`Feasibility.Recursive`](../ILeanSafeAutonomyCBF/Feasibility/Recursive.lean) | 定义 4.1、后继保持归纳与保持段证书 | `IsFeasibilityConstraintOn`、`isFeasibilityConstraintOn_of_preserved`、`IsFeasibilityConstraintOn.along`、`HasCertifiedHold`、`HasCertifiedHold.endpoint` |
| [`Feasibility.FiniteHorizon`](../ILeanSafeAutonomyCBF/Feasibility/FiniteHorizon.lean) | 定义 4.1 的有限时域解释、带时钟的等价形式和前缀归纳 | `SampledData.Schedule` 下的 `HasNextSolve`、`IsFeasibilityConstraintUntil` 及 [FEAS-115–119](Chapter4Coverage.md#finite-horizon) |
| [`Feasibility.CertifiedHold`](../ILeanSafeAutonomyCBF/Feasibility/CertifiedHold.lean) | 指定时长、输入及轨迹的证书与原端点关系 | `IsCertifiedHoldOn`、`.along`、`.endpoint`、`.of_same_initial`、`.shift`、`.forget`、`hasCertifiedHold_iff_exists`、`isCertifiedHoldOn_iff_aligned` |
| [`Feasibility.Candidate`](../ILeanSafeAutonomyCBF/Feasibility/Candidate.lean) | 共同输入、选定控制及定理 4.3 的固定极值输入版本 | `safeInputs_inter_of_parallel`、`CandidateConditions` 及其 `candidate`、`common_input`、`preserve`、`corner_solution` |
| [`Feasibility.CandidateDomain`](../ILeanSafeAutonomyCBF/Feasibility/CandidateDomain.lean) | 非空域、选择状态延拓、比较候选行及转移定理 4.3 条件 | `IsLocalCandidateOn`、`IsStateCandidateOn`、`SameCandidateRowAt`、`candidate_empty`、`isLocalCandidateOn_iff`、`CandidateConditions.stateCandidateOn`、`CandidateConditions.congr` 等，见 [FEAS-067–081](Chapter4Coverage.md#candidate-domain) |
| [`Feasibility.LowerBound`](../ILeanSafeAutonomyCBF/Feasibility/LowerBound.lean) | 逐点合法见证及跨变号点的沿解可行性 | `HasFeasibilityLowerBound`、`.of_input`、`.zero_iff`、`.compact_iff`、`.high_iff`、`.feasible`、`.along_of_differentiable`、`.along`、`.high_along`、`IsFeasibilityCorner.lowerBound_iff` |
| [`Synthesis.FeasibilityQP`](../ILeanSafeAutonomyCBF/Synthesis/FeasibilityQP.lean) | 式 (4.15)–(4.17)、增广问题、后继与共同控制 | `residualRow`、`mem_residualRow_iff`、`IsClassicalCandidateOn.mem_residualRow_iff`、`pointwiseWithRow`、`pointwiseWithRow_isFeasible_iff`、`FeasibleWithRow`、`IsOptimalWithRow`、`exists_slack_withRow_iff`、`isFeasibilityConstraintOn_of_holds`、`pointwiseWithRow_on_of_feasibilityBarrier`、`isFeasible_of_common_feedback`、`exists_slack_of_candidate`、`IsFeasibleWithRow`、`IsFeasibleWithRow.isFeasible`、`isFeasibleWithRow_iff_realized`、`isFeasibleWithRow_iff_of_redundant`、`isFeasibleWithRow_of_common_feedback` |

第 4.2.2 节一般理论新增四个模块。前两个使用 `ControlAffineSystem` 命名空间，后两个主要使用 `OCP.CBFData`。

| 模块 | 职责 | 代表性公开声明 |
|---|---|---|
| [`Feasibility.HighOrder`](../ILeanSafeAutonomyCBF/Feasibility/HighOrder.lean) | 式 (4.22)–(4.24)、末行化简、残差与相对阶判据 | `hocbfValue_eq_cbfValue_last`、`hocbfInputs_eq_safeInputs_last`、`HasHOCBFChain.lieG_last`、`highFeasibilityBarrier`、`highFeasibilityBarrier_eq_autonomousValue`、`IsFeasibilityCorner.high_iff`、`hocbfInputs_nonempty_iff_slab`、`highCorner_of_nonpos`、`highFeasibilityResidual`、`hocbfValue_add_highResidual`、`highResidual_independent_iff`、`highBarrier_degree_one_of_independent`、`highBarrier_degree_one_iff_linear` |
| [`Feasibility.HighOrderControl`](../ILeanSafeAutonomyCBF/Feasibility/HighOrderControl.lean) | 式 (4.25)–(4.26)、定理 4.4–4.5 的沿解结论与交集安全 | `hocbfInputs_nonempty_on_of_highBarrier`、`highBarrier_on_of_residual`、`highCandidate_of_parallel`、`CandidateConditions` 的 `high_common_input`、`high_preserve`、`high_corner_solution` 及 `HasHOCBFChain.region_and_output_on` |
| [`Feasibility.Endpoint`](../ILeanSafeAutonomyCBF/Feasibility/Endpoint.lean) | 一阶和高阶的终点见证、数值行与两次比较 | `IsFeasibilityCorner.high_endpoint_of_nonempty_Ico`、`highBarrier_of_values_Ico`、`preserve_of_values_Ico` |
| [`OptimalControl.HighOrder`](../ILeanSafeAutonomyCBF/OptimalControl/HighOrder.lean) | 式 (4.27) 的轨迹可行性、积分最优性、一阶特例与原问题安全 | `HighFeasible`、`HighOptimal`、`exists_highSlack_iff`、`highFeasible_one_iff`、`HighFeasible.safe` |
| [`Synthesis.HighOrderFeasibility`](../ILeanSafeAutonomyCBF/Synthesis/HighOrderFeasibility.lean) | 增广逐点问题、后继条件、共同反馈、固定极值控制与注 4.1 | `mem_highResidualRow_iff`、`jointlyFeasible_highRows_iff_of_common_corner`、`highPointwise`、`highPointwise_isFeasible_iff`、`highPointwise_isQP`、`HighFeasible.pointwise`、`highPointwise_on_of_highBarrier`、`highPointwise_successor_of_holds`、`exists_highFeasible_of_common_feedback`、`exists_highSlack_of_candidate` |
| [`Synthesis.DirectResidual`](../ILeanSafeAutonomyCBF/Synthesis/DirectResidual.lean) | 式 (4.27) 直接残差的精确判据、严格收缩与整段约束 | `highResidualInputs`、`highResidualInputs_ssubset_auxiliary_iff`、`highPointwise_residual_iff`、`highFeasible_residual_iff` |

[例 4.4](#acc-example44)新增一个模块，沿用 `ControlAffineSystem` 命名空间。[FEAS-054](TheoremIndex.md#feas-054) 至 [FEAS-058](TheoremIndex.md#feas-058) 分别登记下界保持、极值输入、共同可行判据、沿解保持和固定输入构造。

| 模块 | 数学内容 | 公开声明 |
|---|---|---|
| [`Feasibility.Comparison`](../ILeanSafeAutonomyCBF/Feasibility/Comparison.lean) | 高阶行的保守下界、归一化残差与共同控制 | `hocbfInputs_nonempty_on_of_lower_bound`、`HighFeasibilityComparison` 及其 `corner_mem`、`common_iff`、`preserve`、`corner_solution` |

[第 4.3 节](#acc-case)新增一个模块，使用 `PointProblem` 命名空间，编号为 [OPT-016](TheoremIndex.md#opt-016) 至 [OPT-020](TheoremIndex.md#opt-020)。

| 模块 | 数学内容 | 公开声明 |
|---|---|---|
| [`Optimization.RelaxedInterval`](../ILeanSafeAutonomyCBF/Optimization/RelaxedInterval.lean) | 可行集凸性、唯一解的必要条件、带松弛的区间 QP | `IsQuadraticProgram.convex`、`HasUniqueOptimum.weight_pos`、`isQuadraticProgram_relaxed_Icc`、`hasOptimum_iff_relaxed_Icc`、`hasUniqueOptimum_iff_relaxed_Icc` |

### 第 5.1 节的参数搜索与评分模块

| 模块 | 数学职责 | 主要声明 |
| --- | --- | --- |
| [Online](../ILeanSafeAutonomyCBF/Learning/Online.lean) | SP1、幂增益、共用输入、初值、采样与安全 | `Online.Solves`、`Online.Feasible`、`Online.Solves.safe_of_margin` |
| [Activation](../ILeanSafeAutonomyCBF/Learning/Activation.lean) | 首次激活、部分评分、真实与预测的可行图 | `Observation.Score`、`Offline.Verified`、`Offline.transfer_iff` |
| [GuidedStep](../ILeanSafeAutonomyCBF/Learning/GuidedStep.lean) | 参数流、精确或估计方向 LP、步长 | `MinimizesSlope`、`IsParameterFlow.accepted_antitone` |
| [ParameterSearch](../ILeanSafeAutonomyCBF/Learning/ParameterSearch.lean) | 估计器、FGO、GD 回退及有限轮验收 | `Search.Run`、`Search.Run.verified` |
| [Replay](../ILeanSafeAutonomyCBF/Learning/Replay.lean) | 观测方式、试验记录到搜索问题的转换及返回值保证 | `Online.offline`、`Online.run_solves`、`Online.run_safe` |
| [ScoreEvidence](../ILeanSafeAutonomyCBF/Learning/ScoreEvidence.lean) | 连接网格记录、逐点最优、合法前缀和离线验收，比较两个固定罚权 | `Online.ScoredHold`、`Online.sampled_verified_iff`、`Online.reweight` |

参数空间分类器的可靠性与给定物理执行的安全性需要不同证据。见[第 5.1 节覆盖表](Chapter5Coverage.md)及[独立下游的积分器验证](../integration/Downstream/IntegralDemo/ParameterSearch.lean#L75)。

### 第 5.2.1–5.2.3 节的三个模块

| 模块 | 职责 | 主要入口 |
| --- | --- | --- |
| [StateLabels](../ILeanSafeAutonomyCBF/Learning/StateLabels.lean) | 复用 `Online` 执行前缀和单个障碍的逐点问题，区分正负回放与成功路径存在性 | `Online.IsRegularObstacle`、`Online.QPLabel`、`Online.HasQPPath`、`FitsStates` |
| [Forward](../ILeanSafeAutonomyCBF/Feasibility/Forward.lean) | 定义 5.2、可行域覆盖与固定时长 OCP。单列模块以免第 4 章行约束定理依赖最优控制 | `IsFeasibilityForwardInvariant`、`OCP.feasibleStarts` |
| [CertifiedRegion](../ILeanSafeAutonomyCBF/Learning/CertifiedRegion.lean) | 学习分数、初值交集、自治展开及同一控制器下的可行性保持 | `StateClassifier.inputs`、`Regular.core_on`、`Regular.core_eq_of_exact`、`Regular.forwardInvariant_of_exact`、`Regular.ocp_restarts` |

[下游示例](../integration/Downstream/IntegralDemo/CertifiedRegion.lean)分别复用标量 OCP 与二阶系统。定理 5.1 的证明不导入 FGO 或优化搜索模块。

### 式 (5.22) 与第 5.2.4–5.2.5 节的四个模块

| 模块 | 职责 | 主要入口 |
| --- | --- | --- |
| [AugmentedQP](../ILeanSafeAutonomyCBF/Learning/AugmentedQP.lean) | 组合原硬行与学习行，核对目标、共同输入及保持段终点 | `Online.augmented`、`Online.augmented_isFeasible_iff`、`Online.augmented_next` |
| [FeedbackTraining](../ILeanSafeAutonomyCBF/Learning/FeedbackTraining.lean) | 仅依赖 Mathlib，隔离训练器、样本划分、实际调用计数和停止条件 | `Feedback.Batch`、`Feedback.Protocol.Round`、`Feedback.Protocol.Run` |
| [FeedbackReplay](../ILeanSafeAutonomyCBF/Learning/FeedbackReplay.lean) | 把式 (5.3) 和式 (5.22) 的实际求解前缀接到图 5.5 | `Online.feedbackLabel`、`Online.feedbackProtocol` |
| [Generalization](../ILeanSafeAutonomyCBF/Learning/Generalization.lean) | 复用原状态标签，区分分数延拓、真实单步判据与执行平移 | `Online.sound_one_of_cover`、`Online.Translation.fitsStates` |

[独立下游](../integration/Downstream/IntegralDemo/AugmentedQP.lean)通过总入口复用原积分器、参数搜索问题和学习函数。四个模块均不依赖具体训练器。

<a id="replay-choice"></a>

### 回放选择和判定存在性

[Learning.ReplayChoice](../ILeanSafeAutonomyCBF/Learning/ReplayChoice.lean) 直接公开导入 `Learning.Horizon`，沿用 `Online.Window` 的闭区间解、采样时钟和原始或增广点问题。`Follows` 在每个已完成的保持段上约束实际输入。规则只筛选最优解，不修改原目标或可行集。`ReplayLabel` 保留末次可行性判定及首次失败调用数。接口分别处理条件唯一性和非空性，见[调用方法](LibraryUsage.md#replay-choice)。

[回归](../Tests/ReplayChoice.lean)经总入口调用，[反例 102](../Tests/Counterexamples/ReplayAmbiguity.lean)直接用既有接口复现异号记录。[不可延拓和未取优](../Tests/ReplayMissing.lean)的实例独立于新判据。[下游](../integration/Downstream/IntegralDemo/ReplayChoice.lean)只依赖主库和自身积分器。

<a id="regular-depth"></a>

### 规则性、采样规则与判定可靠性

[Learning.RegularDepth](../ILeanSafeAutonomyCBF/Learning/RegularDepth.lean) 直接公开导入 `Learning.ReplayChoice`，通过后者继续导出 `Learning.Horizon` 和 `Learning.StateLabels`。旧模块的导入路径与声明保持可用。原有 `LabelDepth` 只决定如何采样。新定义 `OneStepReliable` 固定同一孤立障碍，比较两个深度上正回放的存在性。只有在推导实际负记录时才调用 `ReplayChoice` 的延拓与唯一性结果。

[充要条件](TheoremIndex.md#learn-135)不依赖任何具体动力学算例。[反例 103](../Tests/Counterexamples/RegularDepth.lean)和[边界回归](../Tests/RegularDepth.lean)在测试层复用反例 89。独立包 [IntegralDemo.RegularDepth](../integration/Downstream/IntegralDemo/RegularDepth.lean) 只使用总入口及自身的积分器和回放证据。

<a id="stopping-rate"></a>

### 反馈停止的分母与模型状态

[Learning.StoppingRate](../ILeanSafeAutonomyCBF/Learning/StoppingRate.lean) 直接公开导入 `Learning.FeedbackReplay`。主库总入口直接导出该模块。原有 `FeedbackTraining` 的批次、严格停止、训练更新以及 `FeedbackReplay` 的标签和求解器接口均未改动。

- `Batch.AtDepth` 只记录深度和逐行调用数条件。来自任意障碍索引类型的 `Online.feedbackLabel` 可通过[公开桥接定理](TheoremIndex.md#learn-139)给出这些条件，亦可单独证明计数条件。
- `Batch.report` 计算两种比率和六项计数或参数。由 `Protocol.Recorded` 检查退样含义和完整性。`Protocol.Run` 的附加定理单独检查首停时模型是否已经存在。
- [计数回归](../Tests/StoppingRate.lean)覆盖严格阈值和一次更新。双盘[平移与回放](../Tests/Counterexamples/RobotStopping.lean)和[批次及首停](../Tests/Counterexamples/StoppingRate.lean)分开验证。独立下游 [IntegralDemo.StoppingRate](../integration/Downstream/IntegralDemo/StoppingRate.lean) 从自身积分器构造记录，不导入主项目的测试或示例。

<a id="augmented-hold"></a>

### 增广最优保持与有限步递归可行性

[Learning.AugmentedHold](../ILeanSafeAutonomyCBF/Learning/AugmentedHold.lean) 直接公开导入 `Learning.ReplayChoice`，同时由主库总入口导出。整个模块使用 `Online.Window θ (some C)`，因此所选输入始终对应增广问题。原始问题、训练标签和代价保持不变。

- `HoldMargins` 对实际常输入下的物理行和学习行分别使用 `SampledData.HasHoldMargin`。学习行维持分类核心，物理行维持物理高阶条件。[单步定理](TheoremIndex.md#learn-158)复用 `augmented_next`。
- `CoreWitness` 给出核心上的共同输入。`SafeAdvance` 只描述从每个指定域内的核心状态、对每个最优选择执行一个闭段的局部条件。两个条件分开，避免用“所有最优解均满足”代替最优解存在。
- 已有实际窗口时可直接[逐段验算](TheoremIndex.md#learn-159)。构造执行时用常输入解唯一性把局部证据转到任意实际前缀，再调用 P1-01 的 `CanAdvance.exists_label` 拼接。返回的 `AugmentedSafety` 分别提供物理安全、核心隶属、采样可行及最优值可达。
- [反例 105](../Tests/Counterexamples/AugmentedHold.lean)与[两段运动正例](../Tests/AugmentedHold.lean)共用积分器和增益。独立下游 [IntegralDemo.AugmentedHold](../integration/Downstream/IntegralDemo/AugmentedHold.lean) 用自身模型验证 60 段和终点，不导入仓库测试。

<a id="score-derivative"></a>

### 首次激活评分与搜索斜率

[Learning.ScoreDerivative](../ILeanSafeAutonomyCBF/Learning/ScoreDerivative.lean) 公开导入 `Learning.Replay`。`Offline.RealizesNear` 使目标函数在参数邻域内逐点满足已有的 `Observation.Score`。局部实现不改变取优规则，不把无评分赋作零，也不替代 `Offline.success`。`Offline.first_grid` 利用有限网格前缀验证首次等号索引的局部稳定性，评分导数沿用 Mathlib 的 Fréchet 导数与已有参数流。

[Learning.TransverseEvent](../ILeanSafeAutonomyCBF/Learning/TransverseEvent.lean) 只依赖项目内的 `Learning.Activation`，使用 Mathlib 的积空间隐函数定理。对单个实参数，`Observation.EarlierFree` 控制更早的零点，`Observation.Transverse` 控制窗口内部的局部根。`score_branch` 给出的邻域评分证据可直接用作 `Offline.RealizesNear`。

两个模块分别由总入口直接导出。测试复用[反例 82 的原轨迹](../Tests/Counterexamples/ParameterSearch.lean#L153)，把[实际取优和观测](../Tests/Counterexamples/ActivationScore.lean)、[差商与参数流](../Tests/ActivationScore.lean)和[实际横截事件](../Tests/TransverseEvent.lean)分开验证。[独立下游](../integration/Downstream/IntegralDemo/ActivationScore.lean)只用自身试验构造评分及代理失配证据。

<a id="search-priority"></a>

### 算法 1 的回放诊断与严格运行

| 模块 | 项目内直接依赖 | 公开职责 |
| --- | --- | --- |
| [Learning.ReplayDiagnosis](../ILeanSafeAutonomyCBF/Learning/ReplayDiagnosis.lean) | `Learning.Replay` | 对固定试验及已执行段数给出唯一诊断。`Online.retry_iff` 解释候选能否回退，`Online.secant_iff_scored` 追溯扰动点评分。 |
| [Learning.SearchPriority](../ILeanSafeAutonomyCBF/Learning/SearchPriority.lean) | `Learning.ParameterSearch` | `Search.StrictRun` 逐轮核验测量和分支顺序。`Search.AlgorithmOne` 另收录训练与测试的平衡标签和已验起点。 |

两模块由总入口独立导出。严格搜索使用 `Offline` 抽象，可以只导入 `SearchPriority`。取 `Online.offline` 实例时，诊断定理能分解同一份域、成功和评分条件。[严格运行投影](TheoremIndex.md#learn-193)复用原有回放、安全和最优值结论，保留原有 `Run` 的多解语义。

[九种回放](../Tests/ReplayDiagnosis.lean)、[停止与跳过](../Tests/SearchPriority.lean)、[两次盒回退](../Tests/SearchRetry.lean)与[反例 107](../Tests/Counterexamples/SearchPriority.lean)分别检查诊断、优先级、候选复验和旧接口边界。[下游积分器](../integration/Downstream/IntegralDemo/SearchPriority.lean)独立构造每轮真实测量。

<a id="power-regularity"></a>

### 幂增益、实际递推层与沿解求导

| 模块 | 项目内直接依赖 | 分工 |
| --- | --- | --- |
| [Learning.PowerSmooth](../ILeanSafeAutonomyCBF/Learning/PowerSmooth.lean) | `Learning.Online` | 对式 (5.4) 已有带符号幂证明零点一阶阈值、非零点光滑性和有限阶充分条件。 |
| [Learning.PowerChain](../ILeanSafeAutonomyCBF/Learning/PowerChain.lean) | `Learning.PowerSmooth` | 先对一般增益证明递推层的逐阶光滑性，再将 `Online.PowerCondition` 和独立的低阶输入条件接入原 `Online.Regular`。 |
| [Learning.RowDerivative](../ILeanSafeAutonomyCBF/Learning/RowDerivative.lean) | `Learning.CertifiedRegion` | 证明实际解上的递推末行解释，导出保持段和式 (5.21) 的判据。保留正阶与可微性假设。 |

三个模块由总入口导出。`Online.Valid` 继续表示参数筛选，`Online.Regular` 与 `StateClassifier.Regular` 分别要求实际回放和分类器所需的正则性。原有 HOCBF 与 SP1 模块均无须反向依赖这些构造定理。

[实标量差商](../Tests/FractionalPower.lean)供[三阶反例](../Tests/Counterexamples/PowerRegularity.lean)使用。[正例](../Tests/PowerChain.lean)只改变同一实验的第一层指数。[零阶检查](../Tests/RowDerivative.lean)与[机器人实例](../Tests/RobotPower.lean)区分代数测试、整段求解和入域判据。[独立下游](../integration/Downstream/IntegralDemo/PowerRegularity.lean)使用下游自己的两个积分器模型。

<a id="global-restarts"></a>

### 第 5.2.3 节的全局解与逐时重启

| 层次 | 责任与复用边界 |
| --- | --- |
| [Dynamics.Continuation](../ILeanSafeAutonomyCBF/Dynamics/Continuation.lean#L99) | 引入只约束起点的 `IsForwardCompleteOn`。统一步长拼接在指定域内传递逐时谓词。原全空间版本以全集和恒真谓词实例化，保留原类型。 |
| [Feasibility.Existence](../ILeanSafeAutonomyCBF/Feasibility/Existence.lean) | 组合 `Dynamics.Continuation` 和 `Feasibility.Forward`。在已有可行性保持的前提下，给出域内有解与可执行重启的等价式，不依赖学习模型。 |
| [Learning.CertifiedRegion](../ILeanSafeAutonomyCBF/Learning/CertifiedRegion.lean#L182) | 从原定理中提取核心集等式。LEARN-067 的假设和结论未变。 |
| [Learning.GlobalRestarts](../ILeanSafeAutonomyCBF/Learning/GlobalRestarts.lean) | 由总入口导出。组合上述两条分支。可从域内有解和全称学习行出发，也可由闭段证据直接构造一条全局解。 |

[域内严格弱化测试](../Tests/DomainExistence.lean)、[反例及反馈修正](../Tests/Counterexamples/FeasibilityEscape.lean)保留在测试层。独立下游只导入主库入口和 Mathlib，在[二阶模型](../integration/Downstream/IntegralDemo/PositivePlant.lean)上[直接调用](../integration/Downstream/IntegralDemo/SecondOrderRestarts.lean#L59)一般版本。

<a id="continuous-labels"></a>

### 第 5.2.3 节的连续精确分类

[式 (5.20)–(5.21) 的实现条件](Chapter5Coverage.md#continuous-labels)分两条路径。二者均由总入口公开导出。

| 主库模块 | 直接依赖与用途 |
|---|---|
| [Learning.ContinuousLabels](../ILeanSafeAutonomyCBF/Learning/ContinuousLabels.lean) | 只依赖项目内的 `Learning.StateLabels`。在特征空间用负距离构造分数，给出连续与 1-Lipschitz 两种实现的共同条件。恒等特征时可在任意比较域上使用相对闭性判据。 |
| [Learning.ClosedRegion](../ILeanSafeAutonomyCBF/Learning/ClosedRegion.lean) | 只依赖项目内的 `Learning.CertifiedRegion`。从已有正则性证书提取各分数可微性，再由闭集求交得到任意指标族的接受域闭性。 |

距离构造不需要动力系统，正则性推论也不需要选定距离分数。[边界测试](../Tests/ContinuousLabels.lean)覆盖空集和单点。[物理模型](../Tests/Counterexamples/HalfOpenOCP.lean)由[反例 110](../Tests/Counterexamples/ContinuousClassifier.lean)和[保守内域测试](../Tests/ConservativeScore.lean)共享。独立下游在[二阶重启模型上比较特征](../integration/Downstream/IntegralDemo/ContinuousLabels.lean)，不导入仓库的测试模块。

<a id="joint-restarts"></a>

### 多行物理计划与固定时域重启

[式 (5.1)](Chapter5Coverage.md#joint-restarts)把状态要求扩展到一族约束。总入口公开导入 `Feasibility.RowBridge`。原有 `OCP`、`Feasible` 和 `feasibleStarts` 保留原义。

| 模块 | 功能与边界 |
|---|---|
| [Feasibility.Family](../ILeanSafeAutonomyCBF/Feasibility/Family.lean) | 直接使用系统的输入域和经典闭段解。任意指标族都能表达，允许时变输入。沿原计划取后缀保留剩余时长。定义 5.2 的新计划使用原时长。 |
| [OptimalControl.Conjunction](../ILeanSafeAutonomyCBF/OptimalControl/Conjunction.lean) | 仅依赖 Mathlib。有限族连续可微输出可以编码为单个连续可微输出。可行点处导数为零，不能据此转移相对阶。 |
| [Feasibility.RowBridge](../ILeanSafeAutonomyCBF/Feasibility/RowBridge.lean) | 通过 `OCP.withRows` 替换状态输出，保留系统、输入盒、时域和代价数据。双向转换保留同一对见证。分段执行使用现有速度匹配判据。 |

[边界测试](../Tests/RowBridge.lean)覆盖空族、单行与切换点。[反例 111](../Tests/Counterexamples/JointHorizon.lean)复用反例 91 的原系统和 QP。[双圆盘测试](../Tests/RobotRows.lean)将既有物理定义接入上述接口，同时保留原有 HOCBF 行。[独立下游](../integration/Downstream/IntegralDemo/RowRestarts.lean)在二阶系统上复用 P2-04 的解与重启、P2-05 的闭性判据以及本次共同计划。

<a id="feedback-rounds"></a>

#### 图 5.5 · 训练记录与部署保证

两个模块均由总入口直接导出。接口把批次记录和连续域上的数学证据分开，便于单独复用。

| 模块 | 直接依赖与结论 |
| --- | --- |
| [Learning.FeedbackGuarantee](../ILeanSafeAutonomyCBF/Learning/FeedbackGuarantee.lean) | 依赖 `Learning.StoppingRate`。协议层提取首次停止前的更新。在线问题层加入真实深度一标签，由保留数、正阈值及目标命中推出样本保证。 |
| [Learning.AugmentedMargin](../ILeanSafeAutonomyCBF/Learning/AugmentedMargin.lean) | 依赖 `Learning.AugmentedQP` 和 `Learning.Generalization`。先消去自由 CLF 松弛。有限覆盖逐行复用 Lipschitz 估计，闭包路线使用紧输入上的闭投影。两条路线都固定模型和时刻。 |

[标量系统](../Tests/FeedbackPlant.lean)在测试层复用反例 89。[两轮记录](../Tests/FeedbackRounds.lean)向[反例 112](../Tests/Counterexamples/FeedbackGeneralization.lean)与[覆盖正例](../Tests/AugmentedMargin.lean)提供相同的批次。独立项目[重新构造训练过程](../integration/Downstream/IntegralDemo/FeedbackRounds.lean)，仅从总入口获取主库声明。参见[逐式核查](Chapter5Coverage.md#feedback-rounds)。

<a id="translated-replay"></a>

#### 第 5.2.5 节 · 平移模型、决策和回放

[物理平移接口](../ILeanSafeAutonomyCBF/Learning/Generalization.lean#L104)保持原样。总入口只增加 `Learning.TranslatedReplay` 的直接公开导入，经其传递导出点问题层。新的模块不依赖具体学习器或反例。

| 模块 | 职责和依赖 |
| --- | --- |
| [Learning.FeedbackTranslation](../ILeanSafeAutonomyCBF/Learning/FeedbackTranslation.lean) | 依赖 `Learning.FeedbackReplay` 与 `Learning.Generalization`。`SameAcceptance` 比较分类器接受域，`RowsAgreeAt` 比较原可行决策上的共同学习输入。`FeedbackTranslation` 扩展 `Translation`，保留逐决策可行性并推出全部最优解对应。 |
| [Learning.TranslatedReplay](../ILeanSafeAutonomyCBF/Learning/TranslatedReplay.lean) | 依赖 `Learning.FeedbackTranslation` 与 `Learning.ReplayChoice`。直接复用 `Trial.translate`、`Window`、`Follows`、`ReplayLabel` 及 `Recorded`。选解与初筛条件分别在需要时加入，不预设拟合器。 |

[比较测试](../Tests/TranslationChecks.lean)复用反例 92、102 及 P2-07 的标量系统。[反例 113](../Tests/Counterexamples/TranslatedScore.lean)从[平移后的物理模型](../Tests/ShiftedPlant.lean)计算学习行，[独立核验](../Tests/TranslationBoundary.lean)再将证据接入通用判据。[正例](../Tests/TranslatedReplay.lean)检验实际最优闭段和首次失败。独立下游通过总入口[平移并重新拟合](../integration/Downstream/IntegralDemo/TranslatedReplay.lean#L220)。详见[假设与证明](Chapter5Coverage.md#translated-replay)。

<a id="opposed-rows"></a>

### 两条相反转向约束的共同输入

[`Constraints.OpposedRows`](../ILeanSafeAutonomyCBF/Constraints/OpposedRows.lean) 直接依赖 `Constraints.JointFeasibility`。以 `ℝ × ℝ` 表示有界转向与加速度，两个布尔索引对应两条硬行。模块不依赖机器人、分类器或 QP 目标。[CON-034–043](TheoremIndex.md#con-034) 计算单行和联合极值，给出可行性、冲突区间以及改变约束或输入界后的精确判据。

- [RobotDiskPair](../Examples/RobotDiskPair.lean) 从圆盘距离和高阶导数得到同一组参数。其上分出[点态 QP](../Examples/RobotDiskPairQP.lean)与[六秒物理轨迹](../Examples/RobotDiskPairBrake.lean)两条证明。前者把模型输入对应到实数对，后者直接验证微分方程。
- [反例 114](../Tests/Counterexamples/RobotDiskPair.lean#L79) 汇合两条证明，并调用既有四行计划和反馈标签接口。[增益测试](../Tests/RobotDiskPairGain.lean#L59)保留原输入集，检验新的第二层增益。
- [独立下游](../integration/Downstream/IntegralDemo/OpposedRows.lean#L43) 从总入口复用共同输入判据，在另一套一阶系统上计算真实 CBF 行和带松弛的 QP。参见[调用示例](LibraryUsage.md#opposed-rows)和[模型推导](Chapter5Coverage.md#opposed-rows)。

<a id="braking-loss"></a>

### 定量比较学习约束下的完整回放

[`SampledData.BrakingLoss`](../ILeanSafeAutonomyCBF/SampledData/BrakingLoss.lean) 仅依赖 Mathlib。[SD-045–052](TheoremIndex.md#sd-045)以等步长、逐段恒定的非负制动量为输入，比较任意有限前缀的速度、位移及加速度平方加权和。该层不依赖学习模型。以下三个部分分别验证动力学、逐点优化与数值计算。

- [RobotCapSteps](../Examples/RobotCapSteps.lean) 由两段保持之间的精确更新定义采样序列。[RobotCapInvariant](../Examples/RobotCapInvariant.lean) 把非负制动量与位置速度递推送入 `BrakingLoss.Run`。[RobotCapBounds](../Examples/RobotCapBounds.lean) 独立验证第 60 步的整数证书。
- [RobotCapQP](../Examples/RobotCapQP.lean) 证明严格代价差及决策唯一性。[RobotCapStitch](../Examples/RobotCapStitch.lean) 使用 `IsExecution.solution_stitch` 和常输入解唯一性拼接各段。[RobotCapWindow](../Examples/RobotCapWindow.lean) 合并最优性与递推，建立完整窗口、任意回放的轨迹一致性和闭段安全。
- [反例 115](../Tests/Counterexamples/RobotCap.lean#L58) 汇合原始巡航、两点分类和增广回放，量化行程损失。[独立下游](../integration/Downstream/IntegralDemo/BrakingLoss.lean#L138) 使用不同采样周期，交换两次制动时机。[证明与范围](Chapter5Coverage.md#braking-loss) · [调用示例](LibraryUsage.md#braking-loss)

<a id="experiment-evidence"></a>

### P3-03　实验记录的复核入口

| 模块 | 依赖与职责 |
| --- | --- |
| [`Tests.Counterexamples.TrainingTable`](../Tests/Counterexamples/TrainingTable.lean) | 表 5.1 的八列数据、反例 117 及读数误差检验。 |
| [`Tests.ExperimentTiming`](../Tests/ExperimentTiming.lean) | 保留表 5.2 的严格时间上界，给出一次性开销与多次运行合计时间的比较条件。 |
| [`Tests.ExperimentCounts`](../Tests/ExperimentCounts.lean) | 复用 `Tests.RobotDiskTable` 的表 5.3 读数和 `Learning.StoppingRate` 的一般调用界，推导失败数区间并构造计数见证。 |

这些模块由 `Checks` 构建，不经主库总入口导出。通用计数接口仍为 [LEARN-140](TheoremIndex.md#learn-140)，按固定读数推导的结论不占用公开编号。见[验证命令](LibraryUsage.md#experiment-evidence)与[条件界](Chapter5Coverage.md#failure-counts)。

<a id="score-evidence"></a>

### P3-02　从采样评分到可核验的执行

[`Learning.ScoreEvidence`](../ILeanSafeAutonomyCBF/Learning/ScoreEvidence.lean) 只直接导入 `Learning.ReplayDiagnosis`。因此 `Replay` 中的原始评分仍能用于诊断任意记录，无需预设求解已经成功。新增的 `ScoredHold` 记录单个取等下标的最优决策、指定行在更早各拍严格为正的残差、障碍值及实际保持段。按需要从合法前缀、完整回放或通过离线验证的记录提取它。`reweight` 使用结构更新构造另一个固定罚权实例，保留 `Online` 字段及其原有接口。

[两步正例与罚权对照](../Tests/ScoreEvidence.lean) · [反例 116](../Tests/Counterexamples/SampledScore.lean#L180) · [下游调用](../integration/Downstream/IntegralDemo/ScoreEvidence.lean#L21) · [九条结论及边界](Chapter5Coverage.md#score-evidence)

<a id="composite"></a>

### 第 5.2.6 节的完整保持段与双圆盘案例

[Learning.Horizon](../ILeanSafeAutonomyCBF/Learning/Horizon.lean)沿用同一个在线问题和时钟。以下接口位于 `SafeAutonomyCBF.Learning.Online`，均可从[独立下游](LibraryUsage.md#composite)调用。

| 核查目标 | 接口与证明条件 |
| --- | --- |
| 复合障碍的可行性是否依赖初态 | `IrregularOn` 在物理可行初态域内保留全部约束行。`irregularOn_of_prefix` 比较两个起点，其中一个通过整个时窗，另一个在较短前缀内失败。孤立一行时，`isolated_irregularOn_iff` 给出与定义 5.1 的关系 |
| 学习约束能否保留原执行 | `Window` 记录每次最优决策及相应闭段解，含末段。`Window.retained_iff` 逐次检查原控制是否同时满足学习行。`Window.label` 将正长度执行转换为正标签 |
| 所有最优执行是否停在同一状态 | `Stationary` 要求平衡、逐次最优及所有最优决策的物理输入相同。`Stationary.fixed` 逐段调用恒定输入解的唯一性。`Stationary.augment` 要求学习行保留该输入 |
| 能否在规定步数内到达 | `Window.hits_of_progress` 检查目标外每步的下降量、初始值与步数的严格不等式及末端非负性 |

[模型](../Examples/RobotDisks.lean)使用四维状态、两维输入和单位线性增益。[几何](../Examples/RobotDiskGeometry.lean)区分半径 6 的实体圆盘和半径 7 的避障域。[约束行](../Examples/RobotDiskRows.lean)在圆心之外计算两个输入系数，并定位静止且朝向与圆相切时的退化。[物理制动轨迹](../Examples/RobotDiskOCP.lean)和[分段绕行](../Examples/RobotDiskDetour.lean)分别验证初态可行与目标可达。[静止最优解](../Examples/RobotDiskStop.lean)和[学习行](../Examples/RobotDiskLearning.lean)用于比较同一目标函数下的输入选择。具体参数和反例均留在案例与测试层。

### 七个阶段与验收信号

| 阶段 | 研究内容 | 最小可验收成果 |
|---|---|---|
| 1 模块拆分与基础完善 | 分离数学基础、解、正则边界、交集、CBF 与 CLF | 保留原有声明和两个反例，验证任意交、两个独立示例及两个新增反例。统一测试并审查公理依赖 |
| 2 补齐第 2.5 节（已完成，5/5） | 共同输入、有限时域与逐点问题、松弛估计、跟踪与分段执行 | 完成联合可行性、式 (2.17)–(2.21)、连续反馈安全、常目标跟踪与采样执行。证明区间安全拼接及单积分器的精确周期界，验证两秒保持反例 |
| 3 第 3 章（已完成，7/7） | 相对阶、标量递推、HOBF、HOCBF、增广、逐点优化与保持执行 | 已实现定义 3.1–3.5 和定理 3.1–3.3 的条件版。验证时间混合项、ACC 两类增益、独轮车三阶展开与辅助界。完成高阶 QP 和采样间安全的充分条件，检验机器人相对阶退化与代价选择。用区间投影对照连续与采样执行 |
| 4 第 4–5 章（已完成，第 4 章 3/3，第 5 章 4/4） | 罚权、联合可行性、可行域不变性、后继保持、学习区域 | [第 4.1 节](#penalty)覆盖单行判据与罚权存在性。[第 4.2 节引言与第 4.2.1 节](#first-order)覆盖输入冲突、一阶行保持、共同控制与后继条件。第三项已完成[第 4.2.2 节一般理论](#high-order)、[例 4.4](#acc-example44)及[第 4.3 节](#acc-case)。初审各项的验收状态见[第 4 章整改清单](Chapter4Remediation.md)。[第 5.1 节](Chapter5Coverage.md)已核验搜索返回点与实际可行性的关系。[第 5.2.1–5.2.3 节](Chapter5Coverage.md#theorem51)验证定理 5.1 条件版及反例。[式 (5.22)](Chapter5Coverage.md#augmented)至第 5.2.5 节另查共同输入、重放与迁移。[第 5.2.6 节](Chapter5Coverage.md#composite)检验双圆盘的 60 步标签、保持段、目标触达和约束保守性。 |
| 5 第 6–7 章 | 参数与松弛自适应、误差界和事件触发 | 第 6 章验证辅助变量非负与联合输入。第 7 章已验证[一阶](#robust-hold)与[高阶](#high-hold)单保持段安全，并在[单智能体多段接口](#multi-hold)上检验时间覆盖与重置条件 |
| 6 第 8 章 | 分层规划、跟踪与越界恢复 | 给定参考轨迹，证明适用的硬约束结论及含松弛项的跟踪估计。单列恢复时间界。其研究可在阶段 3 后提前开展 |
| 7 第 9–10 章 | 组合应用和独立的规则、几何引理 | 先做跟车约束切换与圆盘相切边界，再扩展到真实场景。清楚标记证明、条件性命题及仿真观察 |

<a id="validation"></a>

### 每次迁移的验证

[发布预检](Release.md)在主库依赖图之外。工具链变更走常规 CI，独立的 `release-check-tests` 任务使用只读权限演练发布条件。维护者从默认分支手动运行预检，核对通过 CI 的完整提交号。此工作流不创建标签或 Release。

- [复合障碍测试](../Tests/RobotComposite.lean)与[反例 97](../Tests/Counterexamples/RobotHorizon.lean)比较两个物理可行起点。首步都可行，从靠近障碍的起点出发，第二次求解时近侧圆盘约束的最大残差为 $-19/400$。[窗口边界](../Tests/Counterexamples/RobotDeadline.lean)在相同参数下给出恰好 60 次成功的初态。[反例 98](Assumptions.md#tangent-98)检查相对阶退化。[图表与投影测试](../Tests/RobotDiskTable.lean)比较图 5.6 和表 5.3，并用[反例 99](Assumptions.md#projection-99) 检查位置相同、速度不同的首步标签。
- [反例 100](../Tests/Counterexamples/RobotStationary.lean)给出一条安全绕行路线，同一初态的最优 QP 执行却始终静止。[反例 101](../Tests/Counterexamples/RobotLearning.lean)说明即使[拟合两个起点的标签](Assumptions.md#conservative-101)，加入学习行仍可能使原来可行的 QP 无解。
- [单积分器](../Examples/SingleIntegrator.lean)提供模型与证书，[组合示例](../Examples/SafeAndConvergent.lean)证明同一条解的安全性与收敛性。[第 2 章测试](../Tests/Chapter2.lean)调用两个示例，保留 `path_only_counterexample` 和 `inf_only_counterexample`，并用[定义 2.1 的边界测试](Assumptions.md#class-k-zero)核对一般集合上的零点条件。
- [PublicAPI.lean](../Tests/PublicAPI.lean) 仅导入总入口，检验公开接口，包含定理 2.2 时间输入版对任意初始时刻和每条解的量词，以及定理 3.1 的[局部充分条件](../Tests/PublicAPI.lean#L86)与[一阶特例](../Tests/PublicAPI.lean#L96)。
- [全导数测试](../Tests/TotalDerivative.lean)取 $b(t,x)=tx$、$\dot x=1$，验证全导数为 $x+t$，并检验闭区间两端。[双积分器](../Examples/DoubleIntegrator.lean)证明速度一阶、位置二阶。[相对阶测试](../Tests/RelativeDegree.lean)检验单积分器、区域限制、阶数唯一性及输入依赖，并沿 $x(t)=(t^2,2t)$ 在半轴上验证位置的两阶导数。
- [反例三十一、三十二](../Tests/Counterexamples/RelativeDegree.lean)分别检验有限阶的存在性和沿解公式的区域条件。对 $\dot x=1+xu$、$b=x$，在零点所有输入项都消失。对 $\dot x=1+u$、$b=x^2$，单点集 $\{0\}$ 上有二阶证书，但取 $u=1$、$x(t)=2t$ 时，原点处的实际二阶导数为 $8$，直接代入末级仿射式只得 $4$。
- [反例三十三](../Tests/Counterexamples/RestrictedInputs.lean)将单积分器的允许输入集缩为 $\{0\}$。状态输出仍为一阶，但找不到两个使输出导数不同的允许输入。
- [时变集合测试](../Tests/TimeVarying.lean)检验固定集合特例、交集和移动下界。[二阶 HOBF 测试](../Tests/HOBF.lean)采用 $b(t,x)=x-t$。在移动半轴 $[t,\infty)$ 的例子中，$\psi_1=\psi_2=0$ 且交集保持，严格条件并非必要。移动区间 $[t,t+1]$ 的例子只在上边界检查严格性，允许下边界处 $\psi_2=0$。
- [反例三十四](../Tests/Counterexamples/HOBF.lean)采用 $\dot x=1$、$b(x)=e^{-x}(1-\max(x,0)^3)$ 和两个恒等增益。交集为 $(-\infty,0]$。解 $x(t)=t-1$ 在 $t=1$ 满足 $\psi_1=\psi_2=0$，随后 $\psi_1$ 立即变负。尽管初态为交集内点，仍不满足向右局部保持。
- [标量递推与反例三十五、三十六](../Tests/HOBFChain.lean)核对缺少中间层初值、负值延拓不保号两种失效方式。后者的增益在非负半轴上等于恒等函数，负值延拓在零点不具双侧可微性。
- [时变相对阶测试](../Tests/TimeVaryingRelativeDegree.lean)对移动参考位移 $q-t$ 证明输出导数依次为 $v-1$ 与 $u$。[展开测试](../Tests/HOCBFExpansion.lean)验证一阶一致性、二阶混合项的单点差值和任意时刻的自治特例。[二阶正例](../Tests/HOCBFDoubleIntegrator.lean)用正线性增益验证双积分器的输入集、反馈及交集不变性。[增益次序测试](../Tests/LinearGainOrder.lean)复用该例，分开检验末行相等与初值域相同。[总入口测试](../Tests/HOCBF.lean)检验输入行、紧集上的实际选择、一阶证书与沿解时间输入。[反例三十七](../Tests/Counterexamples/HOCBF.lean)在有界输入下检验从初值到失去安全性的整条解，见[定理 3.2](#hocbf)。
- [二次增益测试](../Tests/QuadraticComparison.lean)核对标量比较与正则性。[ACC 原书参数](../Tests/ACC.lean)验证两种增益在给定初态上均允许整个加速度区间，并另测恰好只剩最强制动的边界。[ACC 安全测试](../Tests/ACCSafety.lean)验证沿解结论，[显式闭环解](../Tests/ACCTrajectory.lean)提供一条满足前提的轨迹。[反例三十九和四十](../Tests/Counterexamples/ACC.lean)分别给出严格满足两层初值条件却无允许输入的状态，见[第 3.3 节](#acc)。
- [通道测试](../Tests/ChannelDegree.lean)验证重复阶、缺失通道、方向族未张成时的限制及单通道与混合输入的沿解导数。[增广测试](../Tests/Augmentation.lean)检查实际输入与辅助输入的区别，并用 $x'=3u^2,\ u'=1$ 和解 $(t^3,t)$ 验证非仿射系统投影。
- [iHOCBF 正例](../Tests/IntegralBarrier.lean)证明通道阶 $(2,1)$、定义 3.5 的见证、主交集不变性及安全投影。联合解 $(q,p,z)=(e^{-t},-2e^{-t},e^{-t})$ 从联合交集出发，原输入全程合法。
- [反例四十一](../Tests/Counterexamples/Unicycle.lean)在同一状态与控制下得到印刷值 $881/3125$ 和递推值 $-719/3125$。[反例四十二](../Tests/Counterexamples/AuxiliaryBounds.lean)在 $z(0)=1$、$\dot z(0)=-3$ 时满足区间 $[0,2]$ 的严格初始界，两侧末级约束全程成立，但下界中间层初值为 $-2$，$z(1)<0$。[反例四十三](../Tests/Counterexamples/IntegralProjection.lean)沿用正例系统，原初态 $(0,-2)$ 无法提升到联合交集。取 $z=0$ 得 $q(t)=-2te^{-t}$，即使联合交集不变，也不能断言原反馈保持整个 $C_1$。
- [高阶 QP 测试](../Tests/HOCBFQP.lean)与 [ACC 测试](../Tests/ACCHeldQP.lean)检验逐点决策。[ACC 保持示例](../Examples/ACCHeldQP.lean)取跟踪衰减率和松弛权重均为 $1$，线性与二次增益在原书初态上均给出唯一最优决策 $(128/65,16/65)$，并验证保持该加速度时首个 $0.1$ 秒区间的安全性。
- [分段执行测试](../Tests/HeldSafety.lean)让混合系统从 $(q,p,z)=(1,0,0)$ 出发，首段保持 $(n,\nu)=(-1/2,1/2)$。辅助上界行 $(1-t)/2$ 在 $t=1$ 时恰好耗尽初始裕度，随后两项决策均切换成零。分别由实际 QP 行和逐行裕度证明联合安全，并检验原输入界。[主行和辅助行的非负性](../Tests/HeldSafety.lean#L138)只用各段裕度和闭段成员关系。与执行输入域合用可得[逐段输入条件](../Tests/HeldSafety.lean#L149)，这些证明不依赖拼接状态保持定理。
- [执行投影测试](../Tests/HeldProjection.lean)复用上述执行。首段保持相同决策，实际输入为 $(-1/2,t/2)$。切换点 $t=1$ 的原输入为 $(0,1/2)$，并在 $[1,2)$ 上核对原系统和辅助系统的方程。
- [机器人测试](../Tests/Robot.lean)覆盖[第 3.5 节](#hocbf-qp)的模型与约束。另选软行 $w+\delta\ge0.2$ 与决策平方代价时，两种问题在静止初态上的最优角加速度均为 $0.1$。此项专门检验软行依赖转向的影响。选 $w=0,\nu=M$ 时，首段 $0\le t\le1/10$ 的实际力为 $Mt$，距离余量为 $30-t^3/6\ge 30-1/6000$。
- [反例四十四](../Tests/Counterexamples/HeldHOCBF.lean)的所有采样状态都满足两层条件，采样决策也都最优，但 $t=1/20$ 时输出为 $-1/6400$。[反例四十五](../Tests/Counterexamples/RobotObjective.lean)取初始力为 $1$，冻结力的目标同时允许 $\nu=0,-2$ 两个最优选择，变化率平方代价排除后者，单段积分代价排除前者。另取初始力为零，证明终端权重 $p>2M^2$ 时逐点最优的等待方案在有限时域上并非最优。[反例四十六](../Tests/Counterexamples/HOCBFQP.lean)的混合系统位于原点，$(n,\nu)=(0,2)$ 满足主行却违反辅助上界 $\nu\le1$，任意松弛量均无法修复这对决策。
- [反例四十七](../Tests/Counterexamples/DirectChannels.lean)取通道阶 $(2,2,1)$。重构 $R(n_1,n_2)=(n_1,0,0)$ 通过原证书，但末级行 $(1,0,1)$ 忽略第二个直达决策。同一系统在二维决策空间上有保留两条方向的[标准嵌入](../Examples/DirectChannels.lean)。[直达通道测试](../Tests/DirectChannels.lean)还证明，若将直达决策空间固定为一维，原证书仍存在，但任何线性重构都无法同时实现两条独立的物理方向。
- [反例四十八](../Tests/Counterexamples/DirectCoefficient.lean)采用[状态相关短通道](../Examples/ShortChannel.lean) $\dot q=p+(1+p+p^2)s$、$\dot p=n$、$\dot s=\nu$，输出 $b=q$。取单位增益，在 $q=p=0$、$s=1/2$ 时，决策 $(n,\nu)=(-3/4,0)$ 属于联合域。沿原漂移写直达系数、保持零直达输入时的常数项，末级值为 $1/4$，实际递推值为 $-1/8$。这会改变同一决策的可接受性。在式 (3.19) 的联合域上，令 $\nu=0$ 且 $n$ 无界，两种末级值的上确界却同为 $+\infty$。[常增益对照](../Tests/DirectCoefficient.lean)则验证两种判定一致。
- [反例五十](../Tests/Counterexamples/HOCBFAllSolutions.lean#L242)通过测试模块的 `import all` 复用反例 37 的障碍函数、导数和输入盒，不向主库导出算例。[旧模型的第二条解](../Tests/Counterexamples/HOCBFOriginalScope.lean#L46)用于否定原模型的全称条件。[解析轨迹](../Tests/Counterexamples/HOCBFOrbit.lean#L46)用于证明仅改变漂移后的新模型确实越界，前向完备性由 `Dynamics.GlobalExistence` 提供。
- [高阶初值正例](../Tests/AuxiliaryInitial.lean#L104)沿用反例 42 的系统与反馈，将 $(z,w)$ 的初值改成 $(1,0)$。交集条件为 $z,z+w\in[0,2]$，故可从两层恢复 $w=(z+w)-z$，并有 $\lVert(z,w)\rVert\le2$。[能量判据测试](../Tests/StateBoundedness.lean#L50)用 $V=z^2+w^2$ 及 $\dot V=-4w^2$ 证明反例 42 的完整状态也有界，但物理坐标仍会越出指定区间。
- [反例五十一的辅助动力学](../Tests/Counterexamples/AuxiliaryUnbounded.lean)取 $z'=-e^{-w}$、$w'=1+\nu$，从 $(2,0)$ 出发施加 $\nu=0$。两侧高阶初值均严格为正，两条末级行始终为 $1$ 和 $2$，而 $z=1+e^{-t}$、$w=t$。[辅助有界性测试](../Tests/AuxiliaryBoundedness.lean)验证，虽然两个下界余量 $r_0,r_1$ 满足 $w=-\log(r_0-r_1)$，但 $r_0-r_1=e^{-t}$ 趋近于零，无法在整个闭盒上连续重构 $w$。
- [反例五十二](../Tests/Counterexamples/ZeroOrder.lean)取 $\dot x=-1+u$、$u=1$、$x=-1$。零阶形式行与采样裕度通过，交集为全空间，输出 $b=x$ 却为负。时变输出 $x+(t-2)^2$ 在同一条解上从正值变负，失去输出安全时也无法通过一阶交集检验。
- [反例五十三](../Tests/Counterexamples/AccumulatingSchedule.lean)取 $t_n=1-2^{-n}$，恰好覆盖 $[0,1)$。两个执行的全部闭段均有 $\dot x=u=0$、$x=1$。只改变第零段在 $t\ge1$ 的域外取值，`stitch` 在 $t=1$ 就可分别返回 $1$ 和 $-1$。该时刻没有活动段，两个读数均无执行依据。
- [反例五十四](#scalar-projection)将逐点最优性与实际轨迹的证据分开。主库提供标量区间投影定理，测试模块证明共同初态下两种执行的最优性、连续安全和保持期间越界的精确时间区间。
- [反例五十五](#robot-effort-55)在物理约束始终满足的轨迹上识别失效的速度下界行，同时检验更换决策的可行性。
- [反例五十六](#acc-speed)检验 ACC 车距安全与加速度合规时仍可能驶出正速度域。
- [反例五十七](Assumptions.md#initial-gains-57)检验逐点选增益与统一选增益之间的量词差别。
- [输入盒测试](../Tests/BoxMargin.lean)覆盖区间端点、单点、反向界和混合符号系数。[罚权测试](../Tests/Penalty.lean)从总入口调用 K 类判据、实际主行及极值界。[下游测试](../integration/Downstream/IntegralDemo/Penalty.lean)在独立工程中调用第 4.1 节接口。
- [反例 58 与 59 的双积分器](../Tests/Counterexamples/Penalty.lean)验证正权加强版失效，并在 $q\le R$ 的条带上给出精确条件 $p_1^2R\le u_{\max}$。[正罚权测试](../Tests/Positive.lean)分别验证紧域的连续性条件与非紧域的行损失界。
- [例 4.1–4.2 的 ACC 测试](../Tests/ACCPenalty.lean)调用推论 4.1。原书初值留在二阶交集内当且仅当第一项二次罚权至少为 $611/810000$。两个罚权同为 $p\ge0.02$ 时，初始时刻整个加速度区间 $[-3.924,3.924]$ 均可用。
- [例 4.3](../Examples/ACCResistance.lean)在正速度域将 $u/M\le R$ 与力界相交。[阈值测试](../Tests/ACCResistance.lean)和[反例 60](Assumptions.md#units-60)分别检验 $R=-c_dg$ 的等号及加速度与力混用导致的两类误判。
- [输入盒放宽测试](../Tests/ConflictFree.lean)核查共同输入、放宽区域内越出原盒的见证、混合符号与对称投影。[反例 61](Assumptions.md#degree-61)检验相对阶和直接输入依赖能否传递。[反例 62](Assumptions.md#candidate-62)与[同初值正例](../Tests/Candidate.lean)比较任意候选行输入和固定极值输入。[反例 63](Assumptions.md#symmetric-63)检验精确裕度的可微性。
- [后继测试](../Tests/FeasibilityStep.lean)为一秒保持构造可行状态序列 $2^{-n}$。另取采样点唯一最优输入并保持两秒，终点 $-1$ 失去可行性。[增广问题测试](../Tests/FeasibilityQP.lean)复用第 2 章 OCP 反例核查初值，验证增广逐点可行、候选控制的全时域可行及一个零代价最优解。
- [P3-01](Chapter4Remediation.md#p3-01) 将原两秒例保留在 `Tests.FeasibilityStep`。[新测试](../Tests/FeasibilityHorizon.lean) 仅在测试层复用原问题和点态决策，证明四秒时域下的内部求解失败及无法延续。主库提供一般时钟和关系的组合，不依赖具体 QP。[独立下游](../integration/Downstream/IntegralDemo/FiniteHorizon.lean)使用另一组输入界，检验非整周期终点、后继存在性和全称条件。
- [独立下游中的单积分器](../integration/Downstream/IntegralDemo/Feasibility.lean)取 $\dot x=u,\ U=[0,1],\ b=\alpha=\mathrm{id},\ \alpha_f(r)=2r$。得到 $b_F=x+1,\ \psi=x+2$。`common_input` 在 $x\ge-1$ 给出共同输入。对初值 $x(0)=0$ 与解 $x(t)=t$，分别调用定理 4.2 的沿解版本和定理 4.3 的 `corner_solution`，验证 $t\ge0$ 时原行可行且 $u=1$ 同时满足三行。
- [反例 64](../Tests/Counterexamples/HighOrderDegree.lean)检验相对阶退化。[反例 65 的模型](../Tests/Counterexamples/HighOrderPlant.lean)和[闭环解](../Tests/Counterexamples/HighOrderCandidate.lean)检验候选行与输入界始终满足、原行却失去可行性的情形。[控制对照](../Tests/HighOrderControl.lean)复用同一模型，为零输入和固定极值输入证明三行兼容与高阶交集保持，并另构造一条满足辅助行、仍有共同输入可选、实际末行值却恒为 $-1$ 的解。
- [高阶增广问题测试](../Tests/HighOrderFeasibility.lean)核对式 (4.27) 的整段可行性与逐点决策。[多行测试](../Tests/HighOrderFamily.lean)核对注 4.1 中多条约束的共同输入条件。
- [独立下游的二阶系统](../integration/Downstream/IntegralDemo/HighOrder.lean)是下游工程的第八个模块。从总入口导入主库，取 $\dot x=y-x,\ \dot y=-u,\ U=[-1,1]$，用 $u=-1$ 从原点得到 $x=t-1+e^{-t},\ y=t$。`feasible`、`common`、`controller` 和 `safety` 分别验证末行可行、三行存在共同输入、给定控制满足三行及高阶交集和原输出安全。
- [反例 66](../Tests/Counterexamples/ACCCandidate.lean)在恒力下验证式 (4.35) 严格成立，原行只有在 $t\le 6/7$ 时才有可行输入。[制动对照](../Tests/ACCBraking.lean)给出同一初值下的可行反馈，以及另一初值下车速一度超过式 (4.35) 仍满足原约束的轨迹。[比较测试](../Tests/ACCComparison.lean)核对通用结论与例 4.4 的衔接。
- [独立下游的比较实例](../integration/Downstream/IntegralDemo/Comparison.lean)是下游工程的第九个模块。沿用二阶系统，在 $y\le1/4$ 上验证 $L=y+1/4$ 满足 $2L<B=y+1$。取 $y=-1/2$ 验证保守下界为负时三行仍可共同满足，另在 $[0,1/4]$ 的固定输入解和任意有限时域的平衡解上验证沿解结论。
- [下游松弛区间 QP](../integration/Downstream/IntegralDemo/RelaxedInterval.lean)是第十个模块，给出正松弛的内点最优解。车辆数据与[反例 67](../Tests/Counterexamples/ACCMatrix.lean#L49)、[反例 68](../Tests/Counterexamples/ACCHold.lean#L123)仅出现在仓库内的示例和测试中。
- P1-01 在原有[下游可行性示例](../integration/Downstream/IntegralDemo/Feasibility.lean#L113)中调用 FEAS-059–062。[直接分支正例](../Tests/ClassicalCandidate.lean)与[反例 69](Assumptions.md#candidate-kink-69)属于测试目标。主库模块、依赖边与总入口导入列表均保持不变。
- P1-02 沿用同一下游模块。反例 70 的[控制系统与证书](../Tests/Counterexamples/CandidateEscapeModel.lean)、[辅助解](../Tests/Counterexamples/CandidateEscapeAux.lean)和[标量估计](../Tests/Counterexamples/CandidateEscapeBound.lean)由[总反例](../Tests/Counterexamples/CandidateEscape.lean#L185)组合。四个测试模块不从主库导出。
- P2-01 在[下游单积分器](../integration/Downstream/IntegralDemo/Feasibility.lean#L293)上检验闭半轴的两种延拓。仓库内的[定义域测试](../Tests/CandidateDomain.lean)和[切向正例](../Tests/CandidateTangent.lean)对照空域、单点、开域、闭半空间和坐标轴。
- P2-02 在[独立下游](../integration/Downstream/IntegralDemo/Comparison.lean#L142)以严格次优输入证明下界，再分别沿移动轨迹和二阶平衡轨迹调用保持定理。[反例 63 的复用](../Tests/LowerBoundCrossing.lean#L72)和[反例 73](../Tests/Counterexamples/LowerBound.lean#L73)均只保留在测试层。
- P2-03 在[保持执行下游](../integration/Downstream/IntegralDemo/Held.lean#L205)核验相邻两段切换前后的命令，证明同初值、同命令的第二段解可复用证书。[一阶与高阶验证](../Tests/CertifiedHoldQP.lean)保留现有 QP 入口，[反例 74](../Tests/Counterexamples/RotationHold.lean#L118)与[时长检验](../Tests/CertifiedHold.lean#L36)在测试层。
- P2-04 在[二阶下游](../integration/Downstream/IntegralDemo/Comparison.lean#L225)证明切换反馈只能在半开段上沿用原解，分别用[行值比较](../integration/Downstream/IntegralDemo/Comparison.lean#L276)与[极限见证](../integration/Downstream/IntegralDemo/Comparison.lean#L298)恢复终点可行性。[原定理的推导](../Tests/Endpoint.lean)、[数值条件对照](../Tests/EndpointValues.lean)和[反例 75](../Tests/Counterexamples/EndpointSwitch.lean#L146)均在测试层。
- P2-05 的[独立下游](../integration/Downstream/IntegralDemo/Direct.lean)只从总入口及 Mathlib 导入，重建两条标量行并检验可行域、端点和初始冲突。主项目的[模型](../Tests/DirectPlant.lean)、[轨迹](../Tests/DirectTrajectory.lean)和[反例 76](../Tests/Counterexamples/DirectResidual.lean)不参与下游构建。
- P2-06 在 [CBF 层](../ILeanSafeAutonomyCBF/CBF/Restricted.lean)仅导入 `CBF.Basic`，保留定义 2.3，将两个逐状态条件限定在指定域内。车辆参数、制动力极值与速度判据位于示例层。[反例 77](Assumptions.md#acc-boundary-77)与[反例 78](Assumptions.md#acc-degree-78)分别检验边界和域内行为。[正例](../Tests/ACCRestricted.lean)复用沿解保持定理，[独立下游](../integration/Downstream/IntegralDemo/Restricted.lean)使用另一系统验证证书的量词。
- P2-07 的[通用前缀定理](../ILeanSafeAutonomyCBF/SampledData/TrackingError.lean)只依赖项目中的 `SampledData.Schedule`。输入为标量误差及每段不等式，无需引用车辆、QP 或无限执行。车辆的[三次上界](../Examples/ACCOptimalRate.lean)和[拼接应用](../Examples/ACCOptimalTarget.lean)保留在示例层。[有限步实例](../Tests/ACCOptimalPrefix.lean)不依赖未来最优性，[反例 79](Assumptions.md#optimal-target-79)比较不同控制，[下游](../integration/Downstream/IntegralDemo/TrackingError.lean)使用独立的单积分器。
- P2-08 的[主库模块](../ILeanSafeAutonomyCBF/SampledData/StoppingMargin.lean)仅依赖项目内的 `Foundations.Nonnegative`，用实标量轨迹的区间内导数证明间距估计。具体力界、阻力模型和 QP 只在[示例层](../Examples/ACCStoppingHold.lean)结合。[两种正例](../Tests/ACCStoppingHold.lean)和[保持后无解](../Tests/Counterexamples/ACCStoppingHold.lean)分别检验充分条件与失效情形。[独立下游](../integration/Downstream/IntegralDemo/StoppingMargin.lean)从总入口复用定理，采用另一组动力学。
- P2-09 的两个主库模块只依赖 Mathlib。`SafeAutonomyCBF.OptimalControl` 使用一般的可行集和区间积分，适合沿状态和输入计算代价。[车辆应用](../Examples/ACCCost.lean)保留实际加速度与松弛，分开原书的纯积分和点态优化。[反例 81](../Tests/Counterexamples/ACCCost.lean)复用首步最优性。[独立下游](../integration/Downstream/IntegralDemo/CostComparison.lean)复用第二章的 `OCP` 和这 9 条结果。
- P1-03 的[独立下游](../integration/Downstream/IntegralDemo/Held.lean#L145)在单积分器上调用 SD-029。车辆实例的[五组调用](../Tests/ACCOptimalExecution.lean#L63)和[反例 71](../Tests/Counterexamples/ACCHoldConservative.lean#L130)只依赖示例及测试层的模型。
- [反例四十九](../Tests/Counterexamples/HOCBFEscape.lean)与[完备对照](../Examples/CompleteChain.lean)都取 $\dot q=v$、$\dot v=-q-2v$。在[逃逸模型](../Examples/EscapeChain.lean)中，$\dot r=1+r^2$。任意给定 $a\le d$ 和初态 $(q_0,v_0,r_0)$，闭区间 $[a,d]$ 上有解当且仅当 $d-a<\pi/2-\arctan r_0$。从 $t=0$、$(1,0,0)$ 出发，$q=(1+t)e^{-t}$ 在 $[0,\pi/2)$ 上为正，HOCBF 末级值恒为零，但 $r=\tan t$ 使解无法延拓到 $\pi/2$。将第三个方程改为 $\dot r=0$ 后，统一 Lipschitz 界给出前向完备性。[延拓测试](../Tests/Continuation.lean)检验指定初值下的安全解与有限段延拓，并检验晚于证书起点的 iHOCBF 联合保持。
- [水箱下游工程](../integration/Downstream/Tank.lean)独立构建，按本地路径依赖主库。示例只导入主库总入口，证明有界输入下的安全性与全局解存在性。[第 2.5 节采样用例](LibraryUsage.md#tank-sampled)复用同一模型，依次核对逐点约束、最优决策、零阶保持及显式解的分段安全。下游工程、检查程序和编号历史均在主库依赖图之外。
- [积分控制下游示例](LibraryUsage.md#integral-demo)与水箱在同一独立工程内分别构建及重放，复核两种工程环境的[三项具体调用](#integral-witnesses)。
- [Foundations.lean](../Tests/Foundations.lean) 仅导入轨迹与指数估计模块，检验解的区间限制和两个标量估计，避免基础层依赖 CBF 或 CLF。
- [交集测试](../Tests/Intersection.lean)通过总入口检验二元交、一般指标族与空族。[交集反例](../Tests/Counterexamples/Intersection.lean)和[输入限幅反例](../Tests/Counterexamples/BoundedCLF.lean)检验两个容易误用的推断。它们不涉及 §2.5 的优化问题。
- [联合可行性测试](../Tests/JointFeasibility.lean)检查空约束族、空允许集和唯一公共边界点。[冲突反例](../Tests/Counterexamples/JointFeasibility.lean)的 `separate_not_joint` 同时证明逐条可行与联合不可行，`not_converse` 由此否定逆命题。
- [输入盒与仿射行测试](../Tests/BarrierRows.lean)覆盖空盒、端点、欧氏分量界和两行共用输入，零松弛时恢复原有输入谓词。[有限时域测试](../Tests/OptimalControl.lean)验证单积分器在非零目标保持一秒时，零输入与零松弛使两个问题的代价均达到最小值零，改取常值松弛 $2$ 后式 (2.20) 仍可行，代价为 $4$。
- [输入界反例](../Tests/Counterexamples/OCP.lean)给出有限时域内安全的原问题轨迹，但初始输入界与 CBF 行冲突。此例的障碍函数不满足受限系统的定义 2.3。[有限时间逃逸反例](../Tests/Counterexamples/FiniteEscape.lean)另检验满足定义 2.3 时，点态可行仍不足以保证轨迹覆盖给定时域。
- [负值延拓反例](../Tests/Counterexamples/CBFExtension.lean)令 $\alpha(r)$ 在 $r<0$ 时取 $2$。即使整段轨迹都满足 CBF 行，$x(t)=-t^2$ 仍会离开安全集，但零轨迹仍使原问题可行。该例检验沿同一轨迹推断安全性的附加假设，定理 2.1 的控制选择条件则量化每个安全状态。同一文件中的 `unsafe_initial` 取 $\alpha(r)=r$ 和初值 $-1$，此时式 (2.20) 可行，而原问题在初始时刻就违反安全约束。
- [逐点优化测试](../Tests/Pointwise.lean)固定单积分器状态 $x=1$，输入盒 $[-1,1]$，约束为 $u+1\ge0$ 和 $\delta_r\ge2u+2$。对代价 $u^2+\delta_r^2$，验证唯一最优决策为 $(-4/5,2/5)$，最小值为 $4/5$。取式 (2.20) 的恒定轨迹 $x=1$、$u=0$、$\delta_r=2$，验证逐时得到的决策可行且代价严格高于最小值。另一例允许 $\delta_r=-1$，对应的最优松弛量为零。
- [逐点反例](../Tests/Counterexamples/Pointwise.lean)分别检验输入盒与 CBF 行冲突、松弛惩罚权重为零时同一输入配多个最优松弛量，以及严格递增的跳跃代价。最后一例的硬输入集紧且非空、松弛权重为正，目标函数非凸、没有最小点，也不满足二次规划判据。
- [反馈安全测试](../Tests/FeedbackSafety.lean)核对零松弛和安全集交集的调用方式。[固定目标测试](../Tests/RelaxedCLF.lean)取 $\dot x=u$、$K=1$、$b(x)=1-(x-1)^2$、$\varepsilon=3$ 和 $\delta=(x-1)^2$，沿 $k(t,x)=1-x$ 的解 $x(t)=1+e^{-t}$ 同时检验式 (2.20) 的区间估计、正松弛趋零时的闭环安全与收敛。
- [反例三十](../Tests/Counterexamples/JumpingFeedback.lean#L255)通过 `OCP.CBFData` 和二维欧氏输入盒直接检验 QP-010 与 FB-001。任何可行反馈都在安全集内部跳变，无法提供 FB-002 要求的局部 Lipschitz 证明。[化简闭环向量场](../Tests/Counterexamples/JumpingFeedback.lean#L264)后可单独证明前向完备性与安全性。
- [反例二十八、二十九](../Tests/Counterexamples/Unattained.lean)在同一闭非紧输入集上验证完整函数证书与实际输入集为空可以同时成立。[紧盒测试](../Tests/Attainment.lean)验证两条取值定理及 [QP-008](TheoremIndex.md#qp-008) 的调用。
- [反例二十六](../Tests/Counterexamples/BarrierDistance.lean#L90)用欧氏平面验证安全集及边界距离恒为一。[反例二十七](../Tests/Counterexamples/AsymptoticEntry.lean#L65)验证误差界和紧集条件均成立却无有限进入时刻。[总入口测试](../Tests/PublicAPI.lean#L60)组合半轴衰减与紧集比较。
- [反例二十五](../Tests/Counterexamples/ReversedInterval.lean#L63)对同一条解核对 RCLF-003 与 RCLF-006 的时间次序，包含正向区间、单点区间和反向空区间。
- [反例十三、十四](../Tests/Counterexamples/RelaxedCLF.lean)使用 $\dot x=-ax+u$、$U=[0,1]$、安全集 $[0,1]$ 和 $V(x)=x^2$。取 $k(t,x)=ax$ 与 $\delta(t,x)=2x^2$，从 $1$ 出发的解恒为 $1$，误差达到上极限估计的半径 $1$。当 $a=0$ 时决策唯一最优，$V$ 不满足硬 CLF 条件。当 $a=1$ 时可用 $u=0$ 证明硬 CLF 条件，选用的松弛决策可行但不最优。
- [反例十五](../Tests/Counterexamples/OptimalRelaxation.lean)在同一系统上同时验证 CBF、硬 CLF、零松弛联合可行性和松弛问题的唯一最优性。取 $r=\max(0,\min(z,1))$、$f(z)=-z+r+4r^3$、$\dot z=f(z)+u$ 和 $U=[-5,5]$。从 $z(0)=1$ 出发，零松弛反馈 $u=-r-4r^3$ 给出安全解 $e^{-t}$。若逐点最小化 $u^2+\delta^2$，则安全集 $[0,1]$ 上的唯一最优决策 $(-f(z),2z^2)$ 抵消漂移，解恒为 $1$。在初始状态，决策 $(-5,0)$ 的代价为 $25$，最优决策 $(-4,2)$ 的代价为 $20$。同一测试还把两条解限制到 $[0,1]$，复用 [OCP-007](TheoremIndex.md#ocp-007) 和两套 `IsOptimal` 定义，证明[逐点最优反馈在两个有限时域问题中均非最优](Assumptions.md#horizon-cost)。精确求积依赖的微积分基本定理只在测试中引入。
- [区间测试与反例十六](../Tests/Interval.lean)检验退化区间、解的限制、两段合并及延拓条件。取 $\dot x=x^2$、$C=(-\infty,1]$。全局解中包括零解，且所有从 $C$ 出发的全局解保持安全。但 $x(t)=1/(1-t)$ 在 $[0,1/2]$ 上从 $1$ 出发并到达 $2$。这条解无法延拓到整个半轴，说明只验证全局解会漏掉有限时域中的越界。
- [分段执行测试](../Tests/Piecewise.lean)检验单段和切换速度匹配。[反例二十四](../Tests/Counterexamples/Piecewise.lean#L171)排除连续折点作为经典解，同时覆盖无效后续段。[代价测试](../Tests/PiecewiseCost.lean#L101)核对两个非零罚项的计算。
- [状态域检验](../Tests/StateDomain.lean)复用同一单积分器的 CBF 和 CLF，验证有界区间、包含关系和初值要求。[反例二十二](../Tests/Counterexamples/StateDomain.lean#L45)检验状态越界，[反例二十三](../Tests/StateDomain.lean#L70)检验扩大初值范围的影响。
- [正则边界测试](../Tests/Nagumo.lean)与[反例十六的补充](../Tests/Interval.lean#L93)检验起点可解性、时间域和充要条件。[反例二十](../Tests/Counterexamples/DegenerateBoundary.lean)检验退化表示，[反例二十一](../Tests/Counterexamples/InitialTime.lean)检验时变场的重启。
- [采样执行测试与反例十九](../Tests/SampledData.lean)检验有限前缀、保持时的实际输入、切换点处的连续性与不可微性、下降界与裕度，以及时间覆盖条件。
- [采样单积分器示例](../Examples/SampledIntegrator.lean#L180)复用 `Examples.SingleIntegrator`，通过显式导入提供分段公式和统一周期界。主库总入口不导出这一模型专用结论。[回归测试与反例十七、十八](../Tests/Counterexamples/SampledData.lean)导入该示例，分别检验零初值、阈值等号、长周期越界及有界输入。两个反例共用同一条轨迹，分别检验更新点的 CBF 行以及各更新点的状态安全能否保证采样间安全。

使用项目锁定的 Lean 与 Mathlib 版本，在仓库根目录运行以下命令。`lake build` 构建主库。`lake test` 还会递归构建 `Examples` 和 `Tests`，对检查目标将警告视为错误，并执行[公理审查与索引核对](../scripts/CheckAxioms.lean)。单独加载总入口的公开环境验证全部索引声明，再将编号、声明名与类型指纹对照[编号历史](TheoremIndex.md#history)。迁移时保留编号，完成以下检查后再运行[独立下游验证](../README.md#独立下游验证)。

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

公理审查使用 `Lean.collectAxioms` 检查主库、示例与测试声明的传递依赖，包括文件私有声明。只允许 `propext`、`Classical.choice`、`Quot.sound`，发现 `sorryAx` 或其他公理即失败。`leanchecker` 分别重放三个范围的声明，进度脚本检查清单与 README 的一致性。还须人工核对原文与 Lean 命题的定义域、量词、实际输入、正则性和解存在性。

[文档检查器](../scripts/check_evidence.py)从[章节清单](TheoremChapters.tsv)与[编号历史](TheoremHistory.tsv)读取第 5–8 章应覆盖的在用编号，独立核对[索引](TheoremIndex.md#maintenance)的来源和[第 5 章](Chapter5Coverage.md#update)、[第 6 章](Chapter6Coverage.md#update)、[第 7 章](Chapter7Coverage.md#update)、[第 8 章](Chapter8Coverage.md#update)覆盖表的回链。章节归属与小节锚点分开核对，检查器可以报告两个方向同时丢失的编号。详见[维护规则](TheoremAdmission.md#chapter-membership)与[故障验证](Chapter5Remediation.md#p3-01)。

[反例链接检查](Chapter6Remediation.md#p3-03)使用[反例清单](Assumptions.md)的可见登记标题与紧邻的显式锚点建立映射。普通链接先核对文件和锚点。对指向清单且明确给出反例编号的链接，再比较显示编号与目标登记，同时检查成组引用的成员。编号取自标题，锚点可以不含数字。错误信息列出来源文件、行号、原链接、显示编号和实际编号。[故障测试](../scripts/test_evidence.py)复用相同的检查入口。

[直达 Lean 的反例链接](Chapter7Remediation.md#p3-03)由[独立登记表](CounterexampleLinks.tsv)约束。检查器先从清单取得有效编号，再按路径在去除注释的源码中解析具名声明的唯一首行。文档写出的编号、用途、路径及行号必须与解析结果相符。主声明只接受定理或引理，辅助证据也可以是定义，整文件引用单列。该表只登记实际引用的目标，允许一个反例有多条结论。它不改变定理编号历史、主库导入或下游依赖。参见[登记方法](TheoremAdmission.md#case-sources)。

[架构检查](../scripts/check_architecture.py)按路径将附录与主库逐文件配对，提取导入头中每行一条的 `import` 或 `public import`。附录的直接依赖只列本项目的专题模块。检查程序核对每条边的方向和端点、模块及边的计数、依赖先于使用方的顺序，并对照总入口的公开导入列表、README 导入示例及传递可达性。尚无源码的规划行单独计数，不要求提前建立文件。新增或移动模块时应一起更新附录、总入口和文档中的当前数字。详见[检查范围](TheoremAdmission.md#evidence-checks)。

<a id="modules"></a>

## 附录　逐文件依赖清单

下表按拓扑顺序列出 **314 个模块和 496 条直接依赖**，不计 Mathlib、总入口、脚本、案例和测试。路径省略库前缀和 `.lean`。每个依赖项均在使用方之前列出。“仅 Mathlib”表示没有项目内直接依赖。

| 范围 | 专题模块 | 项目内直接依赖 |
|---|---:|---:|
| `v0.2.0`（第 1、2 组） | 45 | 69 |
| `v0.3.0` 新增（第 3 组已实现部分） | 36 | 56 |
| 第 4.1 节新增（第 4 组已实现部分） | 7 | 9 |
| 第 4.2 节引言与第 4.2.1 节新增（第 4 组已实现部分） | 7 | 14 |
| 第 4.2.2 节一般理论新增（第 4 组已实现部分） | 4 | 12 |
| 第 4.2.2 节例 4.4 新增（第 4 组已实现部分） | 1 | 1 |
| 第 4.3 节新增（第 4 组已实现部分） | 1 | 3 |
| 第 4 章 P2-01 新增（第 4 组已实现部分） | 1 | 1 |
| 第 4 章 P2-02 新增（第 4 组已实现部分） | 1 | 1 |
| 第 4 章 P2-03 新增（跨动力系统、可行性与采样执行） | 3 | 7 |
| 第 4 章 P2-04 新增（跨障碍比较、可行性与采样执行） | 3 | 5 |
| 第 4 章 P2-05 新增（直接残差与增广控制） | 1 | 1 |
| 第 4 章 P2-06 新增（受限域 CBF 证书） | 1 | 1 |
| 第 4 章 P2-07 新增（采样跟踪误差） | 1 | 1 |
| 第 4 章 P2-08 新增（制动距离与保持时长） | 1 | 1 |
| 第 4 章 P2-09 新增（代价平移与平方积分） | 2 | 0 |
| 第 4 章 P3-01 新增（有限时域后继可行性） | 1 | 2 |
| 第 5.1 节新增（参数搜索与在线复核） | 5 | 8 |
| 第 5.2.1–5.2.3 节新增（可行性前向不变、状态标签与分类区域） | 3 | 6 |
| 式 (5.22) 与第 5.2.4–5.2.5 节新增（增广 QP、反馈训练、实际回放与泛化） | 4 | 4 |
| 第 5.2.6 节新增（复合障碍、完整保持段、平衡点与目标触达） | 1 | 2 |
| 第 5 章 P1-01 新增（回放记录的选择与唯一性） | 1 | 1 |
| 第 5 章 P1-02 新增（单步判定的充要条件） | 1 | 1 |
| 第 5 章 P1-03 新增（两种失败率的换算与停止保证） | 1 | 1 |
| 第 5 章 P1-04 新增（增广最优保持与递归可行性） | 1 | 1 |
| 第 5 章 P2-01 新增（首次激活与评分导数） | 2 | 2 |
| 第 5 章 P2-02 新增（回放诊断与严格运行） | 2 | 2 |
| 第 5 章 P2-03 新增（幂次与实际导数） | 3 | 3 |
| 第 5 章 P2-04 新增（全局解与逐时重启） | 2 | 4 |
| 第 5 章 P2-05 新增（连续精确分类） | 2 | 2 |
| 第 5 章 P2-06 新增（多行物理可行域与重启） | 3 | 4 |
| 第 5 章 P2-07 新增（反馈训练与增广可行性推广） | 2 | 3 |
| 第 5 章 P2-08 新增（增广问题与回放平移） | 2 | 4 |
| 第 5 章 P2-09 新增（两行共同输入判据） | 1 | 1 |
| 第 5 章 P2-10 新增（恒定制动保持与位移损失） | 1 | 0 |
| 第 5 章 P3-02 新增（评分、求解和保持段的证据） | 1 | 1 |
| 第 6 章定义 6.1 与定理 6.1（带权比较和增广安全） | 2 | 4 |
| 第 6.2.1 节（严格保持、最小罚权与高阶常数选权） | 3 | 5 |
| 第 6.2.2 节（目标、辅助跟踪、冻结程序与递归可行性） | 4 | 8 |
| 第 6.2.3 节（时变力、有限恢复、鲁棒行与指定策略递归） | 4 | 4 |
| 第 6.3 节（松弛自适应证书、双链安全与输入消元） | 3 | 4 |
| 第 6.3.1 节（辅助跟踪、RACBF 优化、递归可行与受扰保持） | 5 | 12 |
| 第 6.3.2 节（比较判据、递归迁移、维数和混合模型） | 5 | 10 |
| 第 6.3.3 节（二阶双链安全、扰动与投影） | 2 | 2 |
| 第 6 章 P1-03 新增（保持裕量与双通道安全） | 1 | 1 |
| 第 6 章 P1-04 新增（RACBF 两行联合保持） | 1 | 1 |
| 第 6 章 P2-01 新增（PACBF 物理安全过程投影） | 1 | 1 |
| 第 6 章 P2-02 新增（延拓与全时安全解） | 2 | 5 |
| 第 6 章 P2-03 新增（目标调整与递归可行性） | 1 | 1 |
| 第 6 章 P2-04 新增（内部收敛与沿解求导） | 2 | 3 |
| 第 6 章 P2-05 新增（辅助方向与最优解存在性） | 2 | 3 |
| 第 6 章 P2-06 新增（冻结最优反馈的正则性） | 1 | 1 |
| 第 6 章 P2-07 新增（执行覆盖及硬指令一致性） | 2 | 3 |
| 第 6 章 P2-08 新增（零斜率与辅助输入限幅） | 1 | 1 |
| 第 6 章 P2-09 新增（双链低层与全域冻结门槛） | 1 | 1 |
| 第 6 章 P2-10 新增（联合余量导数与重求解） | 1 | 1 |
| 第 7.1 节新增（一般输入阶、模型与安全输出匹配） | 2 | 2 |
| 第 7.2.1 节基础部分新增（误差、触发、重置和保持段） | 4 | 5 |
| 第 7.2.1 节式 (7.12)–(7.17) 新增（鲁棒行、事件决策与单段安全） | 7 | 11 |
| 第 7.2.2 节新增（逐阶监测、高阶鲁棒行、事件决策与单段安全） | 9 | 15 |
| 第 7 章单智能体多段安全新增（驻留时间、时间覆盖和重置） | 6 | 11 |
| 第 7.2.3 节新增（成对域、联合可行、七类事件与共同安全） | 7 | 13 |
| 第 7.3 节新增（车距导数、重启、全盒优化与采样安全） | 4 | 6 |
| 第 7 章 P1-01 新增（严格重启与闭裕量优化） | 1 | 2 |
| 第 7 章 P1-02 新增（全盒递推一致性与逐指令搜索域） | 2 | 3 |
| 第 7 章 P1-03 新增（事件时间覆盖、全时执行与局部后继） | 2 | 5 |
| 第 7 章 P1-04 新增（闭换力窗口与递归可行性） | 2 | 3 |
| 第 7 章 P2-01 新增（受限输入与边界速率） | 1 | 1 |
| 第 7 章 P2-02 新增（模型 CLF 与沿解导数） | 1 | 2 |
| 第 7 章 P2-03 新增（代价排序与最优性迁移） | 1 | 2 |
| 第 7 章 P2-04 新增（历史补偿与严格重启） | 1 | 1 |
| 第 7 章 P2-05 新增（事件 2 时间变化界与驻留时间） | 1 | 2 |
| 第 7 章 P2-06 新增（提前触发与采样间监测安全） | 2 | 4 |
| 第 7 章 P2-07 新增（相对阶、规范层与严格改善） | 3 | 4 |
| 第 7 章 P2-08 新增（符号事件触零重启） | 2 | 3 |
| 第 7 章 P2-09 新增（高阶投影、输入列与共同安全） | 4 | 7 |
| 第 7 章 P2-10 新增（扰动路径、跳量、重采样与递归可行性） | 4 | 6 |
| 第 7 章 P2-11 新增（正速、下确界、鲁棒力约束和经典解） | 5 | 6 |
| 第 8.1 节新增（自由终时、参考规划、归一化、受扰跟踪） | 4 | 6 |
| 第 8.2.1 节新增（极值方程、终时变分、最优性迁移及饱和） | 7 | 10 |
| 式 (8.15)–(8.23) 新增（物理跟踪、参考构造、误差导数和估计） | 5 | 7 |
| 式 (8.24)–(8.26) 新增（扰动传播、三族硬约束及标量判据） | 5 | 8 |
| 式 (8.27)–(8.34) 新增（联合积分、点态控制与采样执行） | 4 | 12 |
| 式 (8.35)–(8.38) 新增（扰动裕量、首次到达、恢复优化与执行） | 6 | 11 |
| 定义 8.1 与式 (8.39)–(8.40) 新增（正阶、递推、控制能力、单段与多段恢复） | 5 | 9 |
| **当前已实现** | **305** | **482** |
| 规划中（第 3 组的 `CBF/Reciprocal` 及第 7 组的剩余模块） | 9 | 14 |

清单已检查模块重名、悬空引用、拓扑顺序、顶层目录环路与阶段倒置。另核对高阶不变性不依赖一阶定理 2.1 或 QP，第 8 章的 OCBF 不依赖第 4–7 章的专门定理。这些检查针对设计清单，未编译规划中的模块。

### 1　基础声明和既有定理

| 目标文件 | 职责 | 项目内直接依赖 |
|---|---|---|
| `Foundations/ClassK` | 区间、单调性、零点与 Lipschitz 条件 | 仅 Mathlib |
| `Foundations/ExponentialBound` | 积分因子与二次界到范数界的推导 | 仅 Mathlib |
| `Dynamics/ControlAffine` | 系统、固定输入集与闭环向量场的定义 | 仅 Mathlib |
| `Dynamics/ClosedLoop` | 连续线性映射求值及局部 Lipschitz 性 | 仅 Mathlib |
| `Dynamics/Trajectory` | 区间解、半轴解、初始时刻、前向完备性 | 仅 Mathlib |
| `Dynamics/ConstantInput` | 已实现常输入解的时间平移和闭区间唯一性 | `Dynamics/ControlAffine`、`Dynamics/Trajectory`、`Dynamics/ClosedLoop` |
| `Dynamics/LieDerivative` | 沿漂移场与控制方向求导 | `Dynamics/ControlAffine` |
| `Invariance/Basic` | 安全集、给定解上的安全与状态约束、所有解的不变性 | `Dynamics/Trajectory` |
| `Invariance/Intersection` | 同一向量场下分别不变推出二元交与任意交不变 | `Invariance/Basic` |
| `Invariance/RegularBoundary` | 零水平集上存在正方向且速度向内或相切的充分条件 | `Invariance/Basic` |
| `Stability/Exponential` | 统一增益和速率、原点保持、收敛与存在性推论 | `Dynamics/Trajectory` |
| `CBF/Basic` | 固定见证、上确界与实际安全输入集 | `Foundations/ClassK`、`Invariance/Basic`、`Dynamics/LieDerivative` |
| `CBF/Restricted` | 已实现受限证书、构造方法与零水平集上界检验 | `CBF/Basic` |
| `CBF/ForwardInvariance` | 控制选择和边界正则性推出闭环安全 | `CBF/Basic`、`Dynamics/ClosedLoop`、`Invariance/RegularBoundary` |
| `CLF/Basic` | 二次界、下确界与实际下降输入集 | `Dynamics/LieDerivative` |
| `CLF/ExponentialStability` | 单轨迹估计与对所有解的统一结论 | `CLF/Basic`、`Stability/Exponential`、`Foundations/ExponentialBound` |

### 2　约束、区间不变性、松弛估计、优化与采样执行（已实现）

| 目标文件 | 职责 | 项目内直接依赖 |
|---|---|---|
| `Foundations/Nonnegative` | 已实现从任意时刻出发，初值非负且负值处导数非负时的保号引理 | 仅 Mathlib |
| `Foundations/RelaxedBound` | 已实现松弛下降式的区间上界与半轴极限 | `Foundations/ExponentialBound` |
| `Foundations/TrackingBound` | 已实现固定目标误差最终有界、上极限与收敛 | 仅 Mathlib |
| `CBF/Violation` | 已实现式 (2.9)–(2.10) 的违反量估计与两种距离收敛判据 | `Foundations/ExponentialBound`、`Invariance/Basic` |
| `CBF/Interval` | 已实现从初值安全与整段 CBF 行推导同一条区间解的安全性 | `CBF/Basic`、`Foundations/Nonnegative` |
| `CBF/HalfOpen` | 已实现单侧极限及由半开段方程和障碍行到闭段的比较 | `CBF/Interval` |
| `Constraints/Affine` | 已实现单条仿射约束对应的半空间 | 仅 Mathlib |
| `Constraints/JointFeasibility` | 已实现公共输入集及点态联合可行性 | `Constraints/Affine` |
| `Constraints/OpposedRows` | 已实现相反转向系数的单行上界、共同输入、冲突区间及制动界 | `Constraints/JointFeasibility` |
| `Constraints/InputBox` | 已实现坐标上下界、闭集性、标量区间与欧氏输入盒 | 仅 Mathlib |
| `Constraints/InputGeometry` | 已实现仿射半空间的闭性与凸性、盒的凸性、标量与欧氏盒的紧性 | `Constraints/Affine`、`Constraints/InputBox` |
| `Constraints/Attainment` | 已实现紧输入集上单行约束的极值与可行输入 | `CBF/Basic`、`CLF/Basic` |
| `Constraints/BarrierRows` | 已实现 CBF 与松弛 CLF 仿射行和公共输入判据 | `CBF/Basic`、`CLF/Basic`、`Constraints/JointFeasibility` |
| `OptimalControl/CostShift` | 已实现共同平移、积分差判据和逐时刻支配 | 仅 Mathlib |
| `OptimalControl/SquaredEffort` | 已实现平方积分可积性、非负性及零值与严格正值判据 | 仅 Mathlib |
| `OptimalControl/Problem` | 固定时域原问题与终端代价。自由时域另见第 6 组 | `Constraints/InputBox`、`Dynamics/ControlAffine`、`Dynamics/Trajectory` |
| `OptimalControl/CBF` | 已实现松弛代价、实际输入条件及自由松弛量的存在判据 | `OptimalControl/Problem`、`Constraints/BarrierRows` |
| `OptimalControl/Feasibility` | 已实现在初值安全和负值延拓符号条件下的轨迹与问题级可行性比较 | `OptimalControl/CBF`、`CBF/Interval` |
| `Optimization/QuadraticCost` | 已实现平方输入代价与松弛惩罚的连续性、凸性与严格凸性 | 仅 Mathlib |
| `Optimization/QuadraticProgram` | 已实现逐点可行性、消去松弛量、最优解存在唯一性的充分条件与 QP 判据 | `Constraints/JointFeasibility` |
| `Synthesis/CBFQP` | 已实现式 (2.21) 的约束表达、可行判据与最优解性质 | `Constraints/Attainment`、`Constraints/InputGeometry`、`Optimization/QuadraticCost`、`Optimization/QuadraticProgram`、`OptimalControl/CBF` |
| `CLF/Relaxed` | 已实现任意时间集上的松弛下降式、链式法则与函数值估计 | `CLF/Basic`、`Dynamics/Trajectory`、`Foundations/RelaxedBound` |
| `CLF/Tracking` | 已实现固定目标的区间误差界、最终有界性与收敛 | `CLF/Relaxed`、`Foundations/TrackingBound` |
| `CLF/MovingError` | 已实现时变目标的标量误差分解、松弛与扰动界、渐近收敛条件 | `Foundations/RelaxedBound`、`Foundations/TrackingBound` |
| `OptimalControl/QuadraticBounds` | 已实现目标二次型的非负性与有限维统一二次界 | `OptimalControl/CBF` |
| `Synthesis/FeedbackSafety` | 已实现式 (2.21) 的反馈选择、单个安全集与任意交集的不变性 | `Synthesis/CBFQP`、`CBF/ForwardInvariance`、`Invariance/Intersection` |
| `Synthesis/FeedbackTracking` | 已实现式 (2.20) 的区间估计与式 (2.21) 的闭环安全和跟踪 | `Synthesis/FeedbackSafety`、`CLF/Tracking`、`OptimalControl/QuadraticBounds` |
| `Invariance/Interval` | 已实现区间与半轴不变性、解的限制、两段合并和延拓判据 | `Invariance/Basic` |
| `Invariance/Nagumo` | 已实现沿解、闭区间和半轴必要性，及正则边界下的充要条件 | `Invariance/Interval`、`Invariance/RegularBoundary` |
| `SampledData/Schedule` | 已实现采样时刻、时间覆盖、零阶保持、分段解和反馈选择 | `Dynamics/Trajectory`、`Dynamics/ControlAffine` |
| `SampledData/BrakingLoss` | 已实现匀速参考下的制动位移损失、零损失判据及统一上界 | 仅 Mathlib |
| `SampledData/StoppingMargin` | 已实现闭合速度与净间距估计、整段制动安全和全轨迹充要条件 | `Foundations/Nonnegative` |
| `SampledData/TrackingError` | 已实现三次速率约束下的有限前缀误差下界与容差时间判据 | `SampledData/Schedule` |
| `SampledData/IntervalSafety` | 已实现逐段执行构造、端点衔接下的区间安全传递与覆盖时域上的安全拼接 | `SampledData/Schedule`、`Invariance/Interval` |
| `SampledData/PrefixIntegral` | 有限时钟前缀上的可积性、积分求和 | `SampledData/Schedule` |
| `OptimalControl/Piecewise` | 有限分段约束、末端取值和安全性传递 | `SampledData/IntervalSafety`、`OptimalControl/CBF`、`CBF/Interval` |
| `OptimalControl/PiecewiseClassical` | 闭区间解拼接、内部速度匹配与经典可行性 | `OptimalControl/Piecewise` |
| `OptimalControl/PiecewiseCost` | 两种分段运行代价及终端罚项 | `OptimalControl/Piecewise`、`SampledData/PrefixIntegral` |
| `Synthesis/HeldCBF` | 已实现从保持区间内的 CBF 行推出分段执行安全 | `CBF/Interval`、`SampledData/IntervalSafety` |

### 3　高阶递推、逐点优化与相关扩展

| 目标文件 | 职责 | 项目内直接依赖 |
|---|---|---|
| `Foundations/Comparison` | 已实现负值符号判据与受迫标量比较 | `Foundations/ClassK`、`Foundations/Nonnegative` |
| `Foundations/QuadraticComparison` | 已实现二次增益的 K 类条件、Lipschitz 范围与标量保号 | `Foundations/ClassK`、`Foundations/Nonnegative` |
| `Constraints/ScalarBounds` | 已实现有界标量输入与上界约束的联合可行性及上确界 | `Constraints/JointFeasibility` |
| `Optimization/ScalarInterval` | 已实现平方跟踪代价下标量参考值的区间投影和零松弛最优性判据 | `Optimization/QuadraticProgram` |
| `Dynamics/TotalDerivative` | 已实现时间偏导、状态导数分解与沿解链式法则 | `Dynamics/LieDerivative`、`Dynamics/Trajectory` |
| `Dynamics/RelativeDegree` | 已实现定义 3.1、首个非零输入项及沿解高阶导数 | `Dynamics/TotalDerivative` |
| `Dynamics/DegreeBracket` | 已实现局部相对阶的迭代 Lie 括号恒等式和输出微分非零判据 | `Dynamics/RelativeDegree` |
| `Dynamics/InputDegree` | 已实现一般输入律的参考链、沿解求导及仿射等价 | `Dynamics/RelativeDegree` |
| `Dynamics/ModelMatching` | 已实现坐标表、指定安全输出同阶条件及共同输入 | `Dynamics/InputDegree` |
| `Dynamics/BoundaryTransfer` | 已实现受限速度与输出速率的迁移、同指令比较及沿解导数 | `Dynamics/ModelMatching` |
| `Dynamics/ChannelDegree` | 已实现定义 3.4、通道首项、极值与积分阶数 | `Dynamics/RelativeDegree` |
| `Dynamics/TimeVaryingRelativeDegree` | 已实现时变相对阶、自治投影及沿解高阶导数 | `Dynamics/RelativeDegree` |
| `Dynamics/Augmentation` | 已实现增广解分解、原输入重组与非仿射系统投影 | `Dynamics/ControlAffine`、`Dynamics/Trajectory` |
| `Dynamics/Continuation` | 已实现指定初值的解、拼接、延拓及统一步长判据 | `Dynamics/Trajectory` |
| `Dynamics/GlobalExistence` | 已实现由统一状态 Lipschitz 界和时间连续性推出前向完备 | `Dynamics/Continuation` |
| `Dynamics/LocalGrowth` | 已实现分时间窗延拓、线性增长与紧集保持条件 | `Dynamics/Continuation` |
| `Dynamics/Boundedness` | 已实现半轴轨迹有界性、紧集与次水平集充分条件 | `Foundations/Nonnegative` |
| `Invariance/TimeVarying` | 已实现时变集合的交与右侧局部保持判据 | `Invariance/Interval` |
| `Invariance/SafeExistence` | 已实现时变区间不变性、安全解存在及安全延拓 | `Dynamics/Continuation`、`Invariance/TimeVarying` |
| `HOCBF/Chain` | 已实现闭区间上的任意有限阶递推保号 | `Foundations/Comparison` |
| `HOCBF/HOBF` | 已实现定义 3.2、定理 3.1 条件版和切触判据 | `Dynamics/TotalDerivative`、`HOCBF/Chain`、`Invariance/TimeVarying` |
| `HOCBF/InitialGains` | 已实现初值增益选择及零值障碍 | `HOCBF/HOBF` |
| `HOCBF/Strict` | 已实现严格交集保持和指数下界 | `HOCBF/HOBF`、`Foundations/RelaxedBound` |
| `HOCBF/Basic` | 已实现全导数递推、输入行、实际输入集与上确界条件 | `Dynamics/TimeVaryingRelativeDegree`、`HOCBF/HOBF` |
| `HOCBF/OutputSafety` | 已实现零阶交集恒等式、正阶输出提取和沿解推论 | `HOCBF/Basic` |
| `HOCBF/AlongSolution` | 已实现给定解上的比较判据及二次增益的任意阶安全推论 | `Foundations/QuadraticComparison`、`HOCBF/Basic` |
| `HOCBF/Expansion` | 已实现式 (3.6) 纯导数展开、一阶特例、二阶混合项和任意阶自治展开 | `HOCBF/Basic` |
| `HOCBF/Book` | 已实现式 (3.6)–(3.7) 的纯导数证书、输入集与一阶自治特例 | `HOCBF/Expansion`、`CBF/Basic` |
| `HOCBF/ForwardInvariance` | 已实现沿解的交集不变性及保留式 (3.7) 的充分条件 | `HOCBF/Book` |
| `HOCBF/AuxiliaryBounds` | 已实现双边辅助条件及输入界保持 | `HOCBF/ForwardInvariance` |
| `HOCBF/Integral` | 已实现定义 3.5、增广输出与状态相关的决策域 | `Dynamics/Augmentation`、`Dynamics/ChannelDegree`、`HOCBF/AuxiliaryBounds` |
| `HOCBF/DirectChannels` | 已实现指定直达通道的保留条件、逐列相对阶与末级响应 | `HOCBF/Integral` |
| `HOCBF/DirectCoefficient` | 已实现二阶直达系数差值、相等判据与余项独立条件 | `HOCBF/DirectChannels` |
| `HOCBF/IntegralSafety` | 已实现定理 3.3 的条件版、联合不变性、安全投影及提升判据 | `HOCBF/Integral` |
| `HOCBF/Interval` | 已实现双侧辅助界及联合交集的有限段保持 | `HOCBF/IntegralSafety` |
| `HOCBF/AuxiliaryBoundedness` | 已实现物理坐标界、层值重构及辅助与增广系统的完整辅助状态界 | `Dynamics/Boundedness`、`HOCBF/IntegralSafety` |
| `Synthesis/HOCBFQP` | 已实现高阶主行、辅助硬行和共同输入的可行性判据 | `HOCBF/Integral`、`Constraints/BarrierRows`、`Constraints/InputGeometry`、`Optimization/QuadraticProgram` |
| `Synthesis/HOCBFQPGeometry` | 已实现高阶逐点问题的 QP 表示、凸性和最优解条件 | `Synthesis/HOCBFQP` |
| `Synthesis/HeldSafety` | 已实现高阶保持执行的联合安全、逐行裕度与投影 | `HOCBF/AlongSolution`、`HOCBF/IntegralSafety`、`SampledData/IntervalSafety` |
| `SampledData/Coverage` | 已实现闭段覆盖、唯一活动段和拼接值由段内取值决定的等价判据 | `SampledData/Schedule` |
| `Synthesis/HeldProjection` | 已实现覆盖时刻所在段的投影方程、切换输入和安全性 | `SampledData/Coverage`、`Synthesis/HeldSafety` |
| `CBF/Reciprocal` | 在正值域证明变换并记录边界限制 | `CBF/Basic` |

### 4　可行性与学习

| 目标文件 | 职责 | 项目内直接依赖 |
|---|---|---|
| `Constraints/BoxSupport` | 已实现紧集单行裕度与欧氏盒的显式顶点 | `Constraints/InputGeometry` |
| `Synthesis/HOCBFMargin` | 已实现 HOCBF 主行的裕度与输入盒判据 | `Constraints/BoxSupport`、`Synthesis/HOCBFQP` |
| `Feasibility/Extrema` | 已实现 $U_{\min},U_{\max},F_{\min}$ 与点态比较 | `Dynamics/RelativeDegree` |
| `Feasibility/Penalty` | 已实现加权递推、K 类条件及零权恒等式 | `HOCBF/Expansion` |
| `Feasibility/Zero` | 已实现定理 4.1、推论 4.1 的非负罚权版本 | `Feasibility/Extrema`、`Feasibility/Penalty` |
| `Feasibility/Positive` | 已实现紧域和统一误差界下的正罚权存在或选取条件 | `Feasibility/Penalty` |
| `Feasibility/SecondOrder` | 已实现二阶线性增益的初值与可行界 | `Feasibility/Zero` |
| `Constraints/ConflictFree` | 已实现共同见证、符号相关的放宽与单行可行性等价 | `Constraints/BoxSupport`、`Constraints/JointFeasibility` |
| `Constraints/SymmetricBox` | 已实现对称内盒、投影包含及绝对值裕度公式 | `Constraints/BoxSupport` |
| `Feasibility/Barrier` | 已实现固定极值输入、可行裕度、候选残差及直接输入依赖判据 | `Constraints/BarrierRows`、`Dynamics/RelativeDegree` |
| `Feasibility/Invariant` | 已实现实际 CBF 行的盒判据与给定闭环解上的可行性保持 | `Feasibility/Barrier`、`Constraints/ConflictFree`、`CBF/Interval` |
| `Feasibility/Recursive` | 已实现允许后继、保持归纳与实际保持段的端点条件 | `Feasibility/Invariant` |
| `Feasibility/FiniteHorizon` | 已实现下一输入段非空判据、带时钟的状态等价及有限时域归纳 | `Feasibility/Recursive`、`SampledData/Schedule` |
| `Feasibility/CertifiedHold` | 已实现指定保持段、端点证书与同初值转移 | `Dynamics/ConstantInput`、`Feasibility/Recursive` |
| `Synthesis/HeldFeasibility` | 已实现实际保持段验证、半开区间控制和覆盖时域上的证书转移 | `Feasibility/CertifiedHold`、`SampledData/IntervalSafety` |
| `Feasibility/Candidate` | 已实现候选函数的平行行共同见证与固定控制的沿解保持 | `Feasibility/Invariant` |
| `Feasibility/CandidateDomain` | 已实现局部候选、指定状态延拓、候选行一致性及证书转移 | `Feasibility/Candidate` |
| `Synthesis/FeasibilityQP` | 已实现附加行、后继可行条件及式 (4.17) 的可行性与最优性接口 | `Feasibility/Candidate`、`Feasibility/Recursive`、`Synthesis/CBFQP`、`CBF/ForwardInvariance` |
| `Feasibility/HighOrder` | 已实现高阶末行与一阶行等价、盒判据、可行裕度及相对阶判据 | `Feasibility/Invariant`、`HOCBF/Expansion` |
| `Feasibility/LowerBound` | 已实现逐点合法见证、紧集判据、光滑下界及一阶与自治高阶末行沿解可行性保持 | `Feasibility/HighOrder` |
| `Feasibility/HighOrderControl` | 已实现高阶可行性保持、共同输入、固定极值控制和交集安全 | `Feasibility/HighOrder`、`Feasibility/Candidate`、`HOCBF/AlongSolution`、`HOCBF/OutputSafety` |
| `Feasibility/Endpoint` | 已实现一阶及高阶行值比较、候选保持与左极限见证 | `CBF/HalfOpen`、`Feasibility/HighOrderControl` |
| `Synthesis/HeldEndpoint` | 已实现零阶保持下仅由切换前辅助行到终点合法见证的推论 | `Feasibility/Endpoint`、`SampledData/IntervalSafety` |
| `Feasibility/Comparison` | 已实现高阶末行的保守下界、归一化残差、共同输入与沿解保持 | `Feasibility/HighOrderControl` |
| `OptimalControl/HighOrder` | 已实现式 (4.27) 的轨迹约束、最优性定义及原问题安全性传递 | `OptimalControl/CBF`、`Feasibility/HighOrderControl` |
| `Synthesis/HighOrderFeasibility` | 已实现高阶逐点问题、后继可行、整段共同控制与多行判据 | `OptimalControl/HighOrder`、`Synthesis/HOCBFQPGeometry`、`Synthesis/FeasibilityQP`、`Feasibility/Recursive` |
| `Synthesis/DirectResidual` | 已实现直接残差、区间收缩、逐点与整段可行性判据 | `Synthesis/HighOrderFeasibility` |
| `Optimization/RelaxedInterval` | 已实现带偏移与尺度的松弛区间 QP、最优解存在性及唯一性 | `Optimization/QuadraticProgram`、`Constraints/InputGeometry`、`Optimization/QuadraticCost` |
| `Learning/Online` | 已实现 SP1、幂增益及有限采样执行 | `Synthesis/HOCBFQPGeometry`、`Synthesis/HeldSafety` |
| `Learning/Activation` | 已实现首次激活、离线评分与标签转移 | 仅 Mathlib |
| `Learning/GuidedStep` | 已实现参数流、方向 LP 与短步性质 | `Foundations/Comparison`、`Constraints/InputGeometry` |
| `Learning/ParameterSearch` | 已实现参数估计接口与受检的有限轮 FGO | `Learning/Activation`、`Learning/GuidedStep` |
| `Learning/Replay` | 已实现在线执行与搜索结果之间的连接 | `Learning/Online`、`Learning/ParameterSearch` |
| `Feasibility/Forward` | 已实现定义 5.2、初态覆盖、前向完备性与 OCP 重启 | `Invariance/Basic`、`OptimalControl/Problem` |
| `Learning/StateLabels` | 已实现定义 5.1、特征、前缀和逐障碍状态标签 | `Learning/Online` |
| `Learning/CertifiedRegion` | 已实现式 (5.20)–(5.21)、分类区域包含关系与定理 5.1 条件版 | `Feasibility/Forward`、`HOCBF/ForwardInvariance`、`Learning/StateLabels` |
| `Learning/AugmentedQP` | 已实现两类硬行的联合决策、代价与保持段后继 | `Learning/CertifiedRegion` |
| `Learning/FeedbackTraining` | 已实现图 5.5 的筛选、数据、替换与停止 | 仅 Mathlib |
| `Learning/FeedbackReplay` | 已实现训练标签与实际 QP 执行之间的联系 | `Learning/AugmentedQP`、`Learning/FeedbackTraining` |
| `Learning/Generalization` | 已实现有限覆盖与平移标签迁移 | `Learning/StateLabels` |
| `Learning/Horizon` | 已实现复合障碍的初态比较、完整保持段、静止最优解与目标触达条件 | `Dynamics/ConstantInput`、`Learning/FeedbackReplay` |
| `Learning/ReplayChoice` | 已实现规则下的回放、记录唯一性与判定存在条件 | `Learning/Horizon` |
| `Learning/RegularDepth` | 已实现规则障碍的单步判定、失效条件及负记录判据 | `Learning/ReplayChoice` |
| `Learning/StoppingRate` | 已实现调用总数界、样本失败率、停止阈值和当前模型条件 | `Learning/FeedbackReplay` |
| `Learning/AugmentedHold` | 已实现双重保持裕量、增广窗口安全与有限步存在性 | `Learning/ReplayChoice` |
| `Learning/ScoreDerivative` | 已实现局部真实评分、网格首触和精确搜索斜率 | `Learning/Replay` |
| `Learning/TransverseEvent` | 已实现紧前缀排除、横截事件与真实评分的导数 | `Learning/Activation` |
| `Learning/ReplayDiagnosis` | 已实现合法前缀、必要 QP 无解及回放诊断 | `Learning/Replay` |
| `Learning/ScoreEvidence` | 已实现采样评分、最优保持段见证与固定罚权比较 | `Learning/ReplayDiagnosis` |
| `Learning/SearchPriority` | 已实现算法 1 实测估计、严格停止与盒回退 | `Learning/ParameterSearch` |
| `Learning/PowerSmooth` | 已实现带符号幂的零点阈值与高阶光滑条件 | `Learning/Online` |
| `Learning/PowerChain` | 已实现递推层光滑性与沿解的正则证书 | `Learning/PowerSmooth` |
| `Learning/RowDerivative` | 已实现末行真实变化率及零阶排除 | `Learning/CertifiedRegion` |
| `Feasibility/Existence` | 已实现从域内解存在到逐时可重启的等价判据 | `Dynamics/Continuation`、`Feasibility/Forward` |
| `Learning/GlobalRestarts` | 已实现有解条件下的定理 5.1 与局部解段构造 | `Feasibility/Existence`、`Learning/CertifiedRegion` |
| `Learning/ClosedRegion` | 已实现正则分数可微性与精确接受域闭性 | `Learning/CertifiedRegion` |
| `Learning/ContinuousLabels` | 已实现特征闭包判据与恒等特征相对闭性判据 | `Learning/StateLabels` |
| `OptimalControl/Conjunction` | 已实现有限物理行的等价 C¹ 编码及零导数 | 仅 Mathlib |
| `Feasibility/Family` | 已实现共同计划、时移及固定时域重启 | `Feasibility/Existence` |
| `Feasibility/RowBridge` | 已实现标量 OCP、分段执行与多行计划间的等价条件 | `Feasibility/Family`、`OptimalControl/Conjunction`、`OptimalControl/PiecewiseClassical` |
| `Learning/FeedbackGuarantee` | 已实现两轮首停、实际替换与单步样本保证 | `Learning/StoppingRate` |
| `Learning/AugmentedMargin` | 已实现共同输入余量、增广可行域闭性与覆盖推广 | `Learning/AugmentedQP`、`Learning/Generalization` |
| `Learning/FeedbackTranslation` | 已实现初筛、原可行域内学习行判据与全部增广最优决策的平移 | `Learning/FeedbackReplay`、`Learning/Generalization` |
| `Learning/TranslatedReplay` | 已实现最优前缀、选解规则、首次失败及批次的双向平移 | `Learning/FeedbackTranslation`、`Learning/ReplayChoice` |

### 5　自适应和事件触发

| 目标文件 | 职责 | 项目内直接依赖 |
|---|---|---|
| `Adaptive/WeightedChain` | 已实现零权、时变权重与闭段递推保持 | `Foundations/Nonnegative` |
| `Adaptive/PACBF` | 已实现联合决策、展开核验、辅助初值、增广安全与物理投影 | `Adaptive/WeightedChain`、`Dynamics/Augmentation`、`HOCBF/ForwardInvariance` |
| `Adaptive/WeightSelection` | 已实现带权严格比较、最小罚权与连续选权 | `Foundations/ClassK`、`Foundations/RelaxedBound` |
| `Adaptive/ConstantChain` | 已实现恒等增益下高阶常数选权的闭段等价式 | `Adaptive/WeightSelection` |
| `Adaptive/Strict` | 已实现指定层严格保持、物理严格安全与固定轨迹连续选权 | `Adaptive/PACBF`、`Adaptive/WeightSelection` |
| `Adaptive/Objective` | 已实现时变输入盒、两种积分问题与代价换算 | `Optimization/QuadraticProgram`、`OptimalControl/Problem` |
| `Adaptive/ObjectiveSublevel` | 已实现归一化目标连续性及两类紧子水平集 | `Adaptive/Objective` |
| `Adaptive/Tracking` | 已实现标量辅助输入界、移动目标与松弛行 | `CLF/Basic`、`HOCBF/Basic` |
| `Synthesis/AdaptiveQP` | 已实现联合决策、硬约束判据、最优解实取及其与积分问题的衔接 | `Adaptive/Objective`、`Adaptive/PACBF`、`Adaptive/Tracking` |
| `Synthesis/AdaptiveAttainment` | 已实现冻结可行集闭性、最小可行末权及最优解存在 | `Synthesis/AdaptiveQP`、`Adaptive/ObjectiveSublevel` |
| `Synthesis/AdaptiveProcess` | 已实现给定增广过程的联合解、执行行、双链保持及原问题可行性投影 | `Synthesis/AdaptiveQP` |
| `Synthesis/AdaptiveFeasibility` | 已实现两种激活与首次采样、递归可行的充要条件、实际保持段与多步延续 | `Synthesis/AdaptiveQP` |
| `Synthesis/AdaptiveRetarget` | 已实现后继覆盖、强制输入、共同可延续域与任意目标切换 | `Synthesis/AdaptiveFeasibility` |
| `Adaptive/TimedForce` | 已实现式 (6.23) 时变力盒、闭段极值和变化率裕量 | `Adaptive/Objective` |
| `Adaptive/Recovery` | 已实现恢复积分判据与有限过零时限 | 仅 Mathlib |
| `Adaptive/RobustGap` | 已实现双扰动的一阶收紧、共同决策及闭段安全 | `Adaptive/WeightedChain` |
| `Synthesis/DisturbedHold` | 已实现鲁棒冻结程序消元、策略递归与路径提取 | `Adaptive/RobustGap`、`Synthesis/AdaptiveQP` |
| `Synthesis/AdaptiveConsistency` | 已实现硬指令一致性、重建检查、可行策略守卫传递 | `Synthesis/DisturbedHold` |
| `Synthesis/AdaptiveHoldMargin` | 已实现保持裕量、主行增量、单侧损失率与闭段安全 | `Synthesis/DisturbedHold` |
| `Adaptive/RACBF` | 已实现松弛变量、双链、联合选择与展开式核查 | `Dynamics/Augmentation`、`HOCBF/ForwardInvariance` |
| `Adaptive/Relaxation` | 已实现主链及双链前向不变性、闭段安全与物理投影 | `Adaptive/RACBF` |
| `Adaptive/Existence` | 已实现 PACBF 与 RACBF 的全时安全解存在性 | `Adaptive/PACBF`、`Adaptive/Relaxation`、`Dynamics/GlobalExistence`、`Invariance/SafeExistence` |
| `Adaptive/RelaxationInput` | 已实现辅助控制消元、投影判据及非紧域实取的充分条件 | `Adaptive/RACBF` |
| `Adaptive/RelaxationTracking` | 已实现正规形下移动目标、CLF 输入退化及稳定级联 | `Adaptive/Tracking`、`CLF/Relaxed`、`Foundations/TrackingBound` |
| `Adaptive/TrackingConvergence` | 已实现误差衰减、三因子增益及四坐标收敛 | `Adaptive/RelaxationTracking` |
| `Synthesis/RelaxationQP` | 已实现时变盒、RACBF 控制对、松弛及可积过程 | `Adaptive/Objective`、`Adaptive/Relaxation`、`Adaptive/RelaxationInput`、`CLF/Basic` |
| `Synthesis/AdaptiveTracking` | 已实现两类可行过程的跟踪微分不等式 | `Synthesis/AdaptiveQP`、`Synthesis/RelaxationQP` |
| `Synthesis/RelaxationGeometry` | 已实现联合仿射表示、标量辅助紧性与最优解 | `Synthesis/RelaxationQP`、`Synthesis/HOCBFQPGeometry` |
| `Synthesis/RelaxationFeasibility` | 已实现逐行损失界、保持段安全及有限步递归 | `Synthesis/RelaxationGeometry` |
| `Synthesis/RelaxationFeedback` | 已实现单半空间投影、代价差、唯一最优决策及反馈正则性 | `Optimization/QuadraticProgram` |
| `Adaptive/RelaxationGap` | 已实现二阶双链的逐层扰动判据和实际轨迹安全 | `Adaptive/WeightedChain` |
| `Adaptive/RelaxationHold` | 已实现输入响应、辅助下界与主行上界、跨时刻联合可行判据 | `Adaptive/RelaxationGap` |
| `Adaptive/RelaxationProjection` | 已实现有界与自由辅助输入的消元、最大制动及保守性判据 | `Adaptive/RelaxationGap` |
| `Adaptive/RelaxationStep` | 已实现联合余量导数、上下界及终点重新求解的充分条件 | `Adaptive/RelaxationProjection` |
| `Adaptive/RelaxationThreshold` | 已实现双链合格域、最小余量、严格失效见证与全域冻结可行性充要条件 | `Adaptive/RelaxationProjection` |
| `Adaptive/RelaxationNoise` | 已实现平移辅助链、受扰主链和定量安全下界 | `Adaptive/RACBF`、`Foundations/Nonnegative` |
| `Synthesis/AdaptiveComparison` | 已实现物理输入投影、受限罚权及集合包含判据 | `Synthesis/AdaptiveQP`、`Synthesis/RelaxationQP` |
| `Adaptive/ComparisonTrajectory` | 已实现连续罚权、固定增益与轨迹接受条件 | `Adaptive/WeightSelection`、`HOCBF/InitialGains` |
| `Synthesis/AdaptiveBoundary` | 已实现末权系数为零时的消元、辅助输入上限及物理投影比较 | `Synthesis/AdaptiveComparison` |
| `Synthesis/AdaptiveSimulation` | 已实现两种最优执行量词与有限步迁移 | `Synthesis/AdaptiveFeasibility`、`Synthesis/RelaxationFeasibility` |
| `Synthesis/AdaptiveExecution` | 已实现实际分支覆盖、逐扰动有解、逐解检查与最优策略执行 | `Synthesis/AdaptiveSimulation`、`Synthesis/DisturbedHold` |
| `Synthesis/AdaptiveDimension` | 已实现真实决策维数及有条件的成本比较 | `Synthesis/AdaptiveQP`、`Synthesis/RelaxationGeometry` |
| `Adaptive/Hybrid` | 已实现一阶混合行的消元与安全保持 | `Adaptive/WeightedChain`、`Adaptive/WeightSelection` |
| `Robust/Bounds` | 已实现带符号的系数界、系数盒鲁棒判据与辅助变量消元 | 仅 Mathlib |
| `EventDriven/Error` | 已实现共同执行下的状态重建、误差导数及一阶 CBF 展开 | `Dynamics/ModelMatching` |
| `EventDriven/Trigger` | 已实现首次分量触界、误差界及无触界情形 | 仅 Mathlib |
| `EventDriven/Reset` | 已实现状态同步、漂移修正和切换后严格速差界 | `Dynamics/InputDegree` |
| `EventDriven/DriftHistory` | 已实现历史累计偏差、固定基准和增量更新的等价条件以及重启速差判据 | `EventDriven/Reset` |
| `EventDriven/Hold` | 已实现实际保持段监测、状态盒和重置后的整段闭界 | `EventDriven/Error`、`EventDriven/Reset`、`EventDriven/Trigger` |
| `EventDriven/Envelope` | 已实现安全搜索域、分项极值、输入重建与鲁棒行 | `EventDriven/Hold`、`Robust/Bounds` |
| `EventDriven/Extrema` | 已实现搜索域投影、非空性与紧性条件及极值存在性 | `EventDriven/Envelope` |
| `EventDriven/StrictBoundary` | 已实现严格速差界下的线性余量与零点严格进入判据 | `Invariance/TimeVarying` |
| `EventDriven/RobustRow` | 已实现分项与合并下界、等号条件及一阶鲁棒行的严格比较 | `EventDriven/Envelope`、`EventDriven/StrictBoundary` |
| `EventDriven/Safety` | 已实现定理 7.1 的单段修正版及无触界截短段安全 | `EventDriven/RobustRow` |
| `EventDriven/Program` | 已实现事件决策、可行与最优决策投影及固定时长积分比较 | `EventDriven/Envelope`、`CLF/Basic`、`Constraints/InputBox`、`Optimization/QuadraticProgram` |
| `EventDriven/ModelCLF` | 已实现模型 CLF 代数行与沿解导数的等价条件、松弛下降证书及代价二次性 | `EventDriven/Program`、`CLF/Relaxed` |
| `EventDriven/ObjectiveTransfer` | 已实现罚项差、目标排序和从冻结点或实际保持段向 OCP 迁移最优性的判据 | `EventDriven/Program`、`OptimalControl/Problem` |
| `EventDriven/RestartProgram` | 已实现换指令后的严格重启判据、闭裕量优化与单段安全 | `EventDriven/Program`、`EventDriven/Safety` |
| `EventDriven/SecondOrder` | 已实现重建输出的二阶导数、混合项与共同执行下的展开 | `EventDriven/Error` |
| `EventDriven/HighTrigger` | 已实现逐阶分量监测、首次触界与无触界时的界 | `EventDriven/Hold` |
| `EventDriven/HighJet` | 已实现逐阶误差、重建状态、安全交集与精确极值接口 | `EventDriven/Envelope` |
| `EventDriven/HighChain` | 已实现扩展状态导数、低层递推一致性及物理输出识别 | `EventDriven/HighJet` |
| `EventDriven/HighBoundary` | 已实现高阶安全交集的严格进入与逐层保持 | `Invariance/TimeVarying`、`HOCBF/Chain` |
| `EventDriven/HighExtrema` | 已实现高阶搜索域的非空性、紧性与极值存在条件 | `EventDriven/HighJet` |
| `EventDriven/HighRow` | 已实现末行展开、分项与合并下界、鲁棒行严格比较 | `EventDriven/HighJet`、`EventDriven/StrictBoundary` |
| `EventDriven/HighSafety` | 已实现定理 7.2 的单段修正版及无触界截短段安全 | `EventDriven/HighBoundary`、`EventDriven/HighChain`、`EventDriven/HighRow`、`EventDriven/HighTrigger` |
| `EventDriven/HighestTower` | 已实现各阶误差增量、规范层偏微分和局部相等判据 | `EventDriven/HighSafety` |
| `EventDriven/TowerSafety` | 已实现局部相对阶的非零判据与真实输出微分下的单段安全 | `Dynamics/DegreeBracket`、`EventDriven/HighestTower` |
| `EventDriven/HighProgram` | 已实现高阶事件决策的可行性与最优解存在判据 | `EventDriven/HighJet`、`EventDriven/Program` |
| `EventDriven/HighUniform` | 已实现独立监测盒、消项等价条件及从冻结可行对到高阶安全的证明 | `EventDriven/HighProgram`、`EventDriven/HighSafety` |
| `EventDriven/HighFamily` | 已实现随指令选层的搜索域、共同界与相应的冻结决策和保持段安全 | `EventDriven/HighUniform` |
| `EventDriven/Dwell` | 已实现逐分量裕量与增长界、驻留时间及覆盖条件 | `EventDriven/HighTrigger`、`SampledData/Schedule` |
| `EventDriven/RateDwell` | 已实现事件 2 的空间与时间界、非零初始速差和各触发面共同驻留预算 | `EventDriven/Dwell`、`EventDriven/Hold` |
| `EventDriven/SampleGuard` | 已实现标量提前阈值、三类监测量与一阶单段安全接口 | `EventDriven/Safety` |
| `EventDriven/SampleWindow` | 已实现区间不确定性判据、有限检查序列、短段与切换读数条件 | `EventDriven/SampleGuard`、`EventDriven/RateDwell`、`SampledData/IntervalSafety` |
| `EventDriven/Coverage` | 已实现有限前缀、目标时域与永久保持的拼接原则 | `EventDriven/Trigger`、`SampledData/IntervalSafety` |
| `EventDriven/LowSequence` | 已实现一阶多段安全与无后继分支 | `EventDriven/Coverage`、`EventDriven/Safety` |
| `EventDriven/Restart` | 已实现高阶重置后的初值条件 | `EventDriven/HighSafety`、`EventDriven/Reset` |
| `EventDriven/HighPiece` | 已实现高阶单段执行与重启接口 | `EventDriven/Restart` |
| `EventDriven/HighSequence` | 已实现高阶多段安全与无后继分支 | `EventDriven/Coverage`、`EventDriven/HighPiece` |
| `EventDriven/Execution` | 已实现时钟发散的等价判据、全时物理解与从后继关系构造执行 | `EventDriven/Dwell`、`SampledData/IntervalSafety` |
| `EventDriven/FullSafety` | 已实现一阶事件后继构造和一阶、高阶分段解的全时安全条件 | `EventDriven/Execution`、`EventDriven/LowSequence`、`EventDriven/HighSequence` |
| `EventDriven/SignEvent` | 已实现三值符号变化、严格异号、触零的等价条件与时间下界 | `EventDriven/Trigger` |
| `EventDriven/PairDomain` | 已实现式 (7.32) 的成对域、共享样本与紧性条件 | `EventDriven/Extrema` |
| `EventDriven/JointControl` | 已实现共同指令的鲁棒行、两端辅助约束与标量充要条件 | `EventDriven/PairDomain`、`EventDriven/RobustRow`、`Constraints/JointFeasibility` |
| `EventDriven/Race` | 已实现全局首个时刻、提前截断、触发原因与共同时间覆盖 | `EventDriven/Dwell` |
| `EventDriven/Seven` | 已实现七类事件、有限族首次时刻与一阶和高阶驻留判据 | `EventDriven/Race`、`EventDriven/SignEvent` |
| `EventDriven/MultiSafety` | 已实现一阶与高阶共同保持段及多段安全的条件版 | `EventDriven/Race`、`EventDriven/LowSequence`、`EventDriven/HighSequence` |
| `EventDriven/Network` | 已实现自车偏导列的识别及同一自车七类事件的全时安全 | `EventDriven/MultiSafety`、`EventDriven/Seven` |
| `EventDriven/SignBand` | 已实现带内外监测、首次触边、重启、输入项下界及驻留裕量 | `EventDriven/Seven` |
| `EventDriven/SignSafety` | 已实现逐段选择列、空族、永久静默及两种监测方案的一阶安全与时间覆盖 | `EventDriven/Network`、`EventDriven/SignBand` |
| `EventDriven/Compatibility` | 已实现共同自车重构、分量一致和给定向量场的相容性判据 | `Dynamics/Trajectory` |
| `EventDriven/PairColumn` | 已实现投影后完整列与自车列之差、消去判据和相对坐标公式 | `EventDriven/HighJet` |
| `EventDriven/HighNetwork` | 已实现逐对高阶监测、共同投影安全和相对坐标的动力学相容判据 | `EventDriven/Compatibility`、`EventDriven/MultiSafety`、`EventDriven/Seven` |
| `EventDriven/HighPair` | 已实现共用自车监测、直接成对状态和完整控制列的高阶七类事件安全 | `EventDriven/HighNetwork`、`EventDriven/PairColumn` |
| `EventDriven/GapRow` | 已实现两阶车距导数、时变偏移修正和闭段比较 | `Foundations/Comparison` |
| `EventDriven/GapReset` | 已实现两通道补偿、历史残差与换力判据 | `EventDriven/Reset` |
| `EventDriven/GapProgram` | 已实现全盒最坏速度、精确力界和唯一最优性 | `EventDriven/GapRow`、`Optimization/RelaxedInterval` |
| `EventDriven/GapHold` | 已实现传感器裕量、真实两层安全与有限步递归可行性 | `EventDriven/GapProgram`、`EventDriven/Coverage` |
| `EventDriven/GapMargin` | 已实现闭窗口二次规划、取优、修正制动预算与重启裕量 | `EventDriven/GapHold`、`EventDriven/GapReset` |
| `EventDriven/GapContinuation` | 已实现保持段增长界、相邻实际换力与递归可行性 | `EventDriven/GapMargin` |
| `EventDriven/GapRegular` | 已实现连续路径、段内速率导数、通道增长界及采样证书 | `EventDriven/GapHold` |
| `EventDriven/GapJump` | 已实现切换第一层跳量、精确传递阈值和保持段末指数下界 | `EventDriven/GapRow`、`Foundations/RelaxedBound` |
| `EventDriven/GapResample` | 已实现右侧重采样、误差跳量分解及新力裕量 | `EventDriven/GapMargin` |
| `EventDriven/GapSwitch` | 已实现两侧速率的有限段递归可行性和预估跳量预算 | `EventDriven/GapContinuation`、`EventDriven/GapJump` |
| `EventDriven/GapPositive` | 已实现正速盒判据、阻力替换与真实正速的两种证书 | `EventDriven/GapHold` |
| `EventDriven/GapInfimum` | 已实现跨零速度项的下确界与最小点存在判据 | `EventDriven/GapProgram` |
| `EventDriven/GapFloor` | 已实现独立盒速度项下界与鲁棒行下界的等价式 | `EventDriven/GapProgram` |
| `EventDriven/GapFloorProgram` | 已实现无需最小点的力约束、最优性、保持安全和接口兼容 | `EventDriven/GapFloor`、`EventDriven/GapHold` |
| `EventDriven/GapRest` | 已实现含初始右导数的零速标量及二维经典解存在判据 | `Dynamics/Trajectory` |

### 6　分层最优控制与恢复

本组已实现。`Recovery/Recursion` 将[固定阶段](Chapter8Coverage.md#phase8232)的上部递推链交给 `HOCBF/Chain`。`Recovery/Authority` 单独处理[受限输入与扰动投影](Chapter8Coverage.md#authority8232)，使分段恢复定理也能用于直接提供实际导数链的轨迹。`Recovery/Deadline` 不依赖优化器，可直接用于给定的标量轨迹。[恢复执行](Chapter8Coverage.md#executed8231)再把 OCBF 的标称增长与实际导数联系起来。标量微分不等式的估计位于 `CLF/MovingError`，仅依赖基础层。第 2 章 `OCP` 固定时域，只按输入范数计算运行代价。第 8 章 `FreeOCP` 复用控制仿射系统、输入盒和经典解定义，直接比较不同终时的过程，允许代价依赖状态、输入和时间。规划和执行共用 `Plan`。执行可行性检查给定的约束行，物理安全通过单独的沿解证书推出。参见[比较域](Chapter8Coverage.md#planning)和[执行条件](Chapter8Coverage.md#execution)。

| 目标文件 | 职责 | 项目内直接依赖 |
|---|---|---|
| `OptimalControl/Reference` | 第 8.1 节。候选过程自身携带终时，分开定义硬目标、软罚项、有效域、最优性及尺度 | `OptimalControl/Problem` |
| `OptimalControl/FreePlanning` | 同域和跨域比较、软硬最优性、可达代价值集与必要条件筛选 | `OptimalControl/Reference` |
| `OptimalControl/Normalization` | 上确界存在、正比例缩放与变尺度下的最优集等价判据 | `OptimalControl/Reference` |
| `OptimalControl/ReferenceTracking` | 给定参考和受扰解上的跟踪目标，复用高阶安全证书与平方积分 | `OptimalControl/Reference`、`HOCBF/AlongSolution`、`OptimalControl/SquaredEffort` |
| `OptimalControl/Hamiltonian` | 式 (8.9)、(8.11)–(8.14)。线性模型、对偶协态、极值方程及其偏导展开 | `OptimalControl/Reference` |
| `OptimalControl/HamiltonianRows` | 式 (8.10)。五组约束及互补乘子、增广哈密顿函数及其偏导 | `OptimalControl/Hamiltonian` |
| `OptimalControl/PlanningTransfer` | 同模型放松、不同模型保序映射、可达终时与最优值、凸性充分判据 | `OptimalControl/Reference` |
| `OptimalControl/TimeVariation` | 终时局部最优、固定时域比较及沿双侧可行族的一阶必要条件 | `OptimalControl/FreePlanning` |
| `OptimalControl/QuadraticTrip` | 单位位移模型、任意有效过程的积分下界与全段等号条件 | `OptimalControl/TimeVariation` |
| `OptimalControl/TripStationarity` | 终时最优值及其导数、内点横截条件、常协态与控制驻值的必要性 | `OptimalControl/Hamiltonian`、`OptimalControl/PlanningTransfer`、`OptimalControl/QuadraticTrip` |
| `OptimalControl/TripBoundary` | 右侧终时变分、上界乘子与含饱和弧的增广极值条件 | `OptimalControl/TripStationarity`、`OptimalControl/HamiltonianRows` |
| `OptimalControl/PhysicalTracking` | 式 (8.15)–(8.16)。受扰解、物理可行与最优，分析不同竞争域的迁移 | `OptimalControl/ReferenceTracking` |
| `OptimalControl/FeedbackReference` | 式 (8.17)–(8.22)。指数、比值和、加性映射及一致性修正 | 仅 Mathlib |
| `OptimalControl/TrackingDerivative` | 反馈参考的时空链式法则、误差的控制系数与扰动投影 | `Dynamics/TotalDerivative` |
| `OptimalControl/SoftTracking` | 式 (8.20)、(8.23)。从实际解和软行推出有限前缀的误差界 | `OptimalControl/PhysicalTracking`、`OptimalControl/TrackingDerivative`、`CLF/MovingError` |
| `HOCBF/Disturbed` | 实际扰动在高阶各层的投影、闭球预算及沿解比较 | `HOCBF/Basic`、`Foundations/Nonnegative` |
| `OptimalControl/HardRows` | 式 (8.24)–(8.26)。统一安全行与状态上下界，核查展开条件 | `OptimalControl/PhysicalTracking`、`Feasibility/Penalty` |
| `OptimalControl/HardSafety` | 从实际执行、初值及受扰硬约束推出物理可行性 | `OptimalControl/HardRows`、`HOCBF/Disturbed` |
| `OptimalControl/ScalarIntersection` | 有界标量的仿射行消元与预算充要条件 | 仅 Mathlib |
| `OptimalControl/HardFeasibility` | 末行系数与三族标量约束的共同可行性 | `OptimalControl/HardRows`、`OptimalControl/ScalarIntersection` |
| `Synthesis/OCBF` | 组装共同决策与联合约束，判定自由松弛下的可行性 | `OptimalControl/HardSafety`、`OptimalControl/HardFeasibility`、`OptimalControl/SoftTracking`、`Synthesis/HOCBFQPGeometry` |
| `Synthesis/OCBFContinuous` | 固定终时联合积分问题、物理投影与最优性迁移 | `Synthesis/OCBF`、`OptimalControl/SquaredEffort` |
| `Synthesis/OCBFGeometry` | 矩阵行、松弛消元、取到性、唯一性及末层调参 | `Synthesis/OCBF`、`Constraints/InputGeometry`、`Optimization/QuadraticCost` |
| `Synthesis/OCBFHold` | 真实保持裕量、后继见证与有限步受扰安全 | `Synthesis/OCBF`、`Synthesis/HeldSafety`、`CBF/HalfOpen` |
| `Recovery/Robust` | 一阶扰动的精确裕量和沿解非负性 | `HOCBF/Disturbed`、`Foundations/Nonnegative` |
| `Recovery/Deadline` | 累计判据、首次到达、严格穿越与安全切换 | `Foundations/Nonnegative` |
| `Synthesis/RecoveryQP` | 替换越界行并保留其他约束，加入增长奖励 | `Synthesis/OCBF` |
| `Synthesis/RecoveryOptimum` | 共同正速率、约化与闭下限下的最优解 | `Synthesis/RecoveryQP`、`Constraints/InputGeometry` |
| `Synthesis/RecoveryCost` | 合格恢复段与积分最优 | `Synthesis/RecoveryQP`、`Synthesis/OCBFContinuous` |
| `Synthesis/RecoveryExecution` | 从实际扰动投影到恢复期限及切换后安全 | `Recovery/Deadline`、`Recovery/Robust`、`Synthesis/RecoveryCost` |
| `Recovery/PositiveDegree` | 已实现正阶、实际导数链、式 (8.40) 的逐行选择 | `Recovery/Deadline` |
| `Recovery/Recursion` | 已实现逐时与固定递推、关键行恒等式和上部链保持 | `Recovery/PositiveDegree`、`HOCBF/Chain` |
| `Recovery/Authority` | 已实现最高层正裕量判据和受扰导数链 | `Constraints/BoxSupport`、`Dynamics/RelativeDegree`、`Recovery/PositiveDegree`、`Recovery/Robust` |
| `Recovery/Phase` | 已实现单段增长、首次到零和正目标降阶 | `Recovery/Recursion` |
| `Recovery/FiniteTime` | 已实现分段衔接、局部延续、恢复时限和恢复后安全 | `Recovery/Phase` |

### 7　应用和独立专题

| 目标文件 | 职责 | 项目内直接依赖 |
|---|---|---|
| `Applications/Traffic/Headway` | 沿车道双积分器与两种间距的相对阶 | `Dynamics/RelativeDegree` |
| `Applications/Traffic/Coordination` | 车辆队列、前车、冲突车与事件重排 | 仅 Mathlib |
| `Applications/Traffic/Scenarios` | 汇流、环岛、交叉口的组合与切换条件 | `Applications/Traffic/Headway`、`Applications/Traffic/Coordination`、`Synthesis/OCBF`、`SampledData/IntervalSafety` |
| `Specifications/TORQ` | 规则、等价类全序、违反分数和轨迹比较 | 仅 Mathlib |
| `Geometry/DiskCover` | 覆盖与成对间距推出无内部重叠，允许相切 | 仅 Mathlib |
| `Applications/Robotics/GroundRobot` | 地面运动模型、障碍物与参数验证 | `Learning/ParameterSearch`、`HOCBF/ForwardInvariance` |
| `Applications/Robotics/RuleDriving` | 规则松弛顺序、硬约束及轨迹评价 | `Specifications/TORQ`、`Geometry/DiskCover`、`Synthesis/HOCBFQP`、`CLF/Relaxed` |
| `Applications/Robotics/Quadrotor` | 模型域、相对阶、障碍物坐标与安全结论 | `Synthesis/HOCBFQP`、`HOCBF/ForwardInvariance` |

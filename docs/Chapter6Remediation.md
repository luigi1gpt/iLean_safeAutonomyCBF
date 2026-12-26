# 第 6 章只读审查整改台账

[审查报告](第6章_自适应控制障碍函数理论库只读审查报告_92558e0.pdf) · [逐式核查](Chapter6Coverage.md) · [路线 10](BookMap.md#step-10) · [P1-01 验收](#p1-01) · [P1-02 验收](#p1-02) · [P1-03 验收](#p1-03) · [P1-04 验收](#p1-04) · [四项联合验收](#p1-checkpoint)

**基线与范围**　稳定版为 [v0.5.0](Release.md#v0-5-0)。报告审查 [92558e0](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/92558e0fd4f3ea4f9e3cb9186964fb4f3c573caa)，[PR #61](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/61) 仅增加该 PDF。[分支验证](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/51808364664)、[合并请求验证](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/51808412531)和[主分支验证](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/51810973011)均通过。整改从主分支检查点 [9e1fa50](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/9e1fa503ff2dff692b8a5bf6f766ee597d7d0dfc) 开始。这三次运行只覆盖审查检查点，后续代码按下方记录单独验收。

| 等级 | 完成 / 总数 | 内容 |
| --- | --- | --- |
| P0 | 0 / 0 | 初审未发现阻断性问题。 |
| P1 | 4 / 4 | 检验域、采样激活及两类自适应控制的保持检验均已完成。 |
| P2 | 0 / 10 | 涉及物理安全投影、解存在、跟踪、输入、正则性、扰动分支与后继可行性。 |
| P3 | 0 / 3 | 涉及图例、公式与引用、反例链接检查。 |
| **合计** | **4 / 17** | 与本章八项形式化进度分别统计。 |

<a id="p1-01"></a>

## P1-01 · 定义 6.1 的检验域与例 6.2

**结论**　审查报告第 9 页的负罚权见证成立。固定恒等增益时，例 6.2 可以在主链与辅助链共同合格的集合上建立证书。若把检验扩至整个主链交集，原增益不再适用。允许改选第一主增益后，同一系统仍能满足存在型定义。库保留原定义、原定理及其调用方式。

| 验收步骤 | 可复核证据 |
| --- | --- |
| 1. 核对域与量词 | [主链域与辅助合格域](Chapter6Coverage.md#pacbf-safe-domain)保持同一决策集合，每个时刻均检验每个非负末权。原 `IsPACBFWith` 与允许选取增益的 `IsPACBF` 保持不变。 |
| 2. 另设受限域证书 | [`IsPACBFOnSafeWith`](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L117) 要求所有辅助低层合格。[PACBF-082](TheoremIndex.md#pacbf-082) 给出限制，[PACBF-083](TheoremIndex.md#pacbf-083) 给出扩展的充要条件。[一阶测试](../Tests/PACBFSafeDomain.lean)验证辅助族为空时两者等价。 |
| 3. 分离证书与执行 | [PACBF-084](TheoremIndex.md#pacbf-084) 直接从实际解和执行行下界证明安全。先保持辅助链，再保持主链。[PACBF-085](TheoremIndex.md#pacbf-085) 至 [PACBF-087](TheoremIndex.md#pacbf-087) 提供闭段、全时不变性与投影三个接口。 |
| 4. 对照真实二阶系统 | [联合导数](../Examples/PACBFSACCDomain.lean#L153)在单位末权时给出[式 (6.15)](../Examples/PACBFSACCDomain.lean#L161)，并与[控制对判据](../Examples/PACBFSACCDomain.lean#L168)衔接。[式 (6.12) 展开](../Examples/PACBFSACCDomain.lean#L178)使用相同余项与同一控制对。 |
| 5. 检验负罚权 | [反例 129](Assumptions.md#pacbf-129) 独立登记。在 $b=0,s=1,p=-3$，$u\in[-1,1]$ 时，[主行上确界](../Tests/Counterexamples/PACBFSACCDomain.lean#L43)为 $r-2$。$r=0,1$ 均失败，$r=2$ 可取 $(-1,3)$。此点在受限域外。 |
| 6. 核验边界、内部与轨迹 | [统一见证](../Examples/PACBFSACCDomain.lean#L243) $(u,\nu)=(\ell,p^2)$ 同时覆盖 $b=0$ 和 $b>0$。[受限证书成立当且仅当](../Examples/PACBFSACCDomain.lean#L269) $\ell\le h_u$ 且 $\ell\le0$，其中 $[\ell,h_u]$ 是加速度区间。[实际安全轨迹](../Examples/PACBFSACCDomain.lean#L318)则执行 $(0,1)$，从 $p=0$ 的边界进入内部。 |
| 7. 检验增益量词 | 保持其他增益为恒等函数，若第一主增益 $g$ 是全局 $C^1$ 且在非负半轴为 Class K，在上述输入条件和无额外辅助输入上界时，[主链全域证书等价于](../Examples/PACBFSACCAlternative.lean#L115) $g'(0)=0$。[具体增益](../Examples/PACBFSACCAlternative.lean#L137) $2x^3/(1+x^2)$ 给出存在型正例。 |
| 8. 独立复用与回归 | [下游调用](LibraryUsage.md#pacbf-safe-domain)另建物理二阶系统、辅助积分器与有限输入盒，验证受限证书、宽域失败、实际轨迹和物理投影。[原参数对照](../Tests/PACBFSACCAlternative.lean)同时检查存在型正例和固定增益反例。 |

**适用范围**　负罚权只用于检验宽域量词。受限域上的逐点共同输入不保证某条反馈可全时执行。沿解安全证明要求完整初值、动力学及整段同一控制对的执行证据，不能先假定轨迹始终安全。改变增益会改变主链交集，不能据此断言旧增益在原域上可行。

### 本地复验

- `lake --no-cache build`、`lake --no-cache build Checks` 和 `lake --no-cache test` 均通过。公理审查覆盖 579 个模块、13,844 项声明（含自动生成项）。总入口、索引与历史核对通过，原有 1,057 条定理与引理的类型指纹不变，新登记 6 条，第 6 章累计 180 条。
- `lake -d integration/Downstream --keep-toolchain --no-cache build` 使用本地路径依赖，45 个下游模块均构建通过。稳定版标签不含第 6 章。
- `lean --run scripts/Roadmap.lean --check` 通过。全书路线仍为 11 / 15，本章形式化仍为 8 / 8。整改不新增理论路线项，Lake 版本保持 `0.5.0`。
- Lean 内核重放逐项核对模块名，主库含总入口 183 个、示例 105 个、测试 291 个、独立下游 45 个，共 624 个。以全部构建完成后的重放结果为准。较早一次重放与重编译重叠，当时 `Tests.Robot` 未找到 `Examples/SingleIntegrator.olean`。构建结束后该模块单独重放和测试组全量重放均通过。
- 文档与依赖检查覆盖 19 份文档、13,402 个本地链接、4,883 处 Lean 行引用和 283 条项目内直接依赖，9 组故障测试通过。

<a id="p1-02"></a>

## P1-02 · 两种激活与定理 6.3 的采样可行性

**结论**　审查报告第 10 页的候选成立，独立登记为[反例 130](Assumptions.md#pacbf-130)。一阶系统在同一个采样点首次满足执行行与上确界两种激活，仍无法保证下一次求解可行。另有积分器在不激活时任意有限步递归可行。两者合起来说明，在这里讨论的采样语义下，提前激活既非充分条件，也非必要条件。

| 验收步骤 | 结果与证据 |
| --- | --- |
| 1. 复核原书与反例 122 | 书页 82–83、式 (6.11)–(6.12) 与定理 6.3。[反例 122](Assumptions.md#pacbf-122) 的书式上确界为正无穷，不能作为上确界取零的证据。原登记保留。 |
| 2. 分开定义两种激活 | [PACBF-088–092](Chapter6Coverage.md#sampled-activation) 区分采样序号与连续时间、执行行与原书决策域。证明固定末权下，两种读法相差是否存在严格正的竞争行。 |
| 3. 建模与目标标定 | [系统和证书](../Examples/PACBFSampledModel.lean)取一阶、零维辅助块与欧氏二维物理输入。原书展开式和联合导数相符。验证[努力尺度](../Examples/PACBFSampledQP.lean#L39)为 2、[归一化目标](../Examples/PACBFSampledQP.lean#L55)及[完整可行域](../Examples/PACBFSampledQP.lean#L164)。 |
| 4. 验证唯一最优 | 第 0、1 秒的[唯一最优选择](../Tests/Counterexamples/PACBFSampled.lean#L100)均为零输入、末权 4，代价为零。[保持解唯一](../Examples/PACBFSampledPaths.lean#L48)，不存在改选同价最优解或其他保持解来避免失败的可能。 |
| 5. 核对时间量词 | [首次采样取等](../Tests/Counterexamples/PACBFSampled.lean#L76)均为第 1 秒。[连续时间](../Tests/Counterexamples/PACBFSampled.lean#L64)实际行首次取等为 $1/4$ 秒，上确界首次取等为第 1 秒。同一初态另有控制保持 $x=1$，[物理可行前缀](../Examples/PACBFSampledPaths.lean#L154)覆盖三秒实验。 |
| 6. 确认后继失效 | [总命题](../Tests/Counterexamples/PACBFSampled.lean#L174)证明从初态一步成立、两步失败。第 2 秒主行上确界为 $-3-r$，任意非负末权均无解。自激活状态执行原最优命令，[任意正保持时长](../Tests/Counterexamples/PACBFSampled.lean#L114)都会失败。 |
| 7. 补充条件与修正 | [PACBF-093–096](Chapter6Coverage.md#sampled-recursion) 给出一步与有限步充要条件及实际执行的充分条件。在本例激活点，[后继可行](../Examples/PACBFSampledBoundary.lean#L131)和[闭段安全执行](../Examples/PACBFSampledBoundary.lean#L146)各自等价于 $u_2=-1$。只加该限制后[唯一最优解](../Examples/PACBFSampledBoundary.lean#L208)为 $(0,-1,4)$，新最小值为 $1/4$。仅在第 1 秒的激活状态增加这一限制，[从原初态可递归执行任意有限步](../Examples/PACBFSampledContinuation.lean#L97)。 |
| 8. 正例、下游与回归 | [真实积分器](../Tests/PACBFSampledHold.lean#L121)调用多步充分条件。[独立下游](LibraryUsage.md#pacbf-sampled)使用非空辅助行和两个不同的输入域，证明首次激活序号可不同，并对同一冻结程序验证两种转移的相反结论。 |

**适用边界**　沿反例 130 的最优轨迹，实际行在 $(1/4,1)$ 为负，不能据此否定逐时施加约束的连续版本。该例没有动态辅助块。下游离散示例不提供相对阶大于一的连续系统反例。一步判据只涉及激活点。修正后能多步延续，另用了本例在后续边界上的原可行域和保持解唯一性。一般多步结论另需最优解实取、真实运行存在和全部后继的可行性。

### P1-02 本地复验

- 以 `9e1fa50` 为基线。P1-01 的 7 个 Lean 文件与开始前逐字节一致，索引历史和章节登记保留原前缀，追加 PACBF-088–096。第 6 章现有 189 条公开定理与引理，编号反例累计 130 个。
- `lake --no-cache build`、`lake --no-cache build Checks`、`lake --no-cache test` 全部通过。公理审查覆盖 586 个模块、14,089 项声明（含自动生成项）。1,072 条公开定理与引理均通过索引、总入口与历史核对。
- `lake -d integration/Downstream --keep-toolchain --no-cache build` 通过，使用本地路径依赖。按模块名核对 Lean 内核重放清单，主库含总入口 183 个、示例 110 个、测试 293 个、独立下游 46 个，共 632 个，无遗漏或重复。
- 路线核查与 9 组文档故障测试通过。19 份文档中的 13,545 个本地链接、4,954 处 Lean 行引用及 283 条项目内直接依赖均通过检查。全书进度仍为 11 / 15，本章形式化 8 / 8、整改 2 / 17。Lake 版本保持 `0.5.0`。

<a id="p1-03"></a>

## P1-03 · 一倍扰动下的 PACBF 最优命令与备用反馈

**结论**　[审查报告第 11 页](第6章_自适应控制障碍函数理论库只读审查报告_92558e0.pdf#page=11)提出的候选反例成立，已独立登记为[反例 131](Assumptions.md#pacbf-131)。在指定初态，保持唯一最优命令会让鲁棒主行立即失效。预留 $1/4$ 后，唯一最优命令满足首段保证。另有从初态直接启用的备用反馈，能在同一扰动集合下安全执行任意有限步。

| 验收步骤 | 可复核证据 |
| --- | --- |
| 1. 原书与审查基线 | 对照印刷第 83–87 页、式 (6.23) 与图 6.4。[初态](../Examples/PACBFForce.lean#L24)为 $(20,100)$，采样段长 $0.1$ s。使用固定制动系数 $0.23$ 与驱动系数 $0.4$，力盒在首段不变。 |
| 2. 鲁棒行与目标 | [库内冻结模型](../Examples/PACBFHoldData.lean#L30)使用 $\rho=2,\sigma=0.45,\eta=e^{-12}$，两项自由松弛和共同正分母。$u,\nu,r$ 保持，[第一罚权](../Examples/PACBFHoldRow.lean#L23)随时间演化。 |
| 3. 约束消元 | [软行](../Examples/PACBFHoldOptimum.lean#L43)给出 $\delta_p\ge0,\ \delta_v\ge160-8a$。[主行](../Examples/PACBFHoldOptimum.lean#L29)给出 $90\nu\ge a+1.261-0.89r+m$。保留辅助输入条件并验证下界可达。 |
| 4. 唯一最优 | [目标差分解](../Examples/PACBFHoldOptimum.lean#L77)和[等号条件](../Examples/PACBFHoldOptimum.lean#L88)适用于任意非负裕量。原解 $u_*=6474.6$ N、$r_*=1+1.78\eta/90$，原主行恰取零。 |
| 5. 受扰物理解 | 在全段连续有界扰动下[证明存在](../Examples/PACBFHoldFlow.lean#L144)和[段内唯一](../Examples/PACBFHoldFlow.lean#L160)，并给出速度、车距及加速度界。 |
| 6. 验证与登记 | 对 $(w,e)=(-2,0.45)$，[右导数](../Examples/PACBFHoldDerivative.lean#L80)严格介于 $-2.03$ 和 $-2.02$ 之间。[所有充分小正时刻](../Tests/Counterexamples/PACBFHold.lean#L25)固定命令均无法靠更换松弛恢复。全段 $b\ge89.1$ m、$H\ge0.37$，各时刻重选仍可行。 |
| 7. 修正与备用策略 | [PACBF-097–101](Chapter6Coverage.md#hold-margin) 给出保持判据。[首段的最小裕量](../Examples/PACBFHoldThreshold.lean#L98)严格为正且不超过 $225/971$。初始预留 $1/4$ 时[首段原主行至少为 $71/3600$](../Tests/PACBFHoldReserve.lean#L43)。[备用反馈的全管统一裕量](../Examples/PACBFHoldBackup.lean#L97)最高为 $3963/11000$，[多步执行](../Examples/PACBFHoldBackup.lean#L121)覆盖每种允许扰动及每个解。 |
| 8. 回归和独立下游 | [正反例对照](../Tests/PACBFHoldReserve.lean#L63)核验备用反馈可行、非最优及 300 步执行。[独立下游](LibraryUsage.md#pacbf-hold)另取时变加速度和扰动，直接调用五项公开结论，验证终点恰好用尽裕量。 |

**适用边界**　证明针对本库对原书参数的明确解释。反例没有给出碰撞、下一程序无解或随机试验的失败概率。首段修正只要求原主行持续合格。备用策略的全管界不等于给定初态可达集上的最优界，也不能替代每步重复求解收紧 QP 的闭环证明。未假设首段采用最优力后仍满足备用策略的初值条件。

### P1-03 本地复验

- 开发基线 `9e1fa50`。P1-01、P1-02 的 16 个 Lean 文件与本次开始前逐字节一致。定理历史和章节登记保留原有前缀。新增 PACBF-097–101，第 6 章共 194 条公开定理与引理，全库 1,077 条，累计 131 个编号反例。
- `lake --no-cache build`、`lake --no-cache build Checks` 和 `lake --no-cache test` 均通过。公理审查覆盖 597 个模块、14,283 项声明（含自动生成项）。索引、总入口与历史登记一致。
- 独立下游通过 `lake -d integration/Downstream --keep-toolchain --no-cache build`，使用本地路径依赖。项目版本仍为 `0.5.0`。四项 P1 完成后统一同步 GitHub。
- 全书路线核查通过，进度 11 / 15，本章原有形式化工作 8 / 8、整改 3 / 17。文档检查覆盖 19 份文件、13,667 个本地链接、5,014 处 Lean 行引用和 284 条项目内直接依赖，9 组故障测试通过。
- 逐一核对 Lean 内核重放模块名，主库含总入口 184 个、示例 118 个、测试 295 个、独立下游 47 个，共 644 个不同模块，均通过。新增临界裕量测试在最后一次构建后另行重放通过。

<a id="p1-04"></a>

## P1-04 · RACBF 最优输入的辅助硬行与整段联合可行性

**结论**　[审查报告第 12 页](第6章_自适应控制障碍函数理论库只读审查报告_92558e0.pdf#page=12)中的候选反例成立，独立登记为[反例 132](Assumptions.md#racbf-132)。原最优输入对保持后，辅助硬行在每个正时刻均失效。只收紧辅助行可以让主行失效。双裕量修正给出首段保证，另一条备用反馈给出多步保证。

| 验收步骤 | 可复核证据 |
| --- | --- |
| 1. 核查原书与审查范围 | 第 6.3.3 节、书页 91–94。使用[库内全幅扰动程序](../Examples/RACBFOptimalRun.lean#L38)，主增益已从 $0.1$ 修正到 $0.12$。结论未把修正命令当作图 6.10 的实际输入。 |
| 2. 核对完整冻结程序 | [原数据](../Examples/RACBFHoldData.lean#L20)为 $(20,100,3,0)$。起点 $H=0.33$，原两行要求 $\nu\ge-0.2,\ a+\nu\le-1.7832$。保留实际力盒、两松弛及完整代价。 |
| 3. 消元及唯一性 | [目标差分解](../Examples/RACBFHoldOptimum.lean#L109)证明唯一最优解为 $(-2412.18,-0.2,0,172.6656)$。同一证明覆盖[双裕量下的最优性与唯一性](../Examples/RACBFHoldOptimum.lean#L178)。 |
| 4. 实际解 | [四维解存在](../Examples/RACBFHoldFlow.lean#L117)覆盖每对允许的段内连续扰动。[辅助积分公式](../Examples/RACBFHoldFlow.lean#L57)对所有解成立。 |
| 5. 失效与终点复核 | [反例 132](../Tests/Counterexamples/RACBFHold.lean#L40)证明 $A(t)=-0.22t-0.01t^2$，更换松弛不能修复。全段物理安全，允许重选输入对时[投影裕量至少为 $0.7$](../Examples/RACBFHoldEndpoint.lean#L30)，包括终点均有最优解。 |
| 6. 辅助输入的精确下界 | 对本例首段，[辅助行整段合格](../Examples/RACBFHoldJoint.lean#L53)当且仅当 $\nu\ge-400/2221$。[RACBF-064–071](Chapter6Coverage.md#joint-hold) 给出一般的双行联合保持判据。 |
| 7. 联合修正和备用策略 | [只收紧辅助行](../Tests/RACBFHoldReserve.lean#L23)的主行右导数可为负。[双裕量正例](../Tests/RACBFHoldReserve.lean#L45)取 $0.02,0.07$，唯一最优输入对为 $(-2560.68,-0.18)$。[备用反馈](../Examples/RACBFHoldBackup.lean#L124)对两类道路有任意有限步保证。 |
| 8. 验收与复用 | [独立下游对照](LibraryUsage.md#racbf-hold)用不同的物理路径和力盒验证全部八项接口，证明逐时有解仍可能没有共同保持输入。 |

**适用边界**　双裕量修正只在起点求解一次，给出原硬约束在首个闭段成立的充分条件。主行裕量 $0.07$ 没有最小性结论。备用反馈从原初态执行，未证明其代价最优、任意切换的安全性或重复求解双裕量 QP 的多步保证。

<a id="p1-checkpoint"></a>

## 第 6 章四项 P1 联合验收

以 `9e1fa50` 为共同基线。P1-04 开始前的 29 个 Lean 文件中，28 个模块逐字节不变，总入口仅增加 `Adaptive.RelaxationHold` 的公开导入。定理历史与章节归属保留既有记录。第 6 章新增公开结果合计 28 条，累计 202 条。路线进度仍为 11 / 15，本章形式化 8 / 8、整改 4 / 17。

| 整改项 | 新增公开编号 | 独立登记 | 关键对照 |
| --- | --- | --- | --- |
| [P1-01](#p1-01) | PACBF-082–087 | [129](Assumptions.md#pacbf-129) | 主链全域与包含辅助条件的受限域 |
| [P1-02](#p1-02) | PACBF-088–096 | [130](Assumptions.md#pacbf-130) | 两种采样激活与后继不可行 |
| [P1-03](#p1-03) | PACBF-097–101 | [131](Assumptions.md#pacbf-131) | 保持主行失效，物理间距仍安全 |
| [P1-04](#p1-04) | RACBF-064–071 | [132](Assumptions.md#racbf-132) | 保持辅助行失效，终点可重选 |

- `lake --no-cache build`、`lake --no-cache build Checks`、`lake --no-cache test` 通过。公理审查覆盖 608 个模块和 14,486 项声明，含自动生成项。1,085 条公开定理与引理通过索引、总入口和历史核对。
- `lake -d integration/Downstream --keep-toolchain --no-cache build` 通过。独立项目引用本地工作区，未更改项目版本 `0.5.0`、Lean 与 Mathlib 版本或发布标签。
- Lean 内核重放清单与源码模块名逐项相符。主库含总入口 185 个、示例 126 个、测试 297 个、独立下游 48 个，共 656 个不同模块，全部通过。
- 路线和文档证据核查通过，覆盖 19 份文档、13,797 个本地链接、5,070 处 Lean 行引用及 285 条项目内直接依赖。9 组文档故障测试和 13 组离线发布检查测试通过。

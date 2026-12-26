# 第 6 章只读审查整改台账

[审查报告](第6章_自适应控制障碍函数理论库只读审查报告_92558e0.pdf) · [逐式核查](Chapter6Coverage.md) · [路线 10](BookMap.md#step-10) · [P1-01 验收](#p1-01) · [P1-02 验收](#p1-02) · [P1-03 验收](#p1-03) · [P1-04 验收](#p1-04) · [四项联合验收](#p1-checkpoint) · [P2-01 验收](#p2-01) · [P2-02 验收](#p2-02) · [P2-03 验收](#p2-03) · [三项联合验收](#p2-checkpoint) · [P2-04 验收](#p2-04) · [P2-05 验收](#p2-05) · [P2-06 验收](#p2-06) · [P2-04 至 P2-06 联合验收](#p2-feedback-checkpoint)

**基线与范围**　稳定版为 [v0.5.0](Release.md#v0-5-0)。报告审查 [92558e0](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/92558e0fd4f3ea4f9e3cb9186964fb4f3c573caa)，[PR #61](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/61) 仅增加该 PDF。[分支验证](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/51808364664)、[合并请求验证](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/51808412531)和[主分支验证](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/51810973011)均通过。整改从主分支检查点 [9e1fa50](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/9e1fa503ff2dff692b8a5bf6f766ee597d7d0dfc) 开始。这三次运行只覆盖审查检查点，后续代码按下方记录单独验收。四项 P1 经 [PR #62](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/62) 合入 [`122cc85`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/122cc8524490ce8d2ea554de1116de95c564d3fb)，[工作分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/51884929583)、[合并请求](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/51884954300)及[主分支](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/51887798062)验证均通过。P2-01 至 P2-03 在该基线上联合验收。三项经 [PR #63](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/63) 合入 [`980ebdf`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/980ebdff0214d390507e7003d2448190441834d8)。[主分支验证](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/51908250272)通过。P2-04 至 P2-06 在该检查点上[联合验收](#p2-feedback-checkpoint)。

| 等级 | 完成 / 总数 | 内容 |
| --- | --- | --- |
| P0 | 0 / 0 | 初审未发现阻断性问题。 |
| P1 | 4 / 4 | 检验域、采样激活及两类自适应控制的保持检验均已完成。 |
| P2 | 6 / 10 | 已完成物理安全投影、全时安全解存在性、持续饱和下的目标调整、内部跟踪收敛、冻结最优解存在性与最优反馈正则性。 |
| P3 | 0 / 3 | 涉及图例、公式与引用、反例链接检查。 |
| **合计** | **10 / 17** | 与本章八项形式化进度分别统计。 |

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

<a id="p2-01"></a>

## P2-01 · 从增广可行过程到物理安全过程

**范围**　基线 `122cc85`。[报告第 13 页](第6章_自适应控制障碍函数理论库只读审查报告_92558e0.pdf#page=13)要求为式 (6.16)–(6.22) 补上过程投影。新增四项公开结果，沿用原有过程定义以及反例 121 的声明和编号。

| 步骤 | 已核实的结果 |
| --- | --- |
| 1. 核对原书 | [书页 80–82](Chapter6Coverage.md#objective63)分别要求物理安全和增广执行，投影使用 `Design.horizon` 的实际约束。 |
| 2. 联合解 | [PACBF-102](TheoremIndex.md#pacbf-102) 用两路实际信号合成闭区间联合解。 |
| 3. 实际输入 | [PACBF-103](TheoremIndex.md#pacbf-103) 从同一决策取出辅助约束及实际主行。 |
| 4. 双链与物理投影 | [PACBF-104](TheoremIndex.md#pacbf-104) 保持联合安全集。[PACBF-105](TheoremIndex.md#pacbf-105) 继承物理过程的初值、解与输入界，补足全段安全。 |
| 5. 独立登记 | [反例 133](Assumptions.md#pacbf-133) 复用 [121](Assumptions.md#pacbf-121) 的轨迹。$b(0)=1$，$\psi_1(0)=-1$，实际末行恒零，增广过程可行，但 $b(2)=-e^{-2}$。 |
| 6. 下游正例 | [非空辅助通道二阶过程](LibraryUsage.md#pacbf-process)在相同设计参数下取 $v_0=0$，得到 $\psi_1(0)=1$。直接[调用投影定理](../integration/Downstream/IntegralDemo/PACBFProcess.lean#L263)得到物理可行性，两例均另验三项积分目标可积。 |
| 7. 全库回归 | 主库、测试、公理、定理索引与历史、独立下游及 Lean 内核重放分别检查。 |
| 8. 文档与路线 | 同步[原书覆盖表](Chapter6Coverage.md#pacbf-process)、[路线](BookMap.md#step-10)、[接口索引](TheoremIndex.md#pacbf-102)和[入库核查](TheoremAdmission.md)。第 6 章共 206 条公开结果。 |

**适用边界**　结论针对同一已给定的增广可行过程，不保证任意逐点选择可沿解实现，也不推导物理目标最优性。缺失主链初值可使该投影失败，仍可能存在其他安全控制。

### P2-01 本地验收记录

- `lake --no-cache build`、`lake --no-cache build Checks` 和 `lake --no-cache test` 通过。以 `122cc85` 为编号历史基线，公理检查覆盖 610 个模块和 14,536 项声明（含自动生成项）。1,089 条公开定理与引理的索引、总入口可见性及编号历史一致，反例编号覆盖 1–133。
- 独立下游项目经本地路径依赖构建。主库含入口 186 个模块、示例 126 个、测试 298 个、独立下游 49 个。四组内核重放均通过，日志与源文件清单逐项匹配，共 659 个不同模块。首次读取依赖文件遇到访问错误，另一次主库重放因内存占用过高中止，最终按双线程模式从头复验。
- 形式化路线仍为 11 / 15。19 份文档的 13,900 个本地链接、5,099 处 Lean 行引用以及 185 个专题模块的 286 条直接依赖、92 个入口导入均通过核查。9 组文档故障测试与 13 组离线发布脚本测试通过。
- 原主库模块、原测试与示例均保留。总入口仅增加 `Synthesis.AdaptiveProcess` 公开导入。验证使用 Lean 和 Mathlib `v4.37.0-rc2`，Lake 版本仍为 `0.5.0`。本项在单项验收时保留在本地，随 P2-01 至 P2-03 联合验收统一同步。

<a id="p2-02"></a>

## P2-02 · 定理 6.1 与 6.4 的全时安全解存在性

**问题**　从联合安全初值出发，障碍约束可以保证每条已有解都保持安全。若该初值没有覆盖整个未来半轴的解，这一性质仍可能成立。为此，分别证明指定反馈下的解存在性与沿解保持。

| 核查步骤 | 结果与证据 |
| --- | --- |
| 1. 原文与量词 | [书页 77–78、89](Chapter6Coverage.md#adaptive-existence) 对应定理 6.1 与 6.4。保留有限段和半轴不变性，增加同一初值、同一反馈下的存在见证。 |
| 2. 反馈与证书 | [反例 134](Assumptions.md#racbf-134) 的 $k=(0,-r)$ 全局 Lipschitz。主、辅行分别为 $x^2$ 和零，联合域为 $0\le r\le x$。闭环仅局部 Lipschitz，安全域上也无仿射增长界。 |
| 3. 有限时间逃逸 | 初态 $(2,1)$ 的[解](../Examples/RACBFEscapeFlow.lean#L46)为 $(2/(2-e^t),e^{-t})$。由[恒等式](../Examples/RACBFEscapeFlow.lean#L125)排除同一初态的任何解延至 $\log 2$。 |
| 4. 精确存在域 | [全时解](../Tests/Counterexamples/RACBFEscape.lean#L56)存在当且仅当 $x_0\le1$。[全时联合安全解](../Tests/Counterexamples/RACBFEscape.lean#L61)存在当且仅当 $0\le r_0\le x_0\le1$。若 $x_0>1$，最大前向存在时间为 $\log(x_0/(x_0-1))$，且[任意覆盖该半开段的解](../Tests/Counterexamples/RACBFEscape.lean#L94)的物理分量均趋于正无穷。 |
| 5. 延拓条件 | [DYN-027](TheoremIndex.md#dyn-027) 拼接各时间窗的局部解。由 [DYN-028](TheoremIndex.md#dyn-028) 核验[有界饱和反馈](../Tests/PACBFGrowth.lean#L74)，由 [DYN-029](TheoremIndex.md#dyn-029) 核验[反例系统在紧集内重启](../Tests/RACBFEscapeCompact.lean#L116)。 |
| 6. 安全接口与下游 | [PACBF-106](TheoremIndex.md#pacbf-106)、[RACBF-072](TheoremIndex.md#racbf-072) 接收指定初值的全时解。[PACBF-107](TheoremIndex.md#pacbf-107)、[RACBF-073](TheoremIndex.md#racbf-073) 用统一状态 Lipschitz 界与时间连续性构造解。[独立下游](LibraryUsage.md#adaptive-existence)实际调用四个接口。 |
| 7. 全库回归 | 核查增量前后的主库、示例、测试、下游、公理依赖、总入口和编号历史。反例 133 与二阶投影正例继续参加回归。 |
| 8. 文档与登记 | 更新[验收范围](Chapter6Coverage.md#adaptive-existence)、[路线](BookMap.md#step-10)、[分层与依赖](Architecture.md#modules)及[入库检查](TheoremAdmission.md)。第 6 章新增 7 条公开结果，累计 213 条。 |

**适用边界**　充要条件与精确逃逸时间针对反例 134 的固定闭环。对一般 PACBF 与 RACBF，三组条件仅给出充分保证。延拓定理不负责选择反馈，仍须核查完整初值、证书、增益符号与实际执行条件。若问题已假设前向完备，则本例不能否定带该前提的结论。

### P2-02 本地验收记录

- 以 `122cc85` 为基线保留 P2-01 本地成果。`lake --no-cache build`、`lake --no-cache build Checks` 与 `lake --no-cache test` 通过。公理检查覆盖 617 个模块、14,631 项声明（含自动生成项）。1,096 条公开定理和引理的索引、入口可见性与编号历史均通过核查。
- Lean 与 Mathlib 均为 `v4.37.0-rc2`。逐项核实反例 1–134，原有 P2-01 的三份 Lean 文件与本次开始时逐字节一致。章节归属和编号历史各追加 7 条。
- 形式化路线保持 11 / 15。19 份文档的 14,034 个本地链接、5,148 处 Lean 行引用，以及 187 个专题模块的 291 条直接依赖和 94 个入口导入均通过检查。9 组文档故障测试与 13 组离线发布脚本测试通过。
- Lean 内核重放全部通过。主库含总入口 188 个模块、示例 128 个、测试 301 个、独立下游 50 个。重放日志与源码模块名逐项匹配，共 667 个不同模块，无遗漏或重复。
- 主库总入口在 P2-01 基础上增加 `Dynamics.LocalGrowth` 和 `Adaptive.Existence`。独立下游项目使用本地路径依赖构建通过。项目版本仍为 `0.5.0`，本项随 P2-01 至 P2-03 联合验收统一同步。

<a id="p2-03"></a>

## P2-03 · 备注 6.3 的持续饱和与递归可行性

**问题**　调小目标罚权不改变同一冻结状态的硬可行性。若大目标的唯一最优输入从首次激活起始终饱和，能否保证小目标的最优执行也可以持续求解？在执行行取等的采样语义下，[反例 135](Assumptions.md#pacbf-135) 给出否定答案。

| 核查步骤 | 结果与证据 |
| --- | --- |
| 1. 量词与激活 | [备注 6.3](Chapter6Coverage.md#pacbf-retarget) 区分目标 $q$ 与决策 $r$、最优饱和与强制饱和。初态两次最优执行行均取等，另选 $u=1$ 即可排除[上确界取等](../Tests/PACBFSaturationScope.lean#L262)。 |
| 2. 系统与检验域 | [沿用反例 123](Assumptions.md#pacbf-123) 的初态、主行和代价，仅改为 $\dot y=5u-1$。静态证书采用自由输入，冻结程序另加 $[0,1]$。证明[可行、内部可行与强制饱和的精确条件](../Tests/Counterexamples/PACBFSaturation.lean#L45)。 |
| 3. 首步唯一性 | [代价差](../Examples/PACBFSaturation.lean#L175)给出两个唯一最优决策 $(0,1)$ 和 $(1/4,3/4)$，并核准目标尺度与联合初值。 |
| 4. 大目标 | $u=0$ 持续取下界，$x(t)\ge3/4$，最优代价始终为零。从零开始任意严格递增采样时刻下，由[实际解唯一性](../Tests/PACBFSaturationRecursive.lean#L30)证明[任意有限步递归可行](../Tests/PACBFSaturationRecursive.lean#L55)。 |
| 5. 小目标 | 一秒保持期间物理输出非负。执行行在正时刻失效，后继主行最大值为 $-1/2$。[一步递归失败](../Tests/PACBFSaturationRecursive.lean#L79)，而[实际连续重求解](../Tests/PACBFSaturationScope.lean#L227)短时有解，任意闭段解均有 [$T<2$](../Tests/PACBFSaturationScope.lean#L131)。 |
| 6. 补充条件 | [PACBF-108–113](Chapter6Coverage.md#pacbf-retarget) 给出最优后继判据、共同域、后继包含与强制输入的迁移条件。任意切换下的递归可行性与存在共同域等价。 |
| 7. 登记与复用 | [反例汇总](../Tests/Counterexamples/PACBFSaturation.lean#L151)与[独立下游正例](LibraryUsage.md#pacbf-retarget)验证两种结果。正例中两个目标的首个后继不同，仍可在任意有限步内任意切换。 |
| 8. 联合验收 | 保留 P2-01 与 P2-02 的源文件和登记历史，按 [P2-01 至 P2-03 联合验收](#p2-checkpoint)执行全库检查。 |

**适用边界**　大目标的最优控制始终饱和，沿途仍有内部可行输入。若采用可行性强制饱和或上确界激活的读法，本例缺少相应前提。小目标也能[沿用大目标的全时可行策略](../Tests/PACBFSaturationScope.lean#L279)，因而不能把最优执行失败扩大为不存在可行控制。两秒是排除闭段解的上界，未求连续最优执行的精确最大时长。

<a id="p2-checkpoint"></a>

## P2-01 至 P2-03 联合验收

稳定版 `v0.5.0`，整改基线 `122cc85`。三项共新增 17 条公开结果和 3 个独立编号反例。第 6 章已登记 219 条公开结果。Lean 与 Mathlib 均为 `v4.37.0-rc2`，未改版本、工具链或发布标签。

| 整改项 | 主库登记 | 反例 | 独立下游验证 |
| --- | --- | --- | --- |
| [P2-01](#p2-01) | PACBF-102–105 | [133](Assumptions.md#pacbf-133) | [二阶物理安全过程投影](LibraryUsage.md#pacbf-process) |
| [P2-02](#p2-02) | DYN-027–029、PACBF-106–107、RACBF-072–073 | [134](Assumptions.md#racbf-134) | [全时解与双链安全](LibraryUsage.md#adaptive-existence) |
| [P2-03](#p2-03) | PACBF-108–113 | [135](Assumptions.md#pacbf-135) | [目标切换、后继包含及强制输入](LibraryUsage.md#pacbf-retarget) |

- `lake --no-cache build`、`lake --no-cache build Checks`、`lake --no-cache test` 与独立下游项目构建通过。公理审计覆盖 622 个模块、14,815 项声明（含自动生成项）。1,102 条公开定理与引理的索引、总入口可见性及编号历史均通过核对，反例 1–135 各有独立条目。
- P2-01 和 P2-02 的 11 份 Lean 模块与本项开始前逐字节一致。P2-03 仅在总入口增加 `Synthesis.AdaptiveRetarget`，在两份编号记录中各追加 6 条。
- 形式化路线保持 11 / 15。19 份文档的 14,186 个本地链接、5,212 处 Lean 行引用、188 个专题模块的 292 条项目内直接依赖与 95 个入口导入均通过检查。9 组文档故障测试与 13 组离线发布检查测试通过。
- Lean 内核重放共核对 673 个不同模块，含主库及总入口 189 个、示例 129 个、测试 304 个与独立下游 51 个。首次测试重放与构建并行，日志仅包含 302 个模块。构建完成后单独重放 `Tests.CertifiedRegion` 和 `Tests.Nagumo` 均通过。合并日志后与源码模块名逐一相符，无重复或遗漏。

<a id="p2-04"></a>

## P2-04 · 跟踪误差、内部收敛与可微性

**基线**　`980ebdf`，对应审查报告第 16 页。详细推导见[跟踪误差与内部状态收敛](Chapter6Coverage.md#tracking-convergence)。新增 6 条公开结果，第 6 章累计 225 条。稳定版本仍为 `v0.5.0`。

| 验收步骤 | 结果与证据 |
| --- | --- |
| 1. 对照原式 | 对照书页 81、89–90 的式 (6.19)–(6.20) 和 (6.31)–(6.32)，分别核查末坐标误差、软行实际导数、松弛衰减和低阶动力学。 |
| 2. 构造四阶辅助块 | 以 [`block`](../Examples/PACBFTrackingFourth.lean#L38) 验证正规形、相对阶 4、[HOCBF 证书](../Examples/PACBFTrackingFourth.lean#L153)和带实际输入的末行。 |
| 3. 登记反例 136 | [四阶周期解](Assumptions.md#pacbf-136)全时满足辅助约束，末误差、平方和松弛恒零。两列时刻分别给出 6 和 4，[不存在实数极限](../Tests/Counterexamples/PACBFTrackingCycle.lean#L95)。 |
| 4. 登记反例 137 | [可积且安全的实际过程](Assumptions.md#racbf-137)在初点满足代数软行，真实右导残差却为 3，超过松弛 1。对照[误差不可微而平方光滑](../Tests/Counterexamples/RACBFNonsmooth.lean#L63)。 |
| 5. 补足沿解条件 | [PACBF-114](TheoremIndex.md#pacbf-114) 和 [RACBF-074](TheoremIndex.md#racbf-074) 给出闭段上的微分不等式。[PACBF-115](TheoremIndex.md#pacbf-115) 从全时执行、正衰减率和消失松弛推出误差趋零。三者只需平方在相应访问点可微。 |
| 6. 证明内部收敛 | [PACBF-116](TheoremIndex.md#pacbf-116) 展开三个一阶因子的系数。[PACBF-117](TheoremIndex.md#pacbf-117) 从误差趋零逐级恢复四个极限，[PACBF-118](TheoremIndex.md#pacbf-118) 从正规形的实际软行直接推出。 |
| 7. 验证正例与下游 | [正松弛趋零的四阶解](../Tests/PACBFTrackingStable.lean#L114)取重复速率 $(1,1,1)$。独立下游用[相异速率](../integration/Downstream/IntegralDemo/FourthTracking.lean#L52)和[两类实际过程](LibraryUsage.md#tracking-convergence)验证四个极限及固定轨迹上的两条最小松弛公式，并用[初始误差为 6 的全时解](../integration/Downstream/IntegralDemo/FourthTracking.lean#L133)检验实际软行。 |
| 8. 本地回归 | 核对主库、全部示例与测试、独立下游、定理历史及文档证据。见下方验收记录。 |

**适用范围**　四阶结论只覆盖该块的四个坐标。实负因子分解是一组充分条件。反例 137 检验通用误差接口的逐点推断，未否定光滑正规形或几乎处处成立的条件。

**本地验收**　主库、示例与测试构建通过。以 `980ebdf` 为历史对照，公理审计覆盖 628 个模块和 14,978 项声明（含自动生成项），1,108 条公开定理与引理全部通过索引、总入口和编号历史核验。反例 1–137 逐号检查，无重复或缺号。9 组文档故障测试、13 组离线发布检查测试及形式化路线核对通过。

- 独立下游项目以本地路径引用开发版，构建通过。两份新增调用文件直接使用全部 6 条公开定理。两条最小松弛结论和两条四阶收敛结论的公理依赖均限于 `propext`、`Classical.choice` 和 `Quot.sound`。
- Lean 内核重放通过 681 个不同模块，含主库及总入口 191 个、示例 130 个、测试 307 个、独立下游 53 个。按最终源码逐一比对，无缺漏或重复。
- 文档核验覆盖 19 份文档、14,326 个本地链接、5,261 处 Lean 行引用，以及 190 个专题模块的 295 条直接依赖与 97 个总入口导入。全书路线保持 11 / 15，第 6 章整改完成 8 / 17。本次只做本地验收。

<a id="p2-05"></a>

## P2-05 · 辅助输入方向与最小值实取

**基线**　`980ebdf`，接续 P2-04 的本地成果。复核第 6 章审查报告第 17 页与原书第 81–82 页。本项新增 PACBF-119–127，第 6 章累计 234 条公开结论。[理论推导](Chapter6Coverage.md#pacbf-attainment)和[独立调用](LibraryUsage.md#pacbf-attainment)分别给出假设及复验方式。

| 验收步骤 | 结果与证据 |
| --- | --- |
| 1. 复核原式 | 式 (6.18) 在正通道下给出下界。式 (6.21) 和式 (6.22) 的线性项均保留辅助输入的符号。原有[抽象程序](../Tests/AdaptiveFeasibility.lean#L46)只检验了可行与实取之间的逻辑关系。 |
| 2. 构造系统 | [二阶物理系统与一阶辅助系统](../Examples/PACBFOrientation.lean#L49)采用有界物理输入和 $\dot p=g\nu$。分别核验[辅助行](../Examples/PACBFOrientation.lean#L65)、[主行及展开式](../Examples/PACBFOrientation.lean#L165)。 |
| 3. 核查完整域证书 | 复用[增益与导数](../Examples/PACBFActivationGain.lean#L27)。对所有 $g\ne0$ 和 $r\ge0$，分别处理 $x=0$ 和 $x>0$，在[完整主链域](../Examples/PACBFOrientation.lean#L216)取得实际见证，并证明[递归证书](../Examples/PACBFOrientation.lean#L238)与[书式证书](../Examples/PACBFOrientation.lean#L257)。 |
| 4. 登记反例 138 | 在 `Design.point` 上验证[反例 138](Assumptions.md#pacbf-138)。取 $g=-1$、$\nu=-N$，对每个 $N\ge0$，[主行和辅助行](../Tests/Counterexamples/PACBFNegativeChannel.lean#L38)均为 $1+N$，软行取等。 |
| 5. 排除最优解 | [两个冻结目标](../Tests/Counterexamples/PACBFNegativeChannel.lean#L46)在射线上均为 $-N/4$。由无下界和 [PACBF-122](TheoremIndex.md#pacbf-122) 得到[二者都没有最优解](../Tests/Counterexamples/PACBFNegativeChannel.lean#L71)。 |
| 6. 对照方向 | [方向判据](../Tests/PACBFAttainment.lean#L92)限于该模型与冻结点。令 $\mu=-\nu$，同步改写代价时[可行代价集合不变](../Tests/PACBFAttainment.lean#L123)。在新变量上直接使用正系数改变了目标。 |
| 7. 给出充分条件与正例 | [正通道显式最优值](../Tests/PACBFAttainment.lean#L53)为 $-1/(4g)$。[PACBF-127](TheoremIndex.md#pacbf-127) 证明一般归一化冻结程序在物理域紧、辅助输入有下界及相应目标条件下可从可行性推出最优解存在。下游独立验证[正末项权重](../integration/Downstream/IntegralDemo/AdaptiveAttainment.lean#L57)及[零末项权重](../integration/Downstream/IntegralDemo/AdaptiveAttainment.lean#L189)。 |
| 8. 本地回归 | 复核 P2-04 文件、全库构建、编号历史、公理、内核重放、独立下游及文档证据。 |

**适用范围**　该负通道扩展不满足式 (6.18) 给出下界时的正系数假设。反例和显式最优值均针对冻结决策。对满足动力学的整段轨迹，积分目标的有界性和最优性需要另证。最小末权仅在时间和状态固定时对联合控制连续。

**本地验收**　P2-04 的 8 份新增 Lean 文件与本项开始前逐字节一致。总入口保留原导入，仅增加 `Synthesis.AdaptiveAttainment`。两份编号记录在 P2-04 的基础上各追加 9 条，反例 1–138 各有独立条目。稳定版本仍为 `v0.5.0`。

- `lake --no-cache build`、`lake --no-cache build Checks`、`lake --no-cache test` 和独立下游构建通过。对照 `980ebdf` 的公理审计覆盖 633 个模块、15,119 项声明（含自动生成项）。1,117 条公开定理与引理通过索引、总入口可见性和编号历史检查。下游 8 项关键结论的公理依赖均限于 `propext`、`Classical.choice`、`Quot.sound`。
- 687 个模块均通过 Lean 内核重放，含主库及总入口 193 个、示例 131 个、测试 309 个、独立下游 54 个。重放日志与源码模块清单逐项一致，无遗漏或重项。
- 文档验证覆盖 19 份文档、14,461 个本地链接、5,317 处 Lean 行引用，架构清单与 192 个专题模块、298 条项目内直接依赖及 98 个总入口导入一致。
- 9 组文档故障测试、13 组离线发布检查测试及形式化路线核对通过。全书路线保持 11 / 15，当时第 6 章整改完成 9 / 17。后续记录见[三项联合验收](#p2-feedback-checkpoint)。

<a id="p2-06"></a>

## P2-06 · 唯一最优决策与局部 Lipschitz 反馈

**基线与结论**　沿用 `980ebdf`，接续 P2-04 与 P2-05 的本地成果。第 6 章审查报告第 18 页对照原书第 89–90 页。反例 139 在整个联合安全域上具有唯一最优决策，物理输入及辅助输入在同一严格内点均不满足局部 Lipschitz 条件。[单半空间情形](Chapter6Coverage.md#racbf-feedback)给出可检验的充分条件。

| 步骤 | 验收依据 |
| --- | --- |
| 1. 核对接口 | [定理 6.4](Chapter6Coverage.md#racbf-safety)规定执行条件。[式 (6.33)](Chapter6Coverage.md#program631)的逐点求解仅使用冻结代价，反馈正则性需单独证明。 |
| 2. 核查模型与导数 | [一阶联合系统](../Examples/RACBFMoving.lean#L63)取 $\dot x=u-1,\ \dot r=\nu$。[障碍函数求导](../Examples/RACBFMoving.lean#L150)单独处理零点，导数连续且至少为 1。 |
| 3. 核对证书与初值 | [静态域证书](../Examples/RACBFMoving.lean#L172)与[严格安全初值](../Examples/RACBFMoving.lean#L187)成立。加入物理盒后，常输入 $(1,0)$ 仍在整个联合安全域满足硬行。[逐点唯一](../Tests/Counterexamples/RACBFFeedback.lean#L53)复用 [RACBF-043](TheoremIndex.md#racbf-043)。 |
| 4. 求出最优解 | 在 $x=s^2,\ r=1,\ 0\le s\le1/4$ 核对[完整冻结约束](../Examples/RACBFMoving.lean#L198)，证明[唯一解公式](../Examples/RACBFMoving.lean#L262)，包括 $s=0$。 |
| 5. 独立登记 | [反例 139](Assumptions.md#racbf-139) 的两个输入变化均至少为 $s/6$。在[任意相对邻域](../Tests/Counterexamples/RACBFFeedback.lean#L130)排除所有 Lipschitz 常数，并证明[最优选择确实存在](../Tests/Counterexamples/RACBFFeedback.lean#L69)。 |
| 6. 证明充分条件 | 由[代价差下界](TheoremIndex.md#racbf-076)和[完整投影可行性](TheoremIndex.md#racbf-077)确定唯一解。法向量逐点非零且两系数和阈值局部 Lipschitz 时，[任意最优选择](TheoremIndex.md#racbf-079)在同一域上局部 Lipschitz。 |
| 7. 验证正例与复用 | [二次障碍项](../Tests/RACBFFeedback.lean#L99)在 $r=1$ 的闭区间上给出统一常数。[二维正例](../Tests/RACBFFeedback.lean#L284)允许 $x,r$ 同时变化，检验跟踪误差非零时的软行。[独立下游](LibraryUsage.md#racbf-feedback)验证两参数、附加硬行、非恒零软行及主约束切换。 |
| 8. 联合回归 | 合并三项的主库、正反例、下游、导入、编号、公理与文档证据，详见下表。 |

**边界**　本项针对最优状态反馈。反例没有排除可行的 Lipschitz 控制器。正例不代替沿解时间信号的估计和全时解存在性证明，未推断时域积分目标最优。

<a id="p2-feedback-checkpoint"></a>

## P2-04 至 P2-06 联合验收

稳定版 `v0.5.0`，整改基线 [`980ebdf`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/980ebdff0214d390507e7003d2448190441834d8)。Lean 和 Mathlib 均保持 `v4.37.0-rc2`。本批次新增 20 条公开结果和 4 个编号反例，第 6 章累计 239 条公开结果。全书路线 11 / 15，本章原书清单 8 / 8，整改进度 10 / 17。

| 任务 | 公开结果 | 反例 | 独立下游复用 |
| --- | --- | --- | --- |
| [P2-04](#p2-04) | PACBF-114–118、RACBF-074 | [136](Assumptions.md#pacbf-136)、[137](Assumptions.md#racbf-137) | [四阶收敛与实际跟踪行](LibraryUsage.md#tracking-convergence) |
| [P2-05](#p2-05) | PACBF-119–127 | [138](Assumptions.md#pacbf-138) | [正末权和零末权的实取](LibraryUsage.md#pacbf-attainment) |
| [P2-06](#p2-06) | RACBF-075–079 | [139](Assumptions.md#racbf-139) | [变法向量与主行切换](LibraryUsage.md#racbf-feedback) |

- 以 P2-06 开始前的文件为准，P2-04 和 P2-05 新增的 14 份 Lean 源文件逐一通过 SHA-256 比对。总入口在原有导入基础上增加 `Synthesis.RelaxationFeedback`，两份登记表只追加 RACBF-075–079。反例 1–139 各有独立条目。
- `lake --no-cache build`、`lake --no-cache build Checks`、`lake --no-cache test` 和独立下游构建均通过。公理审计覆盖 637 个模块和 15,225 项声明（含自动生成项）。1,122 条公开定理与引理的索引、总入口可见性及编号历史检查均通过。
- 独立下游从本地路径引用主库。对本批次 4 份下游文件的 42 条定理逐条执行 `#print axioms`，仅依赖 `propext`、`Classical.choice`、`Quot.sound`。9 组文档故障测试、13 组离线发布检查测试和路线核对均通过。
- 内核重放覆盖 692 个不同模块。主库及总入口 194 个、示例 132 个、测试 311 个、独立下游 55 个。原有 309 个测试批量重放，P2-06 的正例与反例在最终构建后单独重放。合并清单后逐一对照源码，未发现重复或遗漏。
- 文档核验覆盖 19 份文档、14,606 个本地链接、5,377 处 Lean 行引用，以及 193 个专题模块、299 条项目内直接依赖和 99 个总入口导入。

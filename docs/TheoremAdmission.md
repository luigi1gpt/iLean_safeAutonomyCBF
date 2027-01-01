# CBF 理论库定理入库流程与验收标准

适用于 `ILeanSafeAutonomyCBF` 中新增或修订的公共定理与可复用引理，包括原书命题、其他文献的结果和项目原创成果。

**入库以一条可独立调用的 Lean 声明为单位。** 同一条原书定理可以对应多个版本。每个版本都要说明证明了什么、依赖什么假设、如何导入和检验。只有满足下列十项标准的版本，才可作为已验收的公共成果供后续研究引用。

[定理索引](TheoremIndex.md) · [入库流程](#process) · [十项标准](#criteria) · [定理 2.1 实例](#example) · [验证命令](#verify) · [章节归属](#chapter-membership) · [记录模板](#record)

<a id="process"></a>

## 一、入库流程

1. **定位来源，写出待证命题。** 记录书名、章节、编号、页码或论文出处。原创结果注明研究问题和提出的命题。先用数学语言写清对象、假设与结论，保留原始表述和项目修订之间的对应关系。
2. **审查假设，检验边界情形。** 逐项核对定义域、量词顺序、初值、时间区间、正则性和解的存在性。若有歧义，分别写出不同解读，并在[假设与反例记录](Assumptions.md)中关联相应声明。若某个版本被反例否定，记录失败的具体推断，再明确可证版本增加了什么条件。
3. **分析依赖，确定模块。** 先查 Mathlib 和本库，按[模块依赖清单](Architecture.md#modules)放置声明。将可独立复用的数学结论提取到适当的基础模块。仅服务于当前证明的技术引理可用 `private theorem`。用数学含义命名，原书编号写入注释和索引。
4. **形式化并证明。** 在 `SafeAutonomyCBF` 或其子命名空间中写出 Lean 类型，逐项对照数学命题后再完成证明。将额外前提显式写入声明，避免通过全局公理引入未经证明的结论。
5. **验证并公开。** 构建目标模块，检查声明类型、证明和公理依赖。用 `public theorem` 或 `public section` 公开声明。已有公开导入路径的声明可沿用该路径。新增核心模块时，通过适当的 `public import` 路径接入[总入口](../ILeanSafeAutonomyCBF.lean)。按设计独立使用的专题模块注明直接导入路径。
6. **从调用方测试。** 在 `Tests/` 中通过预定入口调用定理，实际提供所需假设。可复用的示例放在 `Examples/`，必要时补充边界例和反例。测试中的反例可以证明某种弱化无效。若它本身需要跨模块复用，再按同一标准将其公开。
7. **登记、复核并维护。** 按[索引维护规则](TheoremIndex.md#maintenance)为主库每条公开且具名的定理或引理登记一个稳定编号。按[章节登记规则](#chapter-membership)核定归属，登记章节并补齐来源与回链。同步假设记录和使用说明。涉及原书路线的成果还要更新[原书清单](BookMap.md#update)与 README。完成[本地验证](#verify)后核对验证状态，再由持续集成复查。

按[编号变更规则](TheoremIndex.md#history)向[历史表](TheoremHistory.tsv)追加新增、改名、修订或撤销记录。仅移动文件时更新源码链接即可。删除时移除现行条目并记录去向，原编号不再使用。若证明失效或适用范围改变，同步修订测试和记录，失效项恢复为未完成。

<a id="criteria"></a>

## 二、十项入库标准

| 编号 | 标准 | 验收依据 |
| --- | --- | --- |
| 1 | 数学严谨性 | 已核对假设、量词、定义域、时间域和结论。若有补充假设或推广，已说明与原命题的差异。 |
| 2 | 来源可追溯 | 可从声明注释或文档定位原书、论文或原创研究问题，也能从来源找到 Lean 声明。 |
| 3 | 模块归属 | 文件按数学职责组织，依赖方向符合架构，未引入循环导入或重复定义。 |
| 4 | 形式化证明 | 目标模块构建成功，相关声明通过 Lean 内核检查和库声明重放。 |
| 5 | 证明完整性 | 证明及其依赖中没有 `sorry`、`admit` 等占位证明，公理查询结果中没有 `sorryAx`。 |
| 6 | 公理审查 | `lake test` 检查传递依赖，仅允许 `propext`、`Classical.choice`、`Quot.sound`。新增公理或经其他声明引入的额外公理都会使检查失败。 |
| 7 | 可复用性 | 索引中的声明能通过主库总入口访问。调用测试实际提供所需假设，独立下游工程验证依赖配置和已覆盖的调用场景。 |
| 8 | 回归测试 | 有适当的应用实例。涉及量词歧义、退化情形或假设弱化时，有针对性的检验或反例。 |
| 9 | 文档登记 | [定理索引](TheoremIndex.md)中每条公开具名定理或引理有唯一编号。中英名称、来源、假设、结论、Lean 声明全名、源码行链接、适用限制和验证状态均已复核。涉及原书路线的任务已同步清单与 README。涉及已建覆盖表的原书对象时，复核[第 2 章](Chapter2Coverage.md)、[第 3 章](Chapter3Coverage.md#update)、[第 4 章](Chapter4Coverage.md)、[第 5 章](Chapter5Coverage.md)、[第 6 章](Chapter6Coverage.md)、[第 7 章](Chapter7Coverage.md)或[第 8 章](Chapter8Coverage.md)的页码、证据和范围变化。 |
| 10 | 持续集成 | 构建、相关测试、索引核对、内核重放和进度检查均通过。本地与 [CI 工作流](../.github/workflows/lean_action_ci.yml) 都通过 `lake test` 发现并执行新增测试。 |

**判定范围。** 只证明了补充条件下的命题时，按该条件版本登记。若原始命题仍待证明，单列未完成项。反例应注明它否定的具体命题。手算结果、数值仿真和证明草稿可以记录为研究进展，不能据此勾选已证明。

<a id="example"></a>

## 三、实例 · 定理 2.1 的前向不变性

**来源。** Xiao、Cassandras、Belta 著 *Safe Autonomy with Control Barrier Functions: Theory and Applications*，§2.3，印刷第 13 页，PDF 第 30 页。对应[路线第 4 项](BookMap.md#step-4)。

这条原书定理对应两个可独立调用的声明。索引分别登记[反馈版 CBF-001](TheoremIndex.md#cbf-001)和[时间输入版 CBF-002](TheoremIndex.md#cbf-002)。前者允许反馈随状态变化，后者采用与状态无关的时间输入，要求信号在非负半轴上 Lipschitz 连续。两者都要核对实际输入在每个非负时刻和每个安全状态上的约束。

### 1. 明确待证版本

令 $C=\{z\mid b(z)\ge 0\}$，记允许输入集为 $U_{\mathrm{adm}}$。反馈版假设 `S.IsCBFWith b α` 成立，反馈 $k$ 关于时间和状态联合局部 Lipschitz 连续，并要求

$$
\forall t\ge 0,\quad \forall z\in C,\quad
k(t,z)\in U_{\mathrm{adm}}\quad\land\quad
L_f b(z)+L_g b(z)k(t,z)+\alpha(b(z))\ge 0.
$$

这里的两个输入条件合写为 [`k (t, z) ∈ S.safeInputs b α z`](../ILeanSafeAutonomyCBF/CBF/Basic.lean)。式 (2.13) 的上确界条件本身不能保证选中的输入合格。结论是每条从安全初值出发的给定全局闭环解始终安全。若要对每个安全初值给出全局安全解，本库另用[前向完备性假设](../ILeanSafeAutonomyCBF/Invariance/Basic.lean)推出存在性。

### 2. 沿证明找到可复用的声明

| 证明环节 | 声明与源码 |
| --- | --- |
| 建立闭环向量场的局部 Lipschitz 性 | [`locallyLipschitz_closedLoop`](../ILeanSafeAutonomyCBF/Dynamics/ClosedLoop.lean) |
| 提取与 CBF 无关的正则边界判据 | [`SafeAutonomyCBF.forwardInvariant_of_boundary`](../ILeanSafeAutonomyCBF/Invariance/RegularBoundary.lean) |
| 从边界正则性构造使障碍函数增大的方向 | [`IsCBFWith.inwardDirection`](../ILeanSafeAutonomyCBF/CBF/ForwardInvariance.lean) |
| 只在零水平集检验闭环方向 | [`IsCBF.forwardInvariant_of_boundary`](../ILeanSafeAutonomyCBF/CBF/ForwardInvariance.lean) |
| 得到状态反馈版本 | [`IsCBFWith.forwardInvariant`](../ILeanSafeAutonomyCBF/CBF/ForwardInvariance.lean) |
| 令反馈与状态无关，处理在非负半轴上 Lipschitz 连续的时间输入 | [`IsCBFWith.forwardInvariant_input`](../ILeanSafeAutonomyCBF/CBF/ForwardInvariance.lean) |

### 3. 从总入口独立调用

下列代码可作为独立 Lean 文件检查。最后一行将 CBF 假设、反馈正则性和逐点输入条件交给已入库的定理。

```lean
import ILeanSafeAutonomyCBF

open SafeAutonomyCBF

#check ControlAffineSystem.IsCBFWith.forwardInvariant
#print ControlAffineSystem.IsCBFWith.forwardInvariant
#print axioms ControlAffineSystem.IsCBFWith.forwardInvariant
#print axioms ControlAffineSystem.IsCBFWith.forwardInvariant_input

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {S : ControlAffineSystem E U} {k : ℝ × E → U} {b : E → ℝ} {α : ℝ → ℝ}

example (hb : S.IsCBFWith b α) (hk : LocallyLipschitz k)
    (hsel : ∀ t ≥ 0, ∀ z ∈ safeSet b, k (t, z) ∈ S.safeInputs b α z) :
    IsForwardInvariant (S.closedLoop k) (safeSet b) :=
  hb.forwardInvariant hk hsel
```

`#check` 显示声明类型，`#print` 用于查看声明和证明，`#print axioms` 列出传递依赖的公理。本例两个版本的公理依赖均为 `propext`、`Classical.choice` 和 `Quot.sound`。可用同样的命令定位单个声明的依赖。项目用 `lake test` 自动检查所有相关声明。

### 4. 用正例和反例核对量词

[单积分器示例](../Examples/SingleIntegrator.lean)取 $\dot x=u$、$b(x)=x$、$\alpha(s)=s$。反馈 $u=-x$ 和时间输入 $u=0$ 分别由 `neg_feedback_safe` 和 `zero_input_safe` 检验。

[第 2 章测试](../Tests/Chapter2.lean)中的 `path_only_counterexample` 取 $u(t)=-2t$、$x(t)=-t^2$。只检查这条轨迹尚安全的时刻，实际只检查了 $t=0$，而 $x(1)=-1$。反例否定的是把“所有安全状态”弱化为“这条轨迹尚安全的时刻”的推断。它保留在测试目录中，未通过总入口导出。

<a id="verify"></a>

## 四、验证命令与检查范围

在仓库根目录使用项目锁定的 Lean 与 Mathlib 版本，执行以下检查。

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

1. **构建与调用。** `lake build` 构建主库。`lake test` 确保主库已构建，并按 [Lake 配置](../lakefile.toml)递归编译 `Examples/` 和 `Tests/` 下的 Lean 模块。这两处的编译警告均视为错误。新增示例与测试可放在子目录，无须在 CI 逐个列出文件。
2. **公理依赖。** `lake test` 随后运行[公理检查程序](../scripts/CheckAxioms.lean)，对总入口、主库各模块、示例与测试的声明逐一调用 `Lean.collectAxioms`，包括私有声明。发现 `sorryAx` 或其他未获准的公理时，程序报告模块、声明与公理名，并以失败状态退出。
3. **公开接口与编号历史。** `lake test` 核对[索引](TheoremIndex.md)覆盖、唯一性与源码行号，在只导入主库总入口的公开环境中查询所有声明，再[重放历史](../scripts/TheoremHistory.lean)并比较编号、名称和类型指纹。核查命题变化后再填写修订理由，特别注意同名定义的含义变化可能不改变指纹。翻译、来源、量词、结论和适用限制仍需人工核对。
4. **内核重放。** 三条 `leanchecker` 命令按模块名前缀分别重放主库、示例和测试的编译结果。若删除或移动过文件，可按[本地验证说明](../README.md#本地验证)清理本项目的旧编译产物后重新构建。
5. **路线同步。** `Roadmap.lean` 检查 [README 进度表](../README.md#形式化路线)与[原书清单](BookMap.md#update)的一致性。进度变更时，先在清单写明声明名、源码链接与必要的假设说明，运行 `lean --run scripts/Roadmap.lean` 刷新表格，再运行带 `--check` 的命令。[进度脚本](../scripts/Roadmap.lean)核对清单结构与已勾选项的 Lean 文件路径。按[链接复核方法](BookMap.md#evidence)逐项核对源码行、声明名和引用的定理编号。第 3–8 章的覆盖表若引用主库编号，须从索引的“来源”栏反查到对应行，复核条件版、反例和未覆盖范围。匿名测试链接到实际 `example` 行，注明调用的具名声明。声明类型和调用方式由 Lean 测试检验。
6. **文档和架构。** 用 Python 3.10 或更新版本运行最后两条命令。先检查工作区，再在隔离副本中验证九组删链故障及其他边界情形。无需安装第三方 Python 包，Linux 可将命令中的 `python` 换为 `python3`。见[具体规则](#evidence-checks)。
7. **下游复用。** 按 [README 的独立下游验证](../README.md#独立下游验证)构建下游工程，分别重放 [Tank](../integration/Downstream/Tank.lean) 和 [IntegralDemo](LibraryUsage.md#integral-demo)。下游案例从主库总入口引入项目接口，在独立工程中给出满足前提的见证并检验实际结论。发布时按[发布预检流程](Release.md)核对[版本记录](../CHANGELOG.md)、编号历史和默认分支完整提交号。保留已写入的开发版历史。预检通过后才可另行在同一提交上建立对应标签。

检查程序的 `unsafe def main` 用于加载模块及 Lean 的公理依赖缓存。主库、示例与测试均不导入该程序。公理审查核对证明依赖，内核重放检验声明本身。

<a id="evidence-checks"></a>

### 如何维护来源、声明和模块依赖

[检查入口](../scripts/check_evidence.py)与[故障测试](../scripts/test_evidence.py)在 [GitHub Actions](../.github/workflows/lean_action_ci.yml) 的 `build` 任务中分别运行。任一步失败都将阻止该任务通过。先按诊断定位文件和编号，再核对下列对应关系。

| 对象 | 维护要求 |
|---|---|
| 文档链接 | 扫描 README、CHANGELOG 和 `docs/` 顶层 Markdown 的本地行内链接。文件应存在。跨页定位优先使用显式 `<a id="…">`，也可引用 README 的简单标题。代码围栏和 HTML 注释不计入证据，不访问外部网址。 |
| 反例登记 | 在 [Assumptions.md](Assumptions.md) 中，每个主登记标题前一条可见行单列唯一的显式锚点。新标题用 `## 反例 N · 标题`。编号取自标题，保持主登记唯一。沿用原编号的限制版本须有对应主登记。 |
| 反例链接 | 指向清单时，`反例 118`、`118 辅助罚权…` 等明确编号与目标登记必须一致。区间和并列引用指向首例，成员均须登记，区间不可逆序。跨例讨论要指向不同证明时，分别给出链接。见[专项测试](Chapter6Remediation.md#p3-03)。 |
| 反例直链 | 对直达 Lean 的编号链接，按[用途和源码登记](#case-sources)核对目标。文件存在、行号有效仍可能指错结论。 |
| 链接文字 | 按完整的单行链接文字识别编号。`反例 118 的区间 [0,1]` 中的成对方括号保留在文字内。单边方括号应转义或置于行内公式、代码中。中文编号可接标点、空格、连接词或“的”，如“反例一至三”“反例二十八的系统”。“反例一览”等无编号说明只查目标是否存在。 |
| 覆盖表 | 第 2 章查编号和目标锚点，原书定位沿用 [BookMap](BookMap.md#evidence)。第 3–8 章按章节比对覆盖表引用与[索引](TheoremIndex.md#maintenance)来源栏。每个来源锚点到下一锚点之间都必须出现对应编号的回链，其他位置的补充引用可以保留。多来源条目逐个核对。 |
| 第 4 章编号完整性 | 本章已核定 [编号历史](TheoremHistory.tsv)中 `v0.4.0-dev` 和 `v0.4.0` 的 `add` 事件属于第 4 章。扣除已退役编号后，独立检查每个在用编号的来源及回链。改名和修订不移除编号。此归属规则仅用于本批，其他版本须按实际章节另行确定。 |
| 第 5–8 章编号完整性 | [独立章节清单](TheoremChapters.tsv)与[编号历史](TheoremHistory.tsv)共同确定在用编号。对照[章节登记规则](#chapter-membership)检查来源和回链。 |
| PACBF 证书在哪个集合上逐点检验？ | 写明主链与辅助链的状态域、固定或可改选的增益和末权量词。从受限域扩展到主链交集时，须补证差集上的上确界条件。沿解安全须独立给出实际执行证据，不能先假设轨迹始终在安全集内。见[反例 129](Assumptions.md#pacbf-129)及[二阶调用](LibraryUsage.md#pacbf-safe-domain)。 |
| 严格正性与参数选择的量词是否一致？ | 说明哪些初值严格、哪些非负，固定控制与辅助历史，区分逐点、闭段与全时选权。用[反例 119–121](Assumptions.md#pacbf-119)核查罚权上界和高阶初值。宣称能实现动态罚权时须给出同一轨迹的导数及执行证据，见[例 6.2](Chapter6Coverage.md#sacc62)。 |
| 坐标表能否推出安全函数同阶？ | 分列真实坐标表、模型坐标表和指定输出。核查两侧状态域与低阶输入抵消，注明比较输入是环境空间还是允许集合。见[第 7.1 节](Chapter7Coverage.md#matching)与[反例 145](Assumptions.md#coordinate-145)。 |
| 模型可行能否迁移到真实系统？ | 列出双方允许输入集、评价点和输出。区分存在另一指令、同一指令通过以及沿实际解的结论。仅由上确界非负推断可行时，应核对上确界为零时的取到性。核对[反例 157](Assumptions.md#restricted-cubic-157)、[受限输入判据](Chapter7Coverage.md#boundary-transfer)及[保守模型](LibraryUsage.md#boundary-transfer)。
| 单段定理采用哪些域和指令？ | 分别列明真实与模型的轨迹域、两侧相对阶证书域。区分声明要求和证明实际提取的字段。指明起步严格内点及闭段终点分别用哪条指令。用[三个域不同的下游例子](../integration/Downstream/IntegralDemo/RobustHold.lean#L108)核对 [EVT-051](TheoremIndex.md#evt-051)。 |
| 模型 CLF 代数行何时能解释为沿解不等式？ | [EVT-053](TheoremIndex.md#evt-053) 只检查事件点。写明模型解、同一指令与时间集，按[逐点可微或内积条件](Chapter7Coverage.md#model-clf)分别核验起点和整段，闭段两端使用单侧导数。用[反例 158](Assumptions.md#max-norm-158)区分不可微点处的零算子与右导数。另验物理输入代价的二次性和约束的仿射表示。 |
| 事件优化的最优性在哪个集合上成立？ | 分开核查冻结点、全段常松弛、全段时变松弛与原始 OCP。明确时长、运行代价、终端项、松弛罚项和可积性。用[反例 159](Assumptions.md#objective-159)检查排序，向原问题迁移时按[下界判据](TheoremIndex.md#evt-275)或[罚项差判据](TheoremIndex.md#evt-274)覆盖每个原始竞争者。 |
| 漂移更新是否重复使用了历史速差？ | 核对基准、零号样本、旧段测量和新指令。用[三种规则](Chapter7Coverage.md#drift-history)区分同一样本列的恒等式与实际闭环重放。要求分别核验严格重启、闭盒及首次正延迟触界，修正后重新计算时钟。见[反例 160](Assumptions.md#drift-160)。 |
| 事件 2 的驻留下界使用了哪种常数？ | 区分空间与时间常数，核实每段指令、状态域、速度范数及重启后已用裕量。检查零增长分量和其他先到的触发面。逐段正下界用于排除 Zeno 时另验下界和。见[反例 161](Assumptions.md#rate-161)和[补充条件](Chapter7Coverage.md#rate-dwell)。 |
| 离散检查能否覆盖至旧指令实际结束？ | 区分读数误差、采样间隔、响应时间和容差语义。验证每个通道的增长界、授权时刻、等号端点和切换后的新读数。禁止从单段提前阈值直接推出后继指令可行。见[反例 162](Assumptions.md#late-162)与[监测条件](Chapter7Coverage.md#sample-guard)。 |
| 最高阶误差系数为何非零？ | 区分真实输入行、独立误差方向的偏微分和沿解层值。逐项检查规范函数恒等式、可微性及实际低层递推。由相对阶推出非零时，核实邻域条件与光滑阶次。若只依靠严格正的鲁棒行，说明其适用区间。见[反例 163](Assumptions.md#flat-163)与[严格改善条件](Chapter7Coverage.md#highest-tower)。 |
| 第七类事件在触零后如何继续？ | 检查更新后的列、参考时刻、首次事件或永久静默。选择性监测要保留所有控制列的双端证书。迟滞监测要复核带内剩余距离、触边后新列幅值及抢先事件。单段安全、时间覆盖与后继控制存在性分别验收。见[反例 164](Assumptions.md#restart-164)和[重启条件](Chapter7Coverage.md#sign-restart)。 |
| 各对高阶证书能否描述同一物理自车？ | 先还原固定偏置，逐时检查位置与速度重构一致，核对共同指令下的真实动力学。验证坐标投影与输入方向，只有邻车贡献为零时才能以自车列代替完整列。补齐各阶监测、共同首次事件、低层传递与时间覆盖。见[反例 165](Assumptions.md#projection-165)和[高阶投影定理](Chapter7Coverage.md#shared-ego)。 |
| 逐时分布能否支持切换时的安全推论？ | 标明抽样耦合、事件与条件概率的分母。连续路径须有逐段导数、通道增长界和共同端点值。跳变路径须验证左右迹、第一层跳量、右侧信息何时可用以及新力的重启和制动预算。区分第一层失效与物理碰撞。见[反例 166](Assumptions.md#flip-166)与[切换判据](Chapter7Coverage.md#gap-jump)。 |
| 带符号阻力在零速附近能否使用最小点和经典解？ | 标明零点取值、速度盒的两个端点及真车速度证据。正速替换须证明驻域。一般下界须证明可靠性，精确等价须给下确界或等价证据。求得最优力后仍须检验同一力的解、起点导数和监测覆盖。见[反例 167](Assumptions.md#speed-167)、[反例 168](Assumptions.md#rest-168)与[起步判据](Chapter7Coverage.md#speed-floor)。 |
| 极值比较是否提前使用了待证安全性？ | 核对[搜索域](Chapter7Coverage.md#extrema721)中哪些约束由监测提供。若含重构状态安全，说明如何在未假设全段安全时启动比较。参照[零点论证](Chapter7Coverage.md#boundary721)和[反例 147](Assumptions.md#robust-trigger-147)。 |
| 高阶导数中的消项和换列是否有效？ | 写明混合评价点、最高阶误差系数与低层递推，逐项核对真实链。参照[反例 148](Assumptions.md#mixed-evaluation-148)和[冻结形式的条件](TheoremIndex.md#evt-081)。所有低层初值、各阶误差界与端点的单侧导数要在同一保持段上核实。 |
| 何时可以把鲁棒约束送入求解器？ | 区分精确极值、全域有效界和样本估计。检查未知符号的[双端约束](Chapter7Coverage.md#sign721)、[提升前后目标与可行域](Chapter7Coverage.md#program721)、保持时长和已验证输入的实际执行。 |
| 多对约束能否由同一条控制指令执行？ | 核对[共同自车状态和联合输入](Chapter7Coverage.md#joint723)的量词。分别验证某对先触发、并发触发及未触发对提前结束的情形。凡使用[第七类事件](Chapter7Coverage.md#sign723)，明确零点语义、重启条件和符号列驻留时间。书中仅给推广思路时，按项目推广定理登记。 |
| ACC 冻结最优力能否真正换入？ | 记录旧力、同步方式和历史创新。对[闭窗口修正](Chapter7Coverage.md#gap-margin)分别核对非空、取优、严格重启、五通道变化界和下一次制动力预算。明确最后一个有解的决策点与最后一个已执行的保持段。见[反例 156](Assumptions.md#force-jump-156)。 |
| 事件安全能否扩展到任意未来时刻？ | 分别记录首次触界、端点相接、后继存在与[时钟发散依据](Chapter7Coverage.md#full-execution)。区分[有界状态下的事件聚积](Assumptions.md#optimal-zeno-154)与[完整状态有限时间逃逸](Assumptions.md#fixed-escape-155)。有限次触发需证明末段永久保持。引用全时结论时写明经典解或分段解及切换点导数约定。 |
| 低层递推和搜索域是否依赖候选指令？ | 区分[固定层消项与逐指令选层](Chapter7Coverage.md#high-uniform)。单独核验独立盒的覆盖、实际递推以及所选输入对应的初值。参照[反例 153](Assumptions.md#moving-search-153)、[公共界的保守性](../Tests/HighOuterBox.lean)和[非零误差下游正例](LibraryUsage.md#high-uniform)。 |
| 原问题有解能否保证新指令严格入盒？ | 检查换指令后的速差，区分[严格重启、闭裕量问题的取优和实际保持](Chapter7Coverage.md#restart-program)。核查[反例 152](Assumptions.md#restart-conflict-152)、开集不取优测试和[独立下游正例](LibraryUsage.md#restart-program)。 |
| 采样传感器是否检测到真实首次触界？ | 分开登记连续首触和[离散采样裕量](Chapter7Coverage.md#hold73)，检查最高阶误差的变化界、样本年龄、同步前后的力、闭段安全与后继可行性。参照[反例 151](Assumptions.md#acc-sampling-151)。图表读数与[参数条件下的证明](Chapter7Coverage.md#figure73)分开记录。 |
| 单段结论能否传到整个时间域？ | 对每段核实同一真实轨迹下的实际指令与首次触界，区分模型重置、[物理低层衔接](Chapter7Coverage.md#restart-multi)和新段监测裕量。给出[有限闭前缀、无穷事件的覆盖证据或末段永久保持](Chapter7Coverage.md#multi-hold)。检查[反例 149](Assumptions.md#event-zeno-149)，不得仅凭逐段正时长排除有限时间聚积。 |
| 有限次触界后，如何接入永久末段？ | 区分[起点永久保持](TheoremIndex.md#evt-128)与[至少一次触界](TheoremIndex.md#evt-133)。即使 $N=0$ 也要给出有限窗口首次触界、末次各低层的左右比较、闭半轴解与严格晚于切换点的无触界证明。用[直接调用](LibraryUsage.md#brake-tail)及[低层跳变回归](Chapter7Coverage.md#brake-tail)核查输出连续能否传递低层，区分物理末行与鲁棒下界。 |
| 事件触发能保证哪些量，覆盖到何时？ | 分清[任一分量与整组等号](Assumptions.md#vector-trigger-146)，检查初始严格裕量、段内连续性、首次时刻是否存在、无后继时的解域，以及[重置前后](Chapter7Coverage.md#reset721)各自的状态和指令。对监测界、真实安全、多段覆盖分别给证据。 |
| 冻结程序与轨迹优化是否使用同一决策和约束？ | 核对时变盒、所有辅助行、末权重和自由松弛量。记录归一化尺度及权重如何换算，另查[目标二次性和积分最优性](Chapter6Coverage.md#objective63)。 |
| 提前激活与逐步可行性的量词是否一致？ | 标明执行行或上确界、物理前缀的初态及期限、采样与整段执行的区别。逐项验证硬见证、最优解实取、后继存在和留域，用[反例 122](Assumptions.md#pacbf-122)和[反例 130](Assumptions.md#pacbf-130)排查采样误用。上确界须写明固定的末权与决策域。分别核对辅助行、首次采样及连续首次取等，转移关系不得预先删去不安全后继。 |
| 调小目标或有界扰动是否保持保证？ | 区分同一状态与不同闭环轨迹，注明扰动进入位置、是否共用同一决策及时间范围。参见[备注 6.3](Chapter6Coverage.md#remark63)与[反例 123](Assumptions.md#pacbf-123)。 |
| 最优命令的鲁棒主行在采样间能否保持？ | 写明保持的决策、实际演化的罚权与可重选的松弛。核对最优解、真实解存在性和段内残差。用[反例 131](Assumptions.md#pacbf-131)区分主行失效、物理越界及后继无解。若使用[保持裕量](Chapter6Coverage.md#hold-margin)，写清覆盖时长及是否改用备用反馈。 |
| 时变力界是否覆盖整个保持段？ | 对[式 (6.23)](Chapter6Coverage.md#acc-force)核对制动力符号、质量与重力系数，区分输入力除以质量和扣除阻力后的净加速度。注明共同力区间的取法、单调方向或 Lipschitz 余量。用[反例 124](../Tests/Counterexamples/PACBFForce.lean#L43)检验只查起点的推理。 |
| 当前有最优解能否推出下一次求解仍有解？ | 写清决策、扰动、实际解和重选决策的量词顺序。给出起点可行性及每个相关决策的真实解存在性。区分失去原指令、低层越界和终点无任何可行输入。多步保证应验证允许扰动下的后继封闭性，说明使用的策略。见[后继检验](Chapter6Coverage.md#racbf-exit)与[反例 144](Assumptions.md#racbf-144)。 |
| 低层合格是否足以保证全域冻结可行？ | 合格域只列低层条件，另写速度域、力盒、增益和扰动预算。先验证完整程序的逐点等价式，再证明余量下界和实取状态。严格域用严格见证检验必要性。分开记录逐点选取、整段保持和递归条件。见[全域判据](Chapter6Coverage.md#racbf-threshold)与[反例 143](Assumptions.md#racbf-143)。 |
| 在高阶边界比较物理投影时限制了哪个量？ | 核对同一物理状态、时刻、物理输入盒、两套定义证书和低层初值。分别写出末罚权系数、末权集合、动态辅助输入域和软行松弛。把归一化尺度与硬限制分开。以充要条件和具体分离输入验证包含方向，注明空集情形及适用范围。见[反例 142](Assumptions.md#adaptive-142)和[一般比较](Chapter6Coverage.md#adaptive-boundary)。 |
| 端点递归覆盖了哪些实际执行？ | 声明允许的扰动族、真实解关系与后继状态。分开检查逐扰动有解、每条解通过、真实后继被覆盖。不得按安全性筛选执行关系。注明最优决策与可行策略的量词。见[反例 140](Assumptions.md#pacbf-140)。 |
| 代理检查是否代表实际保持命令？ | 记录联合输入、末级罚权、辅助初值与演化，明确哪些松弛可重选。若按力重建，验证实际硬指令一致和状态传递，并加入改变辅助指令的负例。见[反例 141](Assumptions.md#pacbf-141)与[正例](LibraryUsage.md#execution)。 |
| 逐点唯一能否推出反馈局部 Lipschitz？ | 写明参数域、状态切片和反馈分量。用单半空间投影时核对目标、法向量、阈值和投影在其余硬行与软行上的可行性。分开说明状态反馈、沿解时间信号及解的存在区间。见[充分条件](Chapter6Coverage.md#racbf-feedback)与[反例 139](Assumptions.md#racbf-139)。 |
| 冻结可行后能否取到最小值？ | 核查各辅助通道的方向、线性罚项符号及实际下界。坐标变换必须同步变换代价。区分正末项权重下的紧子水平集和零权重下的最小末权截面，另核查积分目标的适用范围。见[实取条件](Chapter6Coverage.md#pacbf-attainment)与[反例 138](Assumptions.md#pacbf-138)。 |
| 代数跟踪约束能否保证内部状态收敛？ | 核对同一实际输入、平方误差在访问点的可微性和端点导数。由全时执行及松弛极限证明误差衰减，再单独验证低阶动力学的稳定性。见[跟踪推导](Chapter6Coverage.md#tracking-convergence)、[周期解](Assumptions.md#pacbf-136)和[初始尖点](Assumptions.md#racbf-137)。 |
| 改变目标后能否迁移递归可行性？ | 核对激活语义、输入盒和实际转移。区分最优饱和与可行性强制同一联合输入，检查全部最优后继和空分支。固定目标、任意切换和连续重求解须分别验证。对照[反例 135](Assumptions.md#pacbf-135)、[共同可延续域条件](Chapter6Coverage.md#pacbf-retarget)与[独立下游](LibraryUsage.md#pacbf-retarget)。 |
| 给定初值能否得到全时安全解？ | 分别核对已有解上的不变性与该初值的解存在性。说明执行条件是逐状态还是沿解。若由反馈推导存在性，检查[联合闭环场与延拓条件](Chapter6Coverage.md#adaptive-existence)，用[反例 134](Assumptions.md#racbf-134)和[下游正例](LibraryUsage.md#adaptive-existence)检验时间域、初值和量词。 |
| 从增广过程能否投影出原问题的可行过程？ | 将约束绑定[同一设计](Chapter6Coverage.md#pacbf-process)，合成两路解并核对实际决策、主辅完整初值、静态和时变输入集。以[反例 133](Assumptions.md#pacbf-133)和[独立正例](LibraryUsage.md#pacbf-process)检验安全投影。涉及积分比较时，另查可积性、可行域和目标次序。 |
| 是否证明有限时间恢复？ | 区分首次非负和严格转正，检查[加权残差积分](Chapter6Coverage.md#acc-recovery)与初始缺口的大小。用正余量给出期限时，须证明实际解及残差下界覆盖该期限。用[反例 121 的恢复检验](../Tests/PACBFRecovery.lean#L36)排除只凭严格递增推断恢复。 |
| 鲁棒可行性是否能沿同一策略延续？ | [扰动行](Chapter6Coverage.md#acc-robust)须注明扰动的单位、界及进入位置，核实收紧层初值和辅助输入限制。[策略递归](Chapter6Coverage.md#acc-policy)先定决策再量化扰动，分别核查解存在、所有允许路径的段内安全、后继留域和末端可行性。另证最优性后才可称为最优策略。 |
| RACBF 有无全段共用的辅助输入？ | 核对[辅助状态的实际演化](Chapter6Coverage.md#joint-hold)、整段物理力盒及跨时刻上下界。分别检验保持原命令、重新选取输入对和备用反馈。以[反例 132](Assumptions.md#racbf-132)检查起点最优、段内合格和终点可重选的区别。 |
| RACBF 的两组初值是否齐全？ | 按[定义 6.2](Chapter6Coverage.md#racbf-definition)写明 $b-r$ 与 $r$ 各自的高阶链、共同阶数和增益。上确界的状态范围须与式 (6.29) 一致。用[反例 125](Assumptions.md#racbf-125)检查从余量链初值与 $r(0)>0$ 推出物理安全的论证。 |
| 联合输入是否确实可执行？ | 区分上确界非负、最大值实取和实际控制器逐时满足两行。用同一对 $(u,\nu)$ 核验式 (6.27)、(6.30) 及导数余项。按[备注 6.4](Chapter6Coverage.md#racbf-adapt)消去 $\nu$ 时，写明辅助输入是否允许取遍全空间。若有限制，必须核查满足限制的共同见证。 |
| 定理 6.4 保持了哪些集合？ | [安全性证明](Chapter6Coverage.md#racbf-safety)须分别注明余量链保持、辅助链保持和物理投影的前提。仅要求物理安全时可以单独证明 $r$ 沿解非负。区分闭段、已给定的全时解与全局解存在，参见[独立下游调用](LibraryUsage.md#racbf)。 |
| RACBF 的积分问题和逐点 QP 是如何关联的？ | 逐项保留共同决策、两个相同罚权及实际时变盒。用[仿射表示和实取条件](Chapter6Coverage.md#geometry631)核查二次性、可行性与最优性。声称积分最优时，须对同初态下的所有可积竞争过程比较。 |
| 如何从最优解推出后继可行？ | 核对所有最优选择的解存在、整段硬约束损失、状态域闭合和终点见证。说明是否可重选松弛。用[反例 126](Assumptions.md#racbf-126)和[双目标对照](Chapter6Coverage.md#target631)核查量词。 |
| 如何核查跟踪与鲁棒安全？ | [式 (6.31)–(6.32)](Chapter6Coverage.md#tracking631)要检查目标导数、误差零集、松弛衰减和内部稳定性。[备注 6.6](Chapter6Coverage.md#noise631)要检查噪声注入位置、逐层导数损失、平移辅助初值和实际控制。 |
| 如何比较 PACBF 与 RACBF 的适应性？ | 固定物理任务、输入域及时间范围。明确哪些辅助初值、增益与罚权可选，区分[无上限与额外硬上界](Assumptions.md#adaptive-127)。给定轨迹之后选参和预先固定一组参数的量词顺序见[反例 120 的复用](Chapter6Coverage.md#trajectory632)。 |
| 一种方法的投影更大可推出什么？ | 逐层核对[成功分支与所有最优执行](Chapter6Coverage.md#recursion632)的匹配、实取及后继条件。核查[维数和成本模型](Chapter6Coverage.md#dimension632)时列明工作量假设。自行选择的[混合约束](Chapter6Coverage.md#hybrid632)要标明为项目扩展并单独证明安全。 |
| Lean 行号 | `#L` 指向声明起始行。若标签只有一个反引号包裹的标识符，检查其名称与源码匹配。具名结构字段可用限定名指向字段行，匿名测试指向 `example`。描述性标签能检查目标行是否为声明，错指另一条合法声明仍需人工识别。主库的完整声明名、模块和行号另由 `lake test` 根据 Lean 环境精确核验。 |
| 直接依赖 | 对照[架构附录](Architecture.md#modules)与每个主库文件头部的导入，核对公开入口和 README。保持一行一个导入，依赖列只写直接依赖。已实现文件和规划文件分别计数。 |

[源码检查](../scripts/check_lean_source.py)按仓库当前的单行声明开头和导入语法读取，跳过行注释及嵌套块注释。若引入新的书写格式，应补充对应测试。检查结果无法判定理论解释是否忠实于原书，也不能取代证明和公理审计。

<a id="case-sources"></a>

### 反例直链如何登记

在[反例清单](Assumptions.md)登记反例编号。若链接文字含“反例”或“负例”及编号，并直接指向 Lean 源文件，再在 [CounterexampleLinks.tsv](CounterexampleLinks.tsv) 核对目标。纯数值也可能是时长或读数，引用反例请写明“反例 31”等完整标签。

| 证据用途 | 写法示例 | 登记要求 |
| --- | --- | --- |
| 主声明 `main` | `反例 146`、`反例 147 汇总` | 声明必须是命名的 `theorem` 或 `lemma`。同一编号可有多条独立结论。 |
| 辅助证据 `support` | `反例 147 的安全前缀`、`复用反例 122` | 编号后用“的”说明用途，或紧邻“反例”前用“复用”“复验”。目标可为其他文件中的辅助定理或定义。 |
| 文件导航 `module` | `反例 147` 指向整个模块 | 无行号，声明栏填 `-`。组链接的每个编号都须登记到该文件。 |

每行依次写十进制编号、用途、仓库相对路径、源码中的声明名，用制表符分隔。路径使用 `/`，声明名在文件内须唯一。新增链接前先核对原证明，已有相同目标可复用登记。源码移动行号后只需修订文档的 `#L`，改名或换文件时同步复核登记表。不得根据待检查的链接自动重建登记表，否则会把错误目标一同写入。

同一编号只有一个辅助目标时可简写为 `support`。有多个辅助目标时，每个目标都要登记为 `support:用途`。用途取编号后“的”字之后的文字，省略“的”时取编号前紧邻“反例”或“负例”的“复用”或“复验”。同一目标的不同说法用 `|` 分隔。同一编号下，每种说法只允许对应一个文件和声明，不能在不同目标间共用。

```tsv
case	role	path	declaration
146	main	Tests/Counterexamples/VectorTrigger.lean	counterexample146
147	support:轨迹和监测量	Tests/DelayedPlant.lean	x_one
147	support:安全前缀	Tests/RobustHold.lean	first_hold
153	support:修正族|修正层族	Tests/HighUniform.lean	common
153	support:递推族	Tests/HighUniform.lean	repaired
```

例如，`反例 153 的修正族` 引用共同界存在性证明 `common`，`反例 153 的递推族` 引用逐输入一致性证明 `repaired`。两个链接指向同一文件，互换后检查应失败。数学内容、假设和适用域仍由人工复核。运行[检查与回归](#evidence-checks)后，核对[五类验收样本](Chapter7Remediation.md#p3-03)及以上用途错配。

<a id="chapter-membership"></a>

### 章节归属与双向链接

[章节清单](TheoremChapters.tsv)记录一个编号应在哪些章出现。[编号历史](TheoremHistory.tsv)记录声明及其类型如何变化。两个文件各自维护，章节清单不从当前的索引来源或覆盖表回链反推。

1. **新增。** 先根据入库记录确认章节，再将编号和十进制章号写入 UTF-8 制表符分隔文件。表头为 `id` 和 `chapter`，每行一对。例如 `LEARN-038` 对应 `5`。同一编号跨章时每章各占一行。同一章的多个来源节仍只登记一行，各节分别补齐来源和回链。
2. **改名、修订与退役。** `rename` 和 `revise` 不改变归属。`retire` 使该编号退出所有章节的在用集合，旧登记可留作追溯。归属调整需独立复核并说明理由，勿为消除检查错误直接删掉清单行。
3. **旧版兼容。** `v0.1.0` 至 `v0.4.0` 各版及其 `-dev` 的历史新增项沿用原规则。第 4 章的已核实批次仍由历史给出。第 2 章保留原书清单方式，第 3 章保留原有分节核查。历史编号后来纳入第 5 章时，也要显式登记。其他批次的在用新增编号必须至少有一条登记，章号由登记确定。同一版本可包含多个章节。
4. **检查与恢复。** 按章检查每条在用归属。若索引来源和覆盖表回链同时消失，检查器报告具体编号和章节。只缺一侧时按诊断恢复该侧，复核来源小节的锚点，再运行上述两条 Python 命令。

[回归测试](../scripts/test_evidence.py)在隔离副本中对 `LEARN-038`、`LEARN-116` 和 `FEAS-115` 分别删来源、删回链、同时删两者，保留文字与定理条目。九组均核对诊断，逐组按原字节恢复并比较正常输出。另测缺登记、跨章、退役、格式错误、声明行偏移及错误导入。详见[第 5 章 P3-01](Chapter5Remediation.md#p3-01)。

**复核边界。** 若一个跨章编号的某章登记与该章双向链接一起被删除，而另一章仍有有效登记，仅看当前文件无法推断丢失的归属。审阅变更时须依据入库记录核查清单差异。

### 入库验收举例

| 验收问题 | 检查位置 |
| --- | --- |
| 总入口能否按预期调用公共定理？ | [PublicAPI](../Tests/PublicAPI.lean) 和 [Intersection](../Tests/Intersection.lean) |
| 基础模块能否单独复用？ | [Foundations](../Tests/Foundations.lean) 检验区间解与标量估计。 |
| 同一闭环解能否同时满足安全性和指数界？ | [Chapter2](../Tests/Chapter2.lean) 调用[单积分器](../Examples/SingleIntegrator.lean)和[组合证明](../Examples/SafeAndConvergent.lean)，并用两个反例说明定理 2.1、2.2 的假设不能按相应方式弱化。 |
| 多项约束的前提能否进一步放宽？ | [只在交集检查输入](../Tests/Counterexamples/Intersection.lean)和[有界输入下的松弛条件](../Tests/Counterexamples/BoundedCLF.lean)各有独立反例。 |
| 各条约束的输入是否必须相同？ | [联合可行性测试](../Tests/JointFeasibility.lean)验证公共输入判据和空族情形。[两条仿射约束反例](../Tests/Counterexamples/JointFeasibility.lean)检验交换存在量词与全称量词的后果。 |
| 轨迹约束、问题可行性、代价最小化是否区分？ | [仿射行测试](../Tests/BarrierRows.lean)与[最优性测试](../Tests/OptimalControl.lean)核对式 (2.17)–(2.20)。[四个反例](Assumptions.md#ocp)检验输入冲突、解的时间域、负值延拓和初值。 |
| 逐点问题是否真正有最优解？ | [式 (2.21) 正例](../Tests/Pointwise.lean)分别核对仿射表示、最优松弛、最优值与唯一性。[反例](../Tests/Counterexamples/Pointwise.lean)检验不可行、零权重多解和非凸代价不取最小值。 |
| 时域与归一化尺度是否同时参与选择？ | [第 8.1 节](Chapter8Coverage.md#normalization)须列明上确界的取值域、正性及是否统一。分别检查固定权重、逐时域换权与归一化目标。保留[最优集等价判据](TheoremIndex.md#foc-022)与[反例 169](Assumptions.md#free-normalization-169)作为对照。 |
| 极值方程和最优性如何衔接？ | [第 8.2.1 节](Chapter8Coverage.md#variation)区分方程展开、从最优性推导的必要性以及经全局比较得到的充分性。记录双侧或单侧变分、实际可行域及约束活跃情况。用[反例 170](Assumptions.md#stationarity-170)检验错误的反推。 |
| 参考信号是否沿实际轨迹求导？ | 对[式 (8.15)–(8.23)](Chapter8Coverage.md#moving822)区分输入参考和状态参考，核查分母、维度和一致性，写出时间偏导、状态偏导与受扰输入。分开记录有限时域估计、无限时域收敛和物理约束。回归[反例 171](Assumptions.md#frozen-target-171)。 |
| 硬安全是否由真实执行推出？ | 区分[标称行与实际投影](Chapter8Coverage.md#disturbed8222)。逐行核查相对阶、正罚权、初始各层、正则性、负半轴延拓和低层扰动。证明状态界时从 `Execution` 出发，核实共同输入的量词。回归[反例 172](Assumptions.md#hard-noise-172)和[反例 173](Assumptions.md#lower-noise-173)。 |
| 逐点联合最优能推出哪些执行结论？ | 对[联合问题](Chapter8Coverage.md#cost8223)分别核查比较域、松弛可积性及跨状态代价。对[保持执行](Chapter8Coverage.md#hold8223)须标明初始各层、实际施加的输入、逐行损失、端点与条件式求解。用[反例 174](Assumptions.md#ocbf-hold-174)和[反例 175](Assumptions.md#ocbf-cost-175)复核两类推断。 |
| 声称一阶越界后可以有限时间恢复？ | 逐项核实[标称约束](Chapter8Coverage.md#program8231)、扰动投影、实际导数、累计缺口或统一正下界、剩余解时域及切换后的安全行。分清首次到零与严格进入。[反例 176](Assumptions.md#recovery-rate-176)和[反例 177](Assumptions.md#recovery-noise-177)分别检验累计不足和方向错误。 |
| 声称恢复优化器存在且选了最快速率？ | 按[反例 178](Assumptions.md#recovery-attainment-178)核查严格正域的取到性、固定输入饱和、跨输入代价差与整段目标。新增正下限时须另证修正可行域非空。 |
| 声称高阶恢复递推可跨正阶切换？ | 仔细区分[逐时重算与固定阶段](Chapter8Coverage.md#rows8232)。对照[反例 179](Assumptions.md#positive-degree-179)，检查跨段物理量、实际导数、新关键行裕量和上部初值。允许最高阶单侧值有别时，给出逐段相容性证据。 |
| 声称高阶越界必能在期限内恢复？ | 先用[反例 180](Assumptions.md#recovery-authority-180)核查受限输入与扰动下的控制能力，再核实[延续条件](Chapter8Coverage.md#finite8232)、正目标、段数、预算及实际解时域。单列首次触零、严格进入和恢复后保持各自的前提。 |
| 从逐点可行性推出了哪些闭环性质？ | [反馈测试](../Tests/FeedbackSafety.lean)分别检查可行性量词、正则性、全局解与零松弛估计。[常目标跟踪](../Tests/RelaxedCLF.lean)检查同一解上的松弛衰减。[反例十三至十五](Assumptions.md#case-13)检验有界松弛、硬 CLF 证书和逐点最优性各自的作用。 |
| 连续时间证明能否用于零阶保持？ | [区间测试](../Tests/Interval.lean)核对解的时域与延拓。[采样测试](../Tests/SampledData.lean)分别核对保持输入、左右导数、端点衔接、时间覆盖和行值裕度。[采样示例](../Examples/SampledIntegrator.lean#L180)提供模型专用的精确周期界。[调用测试与反例](../Tests/Counterexamples/SampledData.lean)覆盖阈值等号、初值零、采样状态安全但段内越界等情形。 |
| 增广系统中的取值、提升和半开段动力学能否实际复用？ | [P2-09 的三项调用](Chapter3Coverage.md#integral-witnesses)逐条对应库内实例与下游实例。核查联合最大点、每条原解的兼容提升、保持期间变化的物理输入和切换点单侧导数。 |
| 初值构造与沿解保持能否衔接？ | [P2-10](Chapter3Remediation.md#p2-10-evidence) 分别核查逐点选择、统一选择和同一组增益的 HOBF 证书。检查索引是否包含最高层、零值障碍和[反例 57](Chapter3Coverage.md#ce-57)的量词。 |
| 罚权的符号与初值量词是否准确？ | 对照[第 4.1 节](Chapter4Coverage.md#penalty)检查零罚权、严格正罚权、选权后交集和指定初值。用[反例 58、59](Assumptions.md#penalty-58)核对正权加强版，用[独立下游](../integration/Downstream/IntegralDemo/Penalty.lean)验证原有两条非负权命题的调用。 |
| 所称可行性对应哪一个问题、哪一个时间范围？ | 对照[定义 4.1–4.3](Chapter4Coverage.md#first-order)核验原行与增广行的共同输入、实际反馈、保持段和允许后继。逐项检查相对阶、增益斜率、符号变化处的可微性及初值，参阅[反例 60–63](Assumptions.md#units-60)。把代数候选用于实际导数时，核对原输出与辅助障碍的[经典可微性](Chapter4Coverage.md#classical-candidate)，对照[反例 69](Assumptions.md#candidate-kink-69)、[光滑正例](../Tests/ClassicalCandidate.lean)和[下游调用](../integration/Downstream/IntegralDemo/Feasibility.lean)。 |
| 候选表达式的定义域和延拓是否明确？ | 写清空域处理、域内或全局相等以及环境输入量词。式 (4.16) 应保留指定延拓，或证明[替换后的行一致](Chapter4Coverage.md#candidate-domain)。区分系数相同、物理可行输入集相同和与原行相交后相同。核验[反例 72](Assumptions.md#candidate-extension-72)与[切向正例](../Tests/CandidateTangent.lean#L72)。 |
| 端点证书能否用于当前采样段？ | 明确时钟、正时长、保持输入、解和端点。若结论涉及段内时刻，给出[指定保持段证书](Chapter4Coverage.md#certified-hold)或证明局部见证与实际解匹配。核验闭段旧命令和切换后新命令的区别，检查[反例 74](Assumptions.md#rotation-hold-74)及[下游切换测试](../integration/Downstream/IntegralDemo/Held.lean#L224)。 |
| 终点结论是否已经包含在假设中？ | 先测试用给定输入作见证能否直接推出余量非负。需要比较时分开写行值、输入合法性和初值。若只检查半开段，明确正时长或单点初值、左极限和切换规则。分别验证终点存在、实际新命令及下一段，参见[两条证明路线](Chapter4Coverage.md#hold-endpoint)和[反例 75](Assumptions.md#endpoint-switch-75)。 |
| 附加残差是否真正约束控制？ | 分别核对输入界内的原行、原行与辅助行交集、原行与残差交集。用[严格收缩正例](../Tests/Counterexamples/DirectResidual.lean#L83)与[反例 76](Assumptions.md#direct-residual-76)检验空集和保守性。逐点可行、固定轨迹可行、允许换控制的整段存在与积分最优性分别举证。 |
| 全域一阶能否直接推出 CBF 证书？ | 分别核验正则性和输入上确界。零水平集上检查所有合法输入的统一上界，见[反例 77](Assumptions.md#acc-boundary-77)。受限证书说明限制的量词、增益覆盖范围和域保持所需的额外依据。 |
| 精确裕度和保守水平能否共用一个状态残差？ | 先在有效域内求导，再比较同一状态下两个不同合法输入的残差。区分内部退化、零水平集正则性和系数匹配，见[反例 78](Assumptions.md#acc-degree-78)。多行可行性另给[共同输入](../Tests/ACCRestricted.lean#L46)。 |
| 目标被允许，是否能由指定控制器触达？ | 依次核对参数条件、可行轨迹、指定策略的执行存在性和所有执行的触达结论。区分精确触达、容差内接近及长期极限，参阅[反例 79](Assumptions.md#optimal-target-79)。 |
| 误差估计需要几次决策？ | 核对每个保持段的实际动力学和时长。仅给出 $N$ 个决策时，检查首点、段内及终点是否仍成立，避免预设第 $N+1$ 个决策。分别测试[零段和单段](../Tests/ACCOptimalPrefix.lean)、[独立下游](../integration/Downstream/IntegralDemo/TrackingError.lean)。 |
| 制动距离集内的点态可行能否跨越保持段？ | 固定实际硬行、代价及松弛项，给出同一初态的最优性、真实解存在性、段内界与后继全部输入的判据。区分旧输入继续合格和可以重选输入，核查加速度界是否覆盖全段。参见[反例 80](Assumptions.md#stopping-hold-80)。 |
| 间距判据的必要性针对哪些轨迹？ | 写明初始闭合速度符号和轨迹量词。检查见证是否属于实际模型，分别核验[固定控制的保守性](../Tests/ACCStoppingHold.lean#L98)与[初始远离时的全轨迹正例](../integration/Downstream/IntegralDemo/StoppingMargin.lean#L109)。
| 点态最优能否推广到积分最优？ | 核对初值、时域、可行集、实际解、松弛、终端条件与可积性。区分同一状态的决策比较和各自状态上的轨迹比较，参阅[反例 81](Assumptions.md#acc-cost-81)。 |
| 机器人通过有限次 QP 判定能推出什么？ | 参照[双圆盘案例](Chapter5Coverage.md#composite)，先核实实体半径、禁入区与退化点。固定初态域、增益、时钟、代价和控制器量词。分别登记判定次数、完整保持段、采样间安全、下一次可行性及目标进展。记录真实轨迹、最优解选择和图表分母，区分构造分数与实测模型。重放[反例 97–101](Assumptions.md#horizon-97)及[独立下游](../integration/Downstream/IntegralDemo/Horizon.lean)。 |
| 加入或替换学习行后，哪些保证仍然成立？ | 对照[式 (5.22)](Chapter5Coverage.md#augmented)的物理行与学习行，检查各自相对阶、共同输入、目标与松弛不变性。区分点态和后继可行。记录原始抽样、初筛、实际调用数、负标签证据、固定测试集和严格停止规则。声明外部学习与抽样前提。泛化要给覆盖裕量或物理迁移条件，重放[反例 92–96](Assumptions.md#augmented-92)。 |
| 一条负回放是否排除所有正路径？ | 先固定起点、旧模型、参数及深度。区分指定试验、共用选择器与每条记录各选一个控制。分别核查可达前缀上的物理输入唯一性、最优解存在性与整段解存在性。参见[反例 102](Assumptions.md#choice-102)及[缺记录回归](../Tests/ReplayMissing.lean)。 |
| 允许缩短采样深度就能保留原判定吗？ | 固定参数、时钟、孤立障碍、物理可行域与选解语义。先说明判定深度和保持段数，再分别证明两向蕴含。规则性允许恒假，单步替代完整窗口须核对[充要条件](TheoremIndex.md#learn-135)。参见[反例 103](Assumptions.md#depth-103)。 |
| 停止达标能否交付模型并满足样本目标？ | 记录抽样、退样、保留、失败、调用和深度。区分两种分母，验证阈值处的严格性，检查首停前是否确有模型更新。对照[反例 104](Assumptions.md#rate-104)与[修正条件](TheoremIndex.md#learn-154)。 |
| 采样最优性能否支持整段执行与递归可行性？ | 明确查询次数和实际段数。分别核对两组保持裕量、核心共同输入、取优、逐段解存在及终点决策。区分[已有窗口](TheoremIndex.md#learn-159)与[构造执行](TheoremIndex.md#learn-163)，复验[反例 105](Assumptions.md#hold-105)和[裕量取等](../Tests/AugmentedHold.lean#L120)。 |
| 首次激活评分能否作为精确梯度目标？ | 固定回放和观测模式，检查窗口、切换值和更早零点。网格需验证索引稳定或另证跨分支可微，连续事件可用[横截条件](TheoremIndex.md#learn-175)。区分[邻域真实评分](TheoremIndex.md#learn-168)、点值一致的代理与无评分，复验[反例 106](Assumptions.md#score-106)及[独立下游](LibraryUsage.md#score-derivative)。 |
| 返回值保证能否确定算法 1 的分支？ | 分别核对平衡样本、起点、各轮扰动与回放，区分全缺、部分补零与实测零。保留[反例 107](Assumptions.md#priority-107)及[严格停机](TheoremIndex.md#learn-194)。回退须从原点去掉分类器行重解、复验并检查同分情形。用[合法前缀](TheoremIndex.md#learn-181)核对 QP 无解，另查未达目标、成功无分、评分恶化及[下游复用](LibraryUsage.md#search-priority)。 |
| 高阶代数行能否解释为沿解的真实变化率？ | 分别核对正阶、相对阶、初始层、各层剩余导数阶数与低阶输入项。若使用展开式，检查分项求导和输入系数一致性。保留[反例 108](Assumptions.md#power-108)、[线性对照](../Tests/PowerChain.lean#L167)与[零阶检查](../Tests/RowDerivative.lean#L29)。对亚线性幂说明实际层值是否避开零点，并分开登记单次求解与统一筛选。用[独立下游](LibraryUsage.md#power-regularity)核对端点求导。 |
| 如何从状态分类推到可行性前向不变？ | [第 5.2.1–5.2.3 节](Chapter5Coverage.md#theorem51)固定标签时域和选解规则，区分逐项与联合、样本与全域。核验各层初值、实际共同输入、全局解存在性和所有起点的覆盖。对原 OCP 明确重启时长，单独给出可行见证。 |
| 逐时重启是否有可执行的全局轨迹？ | 明确解的初态和时间域，分别给出所有解保持可行与每个域内起点有解的证据。用[反例 109](Assumptions.md#escape-109)检验空真。若拼接局部段，须证明同一向量场、端点一致和时间覆盖。用[一般二阶调用](LibraryUsage.md#global-restarts)提取一条全局解及其每时刻的新计划，避免预设下一次可行。 |
| 精确标签能否由连续分数实现？ | 写清比较域、接受阈值、标签来源及连续性作用于 $H$ 还是 $H\circ z$。恒等特征检验相对闭性，一般特征检验负类特征是否落入正类特征的闭包。用[反例 110](Assumptions.md#half-open-110)验证有限时域端点，另查空类与受限域。若使用保守内域，分别验证无误收、相对阶、输入可行性及实际执行，参见[下游复用](LibraryUsage.md#continuous-labels)。 |
| 多条物理约束由谁同时满足？ | 将轨迹和输入的存在量词放在全部行与时间之前。核对输入盒、实际起点、局部时钟和闭段两端。分别证明同一计划的双向转换、[原时长重启](Chapter5Coverage.md#joint-restarts)及全局解存在。用[反例 111](Assumptions.md#joint-111)区分剩余时长、完整时长与当前 QP。若用光滑编码，只转移已证的物理条件。若拼接分段轨迹，核对切换速度。 |
| 反馈训练首停能否支持部署域结论？ | [两轮实测判据](Chapter5Coverage.md#feedback-rounds)须从空模型开始，按当轮模型复核 QP 标签、退样、分母与严格阈值。训练只能读取所选观测，单列划分假设。提取实际替换和首次停止，复验[反例 112](Assumptions.md#feedback-112)的未见点及补抽。若结论涉及域外，须证明穷尽抽样、共同输入余量覆盖、稠密延拓或其他独立依据。 |
| 平移能否保留指定的反馈回放？ | 先列清结论涉及的对象。初筛、高阶初始层、点问题非空性、逐决策可行性及最优性分别核验。记录[原可行域上的共同输入判据](Chapter5Coverage.md#translated-replay)、目标、时钟、轨迹和选解条件，保留正反两个方向以及首次失败的调用计数。覆盖空模型和已有模型，复验零平移、非零平移和[反例 113](Assumptions.md#translated-113)。若推广到重新训练，再检查划分与拟合。 |
| 每个障碍单独有解时，联合 QP 一定可行吗？ | 固定同一初态和输入盒，分别检查各行最大值与同一输入下最小残差的最大值。核对[端点与达到极值的输入](TheoremIndex.md#con-037)，单列代价最优解的存在性。比较[反例 114](Assumptions.md#pair-114)的物理轨迹、真实硬行、松弛和首次失败记录。修改增益或输入界时写明保持不变的量与保证时域，并在[另一系统](LibraryUsage.md#opposed-rows)上交叉验证。 |
| 能否由两条相同的成功标签判断学习约束对行程的影响？ | 固定起点、时钟、物理任务与代价，分别验证完整回放，覆盖最后一段。区分逐次最优与整段最优。若结论涉及所有回放，要证明决策和轨迹的一致性或给出统一界。核验[采样间安全](Chapter5Coverage.md#braking-loss)、行程基准、实际输入平方加权和和严格终点界。保留[反例 115](Assumptions.md#cap-115)及[制动时机对照](LibraryUsage.md#braking-loss)。 |
| 给定试验有评分，能否称为求解或执行？ | 对固定分数要核对首次取等下标及对应障碍值。逐点最优、实际保持段、完整回放与目标验收分别提供证据。记录式 (5.3) 的罚权是否固定，勿从点可行集相同推出同一最优轨迹。见[评分与执行](Chapter5Coverage.md#score-evidence)及[反例 116](Assumptions.md#score-116)。 |
| 表中数字能支持什么结论？ | 明确标注读数、单位、分母、舍入规则和适用范围。训练结果、计时与轨迹图均保留实验条件。用测试模块复核数字推论，只有不依赖具体读数且符合标准的一般定理进入主库。见[反例 117](Assumptions.md#table-117)和[三种分母及精度假设](Chapter5Coverage.md#failure-counts)。 |
| 学习参数的“可行”具体指什么？ | 区分预测接受、方向 LP 可行、固定执行成功、最优执行存在及采样间安全。检查首激活是否取得、终端容差、回退分支、选解与参数域，见[第 5.1 节](Chapter5Coverage.md#search)和[反例 82–87](Assumptions.md#fit-82)。 |
| 目标平移是否保持最小点？ | 对照[积分差判据](TheoremIndex.md#ocp-029)验证平移总量相同或逐条控制差值。仅有移项不同不足以证明排序逆转，须提供[严格不等式](../integration/Downstream/IntegralDemo/CostComparison.lean#L146)。
| 有限时域内是否还需下一次求解？ | 明确时域端点、采样周期和末段截短约定。核对当前及下一采样时刻、第二段非空性、实际轨迹的端点、后继存在性和所有允许分支的可行性。分开记录终点检查、域内求解和整段安全，见[两秒与四秒对照](Chapter4Coverage.md#finite-horizon)。
| 光滑下界中的见证与实际控制分别承担什么条件？ | 对照[下界判据](Chapter4Coverage.md#lower-bound)，逐项核对缩放符号、物理输入集、下界初值、所经状态可微性、解留域以及实际比较行。说明有无统一极值输入，区分逐点存在、实际输入满足原行及多行联合可行。核验[跨越折点](../Tests/LowerBoundCrossing.lean#L100)和[反例 73](Assumptions.md#lower-initial-73)。 |
| 逐点共同输入是否由整段解实现？ | 固定初值、时域和问题数据，查明作用于实际轨迹的输入。证明[整段可行](Chapter4Coverage.md#realized-input)时核验解存在的依据，区分控制器选择失败和所有合法输入均失败。参见[反例 70](Assumptions.md#candidate-escape-70)、[短时域正例](../Tests/Counterexamples/CandidateEscape.lean#L175)及[完整反馈正例](../integration/Downstream/IntegralDemo/Feasibility.lean#L252)。 |
| 能否把一步最优保持推广到任意步？ | 分别核查[实际分段解的存在](TheoremIndex.md#sd-029)、所有允许后继留域、时钟覆盖和闭段安全。逐时重新求解与旧输入持续满足硬行须区分。对照[反例 68](Assumptions.md#acc-hold-68)和[反例 71](Assumptions.md#hold-conservative-71)，给出[同一执行上的多步测试](../Tests/ACCOptimalExecution.lean#L63)。 |
| 高阶推广能否继承一阶结论？ | 对照[式 (4.22)–(4.27)](Chapter4Coverage.md#high-order)核验递推末行与展开式、最高控制系数及新障碍导数的消去项。区分[选到共同输入](TheoremIndex.md#feas-038)、实际执行、整段解和每个后继。用[反例 64](Assumptions.md#high-degree-64)、[反例 65](Assumptions.md#high-candidate-65)、[多约束测试](../Tests/HighOrderFamily.lean)和[独立下游](../integration/Downstream/IntegralDemo/HighOrder.lean)核验边界。 |
| 使用保守裕度或归一化时如何保留原结论？ | 对照[例 4.4](Chapter4Coverage.md#acc-example44)检查不等式方向、缩放的正性、实际求导的函数及残差是否仍只依赖状态。分别验证点态共同输入、实际执行、给定时域和局部解存在性，用[反例 66 和正例](Assumptions.md#case-66)核对量词及全域证书的适用边界。 |
| 如何核对输入约束与图中单位？ | 在同一决策上写清单位、正比例因子和阻力等平移项。核对上下界与反算公式，分别检查误拒和误收。把[模型精确值与位图估读](Chapter4Coverage.md#acc-units)分列，标明待确认的绘图变量。 |
| 如何审查带松弛的采样 QP？ | [式 (4.36)](Chapter4Coverage.md#acc-matrix)逐行核对系数与右端符号、单位、松弛权限及目标常数。分别验证逐点可行、最优解、保持段存在、采样间安全和后继可行。用[反例 67–68](Assumptions.md#acc-matrix-67)检查是否误用了物理约束或量词。 |
| 索引中的数学结论是否与 Lean 返回类型一致？ | [P3-01](Chapter3Remediation.md#p3-01-evidence) 将 HSD-007、HSD-010 直接返回的集合成员关系放在“数学结论”栏。将证明用到的逐行符号和输入条件另列为“中间事实”，注明提取接口和额外假设，分别用库内及独立下游调用核验。 |
| 全称条件能否提供所需的存在见证？ | [P3-02](Chapter3Remediation.md#p3-02-evidence) 分别测试空指标类型和非空实例。检查极值假设是否包含取到极值的指标，并区分给定扩展的证书与原系统的方向族条件。见[量词对照](Assumptions.md#channel-family)。 |

<a id="record"></a>

## 五、入库记录模板

按[索引维护规则](TheoremIndex.md#maintenance)登记后，可将下表用于变更说明或研究记录。每个版本引用自己的索引条目，分别说明假设与验证证据。

| 记录项 | 填写内容 |
| --- | --- |
| 索引条目 | 稳定编号、中文名称、英文名称、条目链接及对应的历史记录或无需追加的原因。 |
| 章节归属 | 列出核定的章节、清单记录、索引来源和覆盖表回链。变更归属时说明依据。 |
| 来源与版本 | 文献、编号和页码，或原创问题。注明原命题、条件版本或推广。 |
| 数学命题 | 研究对象、量词、时间域、假设、结论和未覆盖的情形。 |
| 公开接口 | Lean 声明全名、源码行链接、导入路径及必要的前置引理。 |
| 验证状态与证据 | 当前状态、调用示例、正例、必要的反例、`lake test` 和内核重放结果。 |
| 进度与复核 | 对应清单项、CI 结果、尚未解决的问题及适用限制。 |

# CBF 理论库定理入库流程与验收标准

适用于 `ILeanSafeAutonomyCBF` 中新增或修订的公共定理与可复用引理，包括原书命题、其他文献的结果和项目原创成果。

**入库以一条可独立调用的 Lean 声明为单位。** 同一条原书定理可以对应多个版本。每个版本都要说明证明了什么、依赖什么假设、如何导入和检验。只有满足下列十项标准的版本，才可作为已验收的公共成果供后续研究引用。

[入库流程](#process) · [十项标准](#criteria) · [定理 2.1 实例](#example) · [验证命令](#verify) · [记录模板](#record)

<a id="process"></a>

## 一、入库流程

1. **定位来源，写出待证命题。** 记录书名、章节、编号、页码或论文出处。原创结果注明研究问题和提出的命题。先用数学语言写清对象、假设与结论，保留原始表述和项目修订之间的对应关系。
2. **审查假设，检验边界情形。** 逐项核对定义域、量词顺序、初值、时间区间、正则性和解的存在性。若有歧义，分别写出不同解读。若某个版本被反例否定，记录失败的具体推断，再明确可证版本增加了什么条件。
3. **分析依赖，确定模块。** 先查 Mathlib 和本库，按[模块依赖清单](Architecture.md#modules)放置声明。将可独立复用的数学结论提取到适当的基础模块。仅服务于当前证明的技术引理可用 `private theorem`。用数学含义命名，原书编号写入注释和索引。
4. **形式化并证明。** 在 `SafeAutonomyCBF` 或其子命名空间中写出 Lean 类型，逐项对照数学命题后再完成证明。将额外前提显式写入声明，避免通过全局公理引入未经证明的结论。
5. **验证并公开。** 构建目标模块，检查声明类型、证明和公理依赖。用 `public theorem` 或 `public section` 公开声明。若已有公开导入路径，无须逐条登记。新增核心模块时，通过适当的 `public import` 路径接入[总入口](../ILeanSafeAutonomyCBF.lean)。按设计独立使用的专题模块注明直接导入路径。
6. **从调用方测试。** 在库目录外通过预定入口调用定理，实际提供所需假设。加入正例，必要时补充边界例和反例。测试中的反例可以证明某种弱化无效。若它本身需要跨模块复用，再按同一标准将其公开。
7. **登记、复核并维护。** 本地验证通过后，更新[原书清单](BookMap.md#update)中的对应验收项，刷新 README，并让持续集成运行相关检查。若后续修改使证明失效或改变适用范围，同步修订测试和记录，失效项恢复为未完成。

<a id="criteria"></a>

## 二、十项入库标准

| 编号 | 标准 | 验收依据 |
| --- | --- | --- |
| 1 | 数学严谨性 | 已核对假设、量词、定义域、时间域和结论。若有补充假设或推广，已说明与原命题的差异。 |
| 2 | 来源可追溯 | 可从声明注释或文档定位原书、论文或原创研究问题，也能从来源找到 Lean 声明。 |
| 3 | 模块归属 | 文件按数学职责组织，依赖方向符合架构，未引入循环导入或重复定义。 |
| 4 | 形式化证明 | 目标模块构建成功，相关声明通过 Lean 内核检查和库声明重放。 |
| 5 | 证明完整性 | 证明及其依赖中没有 `sorry`、`admit` 等占位证明，公理查询结果中没有 `sorryAx`。 |
| 6 | 公理审查 | 已核查 `#print axioms` 的输出。额外依赖均有来源和说明，未以自设公理替代待证结论。 |
| 7 | 可复用性 | 独立文件通过约定入口导入，能用公开名称或点记号调用，并得到预期类型的结论。 |
| 8 | 回归测试 | 有适当的应用实例。涉及量词歧义、退化情形或假设弱化时，有针对性的检验或反例。 |
| 9 | 文档登记 | 记录了声明名、源码链接、适用范围和验证证据。涉及原书路线的任务已同步清单与 README。 |
| 10 | 持续集成 | 构建、相关测试、内核重放和进度检查均通过。新增独立测试已纳入 [CI 工作流](../.github/workflows/lean_action_ci.yml)。 |

**判定范围。** 只证明了补充条件下的命题时，按该条件版本登记。若原始命题仍待证明，单列未完成项。反例应注明它否定的具体命题。手算结果、数值仿真和证明草稿可以记录为研究进展，不能据此勾选已证明。

<a id="example"></a>

## 三、实例 · 定理 2.1 的前向不变性

**来源。** Xiao、Cassandras、Belta 著 *Safe Autonomy with Control Barrier Functions: Theory and Applications*，§2.3，印刷第 13 页，PDF 第 30 页。对应[路线第 4 项](BookMap.md#step-4)。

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

`#check` 显示声明类型，`#print` 用于查看声明和证明，`#print axioms` 列出传递依赖的公理。本例两个版本的公理依赖均为 `propext`、`Classical.choice` 和 `Quot.sound`。复核其他定理时应读取各自的查询结果。

### 4. 用正例和反例核对量词

[第 2 章测试](../Tests/Chapter2.lean) 取 $\dot x=u$、$b(x)=x$、$\alpha(s)=s$。反馈 $u=-x$ 与时间输入 $u=0$ 分别检验两个版本。

同一文件中的 `path_only_counterexample` 取 $u(t)=-2t$、$x(t)=-t^2$。只检查这条轨迹尚安全的时刻，实际只检查了 $t=0$，而 $x(1)=-1$。反例否定的是把“所有安全状态”弱化为“这条轨迹尚安全的时刻”的推断。它保留在测试目录中，未通过总入口导出。

<a id="verify"></a>

## 四、验证命令与检查范围

在仓库根目录使用项目锁定的 Lean 与 Mathlib 版本。下面列出当前库的本地验证命令。对于单独导入的新模块，另用 `lake build` 加模块全名显式构建，并运行相应测试。

```powershell
lake build
lake env lean -DwarningAsError=true Tests/Chapter2.lean
lake env lean -DwarningAsError=true Tests/PublicAPI.lean
lake env lean -DwarningAsError=true Tests/Foundations.lean
lake env leanchecker --verbose ILeanSafeAutonomyCBF
```

- [Chapter2](../Tests/Chapter2.lean) 检验具体应用、反例和关键公理依赖。[PublicAPI](../Tests/PublicAPI.lean) 仅导入总入口，检验通用调用。[Foundations](../Tests/Foundations.lean) 直接导入基础模块，检验区间解和标量估计。
- `leanchecker` 通过内核重放库声明。仍须人工对照原命题与 Lean 类型，阅读公理清单。打印公理依赖的命令本身不会拒绝额外公理。

涉及路线进度变更时，先在 [BookMap.md](BookMap.md#update) 的相应验收项中写明声明名、源码链接和必要的假设说明，再执行以下命令。

```powershell
lean --run scripts/Roadmap.lean
lean --run scripts/Roadmap.lean --check
```

第一条命令刷新 [README 进度表](../README.md#形式化路线)，第二条只读检查同步状态。[进度脚本](../scripts/Roadmap.lean) 检查清单结构和已勾选项的 Lean 文件路径。声明是否确实存在、能否按预期使用，需由 Lean 调用测试确认。

<a id="record"></a>

## 五、入库记录模板

可将下表用于变更说明或研究记录。同一原书定理有多个版本时，分别写清各自的假设与证据。已有源码注释和清单能说明的内容可直接引用链接。

| 记录项 | 填写内容 |
| --- | --- |
| 来源与版本 | 文献、编号和页码，或原创问题。注明原命题、条件版本或推广。 |
| 数学命题 | 研究对象、量词、时间域、假设、结论和未覆盖的情形。 |
| 公开接口 | Lean 声明全名、源码链接、导入路径及必要的前置引理。 |
| 验证证据 | 调用示例、正例、必要的反例、公理查询结果和内核重放结果。 |
| 进度与复核 | 对应清单项、CI 结果、尚未解决的问题及适用限制。 |

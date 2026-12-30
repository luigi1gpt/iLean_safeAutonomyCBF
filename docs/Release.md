# 项目版本与发布预检

[项目首页](../README.md) · [版本记录](../CHANGELOG.md) · [编号历史](TheoremIndex.md#history) · [只读预检](../.github/workflows/release-check.yml)

## 升级工具链与发布项目

| 变更 | 版本依据 | 操作 |
| --- | --- | --- |
| Lean 或 Mathlib 升级 | [Lean 工具链](../lean-toolchain)、[Lake 依赖与锁定版本](../lake-manifest.json) | 更新依赖和下游工具链，重新运行完整 CI。单独升级不会创建项目标签或 Release。 |
| 理论库正式发布 | [Lake 项目版本](../lakefile.toml)的顶层 `version` | 准备对应的版本记录和定理历史，在默认分支同一提交上完成预检，再由维护者单独发布。 |

正式项目标签采用 `vX.Y.Z`。工具链使用自己的版本号。例如，`v0.1.0`、`v0.2.0`、`v0.3.0` 均使用 Lean 与 Mathlib `v4.37.0-rc2`。定理历史的 `v0.2.0-dev` 与 `v0.3.0-dev` 标记保留了开发阶段的新增记录。使用已发布的代码时，请引用正式版本标签。

<a id="candidate-v0-7-0"></a>

<a id="v0-7-0"></a>

## v0.7.0 发布验证记录

**[v0.7.0](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/releases/tag/v0.7.0) 于 2026 年 12 月 30 日（北京时间）正式发布。** 第 7 章未知动力学与事件触发控制新增 71 个专题模块、436 条公开定理与引理、24 个编号反例和 32 个下游模块。全库共 269 个专题模块、1592 条公开定理与引理、168 个编号反例和 92 个下游模块。Lean 与 Mathlib 均为 `v4.37.0-rc2`。

| 核验环节 | 证据与结果 |
| --- | --- |
| 复审与准备 | [PR #81](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/81) 合入 [`8838bfb`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/8838bfba1dafa26734e6f10ae37f4708d8a72ab6)，[主分支 CI #258](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52579312963) 通过。[第 7 章最终复审报告](第7章_最终复审与版本发布条件核查_8838bfb.pdf)确认初审 18 项全部关闭。[PR #82](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/82) 收录该报告并完成[9 项 P3 和两项版本准备](Chapter7Remediation.md#final-review)。与复审基线相比，Lean 源码、工具链、依赖锁和定理历史保持不变。 |
| 接口兼容 | [编号历史](TheoremHistory.tsv)保留 `v0.6.0` 的 1156 条公开记录及原类型指纹。新增的 436 条记录保留 `v0.7.0-dev` 标记，含 MDL 22 条、EVT 414 条。 |
| 发布基线 | [主分支 CI #261](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52700829091) 和[只读发布预检 #7](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52704771828) 均通过，验证提交 [`04728bed677428065fa6bb4cdd22fdf8a4e0caef`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/04728bed677428065fa6bb4cdd22fdf8a4e0caef)。 |
| 标签身份 | 附注标签 `v0.7.0` 的对象号为 `045bde5cd8fd714cd7cce8a19f3a05bb705b5b94`。远端标签解引用后指向上述发布提交。 |
| 标签验证 | [标签 CI #262](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/52752062430) 的 `build` 和 `release-check-tests` 均通过。主库 270 个模块（含总入口）、示例 142 个、测试 425 个、下游 92 个，合计 929 个模块均通过 Lean 内核重放。 |
| 外部引用 | 全新 Lake 项目通过 [Git 依赖](LibraryUsage.md#public-dependency)匿名获取正式标签。锁文件中的 `inputRev` 为 `v0.7.0`，`rev` 与实际签出的提交均为上列发布基线。 |

**独立下游复验。** 仅复用 9 个已核对版本的第三方依赖缓存，从标签源码构建主库。只导入 `ILeanSafeAutonomyCBF` 即可查询全部 1592 条公开声明。5 条不依赖公理，其余 1587 条仅使用 `propext`、`Classical.choice` 和 `Quot.sound` 中的公理。`Tank` 和 `IntegralDemo` 共 92 个模块，均通过编译和内核重放，警告按错误处理。另核对了 [EVT-051](TheoremIndex.md#evt-051)、[EVT-053](TheoremIndex.md#evt-053) 和 [EVT-133](TheoremIndex.md#evt-133) 的下游证明，确认三个示例都直接调用了对应定理。

**使用指南。** 标签快照的 [`UnknownACC` 片段](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/blob/v0.7.0/docs/LibraryUsage.md?plain=1#L4120) 在 `import all` 之前漏写了 `module`。主分支的[使用指南](LibraryUsage.md)已补上这一行，未改动示例源文件或正式标签。修正后的 87 段带导入的 Lean 代码均已逐段编译。79 段在按标签安装并配置示例的下游工程中验证，8 段依赖 `Examples` 或 `Tests`，在发布基线的源码仓库中验证。另有 18 段需要上下文的片段，未计入独立编译数。

**示例复现。** 使用[同一标签的示例文件](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/tree/v0.7.0/integration/Downstream)，按[下游配置](LibraryUsage.md#downstream-examples)构建两个目标。标签快照保留发布预检时的候选说明，正式发布记录收录在主分支。复核预检请查看上表中的原始运行记录。标签创建后再次预检会触发重复标签检查。

<a id="candidate-v0-6-0"></a>
<a id="v0-6-0"></a>

## v0.6.0 发布验证记录

**[v0.6.0](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/releases/tag/v0.6.0) 于 2026 年 12 月 27 日（北京时间）正式发布。** 第 6 章自适应控制障碍函数新增 44 个专题模块、273 条公开定理与引理、27 个编号反例。全库共 198 个专题模块、1156 条公开定理与引理、144 个编号反例。Lean 与 Mathlib 均为 `v4.37.0-rc2`。

| 核验环节 | 证据与结果 |
| --- | --- |
| 复审与准备 | [最终复审报告](第6章_最终复审与版本发布条件核查_271b703.pdf)核查了 [`271b703`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/271b703746604f3d5d997442a294748c5118d6ca)。初审 17 项全部关闭。[PR #67](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/67) 收录报告并完成[7 项 P3 和两项版本准备](Chapter6Remediation.md#final-review)。Lean 源码、依赖锁和编号历史与复审快照相同。 |
| 接口兼容 | [编号历史](TheoremHistory.tsv)保留 `v0.5.0` 的 883 个编号及原类型指纹。新增的 273 条记录沿用 `v0.6.0-dev` 标记，包含 PACBF 133 条、RACBF 93 条、ADA 44 条、DYN 3 条。 |
| 发布基线 | [主分支 CI](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/51988423934)和[只读发布预检](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/51991055159)均通过，验证提交 [`cfd7f5fd37bd3139ad81dcf95246db8fccc0e0c5`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/cfd7f5fd37bd3139ad81dcf95246db8fccc0e0c5)。 |
| 标签身份 | 附注标签 `v0.6.0` 的对象号为 `861272b673b4b5efb3bc283333f7e734e63cb51d`。远端解引用所得提交与发布基线一致。 |
| 标签推送 | [标签 CI](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/51993669301) 的 `build` 和 `release-check-tests` 均通过，覆盖主库、文档与架构、定理与公理审计、下游构建、内核重放及发布脚本测试。 |
| 外部引用 | 全新 Lake 工程通过 [Git 依赖](LibraryUsage.md#public-dependency)获取标签。锁文件的 `inputRev` 为 `v0.6.0`，`rev` 为 `cfd7f5fd37bd3139ad81dcf95246db8fccc0e0c5`，与实际检出的提交一致。 |

**独立下游复验。** 仅复用 9 个版本已核对的第三方依赖缓存，从标签源码构建 199 个主库模块（含总入口）。只导入 `ILeanSafeAutonomyCBF` 即可查询全部 1156 条公开声明。5 条不依赖公理，其余 1151 条仅依赖 `propext`、`Classical.choice` 和 `Quot.sound` 中的公理。`Tank` 和 `IntegralDemo` 共 60 个模块，均通过编译与内核重放，警告按错误处理。

**使用指南。** [使用指南](LibraryUsage.md)中含独立导入的 71 段 Lean 代码均已逐段编译。64 段在按标签安装并配置示例的下游工程中验证，7 段依赖 `Examples` 或 `Tests`，在发布基线的源码仓库中验证。另有 18 段需要上下文的代码片段，未计入独立编译数。

**示例复现。** 请使用[本版的示例文件](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/tree/v0.6.0/integration/Downstream)，按[下游配置](LibraryUsage.md#downstream-examples)构建两个目标。标签快照保留发布预检时的候选说明，正式发布记录单独收录在主分支。请通过上表链接查阅原预检，已创建的标签会触发重复标签检查。

<a id="candidate-v0-5-0"></a>
<a id="v0-5-0"></a>

## v0.5.0 发布验证记录

**[v0.5.0](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/releases/tag/v0.5.0) 于 2026 年 12 月 24 日正式发布。** 第 5 章新增 38 个专题模块、304 条公开定理与引理、36 个编号反例。全库共 154 个专题模块、883 条公开定理与引理、117 个编号反例。保留 `v0.4.0` 的 579 个编号及原类型指纹。新增记录沿用 `v0.5.0-dev` 标记。Lean 与 Mathlib 均为 `v4.37.0-rc2`。

| 核验环节 | 证据与结果 |
| --- | --- |
| 复审与准备 | [最终复审报告](第5章_最终复审与版本发布条件核查_9a9d00c.pdf)核查了 [`9a9d00c`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/9a9d00c78ce0a5682b7bbe96e141c13878a6cefd)。初审 17 项均已关闭。[PR #51](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/51) 完成[七项 P3 与两项版本准备](Chapter5Remediation.md#final-review)，保留原 Lean 源码、依赖锁和编号历史。 |
| 发布基线 | [主分支 CI](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/51472222400) 与[只读发布预检](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/51474826695)均通过，验证提交 [`1b80410d2423545b8bee7b10859a8435a62dcf09`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/1b80410d2423545b8bee7b10859a8435a62dcf09)。 |
| 标签身份 | 附注标签 `v0.5.0` 的对象号为 `911c61ebe070c13da5ed579660d19e25bc6b8db0`。远端解引用所得的提交与发布基线一致。 |
| 标签推送 | [标签 CI](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/51475717038) 的 `build` 和 `release-check-tests` 均通过，覆盖主库构建、文档与架构检查、公理与编号审计、下游构建、内核重放及发布脚本测试。 |
| 外部引用 | 全新 Lake 工程从 GitHub 按 [Git 依赖](LibraryUsage.md#public-dependency)拉取标签。锁文件的 `inputRev` 为 `v0.5.0`，`rev` 为 `1b80410d2423545b8bee7b10859a8435a62dcf09`，与检出提交一致。 |

**独立下游复验。** 复用 9 个已核对版本的第三方依赖缓存，从标签源码构建 155 个主库模块（含总入口）。仅导入 `ILeanSafeAutonomyCBF` 即可逐一核对 883 条公开声明。其中 3 条不依赖公理，其余只依赖 `propext`、`Classical.choice`、`Quot.sound` 中的公理。`Tank` 和 `IntegralDemo` 共 36 个模块，均通过编译和内核重放，警告按错误处理。

**复现方式。** 在[独立工程](LibraryUsage.md#downstream-examples)中使用[同一标签的示例](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/tree/v0.5.0/integration/Downstream)。仓库内的路径依赖用于本地联调。标签快照保留预检通过时的候选说明，主分支单独收录正式发布记录。复核本次预检请查阅上表链接，已存在的标签会触发重复标签检查。

<a id="candidate-v0-4-0"></a>
<a id="v0-4-0"></a>

## v0.4.0 发布验证记录

**[v0.4.0](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/releases/tag/v0.4.0) 于 2026 年 12 月 19 日正式发布。** 第 4 章新增 35 个专题模块、197 条公开定理与引理和 24 个编号反例。保留 `v0.3.0` 的 382 个编号。全库共 116 个专题模块、579 条公开定理与引理、81 个编号反例。Lean 与 Mathlib 保持 `v4.37.0-rc2`，新增编号的历史记录保留 `v0.4.0-dev` 标记。

| 核验环节 | 证据与结果 |
| --- | --- |
| 复审与准备 | [最终复审报告](第4章_最终复审与版本发布条件核查_6f3184f.pdf)核查了 [`6f3184f`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/6f3184f6f27cce64229952a45ec11fbfea114b98)。[PR #38](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/38) 完成[四项 P3 及两项版本准备](Chapter4Remediation.md#final-review)，保留 Lean 源码、依赖锁和定理编号历史。 |
| 发布基线 | [主分支 CI](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50436617126) 与[只读发布预检](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50437648001)均通过，验证提交 [`2027c3f10c8523db4437c9fc71184c00d9484672`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/2027c3f10c8523db4437c9fc71184c00d9484672)。 |
| 标签身份 | 附注标签 `v0.4.0` 的对象号为 `36db837d6db1d727dc87faee6fba1cd81ccee3e5`。远端解引用后的提交与上述基线一致。 |
| 标签推送 | [标签 CI](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50438220871) 的 `build` 和 `release-check-tests` 均通过，覆盖 Lean 构建与审计、文档和架构、下游、内核重放及 13 项离线发布脚本测试。 |
| 外部引用 | 全新 Lake 工程以 [Git 依赖](LibraryUsage.md#public-dependency)拉取标签。锁文件中 `inputRev` 为 `v0.4.0`，`rev` 为 `2027c3f10c8523db4437c9fc71184c00d9484672`。 |

**独立下游复验。** 复用 9 个锁定的第三方依赖缓存，从标签源码构建全部 117 个主库模块（含总入口）。仅导入 `ILeanSafeAutonomyCBF` 即可逐一核对 579 条公开声明。3 条不依赖公理，其余只依赖 `propext`、`Classical.choice` 和 `Quot.sound` 中的公理。`Tank` 与 `IntegralDemo` 的 16 个模块均通过编译和内核重放，警告按错误处理。

**复现方式。** 使用[正式标签的示例](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/tree/v0.4.0/integration/Downstream)及[独立工程配置](LibraryUsage.md#downstream-examples)。仓库内的路径依赖用于本地联调。标签快照保留预检通过时的候选说明，主分支另行收录正式发布记录。标签已存在，再次以同一版本运行发布预检会触发重复标签检查。

<a id="candidate-v0-3-0"></a>
<a id="v0-3-0"></a>

## v0.3.0 发布验证记录

[第 3 章高阶控制障碍函数理论库](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/releases/tag/v0.3.0)于 2026 年 12 月 18 日（北京时间）正式发布。附注标签 `v0.3.0` 指向 [`555f12d`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/555f12db485a0e396b8e9678a80b4ad92c444dc0)。本版保留 `v0.2.0` 的 155 条公开定理与引理，新增 227 条。第 3 章的定理均按[列出的条件](Chapter3Coverage.md#theorems)引用。

| 核对项 | 证据 |
| --- | --- |
| 复审与准备 | [最终复审报告](第3章_最终复审与版本发布条件核查_a4645ac.pdf)核查了 `a4645ac`。[PR #26](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/pull/26) 完成[五项说明修订](Chapter3Remediation.md#final-review)和两项版本准备，保留 Lean 源码、工具链和定理编号历史。 |
| 发布前验证 | [主分支 CI](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50144736252) 和[只读预检](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50146256225)均验证提交 `555f12db485a0e396b8e9678a80b4ad92c444dc0`。 |
| 标签身份 | 附注标签对象为 `3812f493fb153b3c433df5bc445ebfd5c6a228ae`。解引用后的提交号与发布前验证的提交号一致。 |
| 标签推送 | [标签 CI](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/50148849852) 的 `build` 和 `release-check-tests` 均通过，覆盖主库、示例、测试、独立下游、内核重放及 13 项发布检查测试。 |
| 独立安装 | 新建 Lake 工程，通过匿名 HTTPS 解析 `rev = "v0.3.0"`。实测锁文件的 `inputRev` 为 `v0.3.0`，`rev` 为 `555f12db485a0e396b8e9678a80b4ad92c444dc0`。 |

**下游复验**　只复用锁定的 9 个第三方依赖的本地缓存，从标签源码构建全部 82 个主库模块（含总入口）。通过总入口逐项查询 382 条公开定理与引理并核对公理依赖。3 条不依赖公理，其余声明的依赖均在项目允许的集合内。警告按错误处理，[水箱](../integration/Downstream/Tank.lean)与[积分控制示例](LibraryUsage.md#integral-demo)共 5 个下游模块均通过编译和内核重放。

**调用示例**　[使用指南](LibraryUsage.md)中的 34 段 Lean 代码均已逐段编译。30 段在按标签安装并配置示例的下游工程中验证，其余 4 段依赖仓库的示例或测试模块，在本版源码仓库中验证。

**复现方式**　标签快照保留发布准备时的候选说明。安装本版请按[公开依赖配置](LibraryUsage.md#public-dependency)固定标签。复现两个下游目标时请使用[标签中的示例文件](LibraryUsage.md#downstream-examples)。仓库内的路径联调用于核查当前工作区。

<a id="v0-2-0"></a>

## v0.2.0 发布验证记录

[第 2 章核心理论库](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/releases/tag/v0.2.0)于 2026 年 12 月 16 日（北京时间）正式发布。附注标签 `v0.2.0` 解引用到 [`b9c20371d8313f1d5cbcdbe2fb20682b1b81d377`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/b9c20371d8313f1d5cbcdbe2fb20682b1b81d377)。标签快照保留发布前的候选说明，发布后的引用方法见[使用指南](LibraryUsage.md#public-dependency)。

| 核对项 | 记录 |
| --- | --- |
| 发布前验证 | [主分支 CI](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/49587043637) 与[只读预检](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/49588255578) 验证同一提交。 |
| 远端标签 | 附注标签对象 `43ff23755d53bb7e9eb57a2970a574e41c6615b6` 指向上述提交。下游锁文件中的 `rev` 应为提交号。 |
| 标签推送 | [标签 CI](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/actions/runs/49595778491) 核对 85 个模块、1,477 个声明及 155 条公开定理与引理，并执行 13 项发布检查测试。 |
| 独立下游 | 新建 Lake 项目，通过匿名 HTTPS 解析 `rev = "v0.2.0"`。锁文件中的 `inputRev` 为标签名，`rev` 与上方提交号一致。 |

独立下游从标签源码重新构建主库，仅复用锁定的 9 个第三方依赖的本地缓存。[三条公开定理查询](LibraryUsage.md#reuse)和[采样水箱示例](LibraryUsage.md#tank-sampled)均在将警告视为错误的设置下通过，随后使用 `leanchecker` 重放了 `Tank` 模块。仓库 CI 中的下游项目按本地路径引用主库，两种验证分别覆盖公开标签安装与工作区集成。

正式标签创建后，重复以同一版本号运行发布预检会触发重复标签检查。复核已发布版本时，查看原预检记录并核对远端标签、发布页和下游锁文件。

## 准备候选版本

1. 在发布准备 PR 中核对 Lake 顶层项目版本。在 [CHANGELOG](../CHANGELOG.md) 为本次发布整理独立的二级标题和正文，标题格式为 `## vX.Y.Z · YYYY-MM-DD`。允许在它前面保留“未发布”一节。最新正式版本的标题只出现一次。
2. 保留[编号历史表](TheoremHistory.tsv)已提交的每一行。相对上一个正式标签的新增事件，版本列可以是本次的 `vX.Y.Z-dev` 或 `vX.Y.Z`。不回填旧行，不为发布伪造修订。没有接口事件时允许历史表保持不变。事件类型、声明、指纹及索引一致性由 [Lean 审查](../scripts/CheckAxioms.lean)验证。
3. 完成[本地验证](../README.md#本地验证)和[独立下游验证](../README.md#独立下游验证)，合并到默认分支。记录合并后完整的 40 位提交号，等待该提交的 [Lean Action CI](../.github/workflows/lean_action_ci.yml) 完成。

## 手动运行只读预检

在 GitHub Actions 中选择 **Project release check**，选择 **Run workflow** 和默认分支，填写 `tag` 与 `commit`。前者带 `v`，后者是上一步的完整提交号。该工作流只接受 [手动触发](https://docs.github.com/en/actions/reference/workflows-and-actions/events-that-trigger-workflows#workflow_dispatch)，只申请 `contents: read` 与 `actions: read`，签出后不保留 Git 凭据。

[预检脚本](../.github/scripts/check_release.py)检查以下条件，任何一项失败都应停止发布。

- 输入提交号与本次触发选定的 SHA、本地签出 HEAD、远程默认分支最新提交一致。预检从该提交读取版本文件。
- 使用完整 Git 历史。候选标签须高于现有最高的正式项目标签，且上一正式标签可从候选提交回溯到。候选标签与 Lake 项目版本、最新变更说明和追加历史匹配。
- 在[指定工作流的运行记录](https://docs.github.com/en/rest/actions/workflow-runs#list-workflow-runs-for-a-workflow)中，按仓库、默认分支、`push` 事件和完整 SHA 核对最新一轮 CI。整轮运行和[其中的任务](https://docs.github.com/en/rest/actions/workflow-jobs#list-jobs-for-a-workflow-run) `build`、`release-check-tests` 都必须成功。PR 验证、其他提交的成功结果和已被失败重跑取代的记录都不满足条件。

## 正式发布的边界

预检通过时只输出版本、提交号和 CI 运行编号。预检不会创建或移动标签，不会发布、草拟或修改 Release，也不会限制拥有写权限的维护者在其他入口操作。

获得正式发布授权后，维护者应在操作前再核对分支、CI 和标签是否有变化。有变化时停止并重新预检。新标签必须明确指向已验证的完整 SHA，不能使用可能已前移的分支名替代。核对远端标签解引用后的提交号，再基于该标签和相应的版本记录创建 GitHub Release。已存在的标签不得覆盖。GitHub 的[创建 Release 接口](https://docs.github.com/en/rest/releases/releases#create-a-release)在标签已存在时会忽略 `target_commitish`，所以标签指向需要单独确认。

## 无写权限演练

[回归测试](../.github/scripts/test_release_check.py)读取本仓库真实的工作流文件，在内存中模拟 Git 版本数据与 GitHub API 响应。测试不需要 GitHub 令牌，不访问网络，不操作真实分支、标签或发布对象。CI 中的 `release-check-tests` 任务只有源码读取权限。运行测试需要 Python 3.11 或更高版本，先在本地 Python 环境中安装 `PyYAML==6.0.3`，然后在仓库根目录执行以下命令。

```sh
python -B .github/scripts/test_release_check.py -v
```

演练核对了仅升级工具链、错误分支或提交、重复或倒退的版本、缺失或篡改的历史、CI 跳过或失败、预检期间分支前移等情形。合法候选也要通过，以免误把全部拒绝当成验证成功。首次[远端复验记录](Chapter2Remediation.md#release-verification)包含主分支 CI 结果和一次重复标签测试。后者在 GitHub 中显示失败，只有日志明确指出标签不够新时，才能确认触发了预期的检查。每次正式发布仍需对新候选和对应提交单独预检。

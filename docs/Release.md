# 项目版本与发布预检

[项目首页](../README.md) · [版本记录](../CHANGELOG.md) · [编号历史](TheoremIndex.md#history) · [只读预检](../.github/workflows/release-check.yml)

## 升级工具链与发布项目

| 变更 | 版本依据 | 操作 |
| --- | --- | --- |
| Lean 或 Mathlib 升级 | [Lean 工具链](../lean-toolchain)、[Lake 依赖与锁定版本](../lake-manifest.json) | 更新依赖和下游工具链，重新运行完整 CI。单独升级不会创建项目标签或 Release。 |
| 理论库正式发布 | [Lake 项目版本](../lakefile.toml)的顶层 `version` | 准备对应的版本记录和定理历史，在默认分支同一提交上完成预检，再由维护者单独发布。 |

正式项目标签采用 `vX.Y.Z`。工具链使用自己的版本号。例如，`v0.1.0` 和 `v0.2.0` 均使用 Lean 与 Mathlib `v4.37.0-rc2`。定理历史的 `v0.2.0-dev` 标记保留了开发阶段的新增记录。使用已发布的代码时，请引用正式版本标签。

<a id="candidate-v0-3-0"></a>

## v0.3.0 候选版本

第 3 章[最终复审](第3章_最终复审与版本发布条件核查_a4645ac.pdf)的基线为 [`a4645ac`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/a4645ac902df58bf9b321233ea7b6de544bf4aa8)。本次准备将 [Lake 顶层版本](../lakefile.toml)设为 `0.3.0`，整理 [2026 年 12 月 18 日的版本记录](../CHANGELOG.md)，并落实[五项说明修订](Chapter3Remediation.md#final-review)。前一正式标签为 `v0.2.0`。其 155 条公开定理与引理保留，新增 227 条，编号历史沿用 `v0.3.0-dev`。

预检须使用**发布准备 PR 合入后**的 `master` 完整提交号。确认该提交的推送 CI 通过后，按下文运行只读预检，输入 `tag = v0.3.0`，`commit` 填该提交号。复审基线的 CI、PR 的检查和脚本单元测试都无法代替这次预检。

正式发布另行决定。标签创建前可按[复审快照](LibraryUsage.md#public-dependency)复用第 3 章的 Lean 接口。当前下游构建验证本地路径依赖，按公开标签安装的验证留到创建标签后进行。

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

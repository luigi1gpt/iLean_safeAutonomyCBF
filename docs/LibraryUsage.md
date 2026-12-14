# CBF 理论库的使用方式与最终定位

**本库的长期目标是成为安全控制研究中可独立引用、可复用、可追溯的 Lean 4 数学基础库。** 研究者可以引入已验证的定理，为自己的模型证明适用条件，再将所得结论用于控制器验证、论文或新的数学研究。

[直接调用](#reuse) · [证明新定理](#research) · [验证控制器](#controller) · [复现论文](#paper) · [对接工程实现](#engineering) · [跨项目使用](#package) · [长期定位](#vision)

## 目前可以使用哪些成果

| 研究问题 | 可用的结果或后续工作 |
| --- | --- |
| 给定反馈能否保持安全集？ | [定理 2.1 的形式化版本](../ILeanSafeAutonomyCBF/CBF/ForwardInvariance.lean)支持状态反馈和时间输入。需验证所选输入满足安全约束以及相应的正则性。 |
| 能否得到衰减速率和收敛性？ | [定理 2.2 的形式化版本](../ILeanSafeAutonomyCBF/CLF/ExponentialStability.lean)给出函数值与状态范数的指数界。[稳定性模块](../ILeanSafeAutonomyCBF/Stability/Exponential.lean)给出收敛推论。 |
| 每个安全初值都有全局安全解吗？ | 对已有解的安全结论，配合[前向完备性](../ILeanSafeAutonomyCBF/Dynamics/Trajectory.lean)，可用 [`IsForwardInvariant.exists_safe_solution`](../ILeanSafeAutonomyCBF/Invariance/Basic.lean) 得到存在性。 |
| 二次规划（QP）是否始终可行，采样间是否安全？ | [路线 7](BookMap.md#step-7) 研究联合约束和分段执行，[路线 9](BookMap.md#step-9) 研究递归可行性。这些保证尚待形式化。 |
| 能否直接验证 HOCBF 或 AdaCBF？ | 一般高阶与自适应定理仍在[路线 8](BookMap.md#step-8) 和[路线 10](BookMap.md#step-10)中。现阶段可以复用已有基础定义与引理。 |

最新验收状态见 [README 进度表](../README.md#形式化路线)。下文用一个完整例子说明怎样把安全性、稳定性和解的存在性用于同一条闭环轨迹。

<a id="reuse"></a>

## 一、直接调用已有定理

在本仓库根目录按[本地验证说明](../README.md#本地验证)完成构建。若在其他 Lean 项目中使用，先按[跨项目使用](#package)配置依赖。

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

<a id="research"></a>

## 二、组合已有结果，证明新定理

考虑一个研究问题。若同一个反馈同时满足 CBF 与 CLF 条件，能否从任意安全初值出发，找到一条始终安全且指数收敛到原点的全局解？

下面给出一组充分条件。除第一节的三个前提外，`hV` 给出 CLF 及其常数，`hd` 要求同一反馈在每个非负时刻、每个状态满足对应的下降约束，`hc` 提供闭环前向完备性，`hz` 指明初值安全。

注意 `hs` 和 `hd` 使用同一个控制律 `k`。分别找到一个安全控制器和一个稳定控制器，仍需证明有一个控制器能同时满足两类约束。若 QP 用正松弛量放宽了 CLF 约束，还要核查实际输入能否满足这里要求的无松弛下降条件。

将下面的完整代码单独保存为 `UsageExample.lean` 即可验证。这里的 `UsageExample.safe_and_convergent` 是调用方在示例中定义的定理，主库只需提供它所调用的公共声明。

```lean
import ILeanSafeAutonomyCBF

open SafeAutonomyCBF

namespace UsageExample

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {S : ControlAffineSystem E U} {k : ℝ × E → U}
  {b V : E → ℝ} {α : ℝ → ℝ} {c₁ c₂ c₃ : ℝ}

theorem safe_and_convergent
    (hb : S.IsCBFWith b α) (hk : LocallyLipschitz k)
    (hs : ∀ t ≥ 0, ∀ y ∈ safeSet b, k (t, y) ∈ S.safeInputs b α y)
    (hV : S.IsCLFWith V c₁ c₂ c₃)
    (hd : ∀ t ≥ 0, ∀ y, k (t, y) ∈ S.clfInputs V c₃ y)
    (hc : IsForwardComplete (S.closedLoop k))
    {z : E} (hz : z ∈ safeSet b) :
    ∃ x, IsSolution (S.closedLoop k) x ∧ x 0 = z ∧
      (∀ t ≥ 0, x t ∈ safeSet b ∧
        ‖x t‖ ≤ Real.sqrt (c₂ / c₁) * Real.exp (-(c₃ / 2) * t) * ‖z‖) ∧
      Filter.Tendsto x Filter.atTop (nhds 0) := by
  have safe := hb.forwardInvariant hk hs
  have stable := hV.exponentiallyStable (k := k) (t₀ := 0) hd
  obtain ⟨x, hx, h0, bound, limit⟩ := stable.exists_convergent_solution hc z
  have hx0 : x 0 ∈ safeSet b := by rwa [h0]
  exact ⟨x, hx, h0, fun t ht ↦ ⟨safe x hx hx0 t ht, bound t ht⟩, limit⟩

#print axioms safe_and_convergent

end UsageExample
```

在该文件所在的 Lake 项目根目录运行以下命令。

```powershell
lake env lean -DwarningAsError=true UsageExample.lean
```

证明的关键是**把两条定理应用到同一条解上**。先用 `stable.exists_convergent_solution hc z` 取得全局解 $x$、指数界和收敛性。再用 `safe x hx hx0 t ht` 证明这条解在每个非负时刻都安全。若只分别证明存在一条安全解和一条收敛解，在尚未证明解唯一时，就不能断言两者是同一条解。

研究新控制方法时，可以沿用这种分解方式。先列出能直接调用的结论，再集中证明新增的条件。例如研究高阶约束时，若原始障碍函数在边界上满足 $L_g b=0$，就需要另行处理相对阶、递推初值和最高阶输入条件。具备独立复用价值的新成果可按[定理入库流程与验收标准](TheoremAdmission.md)纳入公共库。

<a id="controller"></a>

## 三、验证具体控制器

取单积分器 $\dot x=u$，输入集为 $\mathbb R$，安全集为 $C=[0,\infty)$。选择

$$
b(x)=x,\qquad \alpha(s)=s,\qquad V(x)=x^2,\qquad u=-x.
$$

在 [Tests/Chapter2.lean](../Tests/Chapter2.lean) 中，以下事实分别对应通用证明的各项前提。

| 检验内容 | 本例的计算或证明 | 测试中的依据 |
| --- | --- | --- |
| CBF 与实际输入 | $u+x=0$，在安全集边界也成立。反馈为线性函数，满足所需正则性。 | `barrier`、`value` 和反馈安全性示例 |
| CLF 与实际输入 | 取 $(c_1,c_2,c_3)=(1,1,2)$，有 $2xu+2x^2=0$。 | `quadratic_clf`、`neg_clf_input` |
| 全局解 | 对任意初值 $z$，显式解为 $x(t)=e^{-t}z$。 | `neg_feedback_complete` |
| 指数界 | 增益 $\sqrt{c_2/c_1}=1$，衰减率 $c_3/2=1$。 | `neg_feedback_stable` |

代入第二节的结论，对任意 $z\ge 0$，存在一条满足 $x(0)=z$ 的全局闭环解，同时满足

$$
\forall t\ge 0,\quad x(t)\ge 0,\qquad
|x(t)|\le e^{-t}|z|,\qquad
\lim_{t\to\infty}x(t)=0.
$$

**换一个控制器会怎样？** 保持模型、$b$ 和 $V$ 不变，改用 $u=0$。安全集依然前向不变，但从 $z=1$ 出发的解始终为 1。此时 $2xu+2x^2=2>0$，无法提供 `hd`。这说明验证实际控制输入是连接设计与定理的关键一步。

在本库根目录运行以下命令，复核仓库中的实例和反例。测试文件内的 `integrator`、`barrier` 等名称仅用于该文件。第二节的独立示例可以直接使用公共库，无须导入测试文件。

```powershell
lake env lean -DwarningAsError=true Tests/Chapter2.lean
```

<a id="paper"></a>

## 四、为学术论文提供可复核的证明

一篇论文可以同时提供数学推导、Lean 证明和数值实验。为便于同行复核，建议将每条论文主张关联到相应证据。

| 材料 | 需要交代的内容 |
| --- | --- |
| 论文正文 | 定理编号、数学假设、量词、结论及证明思路。列明形式化版本额外采用的前提。 |
| Lean 项目 | 声明全名、源码位置、依赖库提交号、工具链、依赖清单、验证命令与公理依赖。 |
| 仿真与实验 | 模型参数、输入限幅、采样周期、初值、求解器设置、失败处理和复现实验所需的数据。 |

例如，若 Lean 只证明了“给定可行且满足正则性的反馈，闭环安全”，论文应单独交代反馈如何构造、可行性如何保持。复核时先用 `#check` 对照论文与 Lean 命题，再运行构建、测试和内核重放，阅读 `#print axioms` 的结果。具体步骤见[验证命令与检查范围](TheoremAdmission.md#verify)。

<a id="engineering"></a>

## 五、结合 MATLAB、Python 和实际控制系统

Lean 检查形式化模型下的数学推断。MATLAB、Simulink 或 Python 可以实现控制器、运行闭环仿真并记录轨迹。将证明用于实际系统时，还需逐项建立模型、算法、程序和设备之间的对应关系。

| 环节 | 应核查的问题 |
| --- | --- |
| 连续反馈与采样执行 | 控制器多久更新一次？两次更新之间保持的输入能否持续满足约束？ |
| 优化问题与求解器 | 多条约束能否由同一输入满足？数值容差、超时、不可行或回退控制会怎样改变实际输入？ |
| 数学实数与程序计算 | 浮点误差、饱和、延迟和离散积分误差是否会消耗安全裕度？ |
| 模型与设备 | 传感误差、外部扰动和动力学建模误差是否落在证明采用的范围内？ |

以第三节为例。若 $x(0)=1$，只在初始时刻计算 $u=-1$ 并保持两秒，实际轨迹为 $x(t)=1-t$，所以 $x(2)=-1$。这和连续反馈 $u(t)=-x(t)$ 对应的轨迹不同。该手算例子列入[采样间安全的待验收任务](BookMap.md#step-7)。现有连续时间证明不能直接为这种采样实现或真实设备提供安全保证。

<a id="package"></a>

## 六、在独立研究项目中使用

研究人员可以为不同论文或应用建立独立的 Lean 项目，通过 Lake 共享本库。配置时区分三个名称。

| 用途 | 名称 |
| --- | --- |
| [Lake 依赖包名](../lakefile.toml) | `iLean_safeAutonomyCBF` |
| [Lean 总入口](../ILeanSafeAutonomyCBF.lean) | `ILeanSafeAutonomyCBF` |
| 公共声明的命名空间 | `SafeAutonomyCBF` |

以下配置以[提交 d4d8abd](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/d4d8abdc3a6e63b328bdbd6a04954eaae95c2ca6)为可复现示例。该版本使用 [Lean 工具链](../lean-toolchain) `leanprover/lean4:v4.37.0-rc2` 和对应版本的 Mathlib。将以下依赖添加到**下游项目**的 `lakefile.toml` 中。

```toml
[[require]]
name = "iLean_safeAutonomyCBF"
git = "https://github.com/luigi1gpt/iLean_safeAutonomyCBF.git"
rev = "d4d8abdc3a6e63b328bdbd6a04954eaae95c2ca6"
```

若两个仓库位于同一个父目录，开发期间也可将上面的 `git` 和 `rev` 两行一起换成 `path = "../iLean_safeAutonomyCBF"`。在下游项目根目录解析依赖并构建本库。

```powershell
lake update iLean_safeAutonomyCBF
lake build ILeanSafeAutonomyCBF
```

随后在下游项目运行第二节示例。若下游项目也直接依赖 Mathlib，应先核对双方的工具链和依赖版本。论文归档时固定所用仓库的提交号，保存 `lean-toolchain` 和 `lake-manifest.json`。本地路径适合联调，复现实验时还需提供该路径对应的确切源码版本。

<a id="vision"></a>

## 七、长期定位与发展方向

**以 Lean 4 和 Mathlib 为数学基础，持续建设一个独立、可扩展、经过机器验证的安全控制理论库。** 项目首先沿 Xiao、Cassandras、Belta 所著《Safe Autonomy with Control Barrier Functions》的理论脉络推进。完成原书形式化后，其他文献中的结论、原创定理和有复用价值的反例仍可继续纳入。

1. **巩固共同基础。** 统一轨迹、Lie 导数、比较引理、前向不变性与指数稳定性的接口，使不同研究可以共享证明。
2. **发展专门理论。** 按[数学依赖关系](Architecture.md#layers)推进 CBF–CLF–QP、HOCBF、可行性保证、AdaCBF 和事件触发控制，分别记录连续时间、采样执行和不确定模型的适用条件。
3. **支持独立研究与长期复现。** 让无人机、机器人和多智能体项目分别维护各自的模型与实验，共享已验证的公共定理。后续通过稳定版本、变更记录和持续集成，支持不同论文长期复核所用的证明。

衡量理论库价值的一项直接标准是，研究者更换系统、控制器或研究问题后，能够明确指出哪些证明可以原样复用，哪些新条件仍需自己验证。

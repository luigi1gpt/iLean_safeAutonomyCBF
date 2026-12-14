# 数学假设与反例清单

[返回项目首页](../README.md) · [定理索引](TheoremIndex.md) · [按原书查进度](BookMap.md) · [调用示例](LibraryUsage.md) · [定理入库标准](TheoremAdmission.md)

使用定理前，先对照这里的量词、输入集和解的时间域，再核对链接中的 Lean 声明。页码按[原书清单](BookMap.md)计，PDF 从封面起算。反例检验特定的弱化或推广，不能据此断言原书在所有解释下都有误。

## 定义与项目约定

| 原书位置（印刷页 / PDF 页） | 形式化对象 | 调用时应核对的假设 |
| --- | --- | --- |
| 定义 2.1（11 / 28） | [K 类函数](../ILeanSafeAutonomyCBF/Foundations/ClassK.lean) | $a>0$，普通 K 类在 $[0,a)$ 上 Lipschitz、严格递增且 $\alpha(0)=0$。非负值域是推论。扩展 K 类另取 $b>0$，在 $[-b,a)$ 上严格递增且零点归一化。调用 `IsExtendedClassK.restrict` 还须给出该区间上的 Lipschitz 界。 |
| 定义 2.2（11 / 28） | [`IsForwardInvariant F C`](../ILeanSafeAutonomyCBF/Invariance/Basic.lean) | 固定向量场 $F$。对每条定义在 $[0,\infty)$ 上的解，若 $x(0)\in C$，则所有 $t\ge0$ 都有 $x(t)\in C$。 |
| 定义 2.3（11 / 28） | [`S.IsCBFWith b α`](../ILeanSafeAutonomyCBF/CBF/Basic.lean) | $b\in C^1$，$C=\{x\mid b(x)\ge0\}$。K 类区间要覆盖 $b(C)$，也允许整个非负半轴。式 (2.13) 在每个安全状态成立，所有零水平点满足 $L_gb(x)\ne0$。`S.IsCBF b` 对 $\alpha$ 作存在量化。 |
| 定义 2.4（13 / 30） | [`S.IsCLFWith V c₁ c₂ c₃`](../ILeanSafeAutonomyCBF/CLF/Basic.lean) | $V\in C^1$，三个常数严格为正，对所有状态有 $c_1\lVert x\rVert^2\le V(x)\le c_2\lVert x\rVert^2$ 和式 (2.16) 的下确界条件。目标为原点。`S.IsCLF V` 对这三个常数作存在量化。 |

[控制仿射系统](../ILeanSafeAutonomyCBF/Dynamics/ControlAffine.lean)使用实赋范状态空间和输入空间。$f,g$ 局部 Lipschitz，$g(x)$ 为连续线性映射。`S.inputs` 是闭集，结构本身不要求非空、有界或紧。代入控制律得到 `S.closedLoop k` 时还没有证明输入属于允许集。

[解的定义](../ILeanSafeAutonomyCBF/Dynamics/Trajectory.lean)使用时间域内的导数。`IsSolutionOn` 接受一般时间集，`IsSolutionFrom` 取 $[t_0,\infty)$，`IsSolution` 取 $t_0=0$，起点用右导数。`IsSolutionOn.mono` 可以限制时间域。对所有已有解的结论不保证存在解。`IsForwardComplete` 单独要求每个初值在时刻零都有全局解，不包含唯一性。

## 从函数条件到控制器条件

令 $B(x,u)=L_fb(x)+L_gb(x)u+\alpha(b(x))$，$D(x,u)=L_fV(x)+L_gV(x)u+c_3V(x)$，记允许输入集为 $U$。

| 层次 | 安全性 | 指数稳定性 |
| --- | --- | --- |
| 函数的极值条件 | 对所有 $x\in C$，$\sup_{u\in U} B(x,u)\ge0$ | 对所有 $x$，$\inf_{u\in U} D(x,u)\le0$ |
| 实际选出的输入 | `u ∈ S.safeInputs b α x` 要求 $u\in U$ 且 $B(x,u)\ge0$ | `u ∈ S.clfInputs V c₃ x` 要求 $u\in U$ 且同一 $c_3$ 下 $D(x,u)\le0$ |

两项极值都在 `EReal` 上计算，空集的上、下确界分别为 $-\infty$ 和 $+\infty$。仅有极值条件不能认定极值可取，也不能说明给定控制器已选出符合要求的输入。

<a id="thm21"></a>

### 定理 2.1 · [CBF 前向不变性](../ILeanSafeAutonomyCBF/CBF/ForwardInvariance.lean)（13 / 30）

- `IsCBFWith.forwardInvariant` 要求 $k$ 对时间和状态联合局部 Lipschitz。每个 $t\ge0$、每个 $z\in C$ 都要验证 $k(t,z)$ 属于安全输入集。
- `IsCBFWith.forwardInvariant_input` 要求时间信号 $u$ 在非负半轴 Lipschitz。在同样的每个时刻、每个安全状态，用同一个 $u(t)$ 验证约束。
- `IsCBF.forwardInvariant_of_boundary` 提供另一条调用路径。在 CBF 和反馈正则性假设下，只用对每个非负时刻的**全部零水平点**证明 $L_fb+L_gb\,k\ge0$。若应用还要求输入限幅，需要另证允许性。

结论均为指定闭环的前向不变性。另给前向完备性后，可用 `IsForwardInvariant.exists_safe_solution` 得到安全解。

**反例一**　[`path_only_counterexample`](../Tests/Chapter2.lean) 取 $\dot x=u$、$b(x)=x$、$\alpha(r)=r$。$u(t)=-2t$ 产生 $x(t)=-t^2$。轨迹仅在 $t=0$ 安全，此时 $u+x=0$，但 $x(1)=-1$。把全体安全状态缩减成一条轨迹尚安全的时刻，会漏掉 $t>0$ 时边界 $z=0$ 上的违规输入。

<a id="thm22"></a>

### 定理 2.2 · [CLF 指数稳定性](../ILeanSafeAutonomyCBF/CLF/ExponentialStability.lean)（14 / 31）

- `IsCLFWith.value_le_exp`、`norm_le_exp` 对给定解要求所有 $t\ge t_0$ 沿解满足实际下降约束。
- `IsCLFWith.exponentiallyStable` 要求每个 $t\ge t_0$、每个状态都选出下降输入。`exponentiallyStable_input` 要求时间信号沿每条对应解在整个时间半轴上满足下降约束。
- 对已有解的估计无需额外使用控制器的 Lipschitz 性。统一增益为 $\sqrt{c_2/c_1}$，速率为 $c_3/2$。从零时刻得到每个初值的收敛解仍需前向完备性，见[稳定性推论](../ILeanSafeAutonomyCBF/Stability/Exponential.lean)。

**反例二**　[`inf_only_counterexample`](../Tests/Chapter2.lean) 对无界输入的单积分器取 $V=x^2$，$(c_1,c_2,c_3)=(1,1,2)$。$u=-x$ 能使 $D=0$，因此下确界条件处处成立。实际选 $u=0$ 时 $x(t)=1$ 是解，$D(1,0)=2$，任何正衰减率的指数界最终都会失效。

## 组合与适用范围

[通用组合示例](../Examples/SafeAndConvergent.lean)用同一系统、同一反馈和同一条解同时证明安全与收敛。[单积分器](../Examples/SingleIntegrator.lean)给出 $u=-x$ 的两套输入证明及显式全局解。[具体调用](../Tests/Chapter2.lean)从 $z\ge0$ 得到 $x(t)\ge0$、$|x(t)|\le e^{-t}|z|$ 和趋于零。无需假设解唯一。

<a id="intersection"></a>

### 同一闭环下的交集

[`IsForwardInvariant.inter` 与 `IsForwardInvariant.iInter`](../ILeanSafeAutonomyCBF/Invariance/Intersection.lean) 要求**同一个向量场**对各集合分别保持前向不变。任意指标族均可使用，包括空族。证明对同一条解逐个应用各集合的不变性。若每个集合仅有各自不同的控制器，尚需找到共同闭环并验证这些前提。

**反例三**　[`multi_counterexample`](../Tests/Counterexamples/Intersection.lean) 在 $\dot p=u$ 上取 $p=(x,y)$，$b_1=y$、$b_2=-y-x^2$、$\alpha(r)=r$。两者分别满足 CBF 定义。交集要求 $0\le y\le -x^2$，只含原点。常反馈 $(1,0)$ 在该点使两条安全不等式都取等号，但解 $(t,0)$ 在 $t>0$ 时越界。只在交集上逐点检查两条不等式，推不出各自的不变性，也推不出交集不变性。

<a id="relaxation"></a>

### 有界输入与下降约束

**反例四**　[`soft_does_not_require_hard`](../Tests/Counterexamples/BoundedCLF.lean) 将单积分器输入限制在 $[-1,1]$，仍取 $V=x^2$ 和 $c_3=2$。在 $x=2$ 有 $D(2,u)=4u+8\ge4$。$u=-1$ 满足 $u+x\ge0$ 且达到下界 4。把下降约束右端放宽到 4 可以满足该点的不等式，右端为 0 时无解。这排除了给定参数下的 `IsCLFWith`，不排除其他候选函数或参数，也不承诺长期收敛。

有限区间不变性、带松弛量的估计与非零目标跟踪仍属[架构设计](Architecture.md)。这里的反例仅用已有实际输入谓词和标量不等式，不涉及第 2.5 节的优化问题。

<a id="joint"></a>

## 第 2.5 节 · 同一输入与联合可行性

原书第 2.5.2 节（印刷第 17 页，PDF 第 34 页）讨论 CBF 约束与控制输入界之间的冲突。这里从该问题抽取一个一般的点态定义。[联合可行性](../ILeanSafeAutonomyCBF/Constraints/JointFeasibility.lean)固定时刻和状态，设 $D$ 为允许输入集，$C_i$ 为满足第 $i$ 条约束的输入集。约束族可以为空，也不要求每个 $C_i$ 都是半空间。

| 条件 | Lean 定义 | 数学含义 |
| --- | --- | --- |
| 公共输入集 | `jointInputs D C` | $D\cap\bigcap_i C_i$ |
| 分别可行 | `IsIndividuallyFeasible D C` | $\forall i,\ \exists u_i\in D,\ u_i\in C_i$ |
| 联合可行 | `IsJointlyFeasible D C` | 公共输入集非空，等价于 $\exists u\in D,\ \forall i,\ u\in C_i$ |

联合可行时，将同一个 $u$ 交给每条约束，就得到分别可行，见 [CON-003](TheoremIndex.md#con-003)。分别可行允许根据 $i$ 选取不同的 $u_i$，下面检验这个差别。

**反例五**　[两条仿射约束各自可行却没有共同输入](../Tests/Counterexamples/JointFeasibility.lean)是项目构造的例子。取 $D=[-1,1]$。用 `Bool` 的两个取值标记两条约束。[仿射行](../ILeanSafeAutonomyCBF/Constraints/Affine.lean)采用 $L(u)\le b$ 的统一方向。

| 指标 | 约束 | 在 $D$ 中可取的输入 | 见证 |
| --- | --- | --- | --- |
| `false` | $-u\le-1$，即 $u\ge1$ | $\{1\}$ | $1$ |
| `true` | $u\le0$ | $[-1,0]$ | $0$ |

由两行的见证可知分别可行。若存在共同输入，就有 $1\le u\le0$，由传递性推出 $1\le0$，矛盾。`separate_not_joint` 证明上述合取，`not_converse` 据此否定对任意两条实仿射约束都能从分别可行推出联合可行的说法。

[边界测试](../Tests/JointFeasibility.lean)中，若把第二条改为 $u\le1$，公共输入集变成 $\{1\}$。空约束族的公共输入集恰为 $D$，所以当 $D$ 也为空时，分别可行真空成立，联合可行仍为假。反例五使用两条实际约束和非空闭区间，不依赖这种退化情形。

这里的两条都是硬约束。原书式 (2.20) 和 (2.21) 允许 CLF 行使用松弛变量，不能直接用本例断言这些优化问题无解。点态共同输入的存在也不能保证闭环正则性、最优解存在性、下一时刻仍可行或采样间安全。

## 更新规则

新增或修改定理时，记录原书位置或项目来源、Lean 声明、假设变化、解的时间域、结论与已知反例。同步更新[定理索引](TheoremIndex.md#maintenance)、相关[验收清单](BookMap.md)和可运行测试。按[本地验证](../README.md#本地验证)检查代码、索引及公理依赖，另行人工核对数学含义。

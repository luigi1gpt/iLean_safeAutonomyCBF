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

任意起点的区间不变性、带松弛量的估计与非零目标跟踪仍属[架构设计](Architecture.md)。反例四仅用实际输入谓词和标量不等式，不涉及第 2.5 节的优化问题。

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

<a id="ocp"></a>

## 第 2.5 节 · 有限时域 OCP 与 OCP-CBF

原书印刷第 14–15 页，PDF 第 31–32 页。以下推论及反例为项目补充。式 (2.17)–(2.20) 共用同一初值 $x_0$、时域 $[0,T]$、控制仿射系统与输入盒。先给定 $P$ 表示原问题，再给定 `D : P.CBFData` 表示新增的数据。

### 六项形式化工作

| 工作 | 数学内容与 Lean 对应 |
| --- | --- |
| 1. 原代价 (2.17) | [`P.cost x u`](../ILeanSafeAutonomyCBF/OptimalControl/Problem.lean) 取 $J=\int_0^T C(\lVert u(t)\rVert)\,dt+p_t\lVert x(T)-K\rVert^2$。固定 $T>0$、$p_t\ge0$，$C$ 在非负半轴严格递增。终端项允许有偏差，未要求 $x(T)=K$。 |
| 2. 轨迹与安全 (2.18) | `P.Admissible x u` 要求 $x(0)=x_0$、$\dot x=f(x)+g(x)u$ 和输入限制。`P.Feasible x u` 还要求 $\forall t\in[0,T],\ b(x(t))\ge0$，其中 $b\in C^1$。 |
| 3. 分量界 (2.19) | [`InputBox`](../ILeanSafeAutonomyCBF/Constraints/InputBox.lean) 以连续线性坐标表达 $u_{\min,i}\le u_i\le u_{\max,i}$，`P.inputs_eq` 将盒与系统输入集绑定。选 `EuclideanSpace ℝ (Fin n)` 作状态空间，选 `EuclideanSpace ℝ (Fin q)` 和 `InputBox.euclidean` 作输入空间与盒，即得到书中的二范数模型。 |
| 4. 硬 CBF 与软 CLF (2.20) | [`D.Feasible x u δ`](../ILeanSafeAutonomyCBF/OptimalControl/CBF.lean) 在共同条件上要求下列两条不等式。`D.cost u δ` 取 $J_B=\int_0^T[C(\lVert u(t)\rVert)+p_t\delta_r(t)^2]\,dt$。按印刷式使用同一权重，已无终端罚项。 |
| 5. 两种可行性与最优性 | `P.IsFeasible` 表示 $\exists x,u$ 满足原约束，`D.IsFeasible` 表示 $\exists x,u,\delta_r$ 满足变换后约束。两个 `IsOptimal` 都另要求 `CostIntegrable`，并与所有代价可积的可行候选比较。 |
| 6. 证明与反例 | [可行性定理](../ILeanSafeAutonomyCBF/OptimalControl/Feasibility.lean)区分保持同一条轨迹与问题有解。下文四个反例逐一检验逆向推断和充分条件。 |

两条约束在每个 $t\in[0,T]$ 对同一 $x(t),u(t)$ 成立。记

$$
B(x,u)=L_fb(x)+L_gb(x)u+\alpha(b(x))\ge0,\qquad
R(x,u)=L_fV(x)+L_gV(x)u+\varepsilon V(x)\le\delta_r(t).
$$

[仿射行](../ILeanSafeAutonomyCBF/Constraints/BarrierRows.lean)采用统一的上界形式，第一行写成 $-L_gb(x)u\le L_fb(x)+\alpha(b(x))$。固定 $\delta_r(t)$ 时，[CON-010](TheoremIndex.md#con-010) 同时检查输入集和两行。$\varepsilon>0$，目标二次型 $V(z)=(z-K)^\top P_{\rm mat}(z-K)$ 用对非零向量正定的连续双线性形式表达。已证明 $V$ 连续可微且仅在 $K$ 为零。

**适用范围**　这里的解在整个闭区间逐点满足微分方程，端点使用区间内单侧导数。仅几乎处处满足方程的绝对连续解需另证。控制与松弛函数定义在实轴上，约束只检查指定区间。Mathlib 对不可积函数也给出积分值，因此比较代价前要验证被积函数在该区间上可积。可行性证明没有提供可积性、一般最优解的存在性或两个最优值相等的结论。

**证书与轨迹**　`D.Feasible` 不预设原安全约束，否则安全推论会循环。它也不预设定义 2.3、2.4 的全状态极值条件。原书注 2.2 用相对阶一说明如何利用 $L_gb$ 选择控制。这里对已实现的轨迹验证不等式，证明不需要处处 $L_gb\ne0$。若声称 $b$、$V$ 是符合相应定义的 CBF、CLF，仍须另行核对证书、输入域与目标。松弛行允许 $R>0$，不能直接套用定理 2.2 的指数估计。

### 可行性的证明

1. **固定 $(x,u)$ 并消去松弛。** 按式 (2.20) 保留自由实值函数 $\delta_r$，原式未另列符号或幅值界。取 $\delta_r(t)=R(x(t),u(t))$ 即可满足第二行。因此存在可行松弛当且仅当共同条件和全程 $B\ge0$ 成立，见 [OCP-006](TheoremIndex.md#ocp-006)。这一步不优化松弛代价。
2. **推出同一轨迹安全。** 假设 $b(x_0)\ge0$，并为 $\alpha$ 选择满足 $r<0\Rightarrow\alpha(r)\le0$ 的延拓，例如恒等函数。沿解令 $y=b\circ x$。由链式法则和第一行，在 $y(t)<0$ 时有 $y'(t)\ge-\alpha(y(t))\ge0$。若某个 $t$ 有 $y(t)<0$，连续性和紧性给出 $[0,t]$ 上最后一个非负点 $a$。在 $(a,t)$ 内导数非负，由中值定理 $y(t)\ge y(a)\ge0$，矛盾。见[保号引理](../ILeanSafeAutonomyCBF/Foundations/Nonnegative.lean)与 [OCP-007](TheoremIndex.md#ocp-007)。
3. **再量化轨迹。** 保留相同的 $x,u$ 即得 [OCP-008](TheoremIndex.md#ocp-008)。结合第一步得到更精确的 [OCP-009](TheoremIndex.md#ocp-009)。在上述初值和符号条件下，

$$
\mathrm{Feas}_{\mathrm{OCP\text{-}CBF}}
\quad\Longleftrightarrow\quad
\exists x,u,\quad \mathrm{Feasible}_{\mathrm{OCP}}(x,u)
\ \land\ \bigl(\forall t\in[0,T],\ B(x(t),u(t))\ge0\bigr).
$$

右侧比原问题多了一条全时域要求。即使各时刻可以另选某个输入，也要验证这些输入能产生覆盖全区间的解。这个论证只处理给定初值的有限区间。定理 2.1 的反馈版本采用另一组假设，在安全集上检查控制选择与闭环正则性，不需要在负值处作这里的延拓。

### 反例六 · 原轨迹安全，初始输入冲突

[`ocp_not_ocp_cbf`](../Tests/Counterexamples/OCP.lean) 取 $\dot x=u$，$U=[-2,-1]$，$x_0=1/2$，$T=1/4$，$b(x)=x$，$\alpha(r)=r$。取 $u=-1$ 得 $x(t)=1/2-t\ge1/4$。当 $C(r)=r,\ p_t=1,\ K=0$ 时，原代价可积，精确值为 $1/4+(1/4)^2=5/16$。

式 (2.20) 在零时刻要求 $u(0)\ge-1/2$，输入盒却要求 $u(0)\le-1$，故所有候选均失败，任意 CLF 松弛都无济于事。`not_cbf` 还证明了该输入盒下 $b$ 不满足定义 2.3，因为 $x=0$ 时上确界至多为 $-1$。下一个例子保留 CBF 证书。

### 反例七 · 每个安全状态都有可用输入，仍会有限时间逃逸

[`certified_ocp_not_ocp_cbf`](../Tests/Counterexamples/FiniteEscape.lean) 取初值 $(1,0)$，$T=1/2$，$U=[-2,0]$，$b(x,y)=x$，$\alpha(r)=r$，动力学为

$$
\dot x=u,\qquad \dot y=2(1+y)^2(u+2).
$$

* **原问题可行。** $u=-2$ 给出 $(x,y)=(1-2t,0)$，在终点恰好到达安全边界。
* **定义 2.3 成立。** 在每个 $x\ge0$ 的状态，$u=0$ 满足 $u+x\ge0$，且 $L_gb=1$。[`certificate`](../Tests/Counterexamples/FiniteEscape.lean#L94) 使用相同的输入盒。
* **式 (2.20) 无全程解。** 若存在，则 $u\le0$ 给出 $x\le1$，从而 $u\ge-x\ge-1$。于是 $y\ge0$，令 $w=(1+y)^{-1}>0$，有 $w'=-2(u+2)\le-2$。由 $w(0)=1$ 得 $w(1/2)\le0$，矛盾。

该例的向量场局部 Lipschitz，不能据此保证前向完备。它说明点态证书不足以保证解存在到终点，未否定已有解的前向不变性。状态使用实数对的积范数，约束可行性的证明与目标代价的范数无关。二次候选 $V=x^2+y^2$ 也未提供硬 CLF 证书。例如在 $(0,1)$ 处有 $\dot V=16(u+2)\ge0$，无法满足 $\dot V+\varepsilon V\le0$。因此本例不适用于另行假定全程解存在或硬 CLF 证书的更强命题。

### 反例八 · 负值延拓改变同一条轨迹的结论

[`unsafe_path` 与 `other_safe_path`](../Tests/Counterexamples/CBFExtension.lean) 取 $\dot x=u$，$U=[-2,2]$，$T=1$，$b(x)=x$。令 $\alpha(r)=r$ 对 $r\ge0$ 成立，$r<0$ 时取 $\alpha(r)=2$。非负侧符合 K 类要求，系统满足定义 2.3。但沿 $x(t)=-t^2,\ u(t)=-2t$，初值为零，CBF 左端在零时刻为零，其后等于 $2-2t\ge0$。松弛可取 CLF 左端，然而 $x(1)=-1$。

这否定了仅凭非负侧 K 类条件就能把**同一条**式 (2.20) 轨迹转为原可行轨迹的推断。零轨迹与零输入依然使原问题可行。这个反例没有否定问题层面的存在性，也未证明所选符号条件是唯一可行的附加条件。

### 反例九 · 初值不安全时连问题层面的蕴涵也会失败

[`unsafe_initial`](../Tests/Counterexamples/CBFExtension.lean) 沿用上例的系统、输入盒和时域，改用 $\alpha(r)=r$，取 $x_0=-1$。选择 $x(t)=t-1,\ u(t)=1$ 时，CBF 左端等于 $t\ge0$，配合自由松弛可满足式 (2.20)。原问题的每条候选都已在 $t=0$ 违反式 (2.18)，见 [OCP-002](TheoremIndex.md#ocp-002)。若建模时已限定安全初值，这个反例自然被排除。

### 正例 · 可行、可积和达到最小值

[非零目标测试](../Tests/OptimalControl.lean)取 $x_0=K=1$，$\dot x=u$，$U=[-1,1]$，$T=p_t=1$，$C(r)=r$。恒定 $x=1,\ u=\delta_r=0$ 时两项代价均为零。因为所有候选代价非负，这组解分别取得两个问题的最小值。保持轨迹和控制不变，若 $\delta_r=2$，式 (2.20) 仍可行而代价变成 4。

<a id="pointwise"></a>

## 第 2.5 节 · 式 (2.21) 的逐点优化

原书印刷第 16 页，PDF 第 33 页。在 $t=\omega\Delta t$ 固定当前状态 $x$，将决策写成 $z=(u,\delta)$，其中 $\delta$ 对应 $\delta_r(t)$。用 `D.pointwise x` 从式 (2.20) 的数据构造[逐点问题](../ILeanSafeAutonomyCBF/Synthesis/CBFQP.lean)。下列证明与反例为项目补充。

$$
\begin{aligned}
B_x(u)&=L_fb(x)+L_gb(x)u+\alpha(b(x)),\\
R_x(u)&=L_fV(x)+L_gV(x)u+\epsilon V(x),\\
H_x&=\{u\in U\mid B_x(u)\ge0\},\\
F_x&=\{(u,\delta)\mid u\in H_x,\ R_x(u)\le\delta\},\\
J_x(u,\delta)&=\mathcal C(\lVert u\rVert)+p_t\delta^2.
\end{aligned}
$$

[`PointProblem`](../ILeanSafeAutonomyCBF/Optimization/QuadraticProgram.lean) 将 $H_x$ 记为 `hard`，将 $F_x$ 记为 `feasibleSet`。`IsFeasible` 要求 $F_x$ 非空。`IsOptimal z` 要求 $z\in F_x$ 且代价不大于每个可行决策的代价。`HasOptimum` 与 `HasUniqueOptimum` 分别要求存在全局最优决策和存在唯一的全局最优决策。唯一性覆盖输入和松弛两个分量。

### 可行性与 QP 表示

1. [同一输入判据](TheoremIndex.md#qp-001)展开三个约束。只要 $u\in H_x$，就能取 $\delta=R_x(u)$。反方向直接保留 $u$。因此 [QP-002](TheoremIndex.md#qp-002) 给出 $F_x\ne\varnothing\iff H_x\ne\varnothing$。这里沿用原式的自由实值松弛，若另加松弛上界就需重新检查。
2. [QP-008](TheoremIndex.md#qp-008) 进一步证明，若输入盒紧，$b,\alpha$ 满足定义 2.3 且当前状态安全，则必有可行决策。定义 2.3 的上确界条件排除了空输入集。$B_x$ 关于 $u$ 连续，因此在紧盒上取得最大值。这个最大值非负，相应输入即可作为见证。
3. [QP-005](TheoremIndex.md#qp-005) 将两条控制约束写成 $-L_gb(x)u\le L_fb(x)+\alpha(b(x))$ 和 $L_gV(x)u-\delta\le-L_fV(x)-\epsilon V(x)$。每个输入坐标再贡献两行。对 $q$ 个坐标，`Option ι × Bool` 索引 $2q+2$ 条仿射行，取交集得到凸可行域。即使控制代价非凸，该结论仍成立。
4. [QP-007](TheoremIndex.md#qp-007) 要求输入空间有限维、坐标指标有限，且 $u\mapsto\mathcal C(\lVert u\rVert)$ 可以表示为 $A(u,u)+\ell(u)+c$。这里 $A$ 是连续双线性型，$\ell$ 是连续线性泛函。加入 $p_t\delta^2$ 后仍为二次目标。判断二次性时应检查关于 **$u$** 的复合函数。单看标量函数 $\mathcal C$ 的次数可能遗漏范数带来的非线性。

### 解析消去松弛量

对固定 $u\in H_x$，松弛量的允许区间为 $[R_x(u),+\infty)$。距离零最近的点为

$$
\boxed{\delta_*(u)=\max\{0,R_x(u)\}},\qquad
\widehat J_x(u)=\mathcal C(\lVert u\rVert)+p_t\delta_*(u)^2 .
$$

若 $R_x(u)\le0$，零松弛可行且平方为零。若 $R_x(u)>0$，任意可行松弛都至少为 $R_x(u)$，平方在此区间严格递增。因此对 $p_t\ge0$ 有 $\widehat J_x(u)\le J_x(u,\delta)$。当 $p_t>0$ 时，等号恰在 $\delta=\delta_*(u)$ 时成立。见 [OPT-007](TheoremIndex.md#opt-007)、[OPT-008](TheoremIndex.md#opt-008)。

[OPT-009](TheoremIndex.md#opt-009) 证明，$(u,\delta_*(u))$ 在 $F_x$ 上最优，当且仅当 $u\in H_x$ 且 $u$ 在 $H_x$ 上最小化 $\widehat J_x$。有了正权重，[OPT-010](TheoremIndex.md#opt-010) 保证每一个最优决策都采用这个松弛量。零权重时它仍是可选的最优松弛。

### 最优解存在和唯一的充分条件

* **存在性。** 假设问题可行，输入盒紧，控制代价关于输入连续。$H_x$ 是紧盒与闭半空间的交集，非空且紧。$R_x$ 仿射连续，故 $\widehat J_x$ 连续，能在 $H_x$ 上取得最小值。补上最优松弛就得到原决策问题的最小点。整个 $F_x$ 沿松弛正方向无界，不能直接声称它紧。见 [QP-009](TheoremIndex.md#qp-009)。
* **唯一性。** 在实内积输入空间上取 $\mathcal C(\lVert u\rVert)=\lVert u\rVert^2$。对 $a,b>0$、$a+b=1$ 和两个决策 $z=(u,\delta),w=(v,\eta)$，有

$$
aJ_x(z)+bJ_x(w)-J_x(az+bw)
=ab\bigl(\lVert u-v\rVert^2+p_t(\delta-\eta)^2\bigr).
$$

当 $p_t>0$ 且 $z\ne w$ 时右端严格为正。若有两个不同最优决策，取其中点便能得到代价更小的可行点。结合存在性得到 [QP-010](TheoremIndex.md#qp-010)。证明直接计算两个分量的差值，避免对积空间默认范数作额外假定。

### 正例 · 单积分器的唯一最优决策

[完整 Lean 检验](../Tests/Pointwise.lean)采用 $\dot x=u$，$b(x)=x$，$\alpha(r)=r$，$V(x)=x^2$，$\epsilon=2$。固定 $x=1$，取 $U=[-1,1]$，$p_t=1$，$\mathcal C(s)=s^2$。CBF 约束为 $u\ge-1$，CLF 约束为 $\delta\ge2u+2$。代价满足恒等式

$$
u^2+\delta^2-\tfrac45
=(u+\tfrac45)^2+(\delta-\tfrac25)^2+\tfrac45(\delta-2u-2).
$$

右端三项非负，$(u,\delta)=(-4/5,2/5)$ 同时使三项为零。Lean 验证了可行性、最小值 $4/5$ 和唯一性。式 (2.20) 中的常值轨迹 $x=1,u=0,\delta=2$ 同样可行，提取的决策 $(0,2)$ 代价为 4，未达到逐点最优。[QP-003](TheoremIndex.md#qp-003) 仅从轨迹提取可行点。

### 反例十 · 松弛不能修复硬约束冲突

沿用正例的状态、动力学和约束行，改用 $U=[-3,-2]$。CBF 要求 $u\ge-1$，输入盒要求 $u\le-2$。无论如何选择 $\delta$ 都不可行，见 [`input_conflict`](../Tests/Counterexamples/Pointwise.lean#L76)。这个输入盒下没有假定定义 2.3 的证书。

### 反例十一 · 零权重下最优决策不唯一

取 $U=[-1,0]$，$\mathcal C(s)=s^2$，$p_t=0$。最优输入为零，所有 $\delta\ge2$ 都使代价达到零。[`zero_weight`](../Tests/Counterexamples/Pointwise.lean#L93) 给出两个不同的最优决策 $(0,2)$ 和 $(0,3)$。

### 反例十二 · 严格递增、紧输入盒和正权重仍可能没有最小点

令 $U=[-1,0]$，$p_t=1$，取严格递增的跳跃代价

$$
\mathcal C(s)=
\begin{cases}
s,& s<1/2,\\
s+2,&s\ge1/2.
\end{cases}
$$

* [非凸性](../Tests/Counterexamples/Pointwise.lean#L113)。可行端点 $(-1,2),(0,2)$ 的代价分别为 7 和 4，中点 $(-1/2,2)$ 的代价为 $13/2$，大于端点均值 $11/2$。
* [没有最优决策](../Tests/Counterexamples/Pointwise.lean#L158)。对任意可行点，若 $-u\ge1/2$，代价至少为 $5/2$。可行点 $(-1/3,4/3)$ 的代价仅为 $19/9$。若 $-u<1/2$，取 $v=(u-1/2)/2$，则 $-1/2<v<u$。把输入改为 $v$、松弛改为 $2v+2$ 后，代价严格降低，因为消元后两点的代价差为 $(u-v)(4(u+v)+7)>0$。每个候选都能改进，尽管硬输入集紧且非空。
* [不具备二次规划表示](../Tests/Counterexamples/Pointwise.lean#L166)。若联合目标有上述二次表示，取 $\delta=0$ 就能推出输入代价连续，继而由紧集存在定理得到最小点，与上一条矛盾。

这个例子说明原书给出的严格递增条件本身不足以保证一般目标凸或取得最小值。它不影响平方代价下的结论。当前定理均固定状态，尚未由最优决策推出反馈正则性、递归可行性或采样间安全。

## 更新规则

新增或修改定理时，记录原书位置或项目来源、Lean 声明、假设变化、解的时间域、结论与已知反例。同步更新[定理索引](TheoremIndex.md#maintenance)、相关[验收清单](BookMap.md)和可运行测试。按[本地验证](../README.md#本地验证)检查代码、索引及公理依赖，另行人工核对数学含义。

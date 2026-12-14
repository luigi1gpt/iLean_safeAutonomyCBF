# CBF 理论库定理索引

[项目首页](../README.md) · [按原书查进度](BookMap.md) · [假设与反例](Assumptions.md) · [调用示例](LibraryUsage.md) · [定理入库标准](TheoremAdmission.md) · [维护规则](#maintenance)

每条主库公开具名定理或引理都有独立编号。按下表选择要证明的结论，也可用 Ctrl+F 搜索中文、英文、编号或 Lean 名称。条目中的完整声明名链接到源码对应行，复制名称即可在 Lean 中查询。

| 想证明什么 | 选用哪条结果 |
| --- | --- |
| 定理 2.1，闭环是否保持安全 | [状态反馈 CBF-001](#cbf-001) · [时间输入 CBF-002](#cbf-002) · [只检查零水平集 CBF-003](#cbf-003) |
| 如何验证边界条件 | [上升方向 CBF-004](#cbf-004) · [K 类零点 CBF-005](#cbf-005) · [一般向量场 INV-004](#inv-004) |
| 定理 2.2，能否得到统一指数界 | [状态反馈 CLF-001](#clf-001) · [时间输入 CLF-002](#clf-002) |
| 已知一条解，如何估计衰减 | [函数值 CLF-003](#clf-003) · [状态范数 CLF-004](#clf-004) |
| 安全解是否存在，多个安全集如何组合 | [安全解 INV-001](#inv-001) · [二元交集 INV-002](#inv-002) · [任意交集 INV-003](#inv-003) |
| 指数稳定还有哪些推论 | [零解保持 STAB-001](#stab-001) · [趋于零 STAB-002](#stab-002) · [收敛解存在 STAB-003](#stab-003) |
| 闭环是否正则，解的时间域能否缩小 | [局部 Lipschitz 性 DYN-001](#dyn-001) · [限制时间域 DYN-002](#dyn-002) · [较晚起点 DYN-003](#dyn-003) |
| K 类函数和指数估计用哪些引理 | [限制定义域 FND-001](#fnd-001) · [非负性 FND-002](#fnd-002) · [积分因子 FND-003](#fnd-003) · [二次界 FND-004](#fnd-004) |
| 第 2.5 节，能否找到同一个输入满足所有约束 | [输入判据 CON-001](#con-001) · [共同输入 CON-002](#con-002) · [与分别可行的关系 CON-003](#con-003) · [仿射约束 CON-004](#con-004) |

## 如何查询与选用

在主库构建完成后，以下代码可以直接查询反馈版定理 2.1 的完整类型和传递公理依赖。

```lean
import ILeanSafeAutonomyCBF

#check SafeAutonomyCBF.ControlAffineSystem.IsCBFWith.forwardInvariant
#print axioms SafeAutonomyCBF.ControlAffineSystem.IsCBFWith.forwardInvariant
```

给定控制仿射系统 $S$，用 $F$ 表示指定的闭环向量场，$C=\{z\mid b(z)\ge0\}$。`safeInputs` 同时要求输入允许和 CBF 不等式成立，`clfInputs` 同时要求输入允许和指定速率的 CLF 下降式成立。`IsForwardInvariant` 与 `IsExponentiallyStableFrom` 都对已有解作断言。需要存在性时，请另查前向完备性相关条目。

同一个中文主题可能有不同版本。例如只知道一条解上输入满足下降条件时，先看 [CLF-004](#clf-004)。若要对所有解给出统一指数界，再核对 [CLF-001](#clf-001) 和 [CLF-002](#clf-002) 的量词。

## 控制障碍函数与前向不变性

<a id="cbf-001"></a>

### CBF-001 · 状态反馈下的 CBF 前向不变性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Forward invariance under CBF feedback |
| 来源 | [原书定理 2.1](BookMap.md#step-4) 的状态反馈版，印刷第 13 页 |
| 数学假设 | `S.IsCBFWith b α` 成立，$k(t,z)$ 对时间和状态联合局部 Lipschitz。对每个 $t\ge0$、每个 $z\in C$，$k(t,z)$ 属于 `S.safeInputs b α z`。 |
| 数学结论 | 闭环 $F(t,z)=f(z)+g(z)k(t,z)$ 保持 $C$ 前向不变。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsCBFWith.forwardInvariant`](../ILeanSafeAutonomyCBF/CBF/ForwardInvariance.lean#L54) |
| 适用限制 | 仅在一条轨迹仍安全时检查输入不够，见[反例一](Assumptions.md#thm21)。要保证每个安全初值都有解，还须验证前向完备性，见 [INV-001](#inv-001)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="cbf-002"></a>

### CBF-002 · 时间输入下的 CBF 前向不变性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Forward invariance under a time-dependent input |
| 来源 | [原书定理 2.1](BookMap.md#step-4) 的时间输入版，印刷第 13 页 |
| 数学假设 | `S.IsCBFWith b α` 成立，$u$ 在 $[0,\infty)$ 上 Lipschitz。每个 $t\ge0$ 的同一输入 $u(t)$ 对所有 $z\in C$ 都属于 `S.safeInputs b α z`。 |
| 数学结论 | 代入 $k(t,z)=u(t)$ 后，$C$ 对所得闭环前向不变。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsCBFWith.forwardInvariant_input`](../ILeanSafeAutonomyCBF/CBF/ForwardInvariance.lean#L64) |
| 适用限制 | 信号只随时间变化。若输入依赖状态，应核对 [CBF-001](#cbf-001) 的反馈条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="cbf-003"></a>

### CBF-003 · CBF 零水平集上的向内判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Forward invariance from the CBF zero-level condition |
| 来源 | [定理 2.1](BookMap.md#step-4) 的项目辅助判据 |
| 数学假设 | `S.IsCBF b` 成立，$k$ 联合局部 Lipschitz，且对每个 $t\ge0$、每个 $b(z)=0$ 的点都有 $L_fb(z)+L_gb(z)k(t,z)\ge0$。 |
| 数学结论 | $C$ 对 $S$ 与 $k$ 组成的闭环前向不变。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsCBF.forwardInvariant_of_boundary`](../ILeanSafeAutonomyCBF/CBF/ForwardInvariance.lean#L41) |
| 适用限制 | 允许与边界相切。该判据不检查 $k(t,z)$ 是否属于允许输入集，若应用需要须另证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="cbf-004"></a>

### CBF-004 · 边界正则性给出障碍函数的上升方向

| 属性 | 内容 |
| --- | --- |
| 英文名称 | An increasing direction at a regular barrier boundary |
| 来源 | [定义 2.3](BookMap.md#step-3) 的推论，用于[正则边界判据](#inv-004) |
| 数学假设 | `S.IsCBFWith b α` 成立，$b(z)=0$。定义中的正则性给出 $L_gb(z)\ne0$。 |
| 数学结论 | 存在状态空间方向 $v$ 使 $Db(z)v>0$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsCBFWith.inwardDirection`](../ILeanSafeAutonomyCBF/CBF/ForwardInvariance.lean#L29) |
| 适用限制 | 方向 $v$ 只用于几何论证，不能据此断言存在满足输入限制的实际控制量。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="cbf-005"></a>

### CBF-005 · 覆盖安全值域的 K 类函数在零点取零

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Zero normalization of a barrier's class K witness |
| 来源 | [定义 2.1](BookMap.md#step-1) 在[定义 2.3](BookMap.md#step-3) 中的应用 |
| 数学假设 | `IsClassKFor α b` 成立，K 类函数的定义域覆盖安全状态上的障碍函数值。 |
| 数学结论 | $\alpha(0)=0$，可在 $b(z)=0$ 处消去 $\alpha(b(z))$。 |
| Lean 声明 | [`SafeAutonomyCBF.IsClassKFor.zero`](../ILeanSafeAutonomyCBF/CBF/Basic.lean#L28) |
| 适用限制 | 有限区间与非负半轴两种定义域均可使用。结论只涉及零点。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 控制 Lyapunov 函数与指数稳定性

<a id="clf-001"></a>

### CLF-001 · 状态反馈下的 CLF 指数稳定性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exponential stability under CLF feedback |
| 来源 | [原书定理 2.2](BookMap.md#step-6) 的状态反馈版，印刷第 14 页 |
| 数学假设 | `S.IsCLFWith V c₁ c₂ c₃` 成立。对所有 $t\ge t_0$ 和所有状态 $z$，$k(t,z)$ 属于 `S.clfInputs V c₃ z`。 |
| 数学结论 | 闭环满足 `IsExponentiallyStableFrom`。所有解共享增益 $M=\sqrt{c_2/c_1}$ 和速率 $r=c_3/2$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsCLFWith.exponentiallyStable`](../ILeanSafeAutonomyCBF/CLF/ExponentialStability.lean#L57) |
| 适用限制 | 须使用同一个 $c_3$。仅有下确界条件不够，见[反例二](Assumptions.md#thm22)。估计针对已有解。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="clf-002"></a>

### CLF-002 · 时间输入下的 CLF 指数稳定性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exponential stability under a time-dependent input |
| 来源 | [原书定理 2.2](BookMap.md#step-6) 的时间输入版，印刷第 14 页 |
| 数学假设 | `S.IsCLFWith V c₁ c₂ c₃` 成立。对输入 $u$ 产生的每条从 $t_0$ 起的解 $x$，每个 $t\ge t_0$ 都有 $u(t)$ 属于 `S.clfInputs V c₃ (x t)`。 |
| 数学结论 | 时间输入闭环从 $t_0$ 起满足统一指数界，增益 $\sqrt{c_2/c_1}$、速率 $c_3/2$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsCLFWith.exponentiallyStable_input`](../ILeanSafeAutonomyCBF/CLF/ExponentialStability.lean#L66) |
| 适用限制 | 只核实一条解时可用 [CLF-004](#clf-004)。从单条解推广到系统性质须核实对所有解的量词。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="clf-003"></a>

### CLF-003 · 单条轨迹上的 Lyapunov 函数指数估计

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exponential decay of the Lyapunov function along a solution |
| 来源 | [定理 2.2](BookMap.md#step-6) 的轨迹估计，使用 [FND-003](#fnd-003) |
| 数学假设 | `S.IsCLFWith V c₁ c₂ c₃` 成立，$x$ 是从 $t_0$ 起的闭环解。沿此解每个 $s\ge t_0$ 的实际输入都满足相应的允许性和下降条件。 |
| 数学结论 | 对 $t\ge t_0$，$V(x(t))\le e^{-c_3(t-t_0)}V(x(t_0))$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsCLFWith.value_le_exp`](../ILeanSafeAutonomyCBF/CLF/ExponentialStability.lean#L32) |
| 适用限制 | 这是函数值估计。允许正残差的松弛条件通常不足，见[反例四](Assumptions.md#relaxation)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="clf-004"></a>

### CLF-004 · 单条轨迹上的状态范数指数估计

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exponential norm estimate along a solution |
| 来源 | [定理 2.2](BookMap.md#step-6) 的轨迹估计，使用 [CLF-003](#clf-003) 和 [FND-004](#fnd-004) |
| 数学假设 | `S.IsCLFWith V c₁ c₂ c₃` 成立，$x$ 是从 $t_0$ 起的闭环解。沿此解对所有 $s\ge t_0$ 都满足 `clfInputs` 条件。 |
| 数学结论 | 对 $t\ge t_0$，$\lVert x(t)\rVert\le\sqrt{c_2/c_1}\,e^{-(c_3/2)(t-t_0)}\lVert x(t_0)\rVert$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsCLFWith.norm_le_exp`](../ILeanSafeAutonomyCBF/CLF/ExponentialStability.lean#L47) |
| 适用限制 | 二次界以原点为中心。不能直接当作对任意非零目标的跟踪估计。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 前向不变性与集合运算

<a id="inv-001"></a>

### INV-001 · 每个安全初值都存在全局安全解

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Existence of a global safe solution |
| 来源 | [定义 2.2](BookMap.md#step-2) 与式 (2.11) 后前向完备性假设的推论 |
| 数学假设 | $C$ 对 $F$ 前向不变，$F$ 前向完备，初值 $z\in C$。 |
| 数学结论 | 存在一条全局解 $x$，$x(0)=z$ 且所有 $t\ge0$ 都有 $x(t)\in C$。 |
| Lean 声明 | [`SafeAutonomyCBF.IsForwardInvariant.exists_safe_solution`](../ILeanSafeAutonomyCBF/Invariance/Basic.lean#L20) |
| 适用限制 | 不保证解唯一。只有对已有解的不变性时，尚不足以推出存在性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="inv-002"></a>

### INV-002 · 两个前向不变集的交集

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Forward invariance of a binary intersection |
| 来源 | [定义 2.2](BookMap.md#step-2) 的项目推论 |
| 数学假设 | 同一向量场 $F$ 分别保持 $A$ 和 $B$ 前向不变。 |
| 数学结论 | $A\cap B$ 对 $F$ 前向不变。可直接调用 `hA.inter hB`。 |
| Lean 声明 | [`SafeAutonomyCBF.IsForwardInvariant.inter`](../ILeanSafeAutonomyCBF/Invariance/Intersection.lean#L18) |
| 适用限制 | 仅在交集上检查两条 CBF 不等式不够，见[反例三](Assumptions.md#intersection)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="inv-003"></a>

### INV-003 · 任意一族前向不变集的交集

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Forward invariance of an indexed intersection |
| 来源 | [定义 2.2](BookMap.md#step-2) 的项目推论 |
| 数学假设 | 对每个指标 $i$，$C_i$ 都对同一向量场 $F$ 前向不变。 |
| 数学结论 | $\bigcap_i C_i$ 对 $F$ 前向不变，包括空指标族对应的整个状态空间。 |
| Lean 声明 | [`SafeAutonomyCBF.IsForwardInvariant.iInter`](../ILeanSafeAutonomyCBF/Invariance/Intersection.lean#L26) |
| 适用限制 | 各集合分别有自己的安全控制律时，须另证有一个共同闭环满足全部前提。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="inv-004"></a>

### INV-004 · 正则零水平集上的前向不变性判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Forward invariance at a regular zero level |
| 来源 | [定理 2.1](BookMap.md#step-4) 的通用辅助判据 |
| 数学假设 | $F$ 联合局部 Lipschitz，$b\in C^1$。每个 $b(z)=0$ 的点都存在 $v$ 使 $Db(z)v>0$，且对所有 $t\ge0$ 有 $Db(z)F(t,z)\ge0$。 |
| 数学结论 | $\{z\mid b(z)\ge0\}$ 对 $F$ 前向不变。 |
| Lean 声明 | [`SafeAutonomyCBF.forwardInvariant_of_boundary`](../ILeanSafeAutonomyCBF/Invariance/RegularBoundary.lean#L135) |
| 适用限制 | 适用于一般向量场。若零水平点处 $Db(z)=0$，上升方向假设不成立。控制仿射系统可另查 [CBF-003](#cbf-003)。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 指数稳定性的推论

<a id="stab-001"></a>

### STAB-001 · 从原点出发的解保持为零

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A solution starting at the origin stays at the origin |
| 来源 | [定理 2.2](BookMap.md#step-6) 所用指数稳定性定义的推论 |
| 数学假设 | $F$ 从 $t_0$ 起满足指数稳定性估计，$x$ 是相应解且 $x(t_0)=0$。 |
| 数学结论 | 所有 $t\ge t_0$ 都有 $x(t)=0$。 |
| Lean 声明 | [`SafeAutonomyCBF.IsExponentiallyStableFrom.eq_zero`](../ILeanSafeAutonomyCBF/Stability/Exponential.lean#L28) |
| 适用限制 | 只断言任何给定的零初值解保持为零，未证明这样的解存在。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="stab-002"></a>

### STAB-002 · 指数稳定推出解收敛到原点

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Convergence to the origin under exponential stability |
| 来源 | [定理 2.2](BookMap.md#step-6) 所用指数稳定性定义的推论 |
| 数学假设 | $F$ 从 $t_0$ 起满足增益 $M>0$、速率 $r>0$ 的指数界，$x$ 是从 $t_0$ 起的解。 |
| 数学结论 | $\lim_{t\to\infty}x(t)=0$。 |
| Lean 声明 | [`SafeAutonomyCBF.IsExponentiallyStableFrom.tendsto_zero`](../ILeanSafeAutonomyCBF/Stability/Exponential.lean#L33) |
| 适用限制 | 需要整个时间半轴上的解和正衰减率，有限时间内的下降不足以推出此极限。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="stab-003"></a>

### STAB-003 · 每个初值都存在指数收敛的全局解

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Existence of a globally defined exponentially convergent solution |
| 来源 | [定理 2.2](BookMap.md#step-6) 的存在性推论，结合前向完备性 |
| 数学假设 | $F$ 从时刻零起满足指数稳定性估计，且 $F$ 前向完备。初值 $z$ 任意。 |
| 数学结论 | 存在 $x(0)=z$ 的全局解，所有 $t\ge0$ 都有 $\lVert x(t)\rVert\le Me^{-rt}\lVert z\rVert$，且 $x(t)\to0$。 |
| Lean 声明 | [`SafeAutonomyCBF.IsExponentiallyStableFrom.exists_convergent_solution`](../ILeanSafeAutonomyCBF/Stability/Exponential.lean#L45) |
| 适用限制 | 起点固定为零。若还要证明同一条解安全，参见[组合示例](../Examples/SafeAndConvergent.lean)。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 闭环与轨迹

<a id="dyn-001"></a>

### DYN-001 · 闭环向量场的局部 Lipschitz 性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Local Lipschitz continuity of the closed-loop vector field |
| 来源 | 原书式 (2.11) 的正则性推论，用于[定理 2.1](BookMap.md#step-4) |
| 数学假设 | 漂移项 $f$、连续线性映射值函数 $g$ 和反馈 $k$ 局部 Lipschitz，$k$ 的变量为时间与状态组成的有序对。 |
| 数学结论 | $(t,z)\mapsto f(z)+g(z)k(t,z)$ 联合局部 Lipschitz。 |
| Lean 声明 | [`SafeAutonomyCBF.locallyLipschitz_closedLoop`](../ILeanSafeAutonomyCBF/Dynamics/ClosedLoop.lean#L16) |
| 适用限制 | 结论只给出正则性，不保证输入允许或解在整个半轴存在。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="dyn-002"></a>

### DYN-002 · 将解限制到较小时间域

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Restriction of a solution to a smaller time domain |
| 来源 | [定义 2.2](BookMap.md#step-2) 的轨迹辅助引理 |
| 数学假设 | $x$ 在 $T$ 上满足 `IsSolutionOn F x T`，且 $T'\subseteq T$。 |
| 数学结论 | 同一条轨迹在 $T'$ 上满足 `IsSolutionOn F x T'`。 |
| Lean 声明 | [`SafeAutonomyCBF.IsSolutionOn.mono`](../ILeanSafeAutonomyCBF/Dynamics/Trajectory.lean#L24) |
| 适用限制 | 使用时间集合内的导数。不能反向推出局部解可延拓。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="dyn-003"></a>

### DYN-003 · 从较晚时刻重新考察已有解

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Restriction of a global solution to a later starting time |
| 来源 | [定义 2.2](BookMap.md#step-2) 的轨迹推论，使用 [DYN-002](#dyn-002) |
| 数学假设 | $x$ 是定义在 $[0,\infty)$ 上的解，$t_0\ge0$。 |
| 数学结论 | 同一条轨迹满足 `IsSolutionFrom F x t₀`。 |
| Lean 声明 | [`SafeAutonomyCBF.IsSolution.fromTime`](../ILeanSafeAutonomyCBF/Dynamics/Trajectory.lean#L36) |
| 适用限制 | 沿用原时间坐标。结论不涵盖从 $t_0$ 出发但无法向更早时刻延拓的其他轨迹。 |
| 验证状态 | ✅ Lean 4 已验证 |

## K 类函数与指数估计

<a id="fnd-001"></a>

### FND-001 · 扩展 K 类函数限制为普通 K 类函数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Restriction of an extended class K function |
| 来源 | [原书定义 2.1](BookMap.md#step-1) 的条件推论 |
| 数学假设 | `IsExtendedClassK α a b` 成立，且 $\alpha$ 在 $[-b,a)$ 上 Lipschitz。 |
| 数学结论 | $\alpha$ 在 $[0,a)$ 上满足 `IsClassK α a`。 |
| Lean 声明 | [`SafeAutonomyCBF.IsExtendedClassK.restrict`](../ILeanSafeAutonomyCBF/Foundations/ClassK.lean#L30) |
| 适用限制 | 本库的扩展 K 类定义只要求正区间参数、严格递增及零点归一化，调用时要另给 Lipschitz 界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="fnd-002"></a>

### FND-002 · K 类函数在定义域内非负

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Nonnegativity of a class K function on its domain |
| 来源 | [原书定义 2.1](BookMap.md#step-1) 的推论 |
| 数学假设 | `IsClassK α a` 成立。 |
| 数学结论 | $\alpha$ 将 $[0,a)$ 映入 $[0,\infty)$。 |
| Lean 声明 | [`SafeAutonomyCBF.IsClassK.mapsTo`](../ILeanSafeAutonomyCBF/Foundations/ClassK.lean#L35) |
| 适用限制 | 结论不约束 $a$ 处或区间外的函数值。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="fnd-003"></a>

### FND-003 · 标量微分不等式的指数上界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exponential upper bound from a scalar differential inequality |
| 来源 | [定理 2.2](BookMap.md#step-6) 的实分析辅助引理 |
| 数学假设 | 在 $[t_0,\infty)$ 上 $v$ 具有域内导数 $v'$，并处处满足 $v'(s)+c\,v(s)\le0$。 |
| 数学结论 | 对 $t\ge t_0$，$v(t)\le e^{-c(t-t_0)}v(t_0)$。 |
| Lean 声明 | [`SafeAutonomyCBF.exp_bound_of_deriv`](../ILeanSafeAutonomyCBF/Foundations/ExponentialBound.lean#L22) |
| 适用限制 | 起点只需右导数。$c$ 可为任意实数，只有 $c>0$ 时指数因子才衰减。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="fnd-004"></a>

### FND-004 · 从二次界得到半速率指数上界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exponential estimate with half the exponent from a quadratic bound |
| 来源 | [定理 2.2](BookMap.md#step-6) 的代数辅助引理 |
| 数学假设 | $b\ge0$，$c_1,c_2>0$ 且 $c_1a^2\le e^{-c_3d}c_2b^2$。 |
| 数学结论 | $a\le\sqrt{c_2/c_1}\,e^{-(c_3/2)d}b$。 |
| Lean 声明 | [`SafeAutonomyCBF.exp_bound_of_sq_bound`](../ILeanSafeAutonomyCBF/Foundations/ExponentialBound.lean#L41) |
| 适用限制 | 这里的 $a,b,d$ 是实数。用于状态估计时取两端的范数和时间差，$b\ge0$ 保证右端开方的符号正确。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 约束与点态联合可行性

本组条目属于开发版。定义见[仿射约束](../ILeanSafeAutonomyCBF/Constraints/Affine.lean)和[联合可行性](../ILeanSafeAutonomyCBF/Constraints/JointFeasibility.lean)。[两条约束的冲突反例](../Tests/Counterexamples/JointFeasibility.lean)在回归测试中验证。

<a id="con-001"></a>

### CON-001 · 公共输入集的成员判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Membership in the joint input set |
| 来源 | [原书第 2.5.2 节](BookMap.md#step-7)可行性讨论的项目引理，印刷第 17 页 |
| 数学假设 | 给定允许输入集 $D$、任意指标族 $C_i$ 和候选输入 $u$。 |
| 数学结论 | $u\in D\cap\bigcap_i C_i$ 当且仅当 $u\in D$ 且对所有 $i$ 都有 $u\in C_i$。 |
| Lean 声明 | [`SafeAutonomyCBF.mem_jointInputs`](../ILeanSafeAutonomyCBF/Constraints/JointFeasibility.lean#L36) |
| 适用限制 | 检验的是一个给定输入。即使指标族为空，仍须检查 $u\in D$。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="con-002"></a>

### CON-002 · 联合可行的共同输入判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Joint feasibility as existence of a common input |
| 来源 | [原书第 2.5.2 节](BookMap.md#step-7)可行性讨论的项目引理，印刷第 17 页 |
| 数学假设 | 给定同一时刻、同一状态下的允许输入集 $D$ 和各条约束允许的输入集 $C_i$。 |
| 数学结论 | 公共输入集非空当且仅当 $\exists u\in D,\ \forall i,\ u\in C_i$。 |
| Lean 声明 | [`SafeAutonomyCBF.isJointlyFeasible_iff`](../ILeanSafeAutonomyCBF/Constraints/JointFeasibility.lean#L41) |
| 适用限制 | 这是点态存在性。尚未给出控制器的选取方式、正则性、最优性或跨时间的可行性保证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="con-003"></a>

### CON-003 · 联合可行推出各条约束分别可行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Joint feasibility implies individual feasibility |
| 来源 | [原书第 2.5.2 节](BookMap.md#step-7)可行性讨论的项目引理，印刷第 17 页 |
| 数学假设 | `IsJointlyFeasible D C` 成立。 |
| 数学结论 | `IsIndividuallyFeasible D C` 成立。对每个指标，复用同一个共同输入即可。 |
| Lean 声明 | [`SafeAutonomyCBF.IsJointlyFeasible.individually`](../ILeanSafeAutonomyCBF/Constraints/JointFeasibility.lean#L46) |
| 适用限制 | 逆命题一般不成立。即使只有两条一维仿射约束且允许集为闭区间，仍可能冲突，见[反例五](Assumptions.md#joint)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="con-004"></a>

### CON-004 · 仿射约束族的联合可行判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Joint feasibility of affine inequalities |
| 来源 | [原书第 2.5.2 节](BookMap.md#step-7)可行性讨论的项目引理，印刷第 17 页 |
| 数学假设 | 输入属于实赋范空间，允许集为 $D$。每条仿射约束都写成 $L_i(u)\le b_i$，其中 $L_i$ 为连续线性泛函。 |
| 数学结论 | 以各行的 `inputs` 为约束族时，联合可行当且仅当 $\exists u\in D,\ \forall i,\ L_i(u)\le b_i$。 |
| Lean 声明 | [`SafeAutonomyCBF.isJointlyFeasible_affine_iff`](../ILeanSafeAutonomyCBF/Constraints/JointFeasibility.lean#L52) |
| 适用限制 | 适用于固定参数的行。下界需两边同时取负号。若含共享松弛变量，必须让各行使用同一组决策变量。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="maintenance"></a>

## 索引维护规则

1. **确定范围。** 收录 `ILeanSafeAutonomyCBF` 主库中公开具名的定理和引理。定义与结构见[现有声明的归属](Architecture.md#migration)，示例和反例见[使用指南](LibraryUsage.md)和[假设清单](Assumptions.md)。私有证明、结构投影和 Lean 自动生成的辅助声明不单列。
2. **分配编号。** 在对应主题内顺延编号，采用大写字母、短横线和至少三位数字。一个声明一个编号，原书同一命题的不同版本各有编号。新增主题可用新前缀。编号用于稳定引用，不替代原书编号。
3. **登记与修订。** 复制同类条目的锚点、三级标题和表格，更新页首导航。锚点为编号的小写形式。改名或移动时保留编号，同步更新完整声明名和源码行链接。删除或合并时移除旧条目和失效链接，在[变更记录](#history)中注明去向，已使用编号不再分配。
4. **验收。** 按[定理入库流程](TheoremAdmission.md#verify)运行 `lake test`、内核重放和下游验证。自动检查核对声明覆盖、编号与声明唯一性、锚点、条目字段、源码位置、总入口可见性和编号历史。遇到漏登或行号变化时，检查输出会给出应填写的 Lean 声明行。由研究者复核名称、来源、假设、结论、适用限制与验证状态。涉及原书进度时同步[验收清单](BookMap.md#update)。

<a id="history"></a>

## 编号变更记录

[编号历史表](TheoremHistory.tsv)从 `v0.1.0` 的 23 条定理开始。每行依次填写版本、编号、操作、Lean 声明全名、类型指纹和理由，用制表符分隔。只在末尾追加，不回写旧行。仅移动文件或调整行号而全名和命题均未变时，只更新索引链接。

| 操作 | 何时使用 | 编号规则 |
| --- | --- | --- |
| `add` | 首次登记 | 分配新编号，不能占用其他编号曾经使用的声明名 |
| `rename` | 修改声明全名 | 沿用编号和类型指纹，记录新名字 |
| `revise` | 修订假设、结论或依赖定义的含义 | 沿用编号和声明名，写入当前指纹并说明变化。若新旧版本同时保留，另为新增版本分配编号 |
| `retire` | 撤销或合并条目 | 沿用最后的名字与指纹，说明原因和替代去向，永久保留旧编号 |

运行 `lake test` 可获得当前声明的 `typeHash`。若同时改名和修改命题，先以旧指纹登记改名，再以新指纹登记修订。指纹由锁定工具链对 Lean 声明类型的表示计算，只提示类型变化。证明正文、同名定义的数学含义及等价性仍需人工核对。工具链升级也可能影响指纹。

在 Git 仓库中，检查程序将文件与当前提交、最近可达的版本标签以及 CI 指定的变更基线比较，忽略换行风格差异。基线尚无历史表时从首次登记开始。在无 Git 元数据的源码包中，只能重放现有记录并对照当前声明。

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
| 输入盒与 CBF、CLF 不等式怎样连接 | [闭性 CON-005](#con-005) · [标量 CON-006](#con-006) · [欧氏盒 CON-007](#con-007) · [CBF CON-008](#con-008) · [CLF CON-009](#con-009) · [共同输入 CON-010](#con-010) |
| 式 (2.17)–(2.20) 的基本性质 | [分量界 OCP-001](#ocp-001) · [初值 OCP-002](#ocp-002) · [目标零点 OCP-003](#ocp-003) · [可微性 OCP-004](#ocp-004) · [逐时输入 OCP-005](#ocp-005) |
| OCP-CBF 与 OCP 何时可行 | [消去松弛 OCP-006](#ocp-006) · [保号 FND-005](#fnd-005) · [同一轨迹 OCP-007](#ocp-007) · [问题存在性 OCP-008](#ocp-008) · [充要条件 OCP-009](#ocp-009) |
| 输入盒何时紧，仿射约束是否闭、凸 | [仿射闭集 CON-011](#con-011) · [仿射凸集 CON-012](#con-012) · [盒凸性 CON-013](#con-013) · [标量紧性 CON-014](#con-014) · [欧氏紧性 CON-015](#con-015) |
| 平方代价和二次结构有哪些性质 | [连续 OPT-001](#opt-001) · [凸 OPT-002](#opt-002) · [严格凸 OPT-003](#opt-003) · [二次型 OPT-004](#opt-004) |
| 如何消去松弛并保持最优性 | [固定输入 OPT-005](#opt-005) · [逐点可行 OPT-006](#opt-006) · [代价下界 OPT-007](#opt-007) · [唯一松弛 OPT-008](#opt-008) · [消元判据 OPT-009](#opt-009) · [最优松弛 OPT-010](#opt-010) |
| 如何证明一般逐点问题的最优性 | [紧集存在 OPT-011](#opt-011) · [严格凸唯一 OPT-012](#opt-012) · [平方罚项 OPT-013](#opt-013) |
| 式 (2.21) 中哪些决策可行 | [同一输入 QP-001](#qp-001) · [非空 QP-002](#qp-002) · [轨迹推论 QP-003](#qp-003) · [公共输入集 QP-004](#qp-004) |
| 什么时候能得到凸可行域和 QP | [仿射行 QP-005](#qp-005) · [凸集 QP-006](#qp-006) · [二次规划 QP-007](#qp-007) |
| 式 (2.21) 何时有唯一最优决策 | [证书与可行性 QP-008](#qp-008) · [存在性 QP-009](#qp-009) · [唯一性 QP-010](#qp-010) |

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

<a id="fnd-005"></a>

### FND-005 · 有限区间上负值处导数非负的保号引理

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Nonnegativity from a derivative bound at negative values |
| 来源 | [原书式 (2.20)](BookMap.md#step-7) 的项目推论，印刷第 15 页 |
| 数学假设 | $y(0)\ge0$，$y$ 在 $[0,T]$ 上有区间内导数，且 $y(t)<0$ 时 $y'(t)\ge0$。 |
| 数学结论 | 对每个 $t\in[0,T]$ 都有 $y(t)\ge0$。 |
| Lean 声明 | [`SafeAutonomyCBF.nonneg_of_deriv_nonneg_of_neg`](../ILeanSafeAutonomyCBF/Foundations/Nonnegative.lean#L18) |
| 适用限制 | 须在负值处控制导数。只在零点控制导数无法照此推导。 |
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

<a id="con-005"></a>

### CON-005 · 输入盒的闭性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Closedness of a coordinate box |
| 来源 | [原书式 (2.19)](BookMap.md#step-7) 的项目推论，印刷第 14 页 |
| 数学假设 | 每个坐标函数都是实赋范空间上的连续线性泛函。 |
| 数学结论 | 所有坐标同时满足上下界的输入组成闭集。 |
| Lean 声明 | [`SafeAutonomyCBF.InputBox.isClosed_inputs`](../ILeanSafeAutonomyCBF/Constraints/InputBox.lean#L29) |
| 适用限制 | 不要求坐标分离点，闭集可能为空或无界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="con-006"></a>

### CON-006 · 标量输入盒的成员判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Membership in a scalar input box |
| 来源 | [原书式 (2.19)](BookMap.md#step-7) 的项目推论，印刷第 14 页 |
| 数学假设 | 标量输入 $u$、下界 $l$ 和上界 $h$ 为实数。 |
| 数学结论 | $u$ 属于标量盒当且仅当 $l\le u\le h$。 |
| Lean 声明 | [`SafeAutonomyCBF.InputBox.mem_scalar`](../ILeanSafeAutonomyCBF/Constraints/InputBox.lean#L41) |
| 适用限制 | 包括端点，$l>h$ 时无解。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="con-007"></a>

### CON-007 · 欧氏输入盒的分量判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Membership in a Euclidean input box |
| 来源 | [原书式 (2.19)](BookMap.md#step-7) 的项目推论，印刷第 14 页 |
| 数学假设 | 有限指标集，欧氏空间采用标准坐标投影。 |
| 数学结论 | $u$ 属于输入盒当且仅当每个分量满足 $l_i\le u_i\le h_i$。 |
| Lean 声明 | [`SafeAutonomyCBF.InputBox.mem_euclidean`](../ILeanSafeAutonomyCBF/Constraints/InputBox.lean#L52) |
| 适用限制 | 这是分量约束，不能换成一个范数上界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="con-008"></a>

### CON-008 · CBF 硬约束的仿射表示

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Affine form of the hard CBF inequality |
| 来源 | [原书式 (2.20)](BookMap.md#step-7) 的项目推论，印刷第 15 页 |
| 数学假设 | 固定系统、状态、障碍函数和 $\alpha$。 |
| 数学结论 | $u$ 满足仿射行 $-L_gb\,u\le L_fb+\alpha(b)$ 当且仅当 `cbfValue` 非负。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.mem_cbfRow_iff`](../ILeanSafeAutonomyCBF/Constraints/BarrierRows.lean#L37) |
| 适用限制 | 只改写一个不等式，未加入输入盒或推导安全性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="con-009"></a>

### CON-009 · 松弛 CLF 约束的仿射表示

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Affine form of the relaxed CLF inequality |
| 来源 | [原书式 (2.20)](BookMap.md#step-7) 的项目推论，印刷第 15 页 |
| 数学假设 | 固定系统、状态、$V,\varepsilon$ 和实数松弛量 $\delta$。 |
| 数学结论 | $u$ 满足仿射行 $L_gV\,u\le\delta-L_fV-\varepsilon V$ 当且仅当 `clfValue` 不超过 $\delta$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.mem_relaxedCLFRow_iff`](../ILeanSafeAutonomyCBF/Constraints/BarrierRows.lean#L43) |
| 适用限制 | 只改写当前一行，不提供指数衰减界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="con-010"></a>

### CON-010 · 两条约束与允许输入的联合判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Joint membership for the CBF and relaxed CLF rows |
| 来源 | [原书式 (2.20)](BookMap.md#step-7) 的项目推论，印刷第 15 页 |
| 数学假设 | 在同一状态和同一个给定松弛量处检查输入。 |
| 数学结论 | $u$ 属于 `barrierInputs` 当且仅当它属于允许输入集，且同时满足 CBF 与松弛 CLF 不等式。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.mem_barrierInputs_iff`](../ILeanSafeAutonomyCBF/Constraints/BarrierRows.lean#L49) |
| 适用限制 | 这是点态判据，未断言全时域存在可行轨迹。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="con-011"></a>

### CON-011 · 仿射约束允许集的闭性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Closedness of an affine half-space |
| 来源 | [原书式 (2.21)](BookMap.md#step-7) 的项目引理，印刷第 16 页 |
| 数学假设 | 输入属于实赋范空间，约束形如 $L(u)\le b$，$L$ 连续线性。 |
| 数学结论 | 该行的允许输入集是闭集。 |
| Lean 声明 | [`SafeAutonomyCBF.AffineConstraint.isClosed_inputs`](../ILeanSafeAutonomyCBF/Constraints/InputGeometry.lean#L22) |
| 适用限制 | 闭性不保证有界或非空。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="con-012"></a>

### CON-012 · 仿射约束允许集的凸性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Convexity of an affine half-space |
| 来源 | [原书式 (2.21)](BookMap.md#step-7) 的项目引理，印刷第 16 页 |
| 数学假设 | 固定连续线性泛函 $L$ 与标量上界 $b$。 |
| 数学结论 | $L(u)\le b$ 的解集是凸集。 |
| Lean 声明 | [`SafeAutonomyCBF.AffineConstraint.convex_inputs`](../ILeanSafeAutonomyCBF/Constraints/InputGeometry.lean#L26) |
| 适用限制 | 只描述约束几何，不涉及目标函数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="con-013"></a>

### CON-013 · 分量输入盒的凸性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Convexity of coordinate boxes |
| 来源 | [原书式 (2.21)](BookMap.md#step-7) 的项目引理，印刷第 16 页 |
| 数学假设 | 每个坐标都是连续线性泛函，按坐标同时施加上下界。 |
| 数学结论 | 输入盒是凸集。 |
| Lean 声明 | [`SafeAutonomyCBF.InputBox.convex_inputs`](../ILeanSafeAutonomyCBF/Constraints/InputGeometry.lean#L30) |
| 适用限制 | 允许空盒，也允许无穷多个坐标。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="con-014"></a>

### CON-014 · 标量输入盒的紧性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Compactness of scalar boxes |
| 来源 | [原书式 (2.21)](BookMap.md#step-7) 的项目引理，印刷第 16 页 |
| 数学假设 | 标量上下界均为实数。 |
| 数学结论 | `InputBox.scalar` 的允许集紧。 |
| Lean 声明 | [`SafeAutonomyCBF.InputBox.isCompact_scalar`](../ILeanSafeAutonomyCBF/Constraints/InputGeometry.lean#L36) |
| 适用限制 | 下界大于上界时得到空紧集。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="con-015"></a>

### CON-015 · 欧氏输入盒的紧性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Compactness of Euclidean boxes |
| 来源 | [原书式 (2.21)](BookMap.md#step-7) 的项目引理，印刷第 16 页 |
| 数学假设 | 有限指标集，标准欧氏坐标，逐分量实数上下界。 |
| 数学结论 | `InputBox.euclidean` 的允许集紧。 |
| Lean 声明 | [`SafeAutonomyCBF.InputBox.isCompact_euclidean`](../ILeanSafeAutonomyCBF/Constraints/InputGeometry.lean#L41) |
| 适用限制 | 任意线性坐标可能忽略某些方向，不能对一般 `InputBox` 直接使用。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 有限时域最优控制与可行性

以下条目采用[式 (2.17)–(2.20) 的约束与解概念](Assumptions.md#ocp)。`Feasible` 检查给定轨迹，`IsFeasible` 量化轨迹的存在，`IsOptimal` 还要求代价可积并在可积的可行域上取得最小值。

<a id="ocp-001"></a>

### OCP-001 · 轨迹的逐分量输入界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Componentwise bounds on an admissible path |
| 来源 | [原书式 (2.19)](BookMap.md#step-7) 的项目推论，印刷第 14 页 |
| 数学假设 | $(x,u)$ 满足共同的初值、动力学和输入约束，$t\in[0,T]$。 |
| 数学结论 | 每个坐标 $i$ 都有 $l_i\le\mathrm{coord}_i(u(t))\le h_i$。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.Admissible.bounds`](../ILeanSafeAutonomyCBF/OptimalControl/Problem.lean#L75) |
| 适用限制 | 对任意指定时刻成立，不涉及状态安全。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ocp-002"></a>

### OCP-002 · 原问题可行要求初值安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Initial safety from OCP feasibility |
| 来源 | [原书式 (2.18)](BookMap.md#step-7) 的项目推论，印刷第 14 页 |
| 数学假设 | 固定初值的原 OCP 至少有一条可行轨迹。 |
| 数学结论 | $b(x_0)\ge0$。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.IsFeasible.initial_safe`](../ILeanSafeAutonomyCBF/OptimalControl/Problem.lean#L82) |
| 适用限制 | 初值安全本身不足以保证全程可行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ocp-003"></a>

### OCP-003 · 目标二次型的零点

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Zero set of the target quadratic |
| 来源 | [原书式 (2.20)](BookMap.md#step-7) 的项目推论，印刷第 15 页 |
| 数学假设 | 连续双线性形式在每个非零向量的对角线上严格为正。 |
| 数学结论 | $V(z)=0\iff z=K$，允许非零目标。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.V_eq_zero_iff`](../ILeanSafeAutonomyCBF/OptimalControl/CBF.lean#L66) |
| 适用限制 | 没有断言目标可达或满足定义 2.4 的下降条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ocp-004"></a>

### OCP-004 · 目标二次型连续可微

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Continuous differentiability of the target quadratic |
| 来源 | [原书式 (2.20)](BookMap.md#step-7) 的项目推论，印刷第 15 页 |
| 数学假设 | $V(z)$ 由连续双线性形式作用于两份 $z-K$ 构成。 |
| 数学结论 | $V$ 为 $C^1$ 函数，可计算其 Lie 导数。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.contDiff_V`](../ILeanSafeAutonomyCBF/OptimalControl/CBF.lean#L75) |
| 适用限制 | 未给出随闭环解的衰减估计。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ocp-005"></a>

### OCP-005 · 可行轨迹给出逐时共同输入

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Pointwise joint input from an OCP-CBF path |
| 来源 | [原书式 (2.20)](BookMap.md#step-7) 的项目推论，印刷第 15 页 |
| 数学假设 | $(x,u,\delta)$ 对式 (2.20) 可行，$t\in[0,T]$。 |
| 数学结论 | 实际输入 $u(t)$ 属于 $x(t),\delta(t)$ 对应的 `barrierInputs`。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.Feasible.mem_barrierInputs`](../ILeanSafeAutonomyCBF/OptimalControl/CBF.lean#L82) |
| 适用限制 | 不能从每个状态各有一个输入反推存在整条解。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ocp-006"></a>

### OCP-006 · 消去自由 CLF 松弛函数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Elimination of the free CLF slack |
| 来源 | [原书式 (2.20)](BookMap.md#step-7) 的项目推论，印刷第 15 页 |
| 数学假设 | 固定状态和输入轨迹，允许任意实值松弛函数。 |
| 数学结论 | 存在使式 (2.20) 约束成立的 $\delta$，当且仅当轨迹满足共同条件和全程 CBF 不等式。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.exists_slack_iff`](../ILeanSafeAutonomyCBF/OptimalControl/CBF.lean#L89) |
| 适用限制 | 可取 $\delta$ 等于 CLF 左端。未保证代价可积或最小。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ocp-007"></a>

### OCP-007 · 从 OCP-CBF 轨迹推出原 OCP 轨迹可行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Pathwise sufficiency of the CBF constraint |
| 来源 | [原书式 (2.20)](BookMap.md#step-7) 的项目推论，印刷第 15 页 |
| 数学假设 | $(x,u,\delta)$ 对式 (2.20) 可行，$b(x_0)\ge0$，每个 $r<0$ 满足 $\alpha(r)\le0$。 |
| 数学结论 | 同一对 $(x,u)$ 满足原问题约束，特别是 $[0,T]$ 上始终有 $b(x(t))\ge0$。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.Feasible.toOCP`](../ILeanSafeAutonomyCBF/OptimalControl/Feasibility.lean#L28) |
| 适用限制 | 使用全区间经典解和全程不等式，不能仅检查尚未越界的时刻。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ocp-008"></a>

### OCP-008 · OCP-CBF 可行推出原 OCP 可行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | OCP feasibility from OCP-CBF feasibility |
| 来源 | [原书式 (2.20)](BookMap.md#step-7) 的项目推论，印刷第 15 页 |
| 数学假设 | 式 (2.20) 存在可行三元组，$b(x_0)\ge0$，每个 $r<0$ 满足 $\alpha(r)\le0$。 |
| 数学结论 | 同一系统、输入盒、初值和时域的原 OCP 存在可行解。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.IsFeasible.toOCP`](../ILeanSafeAutonomyCBF/OptimalControl/Feasibility.lean#L45) |
| 适用限制 | 逆向一般不成立，见[两类反例](Assumptions.md#ocp)。该结论不比较最优值。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ocp-009"></a>

### OCP-009 · 满足全程 CBF 条件的原可行轨迹判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | OCP-CBF feasibility via a safe path with the CBF inequality |
| 来源 | [原书式 (2.20)](BookMap.md#step-7) 的项目推论，印刷第 15 页 |
| 数学假设 | $b(x_0)\ge0$，每个 $r<0$ 满足 $\alpha(r)\le0$，CLF 松弛为自由实值函数。 |
| 数学结论 | 式 (2.20) 可行当且仅当原问题存在一对可行的 $(x,u)$，其实际输入在整个区间上满足 CBF 不等式。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.isFeasible_iff_exists_safe_path`](../ILeanSafeAutonomyCBF/OptimalControl/Feasibility.lean#L52) |
| 适用限制 | 须由同一轨迹和控制实现。此处只研究约束可行性。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 逐点优化与最优松弛

以下条目对一般逐点问题使用 $R(u)$ 表示软约束左端，要求 $\delta\ge R(u)$。控制代价与 $p\delta^2$ 的和为完整代价。具体用法见[式 (2.21) 调用示例](LibraryUsage.md#pointwise)。

<a id="opt-001"></a>

### OPT-001 · 平方控制代价与松弛罚项的连续性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Continuity of the weighted squared cost |
| 来源 | [原书式 (2.21)](BookMap.md#step-7) 的项目引理，印刷第 16 页 |
| 数学假设 | 输入属于赋范加法群，$p$ 为实数。 |
| 数学结论 | $(u,\delta)\mapsto\lVert u\rVert^2+p\delta^2$ 连续。 |
| Lean 声明 | [`SafeAutonomyCBF.continuous_quadraticCost`](../ILeanSafeAutonomyCBF/Optimization/QuadraticCost.lean#L22) |
| 适用限制 | 没有要求 $p$ 非负，也未推出凸性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="opt-002"></a>

### OPT-002 · 非负权重下的联合凸性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Convexity of the weighted squared cost |
| 来源 | [原书式 (2.21)](BookMap.md#step-7) 的项目引理，印刷第 16 页 |
| 数学假设 | 输入属于实内积空间，$p\ge0$。 |
| 数学结论 | $\lVert u\rVert^2+p\delta^2$ 在整个决策空间上凸。 |
| Lean 声明 | [`SafeAutonomyCBF.convexOn_quadraticCost`](../ILeanSafeAutonomyCBF/Optimization/QuadraticCost.lean#L42) |
| 适用限制 | $p=0$ 时目标无法区分同一输入的不同松弛量。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="opt-003"></a>

### OPT-003 · 正权重下的联合严格凸性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict convexity of the weighted squared cost |
| 来源 | [原书式 (2.21)](BookMap.md#step-7) 的项目引理，印刷第 16 页 |
| 数学假设 | 输入属于实内积空间，$p>0$。 |
| 数学结论 | $\lVert u\rVert^2+p\delta^2$ 关于整个决策对严格凸。 |
| Lean 声明 | [`SafeAutonomyCBF.strictConvexOn_quadraticCost`](../ILeanSafeAutonomyCBF/Optimization/QuadraticCost.lean#L52) |
| 适用限制 | 给出唯一性还需凸可行域与最优解的存在。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="opt-004"></a>

### OPT-004 · 平方范数的二次型表示

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Quadratic representation of the squared norm |
| 来源 | [原书式 (2.21)](BookMap.md#step-7) 的项目引理，印刷第 16 页 |
| 数学假设 | 实内积空间。 |
| 数学结论 | $\lVert u\rVert^2$ 满足 `IsQuadraticObjective`，可取内积为双线性型。 |
| Lean 声明 | [`SafeAutonomyCBF.isQuadraticObjective_norm_sq`](../ILeanSafeAutonomyCBF/Optimization/QuadraticProgram.lean#L33) |
| 适用限制 | 任意赋范空间不一定有此表示。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="opt-005"></a>

### OPT-005 · 固定输入的松弛消去

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Slack elimination for a fixed input |
| 来源 | [原书式 (2.21)](BookMap.md#step-7) 的项目引理，印刷第 16 页 |
| 数学假设 | 给定 `PointProblem` 和输入 $u$，松弛仅有下界 $\delta\ge R(u)$。 |
| 数学结论 | 存在可行松弛当且仅当 $u$ 属于硬约束输入集。 |
| Lean 声明 | [`SafeAutonomyCBF.PointProblem.exists_slack_iff`](../ILeanSafeAutonomyCBF/Optimization/QuadraticProgram.lean#L80) |
| 适用限制 | 未限制松弛上界，未处理跨时刻耦合。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="opt-006"></a>

### OPT-006 · 逐点问题的非空判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Nonemptiness via the hard input set |
| 来源 | [原书式 (2.21)](BookMap.md#step-7) 的项目引理，印刷第 16 页 |
| 数学假设 | 单条可自由松弛的不等式。 |
| 数学结论 | 存在可行决策对当且仅当硬约束输入集非空。 |
| Lean 声明 | [`SafeAutonomyCBF.PointProblem.isFeasible_iff`](../ILeanSafeAutonomyCBF/Optimization/QuadraticProgram.lean#L84) |
| 适用限制 | 没有断言最小值能取到。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="opt-007"></a>

### OPT-007 · 固定输入时的最小代价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Minimum cost at fixed input |
| 来源 | [原书式 (2.21)](BookMap.md#step-7) 的项目引理，印刷第 16 页 |
| 数学假设 | $p\ge0$，$\delta\ge R(u)$。 |
| 数学结论 | 取 $\delta_*(u)=\max(0,R(u))$ 后的代价不大于给定松弛下的代价。 |
| Lean 声明 | [`SafeAutonomyCBF.PointProblem.reducedCost_le`](../ILeanSafeAutonomyCBF/Optimization/QuadraticProgram.lean#L92) |
| 适用限制 | 比较固定输入的松弛代价，未要求输入本身可行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="opt-008"></a>

### OPT-008 · 正权重下最优松弛的唯一性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Unique best slack at positive weight |
| 来源 | [原书式 (2.21)](BookMap.md#step-7) 的项目引理，印刷第 16 页 |
| 数学假设 | $p>0$，$\delta\ge R(u)$。 |
| 数学结论 | 原代价等于消去松弛后的代价，当且仅当 $\delta=\max(0,R(u))$。 |
| Lean 声明 | [`SafeAutonomyCBF.PointProblem.cost_eq_reducedCost_iff`](../ILeanSafeAutonomyCBF/Optimization/QuadraticProgram.lean#L101) |
| 适用限制 | $p=0$ 时所有满足下界的松弛给出相同代价。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="opt-009"></a>

### OPT-009 · 消去松弛后的全局最优性判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Global optimality via the reduced objective |
| 来源 | [原书式 (2.21)](BookMap.md#step-7) 的项目引理，印刷第 16 页 |
| 数学假设 | $p\ge0$，将候选决策的松弛选为 `bestSlack`。 |
| 数学结论 | 候选决策全局最优当且仅当 $u$ 满足硬约束且在硬约束集上最小化 `reducedCost`。 |
| Lean 声明 | [`SafeAutonomyCBF.PointProblem.isOptimal_bestSlack_iff`](../ILeanSafeAutonomyCBF/Optimization/QuadraticProgram.lean#L115) |
| 适用限制 | 零权重时还可能有其他最优松弛。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="opt-010"></a>

### OPT-010 · 最优决策的松弛公式

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Slack formula at any optimum |
| 来源 | [原书式 (2.21)](BookMap.md#step-7) 的项目引理，印刷第 16 页 |
| 数学假设 | 决策对全局最优且 $p>0$。 |
| 数学结论 | 该对的第二个分量必为 $\max(0,R(u))$。 |
| Lean 声明 | [`SafeAutonomyCBF.PointProblem.IsOptimal.slack`](../ILeanSafeAutonomyCBF/Optimization/QuadraticProgram.lean#L126) |
| 适用限制 | 没有断言最优输入唯一。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="opt-011"></a>

### OPT-011 · 紧硬约束集上的最优解存在性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Attainment on a compact hard input set |
| 来源 | [原书式 (2.21)](BookMap.md#step-7) 的项目引理，印刷第 16 页 |
| 数学假设 | 问题可行，硬约束输入集紧，控制代价和残差在该集上连续，$p\ge0$。 |
| 数学结论 | 完整决策对存在全局最优解。 |
| Lean 声明 | [`SafeAutonomyCBF.PointProblem.hasOptimum_of_compact`](../ILeanSafeAutonomyCBF/Optimization/QuadraticProgram.lean#L132) |
| 适用限制 | 使用消元后的紧集。原决策域向正松弛方向无界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="opt-012"></a>

### OPT-012 · 严格凸性给出最优解唯一性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Uniqueness under strict convexity |
| 来源 | [原书式 (2.21)](BookMap.md#step-7) 的项目引理，印刷第 16 页 |
| 数学假设 | 已有最优解，且代价在完整可行集上满足 `StrictConvexOn`，其中包含可行集凸性。 |
| 数学结论 | 全局最优决策对唯一。 |
| Lean 声明 | [`SafeAutonomyCBF.PointProblem.HasOptimum.unique_of_strictConvexOn`](../ILeanSafeAutonomyCBF/Optimization/QuadraticProgram.lean#L141) |
| 适用限制 | 不从严格凸性推断存在性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="opt-013"></a>

### OPT-013 · 加入平方松弛罚项保持二次结构

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Quadraticity after adding a squared slack penalty |
| 来源 | [原书式 (2.21)](BookMap.md#step-7) 的项目引理，印刷第 16 页 |
| 数学假设 | 控制代价可写成连续双线性型的对角值、线性项与常数之和。 |
| 数学结论 | 加上 $p\delta^2$ 后的联合目标仍满足 `IsQuadraticObjective`。 |
| Lean 声明 | [`SafeAutonomyCBF.PointProblem.quadratic_cost`](../ILeanSafeAutonomyCBF/Optimization/QuadraticProgram.lean#L158) |
| 适用限制 | 二次表示本身没有给出正定性或凸性。 |
| 验证状态 | ✅ Lean 4 已验证 |

## CBF 与 CLF 的逐点优化

以下结果固定状态 $x$，详见[假设、正例与反例](Assumptions.md#pointwise)。`IsQuadraticProgram` 要求有限维决策、二次目标和有限个仿射约束。

<a id="qp-001"></a>

### QP-001 · 式 (2.21) 的同一输入判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Shared input criterion for Equation (2.21) |
| 来源 | [原书式 (2.21)](BookMap.md#step-7) 的项目推论，印刷第 16 页 |
| 数学假设 | 固定状态 $x$ 和决策对 $(u,\delta)$。 |
| 数学结论 | 该对可行当且仅当同一 $u$ 满足输入盒、硬 CBF 行和带 $\delta$ 的 CLF 行。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.pointwise_feasible_iff`](../ILeanSafeAutonomyCBF/Synthesis/CBFQP.lean#L34) |
| 适用限制 | 只检查给定状态，不保证后续可行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="qp-002"></a>

### QP-002 · CBF 硬约束决定逐点可行性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Pointwise feasibility via safe inputs |
| 来源 | [原书式 (2.21)](BookMap.md#step-7) 的项目推论，印刷第 16 页 |
| 数学假设 | 固定状态，CLF 松弛为无上界的实变量。 |
| 数学结论 | 式 (2.21) 可行当且仅当 `safeInputs` 非空。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.pointwise_isFeasible_iff`](../ILeanSafeAutonomyCBF/Synthesis/CBFQP.lean#L42) |
| 适用限制 | 改变松弛范围或引入额外耦合后需重证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="qp-003"></a>

### QP-003 · 从全程轨迹提取逐点可行决策

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A pointwise decision from an OCP-CBF path |
| 来源 | [原书式 (2.21)](BookMap.md#step-7) 的项目推论，印刷第 16 页 |
| 数学假设 | 式 (2.20) 有给定可行三元组，$t\in[0,T]$。 |
| 数学结论 | 在实际状态 $x(t)$ 处，$(u(t),\delta(t))$ 满足式 (2.21) 的约束。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.Feasible.pointwise_feasible`](../ILeanSafeAutonomyCBF/Synthesis/CBFQP.lean#L48) |
| 适用限制 | 未推断逐点最优，反向还需轨迹满足动力学。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="qp-004"></a>

### QP-004 · 逐点决策与公共输入集的等价性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Pointwise decision and joint input membership |
| 来源 | [原书式 (2.21)](BookMap.md#step-7) 的项目推论，印刷第 16 页 |
| 数学假设 | 固定状态、输入和该决策自己的松弛量。 |
| 数学结论 | 决策对可行当且仅当 $u$ 属于相应的 `barrierInputs`。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.pointwise_mem_iff`](../ILeanSafeAutonomyCBF/Synthesis/CBFQP.lean#L54) |
| 适用限制 | 固定松弛后才能直接使用这个输入集合。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="qp-005"></a>

### QP-005 · 完整决策对的仿射行表示

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Affine rows in the joint decision |
| 来源 | [原书式 (2.21)](BookMap.md#step-7) 的项目推论，印刷第 16 页 |
| 数学假设 | 固定状态，用 `Option ι × Bool` 索引每个输入坐标的两条界及两条控制约束。 |
| 数学结论 | 可行集等于所有仿射行的交集。CLF 行中松弛系数为 $-1$。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.pointwise_feasibleSet_eq`](../ILeanSafeAutonomyCBF/Synthesis/CBFQP.lean#L74) |
| 适用限制 | 当坐标指标无限时可能需要无穷多行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="qp-006"></a>

### QP-006 · 式 (2.21) 可行域的凸性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Convexity of the decision set |
| 来源 | [原书式 (2.21)](BookMap.md#step-7) 的项目推论，印刷第 16 页 |
| 数学假设 | 输入盒和两条控制约束在同一固定状态求值。 |
| 数学结论 | 所有可行决策对组成凸集。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.pointwise_convex`](../ILeanSafeAutonomyCBF/Synthesis/CBFQP.lean#L99) |
| 适用限制 | 可行集可为空，目标函数可能非凸。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="qp-007"></a>

### QP-007 · 有限维二次规划判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Finite quadratic program representation |
| 来源 | [原书式 (2.21)](BookMap.md#step-7) 的项目推论，印刷第 16 页 |
| 数学假设 | 输入空间有限维、坐标指标有限，$u\mapsto\mathcal C(\lVert u\rVert)$ 为二次目标。 |
| 数学结论 | 式 (2.21) 具有二次目标和一组有限的完整仿射约束。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.pointwise_isQP`](../ILeanSafeAutonomyCBF/Synthesis/CBFQP.lean#L104) |
| 适用限制 | 一般严格递增函数并不具备二次表示。凸性另证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="qp-008"></a>

### QP-008 · 紧输入盒下由 CBF 证书得到可行点

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Feasible decision from a CBF on a compact box |
| 来源 | [原书式 (2.21)](BookMap.md#step-7) 的项目推论，印刷第 16 页 |
| 数学假设 | 输入盒紧，给定 $b,\alpha$ 满足定义 2.3，$x$ 属于安全集。 |
| 数学结论 | 式 (2.21) 在 $x$ 处可行。连续的 CBF 左端在盒中取得最大值。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.pointwise_isFeasible_of_cbf`](../ILeanSafeAutonomyCBF/Synthesis/CBFQP.lean#L112) |
| 适用限制 | 只提供逐点存在性，不提供正则反馈或全程解。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="qp-009"></a>

### QP-009 · 式 (2.21) 的最优解存在性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Existence of a pointwise CBF optimizer |
| 来源 | [原书式 (2.21)](BookMap.md#step-7) 的项目推论，印刷第 16 页 |
| 数学假设 | 输入盒紧，当前状态问题可行，$u\mapsto\mathcal C(\lVert u\rVert)$ 连续。 |
| 数学结论 | 存在使式 (2.21) 的代价最小的决策对。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.pointwise_hasOptimum`](../ILeanSafeAutonomyCBF/Synthesis/CBFQP.lean#L129) |
| 适用限制 | 严格递增不能替代连续性，见[跳跃代价反例](Assumptions.md#pointwise)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="qp-010"></a>

### QP-010 · 平方控制代价下的唯一最优决策

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Unique optimizer for squared input effort |
| 来源 | [原书式 (2.21)](BookMap.md#step-7) 的项目推论，印刷第 16 页 |
| 数学假设 | 实内积输入空间，输入盒紧，当前状态问题可行，控制代价为 $\lVert u\rVert^2$，$p_t>0$。 |
| 数学结论 | 式 (2.21) 存在唯一的全局最优决策对。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.pointwise_hasUniqueOptimum`](../ILeanSafeAutonomyCBF/Synthesis/CBFQP.lean#L143) |
| 适用限制 | 这里固定状态。未证明最优反馈关于状态连续或 Lipschitz。 |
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

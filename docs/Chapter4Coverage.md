# 第 4 章逐项核查 · 可行性保证

[项目首页](../README.md) · [路线 9](BookMap.md#step-9) · [定理索引](TheoremIndex.md) · [假设与反例](Assumptions.md#penalty-58) · [调用方法](LibraryUsage.md#penalty)

<a id="penalty"></a>

## 第 4.1 节 · 罚函数方法

依据 Xiao、Cassandras、Belta 的 *Safe Autonomy with Control Barrier Functions*，印刷第 31–34 页，PDF 第 47–50 页。工作基线为 [v0.3.0](Release.md#v0-3-0)，以下新增声明仅在开发版本中可用。编号按原书，权重 $p_i$ 在 Lean 中记作 `p (i - 1)`。新增编号历史采用 `v0.4.0-dev`，项目版本和正式标签保持不变。

**判定**　两条原书命题的非负权存在版本均已证明。全零向量是合法见证。对相同的原始增益，改成要求一组严格正权覆盖全部相应高阶初值，会分别遇到[反例 59](Assumptions.md#penalty-59)和[反例 58](Assumptions.md#penalty-58)。两条反例都使用正相对阶且递推值与自主展开值相等的系统。

| 原书对象 | 页码（印刷 / PDF） | 核查结果与证据 |
| --- | --- | --- |
| 式 (4.1) | 31 / 47 | [加权递推](../ILeanSafeAutonomyCBF/Feasibility/Penalty.lean#L23)复用第 3 章的层函数与交集。零权的代数意义和 K 类条件分开核查。 |
| $U_{\min}, U_{\max}, F_{\min}$ | 31 / 47 | [实数上下界](#extrema)保留两个状态变量，证明跨状态比较的充要条件。 |
| 定理 4.1 | 31–32 / 47–48 | [非负权存在](#zero)和所有合法输入的加强结论。另有严格比较仍不足的[检验](../Tests/Counterexamples/Penalty.lean#L214)。 |
| 推论 4.1 | 32 / 48 | [显式零输入](#corollary)直接证明，无须满足定理 4.1 的上下界比较。 |
| 例 4.1 | 32 / 48 | [ACC 二阶相对阶、零输入及二阶漂移](../Tests/ACCPenalty.lean#L26)与[推论调用](../Tests/ACCPenalty.lean#L35)。 |
| 例 4.2、图 4.1 | 33–34 / 49–50 | [初值门槛和完整初始输入区间](#acc)。图中的三组权重均在已验证范围内。未复现随时间的优化曲线或全程制动极值。 |

### 量词和证明范围

固定状态域 $X$、输入集 $U$、正相对阶 $m$、自主输出 $b$ 及原始增益族。令 $C(p)$ 为用同一罚权序列构造的前 $m$ 层非负交集，$H_p$ 为实际递推末行，$A_p$ 为原书式 (3.8) 的自主展开值。两个存在性结论均采用

$$
\forall\varepsilon>0,\quad
\exists p\in[0,\varepsilon)^m,\quad
\forall x\in X\cap C(p),\quad
\exists u\in U,\qquad H_p(x,u)\ge0\ \land\ A_p(x,u)\ge0.
$$

[`PenaltyCompatibleOn`](../ILeanSafeAutonomyCBF/Feasibility/Zero.lean#L28)还显式量化每个时刻。输出自主，时间变量仅用于接入第 3 章接口。先选权，后对状态量化，输入可以依赖状态。Lean 用无限序列表达权重，只约束用到的前 $m$ 项。全零见证对 $X$ 中每一点均成立，不依赖空交集。

保持给定 $x_0\in C(p)$ 是额外要求。单行可行也不推出多条硬约束共享输入、最优解存在、可行反馈正则、沿解安全或后续采样时刻仍然可行。

### 式 (4.1) 与增益

$\psi_0=b$，$\psi_i=L_f\psi_{i-1}+p_i\alpha_i(\psi_{i-1})$ 表示下层自主递推，末行另加控制项。见 [PEN-002](TheoremIndex.md#pen-002)。若原增益在含两个不同点的域上满足本库的 K 类条件，正权是保留该性质的充要条件 [PEN-001](TheoremIndex.md#pen-001)。任何实际参与递推的权重为零，都会排除该组增益的 `HasHOCBFChain` 证书 [PEN-003](TheoremIndex.md#pen-003)。

全零时，逐层归纳得到 $\psi_i=L_f^i b$。分别计算实际递推值与式 (3.8) 的每个修正项，两者都等于 $L_f^m b+L_gL_f^{m-1}b\,u$。见 [PEN-004](TheoremIndex.md#pen-004)、[PEN-005](TheoremIndex.md#pen-005)、[PEN-006](TheoremIndex.md#pen-006)。该消去不依赖原增益的额外光滑性。

<a id="extrema"></a>

### 全局上下界

[值域定义](../ILeanSafeAutonomyCBF/Feasibility/Extrema.lean#L25)中 $A(x,u)=-L_gL_f^{m-1}b(x)u$，$F(x)=L_f^m b(x)$。$U_{\min}$、$U_{\max}$ 分别是 $A(X,U)$ 的下确界与上确界，$F_{\min}$ 是 $F(X)$ 的下确界。闭集可以无界，故用实数上下确界比较时显式提供非空性和所需一侧的有界性。无需假设上下确界取到。

- [PEN-007](TheoremIndex.md#pen-007) 给出双侧输入界。定理的可行性证明只使用上侧。
- [PEN-008](TheoremIndex.md#pen-008) 证明 $U_{\max}\le F_{\min}$ 等价于对任意 $x,y\in X$ 和 $u\in U$ 都有 $A(x,u)\le F(y)$。取 $y=x$ 即得原证明需要的估计。

<a id="zero"></a>

### 定理 4.1

给出相对阶证书、非空输入集、负控制项上有界、漂移项下有界及全局比较。由 [PEN-009](TheoremIndex.md#pen-009) 的输入判据，任取合法输入都同时满足两行 [PEN-010](TheoremIndex.md#pen-010)。固定一个合法输入和全零权就得到 [PEN-012](TheoremIndex.md#pen-012)。[双积分器调用](../Tests/Counterexamples/Penalty.lean#L82)包括单点盒和非退化盒。

<a id="corollary"></a>

### 推论 4.1

给定 $0\in U$ 及域内 $F(x)\ge0$，直接取 $u=0$。线性控制项为零，故 [PEN-011](TheoremIndex.md#pen-011) 逐点成立，配合相对阶证书得到 [PEN-013](TheoremIndex.md#pen-013)。例如 $U=[-1,0]$ 的双积分器满足推论而不满足定理的比较条件，见[直接调用](../Tests/Counterexamples/Penalty.lean#L96)。

<a id="row"></a>

### 项目补充 · 单行可行性的精确判据

对上界形式 $a(u)\le d$，最大裕度为 $\max_{u\in U}(d-a(u))$。在非空紧输入域上，[CON-019](TheoremIndex.md#con-019) 和 [CON-020](TheoremIndex.md#con-020) 证明阈值可达与可行性判据。有限维盒中，每个非负系数取下端点，负系数取上端点。由 [CON-021](TheoremIndex.md#con-021)、[CON-022](TheoremIndex.md#con-022)、[CON-023](TheoremIndex.md#con-023) 得到显式顶点公式，端点倒置时另判为空。

[HQP-023](TheoremIndex.md#hqp-023)、[HQP-024](TheoremIndex.md#hqp-024)、[HQP-025](TheoremIndex.md#hqp-025) 将判据接入实际递推行。单行最大裕度取最有利的合法输入。原定理的 $U_{\max}$ 取最不利的负控制项，两个量的优化方向不同。[边界接触](../Tests/BoxMargin.lean#L17)调用 `le_margin_iff` 和 `feasible_iff_margin_nonneg`，[混合符号顶点](../Tests/BoxMargin.lean#L43)使用 `margin_euclidean`，[总入口测试](../Tests/Penalty.lean#L36)调用 `hocbfInputs_euclidean_iff`。

<a id="positive"></a>

### 项目补充 · 一般阶数的严格正权

1. 固定紧时空域 $D$。假定各初值层及每个固定合法输入下的递推末行关于权重与时空点在零权处联合连续。零权交集内的每个点都要有严格可行输入。交集外则有严格负的层，可在邻域内保持为负。紧性把这两类局部结论合成同一个零权邻域，允许各项罚权独立变化，见 [PEN-014](TheoremIndex.md#pen-014)。
2. 指定初始点的各初值层若在零权处连续且严格为正，可保持该点的成员关系 [PEN-015](TheoremIndex.md#pen-015)。两者合用可在任意正上限内选一个共同的严格正权 [PEN-016](TheoremIndex.md#pen-016)。[调用测试](../Tests/Positive.lean#L64)覆盖独立变化和共同正权。
3. 非紧域上也可以用统一下界 $\delta$ 和同一见证输入的单侧损失界 $C\varepsilon$。若 $C>0$ 且估计在 $(0,\eta]$ 有效，则 $0<\varepsilon\le\min(\eta,\delta/C)$ 足够，见 [PEN-017](TheoremIndex.md#pen-017) 和[非紧域测试](../Tests/Positive.lean#L85)。

这些是递推行的充分条件。使用原书展开值时还须证明[两种表达式一致](../ILeanSafeAutonomyCBF/HOCBF/Expansion.lean)。连续性本身不能提供 Lie 导数的可微性、相对阶或第 3 章的证书。紧性和严格裕度也不是普遍必要条件。

<a id="second"></a>

### 项目补充 · 二阶线性增益

两级原始增益取恒等函数。由 [PEN-018](TheoremIndex.md#pen-018) 和 [PEN-019](TheoremIndex.md#pen-019)，在二阶相对阶域上有

$$
\psi_1=L_f b+p_1 b,\qquad
H_p=A_p=H_0+(p_1+p_2)\psi_1-p_1^2 b.
$$

若 $b\le B$，零权行对每点有裕度至少 $\delta$ 的输入，且 $p_1,p_2\ge0$，则 $p_1^2B\le\delta$ 足以保证交集上同时满足两种末行 [PEN-020](TheoremIndex.md#pen-020)。在[双积分器的条带域](../Tests/Counterexamples/Penalty.lean#L232)上取 $B=R$、$\delta=u_{\max}$，并要求 $R\ge0$ 和输入区间非空时，这也是必要条件。

<a id="acc"></a>

### ACC 初值与图 4.1 的复现边界

原书初始车速为 20，前车速度为 13.89，初始间距减安全距离为 90。二次增益下 $\psi_1=-6.11+8100p_1$，[保留该初值当且仅当 $p_1\ge611/810000$](../Tests/ACCPenalty.lean#L43)。[零权时零输入可行，初值却被排除](../Tests/ACCPenalty.lean#L52)。两权同取 $p\ge0.02$ 时，[初始时刻两种约束都允许整个区间](../Tests/ACCPenalty.lean#L75) $[-3.924,3.924]$，包括图中的 $0.02,0.1,1$。这里核查固定状态的代数约束，不推断后续轨迹，也不把二次函数视为整个非负半轴上的全局 Lipschitz 增益。

### 维护

每次更新须同时核对原书页码、量词、索引及源码链接。严格正权、原初值保持与整段可行性分别记录。独立下游在[原始单积分器](../integration/Downstream/IntegralDemo/Penalty.lean)上调用两条存在定理及裕度判据。

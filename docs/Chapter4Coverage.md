# 第 4 章逐项核查 · 可行性保证

[v0.4.0 发布验证](Release.md#v0-4-0) · [最终复审报告](第4章_最终复审与版本发布条件核查_6f3184f.pdf) · [复审修订](Chapter4Remediation.md#final-review) · [持续检查](TheoremAdmission.md#evidence-checks) · [P3 联合验收](Chapter4Remediation.md#p3-final) · [项目首页](../README.md) · [路线 9](BookMap.md#step-9) · [定理索引](TheoremIndex.md) · [假设与反例](Assumptions.md#penalty-58) · [调用方法](LibraryUsage.md#penalty)

[第 4.1 节 · 罚函数方法](#penalty) · [第 4.2 节引言与第 4.2.1 节](#first-order) · [后继求解与终点](#finite-horizon) · [定理 4.2](#barrier) · [定理 4.3](#candidate) · [反例 60–63](Assumptions.md#units-60) · [经典候选与反例 69](#classical-candidate) · [整段解与反例 70](#realized-input) · [候选的定义域与反例 72](#candidate-domain) · [变号下界与反例 73](#lower-bound) · [实际保持段与反例 74](#certified-hold)

[第 4.2.2 节一般理论](#high-order) · [反例 64](#high-degree) · [定理 4.4–4.5 与反例 65](#high-control) · [终点可行性与反例 75](#hold-endpoint) · [式 (4.27)](#high-ocp) · [直接残差与反例 76](#direct-residual) · [注 4.1](#high-family)

[例 4.4 与式 (4.28)–(4.35)](#acc-example44) · [保守辅助障碍与共同控制](#acc-comparison) · [反例 66 与正例](#acc-evidence) · [受限证书与反例 77、78](#acc-certificate)

[第 4.3 节](#acc-case) · [矩阵与反例 67](#acc-matrix) · [积分代价与反例 81](#acc-cost) · [逐点最优性](#acc-optimum) · [式 (4.37)](#acc-target) · [采样误差与反例 79](#optimal-target) · [式 (4.38)](#acc-stop) · [真实保持与反例 80](#stopping-hold) · [采样与反例 68](#acc-holds) · [最优多步执行与反例 71](#optimal-holds) · [图表](#acc-figures) · [图 4.8 的输入单位](#acc-units)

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

<a id="first-order"></a>

## 第 4.2 节引言与第 4.2.1 节 · 一阶约束的可行性

原书印刷第 34–44 页，PDF 第 50–60 页。截至式 (4.21)，以下结果以 `v0.3.0` 为稳定基线、`cbd70aa` 为开发基线。原书在讨论连续时间问题和离散求解时都使用 OCP-CBF 一词，下文把式 (2.20) 的整段轨迹、式 (2.21) 的逐点决策和执行后的下一次决策分开。对应[调用方法](LibraryUsage.md#first-order)与[架构说明](Architecture.md#first-order)。

| 本轮核查项 | 印刷页 / PDF 页 | 形式化结论与边界 |
| --- | --- | --- |
| 1 · 定义 4.1、图 4.2 | 34–35 / 50–51 | [后继可行与迭代](#successor)。用真实保持段检验下一步失效情形，未建模图中的具体障碍几何。 |
| 2 · 例 4.3、式 (4.2)–(4.6) | 35–36 / 51–52 | [含阻力的 ACC](#acc-force)。验证正速度动力学、代价被积函数与可行力区间。 |
| 3 · 式 (4.7)–(4.10)、定义 4.2 | 36–37 / 52–53 | [约束交集与投影条带](#slab)。区分共同输入、逐行输入和跨状态统一输入。 |
| 4 · 引理 4.1、图 4.3 | 37–38 / 53–54 | [单行等价](#slab)。证明覆盖混合符号、零系数与退化非空盒。 |
| 5 · 式 (4.11)–(4.13)、定理 4.2 | 39 / 55 | [可行性障碍与三个层次的结论](#barrier)。保留初始行可行性、解存在及反馈选择条件。 |
| 6 · 式 (4.14)、定义 4.3 | 40–41 / 56–57 | [候选残差](#candidate)。检查一般线性斜率和相对阶退化。 |
| 7 · 式 (4.15)–(4.16)、定理 4.3 | 41–42 / 57–58 | [直接约束与状态候选](#candidate)。验证共同输入、沿解保持及固定输入构造。 |
| 8 · 式 (4.17)、图 4.4 | 42–43 / 58–59 | [增广问题](#augmented)与[图 4.4 的末段求解条件](#figure-4-4)。验证离线条件与在线行约束的衔接，未实现通用数值求解器。 |
| 9 · 式 (4.18)–(4.21) | 43–44 / 59–60 | [对称化与变号](#sign)。保留投影包含关系，单独审查精确裕度可微性。 |
| 10 · 综合检验 | 同上 | [反例 60–63](Assumptions.md#units-60)、[同模型正例](../Tests/Candidate.lean#L69)、[独立下游](../integration/Downstream/IntegralDemo/Feasibility.lean#L53)与[本地验收](#first-order-checks)。 |

<a id="successor"></a>

### 定义 4.1 · 执行后仍有可行决策

令 $F(x)$ 表示当前基础问题可行，$x\to z$ 表示给定控制选择和保持规则允许的实际转移。[`IsFeasibilityConstraintOn`](../ILeanSafeAutonomyCBF/Feasibility/Recursive.lean#L23) 采用以下明确化的量词，时间也可以放进状态。

$$
\forall x\in X,\quad F(x)\land b_F(x)\ge0
\ \Longrightarrow\
(\exists z,\ x\to z)\land(\forall z,\ x\to z\Rightarrow F(z)).
$$

要求至少有一个允许的后继，排除“没有解所以所有后继都可行”的空真。若只执行一种策略，转移就只含该策略的后继。若允许多个最优控制，则须覆盖所有允许结果。水平非负足以推出可行、各步能实施且保持域和水平时，可用 [FEAS-001](TheoremIndex.md#feas-001)。多步归纳 [FEAS-002](TheoremIndex.md#feas-002) 还需证明下一次仍符合适用条件。欲验证增广问题，需把 $F$ 也改成增广可行性。

[FEAS-003](TheoremIndex.md#feas-003) 从存在一条合格保持段推出终点合格。指定实际输入、时长和轨迹时可用[更强的执行证书](#certified-hold)。[FEAS-020](TheoremIndex.md#feas-020) 将该条件接到 `D.pointwise`。这是一组充分条件，可由保持段裕度等方法来验证。单个采样值不够。

* **正例**　$\dot x=u,\ U=[-1,0],\ b=b_F=x$，从 $1$ 出发，每秒取 $u=-x_n/2$ 并保持。[逐段证书与归纳](../Tests/FeasibilityStep.lean#L96)给出 $x_n=2^{-n}$ 和逐步 QP 可行性。
* **采样对照**　同一系统在 $x=1$ 取 $V=x^2,\ \epsilon=3$，最小化 $u^2+\delta^2$。[两秒原例](../Tests/FeasibilityStep.lean#L155)证明终点处的点态 QP 不可行，也否定无时钟的后继条件。此时 $t=2=T$，时域内没有下一段。另设 [四秒时域](../Tests/FeasibilityHorizon.lean#L24)，即可在 $t=2<T$ 验证下一次必须求解的 QP 无解。

<a id="finite-horizon"></a>

### P3-01 · 有限时域内，何时还需要下一次求解

**原书与项目约定。** 原书定义 4.1（印刷第 34 页，PDF 第 50 页）将当前时刻限定在 $[0,T)$，并讨论下一时间区间的 QP 可行性。这里采用半开控制区间。若终点恰为采样时刻，仍可评价终点状态，但不额外安排一次终点 QP。若下一段只剩部分时长，只要长度为正，就需要在段首求解。这是项目对有限时域执行的明确约定。

给定严格递增时刻 $t_i$，定义 [`HasNextSolve`](../ILeanSafeAutonomyCBF/Feasibility/FiniteHorizon.lean#L25) 为 $0\le t_i$ 且 $t_{i+1}<T$。当 $t_i\ge0$ 时，等价于

$$
[t_{i+1},\min(t_{i+2},T))\ne\varnothing.
$$

对每个满足条件的 $i$，[`IsFeasibilityConstraintUntil`](../ILeanSafeAutonomyCBF/Feasibility/FiniteHorizon.lean#L42)在原定义中使用转移 $R_i$。每个 $x\in X$ 若当前可行且 $B(x)\ge0$，就必须有至少一个允许后继，且每个允许后继都可行。只筛选转移的起点索引。即使 $t_{i+1}$ 是最后一个决策时刻，也不能漏掉它的可行性检查。

| 公开结果 | 结论 |
| --- | --- |
| [FEAS-115](TheoremIndex.md#feas-115) | 后继求解条件等价于截短后的下一输入段非空。 |
| [FEAS-116](TheoremIndex.md#feas-116) | 若 $t_0\ge0$ 且 $T=t_n$，需检查的转移索引恰为 $i+1<n$。 |
| [FEAS-117](TheoremIndex.md#feas-117) | 把索引纳入状态 $(i,x)$，按 $(i,x)\to(i+1,z)$ 转移，即可复用原定义。 |
| [FEAS-118](TheoremIndex.md#feas-118) | 每步转移相同时，只要存在一次应检查的转移，有限时域条件就等价于原后继条件。 |
| [FEAS-119](TheoremIndex.md#feas-119) | 在给定执行上保持域和非负水平，可递推出每个 $t_n<T$ 的可行性。 |

**同一条首段轨迹。** 两个问题均取 $\dot x=u$、$u\in[-1,0]$、$x(0)=1$、$b(x)=B(x)=x$，采样周期为 2 秒。只调整总时域，[每个状态的点态 QP 完全相同](../Tests/FeasibilityHorizon.lean#L36)。在 $x=1$，跟踪松弛须满足 $\delta\ge2u+3\ge1$。由 $u^2+\delta^2\ge u^2+(2u+3)^2$，右侧在 $[-1,0]$ 上严格递增，故[唯一最优决策](../Tests/FeasibilityHorizon.lean#L38)为 $(-1,1)$。起点满足式 (4.13) 等号。

[端点关系与实际解等价](../Tests/FeasibilityHorizon.lean#L45)。任意实现该决策的首段解都满足 $x(t)=1-t$，$0\le t\le2$。需要分别检验以下三个事实。

| 问题 | 首段上的精确结论 |
| --- | --- |
| 旧输入是否满足辅助行 | 行值为 $u+x(t)=-t$，仅在 $t=0$ 取等，之后为负。 |
| 允许重新选输入，QP 能否求解 | 新输入须满足 $u'\ge t-1$ 和 $-1\le u'\le0$。可行当且仅当 $t\le1$，包括 $t=1$。两项结论见[沿解检验](../Tests/FeasibilityHorizon.lean#L73)。 |
| 何时必须重算 | 由时钟决定。控制保持至 $t=2$ 时 $x=-1$，需要 $u'\ge1$，所有合法输入均失败。 |

| 总时域 | 实际需要决策的时刻 | 第一段之后的结论 |
| --- | --- | --- |
| $T=2$ | $0$ | [终点检查](../Tests/FeasibilityHorizon.lean#L91)为不可行。没有时域内后继，有限时域条件因无待检验的转移而成立。原无时钟条件仍被否定。 |
| $T=4$ | $0,2$ | [第二段非空](../Tests/FeasibilityHorizon.lean#L104)，区间为 $[2,4)$。首段允许后继存在且唯一，下一次 QP 无解，[有限时域条件不成立](../Tests/FeasibilityHorizon.lean#L134)。 |

[无法延续](../Tests/FeasibilityHorizon.lean#L115)的证明只需下一段的左端点。任意与首段在 $t=2$ 相接的状态函数都必须从 $-1$ 出发，故即使尚未要求第二段满足动力学，也不存在全段逐点可行的决策函数。第二段在时间上非空，并没有可行的第二段执行。

[精确分界](../Tests/FeasibilityHorizon.lean#L150)进一步给出，对于这套固定时钟、状态域及采样规则，有限时域后继条件成立当且仅当 $T\le2$。这个分界仅描述是否需要验证失败的后继。安全性另需检验。$t>1$ 时首段上的状态已违反 $b\ge0$。因此本例也不能用来否定要求整段执行辅助行的定理。

**适用范围。** 一般时钟仅要求严格递增。有限的 $T$ 本身不能保证采样次数有限或覆盖整个时域。调用者还需把 $R_i$ 与实际时长及轨迹对应。若有终端要求，应独立验证。参阅[使用示例](LibraryUsage.md#finite-horizon)、[独立下游](../integration/Downstream/IntegralDemo/FiniteHorizon.lean#L79)及[整改记录](Chapter4Remediation.md#p3-01)。

<a id="certified-hold"></a>

### P2-03 · 从端点关系到实际保持段

**问题和接口。** 原书第 34 页在 $[a,d)$ 施加求解得到的同一个常输入，并在 $d$ 检查新状态。[初审报告第 18 页](第4章_可行性保证理论库只读审查报告_5d70dc5.pdf)指出，[原端点关系](../ILeanSafeAutonomyCBF/Feasibility/Recursive.lean#L60)允许用任意合格的连接证明后继状态的性质。若还要判断执行中的每一个时刻，需要指定保持过程。

给定常输入 $u$ 和轨迹 $y$，[`IsCertifiedHoldOn`](../ILeanSafeAutonomyCBF/Feasibility/CertifiedHold.lean#L25) 把 $a,d,u,y$ 作为参数。记这一谓词为 $C(a,d,u,y)$。其前提逐项为

$$
\begin{aligned}
&a<d,\qquad u\in U,\\
&\dot y(t)=f(y(t))+g(y(t))u,\qquad y(t)\in X,\qquad t\in[a,d],\\
&L_fB(y(t))+L_gB(y(t))u+\alpha_f(B(y(t)))\ge0,\qquad t\in[a,d].
\end{aligned}
$$

右端点使用本段常输入对应的左导数。下一段从相同的状态开始，命令可以变化。检查该段辅助行时不用下一段的命令替换 $u$。这里 $B$ 可以是可行性辅助水平。若希望用它证明原输出安全，仍要验证二者之间的关系。

**两个方向。** 旧端点证书恰好保留以下存在命题

$$
\operatorname{HasCertifiedHold}(p,q)
\iff \exists T,u,w,\quad C(0,T,u,w)\land w(0)=p\land w(T)=q.
$$

从 $C(a,d,u,y)$ 出发，取 $T=d-a$ 和 $w(s)=y(a+s)$ 即可。反向使用时，假定 $y$ 已经是 $[a,d]$ 上常输入 $u$ 的实际解，可以证明更精确的等价关系

$$
C(a,d,u,y)
\iff \exists w,\quad C(0,d-a,u,w)\land w(0)=y(a).
$$

右侧固定实际输入和时长。两条轨迹在相同的局部时钟下服从同一常输入系统，初态相同。漂移和增益的局部 Lipschitz 性是 `ControlAffineSystem` 的已有条件。两条连续轨迹在闭区间上的像集之并紧，常输入向量场在该紧集上有统一 Lipschitz 界。解唯一性给出 $w(s)=y(a+s)$，所以连终点相等也无需额外假设。证明只比较已经存在的解，未要求全局 Lipschitz 界或前向完备性。

| 公开结果 | 验证内容 |
| --- | --- |
| [DYN-023](TheoremIndex.md#dyn-023) | 时间平移保留常输入方程和闭段端点处的单侧导数。 |
| [DYN-024](TheoremIndex.md#dyn-024) | 同初值、同常输入的两条解在给定闭区间上一致。 |
| [FEAS-091](TheoremIndex.md#feas-091) | 若 $B$ 连续可微、$\alpha_f$ 在负半轴非正且 $B(y(a))\ge0$，则在已核验的域内，实际轨迹全程满足 $B\ge0$。 |
| [FEAS-092](TheoremIndex.md#feas-092) | 在 $t=d$ 取得终点留域与水平非负，供下一次归纳使用。 |
| [FEAS-093](TheoremIndex.md#feas-093) | 向同区间、同初态、同输入的另一条解转移完整证书。 |
| [FEAS-094](TheoremIndex.md#feas-094) | 证书从绝对时钟移至局部时钟，保持时长与命令不变。 |
| [FEAS-095](TheoremIndex.md#feas-095) | 忘掉执行数据，得到旧的端点证书，兼容一阶和高阶接口。 |
| [FEAS-096](TheoremIndex.md#feas-096) | 精确刻画旧证书中时长、输入和连接轨迹的存在量词。 |
| [FEAS-097](TheoremIndex.md#feas-097) | 匹配输入、时长、初态后，局部合格轨迹的存在等价于实际解合格。 |
| [SD-030](TheoremIndex.md#sd-030) | 在 `IsHeldExecution` 的指定分段上核验留域与辅助行，得到拼接状态的闭段证书。 |
| [SD-031](TheoremIndex.md#sd-031) | 在左闭右开区间读取实际保持信号的合法性和辅助行非负。 |
| [SD-032](TheoremIndex.md#sd-032) | 每个合格采样状态有匹配的局部见证，加上初态与增益条件，即可沿实际拼接解归纳到时钟覆盖的全时域。 |

**具体调用。** [一阶测试](../Tests/CertifiedHoldQP.lean#L28)从 $0\le x\le1$ 出发，一秒内取 $u=-x/2$。证明全程 $0\le y(t)\le1$ 后，用 `.forget` 接入 [FEAS-020](TheoremIndex.md#feas-020)。[高阶测试](../Tests/CertifiedHoldQP.lean#L72)沿用反例 65 的系统，选取 $u=-1$ 的非平衡轨迹，取其非负时间像集为工作域。在任意 $[a,a+1]$、$a\ge0$ 上构造证书，核验附加行相容性后接入 [FEAS-051](TheoremIndex.md#feas-051)，归纳得到[每个自然数采样点的 QP 可行性](../Tests/CertifiedHoldQP.lean#L95)。

**结论边界。** [反例 74](Assumptions.md#rotation-hold-74)分别检验改变输入、改变时长、重复采样三种情况。[下游调用](LibraryUsage.md#certified-hold)核对切换点的旧行与新行。证书本身不选择最优输入，不独立证明轨迹留域，也不保证时钟覆盖所有未来时刻。P2-03 保留原有后继定理，未更改其假设。见[验收清单](Chapter4Remediation.md#p2-03)。

<a id="acc-force"></a>

### 例 4.3 · 力与加速度

[模型](../Examples/ACCResistance.lean#L29)的输入 $u$ 为力。$v>0$ 时，$\dot v=(u-F_r(v))/M,\ \dot z=v_p-v$。Lean 核对了[实际加速度及其平方](../Examples/ACCResistance.lean#L116)和[车距输出的相对阶](../Examples/ACCResistance.lean#L152)。含符号函数的阻力在零速处会跳变，[正速度光滑延拓](../Examples/ACCResistance.lean#L98)只在声明的域内与原动力学相符。

令 $b=z-l_0$。给定状态先验 $b\ge0$ 和 $\psi_1=v_p-v+p_1 b\ge0$ 由[交集判据](../Examples/ACCResistance.lean#L172)另行检查。式 (4.5) 的[递推行和展开行](../Examples/ACCResistance.lean#L183)均为 $R-u/M$，其中

$$
R=F_r(v)/M+(p_1+p_2)(v_p-v)+p_1p_2 b.
$$

对 $M>0$ 和有序力界，合法输入为 $[-c_dMg,\min(c_aMg,MR)]$，[非空当且仅当](../Examples/ACCResistance.lean#L213) $R\ge-c_dg$。若与力下界比较，须先把 $R$ 乘以 $M$。[反例 60](Assumptions.md#units-60)验证错误比较会误报或漏报，另有[等号和整个区间可行的测试](../Tests/ACCResistance.lean#L61)。未据此断言整个优化时域内始终可以制动。

<a id="slab"></a>

### 定义 4.2 与引理 4.1 · 一条仿射约束的几何

[`IsConflictFreeOn`](../ILeanSafeAutonomyCBF/Constraints/ConflictFree.lean#L27) 与 [CON-024](TheoremIndex.md#con-024) 要求每个状态都能选到一个同时满足各行的输入。取 $D(x)=\mathbb R^q$ 得到原书交集，取 $D(x)=U$ 则同时满足物理界。[输入可以随状态变化](../Tests/ConflictFree.lean#L19)。

写 $H_b=L_fb+L_gb\,u+\alpha(b)$。式 (4.7)–(4.8) 的 $K$ 是 [`cbfRow`](../ILeanSafeAutonomyCBF/Constraints/BarrierRows.lean) 的输入半空间，`safeInputs` 是 $U\cap K$。令 $a=-L_gb$，$d=L_fb+\alpha(b)$，在非空盒 $U=[l,h]$ 上取使 $au$ 最小、最大的顶点 $u^-,u^+$。式 (4.10) 的条带为 $au^-\le au\le au^+$。分量非负时分别取 $l,h$，见 [CON-025](TheoremIndex.md#con-025)、[CON-026](TheoremIndex.md#con-026)。一般符号逐分量选端点。

原盒包含于条带 [CON-027](TheoremIndex.md#con-027)。反向若条带中存在 $au\le d$ 的点，原盒内的 $u^-$ 满足 $au^-\le au\le d$。因此[一般仿射行 CON-028](TheoremIndex.md#con-028)及[实际安全行 FEAS-004](TheoremIndex.md#feas-004)的可行性均为双向等价。图 4.3 的几何只需极值比较。[二维检验](../Tests/ConflictFree.lean#L38)中 $(-1,1)$ 在条带内却不在单位方盒内。额外硬行可能排除替代顶点，须重新检验公共交集。

<a id="barrier"></a>

### 定理 4.2 · 从单行可行性到整段轨迹

若 $L_gb$ 各分量非正，输入下界向量 $\bar u=u_{\min}$ 在整个域最大化 $L_gb\,u$，见 [FEAS-005](TheoremIndex.md#feas-005)。[固定极值输入](../ILeanSafeAutonomyCBF/Feasibility/Barrier.lean#L29)也适用于其他能提供此证据的输入集。令 $b_F(x)=H_b(x,\bar u)$，则式 (4.11)–(4.12) 的 $b_F(x)\ge0$ 等价于 $U\cap K(x)\ne\varnothing$，见 [FEAS-006](TheoremIndex.md#feas-006)。式 (4.13) 的 $K_F$ 是 $H_F=L_fb_F+L_gb_F\,u+\alpha_f(b_F)\ge0$ 所定义的半空间。

**初值的含义。** 若“初始可行”指初始 QP 可行，上述等价式给出初值。若指式 (2.17)–(2.19) 的原 OCP 有可行轨迹，则这一步缺少条件。[复用反例六](../Tests/FeasibilityQP.lean#L22)，$x_0=1/2,\ U=[-2,-1],\ T=1/4$，原 OCP 可行，但 $b_F(x_0)=-1/2$。该反例针对证明中的单独推断，未同时假设初点已有三者公共输入。

| 所需结论 | Lean 证明使用的充分条件 |
| --- | --- |
| 给定解的每一时刻都有原行合法输入 | [FEAS-010](TheoremIndex.md#feas-010) 需要初始行可行、域内闭区间解、固定极值输入、$b_F$ 连续可微、辅助增益在负半轴非正及实际输入整段满足式 (4.13)。区间比较保持 $b_F\ge0$，再还原为输入存在性。 |
| 加入附加行后，每一时刻仍有可行决策 | [FEAS-021](TheoremIndex.md#feas-021) 还要求在原行可行的域内状态有共同合法输入。附加行可取式 (4.13)，见[具体调用](../Tests/FeasibilityQP.lean#L77)。 |
| 存在满足式 (2.20) 的完整轨迹 | [FEAS-022](TheoremIndex.md#feas-022) 对持有 CBF 证书的辅助障碍要求初值合格、闭环前向完备、局部 Lipschitz 反馈在辅助安全集内同时执行两行和输入界。先用定理 2.1 取得不变性，再截取指定时域并构造松弛量，见[实际调用](../Tests/FeasibilityQP.lean#L63)。 |

**存在与执行的区别。** [反例 61 的反馈变体](../Tests/FeasibilityQP.lean#L170)取 $\dot x=-u,\ U=[-1,1],\ b=x,\ b_F=x+1$，两级增益为恒等函数。从零出发执行 $u=x+1$，有 $x=e^{-t}-1$。始终 $H_F=0$，并有另一合法输入 $-1$ 满足两行，但实际 $H_b=-1$，任意 $t>0$ 时 $b<0$。因此，“任意 $K_F$ 控制保持原行有解”和“所执行的控制本身可行且安全”必须分别表述。

<a id="candidate"></a>

### 定义 4.3 与定理 4.3 · 残差、共同输入与控制器

按式 (4.14) [定义残差](../ILeanSafeAutonomyCBF/Feasibility/Barrier.lean#L37) $\varphi=H_F-H_b$。这里的 `IsCandidateOn` 检查代数关系。实际沿解导数还要核查[两项可微性](#classical-candidate)。原书把直接输入依赖称为零阶。Lean 要求在域内每一点存在两个环境输入使残差不同，等价于 $L_gb_F\ne L_gb$，见 [FEAS-008](TheoremIndex.md#feas-008)。若为纯状态函数，则单独要求一阶相对阶。在非空域上，若把全空间常值函数本身交给原判据，它不属于任一分支。只规定域内的常值数据时，结果还取决于[所选延拓](#candidate-domain)。[反例 61](Assumptions.md#degree-61)还说明不能从 $b$ 的相对阶直接推得 $b_F$ 的相对阶。

令 $\alpha(s)=ks$，$d(x)=L_g b(x)\bar u$。在所需导数存在时，[FEAS-009](TheoremIndex.md#feas-009) 给出

$$
\varphi=L_f^2b+L_g L_f b\,u+L_fd+L_gd\,u
       +(k-1)(L_fb+L_gb\,u)+\alpha_f(b_F)-kb .
$$

定义 4.3 后的简式对应 $k=1$。换用一般斜率而直接套用简式会漏掉链式法则中的项，[斜率为 2 的检验](../Tests/Counterexamples/BarrierDegree.lean#L140)给出简式值 2、实际值 0。

* **式 (4.15)**　对同一实际输入，$H_b\ge0$ 且 $\varphi\ge0$ 即有 $H_F\ge0$，[FEAS-007](TheoremIndex.md#feas-007)。再用区间比较得到[沿解保持 FEAS-011](TheoremIndex.md#feas-011)。
* **式 (4.16)**　令 $\varphi(x,u)=\psi(x)$ 且 $U_s=\{u:H_\psi(x,u)\ge0\}$。[候选条件](../ILeanSafeAutonomyCBF/Feasibility/Candidate.lean#L48)包括残差恒等式、独立的一阶相对阶、$L_f\psi\ge0$、$L_g\psi=\gamma L_gb,\ \gamma>0$ 和 $0\in U$，故有[定义 4.3 的代数证书 FEAS-013](TheoremIndex.md#feas-013)。即便动力学和原输出皆为线性，给定增益仍可能产生[负比例](../Tests/FeasibilityQP.lean#L210)。

**共同输入。** 当 $\psi\ge0$ 且候选增益为 K 类时，零输入在 $U_s$ 中。如果零也通过原行即可用零。否则任何通过原行的输入必须贡献正的控制项，正比例关系保证它也通过候选行。[FEAS-012](TheoremIndex.md#feas-012) 证明这一步。若还有 $b_F\ge0$，原行有合法见证，故存在一个输入满足 $U,K,U_s,K_F$ 的全部要求 [FEAS-014](TheoremIndex.md#feas-014)。

**控制器的量词。** [反例 62](Assumptions.md#candidate-62)从全部行共同可行的初值出发，所选控制全程属于 $U\cap U_s$，原输出甚至始终为正，但 $t=1/4$ 时 $b_F=-1/32$，此时 $K\cap U$ 已空。这否定了在所列候选条件下对任意此类控制器都保证后续原行可行的读法。若另行要求原函数在同一紧输入盒下对所有安全状态已有完整 CBF 证书，则该例不满足这一额外假设。它也没有排除从同一初值出发的其他可行控制。

**只改变初值再求解。** [从原初值出发](../Tests/Candidate.lean#L142)，式 (2.20) 和增广式 (4.17) 都有可行轨迹。[从反例到达的状态重新出发](../Tests/Candidate.lean#L156)，$z=(47/32,1/4)$，有 $b=47/32>0$、$\psi=15/32>0$，但 $b_F=-1/32$。两个问题的时域长度、系统、目标和增益全部保持不变。平移原轨迹给出原 OCP 的可行解，而重启时刻的原行已无可行输入，所以从 $z$ 出发的式 (2.20) 不存在任何可行轨迹。这说明即使原 OCP 可行且候选水平非负，也不能省略初始原行可行性。

**两种修正及其证明。**

1. 给定解上实际选择 $U\cap K\cap U_s$ 中的输入。利用两个合格初值、输出正则性和负半轴增益符号，先保持 $\psi\ge0$，再由 $H_F=H_b+\psi$ 保持 $b_F\ge0$，见 [FEAS-015](TheoremIndex.md#feas-015)。 其中原行的逐点可行性也能由成员关系直接读出，见[两条弱化路线](#hold-endpoint)。
2. 对统一极值输入 $\bar u$，若相应解存在且留域，可从两个非负初值直接构造控制。[FEAS-016](TheoremIndex.md#feas-016) 使用 $L_gb\,\bar u\ge L_gb\,0=0$ 推出 $\dot\psi\ge0$。此时 $\dot b_F+\alpha_f(b_F)=b_F+\psi$，故在 $b_F<0$ 处有 $\dot b_F\ge b_F$。对 $e^{-t}b_F$ 作区间比较即得 $b_F\ge0$。这里要求 $b_F$ 在域内可微、$\alpha_f$ 在负半轴非正、$\alpha_u$ 在非负半轴为 K 类。无需事先假设该输入全程满足原行。[同模型取 $u=-1$](../Tests/Candidate.lean#L69)可同时满足三行。

<a id="classical-candidate"></a>

### P1-01 · 式 (4.14) 的经典导数何时成立

原书印刷第 40–41 页，PDF 第 56–57 页。[审查报告](第4章_可行性保证理论库只读审查报告_5d70dc5.pdf)第 12 页指出，检查残差随输入变化不足以说明两条 Lie 导数都来自经典微分。记固定参考输入为 $\bar u$，$B=b_F=H_b(\cdot,\bar u)$。

[`IsClassicalCandidateOn`](../ILeanSafeAutonomyCBF/Feasibility/Barrier.lean#L105) 包含原有 [`IsCandidateOn`](../ILeanSafeAutonomyCBF/Feasibility/Barrier.lean#L43)，并要求在 $X$ 的每一点，$b$ 和 $B$ 都在环境空间可微。边界也按这一要求核验。可以直接给出两项证明，也可以使用下表第一条充分条件。

| 编号 | 从假设到可用结论 |
| --- | --- |
| [FEAS-059](TheoremIndex.md#feas-059) | 验证 $b,L_fb,L_gb\,\bar u$ 在相应点可微、$\alpha$ 在实际输出值可微，即可构造经典证书。 |
| [FEAS-060](TheoremIndex.md#feas-060) | 对给定闭环解 $y$，在 $y(t)\in X$ 处令 $u=k(t,y(t))$。区间内导数满足下列两式，不对 $k$ 求导。 |
| [FEAS-061](TheoremIndex.md#feas-061) | 给定留域解、两个非负初值、两增益在负半轴非正、$\bar u\in U$，且实际输入全程有 $H_b,\varphi\ge0$。由两次比较得 $b,B\ge0$，从而 $\bar u$ 始终可作原行可行见证。 |
| [FEAS-062](TheoremIndex.md#feas-062) | 若 $a<c$，实际控制通过 `residualRow` 当且仅当下列第二行左端不小于第一行左端。两端点取区间内的单侧导数。 |

$$
\begin{aligned}
(b\circ y)'(t)+\alpha(b(y(t))) &= H_b(y(t),u),\\
(B\circ y)'(t)+\alpha_f(B(y(t))) &= H_b(y(t),u)+\varphi(y(t),u).
\end{aligned}
$$

残差非负只比较两行的大小。要推出实际输入合法还须验证 $u\in U$，若用残差判据保证辅助行非负，还需给出原行非负的证明。状态分支仍单独核查式 (4.16) 中 $\psi$ 的 CBF 行。对给定轨迹的结论不提供整段解存在性。

[光滑正例](../Tests/ClassicalCandidate.lean#L28)用 $\alpha(s)=2s,\ \alpha_f(s)=s$，在 $y(t)=1-t$、$0\le t\le1/2$ 上两行均为 $1-2t$。[反例 69](Assumptions.md#candidate-kink-69)用带折点的 K 类增益得到代数辅助行 $3/2$、沿解辅助行 $-1/2$。[下游状态候选](LibraryUsage.md#classical-candidate)在另一个系统上调用四条结果。[整改清单](Chapter4Remediation.md#p1-01)记录验收边界。

<a id="augmented"></a>

### 式 (4.17) · 增广轨迹与点问题

[额外仿射行](../ILeanSafeAutonomyCBF/Synthesis/FeasibilityQP.lean#L30)在直接分支取 `residualRow`，在状态分支取 `cbfRow ψ αu`。[FEAS-017](TheoremIndex.md#feas-017) 验证前者等价于 $\varphi\ge0$。两者都与原行和物理界共用一个输入。逐点消去自由 CLF 松弛后，恰需检查这个交集非空 [FEAS-018](TheoremIndex.md#feas-018)。轨迹版本还需要初值、动力学与整段硬行 [FEAS-019](TheoremIndex.md#feas-019)。

[`IsOptimalWithRow`](../ILeanSafeAutonomyCBF/Synthesis/FeasibilityQP.lean#L69) 将原运行代价特化为平方范数，最小化 $\int_0^T(\|u\|^2+p_t\delta^2)\,dt$，要求候选及比较轨迹的代价可积。图 4.4 所需的离线候选条件与在线共同约束分别由前述接口验证。

* [直接分支](../Tests/FeasibilityQP.lean#L132)取 $\dot x=u,\ U=[-1,0],\ b=x,\ \alpha(s)=2s,\ \alpha_f=\mathrm{id}$。额外行恰为 $u\ge0$。初值和目标均为零时，恒零状态、输入与松弛量[取得全局最小值零](../Tests/FeasibilityQP.lean#L145)。
* [状态分支 FEAS-023](TheoremIndex.md#feas-023) 对固定顶点解构造松弛函数，得到满足式 (4.17) 全部约束的轨迹，见[初值为 1 的调用](../Tests/FeasibilityQP.lean#L110)。一般情形未断言最优解存在、唯一或具备反馈正则性。

<a id="figure-4-4"></a>

**图 4.4 的末段求解条件。** 图中先划分 $[0,T]$，执行完 $[t_i,t_{i+1})$ 后先令 $k\leftarrow k+1$，把索引从 $i$ 增至 $i+1$，再判断 $t_{k+1}>T$。比较的是下一段的右端点 $t_{i+2}$。若 $t_{i+2}=T$，仍在 $t_{i+1}$ 求解并执行最后一整段，无须在 $T$ 另解一次 QP。

[有限时域接口](#finite-horizon)允许给定独立于 $T$ 的固定采样时钟。此时把下一段截为 $[t_{i+1},\min(t_{i+2},T))$，只要 $t_{i+1}<T$ 就仍有正时长。例如采样时刻为 $0,2,4,\ldots$ 秒且 $T=3$ 秒，首段结束后仍须在第 2 秒求解，输入只保持到第 3 秒。这个例子仅说明求解时刻，不保证 QP 有解。

<a id="realized-input"></a>

### P1-02 · 从共同输入到式 (4.17) 的整段可行轨迹

**判定。** 原书第 39、41、42 页（PDF 第 55、57、58 页）。定理 4.2 的可行域保持和定理 4.3 的共同输入构造各有实际用途。若把初始可行、逐点无冲突和辅助控制有解直接提升为“从同一初值存在满足所有约束的整段轨迹”，[反例 70](Assumptions.md#candidate-escape-70)排除了这个推论。现有条件版 FEAS-022、023 仍成立。

令 $J_R(z)$ 为输入界、原行与附加仿射行 $R$ 的交集。`pointwiseWithRow` 在 $z$ 处可行只要求 $J_R(z)\ne\varnothing$。新增 [`D.IsFeasibleWithRow R`](../ILeanSafeAutonomyCBF/Synthesis/FeasibilityQP.lean#L186) 要求存在同一组状态、控制及松弛轨迹。消去自由的 CLF 松弛后，准确条件为

$$
\exists k,z(\cdot),\quad z(0)=z_0,\qquad
\forall t\in[0,T],\quad
\dot z(t)=f(z(t))+g(z(t))k(t,z(t)),\qquad
k(t,z(t))\in J_R(z(t)).
$$

这里的 $k$ 可以只依赖时间。等价式只规定轨迹上的值，没有推导闭环正则性。对于每个状态分别选到合法输入，甚至选出局部 Lipschitz 共同反馈，也没有证明解能延续到 $T$。

| 公开结果 | 可以得到的结论 | 证据 |
| --- | --- | --- |
| [FEAS-063](TheoremIndex.md#feas-063) | 式 (4.17) 可行蕴含式 (2.20) 可行，保留原轨迹和松弛量。 | [直接删行](../integration/Downstream/IntegralDemo/Feasibility.lean#L261) |
| [FEAS-064](TheoremIndex.md#feas-064) | 上述整段解条件是必要且充分的。固定实际输入后，松弛量可以直接取 CLF 行值。 | [短时域构造](../Tests/Counterexamples/CandidateEscape.lean#L175)与[下游提取](../integration/Downstream/IntegralDemo/Feasibility.lean#L271) |
| [FEAS-065](TheoremIndex.md#feas-065) | 初始安全、增益在负半轴非正，且原行合法输入在安全集内都满足附加行时，两个轨迹问题可行性等价。 | [两者均无解](../Tests/Counterexamples/CandidateEscape.lean#L107)与[两者均可行](../integration/Downstream/IntegralDemo/Feasibility.lean#L265) |
| [FEAS-066](TheoremIndex.md#feas-066) | 辅助障碍有 CBF 证书，初值合格。若闭环前向完备，局部 Lipschitz 反馈在辅助安全集内对所有非负时间同时满足输入界、辅助行、原行及附加行，则式 (4.17) 可行。 | [单积分器共同反馈](../integration/Downstream/IntegralDemo/Feasibility.lean#L252) |

**补充条件的强弱。** 对 (2.20)，[FEAS-022](TheoremIndex.md#feas-022) 用辅助 CBF 保证已构造的解留在反馈的适用域，前向完备性提供解。对 (4.17)，[FEAS-023](TheoremIndex.md#feas-023) 允许直接给出留域的顶点控制解，再用候选条件和初值条件推得各行。它只要求给定初值和时域。两条路线在[独立下游](LibraryUsage.md#realized-input)上均已实际调用。

[反例 70 的共同反馈](../Tests/Counterexamples/CandidateEscape.lean#L135)不可能同时具有所需的前向完备性，[相应顶点控制](../Tests/Counterexamples/CandidateEscape.lean#L145)也不存在满足假设的整段留域解。换成零输入并缩短时域，FEAS-064 仍能给出正例。上述结果涉及约束可行性，不涉及最小值取得、积分代价或最优反馈的连续性。

<a id="candidate-domain"></a>

### P2-01 · 定义域、状态延拓与式 (4.16) 的一致性

**核查依据。** 原书第 40–41 页（PDF 第 56–57 页）的定义 4.3 按输入是否直接出现区分两种情形。式 (4.14) 的残差恒等式和式 (4.15) 的符号检验只读函数值。式 (4.16) 对状态函数求导，因此在指定工作域 $X$ 上，还须说明用哪个环境空间函数求导。以下是本库对局部使用场景的补充。

**原有接口。** [`IsCandidateOn`](../ILeanSafeAutonomyCBF/Feasibility/Barrier.lean#L43) 的残差恒等式只在 $X$ 上检验，直接分支量化 $X$ 中每个状态，状态分支要求输入表达式与忽略输入的函数在全空间相等。[`IsClassicalCandidateOn`](../ILeanSafeAutonomyCBF/Feasibility/Barrier.lean#L105) 另查 $b,B$ 的环境可微性。两者保持原语义。

**域内判定。** [`IsLocalCandidateOn`](../ILeanSafeAutonomyCBF/Feasibility/CandidateDomain.lean#L35) 要求 $X$ 非空，且能找到一个通过原判据、在 $X$ 上与当前表达式相同的表示。相等对环境输入空间中的每个 $u$ 成立。状态分支使用 [`IsStateCandidateOn`](../ILeanSafeAutonomyCBF/Feasibility/CandidateDomain.lean#L27) 显式保留 $\psi$，核对 $\varphi(x,u)=\psi(x)=H_F(x,u)-H_b(x,u)$ 及 $\psi$ 在 $X$ 上的一阶相对阶。

| 公开结果 | 用途 |
| --- | --- |
| [FEAS-067](TheoremIndex.md#feas-067) | 空域时原直接分支自动成立，新判据拒绝。即使补充经典可微性，空域也没有实际状态，见[测试](../Tests/CandidateDomain.lean#L27)。 |
| [FEAS-068](TheoremIndex.md#feas-068) · [FEAS-069](TheoremIndex.md#feas-069) | 指定延拓可恢复全空间纯状态表示的原资格，也可给出输入表达式的局部资格。 |
| [FEAS-070](TheoremIndex.md#feas-070) | 局部资格等价于非空的直接分支或存在指定延拓。实际的[直接输入例](../Tests/CandidateDomain.lean#L42)在单点域仍依赖输入。 |
| [FEAS-071](TheoremIndex.md#feas-071) · [FEAS-072](TheoremIndex.md#feas-072) | 允许更换域内同值的表示，或限制到非空子域。 |
| [FEAS-073](TheoremIndex.md#feas-073) | 从 `CandidateConditions` 恢复指定延拓证书，见[反例 65 的限制版本](../Tests/CandidateDomain.lean#L84)。 |

**何时可替换状态延拓。** 固定 $x$ 和共同增益 $\alpha_u$，假定 $\psi(x)=\chi(x)$。按本库的上界写法，候选行的系数与右端分别为 $-L_g\psi(x)$ 和 $L_f\psi(x)+\alpha_u(\psi(x))$。因此

$$
\operatorname{row}_{\psi}(x)=\operatorname{row}_{\chi}(x)
\iff
L_f\psi(x)=L_f\chi(x)\ \land\ L_g\psi(x)=L_g\chi(x).
$$

[FEAS-074](TheoremIndex.md#feas-074) 给出上述充要条件。[FEAS-075](TheoremIndex.md#feas-075) 推出与物理输入集相交后仍同集。这里比较的是仿射行的系数及常数项。仅凭可行集相同不能反推两行完全相同，例如正比例缩放就保持半空间不变。

| 可用的补充条件 | 已证明的范围 |
| --- | --- |
| [FEAS-076](TheoremIndex.md#feas-076) · [FEAS-077](TheoremIndex.md#feas-077) | 若两种延拓在某个环境邻域相等，或在包含该点的开域相等，则函数值和两项 Lie 导数一致。要作经典解释，仍需可微性依据。 |
| [FEAS-078](TheoremIndex.md#feas-078) | 两者域内同值、在该点环境可微，且满足 `UniqueDiffWithinAt` 时，域内导数唯一，故两个环境导数相同。[闭半空间测试](../Tests/CandidateDomain.lean#L103)包括边界。 |
| [FEAS-079](TheoremIndex.md#feas-079) | 两者域内同值且环境可微时，只要漂移 $f(x)$ 与每个输入方向 $g(x)u$ 在该点的切锥中，两导数就在这些方向相等。[坐标轴正例](../Tests/CandidateTangent.lean#L72)中，完整环境导数不同，原点的候选行仍相同。 |
| [FEAS-080](TheoremIndex.md#feas-080) | 同一残差的两个状态证书自动提供域内同值和环境可微性。指定点具有唯一微分性就足以比较两行。 |
| [FEAS-081](TheoremIndex.md#feas-081) | 在 `UniqueDiffOn` 域上，更换为域内同值且逐点环境可微的函数，可保留 `CandidateConditions` 全部条件和原比例系数。[独立下游](../integration/Downstream/IntegralDemo/Feasibility.lean#L349)核对闭半轴上的替换。 |

[反例 72](Assumptions.md#candidate-extension-72)表明仅要求非空、光滑和域内同值仍不够。开域、环境邻域同值、完整导数唯一分别是可用的充分条件，并非都必需。无法证明替换合法时，直接保留所选状态延拓，并对它应用式 (4.16)。这些结论均不单独保证轨迹留域或整段解存在。见[调用方法](LibraryUsage.md#candidate-domain)。

<a id="sign"></a>

### 式 (4.18)–(4.21) · 对称内盒和变号

设 $l_i\le0\le h_i$，$r_i=\min\{|l_i|,h_i\}$。式 (4.19)–(4.20) 给出[最大中心对称内区间 CON-029](TheoremIndex.md#con-029) 和[盒包含 CON-030](TheoremIndex.md#con-030)。[收缩可能严格](../Tests/ConflictFree.lean#L62)。对 $a_i=L_{g_i}b$ 的任意符号，$|u_i|\le r_i$ 保证 $-a_i u_i\in[-|a_i|r_i,|a_i|r_i]$，见 [CON-031](TheoremIndex.md#con-031)。若 $a_i\le0$，式 (4.21) 的区间包含于式 (4.18) 的区间 [CON-032](TheoremIndex.md#con-032)。

对称盒上的精确最大裕度是 $L_fb+\alpha(b)+\sum_i |a_i|r_i$ [CON-033](TheoremIndex.md#con-033)。固定端点的乘积可以光滑，随符号切换的极值却可能有折点。[反例 63](Assumptions.md#symmetric-63)中 $\dot x=xu_1-u_2,\ b=x+1$，原 CBF 有证书，安全轨迹穿越零点，精确裕度 $x+2+|x|$ 在该点严格为正但不可微。使用固定合法输入得到的[光滑下界](../Tests/Counterexamples/SymmetricBox.lean#L146)为 $x+2$，保守量恰为 $|x|$。在符号变化的区域引用光滑比较定理前，需独立证明所选函数的正则性。

<a id="lower-bound"></a>

### P2-02 · 跨越变号点的可行性保持

**适用问题。** 原书第 43–44 页式 (4.18)–(4.21) 给出对称区间和投影的处理。即使输入盒对称，精确最大值也可能包含绝对值。[初审报告第 18 页](第4章_可行性保证理论库只读审查报告_5d70dc5.pdf)提出的缺口是如何在同一轨迹跨过折点时继续证明原行可行。下列结论补充定理 4.2、4.4 的**单行沿解部分**，未把可微性归给精确最大值。

**静态判据。** 记 $H(x,u)=L_fb(x)+L_gb(x)u+\alpha(b(x))$。给定工作域 $X$，取实函数 $L$ 和常数 $\sigma$。[`HasFeasibilityLowerBound`](../ILeanSafeAutonomyCBF/Feasibility/LowerBound.lean#L25) 要求

$$
\sigma\ge0,\qquad
\forall x\in X,\quad\exists u\in U,\quad \sigma L(x)\le H(x,u).
$$

若 $L(x)\ge0$，上述见证就满足 $0\le\sigma L(x)\le H(x,u)$。这一推理不求导，也不要求存在连续的输入选择。$\sigma=0$ 时前提已包含全域逐点可行性。若希望利用下界的数值估计正裕度，应选 $\sigma>0$。

**沿解证明。** 已知实际反馈 $k$ 在 $[a,d]$ 上的解 $y$ 留在 $X$，且 $L(y(a))\ge0$。令 $q=L\circ y$。在所经状态处要求 $L$ 环境可微，以便沿同一条解使用链式法则。设 $\beta(r)\le0$ 对 $r<0$ 成立。只要在 $q(t)<0$ 时有

$$
0\le L_f L(y(t))+L_g L(y(t))\,k(t,y(t))+\beta(q(t))
=\dot q(t)+\beta(q(t)),
$$

就有 $\dot q(t)\ge-\beta(q(t))\ge0$。由[闭区间标量比较](../ILeanSafeAutonomyCBF/Foundations/Nonnegative.lean)可得 $q(t)\ge0$，再逐点使用静态判据。常用版本取 $L\in C^1$，要求实际输入全程满足比较行。两种版本都以给定解为前提。原行的见证不参与计算 $\dot q$。

**为什么能跨过变号点。** 假设某个时刻 $s$ 有 $q(s)<0$。由连续性，在 $[a,s]$ 上存在最后一个 $q(r)\ge0$ 的时刻 $r$。在 $(r,s)$ 上，$q<0$ 使导数非负，因此 $q(s)\ge q(r)\ge0$，矛盾。这个论证只对 $q$ 使用中值定理。即使在 $r$ 与 $s$ 之间最大化输入多次切换，证明仍然成立。

**增益的适用范围。** $\beta$ 在负值处非正是上面推导的充分条件。仅有非负半轴上的 K 类条件不能保证这一步。[第 2 章反例 8](../Tests/Counterexamples/CBFExtension.lean)中 $q(t)=-t^2$，负值处取增益值 $2$，即使比较行在 $[0,1]$ 上非负也不能保持 $q\ge0$。该例针对标量保号步骤，未断言所有其他增益延拓都会导致原行不可行。

| 公开结果 | 数学内容与验证 |
| --- | --- |
| [FEAS-082](TheoremIndex.md#feas-082) | 固定合法输入满足下界不等式就足够，允许严格次优。见[下游见证](../integration/Downstream/IntegralDemo/Comparison.lean#L142)。 |
| [FEAS-083](TheoremIndex.md#feas-083) | 有统一最大化输入时，新判据与使用该输入的缩放不等式及 $\sigma\ge0$ 等价。取精确下界和单位缩放后，初始原行可行恰好给出所需初值。[一阶原结论](../Tests/LowerBound.lean#L24)与[高阶原结论](../Tests/LowerBound.lean#L40)均可从新定理重新推出。 |
| [FEAS-084](TheoremIndex.md#feas-084) | 零缩放的等价判据及[边界测试](../Tests/LowerBound.lean#L94)。 |
| [FEAS-085](TheoremIndex.md#feas-085) | 非空紧输入集上，原行关于输入连续，最大裕度可达。可直接与最大值比较，见[对称盒绝对值公式的调用](../Tests/LowerBound.lean#L64)。 |
| [FEAS-086](TheoremIndex.md#feas-086) | 对 $m=n+1$ 的自治递推末行，将输出与增益换成 $\psi_n,\alpha_n$（Lean 从零计数）。[任意时刻的静态判据](../Tests/LowerBound.lean#L52)无需先展开高阶 Lie 导数。 |
| [FEAS-087](TheoremIndex.md#feas-087) | 下界非负给出原行可行。省略输入合法性或允许负缩放会破坏推论，见[数值检验](../Tests/LowerBound.lean#L81)。 |
| [FEAS-088](TheoremIndex.md#feas-088) | 只在所经状态处要求可微，比较行只需在下界为负时成立。 |
| [FEAS-089](TheoremIndex.md#feas-089) | 光滑版本同时返回沿解的下界非负和原行输入集非空。 |
| [FEAS-090](TheoremIndex.md#feas-090) | 正阶自治 HOCBF 末行沿解保持可行，含 $m=1$。见[二阶调用](../integration/Downstream/IntegralDemo/Comparison.lean#L184)。 |

**反例 63 的两条验证路线。** 取 $H=xu_1-u_2+x+1$，实际控制恒为 $(0,-1)$，解为 $x(t)=t-1$，$\sigma=1$、$\beta=\mathrm{id}$。只复用原例的解、系数及静态性质，沿程可行性由新定理推出。

| 下界 | 合法见证与范围 | 实际轨迹上的比较 |
| --- | --- | --- |
| [$L_1=x+2$](../Tests/LowerBoundCrossing.lean#L53) | 取 $(0,-1)$，$x\ne0$ 时严格次优 | $\dot L_1+L_1=t+2$。对任意 $t\ge0$ 得到存在性，并由 $H(x,(0,-1))=L_1$ 另证实际输入可行。 |
| [$L_2=x+2+x^2$](../Tests/LowerBoundCrossing.lean#L100) | 在 $[-1,1]$ 取 $(x,-1)$，两端点分别要求第一分量为 $-1$ 和 $1$，[不存在统一见证](../Tests/LowerBoundCrossing.lean#L82)。 | $\dot L_2+L_2=(x+3/2)^2+3/4$。得到整个 $[0,2]$ 可行，并核验[变号前、当时及之后](../Tests/LowerBoundCrossing.lean#L115)。 |

$L_2$ 在该区间内比 $L_1$ 多出 $x^2$，与精确值还差 $|x|-x^2$。穿越 $x=0$ 时这两个光滑下界都等于 $2$。这不改变[反例 63](Assumptions.md#symmetric-63)关于精确裕度不可微的结论。

**适用限制。** [反例 73](Assumptions.md#lower-initial-73)检验下界初值、沿程比较和实际输入三者的差别。结论没有给出多行共同输入、可执行的反馈选择、整段解存在、原输出安全或 OCP 最优性。调用方式见[使用指南](LibraryUsage.md#lower-bound)，验收见[整改清单](Chapter4Remediation.md#p2-02)。

<a id="first-order-checks"></a>

### 第 4.2.1 节初次入库时的本地验收

- `lake build` 与以 `cbd70aa` 为历史基线的 `lake test` 通过。公理审查覆盖 250 个模块、5,178 个声明（含自动生成项）。443 条公开定理与引理均通过索引、总入口和编号历史检查。本轮新增 CON-024–033 与 FEAS-001–023。
- 内核重放覆盖主库 96 个模块（含总入口）、示例 34 个、测试 120 个。补充线性增益和重启检验后，对变更的 `Tests.FeasibilityQP` 和 `Tests.Candidate` 分别再次重放。
- [独立下游](../integration/Downstream/IntegralDemo/Feasibility.lean#L53)针对 $\dot x=u,\ U=[0,1]$，取 $b_F=x+1,\ \psi=x+2$，验证定理 4.2、定义 4.3、共同输入与定理 4.3 的构造性版本。两个下游目标的七个模块均通过本地路径构建和内核重放。

<a id="high-order"></a>

## 第 4.2.2 节 · 高相对阶约束的一般理论

本节依据印刷第 44–46 页，PDF 第 60–62 页。稳定基线为 `v0.3.0`，开发基线为 `de62a27`。本阶段范围止于注 4.1，后续的[例 4.4](#acc-example44)单独核查。下文的“可行”分别指一个状态的硬约束有共同输入、沿给定解逐时有输入、存在整段可行轨迹或每个允许后继仍可行。见[调用示例](LibraryUsage.md#high-order)。

| 核查项 | 印刷页 / PDF 页 | 已验证结果 |
| --- | --- | --- |
| 1 · 式 (4.22) | 44 / 60 | [递推末行](#high-rows)化为一阶行，另证与原书自治展开式相等所需的条件。 |
| 2 · 式 (4.23) | 44 / 60 | 将引理 4.1 的单行盒判据推广到任意正相对阶。 |
| 3 · 式 (4.24) | 44 / 60 | 固定最大化输入时，裕度非负与高阶行可行等价。 |
| 4 · 式 (4.24) 后的断言 | 44 / 60 | [反例 64](Assumptions.md#high-degree-64)及[两种修正条件](#high-degree)。 |
| 5 · 式 (4.25) 和定理 4.4 | 45 / 61 | [沿解可行性](#high-control)成立。验证只执行辅助行仍可违反原约束。 |
| 6 · 式 (4.26) | 45 / 61 | 精确残差、直接分支及状态分支各自的成立条件。 |
| 7 · 定理 4.5 的控制器量词 | 45 / 61 | [反例 65](Assumptions.md#high-candidate-65)从满足全部约束的初值出发，沿候选控制丧失原行可行性。 |
| 8 · 定理 4.5 的修正 | 45 / 61 | 逐点共同输入、共同执行下的保持性、固定顶点的构造性轨迹与原输出安全。 |
| 9 · 式 (4.27) 和注 4.1 | 46 / 62 | [轨迹、QP 与认证保持段](#high-ocp)，[多行共用控制](#high-family)。 |
| 10 · 工程验收 | — | [定理索引、内核重放和独立下游](#high-checks)。 |

<a id="high-rows"></a>

### 式 (4.22)–(4.24) 与引理 4.1 的高阶形式

设 $m=n+1$，$w=\psi_n$，$\psi_0=b$。Lean 从零编号，末级增益记作 `α n`。对自治输出定义

$$
H_m(x,u)=L_fw(x)+L_gw(x)u+\alpha_m(w(x)).
$$

* 递推 HOCBF 的[末行值 FEAS-024](TheoremIndex.md#feas-024)及[完整输入集 FEAS-025](TheoremIndex.md#feas-025)均化为 $w$ 的一阶形式。此恒等式包括 $m=1$，不自动赋予 $w$ 完整 CBF 证书。
* 由[高阶结构链 FEAS-026](TheoremIndex.md#feas-026)得到 $L_gw=L_gL_f^n b$。各阶漂移导数及所需的复合增益项可微、控制系数匹配时，[展开式 FEAS-027](TheoremIndex.md#feas-027)给出 $H_m=L_f^m b+O(b)+\alpha_m(w)+L_gL_f^n b\,u$。这里 $O(b)$ 指原书的低阶项之和。见[二阶展开测试](../Tests/HighOrderControl.lean#L49)。
* 取 $a=-L_gL_f^n b$。若 $a_i\ge0$，式 (4.23) 为 $a u_{\min}\le a u\le a u_{\max}$。对有限维非空盒，[带状区域判据 FEAS-029](TheoremIndex.md#feas-029)证明盒与该高阶行有交点，当且仅当相应带状区域与该行有交点。一般符号按各坐标取极值。见[双通道二阶测试](../Tests/HighOrderFamily.lean#L199)。此等价性针对交集非空，不能把带内任意向量当成合法输入。
* 在上述非正控制系数条件下，[FEAS-030](TheoremIndex.md#feas-030)证明 $\bar u=u_{\min}$ 统一最大化末行。对任意合法的统一最大化输入，令 $B(x)=b_{hF}(x)=H_m(x,\bar u)$。[FEAS-028](TheoremIndex.md#feas-028)给出式 (4.24) 的精确含义

  $$
  \exists u\in U,\ H_m(x,u)\ge0\quad\Longleftrightarrow\quad B(x)\ge0.
  $$

  原书紧接式 (4.24) 的文字回指了式 (4.11)。按实际给出的高阶表达式，这里对应式 (4.24)。

<a id="high-degree"></a>

### 相对阶与反例 64

[反例 64](../Tests/Counterexamples/HighOrderDegree.lean#L165)取 $\dot x=v,\ \dot v=-x-2v-u,\ b=x,\ U=[-1,1]$，两级增益均为恒等函数。原输出相对阶为二，$\psi_1=v+x$，$H_2=-u$。原约束有完整证书，$B\equiv1$ 却给出 $L_gB=0$。因此式子出现 $\psi_{m-1}$ 并不足以证明新障碍具有一阶相对阶。可用以下两种方法补证。

1. 对末级线性增益 $\alpha_m(s)=ks$，写 $d=L_fw+L_gw\,\bar u$。有高阶结构链、域非空且 $w,d$ 在域内逐点可微时，[FEAS-034](TheoremIndex.md#feas-034)给出充要条件 $\forall x\in X,\ L_gd(x)+kL_gL_f^n b(x)\ne0$。反例中两项正好相消。
2. 记辅助行 $H_F=L_fB+L_gB\,u+\alpha_f(B)$，残差 $\varphi=H_F-H_m$。[FEAS-032](TheoremIndex.md#feas-032)证明对环境空间的所有物理输入，残差与输入无关当且仅当 $L_gB=L_gw$。在高阶结构链、非空域和 $B$ 可微的条件下，这给出[一阶相对阶 FEAS-033](TheoremIndex.md#feas-033)。仅在某个单点输入集上观测到常数不足以完成此步。两条判据均有[具体调用](../Tests/HighOrderControl.lean#L57)。

<a id="high-control"></a>

### 式 (4.25)–(4.26) 和定理 4.4–4.5

**定理 4.4 的沿解结论。** 在区间 $[a,d]$ 上给定一条留在域 $X$ 内的闭环解。假设原高阶行在初值可行、统一最大化输入存在、$B$ 为 $C^1$ 且 $s<0$ 时 $\alpha_f(s)\le0$。若实际控制沿解满足 $H_F\ge0$，则 $B(a)\ge0$，比较原理给出 $B(t)\ge0$，故每一时刻都存在满足原高阶行的合法输入，见 [FEAS-035](TheoremIndex.md#feas-035)。这里没有要求 $B$ 本身相对阶为一。仅有原 OCP 的初始可行性，仍须另证初始高阶行可行。

**为何还要检查具体控制。** 在反例 65 的系统上另取初值 $(0,0)$，执行 $u=\max(0,\min(y+1,1))$。沿解 $y=e^{-t}-1$，故 $B=e^{-t}>0$，$H_F=e^{-t}$，而 $H_2=y-u=-1$。每个时刻都有共同输入 $-1$，实际反馈却使原输出在 $3\log4$ 时为负。见[辅助行单独执行测试](../Tests/HighOrderControl.lean#L217)。这限定了定理 4.4 中“任意控制器”的结论范围。即使沿解始终有可行输入，所选反馈仍可能使输出越界。

**式 (4.26)。** [FEAS-031](TheoremIndex.md#feas-031)证明 $H_m+\varphi=H_F$。同一输入若全程合法并实际满足原高阶行和残差非负，便能用[直接分支 FEAS-036](TheoremIndex.md#feas-036)保持初始非负的 $B$。仅有数值不等式时可改用[行值比较](#hold-endpoint)。状态分支则要求精确残差只依赖状态，且具有一阶相对阶。原书条件 $L_f\varphi\ge0$、$L_g\varphi=\gamma L_gL_f^n b$、$\gamma>0$ 及 $0\in U$ 通过[FEAS-037](TheoremIndex.md#feas-037)传给末级候选接口。

**反例 65。** 取 $\dot x=y-x/6,\ \dot y=-u,\ U=[-1,1]$，有 $H_2=y-u,\ B=y+1,\ \varphi=y+2$。从 $(6,1)$ 出发，执行将 $(y+2)/3$ 截断至 $[0,1]$ 的反馈。该反馈在整个候选安全集上合法且满足候选行，初始时还满足原行和辅助行。在 $\tau=3\log4$ 时，$b=3/2,\ \psi_1=-5/4,\ \varphi=3/4,\ B=-1/4$。因此即便物理输出尚为正，此时已经不存在合法输入使原行非负。见[详细计算与证书](Assumptions.md#high-candidate-65)、[闭环反例](../Tests/Counterexamples/HighOrderCandidate.lean#L156)及[同一初值的零控制解](../Tests/Counterexamples/HighOrderCandidate.lean#L184)。这否定了仅执行候选行即可保证后续可行的全称读法。

**定理 4.5 可证明的三个层次。** 以下均使用上述状态候选条件和统一最大化输入。

1. $B,\varphi\ge0$ 且候选增益为非负半轴上的 $\mathcal K$ 函数时，[FEAS-038](TheoremIndex.md#feas-038)给出同时满足高阶行、候选行、辅助行及输入界的一个输入。
2. 在给定留域解上，从初始高阶行可行和 $\varphi\ge0$ 出发，若实际控制同时满足高阶行与候选行，配合 $B,\varphi$ 的光滑性和两增益在负半轴上的符号条件，[FEAS-039](TheoremIndex.md#feas-039)依次保持 $\varphi,B$ 非负。
3. [FEAS-040](TheoremIndex.md#feas-040)直接取 $\bar u$。若该常值控制有留域解、两初值非负、$B$ 在域内可微，且增益满足相应符号和 $\mathcal K$ 条件，则 $L_gw\,\bar u\ge L_gw\,0=0$，因而 $\dot\varphi\ge0$。利用 $\dot B+\alpha_f(B)=B+\varphi$，在 $B<0$ 处有 $\dot B\ge B$，由积分因子排除变负。由此在整段上构造共同输入，无须预设该解已经满足原行。见[非恒定轨迹](../Tests/HighOrderControl.lean#L138)。

**回到原输出。** 另给完整高阶初始交集、结构链及每级增益在负半轴非正的条件，[FEAS-041](TheoremIndex.md#feas-041)从实际执行末行推出各级约束及 $b\ge0$ 沿解保持。单独的 $B\ge0$ 不能代替这些初始条件。

<a id="hold-endpoint"></a>

### P2-04 · 从切换前的条件推出终点可行性

**问题的量词。** 对原书第 45–46 页式 (4.25)–(4.26) 和定理 4.4–4.5，记原行值为 $H(x,u)$，固定合法参考输入为 $\ell$，令 $B(x)=H(x,\ell)$。对自治高阶约束，$H$ 取 $m=n+1$ 阶递推末行，按 [FEAS-028](TheoremIndex.md#feas-028) 使用前一级函数的一阶判据。要证明的是存在 $u\in U$ 通过原行。实际控制、某个合法见证和下一段的命令可以各不相同。

**旧条件能直接给出什么。** 若 $\ell$ 在 $X$ 上最大化原行，且某一时刻 $x(t)\in X$、$k(t)\in U$、$H(x(t),k(t))\ge0$，则 $B(x(t))\ge H(x(t),k(t))\ge0$。这就给出了 [FEAS-036](TheoremIndex.md#feas-036) 的全部结论及 [FEAS-015](TheoremIndex.md#feas-015)、[FEAS-039](TheoremIndex.md#feas-039) 的余量分量。[逐点证明](../Tests/Endpoint.lean#L18)不使用轨迹、初值或残差。[候选分量](../Tests/Endpoint.lean#L31)仍要比较。原证明成立，对余量分量而言，初值与残差等条件可以省去。[FEAS-035](TheoremIndex.md#feas-035) 只执行辅助行，[FEAS-040](TheoremIndex.md#feas-040) 构造固定控制，两条结果仍独立适用。

#### 路线 A · 数值行与比较

沿给定解写 $H_F(x,u)=L_f B(x)+L_g B(x)u+\alpha_f(B(x))$，残差为 $R=H_F-H$。取任一固定 $\ell\in U$，要求 $B(x(a))\ge0$、$B$ 连续可微且 $\alpha_f$ 在负半轴非正。对同一个驱动输入，仅要求原行和残差的**数值**非负。于是

$$
\frac{d}{dt} B(x(t))+\alpha_f(B(x(t)))=H(x(t),k(t))+R(x(t),k(t))\ge0 .
$$

在 $B<0$ 的区间上导数非负。对任意 $a\le t<d$，将方程与行值限制到 $[a,t]$，由 [闭区间比较 CBF-006](../ILeanSafeAutonomyCBF/CBF/Interval.lean#L26) 得到 $B(x(t))\ge0$。若 $x$ 在 $d$ 左连续，余量也左连续，故 [CBF-012](TheoremIndex.md#cbf-012) 将非负性传到 $d$。[CBF-013](TheoremIndex.md#cbf-013) 封装这个论证。$a=d$ 时直接读取初值。全程无需 $\ell$ 最大化原行，也无需驱动输入属于 $U$。若要称驱动轨迹为可执行控制轨迹，必须另证输入合法。

| 证明分支 | 一阶 | 高阶 |
| --- | --- | --- |
| 直接残差 | [FEAS-100](TheoremIndex.md#feas-100) 由 $H,R\ge0$ 得 $H_F\ge0$ | [FEAS-101](TheoremIndex.md#feas-101) 只检查半开段，[FEAS-102](TheoremIndex.md#feas-102) 适配闭段解 |
| 状态候选 | [FEAS-103](TheoremIndex.md#feas-103) 先比较 $\varphi$，再以沿解等式 $\varphi=R$ 比较 $B$ | [FEAS-104](TheoremIndex.md#feas-104) 从候选条件取出残差等式，终点不要求留域 |
| 实际零阶保持 | [SD-033](TheoremIndex.md#sd-033) 仅对半开段的实际信号检查式 (4.13) | [SD-034](TheoremIndex.md#sd-034) 直接检查式 (4.25)，无需预设原行全程可行 |

状态分支还要给出候选初值非负、连续可微性、候选增益在负半轴非正及实际候选行非负。恢复的 $\ell$ 通过原行，未自动获得候选行、完整高阶交集或其他硬约束。[原三条签名](../Tests/Endpoint.lean#L40)均可由新结果推出。实际保持时由拼接解给出状态左极限，旧段证书可通过 [SD-031](TheoremIndex.md#sd-031) [提供半开段的实际行](../Tests/Endpoint.lean#L98)。

#### 路线 B · 逐点见证与左极限

设 $a<d$，只在 $[a,d)$ 要求留域和逐点存在合法原行见证。固定合法角点 $\ell$ 在域内最大化原行，故 $B(x(t))\ge0$ 对所有 $t<d$（且 $t\ge a$）成立。若 $B\circ x$ 在 $d$ 沿该半开段连续，则

$$
B(x(d))=\lim_{t\uparrow d} B(x(t))\ge0,\qquad
\ell\in\{u\in U:H(x(d),u)\ge0\}.
$$

[FEAS-098](TheoremIndex.md#feas-098) 处理一阶，[FEAS-099](TheoremIndex.md#feas-099) 处理自治正阶。任意逐时合法控制都可以提供前提中的见证。这里不需要初值、方程、导数、残差、控制极限或终点留域。左连续性施加在余量上，单有状态连续性时还需确保余量沿轨迹连续。

**可检验的边界。** [反例 75](Assumptions.md#endpoint-switch-75)在真实切换时刻恢复可行见证，同时排除新命令自动合格。改变终值或取空半开段会破坏纯极限推论。[二阶数值测试](../Tests/EndpointValues.lean#L70)另检验初值与残差的作用。[下游算例](LibraryUsage.md#hold-endpoint)在终点恰好离开比较域。以上结论限于给定轨迹上的原行可行性，整段最优控制问题的存在性、下一步执行与递归可行性仍需各自的证明。见[整改清单](Chapter4Remediation.md#p2-04)。

<a id="high-ocp"></a>

### 式 (4.27) · 轨迹问题、逐点 QP 与允许后继

沿用式 (2.20) 的系统、初值、输入界、松弛 CLF 和时域，用高阶末行**替换**原一阶行。额外约束族 $R$ 可为空或以单行指定两个分支之一。直接分支为 $\varphi(x,u)\ge0$，由[残差行 FEAS-045](TheoremIndex.md#feas-045)精确表达。[反例 64 的残差测试](../Tests/HighOrderFeasibility.lean#L24)取 $\alpha_f=\mathrm{id}$，得到 $1+u\ge0$。状态分支为 $L_f\varphi+L_g\varphi\,u+\alpha_u(\varphi)\ge0$。两种分支都须与原行共用输入。

* **轨迹。** [HighFeasible](../ILeanSafeAutonomyCBF/OptimalControl/HighOrder.lean#L27)要求同一轨迹和同一输入满足全部约束。[FEAS-042](TheoremIndex.md#feas-042)消去自由实值松弛，保留所有硬约束及动力学。[FEAS-043](TheoremIndex.md#feas-043)验证一阶、首增益匹配和空附加族时还原式 (2.20)。[FEAS-044](TheoremIndex.md#feas-044)在完整初始交集及比较条件下恢复原 OCP 安全性。
* **目标。** [HighOptimal](../ILeanSafeAutonomyCBF/OptimalControl/HighOrder.lean#L35)采用 $\int_0^T(\lVert u(t)\rVert^2+p_t\delta_r(t)^2)\,dt$，要求平方型代价、轨迹可行、可积以及同所有可积可行解比较。权重沿用原接口中的非负常数。以 $(6,1)$ 为初值及目标、$T=1,\ p_t=1$ 时，[零控制和零松弛取得全局最小值零](../Tests/HighOrderFeasibility.lean#L80)。没有断言任意数据下存在最优解。
* **逐点。** [FEAS-047](TheoremIndex.md#feas-047)给出所有硬行共享同一输入的充要条件。[FEAS-048](TheoremIndex.md#feas-048)在有限指标、有限维实内积输入空间中给出有限 QP 表示。[FEAS-049](TheoremIndex.md#feas-049)从可行轨迹提取每个时刻的可行决策。若在 $X\cap\{B\ge0\}$ 上额外行与原行共同可行，定理 4.4 的沿解结论可提升为[沿解增广点问题可行 FEAS-050](TheoremIndex.md#feas-050)。反例 65 的失效状态则[既无点决策也无重启轨迹](../Tests/HighOrderFeasibility.lean#L112)。
* **后继。** 若可行状态均有允许后继，且每个允许后继都能由正时长、全段留域且执行辅助行的常值保持段实现，[FEAS-051](TheoremIndex.md#feas-051)结合上述相容性给出定义 4.1。见[一秒平衡保持段](../Tests/HighOrderFeasibility.lean#L152)。仅在采样点检查辅助行不包含这份整段证据。
* **存在性。** [FEAS-052](TheoremIndex.md#feas-052)从辅助 CBF、初始非负性、局部 Lipschitz 共同反馈和闭环前向完备性构造一条增广可行轨迹。[测试](../Tests/HighOrderFeasibility.lean#L166)验证了从任意状态出发的解。状态候选分支还可用[FEAS-053](TheoremIndex.md#feas-053)从固定顶点的留域解直接取得可行松弛，见[实际调用](../Tests/HighOrderFeasibility.lean#L106)。

<a id="direct-residual"></a>

#### P2-05 · 式 (4.27) 的直接残差会排除哪些控制

**原书与接口。** 第 45 页式 (4.26) 给出残差分解，第 46 页式 (4.27) 的直接分支要求该残差非负。记原高阶末行为 $H$，式 (4.25) 的辅助行为 $H_F$，残差 $R=H_F-H$。所有行使用同一时刻、状态和物理控制。前面的 $1+u\ge0$ 在 $[-1,1]$ 上自动满足。这里保留原测试，另检验附加行确实改变解集的情况。

**保守性判据。** 定义 $K=\{u\in U:H\ge0\}$、$K_F=\{u\in K:H_F\ge0\}$。直接分支的集合为

$$
K_R=\{u\in K:R\ge0\}=\{u\in U:0\le H\le H_F\}\subseteq K_F\subseteq K .
$$

[FEAS-105](TheoremIndex.md#feas-105) 与 [FEAS-106](TheoremIndex.md#feas-106) 证明等式和包含关系。[FEAS-107](TheoremIndex.md#feas-107) 证明 $K_R\subsetneq K_F$ 当且仅当有合法控制满足 $0\le H_F<H$。因此，同时执行原行和辅助行时，额外要求 $R\ge0$ 是充分的，反向一般不成立。若两行已经共同成立，恰好还需 $H\le H_F$ 才能保留原控制。

**标量判据。** 对 $U=[l,h]$、$H=r-u$、$H_F=s-2u$，原行要求 $u\le r$，直接行要求 $u\le s-r$。由 [FEAS-108](TheoremIndex.md#feas-108) 得 $K_R=[l,\min\{h,r,s-r\}]$。[FEAS-109](TheoremIndex.md#feas-109) 给出非空的三个条件 $l\le h,\ l\le r,\ l\le s-r$。[FEAS-110](TheoremIndex.md#feas-110) 给出与原行比较的严格收缩判据 $l\le\min(h,r)$ 且 $s-r<\min(h,r)$。上界低于下界时按空集处理。

**逐点与整段。** [FEAS-111](TheoremIndex.md#feas-111) 将单条直接残差下的 `highPointwise` 可行性化为 $K_R$ 非空。[FEAS-112](TheoremIndex.md#feas-112) 对同一组状态、控制和松弛轨迹给出 `HighFeasible` 的充要条件，即未增广轨迹可行且逐时 $H\le H_F$。[FEAS-113](TheoremIndex.md#feas-113) 将直接残差替换成辅助行时保留这组轨迹。[FEAS-114](TheoremIndex.md#feas-114) 由规定初态处的逐点冲突排除任意整段增广可行解。松弛只能放宽 CLF 行。

**具体模型。** 沿用反例 64 的动力学 $\dot x=v,\ \dot v=-x-2v-u$ 和 $b=x$，改取 $\alpha_1=\mathrm{id},\ \alpha_2=3\,\mathrm{id},\ \alpha_f=\mathrm{id}$。Lean 中前两级增益编号是 `0` 和 `1`。取 $W=x+v$，于是

$$
\dot W=-W-u,\quad H=2W-u,\quad B=2W+1,\quad H_F=1-2u,\quad R=1-2W-u .
$$

[模型与证书](../Tests/DirectPlant.lean#L35)验证相对阶、原书展开式与递推末行、精确可行性余量、经典直接候选及辅助障碍。由此得到[精确区间](../Tests/Counterexamples/DirectResidual.lean#L34)及[逐点充要条件](../Tests/Counterexamples/DirectResidual.lean#L77)

$$
K_R=[-1,\min\{1,2W,1-2W\}],\qquad
K_R\ne\varnothing\ \Longleftrightarrow\ -\tfrac12\le W\le1 .
$$

| $W$ 的范围 | 原行与增广行 |
| --- | --- |
| $W<-1/2$ | 原行已经不可行 |
| $-1/2\le W\le1/4$ | 直接行不改变原区间 $[-1,2W]$ |
| $1/4<W\le1$ | 直接行将上界降为 $1-2W$，可行域仍非空 |
| $W>1$ | 原行允许全盒，控制 $0$ 同时通过辅助行，直接行与输入下界冲突 |

[相对原行](../Tests/Counterexamples/DirectResidual.lean#L49)和[相对两行交集](../Tests/Counterexamples/DirectResidual.lean#L60)的严格收缩都恰好发生在 $W>1/4$。后者可用 $u=1/2$ 见证，此时 $H_F=0<H$。[独立下游](../integration/Downstream/IntegralDemo/Direct.lean#L126)核对两端 $W=-1/2,1$ 都只允许 $-1$。

**整段存在的额外证明。** 本例在 $[0,1]$ 采用自由实值 CLF 松弛。必要性来自初始逐点判据。充分性使用[恒定命令 $-1$ 的显式解](../Tests/DirectTrajectory.lean#L186)，沿解 $W(t)=1+(W(0)-1)e^{-t}$ 始终介于初始值和 $1$ 之间。取实际 CLF 行值为松弛，得到[整段可行且代价可积](../Tests/DirectTrajectory.lean#L212)。因此本例的[整段存在及有限代价判据](../Tests/Counterexamples/DirectResidual.lean#L130)与初始逐点可行性等价。这一逆向推论依赖显式解。要由高阶行保持物理安全还需初始交集 $x(0)\ge0,\ W(0)\ge0$，不能单凭 $K_R\ne\varnothing$ 推出。这里没有声称达到积分最优值。

**案例对照。** [正例](../Tests/DirectTrajectory.lean#L161)与[反例 76](Assumptions.md#direct-residual-76)分别验证区间收缩和冲突。对固定零输入、初态 $(a,0)$ 的解析轨迹，存在可行松弛[当且仅当](../Tests/DirectTrajectory.lean#L138) $0\le a\le1/2$。允许重新选择控制时，可行范围扩大为 $-1/2\le a\le1$。参阅[下游调用](LibraryUsage.md#direct-residual)与[整改验收](Chapter4Remediation.md#p2-05)。

<a id="high-family"></a>

### 注 4.1 · 多行约束需要同一个物理输入

对任意指标族，若每条高阶行都有**同一个**合法最大化输入 $\bar u$，则[FEAS-046](TheoremIndex.md#feas-046)给出

$$
\big(\exists u\in U,\ \forall i,\ H_{m_i,i}(x,u)\ge0\big)
\quad\Longleftrightarrow\quad
\forall i,\ B_i(x)\ge0.
$$

阶数可不同。[空族](../Tests/HighOrderFamily.lean#L211)时显式假设 $\bar u\in U$ 保证输入域非空。该结构是充分条件，并非联合可行的必要条件。若还要执行额外候选行，仍须检查这些行与原约束共享输入。

[双积分器测试](../Tests/HighOrderFamily.lean#L159)取 $\dot x=v,\ \dot v=u,\ U=[-1,1]$，在 $(1,-1)$ 处，下界 $b_1=x$ 用两级恒等增益，上界 $b_2=2-x$ 用两级 $s/4$。两条约束均有二阶结构链，且各自两层初值非负。前者要求 $u\ge1$，后者要求 $u\le9/16$。两条分别可行，联合无解。将第二条改为 $x+1$、增益各为 $s/2$，则[共同取 $u=1$](../Tests/HighOrderFamily.lean#L177) 即可。此处只判断指定状态下的约束。

<a id="high-checks"></a>

### 第 4.2.2 节一般理论的本地验收

- `lake build`、`lake build Checks` 及以 `de62a27` 为历史基线的 `lake test` 通过。公理审查覆盖 260 个模块、5,530 个声明（含自动生成项）。[定理索引](TheoremIndex.md#feas-024)、总入口、[编号历史](TheoremHistory.tsv)均覆盖 473 条公开定理与引理，其中本轮新增 FEAS-024–053。反例编号新增 64 和 65。
- 内核重放覆盖主库 100 个模块（含总入口）、示例 34 个、测试 126 个和独立下游 8 个。补充双通道输入盒与空约束族测试后，重新运行 `lake test` 并单独重放 `Tests.HighOrderFamily`。
- 独立下游通过本地路径依赖总入口，在 $\dot x=y-x,\ \dot y=-u$ 上验证[一阶相对阶恢复](../integration/Downstream/IntegralDemo/HighOrder.lean#L117)、[定理 4.4](../integration/Downstream/IntegralDemo/HighOrder.lean#L183)、[定理 4.5 的共同控制](../integration/Downstream/IntegralDemo/HighOrder.lean#L194)与[完整安全性](../integration/Downstream/IntegralDemo/HighOrder.lean#L213)。[使用说明](LibraryUsage.md#high-order-demo)给出复现方法。

<a id="acc-example44"></a>

## 第 4.2.2 节例 4.4 · ACC 的可行性与速度上界

以 `v0.3.0` 为稳定基线、`1193d07` 为开发基线。原书印刷第 46–47 页，PDF 第 62–63 页。范围为例 4.4 的式 (4.28)–(4.35)，止于第 4.3 节标题之前。参阅[反例 66 与两条正例](Assumptions.md#acc-candidate-66)、[通用定理的调用方法](LibraryUsage.md#acc-example44)及[模块依赖](Architecture.md#acc-example44)。

**结论。** 原书的速度上界精确刻画了候选函数非负。它与当前高阶行可行性合用，能保证存在一个输入同时满足高阶行、候选行和辅助行。单独遵守速度上界和候选行，仍可能在车距与第一层约束都满足时失去全部可行输入。反过来，超过速度上界也可以有满足原硬约束的整段轨迹。

### 式 (4.28)–(4.35) 逐项核查

沿用[例 4.3](#acc-force)，状态为 $(v,z)$，物理输入 $u$ 是力。在 $v>0$ 上取 $r=F_r(v)/M$，$\dot v=u/M-r$，$\dot z=v_p-v$。记 $b=z-l_0$、$w=v_p-v$、$A=p_1+p_2$、$P=p_1p_2$、$D=c_dg$，两级增益系数均严格为正。原高阶行值为 $H=r+Aw+Pb-u/M$，两层状态条件为 $b\ge0$ 和 $\psi_1=w+p_1 b\ge0$。下表中的阻力公式仅在正速域内使用。零速处的符号函数仍以[例 4.3 的约定](../Examples/ACCResistance.lean#L67)为准。

| 公式 | Lean 结论 | 约束的含义 |
| --- | --- | --- |
| (4.28) | [力界等价变换](../Examples/ACCMargin.lean#L29) | $-D\le u/M\le c_ag$，上下界除以同一正质量，$u/M$ 与实际加速度相差 $r$。 |
| (4.29) | [极值输入](../Examples/ACCMargin.lean#L96)、[精确裕度](../Examples/ACCMargin.lean#L102)和[可行判据](../Examples/ACCMargin.lean#L114) | $u_{\min}=-MD$ 使 $H$ 最大，$B=r+Aw+Pb+D$。原高阶输入集非空当且仅当 $B\ge0$。 |
| (4.30) | [差值与充分性](../Examples/ACCMargin.lean#L120)、[一阶相对阶](../Examples/ACCCandidate.lean#L100) | $\widehat B=Aw+Pb+D$，$B-\widehat B=r>0$。$\widehat B\ge0$ 足够，反向不成立。$L_g\widehat B=-A/M\ne0$，但[全域证书仍可失败](#acc-certificate)。 |
| (4.31) | [正缩放](../Examples/ACCCandidate.lean#L120)与[控制力上界](../Examples/ACCCandidate.lean#L131) | 取 $L=\widehat B/A$。原辅助行除以 $A$ 后为 $\dot L+kL\ge0$，其中 $L_g L=-1/M$。 |
| (4.32) | [系数匹配的唯一解](../Examples/ACCCandidate.lean#L33) | 当 $p_1,p_2>0$ 时，$kP/A=P$ 当且仅当 $k=A$。唯一性限于消去残差中的车距项这一要求。 |
| (4.33) | [归一化行恒等式](../Examples/ACCCandidate.lean#L142) | 选 $k=A$ 后，对每个输入均有 $\dot L+AL=H+\varphi$。 |
| (4.34) | [漂移与正比例](../Examples/ACCCandidate.lean#L155)、[一阶相对阶](../Examples/ACCCandidate.lean#L168) | $\varphi=(P/A)w+D$，$L_f\varphi=(P/A)r>0$，$L_g\varphi=(P/A)L_gL_fb$。 |
| (4.35) | [速度上界等价式](../Examples/ACCCandidate.lean#L177)和[单位增益](../Examples/ACCCandidate.lean#L188) | $\varphi\ge0\iff v\le v_p+DA/P$。单位增益时 $v\le v_p+2D$，包括等号。 |

**归一化不可省略。** 逐项求导得到

$$
\dot L+kL=r+\left(\frac{P}{A}+k\right)w+\frac{kP}{A}b+\frac{kD}{A}-\frac uM.
$$

取 $k=A$ 后，未归一化的辅助行值为 $A(H+\varphi)$。正缩放保留了不等式的可行输入集。若直接在原始行值上做减法，所得残差一般不同。尤其要区分 $L$ 和原精确最大值 $B$。反例 66 的初值处 $L_g B=-91/50$，而 $L_g\psi_1=-1$。无论精确障碍选什么状态增益，原精确残差都依赖输入，见[系数计算](../Tests/ACCComparison.lean#L127)和[非独立性证明](../Tests/ACCComparison.lean#L136)。因此不能把式 (4.34) 直接代入要求精确残差相等的 [FEAS-037](TheoremIndex.md#feas-037)。

### 还需要多少车距

对给定正车速，原行有合法输入的[精确车距条件](../Examples/ACCComparison.lean#L55)为

$$
b\ge\frac{A(v-v_p)-D-r}{P}.
$$

删除阻力项使这一阈值增加 $r/P$。若希望**固定车距，对速度上界内的每个正车速都保证保守裕度非负**，可用下面的[充要条件](../Examples/ACCComparison.lean#L68)精确判断。

$$
\left(\forall\,0<v\le v_p+DA/P,\quad \widehat B(v,z)\ge0\right)
\quad\Longleftrightarrow\quad
z-l_0\ge\frac{D(A^2-P)}{P^2}.
$$

证明使用 $\widehat B$ 关于 $v$ 的单调性，在区间上端代入即可。该阈值适用于所有允许速度共同使用同一车距的保守判据。它不代表给定车速下的最小可行车距，也不保证后续车距会自动维持。反例参数下速度上界为 $9$，保守判据要求 $b\ge12$，即 $z\ge13$。在 $(9,13)$，$\varphi=\widehat B=0$，原行仍可行，见[边界检验](../Tests/ACCComparison.lean#L67)。

<a id="acc-comparison"></a>

### 定理 4.4–4.5 在保守辅助障碍下的修正

一般自治高阶行的[比较条件](../ILeanSafeAutonomyCBF/Feasibility/Comparison.lean#L43)要求统一最大化输入 $\bar u$、$B(x)=H(x,\bar u)$、$\sigma>0$ 及 $\sigma L\le B$。在域内每个状态，`row` 对每个输入 $u$ 要求 $L_fL+L_gL\,u+\sigma L=H(x,u)+\varphi(x)$，`rate` 要求 $L_f\varphi+L_g\varphi\,\bar u\ge0$。例 4.4 取 $\bar u=-MD,\ \sigma=A$，有 $B-AL=r$。这些条件在[正速域](../Examples/ACCComparison.lean#L42)内由模型推出。

**点态行值与沿解导数。** FEAS-055 和 FEAS-056 只比较 [`cbfValue`](../ILeanSafeAutonomyCBF/CBF/Basic.lean#L38) 与 Lie 行的数值，未假设 $L,\varphi$ 可微。要把 $L_fh+L_gh\,u$ 写成沿实际解的经典导数 $\dot h$，须验证相应的可微性并代入实际输入。特别地，`rate` 只检验 $\bar u$，不能推出任意控制下 $\dot\varphi\ge0$。

| 证明目标 | 可调用的定理 | 必须区分的假设与结论 |
| --- | --- | --- |
| 定理 4.4 的沿解结论 | [FEAS-054](TheoremIndex.md#feas-054) | 只需缩放下界、最大化输入、留域解、保守初值与辅助行的比较条件。保持 $L\ge0$ 即可推出 $B\ge0$，从而每时刻有可行输入。见 [ACC 版本](../Examples/ACCComparison.lean#L103)。 |
| 选取一个共同输入 | [FEAS-055](TheoremIndex.md#feas-055) | $B,\varphi\ge0$ 且候选增益为非负半轴上的 K 类时，$\bar u$ 同时满足原行、候选行和辅助行。此处无需 $L\ge0$。 |
| 点态联合可行的精确条件 | [FEAS-056](TheoremIndex.md#feas-056) | 在速度上界成立的前提下，三行和力界联合可行当且仅当 $B\ge0$。见 [ACC 联合判据](../Examples/ACCComparison.lean#L90)。 |
| 实际执行与安全 | [FEAS-057](TheoremIndex.md#feas-057) | 要求 $L,\varphi$ 均为 $C^1$ 且初值非负。实际控制沿留域解共同执行原行和候选行，候选增益在负半轴非正，则两水平保持非负且辅助行成立。另有完整高阶初值和结构链时，[沿解保持车距](../Examples/ACCComparison.lean#L125)。 |
| 构造共同控制 | [FEAS-058](TheoremIndex.md#feas-058) | 要求 $L,\varphi$ 在域内各点可微、初值非负，候选增益在非负半轴为 K 类。给定恒用 $\bar u$ 的留域解，先由 $\dot\varphi\ge0$ 得 $\varphi\ge0$，再用 $\dot L=B-\sigma L+\varphi\ge0$。这给出整段共同控制，不预设它沿解已可行。 |

**存在时长。** [最大制动版本](../Examples/ACCComparison.lean#L145)针对给定正速解。[局部存在证明](../Examples/ACCComparison.lean#L169)从正速初值对光滑延拓使用局部常微分方程存在定理，再用连续性截取正速度闭区间。若完整高阶初值、$\widehat B(0)\ge0$ 与式 (4.35) 的初值条件成立，则存在某个 $T>0$ 及最大制动解，在 $[0,T]$ 上同时满足各行、速度上界和车距安全，见[局部制动定理](../Examples/ACCComparison.lean#L192)。$T$ 可以依赖初值，这里不保证预先指定的时长或制动到零速之后的行为。

<a id="acc-evidence"></a>

### 反例 66 与正例

下列检验采用自选有理参数，全部在正速域内。详见[完整参数、方程及时间表](Assumptions.md#acc-candidate-66)。

* **充分性和控制器量词。** [反例 66](../Tests/Counterexamples/ACCCandidate.lean#L209)从 $(8,16)$ 出发，恒定控制 $u=1$。它是整个候选安全集上的合法选择，$v=8<9$ 且 $\varphi=1/2$。原行的实际行值为 $1-7t$，精确可行裕度为 $6-7t$。所以实际控制在 $1/7$ 后失效，原行和[三行联合可行性](../Tests/ACCComparison.lean#L48)直到 $6/7$ 都成立，等号时[唯一可用力是 $-4$](../Tests/ACCComparison.lean#L57)。在 $t=1$ 时高阶交集仍满足，却没有任何可行力。这组数据[没有全交集上的有界输入 HOCBF 证书](../Tests/Counterexamples/ACCCandidate.lean#L194)，因而不能用来否定另行假设该全域证书的命题。
* **保守性。** 在 [$t=3/4$](../Tests/Counterexamples/ACCCandidate.lean#L177)，$\widehat B=-1/4$，$B=3/4$。保守判据会排除仍可行的状态。
* **同一初值可行。** [改用 $u=F_r(v)-2$](../Tests/ACCBraking.lean#L113)，整秒原行值至少为 $1$。该执行分别通过[下界版本](../Tests/ACCComparison.lean#L82)、[共同控制保持](../Tests/ACCComparison.lean#L94)与[精确裕度版本](../Tests/ACCComparison.lean#L165)的实际调用。另有[同一初值的局部最大制动解](../Tests/ACCComparison.lean#L147)。
* **必要性。** [从 $(10,21)$ 出发](../Tests/ACCBraking.lean#L137)，前半秒速度严格高于上界，仍能全程满足一秒内的原硬约束。候选行值非负与候选函数值非负是两个条件。候选初值为负时，前者不能保证后者。

### 本地验收与复用

* `lake build`、`lake build Checks`、路线检查与以 `1193d07` 为历史基线的 `lake test` 通过。公理审查覆盖 267 个模块、5,743 个声明（含自动生成项）。定理索引、总入口和[编号历史](TheoremHistory.tsv)覆盖 478 条主库公开定理和引理。新增 FEAS-054–058，模型专用的证明保留在示例和测试中。
* 内核重放覆盖主库 101 个模块（含总入口）、示例 37 个、测试 129 个与独立下游 9 个。补充局部制动解及实际调用后，分别单独重放最终版本的 `Examples.ACCComparison` 和 `Tests.ACCComparison`。
* [独立下游项目](../integration/Downstream/IntegralDemo/Comparison.lean#L45)从总入口调用五条新增定理。对 $B=y+1$、$L=y+1/4$、$\sigma=2$ 和 $y\le1/4$，证明严格下界，检验 $L<0$ 但联合可行的状态、固定极值输入轨迹和另一条平衡轨迹。见[复用步骤](LibraryUsage.md#acc-example44-demo)。

<a id="acc-certificate"></a>

#### P2-06 · 辅助障碍在哪些状态上有证书

原书印刷第 46–47 页（PDF 第 62–63 页）从式 (4.30) 的相对阶转向 CBF 约束。要判断这一步的适用范围，先分清三个问题。**相对阶**检验输入系数，**证书**检验每个安全点上的合法输入上确界和零水平集上的正则性，**共同执行**还要求一个输入同时通过多行。初审报告第 20 页用 $v-v_p$ 作为速度差。下文沿用本节及 Lean 的 $w=v_p-v$，并记 $B_c=\widehat B$。

下文固定 $p_1,p_2>0$。[受限证书](../ILeanSafeAutonomyCBF/CBF/Restricted.lean#L26)只缩小上确界与边界正则性的状态检验范围，仍要求障碍函数在整个状态空间上为 $C^1$，且增益满足原有 `IsClassKFor` 条件。域的非空性与轨迹是否留在域内需另外核验。

在正速域内，$r=F_r(v)/M$，$r'=(f_1+2f_2v)/M$，$A=p_1+p_2$，$P=p_1p_2$，$D=c_dg$。合法力区间为 $[-MD,Mc_ag]$。三者对照如下。

| 水平 | 数值 | 对力的系数 | 可据此判断 |
| --- | --- | --- | --- |
| 精确裕度 $B$ | $r+Aw+Pb+D$ | $(r'-A)/M$ | $B\ge0$ 等价于原行存在可行力。其相对阶可能退化。 |
| 保守水平 $B_c$ | $Aw+Pb+D$ | $-A/M$ | $B_c\ge0$ 推出 $B>0$。全域一阶仍可能在零水平集无解。 |
| 归一化水平 $L$ | $B_c/A$ | $-1/M$ | 匹配增益 $k=A$ 时，$\dot L+AL=H+\varphi$。 |

**精确裕度的相对阶与残差。** [正速邻域的求导](../Examples/ACCExactDegree.lean#L40)保留阻力项。对完全位于正速域的 $X$，[一阶相对阶成立](../Examples/ACCExactDegree.lean#L64)当且仅当 $X$ 非空且处处 $r'\ne A$。符号阻力在零速处发生跳跃，这里只对正速点使用局部光滑性。[邻域内恒等](../Examples/ACCExactDegree.lean#L75)还把结果传给库中 `highFeasibilityBarrier`。

若在式 (4.26) 中使用未缩放的精确 $B$，令 $R_B(u)=\dot B(u)+\alpha_F(B)-H(u)$。对同一状态和任意增益，[残差差值](../Examples/ACCExactDegree.lean#L84)为

$$
R_B(u_1)-R_B(u_2)=(r'-A+1)(u_1-u_2)/M.
$$

因力区间含两个不同合法值，残差[与力无关当且仅当](../Examples/ACCExactDegree.lean#L96) $r'-A=-1$。该条件只判断原尺度下的输入依赖性，尚未辨认状态项是否等于式 (4.34)。[反例 78](Assumptions.md#acc-degree-78)中 $r'=A$，即使乘固定比例也无法匹配。[式 (4.33) 的恒等式](../Examples/ACCCandidate.lean#L142)来自 $L$，继续适用。

**受限域与最强制动。** 记 $\varphi=D+(P/A)w$、$\rho(v)=r(v)+\varphi(v)$。对各自满足 `IsClassKFor` 的增益 $\alpha,\beta$，[归一化行](../Examples/ACCRestricted.lean#L29)与[原尺度行](../Examples/ACCRestricted.lean#L48)都在 $u=-MD$ 处取到最大值

$$
\max_u(\dot L+\alpha(L))=\rho(v)+\alpha(L),\qquad
\max_u(\dot B_c+\beta(B_c))=A\rho(v)+\beta(B_c).
$$

在 $B_c=L=0$ 上两项增益同时消失。[反例 77](Assumptions.md#acc-boundary-77)的 $\rho<0$ 排除了两种全域证书。另一方面，在正速域 $X$ 内，只要每个 $B_c\ge0$ 的点都有 $\rho\ge0$，最强制动就给出[两种受限证书](../Examples/ACCRestricted.lean#L86)。两个增益可以独立选择。

若 $X=\{(v,z)\mid v\in V,\ z\in\mathbb R\}$ 且 $V\subseteq(0,\infty)$，每个允许速度都可取 $z=l_0-(Aw+D)/P$ 使两水平为零。因此对 $h=L$ 和 $h=B_c$ 及其各自的指定增益 $\alpha_h$，分别有[充要条件](../Examples/ACCRestricted.lean#L108)

$$
\operatorname{IsCBFWithOn}(h,\alpha_h,X)\quad\Longleftrightarrow\quad
\forall v\in V,\ \rho(v)\ge0 .
$$

对另有限制车距的域，边界点可能被排除，不能直接沿用必要性。式 (4.35) 保证 $\varphi\ge0$，由 $r>0$ 得到[整条速度带上的证书](../Examples/ACCRestricted.lean#L146)。表 4.1 单位增益时，速度 $22$ 超过 $21.738$，但 $\rho=299/33000>0$。[扩大域检验](../Tests/ACCRestricted.lean#L77)表明辅助证书可覆盖这个额外速度，未声称此时满足候选初值。

**共同力与解段。** 在 $v>0,\ \varphi\ge0,\ B_c\ge0$ 下，[同一最强制动](../Examples/ACCRestricted.lean#L155)同时通过原高阶行、候选行和两条辅助行。候选增益需在非负半轴满足 K 类条件。表 4.1 取 $p_1=p_2=1$、$(v,z)=(21.738,21.772)$，此时 $b=11.772,\ \psi_1=3.924$，$B_c=L=\varphi=0$。[共同力](../Tests/ACCRestricted.lean#L46)为 $-6474.6$ N。[局部安全解](../Tests/ACCRestricted.lean#L59)另用两层初值、局部解存在性和已有保持证明。证书本身没有给出域不变性、任意反馈安全性或无限时域结论。[反例 66](Assumptions.md#acc-candidate-66)针对原高阶输出和控制选择，三项结论分开引用。

| 公开接口 | 作用 |
| --- | --- |
| [CBF-014](TheoremIndex.md#cbf-014) · [CBF-015](TheoremIndex.md#cbf-015) · [CBF-016](TheoremIndex.md#cbf-016) | 从全域限制到子域、继续缩域、全空间与定义 2.3 等价 |
| [CBF-017](TheoremIndex.md#cbf-017) | 用合法输入见证建立受限证书 |
| [CBF-018](TheoremIndex.md#cbf-018) · [CBF-019](TheoremIndex.md#cbf-019) | 任一边界行统一上界必须非负。严格负上界排除所有全域增益。 |

[整改记录](Chapter4Remediation.md#p2-06) · [调用方法与独立下游](LibraryUsage.md#acc-certificate)

<a id="acc-case"></a>

## 第 4.3 节 · ACC 的可行性条件

以 `v0.3.0` 为稳定基线，开发基线为 `edc824c`。核查原书印刷第 47–52 页，即 PDF 第 63–68 页。本节应用前述定理，没有新增编号定理。以下新增命题均按项目推导登记。图中数据用于定位待检验的主张，证明不读取曲线数值。参考[使用方式](LibraryUsage.md#acc-case)、[依赖](Architecture.md#acc-case)与[两组反例](Assumptions.md#acc-matrix-67)。

| 任务 | 原书位置 | 已核查的对象及边界 |
|---|---|---|
| 1 · 记号与范围 | 第 47–52 页 | 式 (4.2) 的阻力模型、式 (4.3) 的力界、式 (4.6) 的高阶行和式 (4.35) 的上界。速度为正时与光滑延拓一致。 |
| 2 · 参数 | 表 4.1 | [精确有理数](../Examples/ACCTable.lean)，增益来自图例或单独声明。 |
| 3 · 目标 | (4.36) | [固定状态下的常数移位](../Examples/ACCMatrix.lean#L79)及完整最优决策等价。另验[积分代价与逐点最优性](#acc-cost)。 |
| 4 · 输入行 | (4.3)、(4.36) | [两个版本](#acc-matrix)保留相同的跟踪、安全及候选行。 |
| 5 · 反例 67 | 项目检验 | [印刷版有决策、物理版无解](../Tests/Counterexamples/ACCMatrix.lean#L49)。 |
| 6 · 完整 QP | (4.36) | [同一个力与松弛量](../Examples/ACCQP.lean#L61)接入通用 HOCBF-QP。 |
| 7 · 可行与最优 | (4.36) | [硬区间、取到最小值及唯一性](#acc-optimum)。 |
| 8 · 增益和目标 | (4.37) | [兼容、有限时间触达、长期极限](#acc-target)及[最优执行的误差下界](#optimal-target)。 |
| 9 · 制动距离 | (4.38) 和第 52 页 | [等速退化、单行和联合可行性](#acc-stop)，以及[单行替换后的一步失效与两种修正](#stopping-hold)。 |
| 10 · 零阶保持 | 第 48–49 页 | [实际保持段、非阻塞、后继可行、反例 68](#acc-holds)。 |
| 11 · 案例核查 | 图 4.5–4.8 | [初值、增益、最优首步及比较范围](#acc-figures)。[核查三幅图的纵轴](#acc-units)。[整改后补证完整最优执行](#optimal-holds)。 |
| 12 · 入库 | 项目验收 | [主库索引、全量审查和独立下游](#acc-acceptance)。 |

<a id="acc-matrix"></a>

### 式 (4.36) 的输入符号、跟踪行与目标

取 $x=(v,z)$，决策为 $(u,\delta)$。记 $D=c_dg$、$r=F_r(v)/M$、$\rho=p_1p_2/(p_1+p_2)>0$、$\varphi=\rho(v_p-v)+D$、$C=r+(p_1+p_2)(v_p-v)+p_1p_2(z-l_0)$。$u$ 为力，真实加速度是 $u/M-r$。仍用 $v>0$ 的物理解释。

* **力界。** 原书第 48 页用同一方向的两个不等式，系数均为 $(1,0)$，右端分别为 $c_aMg$ 和 $-c_dMg$。[印刷版](../Examples/ACCMatrix.lean#L37)等价于 $u\le-c_dMg$。为符合第 35 页式 (4.3)，第二行须同时改成 $(-1,0)$ 和 $c_dMg$。[修正版](../Examples/ACCMatrix.lean#L41)恰给出 $-c_dMg\le u\le c_aMg$。本项目保留两个版本，不对原书求解程序作推断。
* **跟踪行。** 用 $V=(v-v_d)^2$ 得到[松弛下界](../Examples/ACCQP.lean#L53) $2(v-v_d)(u/M-r)+\epsilon(v-v_d)^2\le\delta$。这是速度误差的下降要求。仅靠它无法建立定义 2.4 对整个 $(v,z)$ 的正定下界，取 $v=v_d$ 且 $z\ne 0$ 即可看出。松弛量可自由取实数，无额外上界。
* **两条硬行。** 高阶行要求 $u/M\le C$。第 49 页的右端对应单位斜率，[候选行](../Examples/ACCQP.lean#L47)为 $\rho u/M\le\rho r+\varphi$。后一行约束候选函数的变化，和当前状态条件 $\varphi\ge0$ 分开检查。
* **可行性差异。** 正增益下印刷版的三类硬行都只提供上界，选取这些上界的最小值，再用松弛满足跟踪行，[任意状态均有印刷版决策](../Examples/ACCInterval.lean#L34)。[反例 67](Assumptions.md#acc-matrix-67)在 $(19,15.2)$ 取 $(-8000,300)$，印刷版通过而物理版不可能满足力界和高阶行。反过来，印刷版会[排除实际首步的最优正驱动力](../Tests/ACCQP.lean#L92)。

[原矩阵目标](../Examples/ACCMatrix.lean#L74)使用 $H=\mathrm{diag}(2/M^2,2p_{\rm acc})$ 和 $F=(-2F_r/M^2,0)^\top$。固定 $x$ 时有

$$
\tfrac{1}{2}(u,\delta) H (u,\delta)^\top + F^\top (u,\delta)^\top
+ (F_r/M)^2
= ((u-F_r)/M)^2+p_{\rm acc}\delta^2 .
$$

因此在同一物理可行集上，[两种最优决策谓词等价](../Examples/ACCMatrix.lean#L86)。随轨迹变化的 $F_r$ 不能当作时域优化中的公共常数。本证明也不把逐点最优性提升为全局轨迹最优性。

<a id="acc-cost"></a>

#### P2-09 · 一次 QP 的最优力是否也使整段加速度平方积分最小

**三个代价。** 原书第 36、47–49 页涉及纯加速度平方积分、松弛跟踪及矩阵 QP。记 $r(v)=F_r(v)/M$、$a=u/M-r(v)$。同一条轨迹上分别考虑
$$
J_a=\int_0^T a(t)^2\,dt,\qquad L=a^2+p_{\rm acc}\delta^2,\qquad
L_{\rm mat}=L-r(v)^2.
$$
$J_a$ 衡量整段的加速度平方。式 (4.36) 在采样点优化 $L_{\rm mat}$。在固定状态和同一可行集上，$L_{\rm mat}$ 与 $L$ 有[相同的最小点](../Examples/ACCCost.lean#L28)。从 $L$ 过渡到 $J_a$ 还涉及松弛项的取舍及优化时域的变化。

**共同可行域。** 按表 4.1 取 $(v_0,z_0)=(6,100)$、$v_p=13.89$、$v_d=24$、$M=1650$、$(p_1,p_2)=(1,2)$，$T=0.1$ 秒。使用物理力界 $[-6474.6,6474.6]$ N、高阶安全行、候选行及可松弛的速度跟踪行。两条轨迹均从相同初态开始并在整个闭区间执行恒力，均不要求终点达到目标速度。

[共同谓词](../Examples/ACCCostFlow.lean#L28)包含真实非线性动力学、正速度、安全域、候选条件和全段可行性。[所有合法恒力](../Examples/ACCCostFlow.lean#L53)均有整段解，每条这样的解均满足该谓词。取 $\delta(t)=2(v(t)-24)a(t)+10(v(t)-24)^2$ 可得到[连续松弛见证](../Tests/ACCCost.lean#L30)。恒力执行允许松弛随时间调整。$J_a$ 不收取松弛费，也没有终端罚项。

| 比较项 | 恒速执行 | 首步 QP 最优执行 |
| --- | --- | --- |
| 物理力 | $F_r(6)=39.1$ N | $6474.6$ N |
| 初始松弛 | $3240$ | $852387/275$ |
| 初始 QP 排序 | [任何可行松弛下均严格次优](../Tests/ACCCost.lean#L54) | [决策对唯一最优](../Tests/ACCCost.lean#L19) |
| 真实保持段 | [显式解](../Examples/ACCCostFlow.lean#L109) $v=6$，$z=100+7.89t$ | [解存在](../Examples/ACCCostFlow.lean#L128)，$a(0)=12871/3300$，全段 $a(t)\ge3.89$ |
| $J_a$ | [等于零](../Examples/ACCCost.lean#L69) | [至少为 $0.1\cdot3.89^2=1.51321$](../Examples/ACCCost.lean#L92) |

**反例 81。** [合并命题](../Tests/Counterexamples/ACCCost.lean#L42)包含两条执行的存在性和对每个起点最优决策、每条对应物理解的严格比较。实际加速度连续，平方可积。第一条执行达到非负积分的全局下界。对任一可行恒力，积分为零等价于全段 $a=0$，代入初值可得 $u=39.1$ N，反向由[全段零加速度判据](../Examples/ACCCostFlow.lean#L95)保证。因此[纯积分最优力唯一](../Examples/ACCCost.lean#L73)。这个唯一性结论限定在恒力类中。任何仍包含这两条执行且采用相同 $J_a$ 的更大可行类，都不能使最大推进这条执行成为最优。

**状态移项。** 对任一可行解和连续松弛，[积分恒等式](../Examples/ACCCost.lean#L105)为
$$
\int_0^T L_{\rm mat}\,dt=\int_0^T L\,dt-\int_0^T r(v(t))^2\,dt .
$$
最大推进的速度满足 $v(t)\ge6+3.89t$，所以其 $r(v)^2$ 在每个正时刻都较恒速执行严格大。[两个平移积分严格不同](../Examples/ACCCost.lean#L121)。这一事实排除了用同一个常数消项的理由。它本身并不证明两种带松弛的积分目标发生排序逆转。

**可复用条件。** 以下定理均为项目推广。令 $I(f)=\int_a^b f(t)\,dt$，$F_y,R_y$ 分别为可行轨迹 $y$ 的运行代价和平移项。

| 主库条目 | 用途 |
| --- | --- |
| [OCP-026](TheoremIndex.md#ocp-026) | 固定状态、共同可行集、与决策无关的加性常数保持最小点。 |
| [OCP-027](TheoremIndex.md#ocp-027) · [OCP-028](TheoremIndex.md#ocp-028) | 两条轨迹比较时保留各自的积分差。只要平移积分相同，即使函数不同也能保序。 |
| [OCP-029](TheoremIndex.md#ocp-029) | 给定可行 $x$，它最小化平移后积分当且仅当每个可行 $y$ 都满足 $I(R_y)-I(R_x)\le I(F_y)-I(F_x)$。 |
| [OCP-030](TheoremIndex.md#ocp-030) | 若逐时刻比较双方各自的轨迹且 $F_x(t)\le F_y(t)$ 对所有竞争者成立，则可推出积分最优。单个采样状态的输入比较缺少该前提。 |
| [OCP-031](TheoremIndex.md#ocp-031) · [OCP-032](TheoremIndex.md#ocp-032) | 验证连续信号的平方可积性与积分非负性，避免把不可积信号的默认积分值用作实际代价。 |
| [OCP-033](TheoremIndex.md#ocp-033) · [OCP-034](TheoremIndex.md#ocp-034) | 正时长下，连续信号平方积分为零当且仅当全段为零。初值非零即足以给出严格正性。 |

**独立下游。** [单积分器](../integration/Downstream/IntegralDemo/CostComparison.lean#L108)满足 $\dot x=u$，$x(0)=0$，$0\le u\le1$。在 $[0,1]$ 上按恒力比较，$\int_0^1(u^2-cx^2)\,dt=(1-c/3)u^2$。零输入保持最优当且仅当 $c\le3$。取 $c=4$ 时，$u=0,1$ 的积分从 $(0,1)$ 变成 $(0,-1/3)$，发生[严格逆序](../integration/Downstream/IntegralDemo/CostComparison.lean#L146)。[相同平移总量](../integration/Downstream/IntegralDemo/CostComparison.lean#L155)给出正例。以上用于检验通用定理，不另占 ACC 反例编号。

[反例登记](Assumptions.md#acc-cost-81) · [调用方法](LibraryUsage.md#acc-cost) · [整改记录](Chapter4Remediation.md#p2-09)

<a id="acc-optimum"></a>

### 式 (4.36) 的逐点充要条件和入库定理

[两条力上界合并](../Examples/ACCInterval.lean#L22)后，实际硬输入区间为

$$
[\ell,h]=[-MD,\ \min\{c_aMg,\ MC,\ M(\rho r+\varphi)/\rho\}].
$$

[逐点可行](../Examples/ACCInterval.lean#L48)当且仅当 $\ell\le h$，等价于最大制动同时满足两条硬行。这一判据不预设速度条件。在 $v>0$ 且 $\varphi\ge0$ 时，可再化为[精确裕度](../Examples/ACCQP.lean#L73) $C+D\ge0$。即便速度条件成立也不能省去这一步。

对于 $u\in[\ell,h]$、$\delta\ge au+b$、代价 $((u-r_0)/m)^2+w\delta^2$，主库新增以下五条通用结果。这里 $r_0$ 是力的参考值，ACC 取 $r_0=F_r(v)$。车辆模型专用推导保留在 `Examples`。

| 编号 | 核查结论 |
|---|---|
| [OPT-016](TheoremIndex.md#opt-016) | 有限仿射行的 QP 可行集是凸集，不要求目标正定。 |
| [OPT-017](TheoremIndex.md#opt-017) | 若完整决策唯一最优，松弛罚权必正。零权时增大松弛不改变代价。 |
| [OPT-018](TheoremIndex.md#opt-018) | 两个区间端点与一条软行可表示为三条仿射行，核对二次目标。 |
| [OPT-019](TheoremIndex.md#opt-019) | 非负罚权下，存在最优解当且仅当区间非空。先消去松弛，再用紧性，未假设完整决策集有界。 |
| [OPT-020](TheoremIndex.md#opt-020) | $m>0,w>0$ 时利用严格凸性证明最优决策唯一当且仅当区间非空，允许最优松弛为正。 |

[在 ACC 中](../Examples/ACCInterval.lean#L74)正增益下，存在唯一最优决策当且仅当罚权严格为正且物理 QP 可行。另行检验[单点区间、倒置区间、零罚权和非零松弛](../Tests/RelaxedInterval.lean)。这些结果不提供连续反馈选择的正则性。

<a id="acc-target"></a>

### 式 (4.37) · 允许、到达和长期跟踪

固定 $p_2=q>0$，设 $d=(v_d-v_p)q-D$。当 $d\le0$ 时任意 $p_1>0$ 都满足式 (4.37)。当 $d>0$ 时，[充要条件](../Examples/ACCGains.lean#L40)为 $p_1\le Dq/d$。表 4.1 中取 $q=1$ 得到锐界 $654/1031$。

1. **等号。** 目标等于速度上界时，从严格下方出发并连续执行单位增益候选行，候选函数保留严格正的指数下界。[任意有限时刻不能触达](../Tests/ACCTracking.lean#L42)。对实际分段恒力解，在采样初速为正、各段短于 1 秒、时钟发散且各采样点满足硬行时，利用阻力单调性仍有[严格上界](../Examples/ACCGains.lean#L131)。[周期 0.1 秒的实例](../Tests/ACCTracking.lean#L56)只在更新时检查硬行。
2. **连续补偿可行控制的有限触达。** 取 $(p_1,p_2)=(0.5,1)$，连续施加 $u=F_r(v)+1.5M$，从表中初态得到 $v=6+1.5t$、$z=100+7.89t-0.75t^2$。[12 秒时](../Tests/ACCTracking.lean#L120)达到 $(24,86.68)$，全段各时刻同一力均有可用松弛。这里使用连续补偿，不声称这是图 4.8 的采样最优轨迹。
3. **长期跟踪。** 若 $v(t)$ 收敛到严格高于前车速度的极限，则从某时刻起 $\dot z$ 有严格负的常数上界，与有限车距和长期安全矛盾。已分别证明[连续解](../Examples/ACCGains.lean#L143)及[采样拼接解](../Examples/ACCGains.lean#L182)的限制。后者只需在发散的采样时钟上保持车距下界，收敛指拼接速度在连续时间上的极限。

<a id="optimal-target"></a>

#### P2-07 · 速度上限允许目标，最优采样执行能否达到

原书印刷第 48–49、51 页（PDF 第 64–65、67 页），式 (4.36)–(4.37)、表 4.1 与图 4.8。初审报告第 16 页要求把有限前缀上的误差证明与整条执行的存在性分开。以下固定已校正输入下界的[物理 QP](#acc-matrix)，保留原高阶行、候选行、软跟踪行和表中权重。在 $t_n=0.1n$ 求完整最优决策 $(u_n,\delta_n)$，段内只保持力，速度和阻力继续按微分方程变化。

**1. 最优加速度上界。** 段首记 $e=24-v>0$，$a=(u-F_r(v))/M$。在同一状态去除目标中与决策无关的项，可将目标写为 $J=a^2+\delta^2$，软行等价于 $2ea+\delta\ge10e^2$。定义

$$
D=\frac{10e^2}{1+4e^2},\qquad A=2eD=\frac{20e^3}{1+4e^2}.
$$

此处 $D$ 只表示比较决策的松弛量。由 $2eA+D=10e^2$，对任意软行可行决策，

$$
J-(A^2+D^2)=(a-A)^2+(\delta-D)^2+2D(2ea+\delta-10e^2).
$$

假设最优加速度 $a^*>A$。比较力 $F_r(v)+MA$ 为正且小于原力，所以满足物理下界，并保留所有力上界。配合松弛量 $D$ 可行，且上式表明代价严格下降，矛盾。因此 [`accel_le_cubic`](../Examples/ACCOptimalRate.lean#L37) 给出 $a^*\le A$。由 $5e-A=5e/(1+4e^2)>0$ 还可知 $A<5e$。证明只在假设 $a^*>A$ 时构造比较输入，未假设无约束解总满足硬行。

**2. 从采样点到整个保持段。** 令 $s=t-t_i$，$e_i=24-v(t_i)$。若速度超过直线 $v(t_i)+A s$，则已高于段首速度，正速域内阻力单调增加。在同一恒力下，此时加速度至多为段首的 $a_i^*\le A$。用标量微分比较得到[段内下界](../Examples/ACCOptimalRate.lean#L80)

$$
e(t_i+s)\ge e_i-\frac{20e_i^3}{1+4e_i^2}s
\quad (0\le s\le0.1).
$$

在右端点，[单步递推](../Examples/ACCOptimalTarget.lean#L74)给出 $e_{i+1}\ge e_i(1+2e_i^2)/(1+4e_i^2)>e_i/2$。[几何下界](../Examples/ACCOptimalTarget.lean#L91)随即成立。

**3. 累加逆平方界。** 主库抽象为 $y\ge x-Lx^3s/(1+Kx^2)$，其中 $x>0$、$s,L\ge0$、$2Ls\le K$。令 $z=Lsx^2$。由分母 $1+Kx^2\ge1+2z$ 得到 $y\ge x(1+z)/(1+2z)>0$。利用 $(1+z)^2\ge1+2z$ 得

$$
\frac{1}{y^2}\le\frac{1}{x^2}+2Ls.
$$

逐段相加时，只累加已经执行的时长，最后一段可不完整。车辆取 $L=20,K=4$。对于[任意有限最优前缀](../Examples/ACCOptimalTarget.lean#L28)，只假设两级增益为正、$0<v(0)<24$、每段全程正速、段首最优及真实恒力解。由归纳恢复各段首误差正性，无需先给出 $v(t)<24$。对 $0\le t\le t_N$，[得到](../Examples/ACCOptimalTarget.lean#L68)

$$
e(t)\ge\frac{1}{\sqrt{1/e(0)^2+40t}}>0 .
$$

前 $N$ 段只需 $i<N$ 的决策，终点无需再解一次 QP。[零段检验](../Tests/ACCOptimalPrefix.lean#L19)允许任意决策数据。[单段正例](../Tests/ACCOptimalPrefix.lean#L26)取 $(p_1,p_2)=(1/4,1)$，超出 P1-03 的整条执行增益范围，直接构造真实解并保留所有后续决策的自由度。

**4. 代入表 4.1。** 对 $1/2\le p_1\le4,\ 1\le p_2\le4$ 的固定增益，[P1-03](#optimal-holds)已证明执行存在和所有执行保持正速。[`Run.toPrefix`](../Examples/ACCOptimalTarget.lean#L104)将任意一条这样的执行限制到前 $N$ 段。因 $e(0)=18$，[任意时刻](../Examples/ACCOptimalTarget.lean#L133)及[整个闭区间](../Examples/ACCOptimalTarget.lean#L123)分别满足

$$
e(t)\ge\frac{1}{\sqrt{1/324+40t}},\qquad
\forall t\in[0,0.1N],\quad e(t)\ge\frac{1}{\sqrt{1/324+4N}}.
$$

在采样点仍保留 [`Run.error`](../Examples/ACCOptimalExecution.lean#L183) 的 $18\cdot 2^{-n}$ 下界。两个下界可取较大者。首步几何界为 $9$，逆平方界不足 $0.5$。在采样点比较两个正数的平方，逆平方估计严格更大恰好等价于 $4^n>1+1296n$。代入 $n=0,\ldots,7$ 可知首次严格改进在 $n=7$。此后左侧每步扩大为四倍，右侧每步只增加 $1296$，故该改进保持。见[同时取两界的调用](LibraryUsage.md#optimal-target)。两者都不能推出误差趋于零。

| 同一执行上的闭区间 | 逐时刻保证，单位为 m/s |
| --- | --- |
| $[0,12]$ | $24-v(t)>0.045$ |
| $[0,30]$ | $24-v(t)>0.028$ |
| $[0,60]$ | $24-v(t)>0.020$ |

[五组增益](../Tests/ACCOptimalTarget.lean#L64)及[临界增益](../Tests/ACCOptimalTarget.lean#L75)均同时验证执行存在、所有执行的上述下界和长期限制。若某时刻 $e(t)\le\varepsilon$，则[必要条件](../Examples/ACCOptimalTarget.lean#L143)为 $40t\ge1/\varepsilon^2-1/324$。特别地，[采样点误差不超过 0.01 m/s](../Tests/ACCOptimalTarget.lean#L83)要求 $n\ge2500$，即采样时刻至少为 250 秒。该整数界只适用于采样点，亦不保证此后进入容差带。

**5. 图 4.8 的量词。** 取 $(1/2,1)$。速度上限严格高于目标，连续补偿力可在 12 秒达到目标，但每次取物理 QP 精确最优解并保持 0.1 秒的执行均不能在有限时间达到目标。[反例 79](Assumptions.md#optimal-target-79)将两种执行及其首力放在同一命题中。该结论针对实数等号。图线接近、显示舍入、以某种容差判定到达或数值算法的实际误差，需要另有依据。长期不可能安全收敛到 24 的结论来自[车距动力学](../Tests/ACCOptimalTarget.lean#L42)。

| 主库接口 | 用途 |
| --- | --- |
| [SD-035](TheoremIndex.md#sd-035) · [SD-036](TheoremIndex.md#sd-036) | 单段正性与逆平方界、恢复误差下界 |
| [SD-037](TheoremIndex.md#sd-037) · [SD-038](TheoremIndex.md#sd-038) | 有限前缀累加、任意时刻下界 |
| [SD-039](TheoremIndex.md#sd-039) · [SD-040](TheoremIndex.md#sd-040) | 闭时域统一下界、容差所需时间的必要条件 |

[整改记录](Chapter4Remediation.md#p2-07) · [调用及独立下游](LibraryUsage.md#optimal-target)

<a id="acc-stop"></a>

### 式 (4.38) · 等速退化与制动距离行

按印刷式保留平方项，在车距增大时也不截断。令 $w_v=v_p-v$、$B_s=z-l_0-w_v^2/(2D)$。对物理输入，$L_g B_s=w_v/(MD)$，故[一阶相对阶](../Examples/ACCStopping.lean#L71)要求非空区域避开等速点。$(v_p,l_0)$ 违反本库定义 2.3 对边界输入系数的非零要求，此处 [CBF 行仍允许全部合法力](../Tests/ACCStopping.lean#L52)。

原书取斜率 $k=2$。[制动距离行值](../Examples/ACCStopping.lean#L86)为 $w_v(D+u/M-r)/D+k B_s$。按 $w_v$ 的符号选力区间的相应端点即得[精确判据](../Examples/ACCStopping.lean#L121)。同时保留高阶行时，应先用式 (4.6) 截短物理力区间，再[检验公共输入](../Examples/ACCStopping.lean#L127)。

在表 4.1 参数、$v>0$ 且 $B_s\ge0$ 时，[单独的制动距离行总与物理力界相容](../Tests/ACCStopping.lean#L32)。追近时可制动，拉开时可用不超过推进上限的阻力补偿。取图 4.8 的增益并另加原高阶行，联合可行等价于原高阶精确裕度非负。两组[自选诊断状态](../Tests/ACCStopping.lean#L63)说明差别。$(24,31)$ 的制动距离行可满足，原高阶行已不可行。$(24,20)$ 仍满足基本车距，但 $B_s<0$，制动距离行本身与力界冲突。要解释图中失效，需取得当时状态、实际硬行集合及求解记录。

<a id="stopping-hold"></a>

#### P2-08 · 从制动距离集内出发，下一步为何会无解

[初审报告第 21 页](第4章_可行性保证理论库只读审查报告_5d70dc5.pdf)给出的候选已验证为[反例 80](Assumptions.md#stopping-hold-80)。这里令 $w=v-v_p=-w_v$，正号表示追近。记 $b=z-l_0$、$D=c_dg=3.924$、$S=B_s=b-w^2/(2D)$。表 4.1 的前车速度恒定，故 $\dot b=-w$，$\dot w=a$。

**起点的决策。** [制动距离 QP](../Examples/ACCStoppingQP.lean#L24) 保留表 4.1 的力限幅、松弛跟踪约束和 $a^2+\delta^2$ 目标。安全硬行只有 $R(u)=-w(D+a)/D+2S\ge0$。可行力集是[允许为空的闭区间](../Examples/ACCStoppingQP.lean#L55)，可行等价于[存在唯一最优决策](../Examples/ACCStoppingQP.lean#L75)。由于松弛只作用于跟踪，制动行冲突时不能靠增大松弛恢复可行。

自选初态 $(v,z)=(13.90,10.025)$，故 $w_0=0.01$，$b_0=0.025$，$S_0>0$。最大推进力 $U=6474.6$ N 使 [行值严格大于 0.03](../Examples/ACCStoppingQP.lean#L91)。此时松弛须满足 $\delta\ge1020.1-20.2a$。记 $a_U=a(U)<4$，$\delta_U=1020.1-20.2a_U>0$。任意可行力均有 $a\le a_U$，因此

$$
\begin{aligned}
a^2+\delta^2-a_U^2-\delta_U^2
&=(a_U-a)^2+(\delta-\delta_U)^2+2\delta_U(\delta-\delta_U)-2a_U(a_U-a)\\
&\ge (a_U-a)^2+(\delta-\delta_U)^2+2(20.2\delta_U-a_U)(a_U-a)\ge0 .
\end{aligned}
$$

这证明 [$(U,\delta_U)$ 最优](../Examples/ACCStoppingQP.lean#L101)。若保留原式 (4.6) 且增益为 $(1/2,1)$，起点还须满足 [$a\le-0.0025$](../Examples/ACCStoppingQP.lean#L128)。最大推进由此被排除，零力则同时满足两行。这个对照也说明为何不能将反例外推到带高阶行的模型。

**实际保持与终点。** 固定 $u=U$，阻力随速度变化。[整段解存在](../Examples/ACCStoppingFlow.lean#L31)。对每条这样的解，$0\le t\le0.1$ 时有 $13.90\le v\le14.30$ 和 $3.8\le a\le4$。两次使用导数比较得[整段界](../Examples/ACCStoppingFlow.lean#L85)

$$
0.01+3.8t\le w(t)\le0.01+4t,\qquad
0.025-0.01t-2t^2\le b(t)\le0.025-0.01t-1.9t^2.
$$

由此 $b(t)\ge0.004$ 米。终点 $0.39\le w\le0.41$，$0.004\le b\le0.005$，单位质量阻力 $r<0.08$。因此 $S\le0.005-0.39^2/7.848<-0.014$。下次决策可在整个物理力区间重新选力，但 $D+u/M\ge0$，故

$$
R(u)=-\frac{w}{D}\left(D+\frac uM-r\right)+2S
\le\frac{wr}{D}+2S<\frac{0.41\cdot0.08}{3.924}-0.028<-0.019 .
$$

[所有合法力均失败](../Tests/Counterexamples/ACCStoppingHold.lean#L34)，包括最大制动。这里同时证明了正净间距与后继 QP 无解，两者可以共存。前述正速度域上的点态相容性定理仍成立，因为终点已离开 $S\ge0$ 的集合。

**保持前可检查的充分条件。** 给定区间 $[s,s+h]$、$D>0$ 和全段 $\lvert\dot w\rvert\le C$，令 $q=\lvert w(s)\rvert$。以下四条均为项目推广。

| 公开结果 | 数学作用 |
| --- | --- |
| [SD-041](TheoremIndex.md#sd-041) | $\lvert w(s+\tau)\rvert\le q+C\tau$，允许闭合速度变号。 |
| [SD-042](TheoremIndex.md#sd-042) | 仅用 $\dot w\le C$ 就有 $b(s+\tau)\ge b(s)-w(s)\tau-C\tau^2/2$。 |
| [SD-043](TheoremIndex.md#sd-043) | 若 $G=qh+Ch^2/2+(q+Ch)^2/(2D)\le b(s)$，则整段 $S\ge0$，包含右端点。 |
| [SD-044](TheoremIndex.md#sd-044) | 初始 $w(s)\ge0$ 且要求对全部允许的标量轨迹成立时，上式亦必要。取恒定 $\dot w=C$ 的轨迹在终点取等。 |

[车辆上的应用](../Examples/ACCStoppingHold.lean#L40)还使用实际恒力解和全段正速度，将 $S\ge0$ 转成每个状态可重新求解且最优决策唯一。给定车辆未必能实现最坏的恒定加速度，故必要性不能直接移植。初始远离时，绝对值条件也可能过强，见[独立下游](../integration/Downstream/IntegralDemo/StoppingMargin.lean#L109)。

| 同一起点的执行 | 所需净间距 $G$ 与初值 0.025 米的比较 | 结果 |
| --- | --- | --- |
| 最大推进，保持 0.1 秒 | $C=4$ 时 $G\approx0.04242>0.025$ | [真实转移](../Tests/Counterexamples/ACCStoppingHold.lean#L59)证明终点无解。单凭条件不成立无法得出此结论。 |
| 最大推进，保持 0.05 秒 | $C=4$ 时 $G\approx0.01112<0.025$ | [前半段](../Tests/ACCStoppingHold.lean#L30)全程可以重新求解，保留起点最优性。 |
| 恒力抵消初速下的阻力，保持 0.1 秒 | 速度恒定，$C=0$ 时 $G\approx0.00101<0.025$ | [显式解](../Tests/ACCStoppingHold.lean#L64)全程满足硬行。该力在起点非最优。取较松的 $C=4$ 无法通过间距检查。 |

表中 $G$ 为近似显示，[Lean 比较](../Tests/ACCStoppingHold.lean#L24)使用精确有理数。这些结果保证了给定一段上的性质。多段执行仍需在各段建立相应界与初始条件。区分保持段内可以另选输入和同一输入始终满足导数约束，见[使用指南](LibraryUsage.md#stopping-hold)。图 4.8 具体失效时的状态、采用的行和求解记录仍未给出。

<a id="acc-holds"></a>

### 采样控制 · 从当前力到可执行的后继

只保持控制力，后续可行性允许重新选取松弛和控制力。令采样周期为 $\Delta>0$，初始力为 $u$。取 $d>|(u-F_r(v))/M|$，并要求 $v_-=v-d\Delta>0$。置

$$
v_+=v+d\Delta,\qquad z_-=z-\Delta\max(0,v_+-v_p).
$$

* **保持解与包络。** [速度比较](../Examples/ACCHoldBounds.lean#L45)只需向量场在区间内与原模型相同。将速度参数投影到紧区间 $[v_-,v_+]$，截断场全局 Lipschitz。用全局存在性和边界比较得到[整段原方程的解](../Examples/ACCHoldExistence.lean#L25)。任意给定的原方程解也满足[同一包络](../Examples/ACCHoldBounds.lean#L95)，即速度在该区间内且车距不低于 $z_-$。
* **可计算的充分条件。** [`HoldCheck`](../Examples/ACCSampled.lean#L27)要求力合法，并在两条硬行右端用 $F_r(v_-)$、$v_p-v_+$ 和 $z_--l_0$ 分别作下界。两行通过即可证明[该力在整个闭段上满足硬约束](../Examples/ACCSampled.lean#L40)。若初始两层高阶条件和 $\varphi\ge0$ 也成立，[全段保持正速、安全、候选值非负及 QP 可行](../Examples/ACCSampled.lean#L63)。分开取最坏值可能保守。
* **定义 4.1。** 对所选运行域内每个符合初值条件的可行状态，要求选力集合非空，且每个获准输入都通过上述检查。[递归定理](../Examples/ACCHoldExistence.lean#L74)给出至少一个实际后继，且所有允许后继可行。较小运行域若要反复应用，还须证明留在该域。另有[任意有限前缀](../Examples/ACCSampled.lean#L112)的拼接证明，要求各段按条件通过检查并在端点相接。
* **正例。** 表中初态、$p_1,p_2>0$ 且 $p_1+p_2\ge1$ 时，[唯一首步最优解](../Tests/ACCQP.lean#L65)为 $(6474.6,852387/275)$，以 $d=4$ [验证 0.1 秒的真实解及后继唯一最优解的存在](../Tests/ACCFirstHold.lean#L41)。这也给出[单初态域的一步定义 4.1](../Tests/ACCFirstHold.lean#L68)。另取 $(1,2)$ 和 $u=39.1$ N，得到 $v=6,z=100+7.89t$。在 $v=6,z\ge100$ 域内该非最优策略[非阻塞且留域](../Tests/ACCSampled.lean#L78)，有[任意步可行](../Tests/ACCSampled.lean#L124)及[全时域安全](../Tests/ACCSampled.lean#L152)。
* **反例 68。** 对自选初态 $(14.69,10.2)$ 和增益 $(8,8)$，[当前唯一最优解](Assumptions.md#acc-hold-68)在保持期间始终满足候选行，原物理 QP 却在约 0.07815 秒后失去可行性。故须额外证明后继性质。上述充分条件并非唯一的修正方法。

<a id="optimal-holds"></a>

### P1-03 · 从逐点最优到整条采样执行

**结论。** 固定[表 4.1](../Examples/ACCTable.lean#L16)的数据、初态 $(6,100)$、采样周期 $0.1$ 秒、目标速度 $24$、跟踪增益 $10$、松弛罚权 $1$。取[修正力界并包含候选行的物理 QP](../Examples/ACCOptimalForce.lean#L23)，每次在实际状态重新求最优对 $(u,\delta)$，仅保持力 $u$。对 $1/2\le p=p_1\le4$、$1\le q=p_2\le4$，存在这样的无限采样执行。任意这样的执行在每个采样点都可继续，在任意 $t\ge0$ 保持车距与高阶安全，且若此时重新求解，QP 有唯一最优决策。

[反例 71](Assumptions.md#hold-conservative-71)说明，即使保持力全程最优，速率包络也可能拒绝它。因此证明从实际恒力微分方程出发。记 $s=p+q$、$w=v_p-v$、$b=z-10$、$\psi=w+pb$、$D=3.924$、$r(v)=F_r(v)/M$。用 $\varphi=D+(pq/s)w$ 表示候选值，用 $B=D+r(v)+sw+pqb$ 表示施加最大制动力时高阶行的裕度。

[运行域](../Examples/ACCOptimalExecution.lean#L35)要求 $6\le v<24$ 且 $b,\psi,\varphi,B$ 均非负。初态满足这些条件。由 $\varphi\ge0$ 得到候选速度界，此时 $B\ge0$ 恰能保证两条硬行与力界有公共输入。正罚权再给出[完整决策的唯一最优性](../Examples/ACCOptimalExecution.lean#L67)。

1. **最优力。** 令 $a=u/M-r(v)$，下标 $0$ 表示本段起点。由物理力界有 $|a_0|<5$。[最优性](../Examples/ACCOptimalForce.lean#L46)给出 $a_0\le5(24-v_0)$，且 $v_0\le v_p$ 时 $a_0\ge0$。后一个条件在制动时提供了阻力下界。
2. **恒力流。** 在 $0\le\tau\le0.1$ 内，先由粗速度界确保运动分支有效，再用 $a'=-r'(v)a$ 与 $0\le r'(v)\le0.011$。[加速度估计](../Examples/ACCOptimalFlow.lean#L103)为加速时 $0\le a\le a_0$，制动时 $a_0\le a\le0.9989a_0$。由此及采样点的候选行得[速度与候选值保持](../Examples/ACCOptimalSpeed.lean#L27)，并有 $24-v(\tau)\ge(24-v_0)/2$。
3. **两层安全。** 初始高阶行给出 $\psi'_0\ge-4\psi_0$，且 $a_0\le8\psi_0$。代入 $\psi''=-(p-r')a$ 得 $\psi''\ge-32\psi_0$。两次比较得到[全段下界](../Examples/ACCOptimalLevels.lean#L62) $\psi(\tau)\ge(1-4\tau-16\tau^2)\psi_0\ge0.44\psi_0$。由 $b'=\psi-pb$ 推出 $z\ge10$。
4. **重新求解。** $B'=-(s-r')a+pqw$，且 $pqw\ge-sD$。加速或匀速时取 $c=s$，制动时取 $c=(s-0.011)\cdot0.9989$。记 $r_0=r(v_0)$。采样点高阶行和物理力界给出 $B_0\ge D+r_0+a_0\ge0$。由[裕度估计](../Examples/ACCOptimalMargin.lean#L119)得到

$$
B(\tau)\ \ge\ (1-c\tau)(D+r_0+a_0)+\tau\big[c(D+r_0)-sD\big]\ \ge\ 0.
$$

这里 $c\le s\le8$，制动时 $v_0>v_p$，因而 $r_0\ge0.071$。配合 $s\ge1.5$ 可保证方括号非负。这个下界允许下一步更换控制力，无需假设旧力在整段继续满足两条导数行。

**闭合递推。** [单段定理](../Examples/ACCOptimalExecution.lean#L72)覆盖任意实际解与闭段两端。[存在后继](../Examples/ACCOptimalExecution.lean#L98)和[任意后继留域](../Examples/ACCOptimalExecution.lean#L92)分别处理存在量词和全称量词，合成[定义 4.1 的运行域版本](../Examples/ACCOptimalExecution.lean#L107)。运行域已包含候选值与精确裕度，故这里没有从单独的候选值非负推出一切。

**完整执行。** 主库新增 [SD-029](TheoremIndex.md#sd-029)，从每段真实解及后继留域构造一条首尾相接的执行。[存在性证明](../Examples/ACCOptimalExecution.lean#L138)把局部解平移到实际时钟。[执行定义](../Examples/ACCOptimalExecution.lean#L119)只指定初态、合法保持和逐次最优，未预设安全性。由归纳、周期时钟发散及拼接定理得[每次决策的唯一性](../Examples/ACCOptimalExecution.lean#L166)和[所有时刻的安全性](../Examples/ACCOptimalExecution.lean#L174)。

[五组调用](../Tests/ACCOptimalExecution.lean#L63)分别实例化 $(1,1),(1,2),(2,2),(4,4),(1/2,1)$。每组在同一条执行上检验首个最优对、$[0,30]$ 与 $[0,60]$ 的所有时刻以及第 300、600 次更新。该结论限于给定物理模型与固定增益，不覆盖去掉候选行、替换为制动距离行、近似求解或积分代价最优性。数值曲线和实际求解日志另需数据。

<a id="acc-figures"></a>

### 图 4.5–4.8 · 与实际证明逐项对照

| 图 | 已验证 | 结论范围 |
|---|---|---|
| 4.5 | $(1,2)$ 的速度界为 19.776。$(20,100)$ [超界时仍有唯一最优解](../Tests/ACCQP.lean#L82)。$(24,100)$ [增加候选行后变为不可行](../Tests/ACCVariants.lean#L67)。 | 超速不能单独诊断原行不可行。自选状态不代表图中采样点。 |
| 4.6 | $(1,1),(1,2),(2,2),(4,4)$ 的[速度界](../Tests/ACCTracking.lean#L29)分别为 21.738、19.776、17.814、15.852 m/s。在速度界内，[有无候选行的逐点可行性等价](../Tests/ACCVariants.lean#L40)，但在 $(19,100)$ 时[允许的力集合可以变小](../Tests/ACCVariants.lean#L47)。 | 加一行不能修复同一状态的空可行集。对未来状态的作用取决于实际决策。 |
| 4.7 | 高阶交集在有证书的实际保持段上保持；反例 68 的两层值在 QP 失效时仍为正。 | 两层值非负不能替代输入可行性或全域不变性证明。 |
| 4.8 | $(0.5,1)$ 的上界为 25.662 m/s。连续补偿可触达目标，[最优采样控制却不能精确触达](#optimal-target)。另验长期限制和[单独制动距离行的失效路径](#stopping-hold)。 | [五组初始决策](../Tests/ACCQP.lean#L72)和[30、60 秒全程保证](../Tests/ACCOptimalExecution.lean#L63)均已验证。限于带候选行的物理模型，未复现曲线或推断其他控制器的失效原因。[纵轴尺度仍待原始资料确认](#acc-units)。 |

<a id="acc-units"></a>

### P3-02 · 图 4.8 的纵轴与 ACC 输入换算

**读图结论。** 图 4.8 下图的两条虚线约在 $\pm0.4$，与表 4.1 的无量纲系数相符。若按图中 $c_a g,-c_d g$ 的标注及式 (4.28) 解释，界线应在 $\pm3.924$。仅凭印刷图无法确定绘图程序究竟使用了哪种缩放。

#### 用同一个物理输入换算

原书印刷第 35、46、48–51 页（PDF 第 51、62、64–67 页）。式 (4.2) 的输入 $u$ 是力。记 $r(v)=F_r(v)/M$。质量 $M>0$，重力加速度 $g>0$。对同一个 $u$ 依次除以正数，不等号方向保持不变，两端都允许取等。制动和推进系数可以不同。

$$
\begin{aligned}
-c_d Mg\le u\le c_a Mg
&\iff -c_d g\le u/M\le c_a g\\
&\iff -c_d\le u/(Mg)\le c_a\\
&\iff -c_d g-r(v)\le a(v,u)\le c_a g-r(v).
\end{aligned}
$$

前三种写法对应[力界与式 (4.28)](../Examples/ACCMargin.lean#L29)、[两种归一化的直接等价](../Examples/ACCUnits.lean#L44)和[重力归一化判据](../Examples/ACCUnits.lean#L50)。最后一种写法使用 $a(v,u)=(u-F_r(v))/M$，[上下限同时减去单位质量阻力](../Examples/ACCUnits.lean#L88)。在 $v>0$ 时，模型的[速度导数](../Examples/ACCResistance.lean#L116)等于该实际加速度，[严格小于](../Examples/ACCUnits.lean#L82) $u/M$。零速处需区分符号阻力和正速度分支的光滑延拓。

给定读数 $s$，按三种定义反算的力依次为 $Ms$、$Mgs$、$Ms+F_r(v)$。将这些力代回，得到[单位质量驱动力](../Examples/ACCUnits.lean#L55)、[重力倍数](../Examples/ACCUnits.lean#L66)和[实际加速度](../Examples/ACCUnits.lean#L96)的完整取值区间，每个区间内的值均有力界内的原像。这里只考虑执行器限幅。加入安全行和跟踪行后，允许决策还要满足相应的约束。

式 (4.36) 的决策仍为 $(u,\delta)$。对任意松弛，已验证[校正后的物理输入块](../Tests/ACCUnits.lean#L21)与前两种归一化判据分别等价。印刷版下界行的符号问题见[反例 67](Assumptions.md#acc-matrix-67)。正比例换算保留不等号方向，不能消除该符号问题。这里保持 QP、代价与所执行的物理力不变。

#### 表 4.1 的精确界值

取 $M=1650$ kg、$g=9.81$ m/s²、$c_a=c_d=0.4$。在 $v=6$ m/s 时，$F_r(6)=0.1+5\cdot6+0.25\cdot6^2=39.1$ N。下表给出仅受力界限制的范围。

| 量 | 允许的最小值 | 允许的最大值 | 单位 |
|---|---:|---:|---|
| 驱动力 $u$ | $-6474.6$ | $6474.6$ | N |
| 单位质量驱动力 $u/M$ | $-3.924$ | $3.924$ | m/s² |
| 重力归一化驱动力 $u/(Mg)$ | $-0.4$ | $0.4$ | 无量纲 |
| 初速处实际加速度 $a(6,u)$ | $-65137/16500\approx-3.947697$ | $12871/3300\approx3.900303$ | m/s² |

[前三个范围](../Tests/ACCUnits.lean#L29)和[实际加速度范围](../Tests/ACCUnits.lean#L42)均用有理数精确验证。对任意合法或越界的力均可调用[初速判据](../Tests/ACCUnits.lean#L49)。见[四个误判反例和阻力补偿正例](Assumptions.md#acc-unit-checks)。

#### 从图面可以核对到哪一步

图 4.5、4.6、4.8 下图的纵轴均用 $u(t)$、$M$ 和加速度单位标记，上下虚线标为 $c_ag$ 和 $-c_dg$。用 PDF 内嵌位图的刻度做线性插值。下表按每张原始位图从顶向下、首行为 0 计数，位置取近似值。用虚线间距的一半除以每单位像素数即可估计对称限幅的大小。

| 原图 | 刻度与标定 | 上、下虚线所在行 | 估读幅值 |
|---|---|---|---:|
| 4.5（532 × 369） | $2$ 与 $-2$ 约在 202.5、266.5 行，每单位 16 像素 | 171.5、297.5 | 约 3.94 |
| 4.6（532 × 501） | $0$ 与 $-5$ 约在 278.5、324.5 行，每单位 9.2 像素 | 242.5、314.5 | 约 3.91 |
| 4.8（532 × 341） | $0.5$ 与 $-0.5$ 约在 174、300 行，每单位 126 像素 | 186.5、287.5 | 约 0.40 |

前两幅图的读数精度与 $3.924$ 相容。图 4.8 的零线约在第 237 行，纵轴显示范围只有 $[-0.5,0.5]$。若沿用 $u/M$，两条物理界线均应超出该范围。若采用 $u/(Mg)$，则应标明无量纲，界线应写成 $c_a$ 与 $-c_d$。这些读数来自图像，受线宽与分辨率影响。

**用首步最优力交叉检查。** 图 4.8 中带可行性约束的分支取 $(p_1,p_2)=(1/2,1)$。在表中初态，[唯一首步最优决策](../Tests/ACCQP.lean#L65)的力取上界。[同一决策的三个预测值](../Tests/ACCUnits.lean#L70)为 $3.924$、$0.4$、$12871/3300$。选取 $[0.39,0.41]$ 作为粗略的读数比较区间，[只有重力倍数落在其中](../Tests/ACCUnits.lean#L88)。该区间由项目选取，用来检验区分度，不代表原书给出了误差范围。

反过来，若假定一个读数精确为 $0.4$，[按三种尺度解出的力](../Tests/ACCUnits.lean#L79)分别为 $660$ N、$6474.6$ N、$699.1$ N。仅第二个值等于模型的首步最优力。要确认图中实际使用的变量，还需原始数据、绘图代码或作者说明。上述对照不能确定红线所用控制器、具体失效状态或求解器结果。参阅[调用示例](LibraryUsage.md#acc-units)和[验收记录](Chapter4Remediation.md#p3-02)。

<a id="acc-acceptance"></a>

### 本地验收及复用

[独立下游](../integration/Downstream/IntegralDemo/RelaxedInterval.lean#L27)只从主库总入口复用五条新增定理，验证一个实际需要正松弛的唯一最优解。`lake build`、`lake build Checks`、以 `edc824c` 为历史基线的 `lake test` 及路线检查通过。审计覆盖 286 个模块和 6,163 个声明（含自动生成项），483 条主库公开定理与引理均通过总入口、索引和编号历史检查。本节完成时第 4 章路线为 3/3，后续工作见[审查整改](Chapter4Remediation.md)。

`leanchecker` 重放主库 102 个模块（含总入口）、46 个示例模块、138 个测试模块及 10 个独立下游模块，逐项与源码清单一致。对反例 67–68、最优性、保持解、速度跟踪、制动距离等 17 条声明单独复查公理，仅用到 `propext`、`Classical.choice` 和 `Quot.sound`。使用指南中的区间 QP 调用片段也已独立编译。

### 维护

每次更新须同时核对原书页码、量词、索引及源码链接。分别记录严格正权、指定初值保持、共同输入、整段轨迹与允许后继的可行性。独立下游在同一单积分器上调用[罚权存在定理及裕度判据](../integration/Downstream/IntegralDemo/Penalty.lean)和[一阶可行性定理](../integration/Downstream/IntegralDemo/Feasibility.lean)，并在二阶系统上调用[高阶可行性定理](../integration/Downstream/IntegralDemo/HighOrder.lean)与[保守辅助障碍比较定理](../integration/Downstream/IntegralDemo/Comparison.lean)。

# 数学假设与反例清单

[反例 179 · 正阶切换](#positive-degree-179) · [反例 180 · 最高阶输入受限](#recovery-authority-180) · [分段恢复的补充条件](Chapter8Coverage.md#finite8232)

[反例 176 · 渐近逼近](#recovery-rate-176) · [反例 177 · 扰动抵消](#recovery-noise-177) · [反例 178 · 最优值不取到](#recovery-attainment-178) · [一阶恢复](Chapter8Coverage.md#deadline8231)

[反例 174 · 首个最优输入的保持](#ocbf-hold-174) · [反例 175 · 逐时最优和积分最优](#ocbf-cost-175) · [联合控制器](Chapter8Coverage.md#rows8223)

[反例 172 · 标称行与真实安全](#hard-noise-172) · [反例 173 · 二阶低层扰动](#lower-noise-173) · [硬约束核查](Chapter8Coverage.md#hard8222)

[反例 171 · 冻结参考会误判跟踪误差](#frozen-target-171) · [式 (8.23) 完整导数](Chapter8Coverage.md#moving822)

[反例 170 · 逐时极小与终时局部最优仍不足](#stationarity-170) · [第 8.2.1 节必要条件](Chapter8Coverage.md#stationarity)

[反例 169 · 自由终止时间与代价反序](#free-normalization-169) · [第 8.1 节归一化条件](Chapter8Coverage.md#normalization)

[反例 168 · 静止起步](#rest-168) · [反例 167 · 无最小点](#speed-167) · [低速修正](Chapter7Coverage.md#speed-floor) · [反例 166 · 均匀扰动与层传递](#flip-166) · [两种修正](Chapter7Coverage.md#gap-jump) · [反例 165 · 共同自车投影](#projection-165) · [高阶投影](Chapter7Coverage.md#shared-ego) · [反例 164 · 触零后重启](#restart-164) · [两种修正](Chapter7Coverage.md#sign-restart) · [反例 163 · 一般层的严格改善](#flat-163) · [规范递推](Chapter7Coverage.md#highest-tower) · [反例 162 · 允许迟检](#late-162) · [提前触发](Chapter7Coverage.md#sample-guard) · [反例 161 · 事件 2 驻留下界](#rate-161) · [时间变化界](Chapter7Coverage.md#rate-dwell) · [反例 160 · 历史补偿破坏严格重启](#drift-160) · [漂移修正条件](Chapter7Coverage.md#drift-history) · [反例 159 · 冻结最优指令使原始代价更高](#objective-159) · [目标排序与最优性迁移](Chapter7Coverage.md#objective-transfer) · [反例 158 · 最大范数下模型 CLF 松弛不足](#max-norm-158) · [模型 CLF 修正](Chapter7Coverage.md#model-clf) · [反例 157 · 受限输入下同阶但真实边界不可行](#restricted-cubic-157) · [边界可行性迁移](Chapter7Coverage.md#boundary-transfer) · [反例 156 · ACC 最优换力越界](#force-jump-156) · [闭裕量修正](Chapter7Coverage.md#gap-margin) · [反例 154 · 有界状态下的 Zeno](#optimal-zeno-154) · [反例 155 · 固定模型的有限逃逸](#fixed-escape-155) · [全时执行判据](Chapter7Coverage.md#full-execution) · [反例 153 · 指令改变搜索域](#moving-search-153) · [高阶递推一致性](Chapter7Coverage.md#high-uniform) · [反例 152 · 换指令后速差越界](#restart-conflict-152) · [严格重启判据](Chapter7Coverage.md#restart-program) · [反例 151 · 20 Hz 漏检](#acc-sampling-151) · [未知车辆 ACC](Chapter7Coverage.md#acc73) · [反例 150 · 变号无首次时刻](#sign-150) · [多智能体七类事件](Chapter7Coverage.md#seven723) · [反例 149 · 严格起步仍会聚积](#event-zeno-149) · [多段条件](Chapter7Coverage.md#multi-hold) · [反例 148 · 混合评价点](#mixed-evaluation-148) · [定理 7.2 单段版](Chapter7Coverage.md#safety722) · [反例 147 · 鲁棒行仍会漏触发](#robust-trigger-147) · [定理 7.1 单段版](Chapter7Coverage.md#safety721) · [反例 146 · 触发等号](#vector-trigger-146) · [重置条件](Chapter7Coverage.md#reset721) · [假设 7.1 与式 (7.1)](Chapter7Coverage.md) · [反例 145 · 坐标匹配与输入抵消](#coordinate-145) · [模型匹配的补充条件](Chapter7Coverage.md#matching)

[PACBF](Chapter6Coverage.md) · [118 辅助罚权高阶初值](#pacbf-118) · [零权与切换](Chapter6Coverage.md#weights) · [上确界与实际控制](Chapter6Coverage.md#selection) · [119 有限触零](#pacbf-119) · [120 全时比值无界](#pacbf-120) · [121 主链初值与恢复](#pacbf-121) · [122 激活与后继](#pacbf-122) · [123 目标敏感性](#pacbf-123) · [124 保持制动力越界](#pacbf-124) · [125 RACBF 辅助链初值](#racbf-125) · [126 逐点最优与时域可行](#racbf-126) · [127 罚权预算与投影次序](#adaptive-127) · [128 安全与联合可行](#racbf-128) · [129 固定增益证书的检验域](#pacbf-129) · [130 两种激活与后继失效](#pacbf-130) · [131 最优命令的保持失效](#pacbf-131) · [132 RACBF 辅助硬行失效](#racbf-132) · [133 增广过程投影](#pacbf-133) · [134 RACBF 有限时间逃逸](#racbf-134) · [135 持续饱和与后继](#pacbf-135) · [136 零误差与振荡](#pacbf-136) · [137 不可微的误差平方](#racbf-137) · [138 负通道与无下界](#pacbf-138) · [139 唯一最优与反馈正则性](#racbf-139) · [140 执行分支遗漏](#pacbf-140) · [141 实际辅助指令](#pacbf-141) · [142 零斜率与辅助输入上限](#adaptive-142) · [143 双链严格合格与冻结无解](#racbf-143) · [144 起点合格与后继无解](#racbf-144)

[双圆盘机器人](Chapter5Coverage.md#composite) · [97 有限窗口](#horizon-97) · [98 相对阶](#tangent-98) · [99 投影](#projection-99) · [100 局部陷阱](#stationary-100) · [101 学习行](#conservative-101) · [102 选解与记录](#choice-102) · [103 规则障碍与单步误收](#depth-103) · [104 首停与全批失败](#rate-104) · [105 增广最优保持](#hold-105) · [106 首触评分跳跃](#score-106) · [107 零估计与停止优先级](#priority-107) · [108 合法幂次与非光滑层](#power-108) · [114 双盘冲突](#pair-114) · [115 六秒行程损失](#cap-115) · [116 评分与最优回放](#score-116) · [117 准确率与优化表现](#table-117)

[式 (5.22) 与反馈训练](Chapter5Coverage.md#augmented) · [92 共同输入冲突](#augmented-92) · [93 精度下降](#accuracy-93) · [94 筛选与停止](#stopping-94) · [95 域外误判](#distant-95) · [96 平移失效](#transfer-96) · [112 两轮首停与未见区间](#feedback-112) · [113 平移与学习行](#translated-113)

[定理 5.1 复核](Chapter5Coverage.md#theorem51) · [88 高阶初值](#initial-88) · [89 有限标签](#labels-89) · [90 原 OCP](#ocp-90) · [91 共同输入](#joint-91) · [109 全局解检验的空真](#escape-109) · [110 半开可行域与连续分类](#half-open-110) · [111 联合阈值与固定时域重启](#joint-111)

[第 5.1 节](Chapter5Coverage.md) · [82 分类器假阳性](#fit-82) · [106 区间加强版](#score-106) · [83 回退分支](#retry-83) · [107 零割线](#priority-107) · [108 三阶非光滑](#power-108) · [84 有限步](#overshoot-84) · [85 方向 LP](#empty-85) · [86 机器人](#robot-86) · [87 保持段](#hold-87)

[第 4.1 节 · 罚权与高阶初值](#penalty) · [反例 58 · 推论](#penalty-58) · [反例 59 · 定理](#penalty-59)

[第 4.2 节引言与第 4.2.1 节](Chapter4Coverage.md#first-order) · [反例 60 · 力与加速度](#units-60) · [反例 61 · 相对阶](#degree-61) · [反例 62 · 控制选择](#candidate-62) · [反例 63 · 变号点](#symmetric-63) · [反例 69 · 候选折点](#candidate-kink-69) · [反例 70 · 共同输入与有限时间逃逸](#candidate-escape-70) · [反例 65 的限制版本](#restricted-65) · [反例 72 · 状态延拓](#candidate-extension-72) · [反例 73 · 保守下界初值](#lower-initial-73) · [反例 74 · 同端点与实际保持段](#rotation-hold-74) · [反例 75 · 切换时刻的可行见证与实际命令](#endpoint-switch-75) · [反例 76 · 直接残差与输入界冲突](#direct-residual-76)

[第 4.2.2 节 · 一般理论](Chapter4Coverage.md#high-order) · [反例 64 · 高阶裕度退化](#high-degree-64) · [反例 65 · 候选反馈与高阶交集](#high-candidate-65)

[例 4.4 · 含阻力的 ACC](Chapter4Coverage.md#acc-example44) · [反例 66 · 速度上界与控制选择](#case-66) · [反例 77 · 边界无解](#acc-boundary-77) · [反例 78 · 精确裕度的一阶退化](#acc-degree-78)

[第 4.3 节 · 逐点与采样](Chapter4Coverage.md#acc-case) · [图 4.8 与力界误判](#acc-unit-checks) · [反例 67 · 输入下界符号](#acc-matrix-67) · [反例 68 · 采样最优与后继不可行](#acc-hold-68) · [反例 71 · 保守检查的必要性](#hold-conservative-71) · [反例 79 · 最优采样与目标触达](#optimal-target-79) · [反例 80 · 制动距离与后继无解](#stopping-hold-80) · [反例 81 · QP 与纯积分最优性](#acc-cost-81)

[返回项目首页](../README.md) · [定理索引](TheoremIndex.md) · [按原书查进度](BookMap.md) · [第 3 章覆盖表](Chapter3Coverage.md) · [调用示例](LibraryUsage.md) · [定理入库标准](TheoremAdmission.md)

使用定理前，先对照这里的量词、输入集和解的时间域，再核对链接中的 Lean 声明。页码按[原书清单](BookMap.md)计，PDF 从封面起算。反例检验特定的弱化或推广，不能据此断言原书在所有解释下都有误。

[式 (2.6) 与反例二十、二十一](#case-20) · [式 (2.11) 的状态域与反例二十二、二十三](#case-22) · [有限分段 OCP 与反例二十四](#case-24) · [松弛估计的时间方向与反例二十五](#case-25) · [式 (2.9)–(2.10) 与反例二十六、二十七](#violation-far) · [输入极值与反例二十八、二十九](#unattained-cbf) · [逐点唯一性与反例三十](#case-30) · [相对阶与反例三十一至三十三](#no-finite-degree) · [解存在与延拓](#continuation) · [有限时间逃逸与反例四十九](#finite-escape-49) · [HOBF、定理 3.1 与反例三十四至三十六](#hobf-exit) · [严格初值与指数下界](#hobf-strict) · [逐层选增益](#initial-gains) · [反例五十七](#initial-gains-57) · [HOCBF、定理 3.2 与反例三十七、三十八](#hocbf-exit) · [所有合格起点解与反例五十](#all-solutions-50) · [ACC 比较证明](#acc) · [反例三十九、四十](#acc-linear-exit) · [连续时间正例](#acc-trajectory) · [正速度域](#acc-speed) · [反例五十六](#acc-speed-56) · [速度目标](#acc-tracking)

[分通道相对阶和 iHOCBF](#ihocbf) · [反例四十一](#ihocbf-derivative) · [反例四十二](#ihocbf-box) · [辅助状态有界性](#auxiliary-boundedness) · [反例五十一](#unbounded-51) · [定理 3.3 与反例四十三](#case-43) · [紧域取值、逐解提升与保持投影](#integral-witnesses) · [指定直达通道](#direct-channels) · [反例四十七](#dropped-direct-channel) · [二阶直达系数与反例四十八](#case-48)

[高阶 QP 与机器人](#hocbf-qp) · [跨段对称性与不可达性](#robot-symmetry) · [正阶输出与执行投影](#covered-projection) · [反例五十二](#zero-order-52) · [反例五十三](#accumulation-53) · [反例四十四 · 采样](#held-hocbf) · [反例五十四 · 同一控制律](#held-comparison-54) · [反例四十五 · 代价](#robot-objective) · [反例五十五 · 段内硬约束](#robot-effort-55) · [反例四十六 · 辅助行](#auxiliary-qp)

## 定义与项目约定

| 原书位置（印刷页 / PDF 页） | 形式化对象 | 调用时应核对的假设 |
| --- | --- | --- |
| 定义 2.1（11 / 28） | [K 类函数](../ILeanSafeAutonomyCBF/Foundations/ClassK.lean) | $a>0$，普通 K 类在 $[0,a)$ 上 Lipschitz、严格递增且 $\alpha(0)=0$。非负值域是推论。扩展 K 类另取 $b>0$，在 $[-b,a)$ 上严格递增且零点归一化。调用 `IsExtendedClassK.restrict` 还须给出该区间上的 Lipschitz 界。 |
| 式 (2.11)（11 / 28） | [状态域与安全集](#state-domain) | 外部闭状态域 $X$ 与安全集 $C$ 分别指定。可验证 $C\subseteq X$，或对同一闭环分别证明不变性。 |
| 定义 2.2（11 / 28） | [`IsForwardInvariant F C`](../ILeanSafeAutonomyCBF/Invariance/Basic.lean) | 固定向量场 $F$。对每条定义在 $[0,\infty)$ 上的解，若 $x(0)\in C$，则所有 $t\ge0$ 都有 $x(t)\in C$。 |
| 定义 2.3（11 / 28） | [`S.IsCBFWith b α`](../ILeanSafeAutonomyCBF/CBF/Basic.lean) | $b\in C^1$，$C=\{x\mid b(x)\ge0\}$。K 类区间要覆盖 $b(C)$，也允许整个非负半轴。式 (2.13) 在每个安全状态成立，所有零水平点满足 $L_gb(x)\ne0$。`S.IsCBF b` 对 $\alpha$ 作存在量化。 |
| 定义 2.4（13 / 30） | [`S.IsCLFWith V c₁ c₂ c₃`](../ILeanSafeAutonomyCBF/CLF/Basic.lean) | $V\in C^1$，三个常数严格为正，对所有状态有 $c_1\lVert x\rVert^2\le V(x)\le c_2\lVert x\rVert^2$ 和式 (2.16) 的下确界条件。目标为原点。`S.IsCLF V` 对这三个常数作存在量化。 |
| 定义 3.1（20 / 37） | [`S.HasRelativeDegreeOn b D m`](#relative-degree) | $D$ 非空，$m$ 为正。所用漂移项逐点可微，输入系数在第 $m$ 阶首次非零。识别实际的多阶导数还要核对轨迹范围和时间集。 |
| 定义 3.2（20 / 37） | [`IsHOBFWith F b α m a`](#hobf) | $m>0$，输出与各层按需可微。对同一组增益构造时变交集，式 (3.5) 只要求在交集内成立。定理 3.1 另需核对切触或其他充分条件。 |
| 注 3.1（20–21 / 37–38） | [逐层选增益](#initial-gains)与[严格初值保持](#hobf-strict) | 逐点选出的增益可能随初值而变。若要证明沿解保持，须对所选的同一组增益另行验证完整证书。 |
| 定义 3.3（21 / 38） | [`IsBookHOCBFWith` 与 `IsHOCBFWith`](#hocbf) | 核对含时相对阶、各层输入系数、增益及所需导数。式 (3.6) 分别取纯导数时须检查混合项。定理 3.2（22 / 39）还需验证实际控制沿解的条件。 |
| 例 2.1、例 3.1–3.2 及第 3.3 节（9、19、22–23 / 26、36、39–40） | [ACC](#acc) | 前车恒速、正安全距离。区分两层初值、实际加速度界与给定闭环解全程满足的条件，核对二次增益的使用范围。 |
| 定义 3.4（24 / 41） | [相对阶集](#ihocbf) | 每个方向均须在指定非空区域上具有固定的正阶数。 |
| 定义 3.5、定理 3.3（27 / 44） | [积分型高阶控制障碍函数](#ihocbf-lift) | 区分主交集与双侧辅助交集、上确界与实际选择、轨迹投影与所有原解的覆盖。 |
| 第 3.5 节（28–29 / 45–46） | [高阶 QP、采样执行与机器人](#hocbf-qp) | 核验通道退化、原始目标与增广决策的关系、共同硬约束见证和整个保持区间的行值。 |

<a id="class-k-zero"></a>

**定义 2.1 的零点条件**　一般谓词 [`ClassKOn α D`](../ILeanSafeAutonomyCBF/Foundations/ClassK.lean#L16) 在 $D$ 上检查 Lipschitz 性和严格递增性，另要求 $\alpha(0)=0$。因此，替换函数时，只要两函数在 $D\cup\{0\}$ 上相等，就能[保留同一判定](../Tests/Chapter2.lean#L111)。若 $0\notin D$，仅在 $D$ 上相等可能不够。把恒等函数在零点的值改为 $1$，两项集合内的性质仍然成立，但[零点归一化失效](../Tests/Chapter2.lean#L125)。普通 K 类使用的 $[0,a)$（$a>0$）和 [`IsClassKFor`](../ILeanSafeAutonomyCBF/CBF/Basic.lean#L24) 允许的非负半轴都包含零点。

[控制仿射系统](../ILeanSafeAutonomyCBF/Dynamics/ControlAffine.lean)使用实赋范状态空间和输入空间。$f,g$ 局部 Lipschitz，$g(x)$ 为连续线性映射。`S.inputs` 是闭集，结构本身不要求非空、有界或紧。代入控制律得到 `S.closedLoop k` 时还没有证明输入属于允许集。

[解的定义](../ILeanSafeAutonomyCBF/Dynamics/Trajectory.lean)使用时间域内的导数。`IsSolutionOn` 接受一般时间集，`IsSolutionFrom` 取 $[t_0,\infty)$，`IsSolution` 取 $t_0=0$，起点用右导数。`IsSolutionOn.mono` 可以限制时间域。对所有已有解的结论不保证存在解。`IsForwardComplete` 单独要求每个初值在时刻零都有全局解，不包含唯一性。

## 从函数条件到控制器条件

令 $B(x,u)=L_fb(x)+L_gb(x)u+\alpha(b(x))$，$D(x,u)=L_fV(x)+L_gV(x)u+c_3V(x)$，记允许输入集为 $U$。

| 层次 | 安全性 | 指数稳定性 |
| --- | --- | --- |
| 函数的极值条件 | 对所有 $x\in C$，$\sup_{u\in U} B(x,u)\ge0$ | 对所有 $x$，$\inf_{u\in U} D(x,u)\le0$ |
| 实际选出的输入 | `u ∈ S.safeInputs b α x` 要求 $u\in U$ 且 $B(x,u)\ge0$ | `u ∈ S.clfInputs V c₃ x` 要求 $u\in U$ 且同一 $c_3$ 下 $D(x,u)\le0$ |

两项极值都在 `EReal` 上计算，空集的上、下确界分别为 $-\infty$ 和 $+\infty$。仅有极值条件不能认定极值可取，也不能说明给定控制器已选出符合要求的输入。见[紧集取值定理与闭非紧反例](#attainment)。

<a id="thm21"></a>

### 定理 2.1 · [CBF 前向不变性](../ILeanSafeAutonomyCBF/CBF/ForwardInvariance.lean)（13 / 30）

- `IsCBFWith.forwardInvariant` 要求 $k$ 对时间和状态联合局部 Lipschitz。每个 $t\ge0$、每个 $z\in C$ 都要验证 $k(t,z)$ 属于安全输入集。
- `IsCBFWith.forwardInvariant_input` 要求时间信号 $u$ 在非负半轴 Lipschitz。在同样的每个时刻、每个安全状态，用同一个 $u(t)$ 验证约束。
- `IsCBF.forwardInvariant_of_boundary` 提供另一条调用路径。在 CBF 和反馈正则性假设下，只用对每个非负时刻的**全部零水平点**证明 $L_fb+L_gb\,k\ge0$。若应用还要求输入限幅，需要另证允许性。

结论均为指定闭环的前向不变性。另给前向完备性后，可用 `IsForwardInvariant.exists_safe_solution` 得到安全解。

<a id="case-1"></a>

**反例一**　[`path_only_counterexample`](../Tests/Chapter2.lean) 取 $\dot x=u$、$b(x)=x$、$\alpha(r)=r$。$u(t)=-2t$ 产生 $x(t)=-t^2$。轨迹仅在 $t=0$ 安全，此时 $u+x=0$，但 $x(1)=-1$。把全体安全状态缩减成一条轨迹尚安全的时刻，会漏掉 $t>0$ 时边界 $z=0$ 上的违规输入。

<a id="thm22"></a>

### 定理 2.2 · [CLF 指数稳定性](../ILeanSafeAutonomyCBF/CLF/ExponentialStability.lean)（14 / 31）

- `IsCLFWith.value_le_exp`、`norm_le_exp` 对给定解要求所有 $t\ge t_0$ 沿解满足实际下降约束。
- `IsCLFWith.exponentiallyStable` 要求每个 $t\ge t_0$、每个状态都选出下降输入。`exponentiallyStable_input` 要求时间信号沿每条对应解在整个时间半轴上满足下降约束。
- 对已有解的估计无需额外使用控制器的 Lipschitz 性。统一增益为 $\sqrt{c_2/c_1}$，速率为 $c_3/2$。从零时刻得到每个初值的收敛解仍需前向完备性，见[稳定性推论](../ILeanSafeAutonomyCBF/Stability/Exponential.lean)。

<a id="case-2"></a>

**反例二**　[`inf_only_counterexample`](../Tests/Chapter2.lean) 对无界输入的单积分器取 $V=x^2$，$(c_1,c_2,c_3)=(1,1,2)$。$u=-x$ 能使 $D=0$，因此下确界条件处处成立。实际选 $u=0$ 时 $x(t)=1$ 是解，$D(1,0)=2$，任何正衰减率的指数界最终都会失效。

## 组合与适用范围

[通用组合示例](../Examples/SafeAndConvergent.lean)用同一系统、同一反馈和同一条解同时证明安全与收敛。[单积分器](../Examples/SingleIntegrator.lean)给出 $u=-x$ 的两套输入证明及显式全局解。[具体调用](../Tests/Chapter2.lean)从 $z\ge0$ 得到 $x(t)\ge0$、$|x(t)|\le e^{-t}|z|$ 和趋于零。无需假设解唯一。

<a id="intersection"></a>

### 同一闭环下的交集

[`IsForwardInvariant.inter` 与 `IsForwardInvariant.iInter`](../ILeanSafeAutonomyCBF/Invariance/Intersection.lean) 要求**同一个向量场**对各集合分别保持前向不变。任意指标族均可使用，包括空族。证明对同一条解逐个应用各集合的不变性。若每个集合仅有各自不同的控制器，尚需找到共同闭环并验证这些前提。

<a id="case-3"></a>

**反例三**　[`multi_counterexample`](../Tests/Counterexamples/Intersection.lean) 在 $\dot p=u$ 上取 $p=(x,y)$，$b_1=y$、$b_2=-y-x^2$、$\alpha(r)=r$。两者分别满足 CBF 定义。交集要求 $0\le y\le -x^2$，只含原点。常反馈 $(1,0)$ 在该点使两条安全不等式都取等号，但解 $(t,0)$ 在 $t>0$ 时越界。只在交集上逐点检查两条不等式，推不出各自的不变性，也推不出交集不变性。

<a id="relaxation"></a>

### 有界输入与下降约束

<a id="case-4"></a>

**反例四**　[`soft_does_not_require_hard`](../Tests/Counterexamples/BoundedCLF.lean) 将单积分器输入限制在 $[-1,1]$，仍取 $V=x^2$ 和 $c_3=2$。在 $x=2$ 有 $D(2,u)=4u+8\ge4$。$u=-1$ 满足 $u+x\ge0$ 且达到下界 4。把下降约束右端放宽到 4 可以满足该点的不等式，右端为 0 时无解。这排除了给定参数下的 `IsCLFWith`，不排除其他候选函数或参数，也不承诺长期收敛。

[任意起点的区间不变性与采样拼接](#sampled)已实现。[松弛 CLF 估计与常目标跟踪](#feedback)已覆盖给定有限区间的误差界和无限时域的收敛。反例四仅用实际输入谓词和标量不等式，不涉及第 2.5 节的优化问题。

<a id="joint"></a>

## 第 2.5 节 · 同一输入与联合可行性

原书第 2.5.2 节（印刷第 17 页，PDF 第 34 页）讨论 CBF 约束与控制输入界之间的冲突。这里从该问题抽取一个一般的点态定义。[联合可行性](../ILeanSafeAutonomyCBF/Constraints/JointFeasibility.lean)固定时刻和状态，设 $D$ 为允许输入集，$C_i$ 为满足第 $i$ 条约束的输入集。约束族可以为空，也不要求每个 $C_i$ 都是半空间。

| 条件 | Lean 定义 | 数学含义 |
| --- | --- | --- |
| 公共输入集 | `jointInputs D C` | $D\cap\bigcap_i C_i$ |
| 分别可行 | `IsIndividuallyFeasible D C` | $\forall i,\ \exists u_i\in D,\ u_i\in C_i$ |
| 联合可行 | `IsJointlyFeasible D C` | 公共输入集非空，等价于 $\exists u\in D,\ \forall i,\ u\in C_i$ |

联合可行时，将同一个 $u$ 交给每条约束，就得到分别可行，见 [CON-003](TheoremIndex.md#con-003)。分别可行允许根据 $i$ 选取不同的 $u_i$，下面检验这个差别。

<a id="case-5"></a>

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

<a id="case-6"></a>

### 反例六 · 原轨迹安全，初始输入冲突

[`ocp_not_ocp_cbf`](../Tests/Counterexamples/OCP.lean) 取 $\dot x=u$，$U=[-2,-1]$，$x_0=1/2$，$T=1/4$，$b(x)=x$，$\alpha(r)=r$。取 $u=-1$ 得 $x(t)=1/2-t\ge1/4$。当 $C(r)=r,\ p_t=1,\ K=0$ 时，原代价可积，精确值为 $1/4+(1/4)^2=5/16$。

式 (2.20) 在零时刻要求 $u(0)\ge-1/2$，输入盒却要求 $u(0)\le-1$，故所有候选均失败，任意 CLF 松弛都无济于事。`not_cbf` 还证明了该输入盒下 $b$ 不满足定义 2.3，因为 $x=0$ 时上确界至多为 $-1$。下一个例子保留 CBF 证书。

<a id="case-7"></a>

### 反例七 · 每个安全状态都有可用输入，仍会有限时间逃逸

[`certified_ocp_not_ocp_cbf`](../Tests/Counterexamples/FiniteEscape.lean) 取初值 $(1,0)$，$T=1/2$，$U=[-2,0]$，$b(x,y)=x$，$\alpha(r)=r$，动力学为

$$
\dot x=u,\qquad \dot y=2(1+y)^2(u+2).
$$

* **原问题可行。** $u=-2$ 给出 $(x,y)=(1-2t,0)$，在终点恰好到达安全边界。
* **定义 2.3 成立。** 在每个 $x\ge0$ 的状态，$u=0$ 满足 $u+x\ge0$，且 $L_gb=1$。[`certificate`](../Tests/Counterexamples/FiniteEscape.lean#L94) 使用相同的输入盒。
* **式 (2.20) 无全程解。** 若存在，则 $u\le0$ 给出 $x\le1$，从而 $u\ge-x\ge-1$。于是 $y\ge0$，令 $w=(1+y)^{-1}>0$，有 $w'=-2(u+2)\le-2$。由 $w(0)=1$ 得 $w(1/2)\le0$，矛盾。

该例的向量场局部 Lipschitz，不能据此保证前向完备。它说明点态证书不足以保证解存在到终点，未否定已有解的前向不变性。状态使用实数对的积范数，约束可行性的证明与目标代价的范数无关。二次候选 $V=x^2+y^2$ 也未提供硬 CLF 证书。例如在 $(0,1)$ 处有 $\dot V=16(u+2)\ge0$，无法满足 $\dot V+\varepsilon V\le0$。因此本例不适用于另行假定全程解存在或硬 CLF 证书的更强命题。

<a id="case-8"></a>

### 反例八 · 负值延拓改变同一条轨迹的结论

[`unsafe_path` 与 `other_safe_path`](../Tests/Counterexamples/CBFExtension.lean) 取 $\dot x=u$，$U=[-2,2]$，$T=1$，$b(x)=x$。令 $\alpha(r)=r$ 对 $r\ge0$ 成立，$r<0$ 时取 $\alpha(r)=2$。非负侧符合 K 类要求，系统满足定义 2.3。但沿 $x(t)=-t^2,\ u(t)=-2t$，初值为零，CBF 左端在零时刻为零，其后等于 $2-2t\ge0$。松弛可取 CLF 左端，然而 $x(1)=-1$。

这否定了仅凭非负侧 K 类条件就能把**同一条**式 (2.20) 轨迹转为原可行轨迹的推断。零轨迹与零输入依然使原问题可行。这个反例没有否定问题层面的存在性，也未证明所选符号条件是唯一可行的附加条件。

<a id="case-9"></a>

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
2. [QP-008](TheoremIndex.md#qp-008) 进一步证明，若输入盒紧，$b,\alpha$ 满足定义 2.3 且当前状态安全，则必有可行决策。[CBF-011](TheoremIndex.md#cbf-011) 给出取到非负最大值的安全输入，再用 [QP-002](TheoremIndex.md#qp-002) 选择松弛量。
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

当 $p_t>0$ 且 $z\ne w$ 时右端严格为正。若有两个不同最优决策，取其中点便能得到代价更小的可行点。结合存在性得到 [QP-010](TheoremIndex.md#qp-010)。证明直接计算两个分量的差值，避免对积空间默认范数作额外假定。固定状态下的唯一性不保证最优输入随状态连续，见[反例三十](#case-30)。

### 正例 · 单积分器的唯一最优决策

[完整 Lean 检验](../Tests/Pointwise.lean)采用 $\dot x=u$，$b(x)=x$，$\alpha(r)=r$，$V(x)=x^2$，$\epsilon=2$。固定 $x=1$，取 $U=[-1,1]$，$p_t=1$，$\mathcal C(s)=s^2$。CBF 约束为 $u\ge-1$，CLF 约束为 $\delta\ge2u+2$。代价满足恒等式

$$
u^2+\delta^2-\tfrac45
=(u+\tfrac45)^2+(\delta-\tfrac25)^2+\tfrac45(\delta-2u-2).
$$

右端三项非负，$(u,\delta)=(-4/5,2/5)$ 同时使三项为零。Lean 验证了可行性、最小值 $4/5$ 和唯一性。式 (2.20) 中的常值轨迹 $x=1,u=0,\delta=2$ 同样可行，提取的决策 $(0,2)$ 代价为 4，未达到逐点最优。[QP-003](TheoremIndex.md#qp-003) 仅从轨迹提取可行点。

<a id="case-10"></a>

### 反例十 · 松弛不能修复硬约束冲突

沿用正例的状态、动力学和约束行，改用 $U=[-3,-2]$。CBF 要求 $u\ge-1$，输入盒要求 $u\le-2$。无论如何选择 $\delta$ 都不可行，见 [`input_conflict`](../Tests/Counterexamples/Pointwise.lean#L76)。这个输入盒下没有假定定义 2.3 的证书。

<a id="case-11"></a>

### 反例十一 · 零权重下最优决策不唯一

取 $U=[-1,0]$，$\mathcal C(s)=s^2$，$p_t=0$。最优输入为零，所有 $\delta\ge2$ 都使代价达到零。[`zero_weight`](../Tests/Counterexamples/Pointwise.lean#L93) 给出两个不同的最优决策 $(0,2)$ 和 $(0,3)$。

<a id="case-12"></a>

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

这个例子说明原书给出的严格递增条件本身不足以保证一般目标凸或取得最小值。它不影响平方代价下的结论。本小节的逐点结论固定状态，尚未由最优决策推出反馈正则性、递归可行性或采样间安全。

<a id="feedback"></a>

## 第 2.5 节 · 可行反馈的安全性与松弛 CLF 估计

以下是由式 (2.20)–(2.21) 引出的项目推论。逐点优化只比较一个状态处的代价。要判断解是否安全、是否趋向目标，还要看在各个状态实际采用的输入，以及沿同一条解的松弛量。

### 从可行决策到闭环安全

记 $C=\{z\mid b(z)\ge0\}$，沿用上节的 $F_z$。定义 [`D.FeasibleFeedback k δ`](../ILeanSafeAutonomyCBF/Synthesis/FeedbackSafety.lean) 为

$$
\forall t\ge 0,\quad \forall z\in C,\quad (k(t,z),\delta(t,z))\in F_z .
$$

`OptimalFeedback` 要求同一组决策在每个这样的点达到最小代价。[FB-001](TheoremIndex.md#fb-001) 从最优性提取可行性。每个状态都有唯一最优解时，仍需单独检查所选控制律的正则性。

1. **安全性**。假设 $b$ 与当前的 $\alpha$ 满足 `IsCBFWith`，实际控制律 $k$ 关于时间和状态局部 Lipschitz。可行性在整个 $C$ 上给出 $k(t,z)\in U$ 和 $B_z(k(t,z))\ge0$。由定理 2.1 的反馈版本得到 [FB-002](TheoremIndex.md#fb-002)。这里不需要最优性、松弛上界或 $\delta$ 的连续性。实际输入的正则性需独立核实，见[反例三十](#case-30)。若有多条约束，[FB-004](TheoremIndex.md#fb-004) 要求同一系统与同一控制律在各自的整个安全集上可行，松弛函数可以不同。
2. **沿解取值**。给定一条定义在 $[0,\infty)$ 上、从 $C$ 出发的闭环解 $x$，先由前向不变性得到 $x(t)\in C$，再用 [FB-003](TheoremIndex.md#fb-003) 代入 $z=x(t)$。这一步使松弛 CLF 行对全部 $t\ge0$ 成立，避免预先假设要证明的安全性。前向不变性本身不构造全局解。若需要每个初值都有全局解，应另证 `IsForwardComplete`。
3. **衔接两种时域**。[`RelaxedAlong`](../ILeanSafeAutonomyCBF/CLF/Relaxed.lean) 在同一时间集上记录 $V$ 一阶连续可微、$\epsilon>0$、解方程、输入合法性和实际输入的松弛 CLF 行。[OCP-012](TheoremIndex.md#ocp-012) 从式 (2.20) 的可行解得到 $[0,T]$ 上的结论。[FB-005](TheoremIndex.md#fb-005) 从上述反馈与全局解得到 $[0,\infty)$ 上的结论。关于无穷远的结论需要无穷时域。

### 有限区间估计与零松弛特例

写 $v(s)=V(x(s))$，反馈情形取 $d(s)=\delta(s,x(s))$。[链式法则](TheoremIndex.md#rclf-002)把实际输入的约束变成 $v'(s)+\epsilon v(s)\le d(s)$。在 $[a,t]$ 上，若 $a\le t$ 且 $d(s)\le M$，令

$$
w(s)=e^{\epsilon(s-a)}\left(v(s)-\frac M\epsilon\right).
$$

于是 $w'(s)=e^{\epsilon(s-a)}(v'(s)+\epsilon v(s)-M)\le0$。由 $w(t)\le w(a)$ 得到 [FND-006](TheoremIndex.md#fnd-006) 与 [RCLF-003](TheoremIndex.md#rclf-003) 的估计

$$
v(t)\le e^{-\epsilon(t-a)}v(a)
       +\frac M\epsilon\left(1-e^{-\epsilon(t-a)}\right).
$$

这里使用区间内导数，允许端点和 $a=t$。区间包含关系不能代替 $a\le t$，见[反例二十五](#case-25)。标量估计中的 $M$ 可为任意实数。若 $c_1>0$ 且 $c_1\lVert x(t)-K\rVert^2\le v(t)$，把右端除以 $c_1$ 再开平方即为[误差上界](TheoremIndex.md#rclf-006)。

当 $d\equiv0$，取 $M=0$。再用 $v(a)\le c_2\lVert x(a)-K\rVert^2$、$c_2>0$，得到 [RCLF-007](TheoremIndex.md#rclf-007)

$$
\lVert x(t)-K\rVert\le
\sqrt{c_2/c_1}\,e^{-\epsilon(t-a)/2}\lVert x(a)-K\rVert .
$$

$K=0$ 时恢复定理 2.2 的增益和衰减率。[回归测试](../Tests/FeedbackSafety.lean)通过 `relaxedAlong_zero` 核对了 $V$ 和状态范数的两条估计。关键假设是实际输入满足硬 CLF 行。

### 有界松弛与趋零松弛

**已知上界时的误差半径**　假设在 $[a,\infty)$ 上 $d(s)\le M$、$M\ge0$，且沿解有上述二次下界。有限区间估计的右端趋向 $M/\epsilon$，所以对每个 $R>\sqrt{M/(\epsilon c_1)}$，存在一个时刻，此后误差始终不超过 $R$。[RCLF-008](TheoremIndex.md#rclf-008) 给出这条结论，[RCLF-009](TheoremIndex.md#rclf-009) 进而给出

$
\limsup_{t\to\infty}\lVert x(t)-K\rVert\le\sqrt{M/(\epsilon c_1)}.
$

这不保证有限时间进入半径恰为该界的闭球。[FB-006](TheoremIndex.md#fb-006) 将安全性与误差上极限合并，二次下界只需在安全集上成立。

**松弛趋零时的收敛证明**　若 $d(t)\to0$，对任意 $\eta>0$，取足够大的 $r$ 使得 $s\ge r$ 时 $d(s)\le\eta\epsilon/2$。从 $r$ 重新应用估计，其右端趋于 $\eta/2$，故最终 $0\le v(t)<\eta$。由 [FND-007](TheoremIndex.md#fnd-007) 和[二次下界](TheoremIndex.md#rclf-010)得到 $x(t)\to K$。不需要 $d$ 连续、非负、可积或具有给定的衰减速率。

**二次下界的来源**　对于项目中的正定目标二次型 $V(z)=Q(z-K)$，[OCP-011](TheoremIndex.md#ocp-011) 在有限维下利用单位球面的紧性、正定性和二次齐次性得到全局正的上下界常数，零维情形单独处理。因此 [FB-007](TheoremIndex.md#fb-007) 可以直接给出同一条解的安全性与常目标跟踪。在一般赋范空间中，可向 [`tendsto_target`](TheoremIndex.md#rclf-010) 显式提供沿解的下界。

### 正例 · 松弛始终为正也能收敛到非零目标

[单积分器示例](../Tests/RelaxedCLF.lean)取 $\dot x=u$、$U=[-1,1]$、$K=1$、$V(z)=(z-1)^2$、$b=1-V$、$\alpha(r)=r$、$\epsilon=3$。选择 $k(t,z)=1-z$ 与 $\delta(t,z)=V(z)$。在 $[0,2]$ 上输入合法，CBF 行左端为 $1+V(z)$，CLF 行残差恰为 $V(z)$。

从 $x(0)=2$ 出发有 $x(t)=1+e^{-t}$。只用 $d(t)\le1$ 得到误差上极限至多 $1/\sqrt3$。利用更强的 $d(t)=e^{-2t}\to0$，[`safe_tracking`](../Tests/RelaxedCLF.lean) 证明解始终安全且趋于 $1$，尽管每个有限时刻的松弛量都严格为正。

<a id="case-13"></a>

### 反例十三 · 松弛有界且逐点唯一最优，仍可能不收敛

以下三个反例都取 $b(z)=z(1-z)$、$C=[0,1]$、$\alpha(r)=r$、$K=0$、$V(z)=z^2$、$\epsilon=2$ 和 $J(u,d)=u^2+d^2$。目标就在安全集中，松弛罚权为正。三条不收敛轨迹都从 $1$ 出发，始终安全，误差恒为 $1$，恰好达到 $M=2$、$c_1=1$ 时的上界 $\sqrt{2/(2\cdot1)}=1$。

[反例十三](../Tests/Counterexamples/RelaxedCLF.lean#L200)取 $\dot x=u$、$U=[0,1]$。在 $z\in[0,1]$ 上，可行决策须满足 $d\ge 2zu+2z^2\ge2z^2$。取 $u=0$、$d=2z^2$，CBF 行为 $b(z)\ge0$，且同时使两项代价达到最小。因此它是唯一最优决策，解为 $x(t)\equiv1$。这里 $z=1$ 处没有允许输入能使 $V$ 严格下降，不能据此判断存在硬 CLF 证书时的情形。

<a id="case-14"></a>

### 反例十四 · 有硬 CLF 证书，可行反馈仍可能不收敛

[反例十四](../Tests/Counterexamples/RelaxedCLF.lean#L236)改为 $\dot x=-x+u$，仍有 $U=[0,1]$。输入 $u=0$ 使 $\dot V+2V=0$，给出硬 CLF 证书。若实际采用 $u=z$、$d=2z^2$，则闭环速度为零，两行约束都满足，解仍为 $x(t)\equiv1$。这一选择在初始状态的代价为 $5$，而可行决策 $(0,0)$ 的代价为 $0$，所以它不具备逐点最优性。

<a id="case-15"></a>

### 反例十五 · 硬约束可同时满足，逐点唯一最优反馈却停在原地

[完整 Lean 证明](../Tests/Counterexamples/OptimalRelaxation.lean)同时保留硬 CLF 与 CBF 证书、正罚权、局部 Lipschitz 的唯一最优反馈以及全局解。令 $U=[-5,5]$，定义

$$
r(z)=\max(0,\min(z,1)),\qquad q(z)=r(z)+4r(z)^3,\qquad
f(z)=-z+q(z),\qquad \dot x=f(x)+u .
$$

截断保证所有实数 $z$ 上 $0\le q(z)\le5$，并且在安全集上 $f(z)=4z^3$。比较同一系统的两种反馈。

1. **零松弛反馈**。取 $u_h=-q(z)$，得到 $\dot x=-x$。于是 $R_z(u_h)=0$ 且 $B_z(u_h)=(1-2z)(-z)+z(1-z)=z^2\ge0$。同一输入满足两条硬约束。[对应的解](../Tests/Counterexamples/OptimalRelaxation.lean#L230)为 $e^{-t}$，始终安全并趋向 $0$。
2. **逐点最优反馈**。取 $u_*=-f(z)$、$d_*=2z^2$。在安全集上 $u_*=-4z^3\in[-5,5]$，闭环速度为零，$B_z(u_*)=b(z)\ge0$ 且 $R_z(u_*)=d_*$。对任意可行 $(u,d)$，松弛 CLF 行给出 $d-2z^2-2z(u+4z^3)\ge0$。展开代价差得到

$$
\begin{aligned}
J(u,d)-J(u_*,d_*)
&=(u+4z^3)^2+(d-2z^2)^2\\
&\quad+4z^2\bigl(d-2z^2-2z(u+4z^3)\bigr)\ge0 .
\end{aligned}
$$

等号要求两个平方项同时为零，故最优决策唯一。Lean 分别验证了[最优性](../Tests/Counterexamples/OptimalRelaxation.lean#L173)与[唯一性](../Tests/Counterexamples/OptimalRelaxation.lean#L185)。从同一初值出发，[初始代价比较](../Tests/Counterexamples/OptimalRelaxation.lean#L218)如下。

| 反馈 | 初始决策 $(u,d)$ | 控制代价 | 松弛代价 | 总代价 | 解 |
| --- | --- | ---: | ---: | ---: | --- |
| 零松弛 | $(-5,0)$ | 25 | 0 | 25 | $e^{-t}\to0$ |
| 逐点最优 | $(-4,2)$ | 16 | 4 | 20 | $1$ |

减少控制代价节省了 $9$，超过新增的松弛代价 $4$。最优决策让状态保持不变，下一时刻面对的仍是同一个优化问题。因此[最优闭环](../Tests/Counterexamples/OptimalRelaxation.lean#L249)始终安全，跟踪误差却不会消失。该例否定了从正罚权、硬 CLF 证书和逐点最优性直接推出收敛的推断。定理 2.2 要求实际输入满足硬下降条件，本例的最优输入在 $z=1$ 时有 $\dot V+2V=2>0$，不满足这一前提。

<a id="horizon-cost"></a>

#### 从初始代价到全程代价

**初始时刻省下的 $5$ 能否带来更低的全程代价？** 取相同的初值 $1$、目标 $0$、时域 $[0,1]$、权重 $1$ 和输入盒 $[-5,5]$。逐点最优反馈使 $x(t)=1$，瞬时控制代价恒为 $16$，瞬时松弛代价恒为 $4$。零松弛反馈的初始瞬时代价为 $25$，随后 $y(t)=e^{-t}$ 变小，维持下降所需的控制幅值也随之减小。式 (2.21) 比较同一状态下的决策，沿两种反馈演化后，下一时刻的状态已经不同。

1. **确认比较资格。** 将两条半轴解限制到闭区间，沿解取各自的时间输入。逐时可行性给出输入界、CBF 行和松弛 CLF 行，再由初值安全、$\alpha(r)=r$ 及 [OCP-007](TheoremIndex.md#ocp-007) 得到原 OCP 可行性。Lean 分别验证了[恒定轨迹](../Tests/Counterexamples/OptimalRelaxation.lean#L278)和[衰减轨迹](../Tests/Counterexamples/OptimalRelaxation.lean#L282)。
2. **检查可积性。** [恒定轨迹](../Tests/Counterexamples/OptimalRelaxation.lean#L285)的两种被积函数都是常数。对照轨迹满足 $0\le y(t)\le1$，故[截断不改变实际输入](../Tests/Counterexamples/OptimalRelaxation.lean#L331)，$v(t)=-e^{-t}-4e^{-3t}$。松弛恒为零，两种被积函数均等于连续函数 $v(t)^2$，从而[均可积](../Tests/Counterexamples/OptimalRelaxation.lean#L338)。
3. **计算对照轨迹的控制代价。** 展开平方得到 $e^{-2t}+8e^{-4t}+16e^{-6t}$。Lean 对原函数 $F(t)=-e^{-2t}/2-2e^{-4t}-(8/3)e^{-6t}$ 求导，应用微积分基本定理[精确求积](../Tests/Counterexamples/OptimalRelaxation.lean#L305)，再由指数函数严格为正得到[严格上界](../Tests/Counterexamples/OptimalRelaxation.lean#L326)。

$$
A=\int_0^1 (e^{-t}+4e^{-3t})^2\,dt
=\frac{1-e^{-2}}{2}+2(1-e^{-4})+\frac{8}{3}(1-e^{-6})<\frac{31}{6}.
$$

| 同一目标函数内比较 | [逐点最优反馈](../Tests/Counterexamples/OptimalRelaxation.lean#L293) | [零松弛反馈](../Tests/Counterexamples/OptimalRelaxation.lean#L343) |
| --- | ---: | ---: |
| [式 (2.17)](../Tests/Counterexamples/OptimalRelaxation.lean#L354) 控制积分加终端误差平方 | $16+1=17$ | $A+e^{-2}<37/6<17$ |
| [式 (2.20)](../Tests/Counterexamples/OptimalRelaxation.lean#L360) 控制与松弛平方的积分 | $16+4=20$ | $A<31/6<20$ |

式 (2.17) 允许 $y(1)=e^{-1}\ne0$，终端误差计入代价。式 (2.20) 没有终端罚项。若逐点策略在某一问题中全程最优，其代价必须不高于该问题中每一条可行且代价可积的轨迹。代入表中右列，分别与两行严格不等式矛盾。[最终证明](../Tests/Counterexamples/OptimalRelaxation.lean#L366)保留反馈的逐点最优性，并证明沿恒定轨迹每个时刻的最优决策唯一，同时否定 `P.IsOptimal x u` 和 `D.IsOptimal x u δ`。这只需找出一个更优的对照策略。对照策略是否全程最优、两个问题的最优值以及一般近似比均未确定。

上述证明使用连续时间反馈。下文单独核对采样保持期间的实际输入及状态轨迹。

<a id="sampled"></a>

## 第 2.5 节 · 采样控制、零阶保持与采样间安全

下列结果是围绕式 (2.21) 的项目补充。优化器在采样时刻给出的输入满足哪些不等式、两个采样时刻之间实际发生什么、所有保持区间能否覆盖目标时域，需要分别证明。

### 从任意起点验证一段轨迹

[`IsForwardInvariantOn F C a b`](../ILeanSafeAutonomyCBF/Invariance/Interval.lean) 量化定义在 $[a,b]$ 上的每条解。若 $x(a)\in C$，则对所有 $t\in[a,b]$ 有 $x(t)\in C$。使用时取 $a\le b$，等号成立时只检查初值。`IsForwardInvariantFrom F C a` 量化 $[a,\infty)$ 上的每条解，$a=0$ 时与原有 `IsForwardInvariant` 等价。

[INV-009](TheoremIndex.md#inv-009) 将一条半轴解限制到 $[a,t]$，用各个有限区间的不变性得到半轴不变性。逆向推导可用 [INV-010](TheoremIndex.md#inv-010)，但需要保证每条从安全初值出发的区间解都能与某条半轴解在整段上一致。仅在一个起点成立的不变性，也不能自动用于其他起点的所有解。

<a id="case-16"></a>

### 反例十六 · 半轴解安全，有限区间解仍可能越界

[`IntervalEscape.ray_does_not_imply_interval`](../Tests/Interval.lean#L86) 取 $\dot x=x^2$、$C=(-\infty,1]$。零解是全局解。若某条全局解在时刻 $s$ 满足 $x(s)>1$，由 $\dot x\ge0$ 知随后一秒内 $x$ 仍大于 $1$。这一秒内 $(1/x)'=-1$，故 $1/x(s+1)=1/x(s)-1<0$，与正性矛盾。于是所有全局解都在 $C$ 内。

然而 $x(t)=1/(1-t)$ 是 $[0,1/2]$ 上的解，初值 $1$ 安全，末值 $2$ 越界。它不能延拓为半轴解。半轴上的全称命题因此没有涵盖这条有限区间解。

### 时间覆盖、输入与状态的端点约定

设 $t_n$ 严格递增，$u_n=k(t_n,x_n(t_n))$。第 $n$ 段在 $[t_n,t_{n+1}]$ 上使用冻结输入 $u_n$，满足 $\dot x_n=f(x_n)+g(x_n)u_n$。要求 $u_n\in U$，且 $x_n(t_{n+1})=x_{n+1}(t_{n+1})$。

| 对象 | Lean 接口 | 时间与端点 |
| --- | --- | --- |
| 采样时钟 | `Schedule`、`Covers` | 时刻可从任意实数开始。有限前缀包含最后一个端点。对无限多个有限保持段，覆盖半轴等价于 $t_n\to+\infty$。 |
| 实际命令 | `IsSampledFeedback`、`Schedule.hold` | 在 $[t_n,t_{n+1})$ 上使用 $u_n$。在 $t_{n+1}$ 立即使用新命令。 |
| 分段方程 | `IsExecution`、`IsHeldExecution` | 闭段左端取右导数，右端取左导数。两个导数可以不同。 |
| 拼接状态 | `Schedule.stitch`、`IsExecution.stitch_eq` | 切换点用新段初值，端点衔接使它也等于旧段末值。仅在已覆盖的时间域解释保持信号和状态。 |

[有限段安全定理 SD-010](TheoremIndex.md#sd-010) 从第一段的安全初值出发。假设第 $n$ 段起点安全，使用本段证书得到末点安全，利用端点相等将它传到下一段。归纳后，给定任意目标时刻，找到包含它的闭段即可。有限前缀需要最后一次衔接，无需证明此后存在解。对已给定的无限分段解，[SD-015](TheoremIndex.md#sd-015) 接受沿实际各段的安全证书，[SD-016](TheoremIndex.md#sd-016) 接受每一段对同一集合的区间前向不变性。

[SD-013](TheoremIndex.md#sd-013) 在相邻闭区间上拼接连续函数。[SD-014](TheoremIndex.md#sd-014) 再用时钟发散证明每个时刻都位于某个有限前缀的相对邻域内，得到半轴连续性。这里没有把切换点左右两侧的导数设为相等。

### 从 CBF 行得到单段证书

写 $C=\{z\mid b(z)\ge0\}$，并在闭段上定义本段实际行值

$$
B_n(t)=L_f b(x_n(t))+L_g b(x_n(t))u_n+\alpha(b(x_n(t))).
$$

设 $b$ 一阶连续可微，$r<0$ 时 $\alpha(r)\le0$。只假定段初状态安全，在该前提下验证 $B_n(t)\ge0$ 对整段成立，包含可能落在集合外的点。对 $y(t)=b(x_n(t))$，链式法则给出 $y'=B_n-\alpha(y)$。在 $y<0$ 处有 $y'\ge0$，由 [FND-011](TheoremIndex.md#fnd-011) 得 $y\ge0$。这就是式 (2.20) 和每个保持段共用的 [CBF-006](TheoremIndex.md#cbf-006)。结合时间覆盖和端点衔接即得 [SD-019](TheoremIndex.md#sd-019)。

[SD-020](TheoremIndex.md#sd-020) 给出一个可用于设计采样裕度的充分条件。设 $L_n\ge0$，$\Delta_n=t_{n+1}-t_n$，并分别证明

$$
B_n(t_n)\ge L_n\Delta_n,\qquad
B_n(t)\ge B_n(t_n)-L_n(t-t_n)\quad(t_n\le t\le t_{n+1}).
$$

于是 $B_n(t)\ge L_n(t_{n+1}-t)\ge0$。第二个不等式控制实际行值的下降，需独立验证。若仅假设初始行值非负，或推导下降界时已假定待证的整段安全性，都不能直接调用这一结论。

**裕度正例**　[`HeldMargin.safe`](../Tests/SampledData.lean#L116) 取 $\dot x=u$、$b(x)=x$、$\alpha(r)=r$，每秒更新一次 $u_n=1-x_n(t_n)$。从 $2$ 出发，首段为 $2-t$，此后恒为 $1$。取 $L_n=1$，首段 $B_0(t)=1-t$，初值裕度刚好够用。$t=1$ 时左导数为 $-1$，右导数为 $0$。Lean 同时验证了[状态连续](../Tests/SampledData.lean#L80)与[切换点不可微](../Tests/SampledData.lean#L93)。

<a id="sampled-integrator"></a>

### 单积分器的精确安全周期

[单积分器采样示例](../Examples/SampledIntegrator.lean#L97)固定 $\dot x=u$、$U=\mathbb R$、$x(0)=z_0\ge0$、$t_n=nT$、$T>0$。令 $z_n=x(t_n)$，每段命令取 $u_n=-z_n$。直接构造每段仿射解，再用同一段上两个解之差的导数为零证明唯一性。对任意符合这些要求的分段执行，

$$
x(t)=(1-(t-t_n))z_n,\qquad z_{n+1}=(1-T)z_n,\qquad z_n=(1-T)^n z_0 .
$$

* 若 $0<T\le1$，两个因子 $1-(t-t_n)$ 和 $(1-T)^n$ 都非负，故整段安全。$T=1$ 时首次更新后状态恒为零。
* 若 $T>1$ 且 $z_0>0$，则[首次更新](../Examples/SampledIntegrator.lean#L120)时 $z_1=(1-T)z_0<0$。若 $z_0=0$，任意正周期下[状态恒为零](../Examples/SampledIntegrator.lean#L130)。

[`safe_iff`](../Examples/SampledIntegrator.lean#L171) 保留了零初值这个特例。[`safe_period_iff`](../Examples/SampledIntegrator.lean#L180) 再对**全部非负初值**量化，得到精确条件 $0<T\le1$。每个初值都有[显式执行见证](../Examples/SampledIntegrator.lean#L64)。该阈值依赖本例的动力学、反馈增益和输入集。参见[导入与调用](LibraryUsage.md#sampled-integrator)，以及[长周期下两种量词的对照测试](../Tests/Counterexamples/SampledData.lean#L31)。

**充分条件的局限**　$T=1$、$z_0=1$ 时，首段状态为 $1-t$。对 $b(x)=x$、$\alpha(r)=r$，在 $t=1/2$ 时有 $u+x=-1/2$，但状态始终安全。[这一正例](../Tests/Counterexamples/SampledData.lean#L49)表明 SD-019 的整段行值条件一般不是安全性的必要条件。

<a id="case-17"></a>

### 反例十七 · 每次采样的 CBF 行可行，第一段就越界

[`sampled_not_safe`](../Tests/Counterexamples/SampledData.lean#L123) 取 $U=[-1,1]$、$T=2$、$z_0=1$、$b(x)=x$ 和 $\alpha(r)=r$。更新状态在 $1$ 与 $-1$ 之间交替，命令也始终属于输入盒，每次更新都有 $u_n+z_n=0$。然而首段 $x(t)=1-t$，因此

$$
x(3/2)=-1/2,\qquad x(2)=-1 .
$$

这个例子保证每次采样的输入和行值都通过检查，但第二个采样状态已经不安全。仅由该例还不能判断所有采样状态都安全的情形。

<a id="case-18"></a>

### 反例十八 · 每个采样状态安全且 CBF 行严格为正，段内仍然越界

[`safe_samples_unsafe_between`](../Tests/Counterexamples/SampledData.lean#L194) 保持同一动力学、输入盒、命令与轨迹，改用 $b(x)=x^2-1/4$ 和 $\alpha(r)=3r$。安全集为 $(-\infty,-1/2]\cup[1/2,\infty)$。Lean 已验证[该障碍函数的 CBF 证书](../Tests/Counterexamples/SampledData.lean#L162)。所有更新状态均满足 $z_n^2=1$，故[每次采样](../Tests/Counterexamples/SampledData.lean#L179)都有

$$
b(z_n)=3/4,\qquad B_n(t_n)=2z_n(-z_n)+3(3/4)=1/4>0.
$$

首段从 $1$ 连续移动到 $-1$，在 $t=1$ 经过 $0$，此时 $b(0)=-1/4<0$。因此在采样点同时检查状态安全、输入界和严格正的行值，仍不能保证采样间安全。反例十七、十八检验实际输入和 CBF 行，不要求这些输入是某个指定代价的最优解。

<a id="case-19"></a>

### 反例十九 · 严格递增的采样时刻未必覆盖半轴

[`AccumulatingClock.misses_one`](../Tests/SampledData.lean#L145) 取 $t_n=1-1/(n+1)$。它从零开始严格递增，但每个 $t_{n+1}<1$，没有任何一段包含时刻 $1$。因此，哪怕所有已经执行的段都安全，也无法从这些段推出时刻 $1$ 及其后的安全性。[SD-005](TheoremIndex.md#sd-005) 明确给出了本时钟模型中覆盖整个半轴的充要条件。

本节完成[路线 7](BookMap.md#step-7)的五项验收。证明以实际执行及相应的区间证据为前提，不保证任意优化器都会给出足够的采样裕度，也没有断言下一次优化必定可行。

<a id="nagumo"></a>

## 式 (2.6) · 正则边界上的 Nagumo 判据

原书印刷第 8 页，PDF 第 25 页。记 $C=\{z\mid b(z)\ge 0\}$。项目的[正则边界判据](../ILeanSafeAutonomyCBF/Invariance/Nagumo.lean)处理单个光滑不等式描述的固定集合，采用沿已定义解的不变性。一般闭集的切锥判据不在此结果的范围内。

### 怎样选用两个方向

**必要性。** 设 $x$ 是从时刻 $a$ 起的解，时间域包含 $[a,a+\varepsilon)$，其中 $\varepsilon>0$。若 $b$ 在 $z=x(a)$ 可微、$b(z)=0$ 且解在起点右侧充分近处安全，则对充分小的 $h>0$ 有

$$
\frac{b(x(a+h))-b(z)}{h}\ge 0.
$$

由链式法则，取右极限得到 $Db(z)F(a,z)\ge0$。[INV-011](TheoremIndex.md#inv-011) 只用这条解，不要求上升方向、解的唯一性或局部 Lipschitz 性。

从集合不变性推到某个零水平点时，还须找到穿过该点、定义在不变性所量化的时间域上的解。[INV-012](TheoremIndex.md#inv-012) 要求 $[a,d]$ 上有解且 $a<d$。[单点区间](../Tests/Nagumo.lean#L44)对任何向量场都不变，无法排除向外速度。[INV-013](TheoremIndex.md#inv-013) 要求 $[a,\infty)$ 上有解。[反例十六的补充证明](../Tests/Interval.lean#L93)取 $\dot x=x^2$ 和 $b(x)=1-x$。零解全局存在，所有半轴解都满足 $x\le1$，但 $Db(1)f(1)=-1$。从 $1$ 出发没有半轴解，所以这里不能调用 INV-013。

**充分性。** 设 $F$ 对时间和状态联合局部 Lipschitz，$b\in C^1$，每个零水平点 $z$ 都有方向 $v$ 使 $Db(z)v>0$。若所有 $t\ge a$ 和所有零水平点均满足 $Db(z)F(t,z)\ge0$，则 $C$ 从 $a$ 起前向不变。[INV-014](TheoremIndex.md#inv-014) 用 $s=t-a$ 将解平移到零时刻，复用 [INV-004](TheoremIndex.md#inv-004)。推论约束所有已有的半轴解，不构造解。

### 何时可以写成充要条件

在上述光滑性与正则性条件下，额外的可解性仅用于必要性。两种向量场要分别选择起始时刻。

| 向量场 | 所需的半轴解 | 等价结论 |
| --- | --- | --- |
| [自治场 INV-016](TheoremIndex.md#inv-016) | 每个零水平点 $z$ 从 $0$ 起有解。`IsForwardComplete` 足以提供这些解。 | $C$ 从 $0$ 起不变，当且仅当每个零水平点都满足 $Db(z)f(z)\ge0$。 |
| [时变场 INV-015](TheoremIndex.md#inv-015) | 对每个 $t\ge a$ 和零水平点 $z$，有从 $(t,z)$ 出发的解。 | $C$ 从每个 $t\ge a$ 起不变，当且仅当所有这些 $(t,z)$ 都满足 $Db(z)F(t,z)\ge0$。 |

[调用测试](../Tests/Nagumo.lean#L66)对 $b(x)=x$ 和常速度 $\dot x=c$ 推出 $C$ 不变当且仅当 $c\ge0$，并分别检验相切和向外两种速度。

<a id="case-20"></a>

### 反例二十 · 退化表示会掩盖向外速度

[`DegenerateBoundary.degenerate_boundary`](../Tests/Counterexamples/DegenerateBoundary.lean#L48) 取 $b(x)=x^3$，$\dot x=-1$。向量场局部 Lipschitz，任意初值都有全程解。唯一零水平点为 $0$，而 $Db(0)v=0$ 对每个方向都成立。因此边界导数非负，但不存在严格上升方向。从 $x(0)=0$ 出发有 $x(t)=-t$，所有 $t>0$ 都已离开 $[0,\infty)$。

[同一集合的正则表示](../Tests/Counterexamples/DegenerateBoundary.lean#L32)取 $\tilde b(x)=x$，此时 $D\tilde b(0)(-1)=-1$，立即检出向外速度。这个例子说明，若去掉正则性，单靠定义函数的一阶导数符号可能无法判断安全性。它与几何切锥判据相容。

<a id="case-21"></a>

### 反例二十一 · 时变场从零时刻安全仍可能无法安全重启

[`InitialTimeCounterexample.zero_start_not_all_times`](../Tests/Counterexamples/InitialTime.lean#L70) 取 $b(x)=x$，$p(t)=[t(t-1)]^2$，$F(t,x)=p'(t)=2t(t-1)(2t-1)$。任意起点 $(a,z)$ 都有解 $x(t)=z+p(t)-p(a)$。当 $a=0$ 且 $z\ge0$ 时，[每条解](../Tests/Counterexamples/InitialTime.lean#L51)都满足 $x(t)=z+p(t)\ge0$。

然而 $F(3/4,0)=-3/16$。若在 $a=3/4$ 时[从边界重新出发](../Tests/Counterexamples/InitialTime.lean#L65)，则 $x(1)=-9/256<0$。零时刻的安全初值在 $3/4$ 时的状态均至少为 $9/256$，没有到达这个边界点。因此，仅从零时刻的不变性不能推出时变场在所有后续时刻的边界条件。

<a id="state-domain"></a>

## 式 (2.11) · 状态域与安全集

原书印刷第 11 页，PDF 第 28 页。$X$ 是闭状态约束集，$U$ 是闭输入约束集。式 (2.12) 另用 $b$ 定义 $C=\{z\mid b(z)\ge0\}$。给定反馈 $k$ 后，记 $F(t,z)=f(z)+g(z)k(t,z)$。实际输入属于 $U$、解存在、解保持在 $C$ 内、解保持在 $X$ 内是四个不同的命题。

[系统结构](../ILeanSafeAutonomyCBF/Dynamics/ControlAffine.lean#L17)在整个赋范空间 $E$ 上给出动力学。应用将 $X$ 作为外部集合传入，并另行验证闭性。即使某条解离开 $X$，它仍可以是环境空间内的解。若预先把“始终在 $X$ 内”放进解的定义，越界轨迹会在证明之前就被排除。

### 从安全性得到状态约束的两条路径

| 已有条件 | 初值 | 沿同一条解的结论 |
| --- | --- | --- |
| $C$ 对 $F$ 前向不变，$C\subseteq X$ | $x(0)\in C$ | 先用不变性得到 $x(t)\in C$，再用包含关系得到 $x(t)\in X$。见 [INV-017](TheoremIndex.md#inv-017)。 |
| $C$ 和 $X$ 分别对同一个 $F$ 前向不变 | $x(0)\in C\cap X$ | 将两份不变性证明用于同一条解，得到 $x(t)\in C\cap X$。见 [INV-002](TheoremIndex.md#inv-002)。 |

两条路径都对已有的 $[0,\infty)$ 解和全部 $t\ge0$ 成立，集合推理本身不需要闭性。若从初值要求解存在，可另用 [INV-001](TheoremIndex.md#inv-001) 和前向完备性。若手里只有有限时域的 [OCP 可行轨迹](../Tests/StateDomain.lean#L28)，直接将 $C\subseteq X$ 应用于每个 $t\in[0,T]$ 的安全证据即可，无需假设轨迹能延拓。

**有界域检验。** 取单积分器 $\dot x=u$，反馈 $u=-x$。CBF 给出 $[0,\infty)$ 不变，CLF 给出 $|x(t)|\le e^{-t}|x(0)|$，故 $[-1,1]$ 也不变。[交集证明](../Tests/StateDomain.lean#L54)得到 $[0,1]$ 不变。再由 $[0,1]\subseteq[0,2]$ 和[全程解的构造](../Tests/StateDomain.lean#L63)，每个 $z\in[0,1]$ 都有一条留在 $[0,2]$ 内的全程解。

<a id="case-22"></a>

### 反例二十二 · 输入合规且保持安全集仍可越过状态上限

[审查报告第 9 页](第2章_CBF理论库只读审查报告_54b307b.pdf)取 $\dot x=u$，$U=\{1\}$，$X=[0,1]$，$b(x)=x$，$\alpha(r)=r$。唯一允许的输入 $u=1$ 在每个 $x\in C=[0,\infty)$ 都满足 $1+x\ge0$。[实际输入与 CBF 证书](../Tests/Counterexamples/StateDomain.lean#L25)给出 $C$ 的前向不变性。闭环前向完备，$X$ 闭且有界。

[`StateDomainCounterexample.safe_but_leaves_domain`](../Tests/Counterexamples/StateDomain.lean#L45) 证明从 $0\in C\cap X$ 出发的解为 $x(t)=t$。它在 $t=1$ 仍属于 $X$，每个 $t>1$ 都属于 $C$ 而不属于 $X$。此时 $C\not\subseteq X$，$X$ 与 $C\cap X$ 都不具备前向不变性。

<a id="case-23"></a>

### 反例二十三 · 不变子集不能保证整个状态域不变

[`StateDomainTest.larger_domain_not_invariant`](../Tests/StateDomain.lean#L70) 沿用有界域检验中的反馈 $u=-x$。取不变集 $C=[0,1]$，扩大到紧集 $X=[0,1]\cup\{4\}$。从 $C$ 出发的每条解都留在 $X$ 内，满足 INV-017。然而，从 $4\in X\setminus C$ 出发的解 $x(t)=4e^{-t}$ 在 $t=\log 2$ 时等于 $2\notin X$。因此不能把 INV-017 的初值条件从 $x(0)\in C$ 放宽到 $x(0)\in X$。

<a id="piecewise"></a>

## 第 2.5 节补充 · 有限分段执行与经典 OCP

式 (2.17)–(2.20) 的[经典接口](#ocp)保持原有含义。项目补充分段接口，用于检验采样执行、输入跳变和切换点处的解。两种模型均先查约束可行性，再查目标代价是否可积。

### 怎样拼接有限段

取 $0=t_0<t_1<\cdots<t_{N+1}=T$，$N$ 是末段编号，$N=0$ 表示只有一段。`Schedule` 和各段数据仍以自然数索引，证明只要求编号 $0$ 至 $N$ 的执行证据。无需时钟发散，也不要求第 $N+1$ 段有解。

| 对象 | 约定与检查 |
| --- | --- |
| [`PiecewiseAdmissible`](../ILeanSafeAutonomyCBF/OptimalControl/Piecewise.lean#L52) | 首段从指定初值出发。每段在闭区间上用自己的 $u_i(t)$ 满足动力学与输入盒。所有内部接点满足 $x_i(t_{i+1})=x_{i+1}(t_{i+1})$。允许段内输入随时间变化，零阶保持取常值。 |
| [`prefixStitch`](TheoremIndex.md#sd-021) | 对 $t_i\le t<t_{i+1}$ 读取第 $i$ 段。内部更新立刻采用新控制和新松弛。$T$ 处取[最后一段的末值](TheoremIndex.md#sd-022)。只在 $[0,T]$ 上解释执行。 |
| [原分段问题](../ILeanSafeAutonomyCBF/OptimalControl/Piecewise.lean#L63) | 拼接后的状态在整个闭区间满足 $b(x(t))\ge0$。 |
| [分段 OCP-CBF](../ILeanSafeAutonomyCBF/OptimalControl/Piecewise.lean#L71) | 每个闭段用本段的状态、控制和松弛验证两行，包括右端旧值和下一段起点新值。这个条件强于仅在切换点检查新值，也强于仅检查采样时刻。 |

状态衔接保证[连续性](TheoremIndex.md#ocp-017)。[实际输入](TheoremIndex.md#ocp-016)和[实际两行](TheoremIndex.md#ocp-020)在整段上按活动段读取。若初值安全且 $r<0$ 时 $\alpha(r)\le0$，[OCP-015](TheoremIndex.md#ocp-015) 先用 [CBF-006](TheoremIndex.md#cbf-006) 证明每段从安全初值出发可保安全，再用 [SD-010](TheoremIndex.md#sd-010) 传递到终点。实现将辅助轨迹的编号限制为 $\min(i,N)$，末次衔接仅用同一末值与自身相等。

### 什么时候能用同一条轨迹证明经典可行性

给定分段执行，记 $F_i(t,z)=f(z)+g(z)u_i(t)$，$z_i=x(t_{i+1})$。[OCP-018](TheoremIndex.md#ocp-018) 给出充要条件

$$
\operatorname{Admissible}(x,u)
\quad\Longleftrightarrow\quad
\forall i<N,\quad F_i(t_{i+1},z_i)=F_{i+1}(t_{i+1},z_i).
$$

必要性来自同一经典导数限制到左右两段后的唯一性。充分性利用速度相等，把旧段右端的速度换为新控制产生的速度，使各闭段都满足同一实际向量场的方程，再用 [DYN-004](TheoremIndex.md#dyn-004) 逐段合并。由此可以传递[原 OCP 约束](TheoremIndex.md#ocp-019)和 [OCP-CBF 约束](TheoremIndex.md#ocp-021)。这里只讨论给定见证，两类优化问题的最优值没有因此建立等价关系。

[允许跳变的正例](../Tests/Piecewise.lean#L102)取零漂移、零输入增益。命令从 $-1$ 跳到 $1$，松弛从 $3$ 跳到 $0$，左右速度仍同为零，两种经典可行性均成立。一般地，控制差落在 $g(z_i)$ 的核中即可匹配速度。

### 可积性和两种目标的加和

令 $L$ 为运行代价，$w$ 为权重，$K$ 为目标。按实数体积测度，有限个切换点不会改变积分。每个目标在全程可积当且仅当相应的局部被积函数在每个执行段可积，见 [OCP-022](TheoremIndex.md#ocp-022) 和 [OCP-024](TheoremIndex.md#ocp-024)。对第二个目标直接检验含松弛罚的组合函数。可积时分别有

$$
J=\sum_{i=0}^N\int_{t_i}^{t_{i+1}} L(\lVert u_i(t)\rVert)\,dt
+w\lVert x_N(T)-K\rVert^2,
$$

$$
J_{\mathrm{CBF}}=\sum_{i=0}^N\int_{t_i}^{t_{i+1}}
\bigl[L(\lVert u_i(t)\rVert)+w\delta_i(t)^2\bigr]\,dt.
$$

[原代价](TheoremIndex.md#ocp-023)只在 $T$ 计一次终端罚，[松弛代价](TheoremIndex.md#ocp-025)没有终端罚。两式均无需切换速度匹配。[数值回归](../Tests/PiecewiseCost.lean#L101)取两个单位时间段，$u=(1,0)$、$\delta=(4,2)$，$L(r)=r$，$w=1$，末态为 $1$，目标为 $0$。得到 $J=1+0+1=2$ 与 $J_{\mathrm{CBF}}=(1+16)+(0+4)=21$。这两个数是给定见证的代价。

<a id="case-24"></a>

### 反例二十四 · 安全、连续且可积的折点轨迹仍非经典解

取 $\dot x=u$，$U=[-1,1]$，$x(0)=2$，$T=2$，$K=1$，$b(x)=x$，$\alpha(r)=r$，$V=(x-1)^2$，$\varepsilon=1$，$\delta=0$。第一段 $x=2-t$、$u=-1$，第二段 $x=1$、$u=0$。在 $t=1$ 处两段状态均为 $1$，实际输入切换为 $0$。

- 第一段的 CBF 行取值为 $1-t\ge0$。令 $q=1-t\in[0,1]$，CLF 行取值为 $q^2-2q\le0$。第二段两行分别为 $1$ 和 $0$。[两种分段可行性](../Tests/Counterexamples/Piecewise.lean#L121)均成立。取 $L(r)=r$ 和 $w=1$，[两个代价](../Tests/Counterexamples/Piecewise.lean#L192)均可积且等于 $1$。
- [终点检验](../Tests/Counterexamples/Piecewise.lean#L138)故意在未执行的第三段填入输入 $7$ 与状态 $99$。$t=2$ 仍取第二段的 $u=0$ 和 $x=1$，没有额外的输入或衔接义务。
- [左导数为 $-1$，右导数为 $0$](../Tests/Counterexamples/Piecewise.lean#L147)。因此对任意向量场，同一条拼接轨迹都不能成为整段经典解。即使更换输入和松弛也无济于事。[另一条轨迹](../Tests/Counterexamples/Piecewise.lean#L104)取 $x\equiv2$、$u\equiv0$、$\delta\equiv1$，证明这两个经典问题仍各自可行。

<a id="time-order"></a>

## 第 2.5 节补充 · 松弛 CLF 估计的时间方向

<a id="case-25"></a>

### 反例二十五 · 交换起点和终点后，两条上界都可能失效

[函数值界 RCLF-003](TheoremIndex.md#rclf-003) 和[跟踪误差界 RCLF-006](TheoremIndex.md#rclf-006) 都要求 $a\le t$。设解的时间域为 $I$。在 Lean 中，`Set.Icc a t` 表示满足 $a\le s\le t$ 的时刻集合。若 $a>t$，它是空集，因此 $[a,t]\subseteq I$ 和 $\forall s\in[a,t],\ \delta(s)\le M$ 都成立，不能由这两个条件推出时间次序。

[沿解证明](../Tests/Counterexamples/ReversedInterval.lean#L24)采用单积分器 $\dot x=u$、反馈 $u=-x$、解 $x(s)=e^{-s}$，取 $I=[0,\infty)$、$V(z)=z^2$、$c=c_1=1$、目标 $K=0$、$\delta\equiv0$ 和 $M=0$。此时 $v(s)=e^{-2s}$，在整个半轴上都有 $v'(s)+v(s)=-e^{-2s}\le0$，且 $\lVert x(s)-K\rVert^2=v(s)$。两个时刻都属于解的时间域，松弛上界在整个半轴上也成立。

取 $a=1,t=0$。[形式化计算](../Tests/Counterexamples/ReversedInterval.lean#L57)给出的函数值估计右端为 $e^{-(0-1)}e^{-2}=e^{-1}$。若删去时间次序条件，将分别得到

$$
1=v(0)\le e^{-1}<1,\qquad
1=\lVert x(0)-K\rVert\le\sqrt{e^{-1}}<1.
$$

[反向检验](../Tests/Counterexamples/ReversedInterval.lean#L63)同时否定这两个上界。证明中积分因子给出的辅助函数随时间非增，倒换起点和终点就无法沿用原来的不等号方向。[正向和单点检验](../Tests/Counterexamples/ReversedInterval.lean#L45)直接调用两条原定理，覆盖 $a<t$ 和 $a=t$。当 $a=t$ 时，函数值界退化为等式，跟踪界由终点的二次下界给出。

<a id="violation"></a>

## 式 (2.9)–(2.10) · 障碍违反量、集合距离与有限时间进入

原书印刷第 10 页，PDF 第 27 页。设 $C=\{z:b(z)\ge0\}$，沿给定轨迹记 $y(t)=b(x(t))$。区分三个问题。

| 问题 | 数学表述 | 足够的证据 |
| --- | --- | --- |
| 违反量是否趋零 | $D_b(x(t))\to0$，其中 $D_b(z)=\max(0,-b(z))$ | [正衰减率和沿解不等式](TheoremIndex.md#cbf-008) |
| 轨迹是否接近安全集 | $d(x(t),C)\to0$ | 在上一行基础上再证[误差界](TheoremIndex.md#cbf-009)或[紧集条件](TheoremIndex.md#cbf-010) |
| 是否在有限时间进入 | $\exists T\ge a,\ x(T)\in C$ | 需要保证某个有限时刻实际达到安全阈值。单靠前两行不足，见[反例二十七](#asymptotic-entry) |

### 对有符号函数使用积分因子

在整个 $[a,\infty)$ 上，假设 $y$ 有域内导数且 $y'(s)+c\,y(s)\ge0$，包括 $x(s)\notin C$ 的时刻。令 $v=-y$，则 $v'+cv\le0$。[FND-003](TheoremIndex.md#fnd-003) 给出 $v(t)\le e^{-c(t-a)}v(a)$。因指数因子为正，在不等式两边取正部即可得到 [CBF-007](TheoremIndex.md#cbf-007) 的估计

$$
0\le D_b(x(t))\le e^{-c(t-a)}D_b(x(a)),\qquad t\ge a.
$$

这里 $-b$ 在安全集内可以为负，不能直接当作到集合的距离。证明不需要 $D_b\circ x$ 在过零点可微，见[穿过边界的测试](../Tests/Counterexamples/AsymptoticEntry.lean#L78)。若初值安全，右端恒为零。若初值不安全且 $c>0$，右端趋零。仅在安全集上验证输入选择的[定理 2.1](TheoremIndex.md#cbf-001)没有给出集外的微分不等式。

<a id="violation-far"></a>

### 反例二十六 · 违反量趋零，到安全集及其边界的距离恒为一

在欧氏平面取 $\dot\xi=1,\ \dot\eta=0$，$b(\xi,\eta)=-\eta e^{-\xi}$。从 $(0,1)$ 出发的[解](../Tests/Counterexamples/BarrierDistance.lean#L35)是 $x(t)=(t,1)$。因指数因子严格为正，$C=\{\eta\le0\}$，[拓扑边界](../Tests/Counterexamples/BarrierDistance.lean#L58)为 $\{\eta=0\}$。沿解有

$$
y(t)=-e^{-t},\qquad y'(t)+y(t)=0,\qquad D_b(x(t))=e^{-t}\longrightarrow0.
$$

任取 $z=(\xi,\eta)\in C$，欧氏距离至少为 $1-\eta\ge1$。点 $(t,0)$ 同时属于 $C$ 和 $\partial C$，到它的距离恰为 $1$。由[两个距离等式](../Tests/Counterexamples/BarrierDistance.lean#L80)得到

$$
d(x(t),C)=d(x(t),\partial C)=1.
$$

[Lean 证明](../Tests/Counterexamples/BarrierDistance.lean#L90)验证了光滑性、解、导数、违反量极限及两个距离均不趋零。轨迹沿水平方向远去，竖直偏差保持不变，定义函数中的因子 $e^{-\xi}$ 却不断减小。这个例子排除了由线性衰减直接推出集合吸引的推断。它从集外出发，与安全初值的前向不变性相容。

### 两种足以推出距离趋零的附加条件

1. **沿轨迹的统一误差界。** 假设 $C$ 非空。给定一个在零点连续且 $\omega(0)=0$ 的固定函数。若对所有充分大的 $t$ 都有 $d(x(t),C)\le\omega(D_b(x(t)))$，由夹逼得到距离趋零。例如 $m\,d(x(t),C)\le D_b(x(t))$ 且 $m>0$ 时可取 $\omega(r)=r/m$。若该界自 $a$ 起成立，距离上界为 $e^{-c(t-a)}D_b(x(a))/m$。仅由 $b$ 为 $L$-Lipschitz 得到的 $D_b(z)\le Ld(z,C)$ 方向相反。[CBF-009](TheoremIndex.md#cbf-009) 使用实值 `Metric.infDist`，Mathlib 约定其对空集为零，几何解释须单独核对非空性。
2. **轨迹最终留在紧集内。** 假设存在紧集 $K$，对所有充分大的 $t$ 有 $x(t)\in K$，且 $b$ 在 $K$ 上连续。$D_b$ 在 $K$ 取得最小值，该值只能为零，因此 $K\cap C$ 非空。对任意 $\epsilon>0$，$K$ 内满足 $d(z,C)\ge\epsilon$ 的点构成紧集。若非空，则其上 $D_b$ 的最小值严格为正，与轨迹上违反量趋零合用可知轨迹最终避开该集。若为空，距离界已成立。[CBF-010](TheoremIndex.md#cbf-010) 同时证明了安全点存在和距离趋零，未给出统一速率。

两条结论控制到 $C$ 的距离。若轨迹进入内部，距离可以为零而到边界的距离为正。若想在单个时刻从距离为零反推成员关系，还需集合闭且非空，例如 $b$ 连续且 $C$ 非空。

<a id="asymptotic-entry"></a>

### 反例二十七 · 距离指数趋零，仍无有限进入时刻

取 $\dot x=-x$、$b(z)=z$、$C=[0,\infty)$ 和 $x(0)=-1$。沿[解](../Tests/Counterexamples/AsymptoticEntry.lean#L20) $x(t)=-e^{-t}$，式 (2.9) 在 $c=1$ 时取等号，且

$$
d(x(t),C)=D_b(x(t))=e^{-t}>0\qquad(t\ge0).
$$

[误差界](../Tests/Counterexamples/AsymptoticEntry.lean#L28)可取 $\omega(r)=r$，[紧集](../Tests/Counterexamples/AsymptoticEntry.lean#L56)可取 $[-1,0]$。两个充分条件都成立，轨迹却[从未进入安全集](../Tests/Counterexamples/AsymptoticEntry.lean#L65)。紧集中的安全点 $0$ 是极限点。

**有限时间条件举例（数学说明）**　若 $y(a)<0$，进入前始终有 $y'\ge\kappa>0$，且轨迹存在至 $T=a+D_b(x(a))/\kappa$，则最迟在 $T$ 进入。否则在 $[a,T]$ 上由中值定理得到 $y(T)\ge y(a)+\kappa(T-a)=0$，矛盾。此处要求区间连续和内部可微。进入后能否一直安全，还要从进入时刻验证保持条件。该时间界和原书另提的分数次幂条件不在本次机证范围内。

<a id="attainment"></a>

## 式 (2.13) 与 (2.16) · 极值条件何时给出实际输入

定义 2.3 和定义 2.4 分别见原书印刷第 11、13 页，PDF 第 28、30 页。固定状态 $x$，将两行写成

$$
B_x(u)=L_fb(x)+L_gb(x)u+\alpha(b(x)),\qquad
D_x(u)=L_fV(x)+L_gV(x)u+c_3 V(x).
$$

要选出安全输入，需找到 $u\in U$ 使 $B_x(u)\ge0$。要选出硬 CLF 输入，需找到 $u\in U$ 使 $D_x(u)\le0$。若上确界严格大于零或下确界严格小于零，由确界的定义，分别可找到满足严格不等式的输入。困难在于确界刚好等于零，此时必须有某个允许输入实际取到零，才能满足相应的非严格不等式。

### 共同的闭非紧输入集

[审查报告第 9 页](第2章_CBF理论库只读审查报告_54b307b.pdf)取

$$
U=\{(a,c)\in\mathbb R^2:a\ge0,\ c\ge0,\ ac\ge1\},
\qquad \dot x=-x-a.
$$

三个连续不等式给出[闭性](../Tests/Counterexamples/Unattained.lean#L25)。对每个 $s>0$，[输入 $(s,1/s)$](../Tests/Counterexamples/Unattained.lean#L30) 都属于 $U$，但每个允许输入都有 $a>0$。若 $U$ 紧，连续投影 $(a,c)\mapsto a$ 将取到正的最小值 $m$。取 $s=m/2$ 即产生矛盾，故 [$U$ 非紧](../Tests/Counterexamples/Unattained.lean#L43)。这里 $s\downarrow0$ 时第二坐标趋向无穷大，输入在平面内没有相应的有限极限点。输入集的闭性与第一坐标取值范围 $(0,\infty)$ 并不矛盾。

[系统定义](../Tests/Counterexamples/Unattained.lean#L49)取 $f(x)=-x$ 和常值输入映射 $g(x)(a,c)=-a$。[极限证明](../Tests/Counterexamples/Unattained.lean#L69)在扩展实数中沿 $s\downarrow0$ 证明 $ks\to0$，相当于可取见证序列 $(1/n,n)$，$n\ge1$。以下两例在同一系统上分别验证两条定义。

<a id="unattained-cbf"></a>

### 反例二十八 · CBF 上确界为零，安全输入集为空

取 $b(x)=x$ 和 $\alpha(r)=r$，则安全集为 $C=[0,\infty)$。边界处 $L_gb=(-1,0)\ne0$。对所有 $x\in C$ 和所有允许输入，

$$
B_x(a,c)=-x-a+x=-a<0,\qquad
\sup_{u\in U}B_x(u)=0.
$$

每个行值都小于零，给出上确界的上界。令 $a=s$ 时行值 $-s$ 趋零，给出反向界。Lean 验证了[完整的定义 2.3 证书](../Tests/Counterexamples/Unattained.lean#L87)，并证明[每个安全状态的 `safeInputs` 都是空集](../Tests/Counterexamples/Unattained.lean#L95)。这排除了从定义 2.3 直接推导安全输入存在的做法。定理 2.1 中关于实际输入的假设在本例无法满足。

<a id="unattained-clf"></a>

### 反例二十九 · CLF 下确界为零，负状态没有硬下降输入

取 $V(x)=x^2$ 和 $(c_1,c_2,c_3)=(1,1,2)$。两条二次界都取等号。沿相同的动力学，

$$
D_x(a,c)=2x(-x-a)+2x^2=-2xa.
$$

| 状态 | 允许输入的行值 | 能否满足 $D_x\le0$ |
| --- | --- | --- |
| $x<0$ | 严格为正，沿 $(s,1/s)$ 趋零，下确界为零 | [没有允许输入满足](../Tests/Counterexamples/Unattained.lean#L119) |
| $x=0$ | 恒为零 | 全部满足 |
| $x>0$ | 严格为负 | [全部满足](../Tests/Counterexamples/Unattained.lean#L127) |

因此下确界在所有状态都非正，[定义 2.4 的完整证书](../Tests/Counterexamples/Unattained.lean#L109)成立。这里固定定义中的衰减系数 $c_3=2$。[反例二](#case-2)说明给定控制器可能选错输入，本例在负状态排除了所有合格输入。负状态恰在本例的安全集之外，定义 2.4 仍须覆盖它们。

### 在紧输入集上可以证明什么

固定 $x$ 后，$B_x$ 和 $D_x$ 关于输入都是连续仿射函数。若 $U$ 为空，扩展实数的上确界为 $-\infty$，下确界为 $+\infty$。因此在给定安全点，CBF 证书排除了空输入集。CLF 证书在任意给定状态都排除了空输入集。再假设 $U$ 紧，由连续函数的极值定理得到

- [CBF-011](TheoremIndex.md#cbf-011) 给出 $u_B\in U$，满足 $B_x(u_B)=\max_{u\in U}B_x(u)\ge0$，需要 $x\in C$。
- [CLF-005](TheoremIndex.md#clf-005) 给出 $u_D\in U$，满足 $D_x(u_D)=\min_{u\in U}D_x(u)\le0$，允许任意 $x$。

[紧盒对照](../Tests/Attainment.lean#L19)保留 $\dot x=-x-a$，将允许输入**改为**标量 $a\in[0,1]$。这改变了可行域，新增端点 $a=0$，也限制了上界。此时[安全状态的 CBF 最大值](../Tests/Attainment.lean#L56)和[负状态的 CLF 最小值](../Tests/Attainment.lean#L65)都由 $a=0$ 取得。[QP-008 的调用](../Tests/Attainment.lean#L100)还验证了式 (2.21) 在每个安全点都有可行决策。

两条取值定理各自给出单个输入，不要求 $u_B=u_D$。[联合可行性](#joint)需要另外验证。[QP-008](TheoremIndex.md#qp-008) 只需一个安全输入和自由的 CLF 松弛量。逐点可行也不能直接保证存在满足正则性要求的反馈或全局解。

<a id="jumping-feedback"></a>

## 式 (2.21) · 逐点唯一性与反馈正则性

<a id="case-30"></a>

### 反例三十 · 每个状态都有唯一最优解，反馈仍在安全集内部跳变

[审查报告第 12 页](第2章_CBF理论库只读审查报告_54b307b.pdf)提出的例子检验一个具体推断。即使式 (2.21) 在每个状态都有唯一最优决策，能否直接把逐点最优输入当成 [FB-002](TheoremIndex.md#fb-002) 所要求的局部 Lipschitz 反馈？下面的例子表明，连连续性都无法保证。此例是项目对原书印刷第 16 页、PDF 第 33 页的补充检验。

#### 从控制仿射系统到二次规划

令状态为 $y\in\mathbb R$，输入 $u=(a,c)\in[-1,1]^2$，松弛量 $d\in\mathbb R$。取 $b(y)=y$、$\alpha(r)=r$、$V(y)=y^2$、$\epsilon=2$，目标为零。动力学为

$$
\dot y=-y-1-|y-1|+a+(y-1)c.
$$

[系统与输入盒](../Tests/Counterexamples/JumpingFeedback.lean#L24)采用 `EuclideanSpace ℝ (Fin 2)`，使 $\lVert u\rVert^2=a^2+c^2$。这一步很重要，普通乘积类型 `ℝ × ℝ` 的默认范数是最大范数。将[同一组数据](../Tests/Counterexamples/JumpingFeedback.lean#L59)代入 `D.pointwise y` 得到

$$
\begin{aligned}
 B_y(a,c)&=\dot y+y=a+(y-1)c-1-|y-1|,\\
 R_y(a,c)&=2y\dot y+2y^2=2yB_y(a,c),\\
 \min_{a,c,d}\quad &a^2+c^2+d^2\\
 \text{约束}\quad &-1\le a,c\le1,\quad B_y(a,c)\ge0,\quad R_y(a,c)\le d .
\end{aligned}
$$

Lean 已验证[两行公式](../Tests/Counterexamples/JumpingFeedback.lean#L81)、[代价](../Tests/Counterexamples/JumpingFeedback.lean#L101)及[有限维二次规划表示](../Tests/Counterexamples/JumpingFeedback.lean#L214)，并给出[定义 2.3 的证书](../Tests/Counterexamples/JumpingFeedback.lean#L129)和[定义 2.4 的证书](../Tests/Counterexamples/JumpingFeedback.lean#L139)。在控制方向上，$L_gb=(1,y-1)$ 始终非零。

#### 为什么最优输入必须跳变

盒内有 $a\le1$ 和 $(y-1)c\le|y-1|$。因此 $B_y\le0$，可行性又要求 $B_y\ge0$。[两项必须同时取等](../Tests/Counterexamples/JumpingFeedback.lean#L148)，即 $a=1$ 且 $(y-1)c=|y-1|$。此时 $B_y=R_y=0$，故 $d\ge0$，最优松弛量为零。

| 状态 | 可行的第二分量 $c$ | 唯一最优决策 $(a,c,d)$ | 最小代价 |
| --- | --- | --- | --- |
| $y<1$ | 只能取 $-1$ | $(1,-1,0)$ | $2$ |
| $y=1$ | 任意 $c\in[-1,1]$ | $(1,0,0)$ | $1$ |
| $y>1$ | 只能取 $1$ | $(1,1,0)$ | $2$ |

[切换点之外](../Tests/Counterexamples/JumpingFeedback.lean#L161)，硬约束已唯一确定输入。[切换点上](../Tests/Counterexamples/JumpingFeedback.lean#L171)，第二分量从硬约束中消失，最小化 $c^2$ 选出 $c=0$。[显式最优解](../Tests/Counterexamples/JumpingFeedback.lean#L184)提供最优性证明。[QP-010 的调用](../Tests/Counterexamples/JumpingFeedback.lean#L198)以紧盒、逐点可行性、正罚权和平方控制代价证明整个决策对唯一。[最优解等价式](../Tests/Counterexamples/JumpingFeedback.lean#L202)将二者结合。

#### 哪个假设失效，哪些结论仍成立

对任意固定 $t\ge0$，任何满足 `D.FeasibleFeedback κ δ` 的控制律在安全集 $C=[0,\infty)$ 内都有

$$
\lim_{y\to1^-}\kappa(t,y)=(1,-1),\qquad
\lim_{y\to1^+}\kappa(t,y)=(1,1).
$$

由于 $1$ 是安全集内点，两侧都只需考虑安全状态。改变 $\kappa(t,1)$ 的值、放弃最优性或增大松弛量均不能使这两个极限一致。[左右极限](../Tests/Counterexamples/JumpingFeedback.lean#L218)和[所有可行反馈的不连续性](../Tests/Counterexamples/JumpingFeedback.lean#L242)均已机证。

1. [FB-001 可以调用](../Tests/Counterexamples/JumpingFeedback.lean#L211)。上表给出的最优反馈 $k$ 和零松弛确实在整个安全集上可行。
2. [FB-002 缺少反馈正则性](../Tests/Counterexamples/JumpingFeedback.lean#L255)。CBF 证书与选择可行性均成立，实际控制律 $k$ 却不满足 `LocallyLipschitz k`。这不影响 QP-010 的固定状态结论。
3. [闭环可以单独验证](../Tests/Counterexamples/JumpingFeedback.lean#L264)。代入最优反馈后 $B_y=0$，所以 $\dot y=-y$。虽然输入跳变，实际闭环向量场仍是线性的。由已知同一向量场的结果，[闭环前向完备且安全集前向不变](../Tests/Counterexamples/JumpingFeedback.lean#L271)。例如，任意初值的解可取 $y(t)=y(0)e^{-t}$。

<a id="relative-degree"></a>

## 定义 3.1 · 相对阶和沿解的实际导数

**原书与形式化范围**　[定义 3.1](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页）询问，对状态输出 $b(x)$ 沿式 (2.11) 连续求导多少次，才显式出现控制输入的某个分量。为使“首次”可以逐点检验，本库要求在指定的非空状态集 $D$ 上有同一个正整数 $m$。下面给出项目采用的精确定义及其推论。区域、可微性与轨迹条件均明确列出，不能把这些补充条件当成原书逐条明写的假设。

### 怎样判断输入首次出现

记 $b_0=b$，$b_{i+1}=L_f b_i$，$A_i(z)=L_g b_i(z)=D b_i(z)\circ g(z)$。对固定状态 $z$，$A_i(z)$ 是从输入空间到实数的连续线性映射。沿闭环解对 $b_i$ 求一次导数得到 $b_{i+1}(z)+A_i(z)u$，其中 $z=x(t)$，$u=k(t,x(t))$。

[`S.HasRelativeDegreeOn b D m`](../ILeanSafeAutonomyCBF/Dynamics/RelativeDegree.lean#L43) 同时要求以下条件。

1. $D\ne\varnothing$，$m\ge1$。允许取单点集，但单点只给出该点的结构判据。
2. 对所有 $0\le i<m$ 与 $z\in D$，$b_i$ 在环境状态空间的 $z$ 处可微。不能把 Mathlib 的 `fderiv` 在不可微点的默认值当成导数。该条件直接检查递推中用到的函数，不要求控制律可微。
3. 在每一个 $z\in D$ 上，$A_i(z)=0$ 对所有 $i+1<m$ 成立，且 $A_{m-1}(z)\ne0$。最后一项要求逐点非零。向量输入中只要存在影响该标量表达式的输入方向即可，无需所有分量都出现，也没有要求同一个分量在整个区域上始终有效。

[输入依赖判据](TheoremIndex.md#rd-003)把非零线性映射等价地写成两个输入给出不同的仿射表达式值。即使实际施加的输入恰为零，这个判据也可以成立。若 $m=1$，条件缩为逐点可微且 $L_g b\ne0$，见[一阶判据](TheoremIndex.md#rd-004)。[子集限制](TheoremIndex.md#rd-005)保持所有逐点条件。两个区域若共享状态而阶数不同，较小阶的非零项必是较大阶要求消失的低阶项，矛盾。这给出[公共点判据](TheoremIndex.md#rd-007)与[唯一性](TheoremIndex.md#rd-008)。

### 怎样把结构判据用于实际轨迹

[时间全导数](../ILeanSafeAutonomyCBF/Dynamics/TotalDerivative.lean#L21)还可处理时变输出 $B(t,x)$。在联合可微的点，用方向 $(1,F(t,x))$ 求导得到 $\partial_t B+D_x B\,F$。[沿解链式法则](TheoremIndex.md#dyn-006)适用于给定时间集，也能表达区间端点的单侧导数。[闭区间测试](../Tests/TotalDerivative.lean#L30)取 $B(t,x)=tx$、$x(t)=t+1$，在 $[0,1]$ 上验证导数为 $x(t)+t$。本次相对阶定义的输出仍是 $b(x)$。

| 已知条件 | 可调用的结果 |
| --- | --- |
| 给定闭环解，固定 $t\in T$，只知 $x(t)\in D$ | [RD-009](TheoremIndex.md#rd-009) 和 [RD-010](TheoremIndex.md#rd-010) 分别对低阶漂移项和最后一个漂移项沿解求一次导数。 |
| 另有 `MapsTo x T D`（每个 $s\in T$ 均满足 $x(s)\in D$）及 `UniqueDiffOn ℝ T`（时间集上导数唯一） | [RD-011](TheoremIndex.md#rd-011) 和 [RD-012](TheoremIndex.md#rd-012) 识别输出 $y=b\circ x$ 本身的多次域内导数。 |

具体地，在第二行的条件下，Lean 对任意 $t\in T$ 证明

$$
y^{(i)}(t)=b_i(x(t))\quad(0\le i<m),\qquad
y^{(m)}(t)=b_m(x(t))+A_{m-1}(x(t))\,k(t,x(t)).
$$

证明从零阶恒等式开始。若第 $i$ 阶导数与 $b_i\circ x$ 在整个时间集上相等，就可以在该时间集上对等式再求导。输入项在低阶消失，最后一步保留实际反馈值。用到的是已给出的解，无须额外假设控制输入可微，也没有推出解的存在、输入可行性或安全性。

**正例**　[单积分器](../Tests/RelativeDegree.lean#L20) $\dot x=u$ 的状态输出相对阶为一。[双积分器](../Examples/DoubleIntegrator.lean#L53) $\dot q=v,\ \dot v=u$ 的速度输出为一阶，位置输出为二阶。对位置，$L_g q=0$、$L_f q=v$、$L_g v=1$。在[显式轨迹](../Tests/RelativeDegree.lean#L75) $(q,v)=(t^2,2t)$ 上，Lean 验证位置的前两阶导数为 $2t$ 和 $2$，包括 $t=0$ 的右导数。

<a id="no-finite-degree"></a>

### 反例三十一 · 一阶系数为零不能保证存在更高的有限阶

取 $\dot x=1+xu$、$b(x)=x$。在 $x\ne0$ 时，$A_0(x)=x\ne0$，相对阶为一。在零点，$g(0)=0$ 使得每个 $A_i(0)$ 都为零，无论递推多少次都找不到非零项。因此[任何包含零的集合都没有统一的有限相对阶](../Tests/Counterexamples/RelativeDegree.lean#L37)。这只说明结构判据在该点退化，不能据此断言此后整条轨迹都不受控制影响。

<a id="isolated-degree"></a>

### 反例三十二 · 单点判据给出的 4 与实际导数 8

取 $\dot x=1+u$、$b(x)=x^2$。此时 $L_f b=L_g b=2x$，$L_f^2 b=L_gL_f b=2$。[非零状态](../Tests/Counterexamples/RelativeDegree.lean#L72)满足一阶判据，[单点集 $\{0\}$](../Tests/Counterexamples/RelativeDegree.lean#L79)满足二阶判据。每个零点邻域都包含这两类状态，故[不存在统一阶数](../Tests/Counterexamples/RelativeDegree.lean#L100)。

令 $u=1$，取[解 $x(t)=2t$](../Tests/Counterexamples/RelativeDegree.lean#L119)。在 $t=0$ 处比较两个量。

| 求导对象 | 计算结果 |
| --- | --- |
| 输出 $b(x(t))=4t^2$ 的实际二阶导数 | [$(b\circ x)''(0)=8$](../Tests/Counterexamples/RelativeDegree.lean#L124) |
| 漂移项 $L_f b(x(t))=4t$ 的一阶导数 | [$L_f^2 b(0)+L_gL_f b(0)\,u=2+2=4$](../Tests/Counterexamples/RelativeDegree.lean#L135) |

差值来自 $\dot b=2x+2xu$ 中的 $2xu$。它在零点取零，但沿这条轨迹等于 $4t$，在零点的导数仍是 $4$。把只在一个时刻为零的项消去后再求导，恰好漏掉这一项。[完整反例](../Tests/Counterexamples/RelativeDegree.lean#L144)同时证明轨迹不满足 `MapsTo x T {0}`，否定了把整段轨迹条件直接弱化为单点成员条件的推断。

<a id="restricted-inputs"></a>

### 反例三十三 · 非零输入系数不保证可用输入能改变导数

保留单积分器 $\dot x=u$、$b(x)=x$，把允许输入集改为 $\{0\}$。因为 $L_g b=1$，[结构相对阶仍为一](../Tests/Counterexamples/RestrictedInputs.lean#L18)。在整个输入空间中可以用 $0$ 和 $1$ 得到不同导数，而允许输入只有 $0$。[Lean 证明](../Tests/Counterexamples/RestrictedInputs.lean#L25)在每个状态都找不到两个允许输入使该式取不同值。若要论证实际控制能力，应另外检查允许输入集。

<a id="continuation"></a>

## 定理 3.1–3.3 · 有限段保持、半轴解与延拓

给定完整闭环场 $F$、时变交集 $C(t)$ 和初值 $z\in C(a)$。先按[三条定理的适用条件](Chapter3Coverage.md#continuation)检查初值、比较条件和实际末级约束，再按所需结论选择时间域。

| 要回答的问题 | 量词与证据 |
| --- | --- |
| 一段已有解是否保持交集？ | [`IsTimeVaryingInvariantOn F C a d`](../ILeanSafeAutonomyCBF/Invariance/SafeExistence.lean#L24) 对每条 $[a,d]$ 上从交集出发的解给出整段保持。这里取 $a\le d$。 |
| 已经定义在整个 $[a,\infty)$ 的解是否安全？ | `IsTimeVaryingInvariantFrom F C a` 对所有这样的解给出条件结论。若一条半轴解也没有，全称命题仍成立。每段保持可推出该命题，逆向要另查延拓，见[反例十六](../Tests/Interval.lean)。 |
| 能从指定状态安全运行到任意未来时刻吗？ | [`HasSolutionFrom F a z`](../ILeanSafeAutonomyCBF/Dynamics/Continuation.lean#L27) 要求存在一条解覆盖整个半轴且 $x(a)=z$。与半轴不变性和 $z\in C(a)$ 合用，可得[该初值的全局安全解](TheoremIndex.md#inv-025)。 |
| 所有状态都允许重启吗？ | [`IsForwardCompleteFrom F a`](../ILeanSafeAutonomyCBF/Dynamics/Continuation.lean#L31) 在固定 $a$ 对每个状态提供至少一条半轴解。对时变场应用于任意重启时刻 $d$ 时，需在对应的 $d$ 建立它。 |

### 怎样保留给定的有限段

设 $x$ 已在闭区间 $[a,d]$ 上解同一方程，$a\le d$。[延拓充要条件](TheoremIndex.md#dyn-016)为

$$
\exists y\ \text{解于 }[a,\infty),\quad y|_{[a,d]}=x|_{[a,d]}
\quad\Longleftrightarrow\quad
\exists w\ \text{解于 }[d,\infty),\quad w(d)=x(d).
$$

正向把 $y$ 限制到 $[d,\infty)$。反向在 $d$ 拼接 $x,w$，两侧的相对导数在接点都等于 $F(d,x(d))$。证明不要求解唯一，包含 $a=d$。若只从 $x(a)$ 重新找一条解，在没有唯一性或其他相容性条件时，无法保证保留原段。加入半轴不变性和安全初值后，[安全延拓](TheoremIndex.md#inv-026)同时返回 `EqOn` 和全程成员关系。

若要由半轴不变性反推所有有限段的保持，只需给每条安全起点解提供实际终点的重启见证。此处不能预设待证的终点安全。更强的[充分条件](TheoremIndex.md#inv-028)是在每个 $d\ge a$ 对所有状态都有半轴解。

### 如何建立存在性

1. [统一步长](TheoremIndex.md#dyn-017)。若有共同的 $\delta>0$，使所有 $t\ge a$ 和所有状态都能解到 $t+\delta$，就从每段的实际终点继续选择下一段，逐次拼接并保留全部旧值。$a+n\delta$ 无上界，因此各段给出同一条半轴解。这里不需要唯一性，也没有交换“每个终点都存在一条解”和“存在同一条解覆盖所有终点”的量词。
2. [统一全局 Lipschitz 界](TheoremIndex.md#dyn-018)。在完备实赋范空间中，若整个 $F(t,\cdot)$ 对所有 $t\ge a$ 共用全局常数 $K$，且每个固定 $z$ 的 $F(\cdot,z)$ 在半轴上连续，取 $\delta=1/(K+1)$。在 $[t,t+\delta]$ 上令 $R=1+\max_s\lVert F(s,z)\rVert$，则以 $z$ 为中心、半径 $R$ 的闭球内有 $\lVert F(s,y)\rVert\le(K+1)R$。Mathlib 的 Picard–Lindelöf 定理给出该步长的解。半径可随时刻与状态改变，无需时间方向的一致有界性，见[$x'=t$ 测试](../Tests/Continuation.lean#L36)。

以上都是充分条件。只要求反馈光滑，或只检验受约束坐标，仍可能发生有限时间逃逸。

<a id="finite-escape-49"></a>

### 反例四十九 · 高阶约束处处满足，完整状态仍会有限时间逃逸

取[控制仿射系统](../Examples/EscapeChain.lean#L26)和初值

$$
q'=v,\qquad v'=u,\qquad r'=1+r^2,\qquad
u=-q-2v\in\mathbb R,\qquad (q,v,r)(0)=(1,0,0).
$$

**安全性。** 取 $b=q$，两级增益都取恒等函数。第一层 $\psi_1=v+q$，安全交集为 $q\ge0,\ v+q\ge0$。初始两层的值均为 $1$。实际末级行 $R_2=u+2v+q$ 在代入反馈后处处为零。[完整证书](../Examples/EscapeChain.lean#L140)和[有限段证明](../Examples/EscapeChain.lean#L143)保证从该交集出发的任意已有闭区间解保持交集。反馈和闭环场均[光滑](../Examples/EscapeChain.lean#L151)。反馈 $k$ 作为时间与状态的联合函数还满足[全局 Lipschitz 条件](../Tests/Counterexamples/HOCBFEscape.lean#L142)。固定 $q,v$，比较 $r=0$ 和 $r=R>0$ 两个状态。状态距离为 $R$，第三个速度分量的差为 $R^2$，故完整闭环场没有全局状态 Lipschitz 界。

**确有安全前缀。** 在 $0\le t<\pi/2$，一条[显式解](../Tests/Counterexamples/HOCBFEscape.lean#L103)为

$$
q(t)=(1+t)e^{-t},\qquad v(t)=-te^{-t},\qquad r(t)=\tan t.
$$

此时 $q(t)>0$ 且 $\psi_1(t)=e^{-t}>0$，[两层始终严格为正](../Tests/Counterexamples/HOCBFEscape.lean#L133)。每个 $0\le d<\pi/2$ 都有[安全的闭区间解](../Tests/Counterexamples/HOCBFEscape.lean#L121)，同时 $r(t)$ 在 $t\uparrow\pi/2$ 时[趋于正无穷](../Tests/Counterexamples/HOCBFEscape.lean#L118)。

**排除其他可能的解。** 对任意初始时刻 $a$、状态 $z=(q_0,v_0,r_0)$ 及任意 $[a,d]$ 上的解，链式法则给出 $(\arctan r)'=1$。用中值定理得到[端点恒等式](../Tests/Counterexamples/HOCBFEscape.lean#L59)

$$
d-a=\arctan r(d)-\arctan r_0<\frac{\pi}{2}-\arctan r_0.
$$

反过来，令 $s=t-a,\ c=q_0+v_0$。严格不等式成立时，$((q_0+cs)e^{-s},(v_0-cs)e^{-s},\tan(\arctan r_0+s))$ 给出所需解。因此对 $d\ge a$，这个严格界是[闭区间解存在的充要条件](../Tests/Counterexamples/HOCBFEscape.lean#L84)。指定初值下，连 $[0,\pi/2]$ 上的解也[不存在](../Tests/Counterexamples/HOCBFEscape.lean#L127)。任一逃逸前的前缀可以再向右延长一小段，却[无法延至整个半轴](../Tests/Counterexamples/HOCBFEscape.lean#L162)。

**判定与对照。** [反例 49](../Tests/Counterexamples/HOCBFEscape.lean#L150)否定从不变性、安全初值和处处合格的反馈直接推出全局安全解存在的推断。它与定理 3.1–3.3 关于已有解的条件结论一致。此例中半轴不变性因无半轴解而成立，有限段保持则有实际轨迹作证。只将第三式改为 $r'=0$，[前两个分量与反馈保持不变](../Examples/CompleteChain.lean#L27)。新闭环是有界线性映射，满足统一全局 Lipschitz 条件。Lean 验证了[任意起始时刻和状态的前向完备性](../Examples/CompleteChain.lean#L33)、[同一安全初值的半轴解及保留整段的安全延拓](../Tests/Continuation.lean#L16)。

<a id="hobf"></a>

## 定义 3.2 与定理 3.1 · 从递推到时变交集不变性

**结论。** 在原书第 3.1 节（印刷第 20 页，PDF 第 37 页）列出的条件下，仅在交集内要求式 (3.5) 成立，不能保证该交集前向不变。[反例三十四](#hobf-exit)满足二阶可微性、光滑的恒等增益和完整的非负初值条件，向量场也有全局解。若每个受约束层的初值都严格为正，[同一证书足以保证严格正性沿解保持](#hobf-strict)。原书注 3.1 跨至印刷第 21 页，[初值处的增益选择](#initial-gains)须单独核对。

### 一、定义与量词

对式 (2.4) 取 $F(t,z)=f(z)$。本库也接受时变向量场，使用时空点 $(t,z)$。设初始时刻为 $a$，阶数 $m\ge1$，对 $0\le i<m$ 定义

$$
\psi_0=b,\qquad
\psi_{i+1}(t,z)=D\psi_i(t,z)(1,F(t,z))+\alpha_{i+1}(\psi_i(t,z)).
$$

对应[式 (3.3)](../ILeanSafeAutonomyCBF/HOCBF/HOBF.lean#L30)的第一项包含时间偏导。Lean 中的 `α i` 对应 $\alpha_{i+1}$。[式 (3.4)](../ILeanSafeAutonomyCBF/HOCBF/HOBF.lean#L35)中的 $C_{i+1}(t)=\{z\mid\psi_i(t,z)\ge0\}$ 对应 `hobfSet F b α i t`。记 $C(t)=\bigcap_{i=1}^m C_i(t)$。交集的最后一个约束是 $\psi_{m-1}\ge0$，$\psi_m$ 单独用在式 (3.5) 中。

[`IsHOBFWith F b α m a`](../ILeanSafeAutonomyCBF/HOCBF/HOBF.lean#L46) 固定同一组增益。它包含下列正则性约定及原书的交集内条件。

- 原书要求 $b$ 可作 $m$ 阶微分。项目采用较强的 $C^m$ 表述，在每个 $t\ge a$ 及每个状态处检查环境空间中的 `ContDiffAt`。边界时刻采用定义在全时空的代表函数。又逐层要求实际需要求导的 $\psi_i$ 可微，避免在不可微处使用 `fderiv` 的默认值。单凭 $f$ 局部 Lipschitz 和增益一阶可微，不能任意次反复求导。
- 每个增益的普通 K 类性质与域内可微性在 $[0,d)$ 或 $[0,\infty)$ 上验证，有限上界须覆盖该层的所有非负取值。Lean 使用总函数表示增益，负半轴上如何延拓会影响某些充分条件。初始时刻沿解使用时间域内导数。
- 式 (3.5) 的量词为 $\forall t\ge a,\ \forall z\in C(t),\ \psi_m(t,z)\ge0$。没有在定义中加入任何足以排除反例的额外边界条件。[`IsHOBF`](../ILeanSafeAutonomyCBF/HOCBF/HOBF.lean#L59) 对增益作存在量化，具体的交集和相关不变性结论须保留同一组见证。

[时变交集的前向不变性](../ILeanSafeAutonomyCBF/Invariance/TimeVarying.lean#L19)要求每条从 $a$ 开始、$x(a)\in C(a)$ 的已有半轴解，在所有 $t\ge a$ 都满足 $x(t)\in C(t)$。若初始交集为空或没有这样的解，蕴涵可以空真。应用时应另行提供初始成员和解的存在性。

### 二、沿整段解的证明

令 $y_i(t)=\psi_i(t,x(t))$。按[沿解链式法则](TheoremIndex.md#hobf-008)，

$$
\dot y_i(t)=y_{i+1}(t)-\alpha_{i+1}(y_i(t)),\qquad 0\le i<m .
$$

1. 固定有限时间段 $[a,d]$，假设所有 $i<m$ 有 $y_i(a)\ge0$。在这段解上独立验证 $y_m\ge0$。在每层实际取负的地方，假设相应增益非正。
2. 如果 $y_{m-1}<0$，则 $\dot y_{m-1}\ge0$。连续函数从非负初值到达负值之前，有一个最后的非负时刻。在它到目标时刻之间函数不能下降，故不可能到达该负值。这一步调用[标量比较引理](TheoremIndex.md#fnd-013)。
3. 以得到的 $y_{m-1}\ge0$ 为上一层的输入，逐级下降直到 $y_0\ge0$。证明仅用前 $m$ 层导数，无须对 $y_m$ 求导。[闭区间结论](TheoremIndex.md#hobf-009)允许任意较晚起点和实际值域上的符号检验。
4. 对每个终点和每条安全初值解重复上述论证，得到[定理 3.1 的整段解版本](TheoremIndex.md#hobf-010)。反向若已有交集不变性，式 (3.5) 直接给出沿解最高阶条件，故在上述增益约定下有[等价关系](TheoremIndex.md#hobf-011)。

**关键推理边界。** 当 $y_{m-1}<0$ 时，轨迹恰已不在 $C(t)$ 中，原书的式 (3.5) 无法为这一步提供所需的不等式。若为得到该不等式而预先假定整条解都在交集中，就循环使用了待证结论。

### 三、何时只需检查切触点

以下精确判据只要求低层 $\alpha_1,\ldots,\alpha_{m-1}$ 在负值上非正。$m=1$ 时没有低层增益条件。取任一从初始交集出发的解及任一成员时刻 $t$。

| 末个受约束层的情形 | 能推出什么 |
| --- | --- |
| $y_{m-1}(t)>0$ | 连续性给出短时间内仍为正。 |
| $y_{m-1}(t)=0$ 且 $y_m(t)>0$ | 增益零点归一化给出右导数 $\dot y_{m-1}(t)=y_m(t)>0$，故向右短时间内为正。 |
| $y_{m-1}(t)=y_m(t)=0$ | 一阶导数不能决定方向。需要判别是否存在 $u>t$ 使 $y_{m-1}(s)\ge0$ 对所有 $s\in[t,u]$ 成立。 |

式 (3.5) 排除了在交集内 $y_m<0$ 的情形。只要上表第三行对每次切触都成立，就能在该短时间段从 $y_{m-1}$ 向下递推。每个有限前缀内的成员时刻集[是闭集](TheoremIndex.md#hobf-012)，若最后一个成员时刻早于前缀终点，向右延续立即矛盾。反之，交集前向不变自然保证每次切触后都能局部保持非负。Lean 由此证明了[切触充要判据](TheoremIndex.md#hobf-013)。它只需沿指定初值族的解处理最后一个受约束层的切触，仍须检查右侧行为，单个时刻的数值不够。

另有两条便于核对的充分条件。

- [严格条件](TheoremIndex.md#hobf-014)保留上述低层增益假设，要求在交集内 $\psi_{m-1}=0$ 时 $\psi_m>0$。此时不会出现第三行。[移动区间](../Tests/HOBF.lean#L164)的两端分别检验了严格性需施加的位置。
- [局部邻域条件](TheoremIndex.md#hobf-015)要求全部增益在负值处非正。对每个同时为零的交集点 $(t,z)$，只需有一个时空邻域，使其中时刻不早于 $t$ 的所有点都满足 $\psi_m\ge0$。检验包括交集外的点。沿解连续性给出一个留在邻域中的短时间段，继而可用闭区间结论。[总入口测试](../Tests/PublicAPI.lean#L86)将它用于原始输出。

这些充分条件并非都必要。[移动半直线](../Tests/HOBF.lean#L114)中 $b(t,x)=x-t$，$\dot x=1-(x-t)$，恒等增益给出 $\psi_1=\psi_2=0$，交集 $[t,\infty)$ 仍然前向不变，所以严格正性不是必要条件。普通 K 类未规定的负半轴符号也只作为特定证明的充分假设使用。

<a id="hobf-exit"></a>

### 反例三十四 · 交集内最高阶非负，轨迹仍离开交集

取 $m=2$、$\dot x=1$、$x(0)=-1$，两增益均为恒等函数，记 $x_+=\max(x,0)$。令

$$
b(x)=e^{-x}\bigl(1-x_+^3\bigr).
$$

**正则性。** 在拼接点 $x=0$，$x_+^3$ 的前两阶导数均为零。Lean 分别验证了[拼接处的导数](../Tests/Counterexamples/HOBF.lean#L26)、[正部三次函数的二阶连续可微性](../Tests/Counterexamples/HOBF.lean#L59)和[$b$ 的 $C^2$ 性质](../Tests/Counterexamples/HOBF.lean#L77)。常向量场[局部 Lipschitz](../Tests/Counterexamples/HOBF.lean#L102)，且[每个初值都有全局解](../Tests/Counterexamples/HOBF.lean#L105)。增益即使延拓到整个实轴也光滑并保持符号。

**递推与集合。** 因为 $\dot x=1$，对 $e^{-x}g(x)$ 先沿解求导再加上自身，恰好得到 $e^{-x}g'(x)$。连续应用两次有

$$
\psi_1=-3e^{-x}x_+^2,\qquad
\psi_2=-6e^{-x}x_+ .
$$

[第一层](../Tests/Counterexamples/HOBF.lean#L150)和[第二层](../Tests/Counterexamples/HOBF.lean#L152)均由全导数计算得到。因此 $C_1=(-\infty,1]$，$C_2=(-\infty,0]$，[交集为 $(-\infty,0]$](../Tests/Counterexamples/HOBF.lean#L165)。在整个交集中 $\psi_2=0$，所以[定义 3.2 的证书](../Tests/Counterexamples/HOBF.lean#L177)成立。

**实际轨迹。** 对[全局解 $x(t)=t-1$](../Tests/Counterexamples/HOBF.lean#L113)，有以下关键时刻。

| 时刻 | 状态 | 验证结果 |
| --- | --- | --- |
| $0$ | $-1$ | [初值在交集内点](../Tests/Counterexamples/HOBF.lean#L193)，$b>0$，$\psi_1=0$。拓扑内点不等于所有层都严格为正。 |
| $1$ | $0$ | [仍在交集，且 $\psi_1=\psi_2=0$](../Tests/Counterexamples/HOBF.lean#L198)。 |
| 任意 $t>1$ | $t-1>0$ | [$\psi_1<0$](../Tests/Counterexamples/HOBF.lean#L203)，不存在右侧保持区间，恰好违反切触判据。 |
| $2$ | $1$ | [已经离开交集](../Tests/Counterexamples/HOBF.lean#L213)。此时 $b=0$，而[最高阶不等式失效](../Tests/Counterexamples/HOBF.lean#L209)。 |
| $3$ | $2$ | [原始输出严格为负](../Tests/Counterexamples/HOBF.lean#L144)，$b=-7e^{-2}$。 |

[完整反例](../Tests/Counterexamples/HOBF.lean#L219)同时给出 HOBF 证书与对同一组增益所定义交集的不变性否定。这里既有合格的初值，又有全局解。问题出在边界处 $\psi_1$ 平坦，等号无法排除它随后转负。该反例针对定义 3.2、定理 3.1 所列条件的上述解读，不涉及其他附加正则性版本，也不涉及后续的控制输入定理。

<a id="hobf-initial"></a>

### 反例三十五 · 初始输出为正不足以代替所有初值条件

取恒等增益和两层标量递推

$$
y_0(t)=e^{-t}(1-t),\qquad y_1(t)=-e^{-t},\qquad y_2(t)=0.
$$

[两条递推关系](../Tests/HOBFChain.lean#L56)处处成立。虽然 $y_0(0)=1$ 且最高层恒为零，仍有 $y_1(0)=-1$、$y_0(2)<0$。[反例](../Tests/HOBFChain.lean#L65)否定删除中间层初值的做法。它没有满足交集初值，不能拿来代替反例三十四。

注 3.1 还涉及增益能否挽救初值。[总入口测试](../Tests/PublicAPI.lean#L75)证明，当 $m\ge2$、$b(a,z)=0$ 且沿场初始导数为负时，归一化迫使 $\psi_1(a,z)<0$，任何合格的第一层增益都无法使这个状态进入初始交集。

<a id="hobf-extension"></a>

### 反例三十六 · 普通 K 类的域内可微性不控制负值延拓

取 $y(t)=-t^2$ 和

$$
\alpha(r)=
\begin{cases}
r & r\ge0,\\
2\sqrt{-r} & r<0.
\end{cases}
$$

在 $[0,\infty)$ 上该增益[属于 K 类](../Tests/HOBFChain.lean#L77)并且[域内可微](../Tests/HOBFChain.lean#L85)。但当 $t\ge0$ 时 $\alpha(y(t))=2t$，故 $\dot y+\alpha(y)=0$ 始终成立，仍有 $y(0)=0$、$y(1)=-1$。[完整标量反例](../Tests/HOBFChain.lean#L116)说明沿整段解检查最高阶条件时，也需明确负值侧的控制条件。该延拓在零点[并非双侧可微](../Tests/HOBFChain.lean#L102)，不适用于要求全实轴光滑增益的版本。反例三十四的恒等增益没有此问题。

<a id="hobf-strict"></a>

### P2-10　各层严格为正时的保持与指数下界

对固定增益和正阶 $m$，定义[严格交集](../ILeanSafeAutonomyCBF/HOCBF/Strict.lean#L28)

$$
C_+(t)=\{z\mid \forall i<m,\ \psi_i(t,z)>0\}\subseteq C(t).
$$

[HOBF-022](TheoremIndex.md#hobf-022) 证明了[严格交集包含于非负交集](../ILeanSafeAutonomyCBF/HOCBF/Strict.lean#L35)。$C_+(t)$ 不约束 $\psi_m$，也不能用 $C(t)$ 的拓扑内部代替。以下两条充分条件都使用同一组增益的完整证书 `IsHOBFWith F b α m a`，严格性出现的位置不同。

| 适用条件 | 严格性要求 | 保持结论 |
| --- | --- | --- |
| [HOBF-014](TheoremIndex.md#hobf-014) | 对所有 $t\ge a$ 和交集内的点，若 $\psi_{m-1}=0$，则 $\psi_m>0$。另需低层增益在负值处非正。 | 从整个 $C(a)$ 出发的已有半轴解保持在 $C(t)$ 中，允许初始等号。 |
| [HOBF-023](TheoremIndex.md#hobf-023) | 在起点 $t\ge a$ 核实 $x(t)\in C_+(t)$。末级仍只要求式 (3.5)，无需额外规定增益在负值处的符号。 | 对任意[已有闭区间解](../ILeanSafeAutonomyCBF/HOCBF/Strict.lean#L90)，所有 $s\in[t,u]$ 均有 $x(s)\in C_+(s)$。 |

**首次接触论证。** 记 $y_i(s)=\psi_i(s,x(s))$。若某层在 $[t,u]$ 上变为非正，有限多个连续函数的非正时刻集之并是非空紧集，有最早时刻 $\tau$。由连续性，在 $[t,\tau]$ 上各受约束层均非负，且至少一层在 $\tau$ 取零。因此式 (3.5) 在这段时间内可用。对每个 $i<m$，下一层的非负性来自交集本身，或在 $i=m-1$ 时来自式 (3.5)。

K 类增益在指定非负域内满足 Lipschitz 条件且在零点归一化，可取 $L_i>0$ 使 $\alpha_{i+1}(y_i)\le L_i y_i$。于是

$$
\dot y_i+L_i y_i\ge y_{i+1}\ge0,\qquad
y_i(s)\ge e^{-L_i(s-t)}y_i(t)>0.
$$

取 $s=\tau$ 得到矛盾。这样只在已经证明属于交集的前缀上使用式 (3.5)，不需要假设整条解都安全。

[HOBF-024](TheoremIndex.md#hobf-024) 允许调用者[给定沿解的斜率上界](../ILeanSafeAutonomyCBF/HOCBF/Strict.lean#L126)，例如线性增益的正斜率。[HOBF-025](TheoremIndex.md#hobf-025) 从证书[逐层取得正的上界](../ILeanSafeAutonomyCBF/HOCBF/Strict.lean#L140)。这两条估计覆盖整个 $[t,u]$。[移动区间中线](../Tests/HOBFStrict.lean#L64)的两层初值均为 $1/2$，取 $L_i=1$ 得下界 $e^{-(s-a)}/2$。[HOBF-026](TheoremIndex.md#hobf-026) 对[已有半轴解](../ILeanSafeAutonomyCBF/HOCBF/Strict.lean#L150)逐段应用同一论证。随时间衰减的下界不保证全时域有统一正裕度，半轴解的存在性仍须[另行证明](#continuation)。

**与原反例的关系。** [反例 34](#hobf-exit) 的初态虽在交集的拓扑内部且 $b>0$，却有 [$\psi_1=0$](../Tests/HOBFStrict.lean#L80)。[反例 35](#hobf-initial) 中 $\psi_1$ 初值为负，连非负初值要求也未满足。[反例 36](#hobf-extension) 从零出发。对同一增益构成的场 $\dot x=-\alpha(x)$，Lean 验证了[严格正初值保持为正](../Tests/HOBFStrict.lean#L113)，同时存在[由零出发后变负的解](../Tests/HOBFStrict.lean#L129)。

<a id="initial-gains"></a>

### 注 3.1　零值层的限制与逐点选择线性增益

固定时空点 $p=(t,z)$，记 $y=\psi_i(p)$、$d=D\psi_i(p)(1,F(p))$。把 $d$ 解释为实际变化率时须核对该层可微。初值只检查下标小于 $m$ 的层。

**若 $y=0$。** 对任意满足 $\alpha_{i+1}(0)=0$ 的增益，[HOBF-017](TheoremIndex.md#hobf-017) 给出 [$\psi_{i+1}(p)=d$](../ILeanSafeAutonomyCBF/HOCBF/InitialGains.lean#L37)。当 $i+1<m$ 且 $d<0$ 时，[HOBF-018](TheoremIndex.md#hobf-018) [排除该点的交集成员资格](../ILeanSafeAutonomyCBF/HOCBF/InitialGains.lean#L43)。若 $d=0$，下一层仍为零，可在可微的前提下继续检查其导数。只固定本层的值不能决定后续各阶导数。若 $i+1=m$，下一层涉及式 (3.5)，不计入初始交集。

**若 $y>0$。** 按 Lean 中从零开始的斜率下标，取 $\alpha_{i+1}(r)=k_i r$。[HOBF-019](TheoremIndex.md#hobf-019) 给出[精确阈值](../ILeanSafeAutonomyCBF/HOCBF/InitialGains.lean#L53)

$$
k_i>\max\{0,-d/y\}
\quad\Longleftrightarrow\quad
k_i>0\ \land\ d+k_i y>0.
$$

正斜率保证[线性增益满足 K 类条件](../ILeanSafeAutonomyCBF/HOCBF/InitialGains.lean#L58)，见 [HOBF-020](TheoremIndex.md#hobf-020)。按照 [HOBF-016](TheoremIndex.md#hobf-016)，只要前 $i$ 个增益作为函数保持不变，[$\psi_i$ 整个函数也保持不变](../ILeanSafeAutonomyCBF/HOCBF/InitialGains.lean#L28)，故选择 $k_i$ 时无需重算当前层的导数。

**有限阶构造。** [HOBF-021](TheoremIndex.md#hobf-021) 假设 $b(p)>0$，且对任意全正斜率序列、每个 $i+1<m$，相应的 $\psi_i$ 在 $p$ 可微。逐层取阈值加一，就能[选出同一组正斜率](../ILeanSafeAutonomyCBF/HOCBF/InitialGains.lean#L66)，使全部 $i<m$ 的初值严格为正。这个结论只在指定的 $p$ 处成立。若要应用 [HOBF-023](#hobf-strict)，还须为新选的增益验证全域正则性、式 (3.5) 等证书条件，并给出解。

例如 $\dot x=-1$、$b=x$、$x(0)=1$。取 $k_0=1$ 时，$\psi_1=0$，任意零点归一化的第二个增益都给出 $\psi_2=-1$。该点[满足两层初值，却不满足三层初值](../Tests/InitialGains.lean#L49)。改取 $k_0=2,\ k_1=3$，则[三层初值均为 1](../Tests/InitialGains.lean#L68)。

<a id="initial-gains-57"></a>

### 反例 57　每个正初值都能选增益，所有正初值却没有共同增益

固定任意时刻 $t$，仍取 $\dot x=-1$、$b(t,x)=x$，只考察 $m=2$ 时的两层初值。对 $\alpha_1(r)=kr$ 有 [$\psi_1(t,x)=kx-1$](../Tests/Counterexamples/InitialGains.lean#L33)。[反例 57 主声明](../Tests/Counterexamples/InitialGains.lean#L93)同时证明下列两个命题，见[第 3 章反例登记](Chapter3Coverage.md#ce-57)。

$$
\bigl(\forall x>0,\ \exists k>0,\ kx-1>0\bigr)
\quad\land\quad
\neg\bigl(\exists k>0,\ \forall x>0,\ kx-1\ge0\bigr).
$$

- 先给定 $x>0$，可选 [$k=2/x$](../Tests/Counterexamples/InitialGains.lean#L49)，使 $\psi_1=1$。选定后 $k$ 是常数。
- 先固定任意 $k>0$，取 [$x=1/(2k)>0$](../Tests/Counterexamples/InitialGains.lean#L55)，便有 $\psi_1=-1/2$。即使只要求非负，该点也在初始交集之外。

若允许非线性增益，固定任意在 $[0,\infty)$ 上满足本库 K 类条件的 $\alpha_1$，由零点处的右连续性和 $\alpha_1(0)=0$，对任意 $\varepsilon>0$ 均能[找到 $0<x<\varepsilon$ 使 $\alpha_1(x)-1<0$](../Tests/Counterexamples/InitialGains.lean#L77)。若将初值限制为 $x\ge\varepsilon>0$，[统一斜率 $2/\varepsilon$](../Tests/Counterexamples/InitialGains.lean#L38) 就能令 $\psi_1\ge1$。本例检验的是注 3.1 中初值与增益的量词顺序，没有假设完整的 HOBF 证书，也不否定严格初值保持定理。

<a id="hocbf"></a>

## 定义 3.3 与定理 3.2 · 时变 HOCBF 的展开与沿解条件

**结论。** 把式 (3.6) 中的 $L_f$ 理解为固定时间的空间 Lie 导数时，即使式 (3.7) 沿整条轨迹成立，定理 3.2 的交集不变性仍可能失败。[反例三十七](#hocbf-exit)中输入集紧、控制恒为零、两个增益都是恒等函数，失效源于式 (3.6) 的时间混合项。[反例五十](#all-solutions-50)进一步覆盖所有合格起点解。若用沿解全导数递推得到的约束，可以证明[一般阶的条件版定理 3.2](#hocbf-invariance)。

### 一、定义 3.3 的共同假设

原书第 3.2 节的定义 3.3、式 (3.6) 和式 (3.7) 见印刷第 21 页、PDF 第 38 页，定理 3.2 见印刷第 22 页、PDF 第 39 页。记 $p=(t,z)$、$U=S.\mathrm{inputs}$，并令

$$
D h=\partial_t h+L_f h,\qquad L_fh=D_zh\,f(z),\qquad L_gh=D_zh\,g(z).
$$

这里 $D$ 沿时空方向 $(1,f(z))$ 求导。给定初始时刻 $a$、正整数 $m$ 和同一组增益，令

$$
\psi_0=b,\qquad \psi_{i+1}=D\psi_i+\alpha_{i+1}(\psi_i),\qquad
C(t)=\bigcap_{0\le i<m}\{z\mid\psi_i(t,z)\ge0\}.
$$

[`S.hocbfPsi` 和 `S.hocbfRegion`](../ILeanSafeAutonomyCBF/HOCBF/Basic.lean#L30) 复用式 (3.3)–(3.4) 的漂移递推。Lean 中 `α i` 对应 $\alpha_{i+1}$。两种定义都要求 [`S.HasHOCBFChain b α m a`](../ILeanSafeAutonomyCBF/HOCBF/Basic.lean#L50)，其中有三组需要分开核对的条件。

1. **原始输出的时变相对阶。** 在 $[a,\infty)\times E$ 上，$D^ib$ 对每个 $i<m$ 可微，$L_gD^ib=0$ 对 $i+1<m$ 成立，$L_gD^{m-1}b$ 逐点非零。[`HasTimeRelativeDegreeOn`](../ILeanSafeAutonomyCBF/Dynamics/TimeVaryingRelativeDegree.lean#L42) 也可用于更小的非空区域。要[识别实际高阶导数](../ILeanSafeAutonomyCBF/Dynamics/TimeVaryingRelativeDegree.lean#L148)，须保证整段轨迹的时空图像落在该区域，且时间集满足 `UniqueDiffOn ℝ T`。
2. **微分与增益。** 对所有 $t\ge a$ 及所有状态，项目取 $b$ 在时空点处为 $C^m$，并逐层检查 $\psi_i$ 在 $i<m$ 时可微。增益满足[定义 3.2 的域内条件](#hobf)，取有限区间时上界须覆盖该层的非负值。普通 K 类对负半轴没有给出保证。原书所用的光滑性、库中逐项核验的充分条件及定理所需的负值延拓应分别检查。
3. **带增益的输入系数。** 还须验证 $L_g\psi_i=0$ 对 $i+1<m$ 成立，且 $L_g\psi_{m-1}=L_gD^{m-1}b$。这两项在 `lower` 和 `last` 字段中明列。若在固定时间的整个状态切片上可写出 $\psi_i=D^ib+\varphi(b,Db,\ldots,D^{i-1}b)$，且 $\varphi$ 在所用参数处可微，则可由 [`row_of_lower_terms`](../ILeanSafeAutonomyCBF/HOCBF/Basic.lean#L124) 证明 $i<m$ 时该层输入系数与 $L_gD^ib$ 相等。这样可以在低层消去控制项，并在末级得到非零输入系数。纯空间展开另在每个 $b(t,z)=0$ 的点核对 $L_gL_f^{m-1}b\ne0$，不把它和含时间的系数混用。

<a id="hocbf-expansion"></a>

### 二、式 (3.6) 中的两种计算

以下用 $P_m$ 表示印刷式按纯空间、纯时间分别求导所得的方括号值，用 $R_m$ 表示全导数递推的实际末级值，均在同一个 $(t,z,u)$ 上求值。

| 项目 | 印刷式的纯导数读法 | 全导数递推 |
| --- | --- | --- |
| 末级表达式 | [`S.bookValue`](../ILeanSafeAutonomyCBF/HOCBF/Expansion.lean#L32) | [`S.hocbfValue`](../ILeanSafeAutonomyCBF/HOCBF/Basic.lean#L38) |
| 固定增益的定义 | [`S.IsBookHOCBFWith`](../ILeanSafeAutonomyCBF/HOCBF/Book.lean#L46) | [`S.IsHOCBFWith`](../ILeanSafeAutonomyCBF/HOCBF/Basic.lean#L65) |
| 实际允许的输入 | [`S.bookInputs`](../ILeanSafeAutonomyCBF/HOCBF/Book.lean#L26) 要求 $u\in U$ 且 $P_m\ge0$ | [`S.hocbfInputs`](../ILeanSafeAutonomyCBF/HOCBF/Basic.lean#L43) 要求 $u\in U$ 且 $R_m\ge0$ |

令 $h_i=\alpha_{i+1}\circ\psi_i$，其中 $0\le i<m$。按照书中对 $L_f$ 的说明，计算空间 Lie 导数时固定 $t$，计算时间偏导时固定 $z$。将原书求和下标换为 $i$，印刷式的左端在取上确界之前为

$$
\begin{aligned}
P_m={}&L_f^m b+L_gL_f^{m-1}b\,u+\partial_t^m b\\
 &+\sum_{i=0}^{m-2}\bigl(L_f^{m-1-i}h_i+\partial_t^{m-1-i}h_i\bigr)+h_{m-1}.
\end{aligned}
$$

这里 $m=1$ 时取空和。$P_m$ 与 $R_m$ 使用同一组漂移递推层和增益，区别集中在末级表达式的求导方式。

两种固定增益定义均要求对每个 $t\ge a$、每个 $z\in C(t)$，相应表达式关于 $u\in U$ 的上确界非负。`IsBookHOCBF` 和 `IsHOCBF` 分别对增益作存在量化。更换增益可能改变交集和允许输入集。定义中的上确界用扩展实数表示，单凭它不能提取实际输入，见[反例三十八](#hocbf-unattained)。

递推给出 $R_m=\psi_m+L_g\psi_{m-1}u$。[一阶时](../ILeanSafeAutonomyCBF/HOCBF/Expansion.lean#L77)，若 $b$ 在该点可微，则两式均为 $\partial_t b+L_fb+L_gb\,u+\alpha_1(b)$。若 $b(t,z)=c(z)$，则[一阶允许输入集](../ILeanSafeAutonomyCBF/HOCBF/Book.lean#L119)等于第 2 章的 `safeInputs`，并可由 [`IsHOCBFWith.toCBFWith`](../ILeanSafeAutonomyCBF/HOCBF/Book.lean#L131) 得到定义 2.3 的证书。反向还须核对全状态上的相对阶及增益的可微性。[二阶时](../ILeanSafeAutonomyCBF/HOCBF/Expansion.lean#L52)，令 $h=\alpha_1\circ b$，有

$$
P_2=L_f^2b+L_gL_fb\,u+\partial_t^2b+L_f h+\partial_t h+\alpha_2(\psi_1).
$$

全导数要对 $\psi_1=\partial_t b+L_fb+h$ 的每一项施加 $\partial_t+L_f$。在 $b$ 全局可微，$\partial_t b,L_fb,h$ 在该点可微且 $L_g\psi_1=L_gL_fb$ 时，[Lean 验证的差值](../ILeanSafeAutonomyCBF/HOCBF/Expansion.lean#L88)为

$$
R_2-P_2=\partial_t(L_fb)+L_f(\partial_t b).
$$

这里保留两个不同次序的混合项，没有预先交换求导顺序。若输入系数也不同，单看这两项就不能比较完整的控制约束。

**怎样修正式 (3.7)。** 在上述二阶假设下令 $\Delta=\partial_t(L_fb)+L_f(\partial_t b)$。对任何实际输入 $u\in U$，递推条件 $R_2\ge0$ 恰好等价于 $P_2\ge-\Delta$。因此当 $\Delta<0$ 时，原判断 $P_2\ge0$ 还需要足够的余量。当 $\Delta>0$ 时，即使 $P_2<0$ 也可能满足递推约束。直接要求 $\Delta\ge0$ 是从印刷条件推出递推条件的一种充分条件。这个等价改写针对单个控制约束，不能推成所有安全控制都必须满足该约束。

**[单点检验](../Tests/HOCBFExpansion.lean#L103)。** 对 $\dot q=v,\ \dot v=u$、$b=(1+t)q$ 和恒等增益，有 $\dot b=q+(1+t)v$ 和 $\ddot b=2v+(1+t)u$。在 $(t,q,v,u)=(0,1,-2,1)$ 处，$b=1,\ \psi_1=0,\ P_2=0,\ R_2=-4$。这足以否定两个计算式恒等。要检验定理 3.2，还需核对整个交集上的定义、初值、实际解和整条轨迹上的输入条件。

**自治与线性增益。** 当 $b(t,z)=c(z)$ 时，[`bookValue_autonomous`](../ILeanSafeAutonomyCBF/HOCBF/Expansion.lean#L162) 将正阶印刷式化为式 (3.8)。要进一步证明与递推式相等，[`hocbfValue_autonomous_eq_bookValue`](../ILeanSafeAutonomyCBF/HOCBF/Expansion.lean#L213) 要求末级输入系数相等，并要求 $L_f^jc$ 在 $j<m$ 时可微、$L_f^j(\alpha_{i+1}\circ\psi_i)$ 在 $i+j+1<m$ 时可微。式 (3.9) 取线性增益的[递推等式](../ILeanSafeAutonomyCBF/HOCBF/Expansion.lean#L126)本身无需增益为正，作为 K 类使用时斜率须严格为正。

**印刷式的附加可微性。** 为排除 `fderiv` 在不可微点的默认值，`IsBookHOCBFWith.regular` 还要求 [`HasBookDerivatives`](../ILeanSafeAutonomyCBF/HOCBF/Book.lean#L38)。对 $b$ 取 $n=m$，对每个 $0\le i<m-1$ 的 $h_i=\alpha_{i+1}\circ\psi_i$ 取 $n=m-1-i$。对这些函数逐一使用 [`HasPureDerivatives`](../ILeanSafeAutonomyCBF/HOCBF/Book.lean#L31)，在 $t\ge a$、任意状态和 $0\le j<n$ 时核对 $L_f^j$ 的状态切片以及 $\partial_t^j$ 的时间切片可微。最末增益无需再求导。这些要求保证纯导数有定义，混合项对等式的影响仍须另证。

<a id="hocbf-invariance"></a>

### 三、定理 3.2 的证明范围

原书要求 Lipschitz 控制器沿 $x(t)$ 在每个 $t\ge a$ 满足式 (3.7)。该要求已经覆盖整条轨迹。[反例三十七](#hocbf-exit)验证一条越界解在每个未来时刻通过。加强为固定反馈对所有合格起点解均通过时，见[反例五十](#all-solutions-50)。因此对一般时变障碍函数，首先应核对控制器究竟约束了 $P_m$ 还是 $R_m$。

取给定反馈 $k(t,z)$，令 $u(t)=k(t,x(t))$。仅依赖时间的控制信号可以忽略参数 $z$。对已有闭环解令 $y_i(t)=\psi_i(t,x(t))$。由[沿解链式法则](../ILeanSafeAutonomyCBF/HOCBF/ForwardInvariance.lean#L31)和输入系数条件，

$$
\dot y_i+\alpha_{i+1}(y_i)=
\begin{cases}
y_{i+1}, & i+1<m,\\
R_m(t,x(t),u(t)), & i=m-1.
\end{cases}
$$

初值须有 $y_i(a)\ge0$ 对每个 $i<m$ 成立。假设各增益对负值满足 $\alpha_{i+1}(r)\le0$。若末级约束 $R_m\ge0$ 沿解成立，则在 $y_{m-1}<0$ 的区域有 $\dot y_{m-1}\ge0$。由[标量比较和逐层递推](../ILeanSafeAutonomyCBF/HOCBF/Chain.lean#L23)先得 $y_{m-1}\ge0$，再依次向下得到 $y_0=b\ge0$。该证明无需对控制器求导。[反例三十六](#hobf-extension)解释为何检查负值侧的增益。

| 调用入口 | 需要验证的范围 |
| --- | --- |
| [`HasHOCBFChain.mem_on`](../ILeanSafeAutonomyCBF/HOCBF/ForwardInvariance.lean#L63) | 在 $[t,d]$ 上给定一条解，$t\ge a$ 且 $x(t)\in C(t)$。每个增益只在对应层实际为负时检查符号，$R_m\ge0$ 也只在 $y_{m-1}<0$ 时需要。这个有限区间数学结论不负责核验 $u\in U$。 |
| [`HasHOCBFChain.forwardInvariant`](../ILeanSafeAutonomyCBF/HOCBF/ForwardInvariance.lean#L95) | 各增益在整个负半轴非正。对每条从 $C(a)$ 出发的已有解、每个 $s\ge a$，实际控制属于 `hocbfInputs`，从而 $x(s)\in C(s)$。 |
| [`forwardInvariant_of_feedback`](../ILeanSafeAutonomyCBF/HOCBF/ForwardInvariance.lean#L105) | 同一保号条件下，可以直接在所有 $s\ge a$、所有状态上验证反馈的递推输入条件。 |
| [`forwardInvariant_iff_along`](../ILeanSafeAutonomyCBF/HOCBF/ForwardInvariance.lean#L114) | 同一保号条件下，若已知反馈在每个 $C(s)$ 内属于 `hocbfInputs`，则不变性与所有合格初值的解沿整条轨迹满足该输入条件等价。该等价定理把交集内输入条件作为共同前提。 |
| [`IsBookHOCBFWith.forwardInvariant_of_le`](../ILeanSafeAutonomyCBF/HOCBF/ForwardInvariance.lean#L124) | 保留印刷式定义和沿解的 `bookInputs` 条件。在上述保号假设下，只需再对同一批解的每个时刻、实际选定的控制验证 $P_m\le R_m$。二阶时，两项混合导数之和非负且满足[展开引理的前提](#hocbf-expansion)即可。 |
| [`IsBookHOCBFWith.forwardInvariant_autonomous`](../ILeanSafeAutonomyCBF/HOCBF/ForwardInvariance.lean#L140) | 对自治输出，证书已提供相对阶、输入系数一致性及展开所需的逐项可微性。在增益保号、沿解满足 `bookInputs` 的条件下，任意正阶均可由 $P_m=R_m$ 推出不变性。 |

以上结论针对给定闭环和已有解。控制器的 Lipschitz 性可用于另行论证解的存在和唯一性，这里没有从控制器正则性推出全局解。若只想把印刷式的**定义**转为递推定义，[`toHOCBFWith_of_le`](../ILeanSafeAutonomyCBF/HOCBF/Book.lean#L101) 要求对每个 $t\ge a$、每个 $z\in C(t)$ 和每个 $u\in U$ 有 $P_m\le R_m$。这与不变性定理中对实际输入沿解比较的量词不同。

**正例。** 在[自治双积分器](../Tests/HOCBFDoubleIntegrator.lean#L35)上取 $b=q$、$\alpha_i(r)=k_i r$、$k_i>0$。此时 $C=\{q\ge0,\ v+k_1q\ge0\}$ 且 $P_2=R_2=u+(k_1+k_2)v+k_1k_2q$。输入集为整个实轴，可用反馈 $u=-(k_1+k_2)v-k_1k_2q$ 逐点取等号。[两条证明](../Tests/HOCBFDoubleIntegrator.lean#L169)分别走递推接口和印刷式接口。若另加输入界，须重新核对反馈可行性。

<a id="ecbf-scope"></a>

### 注 3.3 · 相同的末行对初值有什么要求

原书印刷第 22 页（PDF 第 39 页）在注 3.3 中引用定义 3.2 和文献 [43]。定义 3.2 给出 HOBF 的递推背景，转到受控系统时还要核对定义 3.3 的输入条件。[式 (3.9)](Chapter3Coverage.md#eq-3-9) 对每层选取正线性增益。[HOCBF-013](TheoremIndex.md#hocbf-013) 在自治漂移方向上化简一层，Lean 的 `k i` 对应书中 $k_{i+1}$。该代数等式允许任意实系数，作为 K 类函数时要求斜率严格为正。

在双积分器上，[印刷输入集与递推输入集相等](../Tests/HOCBFDoubleIntegrator.lean#L111)。另一个问题是交换两层斜率会改变什么。末行只依赖 $k_1+k_2$ 与 $k_1k_2$，所以任意状态和时刻的[末行值](../Tests/LinearGainOrder.lean#L18)与[可行输入集](../Tests/LinearGainOrder.lean#L24)都不变。[初始交集](../Tests/HOCBFDoubleIntegrator.lean#L43)还包含第一层条件 $v+k_1q\ge0$。取 $q=1,\ v=-3/2$ 得到以下[同一点对照](../Tests/LinearGainOrder.lean#L32)。

| 斜率次序 $(k_1,k_2)$ | 末行 | 可行输入 | $\psi_1$ | 是否属于初始交集 |
| --- | --- | --- | --- | --- |
| $(1,2)$ | $u-5/2$ | $u\ge5/2$ | $-1/2$ | 否 |
| $(2,1)$ | $u-5/2$ | $u\ge5/2$ | $1/2$ | 是 |

两者都允许 $u=5/2$。只凭相同的末行，无法把一组增益的沿解保证直接用于另一组的全部初值。若要与指数控制障碍函数（ECBF）建立一般等价，还要逐项匹配输入输出线性化的适用域与相对阶、极点与系数、允许输入及高阶初值域。本库未证明一般等价，上述对照也没有否定在匹配条件下的等价。

<a id="hocbf-exit"></a>

### 反例三十七 · 整条轨迹满足印刷式控制约束，交集仍失去不变性

取 $\dot q=v,\ \dot v=u$、$U=[-1,1]$、$t\ge0$、$\alpha_1=\alpha_2=\mathrm{id}$，令

$$
b(t,q,v)=e^t(q+t)+2-t,\qquad k(t,q,v)=0.
$$

**正则性和相对阶。** [输出为 $C^2$](../Tests/Counterexamples/HOCBF.lean#L49)。有 $L_gb=0$，而 $L_gDb=L_gL_fb=L_g\psi_1=e^t$，作用于输入 $u$ 给出 $e^tu$。系数处处非零，故满足[统一时变相对阶二](../Tests/Counterexamples/HOCBF.lean#L188)及零水平集上的空间条件。[纯导数所需各切片](../Tests/Counterexamples/HOCBF.lean#L362)均可微。恒等增益在全实轴上保号。[反馈全局 Lipschitz](../Tests/Counterexamples/HOCBF.lean#L126) 且[闭环前向完备](../Tests/Counterexamples/HOCBF.lean#L137)。

**整个交集上的定义。** 由 $Db=e^t(q+t+1+v)-1$ 和 $\psi_1=Db+b$，得到

$$
\begin{aligned}
P_2 &= e^t u+2\psi_1+2(e^t-1)+t,\\
R_2 &= P_2+2e^tv
     =e^t\bigl(4(q+t+1+v)+u\bigr)-t .
\end{aligned}
$$

[两个混合项](../Tests/Counterexamples/HOCBF.lean#L303)分别等于 $e^tv$。对所有 $t\ge0$、所有 $b\ge0,\ \psi_1\ge0$ 的状态，取 $u=0$ 就使 $P_2\ge0$，因而[印刷式证书成立](../Tests/Counterexamples/HOCBF.lean#L381)。在 $(t,q,v)=(0,1,-3)$ 处有 $b=3,\ \psi_1=1$，但 $R_2=u-4\le-3$，所以[同一组增益不满足递推定义](../Tests/Counterexamples/HOCBF.lean#L254)。这没有排除使用其他增益的可能。

**实际控制和轨迹。** 取[全局解](../Tests/Counterexamples/HOCBF.lean#L131) $q(t)=-t,\ v(t)=-1$。沿该解，

$$
b=2-t,\qquad \psi_1=1-t,\qquad P_2=2e^t-t>0,\qquad R_2=-t.
$$

严格正性由 $e^t\ge1+t$ 得到。[式 (3.7) 的印刷式输入条件](../Tests/Counterexamples/HOCBF.lean#L352)在离开交集之后依然成立，[递推输入条件](../Tests/Counterexamples/HOCBF.lean#L355)则在每个 $t>0$ 都失效。

| 时刻 | $b$ | $\psi_1$ | 结论 |
| --- | --- | --- | --- |
| $0$ | $2$ | $1$ | 两个初始约束均严格成立。 |
| $1$ | $1$ | $0$ | 仍在交集内，此时 $\dot\psi_1=-1$，随后立即离开。 |
| $2$ | $0$ | $-1$ | 已离开交集，原始输出达到零。 |
| $3$ | $-1$ | $-2$ | 原始安全约束也已失效。 |

[完整反例](../Tests/Counterexamples/HOCBF.lean#L391)否定了对一条给定解按式面分别计算纯导数就能保证安全的推断。此处 $L_f$ 只对状态变量求导。若将控制约束明确解释为沿解递推，或定义其他已经包含混合项的算子，须重新核对等式。此例没有满足修正后的输入条件，不能反驳修正定理。与[反例三十四](#hobf-exit)相比，这里的末级递推值在交集内就已经可以严格为负。

<a id="all-solutions-50"></a>

### 反例五十 · 所有合格起点解均满足式 (3.7)，仍有解越界

**先区分量词。** 设 $C(t)$ 是高阶安全交集，$K_P(t,z)$ 是按印刷式 (3.7) 得到的输入集。在原书印刷第 21–22 页（PDF 第 38–39 页），定义 3.3 检查交集内每个状态处的上确界，定理 3.2 沿 $x(t)$ 对每个未来时刻提出输入要求。为检验更强的解释，固定同一反馈 $k$，考虑[所有合格起点解上的条件](../ILeanSafeAutonomyCBF/HOCBF/ForwardInvariance.lean#L167)

$$
\forall x,\quad
\bigl[x\text{ 是从 }a\text{ 开始的半轴解}\ \land\ x(a)\in C(a)\bigr]
\ \Longrightarrow\
\forall t\ge a,\quad k(t,x(t))\in K_P(t,x(t)).
$$

这里未在右侧添加 $x(t)\in C(t)$ 作为前提。即使某条解已经离开交集，也继续检查该解。解存在性由[前向完备性](#continuation)单独保证。

#### 原模型为什么无法直接加强

[反例三十七](#hocbf-exit)保留原声明。其零反馈在交集内处处合格，且在指定解 $(-t,-1)$ 上全程合格。对同一双积分器另取 $(q_0,v_0)=(1,-4)$，得到[半轴解](../Tests/Counterexamples/HOCBFOriginalScope.lean#L20) $(1-4t,-4)$，初始 $(b,\psi_1)=(3,0)$。代入原模型的印刷式，

$$
P_2(t,q,v,u)=e^t(u+4q+4t+4+2v)-t,\qquad
P_2(t,1-4t,-4,0)=-12te^t-t<0\quad(t>0).
$$

这就[否定了原模型的全称条件](../Tests/Counterexamples/HOCBFOriginalScope.lean#L46)。将速度改为 $-3$，两层初值变为 $(3,1)$，在 $t=1$ 仍有 $P_2=-6e-1<0$，见[严格初值对照](../Tests/Counterexamples/HOCBFOriginalScope.lean#L57)。

#### 只改变漂移，保留原障碍与控制器

按[初审报告](第3章_HOCBF理论库只读审查报告_763f844.pdf)第 12 页取

$$
q'=v,\qquad v'=-4q-2v-4+u,\qquad U=[-1,1],\qquad k(t,q,v)=0,
$$

$$
b(t,q,v)=e^t(q+t)+2-t,\qquad \alpha_1=\alpha_2=\mathrm{id}.
$$

[新系统](../Tests/Counterexamples/HOCBFAllSolutions.lean#L38)直接复用原模型的控制通道和输入盒。反馈的 Lipschitz 常数为零，闭环是仿射场，应用 P2-01 的充分条件得到[任意初始时刻的前向完备性](../Tests/Counterexamples/HOCBFAllSolutions.lean#L46)。改变加速度不影响 $b$ 或 $\psi_1=e^t(2q+2t+1+v)+1-t$，故[交集逐时相同](../Tests/Counterexamples/HOCBFAllSolutions.lean#L68)。相对阶仍为二，末级输入系数为 $e^t>0$。

加速度变化使原来 $P_2$ 中的状态项抵消。[印刷展开](../Tests/Counterexamples/HOCBFAllSolutions.lean#L127)与[实际递推](../Tests/Counterexamples/HOCBFAllSolutions.lean#L138)分别给出

$$
P_2=e^t(4t+u)-t,\qquad R_2=P_2+2e^t v.
$$

差项来自 $\partial_t(L_f b)$ 和 $L_f(\partial_t b)$，两项各为 $e^t v$。对 $t\ge0$，$e^t\ge1$，所以

$$
P_2(t,q,v,0)=t(4e^t-1)\ge3t\ge0.
$$

这个下界适用于**所有状态**，$t>0$ 时严格为正。因 $0\in U$，[印刷版证书](../Tests/Counterexamples/HOCBFAllSolutions.lean#L160)与[全称条件](../Tests/Counterexamples/HOCBFAllSolutions.lean#L157)均成立。证明没有假设轨迹会留在交集内。

#### 一族解在同一时刻越界

取 $3\le c\le4$，初值 $(q_0,v_0)=(3,-4-c)$，初始两层为 $(5,4-c)$。令 $\omega=\sqrt3$，[显式半轴解](../Tests/Counterexamples/HOCBFOrbit.lean#L46)的第一分量满足

$$
q_c(t)+1=e^{-t}\left(4\cos(\omega t)-\frac{c}{\omega}\sin(\omega t)\right),
\qquad v_c(t)=q'_c(t).
$$

取 $\tau=\pi/(2\sqrt3)\in(0,1)$，此时余弦为零，正弦为一。由于 $\tau-1<0$ 且 $e^\tau\ge1$，有

$$
b(\tau,q_c(\tau),v_c(\tau))
=e^\tau(\tau-1)-\frac{c}{\sqrt3}+2-\tau
\le1-\frac{c}{\sqrt3}<0.
$$

[整族解的结论](../Tests/Counterexamples/HOCBFAllSolutions.lean#L185)同时覆盖下表两种初值。$\tau$ 是确证越界的时刻，证明不要求它是首次越界时刻。

| 见证 | $(q_0,v_0)$ | $(b_0,\psi_1(0))$ | $P_2(0)$ | $R_2(0)$ | $b(\tau)$ |
| --- | --- | --- | ---: | ---: | --- |
| [报告候选](../Tests/Counterexamples/HOCBFOrbit.lean#L90) | $(3,-8)$ | $(5,0)$ | 0 | $-16$ | $<0$ |
| [严格正初值](../Tests/Counterexamples/HOCBFOrbit.lean#L100) | $(3,-7)$ | $(5,1)$ | 0 | $-14$ | $<0$ |

#### 与修正版定理的关系

[反例五十](../Tests/Counterexamples/HOCBFAllSolutions.lean#L242)排除了仅加强轨迹量词就能恢复安全保证的解释。严格正初值处有 $R_2(0,u)=u-14\le-13$，所以相同增益下[递推版证书不成立](../Tests/Counterexamples/HOCBFAllSolutions.lean#L214)。[HOCBF-033](TheoremIndex.md#hocbf-033) 所要求的 $P_m\le R_m$ 在起点也已经[失效](../Tests/Counterexamples/HOCBFAllSolutions.lean#L203)。原有全导数定理、沿解比较充分条件和自治输出版本均保留。

一般地，在印刷版证书、增益负侧保号和全称条件下，如果一条合格解在 $d$ 时越界，[HOCBF-039](TheoremIndex.md#hocbf-039) 保证沿同一解存在 $s\in[a,d]$，使 $\psi_{m-1}<0$ 且 $R_m<0\le P_m$。否则，最后受约束层每次为负时递推值都非负，有限段比较将推出 $x(d)\in C(d)$，产生矛盾。本例初始 $\psi_1\ge0$，故该 $s$ 必为正，由 $P_2\ge3s$ 得到更强的[严格分歧 $R_2<0<P_2$](../Tests/Counterexamples/HOCBFAllSolutions.lean#L224)。

<a id="hocbf-unattained"></a>

### 反例三十八 · 一阶表达式相等，上确界仍可能取不到

复用[反例二十八的系统和闭输入集](#unattained-cbf)。取 $\dot x=-x-u_1$、$b(t,x)=x$、$\alpha_1=\mathrm{id}$，令

$$
U=\{(u_1,u_2)\mid u_1\ge0,\ u_2\ge0,\ u_1u_2\ge1\}.
$$

这时 $m=1$，$P_1=R_1=-u_1$。每个允许输入都满足 $u_1>0$，但 $(s,1/s)\in U$ 对每个 $s>0$ 成立。令 $s\downarrow0$ 可得两种上确界均为零。[`Unattained.hocbf_unattained`](../Tests/Counterexamples/Unattained.lean#L174) 验证两种定义都成立，两种实际输入集却都为空。该例检验从上确界到实际选择的推断，未提供满足控制条件的轨迹。

若 $U$ 紧，末级值对输入连续，可用[印刷式](../ILeanSafeAutonomyCBF/HOCBF/Book.lean#L78)或[递推式](../ILeanSafeAutonomyCBF/HOCBF/Basic.lean#L109)的 `exists_isMaxOn` 在指定的交集点取得允许输入。这一逐点存在性仍没有给出跨状态的 Lipschitz 选择或闭环全局解。

<a id="acc"></a>

## 第 3.3 节 · 自适应巡航控制

**三个问题应分开检验。** 给定状态属于高阶交集，表示距离及第一层初始条件成立。在这个状态下是否存在允许的加速度，还要检查[输入区间](#acc-feasibility)。要把安全结论延续到未来，还要对实际闭环解验证控制条件。对原书初始状态，本库给出[一条从初值出发的全局解](#acc-trajectory)。对其他初始状态，[线性反例](#acc-linear-exit)和[二次反例](#acc-quadratic-exit)分别否定由高阶初值直接推断点态可行性。

### 原书模型与式 (3.10)

| 原书位置（印刷页 / PDF 页） | 形式化内容 |
| --- | --- |
| 例 2.1，式 (2.8)（9 / 26） | 原书按 $(z,v)$ 排列，$\dot z=v_p-v$、$\dot v=u$，$v,v_p>0$，前车恒速，$u\in\mathbb R$。例 3.1 和 [Lean 动力学](../Examples/AdaptiveCruiseControl.lean#L59)改按 $(v,z)$ 排列。第 3.3 节另加加速度界。 |
| 例 3.1，式 (3.1)–(3.2)（19 / 36） | [安全集](../Examples/AdaptiveCruiseControl.lean#L64)由 $b=z-\delta\ge0$ 描述。第 2 章中的最小距离 $l_0$ 在这里记作 $\delta$。取恒等增益时，[一阶式](../Examples/AdaptiveCruiseControl.lean#L90)为 $v_p-v+b\ge0$。 |
| 例 3.2，式 (3.10)（22 / 39） | [相对阶为 2](../Examples/AdaptiveCruiseControl.lean#L101)。两层都取 $\alpha(r)=r^2$。[展开等式](../Examples/AdaptiveCruiseControl.lean#L241)对所有状态和输入成立。 |
| 第 3.3 节，图 3.1（23 / 40） | 按该节的加权递推，线性增益取 $p=1$，二次增益取 $p=0.02$。检验图中两层约束的数学含义、初值及输入限制。书中步长 $\Delta t=0.1$ 作为参数登记，未据此推断采样间安全。 |

系统在环境平面 $\mathbb R^2$ 上定义，便于使用环境导数。物理速度正值由[独立的沿解条件](#acc-speed)保证。记 $w=v_p-v$。由[间距导数](../Examples/AdaptiveCruiseControl.lean#L128)和[相对速度导数](../Examples/AdaptiveCruiseControl.lean#L135)可得 $\dot b=w$、$\dot w=-u$。因 $L_g b=0$，任何加速度对式 (3.2) 左侧的即时值都没有影响，[一阶边界正则性失败](../Examples/AdaptiveCruiseControl.lean#L96)。若 $w+b\ge0$，所有允许输入都满足该行。若 $w+b<0$，没有输入能使该行成立。又因 $L_gL_f b=-1$，加速度在下一层出现。固定前车速度是此处的关键假设。

例 3.2 中 $\psi_1=w+b^2$。由 $\dot\psi_1=-u+2bw$ 得

$$
\psi_2=-u+2bw+(w+b^2)^2=-u+2bw+w^2+2b^2w+b^4.
$$

这里障碍函数不显含时间，[印刷式和全导数递推值相同](../Examples/AdaptiveCruiseControl.lean#L179)。第 3.3 节把权重放在每一级增益之前，因此平方项为 $p(w+p b^2)^2$。直接把式 (3.10) 整体乘 $p$ 会改变系数。

**图 3.1 的参数来源。** 二次增益的两层权重均为 $p$，得到 $\psi_1=w+pb^2$、$\psi_2=-u+2pbw+p(w+pb^2)^2$。例 3.2 的 (3.10) 对应 $p=1$，图中二次曲线取 $1/50$。原文用 $v_0(t)$ 记给定的前车速度，此处沿用式 (2.8) 的 $v_p$。

| 来源 | 数据及可核验结论 |
| --- | --- |
| 印刷第 23 页 / PDF 第 40 页 | $v(t_0)=20$、$v_p=13.89$、$v_d=24$（m/s），$z(t_0)=100$、$\delta=10$（m），$g=9.81$ m/s²，输入界 $\pm0.4g$。MATLAB 用 `quadprog` 解 QP、`ode45` 积分，采样步长 $0.1$ 秒。 |
| 代入原书参数 | [初值核算](../Tests/ACC.lean#L21)给出 $b_0=90$、$w_0=-6.11$。[线性](../Tests/ACC.lean#L26)和[二次](../Tests/ACC.lean#L34)两条 $\psi_1$ 的初值分别为 $83.89$ 与 $155.89$。[首点可行集](../Tests/ACC.lean#L43)均为整个 $[-3.924,3.924]$。 |
| 项目另选 | [显式连续反馈](#acc-trajectory)与[首段 QP](../Examples/ACCHeldQP.lean#L129)是两组独立检验。后者取跟踪率和松弛罚权均为 1，证明[首段安全](../Examples/ACCHeldQP.lean#L136)。两者均未复现图 3.1 的完整曲线。 |

<a id="acc-comparison"></a>

### 二次增益的比较证明

对 $p>0$，$r\mapsto pr^2$ 在任意 $[0,D)$、$D>0$ 上满足[普通 K 类条件](TheoremIndex.md#fnd-014)，Lipschitz 常数可取 $2pD$。它在非负半轴上[没有统一 Lipschitz 常数](TheoremIndex.md#fnd-015)，并且负值处[严格为正](TheoremIndex.md#fnd-016)。全平面上的 $b=z-\delta$ 又没有有限上界，故 [ACC 二次增益无法满足现有全域递推链证书](../Examples/ACCSafety.lean#L27)。此处没有改动定义 2.1 或原有 HOCBF 证书，也没有在负半轴改写原多项式。

[标量比较引理](../ILeanSafeAutonomyCBF/Foundations/QuadraticComparison.lean#L58)用以下方式绕开全域要求。设 $y(a)\ge0$，已给定闭区间 $[a,d]$ 上的域内导数，且 $\dot y+p y^2\ge0$。

1. 可微性给出连续性，故 $p y$ 在该紧区间有下界 $c$。
2. 当 $y<0$ 时，$c\le p y$ 乘以 $y$ 后不等号反向，得到 $\dot y+c y\ge\dot y+p y^2\ge0$。
3. 令 $W(t)=e^{ct}y(t)$。在 $W<0$ 处有 $\dot W=e^{ct}(\dot y+c y)\ge0$。由已有的[非负性引理](../ILeanSafeAutonomyCBF/Foundations/Nonnegative.lean#L18)，$W$ 全段非负，因而 $y$ 全段非负。

比较结论本身对任意实常数 $p$ 成立。将它应用于 $\psi_1$ 和 $b$，先用实际输入给出的 $\dot\psi_1+p\psi_1^2\ge0$ 得 $\psi_1\ge0$，再用 $\dot b+p b^2=\psi_1$ 得 $b\ge0$。两步都需要对应的非负初值。[一般阶版本](TheoremIndex.md#hocbf-037)允许各层有不同的系数。

| 结论 | 使用范围 |
| --- | --- |
| [线性区间版](../Examples/ACCSafety.lean#L51)与[二次区间版](../Examples/ACCSafety.lean#L63) | 给定任意有限闭区间上的解、两层初值和全段实际输入条件。线性证明使用正增益。 |
| [线性半轴版](../Examples/ACCSafety.lean#L74)与[二次半轴版](../Examples/ACCSafety.lean#L87) | 对每个 $t\ge a$ 在 $[a,t]$ 上应用区间版，从而得到交集成员条件与 $z(t)\ge\delta$。 |
| [原书二次输入集的调用](../Tests/ACCSafety.lean#L41) | 从书中给定状态出发，用印刷式允许输入集完成区间证明。 |

此处仅在轨迹上检验递推层可微性和低阶输入系数消失。证明没有把未来状态仍在交集内当作前提。也不能从初值点的输入非空推出整段都有可行控制。

<a id="acc-feasibility"></a>

### ACC 在给定状态下的联合可行性

原书第 3.3 节（印刷第 23 页，PDF 第 40 页）给出加速度界。记 $x=(v,z)$、$b=z-\delta$、$w=v_p-v$。设输入区间 $U=[\ell,h]$，两层增益使用相同的 $p>0$。此处安全距离不显含时间，印刷式与递推式都给出 $\psi_2=B(x)-u$。对应的上界为

| 增益 | 第一层 $\psi_1$ | 仅由高阶约束得到的加速度上界 $B(x)$ |
| --- | --- | --- |
| [线性](../Examples/AdaptiveCruiseControl.lean#L50) | $w+pb$ | $2pw+p^2 b$ |
| [二次](../Examples/AdaptiveCruiseControl.lean#L54) | $w+pb^2$ | $2pbw+p(w+pb^2)^2$ |

**充要条件。** 共同输入集及其非空判据为

$$
K(x)=[\ell,\min\{h,B(x)\}],\qquad
K(x)\ne\varnothing\iff \ell\le h\ \land\ \ell\le B(x).
$$

任一共同输入均不低于 $\ell$，且同时不高于 $h$ 和 $B(x)$。反过来，两项比较都成立时取 $u=\ell$ 即可。这个证明也覆盖区间端点相等的情形。若 $\ell>h$，输入区间本身为空。若 $\ell\le h$，则[上确界在下端点取到](../ILeanSafeAutonomyCBF/Constraints/ScalarBounds.lean#L43)，其值为 $B(x)-\ell$。

| 核对对象 | 线性增益 | 二次增益 |
| --- | --- | --- |
| 高阶交集 | [两层条件](../Examples/ACCFeasibility.lean#L59) | [两层条件](../Examples/ACCFeasibility.lean#L64) |
| 输入区间 | [递推式](../Examples/ACCFeasibility.lean#L70)、[印刷式](../Examples/ACCFeasibility.lean#L75) | [递推式](../Examples/ACCFeasibility.lean#L94)、[印刷式](../Examples/ACCFeasibility.lean#L99) |
| 是否存在共同输入 | [充要条件](../Examples/ACCFeasibility.lean#L81)、[第 2 章接口](../Examples/ACCFeasibility.lean#L87) | [充要条件](../Examples/ACCFeasibility.lean#L105)、[第 2 章接口](../Examples/ACCFeasibility.lean#L111) |

**原书初值。** [给定参数](../Examples/ACCFeasibility.lean#L22)为 $v_p=13.89$、$\delta=10$、$(v,z)=(20,100)$ 和 $\ell=-0.4g,\ h=0.4g,\ g=9.81$。Lean 用精确实数验证 [$0.4g=3.924,\ b=90,\ w=-6.11$](../Tests/ACC.lean#L21)。各列数值均为精确值。

| 选取的增益 | $\psi_1$ | $B(x)$ | $K(x)$ |
| --- | ---: | ---: | --- |
| [线性，$p=1$](../Tests/ACC.lean#L26) | $83.89$ | $77.78$ | $[-3.924,3.924]$ |
| [二次，$p=0.02$](../Tests/ACC.lean#L34) | $155.89$ | $464.037842$ | $[-3.924,3.924]$ |

两种增益在该初值下都允许[整个输入区间](../Tests/ACC.lean#L43)，包括[零输入](../Tests/ACC.lean#L59)。此外，[线性边界正例](../Tests/ACC.lean#L74)取 $(v,z)=(17.89,14.076)$，得到 $b=4.076$、$w=-4$、$\psi_1=0.076$。此时 $B(x)=\ell$，共同输入集恰好为 $\{-3.924\}$。以上结论只涉及所给状态处的距离约束和加速度限制，后续时刻的可行性须另行证明。

<a id="acc-linear-exit"></a>

### 反例三十九 · 线性增益下两层初值严格为正，输入集为空

保留原书前车速度、安全距离和加速度界，取 $p=1$，将初值改为 $(v,z)=(18.89,16)$。此时 $b=6$、$w=-5$，所以 $\psi_1=-5+6=1$。尽管两层初值都严格为正，控制必须满足

$$
u\le B(x)=2(-5)+6=-4.
$$

实际下界为 $\ell=-3.924$，因此 $K(x)=\varnothing$。[线性反例](../Tests/Counterexamples/ACC.lean#L62)验证两种公式的上确界均为 $-4-(-3.924)=-0.076<0$。

<a id="acc-quadratic-exit"></a>

### 反例四十 · 二次增益下两层初值严格为正，输入集为空

取 $p=0.02$，将初值改为 $(v,z)=(20.89,30)$，其他物理参数仍与原书相同。此时 $b=20$、$w=-7$，所以 $\psi_1=-7+0.02\cdot20^2=1$。控制必须满足

$$
u\le B(x)=2\cdot0.02\cdot20\cdot(-7)+0.02\cdot1^2=-5.58.
$$

故 $K(x)=\varnothing$。[二次反例](../Tests/Counterexamples/ACC.lean#L89)验证两种公式的上确界均为 $-5.58-(-3.924)=-1.656<0$。该矛盾直接来自输入限制，与二次增益能否满足全域正则性假设无关。

**反例的范围。** 两个反例都[否定了对应固定增益的全交集证书](../Tests/Counterexamples/ACC.lean#L26)。只要交集内存在一个点使上确界严格为负，定义 3.3 要求的逐点上确界条件就不成立。这些证明没有排除更换增益或限制状态域后的可行性，也没有断言原书初值出发的轨迹会到达上述两个状态。

<a id="acc-trajectory"></a>

### 从原书初值出发的连续时间正例

为验证上述沿解条件确实可以同时满足，项目独立选取反馈 $k(t,v,z)=(13.89-v)/2$。这是对安全定理的应用，原书 QP 的最优性和图 3.1 的数值复现不在本次证明范围。以 $t_0=0$ 为时间原点，记 $E(t)=e^{-t/2}$，取

$$
v(t)=13.89+6.11E(t),\qquad z(t)=100-12.22(1-E(t)),\qquad u(t)=-3.055E(t).
$$

Lean 验证了[反馈 Lipschitz 性](../Tests/ACCTrajectory.lean#L33)、[初值](../Tests/ACCTrajectory.lean#L44)及[闭环方程](../Tests/ACCTrajectory.lean#L55)。对每个 $t\ge0$，均有[正速度且低于目标速度](../Tests/ACCTrajectory.lean#L71)、[允许的加速度](../Tests/ACCTrajectory.lean#L76)以及[间距余量 $77.78\le b(t)\le90$](../Tests/ACCTrajectory.lean#L83)。下界是相对最小距离 $10$ 米的余量。实际车距至少为 $87.78$ 米。

[线性输入条件](../Tests/ACCTrajectory.lean#L92)与[二次输入条件](../Tests/ACCTrajectory.lean#L101)沿这条解全程成立，故两套增益给出的[交集同时保持](../Tests/ACCTrajectory.lean#L117)。反例三十九、四十更换了初始状态，与本条正例相容。

<a id="acc-speed"></a>

### P2-08　自车速度严格为正的充分条件

例 2.1（印刷第 9 页，PDF 第 26 页）约定 $v>0$、$v_p>0$。前车速度 $v_p$ 为严格正的常数，自车状态须留在[开集](../Examples/ACCSpeed.lean#L24) $\{(v,z):v>0\}$。例 3.1、例 3.2 和第 3.3 节考察的是车距。到达 $v=0$ 时已经离开正速度域，即使此时 $z>\delta$。

**沿解的充分条件。** 取常数 $\kappa>0$。给定覆盖 $[a,t]$ 的闭环解，若 $v(a)>0$，实际加速度在整个区间满足[速度约束](../Examples/ACCSpeedFeasibility.lean#L18) $u(s)\ge-\kappa v(s)$，则

$$
v(t)\ \ge\ e^{-\kappa(t-a)}v(a)\ >\ 0 .
$$

[投影闭环方程](../Examples/ACCSpeed.lean#L29)得到 $\dot v=u$，所以 $y=-v$ 满足 $\dot y+\kappa y\le0$。将 [FND-006](TheoremIndex.md#fnd-006) 的常数项取零，再取负号，得到[指数下界](../Examples/ACCSpeed.lean#L37)。它可以从任意时刻重新使用。由此分别得到[闭区间](../Examples/ACCSpeed.lean#L51)与[半轴](../Examples/ACCSpeed.lean#L61)上的严格正性。若反馈在所有时刻和状态都满足该行，还得到[正速度域的前向不变性](../Examples/ACCSpeed.lean#L72)。这些结论都以已有解为对象。指数下界允许速度趋于零，不能据此给出整个半轴上一致的正常数下界。

**当前输入的充要条件。** 沿用[两种车距上界](#acc-feasibility)。对固定时刻和状态，令 $L=\max\{\ell,-\kappa v\}$，$H=\min\{h,B\}$。共同输入集恰为 $[L,H]$，故

$$
\bigl(\exists u\in[\ell,h],\quad -\kappa v\le u\le B\bigr)
\quad\Longleftrightarrow\quad L\le H .
$$

任一可行 $u$ 满足 $L\le u\le H$。反向取 $u=L$，等号时它是唯一选择。对[线性](../Examples/ACCSpeedFeasibility.lean#L39)或[二次](../Examples/ACCSpeedFeasibility.lean#L49)车距行分别取其上界。若额外要求[同一输入满足两行](../Examples/ACCSpeedFeasibility.lean#L62)，则取 $B=\min\{B_1,B_2\}$。第 2 章的[联合可行性接口](../Examples/ACCSpeedFeasibility.lean#L29)还允许任意一族上界。这里的充要性只针对加入速度行后的逐点约束。它不保证未来可行，也没有将速度行当作严格正性的必要条件。保证车距仍需相应的高阶初值和沿解输入条件。

**同一初态下的正例。** 取 $v_p=13.89$、$(v(0),z(0))=(20,100)$、$\delta=10$、$|u|\le3.924$。沿用项目的[连续反馈](#acc-trajectory) $u=(v_p-v)/2$，另取 $\kappa=1/2$，则[速度行余量](../Tests/ACCSpeed.lean#L27)为 $u+\kappa v=v_p/2>0$。同一控制量满足[两种增益与输入界](../Tests/ACCSpeed.lean#L44)。由比较定理直接得 [$v(t)\ge20e^{-t/2}$](../Tests/ACCSpeed.lean#L51)，与已有车距证明合并得到[$v(t)>0$ 且 $z(t)\ge10$](../Tests/ACCSpeed.lean#L59)。反馈与速度行均为项目选取，未声称它们是原书 QP 的最优解。

<a id="acc-speed-56"></a>

### 反例 56　最大制动保持车距，却在有限时间离开正速度域

[反例 56](../Tests/Counterexamples/ACCSpeed.lean#L142)对应[审查报告](第3章_HOCBF理论库只读审查报告_763f844.pdf)第 14 页。反例 39、40 在其他初态考察输入是否存在。本例从上述原书初态出发，实际施加允许的最大制动 $u=-3.924$。以下等式是[闭环方程的精确解](../Tests/Counterexamples/ACCSpeed.lean#L38)，时间以秒计。

$$
v(t)=20-3.924t,\qquad z(t)=100-6.11t+1.962t^2,\qquad
w(t)=-6.11+3.924t .
$$

1. **车距与高阶条件。** 配方得到 [$b(t)=z(t)-10>85$](../Tests/Counterexamples/ACCSpeed.lean#L49)。当 $t\ge0$ 时，$w\ge-6.11$，所以 $w+b>0$。又因 $b^2\ge85b$，有 [$w+0.02b^2\ge b$](../Tests/Counterexamples/ACCSpeed.lean#L63)。两种增益的初值和后续各层均满足要求。
2. **实际输入。** $B_1=2w+b>0$，$B_2=0.04bw+0.02(w+0.02b^2)^2\ge-0.2444b+0.02b^2>0$。于是 $-3.924$ 同时满足输入盒与两条车距上界。Lean [逐时检查](../Tests/Counterexamples/ACCSpeed.lean#L134)了两种增益各自的印刷式和递推式。
3. **首次越域。** 在 $t_*=5000/981\approx5.097$ 秒之前[速度严格为正](../Tests/Counterexamples/ACCSpeed.lean#L103)，[此刻恰为零](../Tests/Counterexamples/ACCSpeed.lean#L107)。此后速度为负，[第 6 秒为 $-3.544$ m/s](../Tests/Counterexamples/ACCSpeed.lean#L115)。负速段仅是环境方程的数学延拓，首次停车已经足以否定正速度保持。
4. **新增速度行何时起作用。** 对任意 $\kappa>0$，最大制动满足该行[当且仅当](../Tests/ACCSpeed.lean#L73) $t\le t_*-1/\kappa$。因此总能在停车前找到[仍有正速度、最大制动失效、零加速度可行](../Tests/ACCSpeed.lean#L81)的时刻。取 $\kappa=1/2$ 时，[初始检查通过，4 秒时已失败](../Tests/ACCSpeed.lean#L97)。替代输入只说明该状态仍有选择，不能推断切换后的整条轨迹。

反例否定的是从车距安全和加速度合规推出自车速度始终严格为正。车距结论在该例中成立，因而它不推翻定理 3.2 的车距安全结论。

<a id="acc-tracking"></a>

### 速度目标与代价的适用范围

第 3.3 节取 $v_d=24$，速度误差 $V=(v-v_d)^2$ 的初值为 $16$。[沿解导数](../Examples/ACCTracking.lean#L42)是 $2(v-v_d)u$。在 $(v_d,1)$ 点，$V=0$ 而完整状态非零，故[无法满足定义 2.4 对完整状态的正二次下界](../Examples/ACCTracking.lean#L53)。这不影响将它作为速度跟踪量使用。

**长期安全对速度的限制。** [速度极限定理](../Examples/ACCTracking.lean#L120)表明，若始终保持最小间距且自车速度有极限，极限不能超过前车恒定速度。否则可以在两速度间取 $m$，使充分晚时 $v(t)\ge m>v_p$，于是 $b(t)+(m-v_p)t$ 单调不增，与 $b(t)\ge0$ 矛盾。代入原书参数，[无限时域安全与速度收敛到 24 不能同时成立](../Tests/ACCSafety.lean#L74)。该结论允许有限时域内将 24 作为期望速度，也没有排除瞬间达到该值。

对 $J(u)=\int_a^d u(t)^2\,dt$，已验证[有界可测输入的可积性](../Examples/ACCTracking.lean#L65)及[与第 2 章 OCP 目标的一致性](../Examples/ACCTracking.lean#L111)。时间平移为 $t=a+s$，时长取 $d-a>0$。由于终端权重为零，OCP 接口中的目标状态字段不影响此代价。这里检验的是目标函数及其定义域，未证明最优解存在或给出采样控制器。

<a id="ihocbf"></a>

## 第 3.4 节 · 多输入系统与积分型高阶控制障碍函数

原书印刷第 23–28 页，PDF 第 40–45 页，范围止于注 3.4。定理 3.3 采用[条件版](TheoremIndex.md#ihocbf-010)。审查基线中的三个反例分别涉及[导数展开](#ihocbf-derivative)、[辅助初值](#ihocbf-box)和[原系统初值范围](#ihocbf-lift)。[整改 P1-02](Chapter3Remediation.md#p1-02) 补充了[丢列反例](#dropped-direct-channel)。[整改 P1-03](Chapter3Remediation.md#p1-03) 检查[二阶直达系数](#direct-coefficient)。

### 定义 3.4 · 在指定区域记录每个方向

在非空区域 $D$ 上，给定控制方向 $e_j$。本库要求 $r_j>0$，各次求导的漂移迭代在相应点可微，并且在 $D$ 上逐点有

$$
L_gL_f^i b(x)e_j=0\quad(i+1<r_j),\qquad
L_gL_f^{r_j-1}b(x)e_j\ne0.
$$

[分通道证书](../ILeanSafeAutonomyCBF/Dynamics/ChannelDegree.lean#L34)用带索引的函数保存方向和阶次。两个通道同阶仍保留两个条目。恒不出现的方向不分配虚拟阶数。非空方向族张成输入空间时，[整行首次非零的阶数恰为最小通道阶](TheoremIndex.md#rd-022)。有限非空时可取最大阶 $\bar m$，按 $\bar m-r_j$ 规划积分深度。此差值只决定候选增广结构。

[隔离方向的沿解公式](TheoremIndex.md#rd-019)只激活该方向。在多通道同时工作时，先出现的控制及其导数可能进入后续的全导数。[回归测试](../Tests/ChannelDegree.lean)分别检查非张成族、同阶、缺失通道和混合输入。对实际的增广系统仍需重新证明相对阶。

<a id="channel-family"></a>

### 定义 3.4–3.5 · 空方向族、阶数值域与最大阶见证

原书定义 3.4（印刷第 24 页，PDF 第 41 页）按控制分量记录首次出现的阶数。项目允许只选择部分方向。设 $J$ 为所选指标类型，$e:J\to U$ 为控制方向，$r:J\to\mathbb N$ 为阶数。这里的“空族”指 $J$ 中没有指标。选中了一个零方向仍有指标，须核验其分通道条件。

[方向族证书](../ILeanSafeAutonomyCBF/Dynamics/ChannelDegree.lean#L45)是全称命题

$$
\forall j\in J,\quad \operatorname{HasChannelDegreeOn}(S,b,D,e_j,r_j).
$$

若 $J$ 为空，没有需要逐个验证的通道。因此即使 $D=\varnothing$，证书也成立（[RD-025](TheoremIndex.md#rd-025)）。若 $J$ 非空，从任一指标的单通道证书可取出 $D\ne\varnothing$（[RD-026](TheoremIndex.md#rd-026)）。所以当且仅当 $J$ 为空，给定方向和阶数函数在空状态域上满足这项定义，见[空域测试](../Tests/ChannelFamily.lean#L63)。对任意已取到的阶 $m\in\operatorname{range}(r)$，有 $m>0$（[RD-027](TheoremIndex.md#rd-027)）。这个条件在空族上也成立，但此时没有可选出的阶数。

| 已有结论 | 空族的含义 | 非空实例 |
| --- | --- | --- |
| [RD-021](TheoremIndex.md#rd-021) 唯一性 | [两个空函数相等](../Tests/ChannelFamily.lean#L25)，不产生通道 | 对同一对坐标方向，阶数函数[唯一](../Tests/ChannelFamily.lean#L74) |
| [RD-022](TheoremIndex.md#rd-022) 整行阶与最小元等价 | 空族张成零子空间。输入空间[非平凡](../Tests/ChannelFamily.lean#L37)时不满足张成假设。[平凡](../Tests/ChannelFamily.lean#L44)时两侧均为假 | 两坐标方向张成平面，整行阶为 1。只选[第二轴](../Tests/ChannelFamily.lean#L105)时，通道阶 2 不能代表整行 |
| [RD-023](TheoremIndex.md#rd-023) 极值 | 需要有限、非空、张成三个条件。空族即使有限也[没有最小元和最大元](../Tests/ChannelFamily.lean#L29) | [两个通道](../Tests/ChannelFamily.lean#L86)分别取得最小阶 1、最大阶 2 |
| [RD-024](TheoremIndex.md#rd-024) 积分深度 | 既要最大元见证，又要具体指标。空族无法提供两者 | 取 $M=2$，[补阶深度](../Tests/ChannelFamily.lean#L100)分别为 1 和 0 |

**定义 3.5 中的两步排除。** 原书在式 (3.15) 之前选取最大阶，在定义 3.5 中给出增广条件。项目的原系统接口 `IsIHOCBF` 使用直达指标 $\kappa$ 和积分指标 $\iota$，总指标类型为 $\kappa\oplus\iota$。

1. 最大元要求 $M\in\operatorname{range}(r)$ 且 $\forall j,\ r_j\le M$。后者单独对空族成立，前者给出 $r_j=M$ 的指标。这一步已能推出[总指标非空、状态域非空、最大阶为正](../Tests/ChannelMaximum.lean#L26)。加强版本通过 `toIsIHOCBF` 复用同一结论。
2. 若达到最大阶的是积分通道 $j$，阶差条件给出 $r_j+d_j=M$，而辅助链证书给出 $d_j>0$。这与 $r_j=M$ 矛盾。因此必有[原系统最高阶直达通道](TheoremIndex.md#ihocbf-042)。这一推论同时使用最大元、阶差等式和辅助阶正性。它不要求积分指标非空，也不保证选定的重构能保留每个原方向，见[丢列对照](../Tests/ChannelMaximum.lean#L66)。

**固定扩展的证书。** `W.IsIHOCBFWith` 只针对已给定的扩展、增益、阶数与起始时刻。独立下游的 $\dot x=u,\ b=x$ 有一阶方向 1。取 $\dot x=z,\ \dot z=\nu$ 后有二阶增广证书，即使给原系统指定 `Empty ⊕ Unit` 作为通道指标，固定扩展证书仍成立。原系统的两个存在式接口则均不成立，见[下游验证](../integration/Downstream/IntegralDemo/ChannelFamily.lean#L76)。这些差别来自各接口量化的对象，不能据此否定积分增广方法。

<a id="ihocbf-derivative"></a>

### 例 3.3、3.4 与反例四十一 · 三阶展开会改变可行性判断

[式 (3.11) 的实现](../Examples/Unicycle.lean#L39)以障碍物中心为原点，$X=x-x_0,\ Y=y-y_0$。设 $M>0$、$r>0$，$\rho=\sqrt{X^2+Y^2}$，$b=\rho-r$。在 $\rho>0$ 处定义

$$
N=\frac{X\cos\theta+Y\sin\theta}{\rho},\quad
K=\frac{Y\cos\theta-X\sin\theta}{\rho},\quad
H=\frac{1-N^2}{\rho}.
$$

$u_1$ 为角加速度，$u_2$ 为驱动力。式 (3.12) 的两条方向系数分别为 $vK$ 和 $N/M$。在避开圆心的非空区域上，[分通道阶数为 $(3,2)$](../Examples/UnicycleDegree.lean#L144) 当且仅当每一点均满足 $vK\ne0$ 且 $N\ne0$。例如静止时第一项退化。取 $\dot u_2=\nu$ 后，[两个新通道同时为三阶](../Examples/UnicycleLiftedDegree.lean#L93) 等价于原投影区域具有这对阶数。[增广整行是三阶](../Examples/UnicycleLiftedDegree.lean#L119)只要求每点至少一项非零。

沿原系统，$\dot b=vN$，$L_fN=vH+\phi K$，因此

$$
L_f^2 b=v^2H+v\phi K,\qquad
\ddot b=L_f^2 b+(N/M)u_2.
$$

式 (3.13) 使用单位线性增益，末级为 $\ddot b+2\dot b+b$。[原系统二阶行与增广第二层](../Examples/UnicycleIntegral.lean#L231)一致。继续求导时，$L_f^2 b$ 本身依赖 $v$，而 $\dot v=u_2/M$。因此

$$
\frac{d}{dt}L_f^2b=L_f^3 b+(vK)u_1+
\underbrace{\frac{u_2}{M}(2vH+\phi K)}_{\Delta=u_2 L_{g_2} L_f^2 b}.
$$

另一个乘积的导数是 $(L_fN/M)u_2+(N/M)\dot u_2$。式 (3.14) 中保留了这个乘积导数，遗漏了前式的 $\Delta$。式 (3.20) 代入 $\nu=\dot u_2$ 后有同样的问题。令 $P$ 是印刷式左侧，[逐项 Lie 导数核对](../Examples/UnicycleIntegral.lean#L147)和[沿解求导](../Examples/UnicycleIntegral.lean#L204)得到

$$
\psi_3=b^{(3)}+3\ddot b+3\dot b+b=P+\Delta .
$$

[两种数值相等当且仅当 $\Delta=0$](../Examples/UnicycleIntegral.lean#L168)。若只需保证正确不等式，直接检查 $P+\Delta\ge0$ 即可。额外要求 $P\ge0$ 且 $\Delta\ge0$ 也充分，但可能保守。

**精确反例。** 取 $M=1,r=3$，$(X,Y,v,\theta,\phi)=(3,4,1,0,0)$，$u_2=-2$，决策 $(u_1,\nu)=(0,0)$。此时 $\rho=5,N=3/5,K=4/5$，两个通道均未退化。

| 检查对象 | Lean 结果 |
| --- | --- |
| 下三层初值 $(b,\psi_1,\psi_2)$ | $(2,13/5,266/125)$，均严格为正 |
| 真实导数 $(\dot b,\ddot b,b^{(3)})$ | $(3/5,-134/125,-2544/3125)$ |
| 印刷式 $P$ | $881/3125>0$ |
| 遗漏项 $\Delta$ | $-64/125$ |
| 完整递推值 | $-719/3125<0$ |

[反例四十一](../Tests/Counterexamples/Unicycle.lean#L57)有一条真实数学解 $(3+t-t^2,4,1-2t,0,0)$。在 $t=0$ 验证了[各阶导数](../Tests/Counterexamples/Unicycle.lean#L109)。对任何包含 $-2$ 的力区间，$\nu=0$ 通过辅助界，修正主行拒绝 $(0,0)$，但接受 $(1,0)$，见[决策对照](../Tests/Counterexamples/Unicycle.lean#L136)。该模型未附加角加速度界。此轨迹的[距离余量始终至少为 1](../Tests/Counterexamples/Unicycle.lean#L158)，速度在 $t>1/2$ 后为负。反例否定的是两种展开及其逐点判断的等价性，不能据此断言发生碰撞或定理 3.3 失效。

### 定义 3.5 · 增广系统、状态依赖的输入域与实际选择

[式 (3.15) 的增广系统](../ILeanSafeAutonomyCBF/Dynamics/Augmentation.lean#L55)把辅助状态汇总为 $z$，原控制按 $u=Rn+Jz$ 重构，$n$ 是未积分的直接控制。增广漂移为 $(f(x)+g(x)Jz,f_a(z))$，控制项为 $(g(x)Rn,g_a(z)\nu)$。新的决策是 $(n,\nu)$。对 $b(x)$ 在增广系统上递推来定义式 (3.16) 的完整左侧。固定增广状态后它关于决策仿射，见 [IHOCBF-006](TheoremIndex.md#ihocbf-006)。

[完整定义](../ILeanSafeAutonomyCBF/HOCBF/Integral.lean#L132)在给定通道分组及状态、输入类型下对阶数、增广系统与增益取存在量词，检查原方向、最大阶、阶差与重构。[固定证书](../ILeanSafeAutonomyCBF/HOCBF/Integral.lean#L66)保留具体的辅助系统和增益，直接验证增广主链与所有边界链。项目的全局证书沿用定义 3.3 的全空间正则性、正相对阶和递推输入行条件。角度或距离奇点需另做区域或沿解论证。

[式 (3.17)–(3.18)](../ILeanSafeAutonomyCBF/HOCBF/AuxiliaryBounds.lean#L37)对每个辅助通道分别构造下界和上界两条链。[辅助允许集](../ILeanSafeAutonomyCBF/HOCBF/AuxiliaryBounds.lean#L50)要求同一个辅助控制属于辅助系统 $A$ 的输入域，并同时通过全部末级不等式。对单积分器 $\dot z=\nu$，若原界为 $[l,h]$、两侧均用单位增益，则 $U_a(z)=A.\mathrm{inputs}\cap[l-z,h-z]$。项目示例取[全实数输入域](../Examples/SingleIntegrator.lean#L26)，因此[辅助允许区间](../Examples/IntegralBounds.lean#L96)恰为 $[l-z,h-z]$。

[式 (3.19) 的量词对照](Chapter3Coverage.md#quantifiers)区分证书、决策与原解投影。式 (3.19) 在每个主交集点对 $U_n\times U_a(z)$ 取扩展实数上确界。空集上确界为负无穷。实际联合选择能推出这个条件，反向在[当前域紧](TheoremIndex.md#ihocbf-008)时可取到最大值。仅凭上确界非负不能把任意控制代入安全定理。逐点选择也不产生反馈正则性、闭环解存在性或全局完备性。关于上确界不取到的一般风险，参见[反例三十八](../Tests/Counterexamples/Unattained.lean#L174)。

<a id="direct-channels"></a>

### 定义 3.5 的加强条件 · 指定方向的保留

通用版要求 $Rn=\sum_j c_j(n)d_j$，允许某个 $c_j$ 恒为零。[固定扩展上的通道条件](../ILeanSafeAutonomyCBF/HOCBF/DirectChannels.lean#L33)对每个指定直达方向 $d_j$ 给出决策提升 $\ell_j$。设增广漂移和输入映射为 $F,G$，输出为 $\bar b(x,z)=b(x)$。在同一扩展上另外核实

$$
R\ell_j=d_j,\qquad
\big(L_G L_F^{m-1}\bar b\big)(y)(\ell_j,0)\ne 0
\quad\text{对所有增广状态 } y.
$$

第二个条件是逐列假设。固定证书给出 $m>0$、可微性、低层消失和递推末行与增广漂移迭代所得输入行的一致性。结合两者，[每个提升方向的相对阶](TheoremIndex.md#ihocbf-017)均为 $m$。在 $t\ge a$ 和 $i<m$ 时，$\psi_i$ 的输入行在该方向上[恰在 $i=m-1$ 时非零](TheoremIndex.md#ihocbf-018)。这一步未比较原系统与增广系统的系数，见 [P1-03](Chapter3Remediation.md#p1-03)。

沿 $\ell_j$ 扰动只使物理输入增加 $c d_j$。固定辅助控制，不同标量产生[不同的实际末级值](TheoremIndex.md#ihocbf-019)。要在允许域内实现这种变化，[还须有非零的允许步长](TheoremIndex.md#ihocbf-020)。即便如此，也要另查扰动后的主行是否非负。没有要求 $R$ 满射到全部输入空间，也没有假定指定方向彼此线性无关。

<a id="dropped-direct-channel"></a>

### 反例四十七 · 通用重构可以丢失指定直达方向

[模型与逐通道阶数](../Examples/DirectChannels.lean#L40)取 $\dot q=p+s$、$\dot p=u_1+u_2$、$b=q$，原输入 $(u_1,u_2,s)\in\mathbb R^2\times[0,1]$。三个标准基方向的阶数依次为 $(2,2,1)$。令 $s=z$、$\dot z=\nu$，取单位增益，$\psi_1=p+z+q$，辅助允许区间为 $[-z,1-z]$。

| 直达决策与重构 | 末级输入行 | Lean 验证的结论 |
| --- | --- | --- |
| $R(n_1,n_2)=(n_1,0,0)$ | $(1,0,1)$ | [通用证书存在](../Tests/Counterexamples/DirectChannels.lean#L55)，[整行非零](../Tests/Counterexamples/DirectChannels.lean#L35)，却[无法提升第二个方向](../Tests/Counterexamples/DirectChannels.lean#L23)。 |
| $R(n_1,n_2)=(n_1,n_2,0)$ | $(1,1,1)$ | 同一原系统和决策空间的[标准嵌入](../Examples/DirectChannels.lean#L194)满足加强版，两个方向在[允许域内均可调整](../Tests/DirectChannels.lean#L59)，调用 `exists_domain_variation`。 |
| 同一标准嵌入，直达域缩为 $\mathbb R\times\{0\}$ | $(1,1,1)$ | [固定证书与两列都保留](../Tests/DirectChannels.lean#L98)，第二个方向没有允许的非零步长。 |

第一行对应审查报告第 16 页。实际主行值为 $R_2=n_1+\nu+2(p+z)+q$，与 $n_2$ [无关](../Tests/Counterexamples/DirectChannels.lean#L27)。取 $\nu=-z$、$n_1=-2p-z-q$，任意 $n_2$ 都[满足联合约束且 $R_2=0$](../Tests/Counterexamples/DirectChannels.lean#L67)。两个物理方向在该模型中对 $\dot p$ 作用相同。丢列只说明指定物理方向无法重构，不能据此断言状态不安全。

**存在量词的反向推论。** 由第二行可见，一组失败的见证不能排除另一组成功的见证。进一步固定直达决策空间为 $\mathbb R$，取 $Rn=(n,0,0)$ 仍有通用证书。若任一线性重构同时满足 $Rr_1=e_1$、$Rr_2=e_2$，则 $r_2e_1=R(r_2r_1)=r_1e_2$。比较第一坐标得到 $r_2=0$，与 $Rr_2=e_2$ 矛盾。[严格性证明](../Tests/DirectChannels.lean#L18)排除了该空间上的全部加强版见证。因此[加强版蕴含通用版](TheoremIndex.md#ihocbf-021)，反向一般不成立。

<a id="direct-coefficient"></a>

### 式 (3.16)、(3.19) · 为什么二阶直达系数可能改变

记原输入为 $Rn+Js$，其中 $s$ 为一个实数辅助状态。令 $g_s(x)=g(x)J(1)$，选定直达方向 $n$ 后记 $g_n(x)=g(x)Rn$。定义 $H(x)=L_{g_s}b(x)$，提升输出为 $\bar b(x,s)=b(x)$。固定方向 $n$ 时，下式的系数均表示该行作用于 $n$ 后的值。标量直达输入时取 $n=1$ 即得标量系数。

假设 $b$ 在全空间可微，$L_fb$ 和 $H$ 在考察点 $x$ 可微。增广漂移 $F$ 在原状态上的分量是 $f(x)+s g_s(x)$。沿直达输入方向 $(g_n(x),0)$ 求导，得到

$$
\begin{aligned}
L_F\bar b(x,s)&=L_fb(x)+sH(x),\\
A_{\rm aug}(n)&=L_{g_n}L_fb(x)+sL_{g_n}H(x),\\
A_{\rm aug}(n)-A_{\rm orig}(n)&=sL_{g_n}L_{g_s}b(x).
\end{aligned}
$$

[乘积法则](TheoremIndex.md#ihocbf-023)表明，保持辅助状态不变仍须对 $H$ 关于原状态的依赖求导。给定 $s$，两系数[相等当且仅当](TheoremIndex.md#ihocbf-024) $s=0$ 或该方向的混合导数为零。若要求在一个含非零值的辅助集合上处处相等，[混合导数必须为零且这也足够](TheoremIndex.md#ihocbf-025)。要比较整行，须量化所有直达方向。

**递推与余项。** 使用同一扩展的二阶主链，在其起始时刻以后的任一时刻（含起点），[递推行](TheoremIndex.md#ihocbf-026)等于上述增广行。固定时间、状态与 $\nu$，将实际末级值记为 $R_2(n)$。对照值取 $R_2(0)+A_{\rm orig}(n)$，只替换直达系数。由[末级值差公式](TheoremIndex.md#ihocbf-027)，两值之差恰为修正项。这里的零输入用于计算仿射截距，即便零不在允许域内也可计算。

- 若其余项总和可以依赖 $n$，就能把修正项并入其中。此时须合并全部含 $n$ 的贡献才能读出直达系数。
- 若要求存在与 $n$ 无关的实数 $r$ 使 $R_2(n)=r+A_{\rm orig}(n)$，则修正项须在所选的[非空决策域内恒定](TheoremIndex.md#ihocbf-028)，且此条件充分。域含零时，常数只能是零。在[整个决策空间](TheoremIndex.md#ihocbf-029)上，这要求每个方向的修正项都为零。
- [常系数正例](../Tests/DirectCoefficient.lean#L62)取 $\dot q=p+s$、$\dot p=n$、$\dot s=\nu$、$b=q$。此时 $H=1$，实际值与对照值对任一决策相等。[联合决策判据](../Tests/DirectCoefficient.lean#L67)也相同。短通道系数恒定只是充分条件。

<a id="case-48"></a>

### 反例四十八 · 同一决策得到相反的主行判定

[状态相关模型](../Examples/ShortChannel.lean#L40)取 $\dot q=p+h(p)s$、$\dot p=n$、$\dot s=\nu$、$b=q$，其中 $h(p)=1+p+p^2\ge 3/4$。原通道的[相对阶](../Examples/ShortChannel.lean#L91)为 $(2,1)$。用单位增益，$\psi_1=p+h(p)s+q$，从增广动力学得到[实际末级值](../Examples/ShortChannel.lean#L161)

$$
R_2(n,\nu)=[1+s(1+2p)]n+h(p)\nu+2[p+h(p)s]+q.
$$

取 $q=p=0$、$s=1/2$。此时 $b=0$，$\psi_1=1/2$，[主交集与物理界成立](../Tests/Counterexamples/DirectCoefficient.lean#L50)。取 $\nu=0$，它属于[辅助允许区间](../Examples/ShortChannel.lean#L74) $[-1/2,1/2]$，直达输入 $n$ 无界。

| 计算方式 | 对 $n$ 的系数 | $n=0$ | $n=-3/4$ | 判定 |
| --- | ---: | ---: | ---: | --- |
| 固定截距，采用原漂移系数 | $1$ | $1$ | $1/4$ | 通过 |
| 完整增广递推 | $3/2$ | $1$ | $-1/8$ | 拒绝 |

[相反判定](../Tests/Counterexamples/DirectCoefficient.lean#L75)针对同一个允许决策。即便只要求匹配 $n=0$ 和 $n=-3/4$ 两点，也[不存在统一的独立余项](../Tests/Counterexamples/DirectCoefficient.lean#L91)。在该状态，两种行只用 $\nu=0$ 就能取到任意实数，所以式 (3.19) 的两个[上确界均为正无穷](../Tests/Counterexamples/DirectCoefficient.lean#L110)。此例没有证明全局联合可行或发生安全失效。一般阶继续采用完整增广递推。

<a id="ihocbf-box"></a>

### 反例四十二 · 严格位于输入区间内部仍可能越界

对二阶辅助系统 $\ddot z=\nu$，取原输入区间 $[0,2]$，两侧均用单位增益。选取 $\nu=-2\dot z-z$，得到半轴解 $z=(1-2t)e^{-t}$。起点 $z(0)=1$ 严格在界内，$\dot z(0)=-3$，下界中间层为 $-2$，上界中间层为 $4$。两个末级值始终为 $0$ 和 $2$，但 $z(1)=-e^{-1}<0$。

[反例四十二](../Tests/Counterexamples/AuxiliaryBounds.lean#L251)同时验证两侧链、反馈的连续可微性、实际解和全程约束。它否定了“原输入严格在界内即可任意初始化其余辅助坐标”的一般读法。对每一阶链补齐初值是本库的充分条件。当各通道均为一阶时，[IHOCBF-002](TheoremIndex.md#ihocbf-002)直接给出辅助初始交集与物理盒相等。更高阶的情形还要检查中间层。

<a id="auxiliary-boundedness"></a>

### 式 (3.15)、(3.17)–(3.19) · 高阶初值与完整辅助状态的界

原书印刷第 25–27 页（PDF 第 42–44 页）把第 $j$ 个辅助块的第一坐标作为物理控制输入。记整个辅助状态为 $y(t)$，物理坐标为 $p_j(y(t))$。原书第 26 页在式 (3.18) 后讨论辅助状态有界性。引用时需要说明要界定哪些量。

| 要证明的结论 | 时间与坐标的量词 | Lean 接口 |
| --- | --- | --- |
| 物理盒保持 | $\forall t\ge a,\ \forall j,\ l_j\le p_j(y(t))\le h_j$ | [`HasChains.bounds`](TheoremIndex.md#ihocbf-004) |
| 各物理坐标有界 | $\forall j,\ \exists M_j,\ \forall t\ge a,\ \lvert p_j(y(t))\rvert\le M_j$ | [`CoordinatesBoundedFrom`](../ILeanSafeAutonomyCBF/HOCBF/AuxiliaryBoundedness.lean#L32) |
| 完整辅助状态有界 | $\exists M,\ \forall t\ge a,\ \lVert y(t)\rVert\le M$ | [`IsStateBoundedFrom`](../ILeanSafeAutonomyCBF/Dynamics/Boundedness.lean#L25) |

固定物理盒给出逐坐标界，可取 $M_j=\max(\lvert l_j\rvert,\lvert h_j\rvert)$。这里的上界允许依赖初值和所研究的轨迹。闭区间约束允许等号，若主张始终与边界保持正距离，还需要额外证明。上述命题都针对给定的半轴轨迹。[解存在性](#continuation)另行验证。

#### 高阶初值正例与反例 42 对照

保留反例 42 的 $z'=w$、$w'=\nu$、$\nu=-2w-z$、物理区间 $[0,2]$ 和两侧单位增益。下侧两个受约束层为 $z,z+w$，上侧为 $2-z,2-z-w$。因此[初始交集的精确条件](../Tests/AuxiliaryInitial.lean#L57)为

$$
0\le z_0\le2,\qquad -z_0\le w_0\le 2-z_0.
$$

这是加入双侧初始交集的充要条件。它作为安全性证明的初值假设使用，未声称所有安全轨迹都必须从该交集出发。对任意初值，令 $d=z_0+w_0$，[显式解](../Tests/AuxiliaryInitial.lean#L21)为

$$
z(t)=(z_0+dt)e^{-t},\qquad w(t)=(w_0-dt)e^{-t}.
$$

| 初值 | 下侧 $(\psi_0,\psi_1)$ | 上侧 $(\psi_0,\psi_1)$ | 末级值 | 结果 |
| --- | --- | --- | --- | --- |
| [反例 42](../Tests/Counterexamples/AuxiliaryBounds.lean#L251) $(1,-3)$ | $(1,-2)$ | $(1,4)$ | $(0,2)$ | $z(1)=-1/e<0$ |
| [补齐初值](../Tests/AuxiliaryInitial.lean#L104) $(1,0)$ | $(1,1)$ | $(1,1)$ | $(0,2)$ | 整段保持 $0\le z\le2$，且 $\lVert(z,w)\rVert_\infty\le2$ |

第二行只改初始速度。事实上，已有[双侧保持定理](TheoremIndex.md#ihocbf-003)对全部合格初值给出 $z,z+w\in[0,2]$。两者相减得 $-2\le w\le2$，于是得到[完整状态的显式界](../Tests/AuxiliaryInitial.lean#L79)。此处 Lean 的实数乘积空间使用最大范数。

#### 两种保证完整状态有界的充分条件

**条件一，能从受约束层的闭盒连续重构完整状态。** 第 $j$ 个通道的阶数为 $m_j$。在生成受约束层的步骤 $i+1<m_j$ 中，若上下两侧使用同一斜率的线性增益 $r\mapsto c_{j,i}r$，令

$$
D_{j,0}=h_j-l_j,\qquad D_{j,i+1}=c_{j,i}D_{j,i}.
$$

第零层上下余量的和等于 $D_{j,0}$。若第 $i$ 层之和等于常数 $D_{j,i}$，两侧导数相消，两个增益项之和为 $c_{j,i}D_{j,i}$。由[逐层恒等式](TheoremIndex.md#ihocbf-035)得到 $\psi^+_{j,i}=D_{j,i}-\psi^-_{j,i}$。因此[双侧交集](TheoremIndex.md#ihocbf-036)恰好要求下侧各受约束层组成的向量 $L(t,y)$ 落在

$$
K=\prod_j\prod_{0\le i<m_j}[0,D_{j,i}]
$$

内。这里不对生成末级控制行的最后一个增益增加配对要求。若存在同一个映射 $R$，在整个 $K$ 上连续，并对所有 $t\ge a$ 及交集内的 $y$ 满足 $R(L(t,y))=y$，则状态始终在紧集 $R(K)$ 中，从而[完整状态有界](TheoremIndex.md#ihocbf-039)。双积分器中 $L=(z,z+w)$，可取[线性重构](../Tests/AuxiliaryBoundedness.lean#L32) $R(r_0,r_1)=(r_0,r_1-r_0)$。该条件充分，未要求所有有界系统都具有这样的逆映射。

**条件二，独立构造有界次水平集。** 若某个 $V$ 满足 $V(y(a))\le c$，集合 $\{y:V(y)\le c\}$ 在完整状态空间中有界，且 $V\circ y$ 沿半轴可微，在 $V(y(t))>c$ 时导数非正，则对 $c-V(y(t))$ 作标量比较即可得到[次水平集保持](TheoremIndex.md#dyn-021)和[状态有界](TheoremIndex.md#dyn-022)。该判据允许次水平集内的函数值上升。

例如，反例 42 的闭环有 $V=z^2+w^2$、$\dot V=-4w^2\le0$。所以从任意初值出发的已有半轴解均有界，但其中一条仍会越过物理下界，见[能量证明及越界对照](../Tests/StateBoundedness.lean#L45)。这也说明完整状态范数有界不保证给定物理盒保持。

<a id="unbounded-51"></a>

### 反例五十一 · 高阶初值与两侧约束全程合格，内部状态仍无界

按[初审报告](第3章_HOCBF理论库只读审查报告_763f844.pdf)第 19 页取[二阶辅助系统](../Tests/Counterexamples/AuxiliaryUnbounded.lean#L32)

$$
\dot z=-e^{-w},\qquad \dot w=1+\nu,\qquad
(z(0),w(0))=(2,0),\qquad \nu=0.
$$

物理坐标是 $z$，上下限为 $0,3$。为核查紧输入集下的结论，取辅助输入 $\nu\in[-1,1]$。零反馈连续可微，闭环[前向完备](../Tests/Counterexamples/AuxiliaryUnbounded.lean#L277)。在 $t\ge0$ 上，[显式解](../Tests/Counterexamples/AuxiliaryUnbounded.lean#L269)为 $z(t)=1+e^{-t},\ w(t)=t$。

取两侧单位增益，记 $r=e^{-w}$。两侧的输入系数为 $r$ 和 $-r$，在每个有限状态均非零。[两条链](../Tests/Counterexamples/AuxiliaryUnbounded.lean#L184)均为二阶。下表中的末级行为实际递推值，本例的自治输出还满足[印刷行与递推行相等](../Tests/Counterexamples/AuxiliaryUnbounded.lean#L148)。

| 约束 | 初值 $(\psi_0,\psi_1)$ | 第一层 | 末级行 | 沿显式解的末级值 |
| --- | --- | --- | --- | ---: |
| 下侧 $z$ | $(2,1)$ | $z-r$ | $z-r+r\nu$ | 1 |
| 上侧 $3-z$ | $(1,2)$ | $3-z+r$ | $3-z+r-r\nu$ | 2 |

两侧全部初值严格为正。同一个零反馈在[交集内每个状态](../Tests/Counterexamples/AuxiliaryUnbounded.lean#L204)均可用。沿给定解，两侧物理余量均落在 $[1,2]$，下侧的第一层和末级值均恒为 1，上侧的第一层和末级值均恒为 2。因 $w(t)=t\to+\infty$，完整辅助状态没有统一范数界。[反例 51](../Tests/AuxiliaryBoundedness.lean#L121)排除了仅由物理盒、双侧完整初值和末级控制约束推断整个辅助状态有界的读法。

**为什么逐点可逆仍然不够。** 本例下侧两层为 $L_0=z,\ L_1=z-e^{-w}$，所以在每个有限状态都可[逐点恢复](../Tests/AuxiliaryBoundedness.lean#L66) $w=-\log(L_0-L_1)$。沿解有 $(L_0,L_1)\to(1,1)$，恢复公式在极限处无法连续延伸。Lean 已证明[不存在满足条件一的连续重构](../Tests/AuxiliaryBoundedness.lean#L84)。

**这个模型中的充要条件。** 对始终处于双侧交集内的轨迹，Lean 证明了[精确判据](../Tests/AuxiliaryBoundedness.lean#L91)

$$
\sup_{t\ge a}\lVert(z(t),w(t))\rVert_\infty<\infty
\quad\Longleftrightarrow\quad
\exists\delta>0,\ \forall t\ge a,\quad e^{-w(t)}\ge\delta.
$$

若范数界为 $M$，可取 $\delta=e^{-M}$。反向由 $z-e^{-w}\ge0$ 及 $z\le3$ 得 $1-w\le e^{-w}\le3$，再由统一正下界得 $-2\le w\le-\log\delta$。反例中 $e^{-t}$ 在每个有限时刻为正，却[没有统一正下界](../Tests/AuxiliaryBoundedness.lean#L114)。这个充要条件使用了本例特定的指数关系，不推广为一般辅助系统的判据。

**定理 3.3 的引用范围。** 定义 3.5 与式 (3.19) 的主约束不替代辅助初值或内部有界性证明。[IHOCBF-040](TheoremIndex.md#ihocbf-040) 在联合初值和实际联合选择下给出物理坐标界。加入配对线性增益及闭盒连续重构后，[IHOCBF-041](TheoremIndex.md#ihocbf-041) 保证同一条增广解的辅助部分有界，见[一阶辅助通道验证](../Tests/AuxiliaryBoundedness.lean#L142)。两者均未推断原系统状态范数有界。反例 51 检验式 (3.18) 后的有界性表述，不否定定理 3.3 的条件式联合保持结论。

<a id="ihocbf-lift"></a>

### 定理 3.3 · 从增广不变性到原系统安全

[主交集版](TheoremIndex.md#ihocbf-010)对每条从主交集出发的已存在半轴解，要求同一个实际决策沿解始终满足完整不等式和决策域。对负数 $s$，增益满足 $\alpha_i(s)\le0$，以便逐层比较。这是足够的延拓条件，不声称唯一或必要。证明没有对控制器求导，原书的连续可微控制器在满足这些条件时也适用。

1. 主链调用定理 3.2 的递推版本，保持 $\psi_0,\ldots,\psi_{\bar m-1}$ 全部非负。
2. 辅助链用式 (3.18) 及各自初值保持式 (3.17)。要求双侧增益同样满足比较条件。得到[联合交集不变](TheoremIndex.md#ihocbf-012)。
3. **分解与单解投影。** [DYN-008](TheoremIndex.md#dyn-008) 说明 $y=(x,z)$ 是增广解，当且仅当 $x,z$ 满足同一反馈下的两条分量方程。单独提取辅助方程可用 [DYN-010](TheoremIndex.md#dyn-010)。给定固定证书和主辅增益的比较条件，若增广解满足联合初值且实际决策沿解全程合格，则 [IHOCBF-013](TheoremIndex.md#ihocbf-013) 保证 $x$ 在重构控制下满足原方程，且对所有 $t\ge a$ 有 $b(x(t))\ge0$ 和 $Rn(t)+Jz(t)\in U$。
4. **逐解提升。** 在增广系统 $W$ 的固定证书和主辅增益比较条件下，独立指定原反馈 $u$。[IHOCBF-014](TheoremIndex.md#ihocbf-014) 要求从 $C_1$ 出发的**每条**原闭环解 $x$ 都有满足联合初值的增广闭环解 $y$。对每个 $t\ge a$，须有 $y(t)=(x(t),z(t))$、$Rn(t)+Jz(t)=u(t,x(t))$，且实际决策 $(n(t),\nu(t))=k(t,y(t))$ 属于[联合允许集](../ILeanSafeAutonomyCBF/HOCBF/Integral.lean#L60) `W.inputs b α m (t, y t)`。由此得到原安全集前向不变，且原控制沿所有此类解合法。仅有一条解的投影无法得到这个量词。

**可实现正例。** [混合阶次系统](../Examples/IntegralBarrier.lean)取 $\dot q=p+z,\ \dot p=n$，$0\le z\le1$，$b=q$。输入 $(n,z)$ 的阶次为 $(2,1)$，增广 $\dot z=\nu$。反馈 $n=-2p-z-q,\ \nu=-z$ 处处满足 $n+\nu+2(p+z)+q=0$ 和 $-z\le\nu\le1-z$。[完整定义和投影测试](../Tests/IntegralBarrier.lean#L57)给出实际轨迹 $(q,p,z)=(e^{-t},-2e^{-t},e^{-t})$。

<a id="case-43"></a>

**反例四十三。** 同一系统取 $q(0)=0,p(0)=-2$。对全部允许的 $z(0)$，$\psi_1(0)=q(0)+p(0)+z(0)<0$。取 $z(t)=0$，原反馈为 $(-2p-q,0)$。原解 $q(t)=-2te^{-t}$ 立即为负。尽管增广联合区域前向不变且反馈处处满足末级约束，这个原初值无法提升到该区域。[形式化反例](../Tests/Counterexamples/IntegralProjection.lean#L59)否定了将投影结论无条件扩大到整个 $C_1$ 的读法。它不违反保留高阶初值的沿解结论。

**独轮车的适用范围。** [例 3.4 的安全证明](../Examples/UnicycleSafety.lean#L95)只在非圆心处求导。若轨迹可能到达圆心，连续性给出首次到达 $\rho=r/2$ 的时刻。在截至该时刻的闭区间上可应用逐层比较，得到 $\rho\ge r$，矛盾。因而 $r>0$、完整主初值、力界初值和整条解上的实际联合选择足以保证[原轨迹安全及力界](../Examples/UnicycleSafety.lean#L134)。无需假设距离在圆心可微，也没有为该模型声称全空间的固定证书。

**注 3.4。** [式 (3.21)](../ILeanSafeAutonomyCBF/Dynamics/Augmentation.lean#L127)把非仿射输入作为新状态。[原方程与辅助方程的等价分解](TheoremIndex.md#dyn-012)需局部 Lipschitz 的原向量场，另以[非线性输入算例](../Tests/Augmentation.lean#L92)验证投影。这个接口本身不产生可行控制或障碍证书。

<a id="integral-witnesses"></a>

### P2-09　紧域取值、全体安全初值解的提升与保持投影

[三项复用测试](Chapter3Coverage.md#integral-witnesses)分别检验当前状态存在最大决策、指定原反馈的解能否提升、以及保持期间各分量满足的方程。下列模型由项目构造。前两项使用同一个有界输入系统，第三项沿用 P2-04 的混合阶次执行。另有从主库总入口独立构造的[下游标量模型](LibraryUsage.md#integral-demo)。

#### 1. 由紧域上的最大点提取全部输入条件

[库内模型](../Examples/CompactIntegral.lean#L29)取原状态 $(q,p)$，输入 $(n,z)\in[-1,1]\times[0,1]$。积分扩展后用 $\nu$ 控制 $z$。对于 $b=q$ 和两级恒等增益，

$$
\dot q=p^2+z-q,\qquad \dot p=n,\qquad \dot z=\nu,
\qquad \psi_1=p^2+z,\qquad R_2=2pn+\nu+p^2+z.
$$

由[一阶递推](../Examples/CompactIntegral.lean#L63)和[末级值](../Examples/CompactIntegral.lean#L92)可见，$p=0$ 时直达项的系数为零，但[整个增广输入行](../Examples/CompactIntegral.lean#L84) $(2p,1)$ 仍非零。证明使用指定扩展的固定证书 `IsIHOCBFWith`，没有由此断言每个方向在全空间都保持同一相对阶。

主交集要求 $q\ge0$ 且 $p^2+z\ge0$。辅助约束为 $z+\nu\ge0$ 和 $1-z-\nu\ge0$，因此当前[联合决策域](../Examples/CompactIntegral.lean#L132)为

$$
D(z)=[-1,1]\times[-z,1-z].
$$

它是两个紧区间的乘积。取 $(n,\nu)=(0,-z)$ 可使 $R_2=p^2\ge0$，所以[证书](../Examples/CompactIntegral.lean#L152)覆盖整个主交集。用 [IHOCBF-008](TheoremIndex.md#ihocbf-008) 取得[最大点及其全部约束](../Examples/CompactIntegral.lean#L163)时，始终使用同一对决策。

- 在 $(q,p,z)=(0,1,1/2)$，$R_2=2n+\nu+3/2$。比较两个坐标的上端点，得到[唯一最大点](../Tests/CompactIntegral.lean#L30) $(1,1/2)$，其[主行值为 4](../Tests/CompactIntegral.lean#L45)。这只最大化当前障碍行，不涉及代价最优性或连续反馈选择。
- 在 [$(0,1,-1)$](../Tests/CompactIntegral.lean#L57)，主交集条件仍成立，域内存在合格最大点，但 $z=-1$ 不满足辅助初值。当前可选决策和联合初值合格是两个独立问题。

#### 2. 对每一条原解构造兼容提升

任取 $c\in[0,1]$，固定原控制 $(n,z)=(0,c)$。对任意从 $q(a)\ge0$ 出发的已有原解 $x(t)$，取[增广解](../Examples/CompactIntegral.lean#L183) $y(t)=(x(t),c)$ 和增广决策 $(0,0)$。具体核对以下三项。

1. $\dot z=0$，原分量保持原方程。[重构输入](../Examples/CompactIntegral.lean#L178)始终等于 $(0,c)$。
2. [初值](../Examples/CompactIntegral.lean#L194)满足 $q(a)\ge0$、$p(a)^2+c\ge0$ 及 $0\le c\le1$。
3. [沿解输入条件](../Examples/CompactIntegral.lean#L209)化为 $-c\le0\le1-c$ 与 $p(t)^2+c\ge0$。验证这些条件无需预先假设后续 $q(t)\ge0$。

由 [IHOCBF-014](TheoremIndex.md#ihocbf-014) 得[整个原安全集前向不变且原输入全程合法](../Examples/CompactIntegral.lean#L217)。为排除没有原解时全称命题自动成立的情况，另对任意初值验证[显式半轴解](../Tests/CompactIntegral.lean#L82)

$$
p(t)=p_0,\qquad q(t)=p_0^2+c+(q_0-p_0^2-c)e^{a-t}.
$$

将两项结论合并，得到[每个安全初值都存在全局安全解](../Tests/CompactIntegral.lean#L94)。[反例 43](#case-43)使用另一套动力学，$q+p+z$ 在指定初态对所有允许的 $z$ 都为负，故同样的提升方法在那里失效。

#### 3. 保持段内变化的输入与切换点的导数

[HSD-008](TheoremIndex.md#hsd-008) 直接作用于[已有混合阶次执行](../Tests/HeldSafety.lean#L42)，其动力学为 $\dot q=p+z,\ \dot p=n,\ \dot z=\nu$。对每个实际半开段[分别投影](../Tests/HeldEquations.lean#L28)，取得原系统方程和辅助方程。下表用同一条拼接轨迹计算各量。

| 时段 | 保持决策 $(n,\nu)$ | 物理输入 $(n,z)$ | $(\dot q,\dot p,\dot z)$ |
| --- | --- | --- | --- |
| [首段](../Tests/HeldEquations.lean#L47) $[0,1)$ | $(-1/2,1/2)$ | $(-1/2,t/2)$ | $(0,-1/2,1/2)$ |
| [下一段](../Tests/HeldEquations.lean#L54) $[1,2)$ | $(0,0)$ | $(0,1/2)$ | $(0,0,0)$ |

$t=1$ 的状态由两段共享，保持决策已切换。辅助状态 $z$ 的[左、右导数](../Tests/HeldEquations.lean#L61)分别为 $1/2$ 和 $0$，故在该点[没有双侧导数](../Tests/HeldEquations.lean#L75)。同一状态在相邻两段的单侧导数可以不同。物理输入是否满足界限另由[执行投影测试](../Tests/HeldProjection.lean#L39)验证。

<a id="hocbf-qp"></a>

## 第 3.5 节 · 高阶控制的逐点优化、采样执行与机器人

原书印刷第 28–29 页，PDF 第 45–46 页。原书给出有限时域目标、约束、仿真参数及图 3.2–3.3。下述 QP 构造、证明和反例属于项目补充。书中没有完整指定 CLF、各项罚权、增广初始力或终端时间。这里验证可明确陈述的数学命题，不倒推图中的控制器。

### 机器人初值与相对阶退化

| 数据来源 | 机器人算例采用的值 |
| --- | --- |
| 印刷第 28 页 / PDF 第 45 页 | [原书参数](../Examples/Robot.lean#L22)为 $M=1650$ kg、半径 $r=5$ m、初始位置 $(5,15)$ m、目标 $(65,15)$ m，初始速度、方向角和角速度均为零。期望速度为 $5$ m/s，步长为 $0.1$ 秒。 |
| 图 3.2 估读 | [障碍圆心](../Examples/Robot.lean#L33)取 $(40,15)$ m。[初始状态](../Examples/Robot.lean#L51)在圆心坐标系中的位置为 $(-35,0)$ m。 |
| 项目另选 | [初始力](../Examples/Robot.lean#L37)取 $s_0=0$。单位增益和松弛罚权的具体选择仅适用于相应测试。 |

第 28 页末把轨迹指向图 3.3a–b。按第 29 页（PDF 第 46 页）的图题，图 3.2 才是平面轨迹。图 3.3(a) 是角加速度 $w=u_1$（rad/s²）。图 3.3(b) 的轴标写作 $u_2(t)$，单位是 m/s²，按子图题 $u_2/M$ 读作线加速度 $s/M$，界为 $\pm3$ m/s²。驱动力 $s=u_2$ 的界为 $\pm3M=\pm4950$ N。增广决策中的 $\nu=\dot s$ 单位为 N/s。图示时间范围不能确定优化问题的终端时间。

原文约束 2 要求 $\phi_{\min}\ge0$，与数值设定 $\phi_{\min}=-0.6981$ 冲突。[数值检验](../Examples/Robot.lean#L49)采用双向角速度界 $|\phi|\le0.6981$。其余界为 $0\le v\le5$、$|w|\le0.3491$ 和 $|s|\le3M$。若坚持非负下界，应另建模型并重新核查转向。

令相对圆心的坐标为 $(X,Y)$，$\rho=\sqrt{X^2+Y^2}>0$，$\theta$ 为方向角。记

$$
N=(X\cos\theta+Y\sin\theta)/\rho,\qquad K=(Y\cos\theta-X\sin\theta)/\rho.
$$

沿用[第 3.4 节全导数](#ihocbf-derivative)。原二阶输入行为 $(0,N/M)$，增广三阶输入行为 $(vK,N/M)$。逐通道断言 $(3,2)$ 至少要在所论区域检查 $vK\ne0$ 及 $N\ne0$，并满足下层消失及可微性。增广整行非零只要求其中一项非零，不能用它证明两个通道分别有效。

| 核验状态 | 已证明的结论 |
| --- | --- |
| [书中静止起点](../Examples/Robot.lean#L68)，$N=-1$，$v=0$ | 转向通道退化，任何含此点的区域都不满足上述固定通道阶数。单点上原整行为二阶，增广整行为三阶。单位线性增益下增广初始三层均为 $30$，两种末级约束分别为 $30-s/M\ge0$ 与 $30-\nu/M\ge0$。 |
| [边界静止点](../Tests/Robot.lean#L39)，相对坐标 $(0,5)$，$\theta=v=\phi=s=0$ | $N=vK=0$，两套 QP 均可行，原二阶及增广三阶整行同时消失。不能将初始点的相对阶推广到整个安全集。 |
| [边界切向运动](../Examples/RobotQP.lean#L136)，$(X,Y,v,\theta,\phi)=(0,5,1,0,0)$，$s=-M,\nu=M$ | 普通障碍行值为 $1/5$，增广行值为 $w$。两者都允许 $w=0.1$，只有普通行允许 $w=-0.1$。两种决策的第二分量具有不同物理意义。 |

**如何处理退化。** 固定相对阶结论须限制区域，或沿给定解逐层验证导数关系和比较条件。若末级约束写成 $c+a(u)\ge0$ 且 $a=0$，则它只要求 $c\ge0$，无法据此选择控制。非负也不保证以后仍然可行。圆心处的距离不可微，仍用[已证明的局部论证](../Examples/UnicycleSafety.lean#L134)。

### 两个 QP 的条件与修正

[普通问题](TheoremIndex.md#hqp-005)将主行、额外硬行和软行交给同一个决策。实际控制 $u$ 必须属于允许域，满足所有安全行，且软行残差不超过松弛量 $d$。[积分型问题](TheoremIndex.md#hqp-008)还把每个辅助通道的上下界各加入一行。松弛量可自由取实数，代价为 $e(u)+\lambda d^2$，$\lambda\ge0$。因而问题可行当且仅当存在共同的硬约束见证。原输入重构还要核验当前辅助状态属于允许盒。

本例采用单位线性增益及单位松弛罚权。两种模型各有 [10 条仿射不等式](../Examples/RobotAttainment.lean)，包括一条软行。除避障与软行，两者均要求 $|w|\le0.3491$ 和 $|w+\phi|\le0.6981$。其余条件为

| 模型 | 驱动力条件 | 速度条件 |
| --- | --- | --- |
| [普通](../Examples/RobotQP.lean#L72) | $-3M\le s\le3M$ | $0\le v+s/M\le5$ |
| [增广](../Examples/RobotQP.lean#L85) | $-3M\le s+\nu\le3M$ | $0\le v+2s/M+\nu/M\le5$ |

这些条件约束导数。要在[整段执行中保持物理界](../Examples/RobotLimits.lean)，需给出解、合法的初始 $v,\phi$ 以及沿段可行的决策。增广时还要检查初始力和初始 $v+s/M$ 的界。避障需另验主链初值和沿解比较条件。

**优化结论的适用范围。** [有限 QP 判据 HQP-013](TheoremIndex.md#hqp-013) 要求输入空间为有限维实向量空间，固定输入域可由有限条仿射不等式描述，附加硬行有限，且输入代价至多二次。凸域给出可行集凸性。硬输入集非空紧、输入代价连续时，可以先对每个输入取 $d=\max(0,\text{残差})$，再在紧集上[取得最小值](TheoremIndex.md#hqp-017)。若固定域上输入代价严格凸且罚权为正，则[完整决策唯一](TheoremIndex.md#hqp-021)。这些结论不保证反馈正则性或未来的可行性。

**转向为什么可能为零。** 在当前角速度合法、软行与 $w$ 无关、固定第二分量时非零转向严格增费的条件下，把 $w$ 改为零仍可行且能降低代价，故[普通最优决策必取零转向](../Examples/RobotSteering.lean#L51)。增广问题还可加上 $vK=0$ 得到同样结论。去掉软行条件，给定 $w+d\ge0.2$ 并最小化决策两分量与松弛量的平方和，两套 QP 在书中起点都有[唯一最优决策](../Tests/RobotTurn.lean#L52) $(0.1,0,0.1)$。这条人为指定的软行只检验逻辑推断。普通障碍行不含 $w$，本身无法推出图中全程零转向或无法到达。

<a id="robot-symmetry"></a>

### 在哪些条件下，机器人会一直保持直行？

[审查报告](第3章_HOCBF理论库只读审查报告_763f844.pdf)第 22 页将图 3.2–3.3 的解释分为三个问题。最优决策是否转向取决于 QP。采样点的结论能否延续到下一次更新取决于动力学和拼接。沿直线能否到达目标还取决于连续时间内的避障条件。

#### 1. 从一个采样点到整个保持段

令 $X=x-40$、$Y=y-15$ 为相对障碍圆心的坐标，$\theta$ 为航向角、$\phi$ 为角速度、$w=\dot\phi$。采用前述机器人模型和单位线性增益。[对称状态](../Examples/RobotSymmetry.lean#L24)满足

$$
Y=\theta=\phi=0.
$$

速度 $v$ 可以非零。对每个采样点，要求状态避开圆心，并用[逐次取优条件](../Examples/RobotSampled.lean#L29)核对以下三点。软行及代价允许随采样点变化。

- 软行的线性部分在 $(1,0)$ 上取零，即它与 $w$ 无关。
- 固定第二分量 $r$ 后，若 $w\ne0$，则 $e(0,r)<e(w,r)$。普通模型取 $r=s$，增广模型取 $r=\nu$。
- 实际施加的决策与某个松弛量组成该采样状态上的最优解。允许多个最优解，但仅知道某个最优解存在还不够。

普通避障行不含 $w$。对增广行，对称状态给出 $K=(Y\cos\theta-X\sin\theta)/\rho=0$，所以 $vK=0$。角速度已经为零，令 $w=0$ 满足转向硬约束，且不影响其余约束或原松弛量。由严格降费可知，[普通](../Examples/RobotSymmetry.lean#L31)与[增广](../Examples/RobotSymmetry.lean#L37)的任一最优决策都取 $w=0$。

在第 $n$ 个闭段 $[t_n,t_{n+1}]$ 上，先由 $\dot\phi=w_n=0$ 得 $\phi=0$，再由 $\dot\theta=\phi$ 得 $\theta=0$，最后由 $\dot Y=v\sin\theta$ 得 $Y=0$。Lean 分别验证了[保持驱动力的普通段](../Examples/RobotSymmetry.lean#L78)和[保持推力变化率的增广段](../Examples/RobotSymmetry.lean#L86)。后者使用实际变化的推力。推导不要求速度为零，也不要求旧决策在段内持续最优。

#### 2. 跨段归纳与时间覆盖

在已有的零阶保持执行上，上一段的右端状态就是下一段的初态。由[段间归纳](../Examples/RobotSampled.lean#L65)，每段起点都可以重新使用本段取优条件，得到 $w_n=0$ 并保持对称。两条定理分别见[普通模型](../Examples/RobotSampled.lean#L106)和[增广模型](../Examples/RobotSampled.lean#L115)。它们没有预设段内避障安全。

在目标时间集 $I$ 上，另由[时钟覆盖](../Examples/RobotSampled.lean#L50)确认每个读数都来自有效段。切换时刻的控制属于新段。此处逐点取优假设覆盖全部编号段，$I$ 只限定结论的读数范围。时刻严格递增未必覆盖整个半轴，周期 $0.1$ 秒的[测试时钟](../Tests/RobotSampled.lean#L26)满足半轴覆盖。

#### 3. 从连续避障到目标不可达

再要求每个执行段上[障碍净距非负](../Examples/RobotSampled.lean#L43)。这个条件独立于采样点可行性，只涉及障碍距离，速度和输入限制仍需另外核查。沿对称直线 $y=15$，安全条件化为

$$
|X(t)|\ge5,\qquad x(t)\in(-\infty,35]\cup[45,\infty).
$$

机器人从 $(5,15)$ 出发。若在某个执行时刻到达右侧分支，包含该时刻的[连续有限前缀](../Examples/RobotSampled.lean#L81)上必有一点满足 $X=0$，与避障条件矛盾。故[介值性论证](../Examples/RobotReachability.lean#L28)排除了右侧分支。对每个覆盖时刻都有

$$
x(t)\le35,\qquad \|p(t)-(65,15)\|_2\ge30,\qquad p(t)\ne(65,15).
$$

[普通结论](../Examples/RobotSampled.lean#L125)与[增广结论](../Examples/RobotSampled.lean#L135)均固定原书五维物理初态，后者允许任意满足前提的初始推力。[边界状态](../Examples/RobotReachability.lean#L68) $(35,15)$ 使距离界取等号，仅用于说明几何界精确。没有证明从给定初态必能达到这一边界，或速度最终为零。

#### 4. 只改变软行的对照

在静止起点，增广初始推力取零。两种模型分别固定自己的硬约束和代价 $w^2+r^2+\delta^2$。

| 软约束 | 唯一最优 $(w,r,\delta)$ | 已验证的执行 |
| --- | --- | --- |
| [中性软行](../Tests/RobotTurn.lean#L33) $0\le\delta$ | $(0,0,0)$ | 两种模型都存在覆盖[整个非负半轴的静止解](../Tests/RobotSampled.lean#L58)。 |
| [转向请求](../Tests/RobotTurn.lean#L52) $w+\delta\ge0.2$ | $(0.1,0,0.1)$ | 首段 $\phi=t/10$、$\theta=t^2/20$，位置仍为 $(5,15)$。两套[实际动力学](../Tests/RobotTurn.lean#L76)、[物理界](../Tests/RobotTurn.lean#L94)和[沿段重验的最优性](../Tests/RobotTurn.lean#L106)均通过。 |

转向请求使软行的转向系数变成 $-1$。每个 $0<t\le0.1$ 都有 $\phi,\theta>0$，因此[对称性被打破](../Tests/RobotSampled.lean#L83)。这条原地旋转轨迹没有绕过障碍物。另用[反例 55 的运动段](../Tests/RobotSampled.lean#L70)验证了速度为正、保持对称和速度下界障碍行失效可以同时成立。上述对照没有指定原书仿真所用的实际软行，不能据此认定所有普通控制器都会停车，或所有增广控制器都能绕行。

<a id="covered-projection"></a>

### 正阶输出、活动段与执行投影

[审查报告](第3章_HOCBF理论库只读审查报告_763f844.pdf)第 13、24 页提出两个独立问题。一个涉及由高阶交集能读出什么，另一个涉及拼接函数何时代表实际执行。下面的采样时钟与投影结果是本项目对第 3 章的补充，原书中仿真采用的固定步长只用于说明采样背景。

**交集中的输出条件。** 记式 (3.3)–(3.4) 中前 $m$ 层的交集为

$$
\mathcal C_m(t)=\{x:\forall i\in\mathbb N,\ i<m\ \Rightarrow\ \psi_i(t,x)\ge0\}.
$$

这里 $\mathcal C_m$ 表示整个交集，与原书单独的第 $m$ 个集合 $C_m$ 区分。只要 $0<m$，就能取 $i=0$ 得到 $b(t,x)=\psi_0(t,x)\ge0$。[逐点结论](TheoremIndex.md#hocbf-041)可用于[任意时间集上的成员证明](TheoremIndex.md#hocbf-042)。给定交集从 $a$ 起不变、半轴解和全部初始条件，[半轴推论](TheoremIndex.md#hocbf-043)将输出结论用于同一条解。正阶已经包含在相对阶证书中，单独使用以自然数为参数的递推函数时需显式核对。

<a id="zero-order-52"></a>

#### 反例五十二 · 零阶形式行通过，输出仍为负

在 [Lean 的基础定义](../ILeanSafeAutonomyCBF/HOCBF/Basic.lean#L34)中，$m=0$ 时没有 $i<m$ 要检查，故[交集为全空间](TheoremIndex.md#hocbf-040)。自然数下标的 $0-1$ 截断成 $0$，将零阶代入末级表达式得到形式行 $R_0=b+L_gb\,u$。该数值在 Lean 中有定义。它没有正阶证书所保证的沿解导数解释。

采用报告第 13 页的 $\dot x=-1+u$，$u\equiv1$，$x(t)\equiv-1$。取单位增益、周期 1，输入集为实数全空间。

| 输出 | 沿解的零阶形式行 | 初始输出 | $t=2$ 的输出 |
| --- | --- | ---: | ---: |
| [原例](../Tests/Counterexamples/ZeroOrder.lean#L62) $b=x$ | $-1+1=0$ | $-1$ | $-1$ |
| [严格安全初值的加强版](../Tests/Counterexamples/ZeroOrder.lean#L79) $b=x+(t-2)^2$ | $(t-2)^2$ | $3$ | $-1$ |

原例在覆盖整个非负半轴的时钟上取 $L_n=0$，可[直接调用采样裕度定理](../Tests/Counterexamples/ZeroOrder.lean#L50)得到交集保持。加强版保留同一系统、解和输入，只改变输出函数，形式行在每个时刻仍非负。对照之下，改用一阶交集后，[加强版无法始终在交集内](../Tests/Counterexamples/ZeroOrder.lean#L89)。同一系统对 $b=x$ 和任意非负初值则有[一阶输出安全](../Tests/Counterexamples/ZeroOrder.lean#L102)。这些结果界定零阶参数的含义，保留定理 3.2 的正阶结论。

<a id="accumulation-53"></a>

#### 反例五十三 · 采样时刻严格递增但有有限累积点

设 $t_n=1-2^{-n}$，从 $t_0=0$ 开始。每个时刻都小于 1，且 $t_{n+1}-t_n=2^{-n-1}>0$。由[收敛性](../Tests/Counterexamples/AccumulatingSchedule.lean#L36)，每个 $0\le t<1$ 都有某个更晚的采样时刻。结合有限前缀覆盖和端点规则可得

$$
\bigcup_{n\ge0}[t_n,t_{n+1}]=\bigcup_{n\ge0}[t_n,t_{n+1})=[0,1).
$$

所以[覆盖 $I$ 的充要条件](../Tests/Counterexamples/AccumulatingSchedule.lean#L56)为 $I\subseteq[0,1)$。在 $t=1$ 没有活动段，[索引回退到 0](../Tests/Counterexamples/AccumulatingSchedule.lean#L73)。为了检验这次读数，令 $\dot x=u$，可用输入只有 $0$，在每个真实闭段上令 $x_n(t)=1$。只在第 0 段的定义域外、$t\ge1$ 处把函数值改成常数 $c$，每个 $c$ 都给出[合法保持执行](../Tests/Counterexamples/AccumulatingSchedule.lean#L93)。

取 $c=1$ 与 $c=-1$。两族在每个闭段上相同，在 $[0,1)$ 上拼接值也相同。到 $t=1$ 时[两个读数却异号](../Tests/Counterexamples/AccumulatingSchedule.lean#L113)。采样时钟只覆盖 $t<1$ 的非负时刻。如果另取连续延拓，极限为 $1$。反例排除的是由时钟和拼接约定直接认证这个端点的推断。对照例已证明[任意固定正周期覆盖非负半轴](../Tests/Counterexamples/AccumulatingSchedule.lean#L131)。

**一般性结论。** 对任意严格递增的无限采样序列和任意目标时间集 $I$，下列三件事等价。

1. 每个目标时刻都属于某个闭段，即 `τ.Covers I`。
2. 每个目标时刻都属于[唯一的左闭右开活动段](TheoremIndex.md#sd-026)。若一个时刻是某个闭段的右端，取下一段，严格递增保证唯一性。
3. 对任意两族实值分段函数，只要它们在各自对应的闭段上相等，就在 $I$ 上有[相同的拼接读数](TheoremIndex.md#sd-028)。充分性来自[活动段归属](TheoremIndex.md#sd-025)和[段内一致性](TheoremIndex.md#sd-027)。反向证明只需在某个未覆盖时刻把全零函数改为 1。

第三项量化所有标量函数对。反例 53 还验证了这种差异可以出现在满足保持方程和端点衔接的分段解上。

#### 切换时刻的状态、输入与方程

[周期 1 的混合通道执行](../Tests/HeldProjection.lean#L25)在首段保持决策 $(n,\nu)=(-1/2,1/2)$，积分状态 $z(t)=t/2$。原输入 $(n,z(t))$ 在 $t=0$ 和 $t=1/2$ 分别为 $(-1/2,0)$ 和 $(-1/2,1/4)$。到 $t=1$，旧段末状态与新段初状态相同，决策换为 $(0,0)$，[实际原输入](../Tests/HeldProjection.lean#L45)为 $(0,1/2)$。

[HSD-012](TheoremIndex.md#hsd-012) 对覆盖时刻给出活动段及该段两条投影方程，[HSD-013](TheoremIndex.md#hsd-013) 证明切换时用新决策与衔接状态重构输入。这里在 $[1,2)$ 上[核对两条方程](../Tests/HeldProjection.lean#L56)，无需假定跨段导数相等。[HSD-011](TheoremIndex.md#hsd-011) 保留逐点的代数结论。[HSD-014](TheoremIndex.md#hsd-014) 再要求时间覆盖，从正阶和联合交集保持得到[活动段、输出安全与原输入合法性](../Tests/HeldProjection.lean#L39)。结论只针对给定执行，参阅[调用示例](LibraryUsage.md#covered-projection)。

<a id="held-hocbf"></a>

### 反例四十四 · 所有采样点最优仍会越界

[分段轨迹与 QP](../Tests/Counterexamples/HeldHOCBF.lean)取 $\dot q=v,\dot v=u$，$-1\le u\le1$，$b=q$，两级增益均为 $80r$。于是

$$
\psi_1=v+80q,\qquad \psi_2=u+160v+6400q.
$$

每隔 $1/10$ 秒在 $\psi_2\ge0$ 下最小化 $u^2+d^2$，中性软行只要求 $d\ge0$。初值 $(7/6400,-1/20)$ 满足 $\psi_1=3/80$，末级约束迫使 $u=1$。首段解为

$$
q(t)=7/6400-t/20+t^2/2,\qquad v(t)=t-1/20.
$$

在 $t=1/40$，保持中的 $\psi_2=-2$。到 $t=1/20$，$q=-1/6400$ 已经越界。首段结束时位置又回到 $7/6400$，速度为 $1/20$。后续恒取 $u=0$，位置线性增加。Lean 验证了[无限分段解、每个采样点的两层初值与最优决策及中点越界](../Tests/Counterexamples/HeldHOCBF.lean#L126)。这个反例检验从采样点安全推断整段安全的局限。其原初态下，即使一直使用最大允许加速度也会越界，见[反例 54 的制动界](#held-comparison-54)。

**可验证的充分条件。** 设 $r(t)$ 是沿实际保持解计算的某条行值，控制在 $[a,d]$ 内按同一个旧决策求值。若有 $L\ge0$ 使

$$
r(a)\ge L(d-a),\qquad r(t)\ge r(a)-L(t-a)\quad (a\le t\le d),
$$

则 $r(t)\ge r(a)-L(t-a)\ge L(d-t)\ge0$。可用[沿解的时间 Lipschitz 界](TheoremIndex.md#hsd-001)证明下降界。该估计必须独立验证，不能预设本段一直安全。

<a id="margin-results"></a>

**采样裕度的两种用法（P3-01）。** 同一段的估计可以用于两个不同目标。给定第 $n$ 段的闭区间成员关系，已知的每条裕度本身就足以由 [HSD-002](TheoremIndex.md#hsd-002) 推出该行非负。这一步无需时间覆盖、初值或比较规则。若要断言输入合法，还需从保持执行中取得基本输入约束。普通情形要求保持输入属于系统输入域，增广情形还须对同一决策验证直达输入、辅助控制以及所有通道的上、下界行。详见[逐行提取](../Tests/HeldSafety.lean#L138)及[联合输入的组装](../Tests/HeldSafety.lean#L153)。

| 定理 | 在逐行估计之外使用的条件 | 对目标时间集 $I$ 的直接结论 |
| --- | --- | --- |
| [HSD-007](TheoremIndex.md#hsd-007) | 各段解合法衔接、时钟覆盖、主链完整初值与逐段比较 | [拼接状态属于主链交集](../Tests/HeldSafety.lean#L172) |
| [HSD-010](TheoremIndex.md#hsd-010) | 增广执行与覆盖、联合初值、主链逐段比较、辅助链证书及其符号条件 | [拼接增广状态属于联合交集](../Tests/HeldSafety.lean#L179) |

**切换点。** 闭段证明按各自的保持决策检查同一端点。实际信号在半开段上取值，切换时采用新决策，辅助状态连续。[库内两段测试](../Tests/HeldSafety.lean#L159)和[标量下游测试](../integration/Downstream/IntegralDemo/Margins.lean#L90)均在 $t=1$ 得到旧段上界行等于零、新段上界行等于 $1/2$。行值依赖决策，仅知道拼接状态属于交集并未给出两行的数值。原输入的合法性需另用[投影条件](LibraryUsage.md#covered-projection)。

<a id="held-comparison-54"></a>

### 反例五十四 · 同一最优反馈连续执行安全，采样保持越界

[完整 Lean 命题](../Tests/Counterexamples/HeldComparison.lean#L96)验证[第 3 章初审报告](第3章_HOCBF理论库只读审查报告_763f844.pdf)第 23 页的候选对照。反例 44 保持原有编号和初态。反例 54 将其初值的两个分量同时减半，在这个**新的共同初态**上比较两种更新方式。系统、输入域、递推、QP 和采样时钟都复用[反例 44 的定义](../Tests/Counterexamples/HeldHOCBF.lean#L32)。

#### 为什么要换初态

由 $\dot q=v,\ \dot v=u$ 和 $u\le1$，对已有的合法闭段经典解依次比较 $v_0+t-v(t)$ 与 $q_0+v_0t+t^2/2-q(t)$，可得[制动界](../Tests/Counterexamples/HeldBraking.lean#L34)

$$
v(t)\le v_0+t,\qquad q(t)\le q_0+v_0t+\tfrac12t^2.
$$

代入原初态 $(7/6400,-1/20)$ 和 $t=1/20$，上界为 $-1/6400$。[原轨迹取到等号](../Tests/Counterexamples/HeldBraking.lean#L70)，任何其他合法反馈也无法在同一初态上给出[全程安全的半轴经典解](../Tests/Counterexamples/HeldBraking.lean#L76)。仅凭原例无法分离初始制动距离不足和采样保持的影响。

#### 固定同一初态和同一优化问题

取 $b=q$，两级增益均为 $r\mapsto80r$，按[同一初值](../Tests/Counterexamples/HeldComparison.lean#L57)开始，

$$
(q_0,v_0)=\left(\tfrac7{12800},-\tfrac1{40}\right),\qquad
\psi_1(0)=v_0+80q_0=\tfrac3{160}>0.
$$

在每次求解时最小化 $u^2+d^2$，满足 $-1\le u\le1$、$d\ge0$ 和 $R_2=u+160v+6400q\ge0$。记 $a=-160v-6400q$。硬输入集为 $[\max(-1,a),1]$，故[可行当且仅当](../Tests/Counterexamples/HeldComparison.lean#L34) $a\le1$。由[标量区间最优性判据](TheoremIndex.md#opt-015)得到

$$
(u,d)\text{ 最优}\quad\Longleftrightarrow\quad
a\le1\quad\text{且}\quad (u,d)=(k(q,v),0),\qquad
k(q,v)=\max(0,\min(1,a)).
$$

正罚权保证松弛量也唯一。[该等价式](../Tests/Counterexamples/HeldComparison.lean#L40)对每个状态都成立。若 $a>1$，截断公式虽给出 $k=1$，原 QP 仍无解。两种执行在起点都选 $(u,d)=(1/2,0)$。

#### 连续更新

连续代入 $k$ 得到[显式解](../Tests/Counterexamples/HeldComparisonFlow.lean#L21)

$$
\begin{aligned}
q_c(t)&=(7/12800+3t/160)e^{-80t},\\
v_c(t)&=(-1/40-3t/2)e^{-80t},\\
u_c(t)&=(1/2+120t)e^{-80t}.
\end{aligned}
$$

输入在 $t=1/120$ 处取得[唯一最大值](../Tests/Counterexamples/HeldComparisonFlow.lean#L53) $\frac32 e^{-2/3}<1$。证明用 $e^s\ge1+s$ 和非零 $s$ 时的严格不等式，取 $s=80t-2/3$，无需采样估计。对所有 $t\ge0$ 均有 $u_c(t)>0$，所以两端截断都未触发。该轨迹满足[共同控制律下的解方程](../Tests/Counterexamples/HeldComparisonLaw.lean#L42)。闭环向量场具有统一状态 Lipschitz 界，因而[同初态的半轴解唯一](../Tests/Counterexamples/HeldComparisonLaw.lean#L56)。

沿这条解，$q_c(t)>0$，$\psi_1(t)=(3/160)e^{-80t}>0$，$R_2(t)=0$。已验证[两层严格安全](../Tests/Counterexamples/HeldComparisonFlow.lean#L87)及[每一时刻的最优决策](../Tests/Counterexamples/HeldComparison.lean#L51)。位置趋于零，逐时严格为正不提供统一正余量。

#### 每隔 0.1 秒更新，段内保持命令

[合法保持执行](../Tests/Counterexamples/HeldComparisonSampled.lean#L34)使用 $t_n=n/10$，按[同一控制律](../Tests/Counterexamples/HeldComparison.lean#L75)在各采样点求值。首段 $u_0=1/2$，其后 $u_n=0$。两个端点共享状态，切换时采用新命令。每个采样点的[两层余量严格为正](../Tests/Counterexamples/HeldComparisonSampled.lean#L53)，且[完整决策唯一最优](../Tests/Counterexamples/HeldComparison.lean#L78)。

首段位置和速度为

$$
q_s(t)=\tfrac7{12800}-\tfrac{t}{40}+\tfrac{t^2}{4}
=\tfrac14(t-\tfrac1{20})^2-\tfrac1{12800},\qquad
v_s(t)=\tfrac{t}{2}-\tfrac1{40}.
$$

| 时刻 | 沿采样执行的精确结果 | 含义 |
| --- | --- | --- |
| $0$ | $q=7/12800$，$\psi_1=3/160$，$u=1/2$ | 双方初始决策相同。 |
| $1/80$ | $q=7/25600$，$\psi_1=1/320$，$a=5/4$ | [两层尚严格为正，QP 已不可行](../Tests/Counterexamples/HeldComparison.lean#L84)。 |
| $1/40$ | $R_2=-1$ | [沿保持命令核算](../Tests/Counterexamples/HeldComparisonSampled.lean#L95)，此时末级行已失效。 |
| $1/20$ | $q=-1/12800$ | [全半轴最低值](../Tests/Counterexamples/HeldComparisonSampled.lean#L88)，安全条件被违反。 |
| $1/10$ | $q=7/12800$，$v=1/40$ | 下一采样点已回到交集内，后续位置线性增加。 |

首段因式分解后两个零点都位于两次采样之间。结合后续各段的位置严格为正，得到[整个非负半轴上的精确判据](../Tests/Counterexamples/HeldComparisonSampled.lean#L126)

$$
q_s(t)<0\quad\Longleftrightarrow\quad
\frac{4-\sqrt{2}}{80}<t<\frac{4+\sqrt{2}}{80}
\qquad(t\ge0).
$$

两个端点均[恰好取零](../Tests/Counterexamples/HeldComparisonSampled.lean#L117)，因而越界区间为开区间。约从 $0.03232$ 秒至 $0.06768$ 秒，两个采样点都在区间外。

**结论边界。** 反例 54 排除了从同一初态的连续最优反馈安全和逐采样点最优推断保持执行全程安全。它没有给出任意采样周期的结论，也未满足逐段行值非负或[独立采样裕度](TheoremIndex.md#hsd-007)的前提。另取 $(q,v)=(2/6400,-1/40)$，该点在高阶交集内，但[末级行最大值为 $-1$](../Tests/Counterexamples/HeldBraking.lean#L96)。由此可知固定增益在完整交集上[没有有界输入 HOCBF 证书](../Tests/Counterexamples/HeldBraking.lean#L120)。定理 3.2 在其适用假设下的保持结论不受影响。

<a id="robot-objective"></a>

### 反例四十五 · 逐点代价与终端目标

时间原点平移为零。[原书目标](../Examples/RobotCost.lean#L28)使用真实的驱动力、欧氏终端距离和正权重 $p$，

$$
J=\int_0^T(w^2+s^2)\,dt+p\sqrt{(x(T)-65)^2+(y(T)-15)^2}.
$$

**固定状态下的差异。** 保持 $(w,\nu)$ 达 $h>0$，从当前力 $s$ 起步，则物理力为 $s+t\nu$。[积分恒等式](../Examples/RobotCost.lean#L65)给出

$$
E_h=\int_0^h\bigl(w^2+(s+t\nu)^2\bigr)\,dt
=h(w^2+s^2)+h^2s\nu+\tfrac{h^3}{3}\nu^2 .
$$

[试验一](../Tests/Counterexamples/RobotObjective.lean#L62)把增广初始力单独改成 $1$ N，保留五维书中初态，$h=1/10$。使用同一套增广硬约束和中性软行。速度下界给出 $\nu\ge-2$，$[-2,0]$ 上的 $(w,\nu,d)=(0,\nu,0)$ 均可行。

| 输入代价 | 原因 | 最优选择 |
| --- | --- | --- |
| $w^2+s^2$ | 固定 $s$ 后代价不含 $\nu$ | 至少整个 $[-2,0]$ 都能取优 |
| $w^2+\nu^2$ | 改为惩罚力变化率 | $\nu=0$ |
| $E_h$ | 无约束极小点 $-15$ 在下界之外，代价在可行区间上递增 | $\nu=-2$ |

$h>0$ 时，$E_h$ 对两维决策[严格凸](../Examples/RobotAttainment.lean#L101)。保留原运行代价时可使用此式，若有意惩罚力变化率应另行注明权重和量纲。两者均未自动计入终端罚项。将试验一的最优决策代回实际保持段，得到[反例 55](#robot-effort-55)。

**终端目标会改变决策评价。** [试验二](../Tests/Counterexamples/RobotObjective.lean#L191)恢复初始力为零，取 $T=0.1$。令位置误差平方为 $V$。静止时 $\dot V=0$，软行 $\dot V+V\le d$ 对任一增广决策都要求 $d\ge3600$。Lean 验证了[残差与输入无关](../Tests/Counterexamples/RobotObjective.lean#L158)。未假设这个候选函数满足完整 CLF 定义。以 $E_T+d^2$ 为代价时，原地等待、$d=3600$ 处处逐点最优。

另取增广输入 $(0,M)$。沿对应[解析解](../Examples/RobotHold.lean)，$s=Mt$，$v=t^2/2$，$x=5+t^3/6$，$y=15$。两条轨迹均符合原动力学、全部物理界、初值、避障及代价可积性。运动轨迹最小障碍余量为 $30-1/6000$ 米，终点较等待前进 $1/6000$ 米。原书目标之差为

$$
J_{\rm move}-J_{\rm wait}=\tfrac{T^3}{6}(2M^2-p).
$$

因此运动严格优于等待[当且仅当 $p>2M^2$](../Tests/Counterexamples/RobotObjective.lean#L125)。该阈值仅适用于这对具体轨迹。这证明了即使逐段精确计费并加入位置软约束，也不能直接认定解出了原有限时域问题。原书未指定实际采用该软行或权重。

<a id="robot-effort-55"></a>

### 反例五十五 · 积分代价精确，保持的最优决策仍会失去可行性

**要检验的推断。** 在采样时刻满足全部硬约束、并使保持段真实输入能量最小的决策，能否在整个保持段内持续满足这些硬约束？[Lean 汇总命题](../Tests/Counterexamples/RobotEffort.lean#L90)给出反例。它沿用[反例 45 的试验一](../Tests/Counterexamples/RobotObjective.lean#L26)，保留原书机器人五维初态，另选初始推力 $s_0=1$ N，取 $M=1650$、$h=1/10$、单位增益、中性软行和单位松弛罚权。试验二的零初始推力及终端距离罚项均未参与。

**先在起点取优。** 令 $w$ 为角加速度，$\nu=\dot s$ 为恒定推力变化率，$\delta$ 为松弛量。精确代价为

$$
E_h(w,\nu)+\delta^2=h(w^2+1)+h^2\nu+\frac{h^3}{3}\nu^2+\delta^2.
$$

无约束驻点 $\nu=-15$ 违反初始速度下界行 $\nu\ge-2$。由[反例 45 的最优性](../Tests/Counterexamples/RobotObjective.lean#L51)与严格凸性，初始 QP 的[唯一最优解](../Tests/Counterexamples/RobotEffort.lean#L25)为 $(w,\nu,\delta)=(0,-2,0)$。沿实际轨迹积分得到的[运行能量](../Tests/Counterexamples/RobotEffort.lean#L32)为 $61/750$。

**再沿同一决策检查全段。** 对直行常值决策 $(0,\nu)$，相对起点的位移记为 $d$。由[增广解](../Tests/Counterexamples/RobotEffortFlow.lean#L45)及[物理投影](../Tests/Counterexamples/RobotEffortFlow.lean#L54)可得

$$
s(t)=1+t\nu,\qquad v(t)=\frac{t+\nu t^2/2}{M},\qquad
d(t)=\frac{t^2/2+\nu t^3/6}{M}.
$$

以下各项均沿 $\nu=-2$ 对应的同一条轨迹计算，区间含首尾两点。物理界直接从解析解推出，因而无须预设整段 QP 可行。

| 检查对象 | 在 $0\le t\le1/10$ 上的结论 |
| --- | --- |
| [实际速度与一阶速度条件](../Tests/Counterexamples/RobotEffortRows.lean#L57) | $v=(t-t^2)/M$ 在起点为零，在[每个正时刻严格为正](../Tests/Counterexamples/RobotEffort.lean#L37)。$v$ 与 $v+s/M$ 均在 $[0,5]$ 内。 |
| [推力、角加速度、角速度](../Tests/Counterexamples/RobotEffortRows.lean#L90) | $s=1-2t$ 在物理界内，辅助行 $-4950\le s+\nu\le4950$ 成立，角加速度与角速度均为零，转向相关行通过。 |
| [避障链](../Tests/Counterexamples/RobotEffortRows.lean#L75) | 净距 $30-d\ge29$，前三层均满足条件。[修正后的末级值](../Tests/Counterexamples/RobotEffortRows.lean#L68)为 $30-d-3v-(3s+\nu)/M$，也非负。 |
| [速度末级上下界](../Tests/Counterexamples/RobotEffortInterval.lean#L57) | 两行要求 $0\le R(t)\le5$，其中 $R=v+2s/M+\nu/M=(-3t-t^2)/M$。上界通过，[下界仅在起点成立](../Tests/Counterexamples/RobotEffort.lean#L44)。 |
| [软行与替代决策](../Tests/Counterexamples/RobotEffort.lean#L59) | 在 $0<t\le1/10$，任意松弛量都无法修复原决策。仍在这条轨迹的[同一时刻、同一状态](../Tests/Counterexamples/RobotEffort.lean#L71)，改用 $(0,0,0)$ 就可行。 |

因此，原决策失效、当前 QP 无解、实际速度越界是三个不同命题。这里仅第一个发生。另有一条[从起点就保持零变化率](../Tests/Counterexamples/RobotEffort.lean#L80)的对照轨迹，整段通过硬约束，运行能量高于原决策。

#### 哪些直行常值决策能通过整个保持段？

固定上述起点、方向、增益和周期，令 $\nu$ 遍历所有实数。起点全部硬约束给出[区间 $[-2,4949]$](../Tests/Counterexamples/RobotEffortFeasibility.lean#L45)。对这个区间内的每个候选值，沿它自身的轨迹用[独立估计](../Tests/Counterexamples/RobotEffortRows.lean#L29)验证其余各行，再用[原 QP 的硬输入集](../Tests/Counterexamples/RobotEffortFeasibility.lean#L22)归结到两条不等式。

1. **速度下界行。** $MR(t)=2+t+\nu(1+2t+t^2/2)$。在 $t=1/10$ 检查得 $\nu\ge-420/241$。取等号时右端分解为 $(1-10t)(62+21t)/241$，全段非负。由于 $\nu$ 的系数为正，这也是[这条行在全段成立的充分条件](../Tests/Counterexamples/RobotEffortInterval.lean#L30)。
2. **推力辅助上界行。** $s(t)+\nu=1+(1+t)\nu\le4950$ 在整个区间成立[当且仅当 $\nu\le49490/11$](../Tests/Counterexamples/RobotEffortInterval.lean#L46)。例如 [$\nu=4949$](../Tests/Counterexamples/RobotEffortFeasibility.lean#L87) 在初始时刻可行且始终满足速度下界行，段末却有 $s+\nu=5444.9>4950$。这说明单独的速度阈值不足以保证全部硬约束。

合并得到[全部硬约束的充要条件](../Tests/Counterexamples/RobotEffortFeasibility.lean#L72)

$$
\forall t\in[0,1/10],\ (0,\nu)\in U_{\mathrm{hard}}(t,y_\nu(t))
\quad\Longleftrightarrow\quad
-\frac{420}{241}\le\nu\le\frac{49490}{11}.
$$

对中性软行，[零松弛即可行](../Tests/Counterexamples/RobotEffortFeasibility.lean#L64)。将同一段能量限制到这个区间，[唯一最小点](../Tests/Counterexamples/RobotEffortFeasibility.lean#L96)为 $\nu=-420/241$，两个端点都包含在内。这个最优性只针对指定首段、直行和常值变化率，不涵盖任意转向、时变决策、多段控制或原书含终端罚项的有限时域目标。

<a id="auxiliary-qp"></a>

### 反例四十六 · 漏掉辅助上界

[混合阶次模型](../Tests/Counterexamples/HOCBFQP.lean#L23)在原点有 $z=0\in[0,1]$。决策 $(n,\nu)=(0,2)$ 给出非负主行，但辅助行要求 $0\le\nu\le1$。无论增大多少松弛量，该决策都不满足完整 iHOCBF-QP。反例排除这个特定决策，未断言整个问题不可行。

### ACC 首段回归与证明范围

[ACC 回归](../Examples/ACCHeldQP.lean)复用第 3.3 节数据。跟踪行系数和松弛罚权均另取 $1$，目标为 $u^2+d^2$。初值要求 $16-8u\le d$，线性增益 $1$ 和二次增益 $1/50$ 的安全行均允许 $u=128/65$。配方证明[两套问题的唯一最优决策](../Examples/ACCHeldQP.lean#L129)都是 $(128/65,16/65)$，最优值 $256/65$。首段保持该加速度，间距余量在 $[89,90]$ 米内，[整段满足两层条件](../Examples/ACCHeldQP.lean#L136)。对任意后续段可使用[二次增益的裕度判据](../Examples/ACCHeldQP.lean#L149)，仍须逐段提供行值下降界和足够的初始裕度。

<a id="penalty"></a>

## 第 4.1 节 · 罚权、输入约束和初值交集

[原书逐项对照](Chapter4Coverage.md#penalty) · [定理 4.1](TheoremIndex.md#pen-012) · [推论 4.1](TheoremIndex.md#pen-013) · [调用示例](LibraryUsage.md#penalty)

原书用 $p_i\ge0$。全零时负控制项与漂移项的比较足以证明单行可行，但任一用到的零权都会破坏[第 3 章的增益条件](TheoremIndex.md#pen-003)。下面只检验一个加强问题。固定候选输出与原始 K 类增益，单凭相对阶和原书的输入及漂移条件，能否选同一组严格正权，使**该组权重对应的全部高阶初值**都存在合法输入？

两个反例都取 $X=\mathbb R^2$，$\dot q=v,\ \dot v=u$，$b=q$，$\alpha_1=\alpha_2=\mathrm{id}$。[相对阶为二](../Tests/Counterexamples/Penalty.lean#L35)，$L_f^2b=0$，$L_gL_fb=1$。在非空盒 $U=[l,h]$ 内，[全局界](../Tests/Counterexamples/Penalty.lean#L70)为 $U_{\min}=-h,\ U_{\max}=-l,\ F_{\min}=0$。给定任意 $p_1>0$，取 $q\ge0$ 及 $v=-p_1q$。于是 $\psi_0=q,\ \psi_1=0$，确属当组权重的交集。在[该边界上](../Tests/Counterexamples/Penalty.lean#L122)，

$$
\psi_2=u+p_1v+p_2\psi_1=u-p_1^2 q .
$$

[递推行与原书展开行一致](../Tests/Counterexamples/Penalty.lean#L116)。只要 $p_1^2q>h$，任何第二权重都无济于事。这里先任取权重，再构造反例状态。两个反例均未假设该输出在同一有界输入集下已经持有完整 HOCBF 证书，也不排除更换增益或缩小状态域后的可行性。

<a id="penalty-58"></a>

### 反例五十八 · 推论 4.1 的统一严格正权加强版

取 $U=[-1,0]$。零输入合法，漂移项恒为零，[推论的非负权版本成立](../Tests/Counterexamples/Penalty.lean#L96)。任取正权，选择 $q=1,\ v=-p_1$，则 $\psi_2\le-p_1^2<0$。见 [Lean 反例 58](../Tests/Counterexamples/Penalty.lean#L154)。

这里 $U_{\max}=1>0=F_{\min}$，不满足定理 4.1 的全局比较。另有独立的初值问题。若预先指定 $(q,v)=(1,-1)$，则[属于高阶交集当且仅当 $p_1\ge1$](../Tests/Counterexamples/Penalty.lean#L225)。减小第一权重可能使原始初值失去资格。

<a id="penalty-59"></a>

### 反例五十九 · 定理 4.1 的统一严格正权加强版

取 $U=[0,1]$，则 $U_{\max}=F_{\min}=0$。对任意 $p_1>0$，令 $q=2/p_1^2,\ v=-p_1q$，得 $\psi_2\le1-2=-1$。输入盒有正宽度且允许正加速度。见 [Lean 反例 59](../Tests/Counterexamples/Penalty.lean#L200)。

| 同一反例的变体 | 边界状态及作用 |
| --- | --- |
| [单点盒 $\{0\}$](../Tests/Counterexamples/Penalty.lean#L168) | $U_{\max}=F_{\min}=0$，$q=1$ 已足够。式 (2.19) 只要求分量非严格不等式。 |
| [严格比较 $U=[1,2]$](../Tests/Counterexamples/Penalty.lean#L214) | $U_{\max}=-1<F_{\min}=0$。取 $q=3/p_1^2$，仍有 $\psi_2\le-1$。无界状态域上，正间隔不能单独控制罚权项在所有状态的损失。 |

**精确修正。** 对 $R\ge0$，限制 $q\le R$，不限制速度。若 $l\le h$ 且两权非负，[Lean 的双向证明](../Tests/Counterexamples/Penalty.lean#L232)给出

$$
\text{整个加权初值交集逐点可行}\quad\Longleftrightarrow\quad p_1^2 R\le h .
$$

必要性取 $(R,-p_1R)$。充分性取 $u=h$ 并用 $\psi_2=h+(p_1+p_2)\psi_1-p_1^2q\ge0$。等号允许边界接触。推广到一般二阶系统时，[PEN-020](TheoremIndex.md#pen-020) 给出充分条件。更高阶可以使用[紧域连续性或统一损失界](Chapter4Coverage.md#positive)。这些条件只解决指定域上的单行输入选择。

**原书 ACC 初值。** [例 4.1–4.2 的初值检验](Chapter4Coverage.md#acc)显示，二次增益的第一权重至少为 $611/810000$ 才保留该初值。零权时末行可行与初值被排除同时发生。该代数测试不对整个运行区间作保证。

## 第 4.2 节引言与第 4.2.1 节 · 输入冲突和可行性保持

[原书逐项对照](Chapter4Coverage.md#first-order) · [第 2.5 节的 OCP 反例](#ocp)

| 要证明的结论 | 不能省略的检查 |
| --- | --- |
| 当前状态无冲突 | 定义 4.2 的[共同输入](../Tests/ConflictFree.lean#L19)可以随状态变化，但必须同时满足各行。引理 4.1 对单条仿射行保留可行性，放宽后找到的[具体输入可能越出原盒](../Tests/ConflictFree.lean#L38)。 |
| 下一步仍可行 | [定义 4.1](../ILeanSafeAutonomyCBF/Feasibility/Recursive.lean#L23)明确给出允许的后继关系。对于[有限时域](Chapter4Coverage.md#finite-horizon)，仅在下一输入段仍有正时长时检查该转移。合格状态须有后继，每个允许的后继都要可行。[多步迭代](../ILeanSafeAutonomyCBF/Feasibility/Recursive.lean#L41)还要保持状态域和辅助函数非负条件。 |
| 沿解保持原行可行 | 定理 4.2 的[连续时间版本](../ILeanSafeAutonomyCBF/Feasibility/Invariant.lean#L67)要求在闭区间内有留在指定域的解、初始可行、固定极值输入、$C^1$ 裕度、负半轴保号的增益延拓及全程成立的式 (4.13)。它保证各时刻存在合法的原安全行输入，实际控制是否属于该集合仍须检查。 |
| 存在全时域 OCP-CBF 轨迹 | [一组充分条件](../ILeanSafeAutonomyCBF/Synthesis/FeasibilityQP.lean#L123)为辅助函数持有 CBF 证书、初值合格、局部 Lipschitz 反馈在辅助安全集上始终满足两行和输入界、闭环前向完备。 |

**采样保持与时间边界。** [原两秒算例](../Tests/FeasibilityStep.lean#L155)在首段保持唯一最优输入 $-1$，$x(t)=1-t$。在 $t=2=T$ 评价 QP 已无解，原无时钟后继条件被否定，但时域内没有第二段。保留全部点态数据，将总时域延长到 4 秒，[同一后继失效](../Tests/FeasibilityHorizon.lean#L134)发生在必须重新求解的内部时刻 $0<2<4$。两例均只在采样点检验辅助行，旧输入在任何正时刻都违反该行。重新选输入的 QP 在首段上[可行当且仅当 $t\le1$](../Tests/FeasibilityHorizon.lean#L73)。

[`HasNextSolve`](../ILeanSafeAutonomyCBF/Feasibility/FiniteHorizon.lean#L25) 的下一时刻严格小于 $T$。无后继求解义务不保证终点可行、终端安全或采样间安全。原例与扩展共同说明同一采样机制，沿用原登记，不另增反例编号。详见[定义 4.1 的时间量词](Chapter4Coverage.md#finite-horizon)。

**连续反馈的对照。** [反例 61 的模型](../Tests/FeasibilityQP.lean#L170)中，原行与辅助行始终有共同输入，但实际执行的辅助行控制器仍可能违反原行。

<a id="units-60"></a>

### 反例六十 · 例 4.3 的力与加速度

式 (4.6) 写成 $u/M\le R$。在 $M>0,\ v>0$ 时，[可用力的区间](../Examples/ACCResistance.lean#L203)是 $[-c_dMg,\min(c_aMg,MR)]$，[非空当且仅当](../Examples/ACCResistance.lean#L213) $R\ge-c_dg$。式后文字把 $R$ 与力下界 $-c_dMg$ 直接比较，可能产生两种误判。

取[测试参数](../Tests/ACCResistance.lean#L20) $c_a=c_d=1/10,\ g=10,\ v_p=0,\ l_0=v=p_2=1,\ f_0=f_1=f_2=M/6$。令间距 $z=1+1/p_1$，下列状态均满足 $b>0,\ \psi_1=0$。

| $(M,p_1)$ | $R$ | 力下界 | 输入盒与安全行的交集 |
| --- | --- | --- | --- |
| [$(1/2,5/4)$](../Tests/Counterexamples/ACCUnits.lean#L24) | $-3/4$ | $-1/2$ | 文字判为冲突，实际可用 $u=-1/2$。 |
| [$(2,2)$](../Tests/Counterexamples/ACCUnits.lean#L35) | $-3/2$ | $-2$ | 文字比较未检出冲突，实际为空。 |
| [$(2,3/2)$](../Tests/ACCResistance.lean#L61) | $-1$ | $-2$ | 恰到正确阈值，递推行与展开行都仅允许 $u=-2$。 |

这里只检查给定状态。含符号函数的阻力在静止时为零，右极限为 $f_0>0$，[原漂移不满足全域局部 Lipschitz 条件](../Examples/ACCResistance.lean#L79)。正速度模型的光滑延拓不能直接当作停车动力学。

<a id="degree-61"></a>

### 反例六十一 · 原屏障、可行性裕度与候选函数的相对阶

令 $\dot x=ax-u,\ U=[-1,1],\ b=x,\ \alpha=\mathrm{id}$。当 $a\ge-1$ 时，原输出有[同一输入盒下的 CBF 证书](../Tests/Counterexamples/BarrierDegree.lean#L47)且相对阶为一。取使原安全行最大的 $u=-1$，得 $b_F=(a+1)x+1$。

* [取 $a=-1$](../Tests/Counterexamples/BarrierDegree.lean#L68)，$b_F\equiv1$ 处处严格为正，$L_gb_F=0$。原输出的一阶相对阶不能直接用于式 (4.12) 的新函数。
* [取 $a=0,\ \alpha_f=\mathrm{id}$](../Tests/Counterexamples/BarrierDegree.lean#L87)，$b_F=x+1$ 有一阶相对阶，式 (4.14) 的差值却恒为 $1$。它既无显式输入依赖，也无一阶相对阶，故须单独核对定义 4.3。
* 仍取 $a=0,\ \alpha_f=\mathrm{id}$，改用 $\alpha(s)=2s$，则差值为 $1-u$，[确实依赖输入](../Tests/Counterexamples/BarrierDegree.lean#L149)。若把定义 4.3 后的单位斜率展开套用于此例，[在 $x=u=1$ 会算出 $2$，实际为 $0$](../Tests/Counterexamples/BarrierDegree.lean#L140)。线性增益的斜率也要进入链式法则。

对相同的 $a=0$ 模型取 $\alpha=\mathrm{id},\ \alpha_f(s)=s/2$，得到一阶候选 $\varphi=(1-x)/2$。[线性系统的方向检验](../Tests/FeasibilityQP.lean#L210)给出 $L_g\varphi=1/2$，而 $L_g b=-1$。因此，针对给定增益，即使系统和原输出均为线性，仍须检查定理 4.3 中比例系数的符号。

<a id="candidate-62"></a>

### 反例六十二 · 定理 4.3 中只要求所选控制属于候选输入集

在 $X=\{(x,y)\mid y\ge0\}$ 上取 $\dot x=2y-3-u,\ \dot y=1,\ U=[-1,1],\ b=x$，增益为 $\alpha=\alpha_u=\mathrm{id},\ \alpha_f(s)=2s$。此时 $b_F=x+2y-2$，一阶候选 $\varphi=x+4y-2$ 满足 $L_f\varphi=2y+1\ge0,\ L_g\varphi=L_gb=-1$。[初值](../Tests/Counterexamples/Candidate.lean#L214) $(2,0)$ 上 $b_F=\varphi=0$，$u=-1$ 同时满足原安全行、可行性行与候选行。

[Lean 反例 62](../Tests/Counterexamples/Candidate.lean#L233) 取局部 Lipschitz 控制 $u(t)=-1+\min(3t,3/4)$。沿实际闭环解，所有 $t\ge0$ 都有 $u(t)\in U\cap U_s,\ b>0,\ \varphi\ge0$。但在 $0\le t\le1/4$，$y=t,\ x=2-2t-t^2/2$，故 $b_F=-t^2/2$。在 $t=1/4$ 裕度已降至 $-1/32$，此时 $K\cap U=\varnothing$。

这排除了“任取满足候选行和输入界的控制就能保持原行可行”的读法。同一初值使用[恒定控制 $u=-1$](../Tests/Counterexamples/Candidate.lean#L257)可全程满足三行。一般情形可要求[沿解同时执行两行](../ILeanSafeAutonomyCBF/Feasibility/Candidate.lean#L89)，或在相应初值、正则性和解存在条件下使用[固定极值输入](../ILeanSafeAutonomyCBF/Feasibility/Candidate.lean#L126)。

**与已有反例的关系。** [反例六](../Tests/Counterexamples/OCP.lean#L94)在初始时刻就排除了全部 OCP-CBF 候选。[反例七](../Tests/Counterexamples/FiniteEscape.lean#L176)保留 CBF 证书，通过有限时间逃逸排除覆盖指定区间的解。反例六十二从联合可行的初值出发，解全程存在，失败发生在特定控制所到达的后续状态。它未假设 $b$ 在同一输入盒下已有全域 CBF 证书，也未证明整个 OCP-CBF 不可行或某个 QP 求解器必会选中这条控制。

**重启检验。** 从[原初值](../Tests/Candidate.lean#L142)可构造式 (4.17) 的可行轨迹。若将初值改为[上述轨迹在四分之一时刻到达的状态](../Tests/Candidate.lean#L156) $(47/32,1/4)$，保持时域长度为 1 及其他全部数据不变，原 OCP 可行，候选值为 $15/32$，但初始 QP 与式 (2.20) 均不可行。此处排除的是从新初值出发的全部候选轨迹。

<a id="symmetric-63"></a>

### 反例六十三 · 对称输入盒上精确裕度在变号点不可微

令 $\dot x=xu_1-u_2,\ U=[-1,1]^2,\ b=x+1,\ \alpha=\mathrm{id}$。$L_gb=(x,-1)$ 始终非零，第一分量却能变号。[精确最大裕度](../Tests/Counterexamples/SymmetricBox.lean#L99)为 $x+2+|x|$。[在 $x=0$](../Tests/Counterexamples/SymmetricBox.lean#L110)，$b=1$、裕度为 $2$，左右导数分别为 $0$ 和 $2$。即使原输出有 CBF 证书且相对阶为一，也不能直接对该裕度使用经典 Lie 导数。

[合法控制 $(0,-1)$](../Tests/Counterexamples/SymmetricBox.lean#L83) 产生 $x(t)=t-1$，全程满足原行并在 $t=1$ 穿过变号点。安全集上[不存在统一最大化输入](../Tests/Counterexamples/SymmetricBox.lean#L132)。固定该合法控制可取[光滑下界](../Tests/Counterexamples/SymmetricBox.lean#L146) $x+2$，与精确裕度相差 $|x|$。式 (4.18)–(4.21) 的对称化可用于逐点比较，原盒含零时取[内接对称盒](../ILeanSafeAutonomyCBF/Constraints/SymmetricBox.lean#L45)也可能缩小可行集，仍须单独验证可微性。

**跨越折点的修正。** [P2-02](Chapter4Coverage.md#lower-bound) 用上述线性下界证明所有非负时刻均可行。在 $[0,2]$ 上还可用更紧的 $x+2+x^2$，合法见证 $(x,-1)$ 随状态变化，[不存在满足该下界的固定见证](../Tests/LowerBoundCrossing.lean#L82)。实际控制仍为 $(0,-1)$，比较行在变号点两侧及该点均严格为正。

## 第 4.2.2 节 · 高相对阶可行性保证的一般理论

[原书逐项对照](Chapter4Coverage.md#high-order) · 印刷第 44–46 页，PDF 第 60–62 页，式 (4.22)–(4.27) 及注 4.1。

记 $H_m(x,u)$ 为原 HOCBF 末行的左端，约束写成 $H_m(x,u)\ge0$。有统一极值输入 $\bar u\in U$ 时，令 $B=b_{hF}=H_m(\cdot,\bar u)$。[逐点判据](../ILeanSafeAutonomyCBF/Feasibility/HighOrder.lean#L80)给出 $B(x)\ge0$ 与原末行存在合法输入的等价关系。使用这条判据时，须区分下面三个问题。

| 问题 | 需要核查的条件 |
| --- | --- |
| 定理 4.4 能否保持原行可行？ | [沿解版本](../ILeanSafeAutonomyCBF/Feasibility/HighOrderControl.lean#L31)要求初始原行可行、统一极值输入、闭区间解留域、$B$ 连续可微、辅助增益在负半轴非正，且实际控制整段满足式 (4.25)。结论仅给出各时刻存在合法输入。 |
| 定理 4.5 能否为同一时刻的三行选出共同输入？ | [共同输入定理](../ILeanSafeAutonomyCBF/Feasibility/HighOrderControl.lean#L75)同时使用 $B(x)\ge0$ 和 $\varphi(x)\ge0$，还要求候选残差恒等式、相对阶、漂移符号、控制行的正比例关系、零输入合法及候选增益条件。 |
| 能否保证实际轨迹留在高阶交集内？ | [高阶交集保持](../ILeanSafeAutonomyCBF/Feasibility/HighOrderControl.lean#L120)单独检查高阶链、所有层的初值、负半轴增益符号、解存在和实际输入整段满足原末行与输入界。 |

<a id="high-degree-64"></a>

### 反例六十四 · 高阶可行性障碍函数的相对阶可能退化

式 (4.24) 后的说明从表达式中含有 $\psi_{m-1}$ 推断 $B$ 的相对阶为一。取[二阶系统](../Tests/Counterexamples/HighOrderDegree.lean#L26)

$$
\dot x=v,\qquad \dot v=-x-2v-u,\qquad U=[-1,1],\quad b=x,\quad
\alpha_1=\alpha_2=\mathrm{id}.
$$

此时 $L_gb=0$，$L_gL_fb=-1$，$\psi_1=x+v$。将动力学代入，[递推行](../Tests/Counterexamples/HighOrderDegree.lean#L90)和[原书展开行](../Tests/Counterexamples/HighOrderDegree.lean#L97)都化为

$$
H_2=\dot\psi_1+\psi_1=v+(-x-2v-u)+(x+v)=-u .
$$

[Lean 反例 64](../Tests/Counterexamples/HighOrderDegree.lean#L165)验证了原输出的二阶相对阶、两种 HOCBF 证书和统一极值输入 $\bar u=-1$。该输入使 $B\equiv1$，故 $L_gB=0$，无法取得一阶相对阶。与[反例 61](#degree-61)相比，此处原输出确实有二阶相对阶，且首个非零输入系数符号固定。退化来自末行中状态项完全抵消。

**结论边界。** 该例中原约束始终有解，因而只排除了相对阶的自动推断。若要将 $B$ 作为一阶输出使用，须另证其可微性和 $L_gB\ne0$。在末级增益为 $\alpha_m(s)=ks$ 且相关导数存在时，可用[不抵消判据](../ILeanSafeAutonomyCBF/Feasibility/HighOrder.lean#L154)检查每一点的控制系数。仅用区间比较保持 $B\ge0$ 时，可以直接验证实际辅助不等式。

<a id="high-candidate-65"></a>

### 反例六十五 · 定理 4.5 中任意候选控制器的后续可行性

在 $X=\mathbb R^2$ 取[系统及增益](../Tests/Counterexamples/HighOrderPlant.lean#L30)

$$
\dot x=y-x/6,\qquad \dot y=-u,\qquad U=[-1,1],\quad b=x,\quad
\alpha_1(s)=s/6,\quad\alpha_2(s)=s,\quad\alpha_f(s)=2s,\quad\alpha_u(s)=s.
$$

[第一层](../Tests/Counterexamples/HighOrderPlant.lean#L88)为 $\psi_1=y$，[高阶交集](../Tests/Counterexamples/HighOrderPlant.lean#L98)为 $x\ge0,\ y\ge0$。原末行 $H_2=y-u$ 在 $\bar u=-1$ 取得最大值 $B=y+1$。式 (4.25) 左端 $H_F=2(y+1)-u$，故[式 (4.26) 的差值](../Tests/Counterexamples/HighOrderPlant.lean#L223)为 $\varphi=H_F-H_2=y+2$。它满足 $L_f\varphi=0$、$L_g\varphi=L_gL_fb=-1$，即[正比例系数为 1](../Tests/Counterexamples/HighOrderPlant.lean#L237)。原输出有[递推](../Tests/Counterexamples/HighOrderPlant.lean#L164)和[展开](../Tests/Counterexamples/HighOrderPlant.lean#L187)两种完整 HOCBF 证书，[$B$](../Tests/Counterexamples/HighOrderPlant.lean#L250) 和 [$\varphi$](../Tests/Counterexamples/HighOrderPlant.lean#L257) 也各有 CBF 证书。

**实际反馈。** [初值](../Tests/Counterexamples/HighOrderCandidate.lean#L113)为 $(6,1)$，两层初值严格为正，$B=2,\ \varphi=3$，实际输入 $1$ 同时满足原行、辅助行和候选行。取[局部 Lipschitz 反馈](../Tests/Counterexamples/HighOrderCandidate.lean#L57)

$$
u=\max\{0,\min\{(y+2)/3,1\}\}.
$$

在每个 $\varphi\ge0$ 的状态，它都属于 $U\cap U_s$。令 $r=e^{-t/6}$，则[实际闭环解](../Tests/Counterexamples/HighOrderCandidate.lean#L103)与[所选输入](../Tests/Counterexamples/HighOrderCandidate.lean#L201)为

$$
x(t)=6-18(1-r)^2,\qquad y(t)=3r^2-2,\qquad u(t)=r^2=e^{-t/3}.
$$

由 $\dot r=-r/6$ 得 $\dot x=6r^2-6r=y-x/6$、$\dot y=-r^2=-u$。因此所有 $t\ge0$ 都有 $\varphi=3r^2>0$ 且 $\dot\varphi+\varphi=2r^2>0$。原末行却为 $2r^2-2$，在 $t>0$ 时实际控制就已违反原行。

**可行输入消失。** 在 $\tau=6\log 2=3\log 4$ 时，$r=1/2$。[精确取值](../Tests/Counterexamples/HighOrderCandidate.lean#L129)为

$$
b=\tfrac32,\qquad \psi_1=-\tfrac54,\qquad B=-\tfrac14,\qquad
\varphi=\tfrac34,\qquad u=\tfrac14.
$$

原行要求 $u\le-5/4$，与 $u\ge-1$ 冲突。此时[两种原行的合法输入集均为空](../Tests/Counterexamples/HighOrderCandidate.lean#L137)。在 $[0,\tau]$ 上[原输出始终至少为 $3/2$](../Tests/Counterexamples/HighOrderCandidate.lean#L48)，但中间层已离开高阶交集。与[反例 62](#candidate-62)相比，这里保留了原问题在高阶交集内的完整 HOCBF 证书。该证书对已经离开交集的状态不提供逐点可行性保证。

**量词与修正。** [Lean 反例 65](../Tests/Counterexamples/HighOrderCandidate.lean#L156)排除“任取满足候选行与输入界的控制器都能保持后续原行可行”的读法。同一初值下[恒零输入](../Tests/Counterexamples/HighOrderCandidate.lean#L184)使状态保持在 $(6,1)$，三行始终成立。可行控制器仍然存在，该例也没有断言优化器必会选中上述反馈。要保持两个辅助水平，可以[要求实际控制同时执行原行与候选行](../ILeanSafeAutonomyCBF/Feasibility/HighOrderControl.lean#L87)并验证相应初值及正则性，或在统一极值输入的解存在且留域等条件下使用[固定输入构造](../ILeanSafeAutonomyCBF/Feasibility/HighOrderControl.lean#L103)。

<a id="acc-candidate-66"></a>

## 第 4.2.2 节 · 例 4.4 的速度上界与共同控制

[原书逐项对照](Chapter4Coverage.md#acc-example44) · 印刷第 46–47 页，PDF 第 62–63 页，式 (4.28)–(4.35)。

<a id="case-66"></a>

### 反例六十六 · 速度界与候选行同时成立，仍可能失去可行输入

**检验的命题。** 若初始时各行同时严格可行，任取满足力界及候选 CBF 行的控制器，且车速始终满足式 (4.35)，能否保证高阶末行以后一直有合法输入？[Lean 反例 66](../Tests/Counterexamples/ACCCandidate.lean#L209)给出否定答案。失效发生时，车距和第一层裕度仍严格为正。

**模型与量纲。** 沿用[例 4.3 的含阻力模型](../Examples/ACCResistance.lean#L29)，状态为 $(v,z)$，$z$ 为两车间距，$b=z-l_0$。在 $v>0$ 上有 $\dot v=(u-F_r(v))/M$、$\dot z=v_p-v$。以下[检验参数](../Tests/Counterexamples/ACCCandidate.lean#L33)专为反例选取。

$$
M=1,\quad v_p=1,\quad l_0=1,\quad g=10,\quad
c_a=c_d=2/5,\quad p_1=p_2=1,\quad
F_r(v)=\frac15+\frac{v}{50}+\frac{v^2}{100}.
$$

力界为 $U=[-4,4]$。以下各式已代入 $M=1$，一般的力与加速度换算见[反例 60](#units-60)。记原高阶行值为 $H$，精确裕度为 $B$，去掉阻力项后的保守裕度为 $\widehat B$。则

$$
H(x,u)=F_r(v)+2(1-v)+b-u,\qquad
B=H(x,-4),\qquad
\widehat B=B-F_r(v).
$$

式 (4.34) 给出 $\varphi=(1-v)/2+4$，故 $\varphi\ge0$ 等价于 $v\le9$，包括等号。取 $k=2$，用[归一化量](../Tests/Counterexamples/ACCCandidate.lean#L65) $L=\widehat B/2$ 才有[辅助行](../Tests/Counterexamples/ACCCandidate.lean#L82) $\dot L+2L=H+\varphi$。取候选增益为恒等函数，[候选行](../Tests/Counterexamples/ACCCandidate.lean#L73)为 $\dot\varphi+\varphi=(F_r(v)-u)/2+\varphi$。这里应把 $L$ 和 $B$ 分开，直接用 $B$ 替换 $L$ 会改变等式。

**一条使可行输入消失的闭环解。** 从[初值 $(8,16)$](../Tests/Counterexamples/ACCCandidate.lean#L164) 出发，取恒定力 $u=1$。候选函数在正速度模型的光滑延拓上有[完整 CBF 证书](../Tests/Counterexamples/ACCCandidate.lean#L132)，该控制在[整个候选安全集](../Tests/Counterexamples/ACCCandidate.lean#L94)上满足输入界和候选行。由于 $F_r(8)=1$，[实际解](../Tests/Counterexamples/ACCCandidate.lean#L102)为 $v=8,\ z=16-7t$，因此[各层取值](../Tests/Counterexamples/ACCCandidate.lean#L114)满足

$$
b=15-7t,\quad \psi_1=8-7t,\quad
B=6-7t,\quad \widehat B=5-7t,\quad \varphi=1/2.
$$

在 $[0,1]$ 内，[两层状态约束](../Tests/Counterexamples/ACCCandidate.lean#L127)始终成立。以下各项的失效时刻不同。

| 检查对象 | 沿这条轨迹的精确值 | 在 $[0,1]$ 内成立的时间 |
| --- | --- | --- |
| [实际控制满足原高阶行](../Tests/Counterexamples/ACCCandidate.lean#L146) | $H(x,1)=1-7t$ | $[0,1/7]$ |
| 实际控制满足归一化辅助行 | $\dot L+2L=3/2-7t$ | $[0,3/14]$ |
| 保守裕度非负 | $\widehat B=5-7t$ | $[0,5/7]$ |
| [存在某个合法输入满足原行](../Tests/Counterexamples/ACCCandidate.lean#L157) | $\max_{u\in U}H(x,u)=6-7t$ | $[0,6/7]$ |
| 速度界及候选行 | $v=8<9,\ \dot\varphi+\varphi=1/2$ | $[0,1]$ |

在 [$t=3/4$](../Tests/Counterexamples/ACCCandidate.lean#L177)，$\widehat B=-1/4$ 而 $B=3/4$，此时仍有合法输入。这个点表明 $\widehat B\ge0$ 对原行逐点可行只给出充分条件。在 [$t=1$](../Tests/Counterexamples/ACCCandidate.lean#L183)，$b=8,\ \psi_1=1,\ B=-1$，原行要求 $u\le-5$，与 $u\ge-4$ 冲突。递推行和原书展开行的合法输入集都为空。

**证书边界。** [反例 65](#high-candidate-65)在离开高阶交集后失去可行性。此处失效点仍在交集内，紧输入区间上最大值为负，故这组增益在整个交集上[没有有界输入 HOCBF 证书](../Tests/Counterexamples/ACCCandidate.lean#L194)。若事先要求这样的全局证书，反例 66 就不满足该额外前提。恒定力也没有持续执行原行或辅助行，不能据此否定要求全程共同执行的保持定理。

### 两条可行轨迹 · 同一初值下的控制选择与速度界的必要性

两条轨迹均取[局部 Lipschitz 反馈](../Tests/ACCBraking.lean#L30) $u=F_r(v)-2$，在 $[0,1]$ 上保持 $6\le v\le10$，故可直接核对[原阻力、力界及实际加速度](../Tests/ACCBraking.lean#L55)。两者的 $\dot v=-2$，并由[同一个输入](../Tests/ACCBraking.lean#L89)满足原递推行、原书展开行、归一化辅助行及候选行，且全程保持两层状态约束。

* [与反例相同的初始状态](../Tests/ACCBraking.lean#L113) $(8,16)$ 给出 $v=8-2t,\ z=16-7t+t^2$。原行 $H=3-3t+t^2\ge1$，$\varphi=1/2+t>0$。因此从该初值确实存在整段可行的控制，不能把特定反馈的失败推广到所有控制器。
* [初始速度超过上界](../Tests/ACCBraking.lean#L137)的 $(10,21)$ 给出 $v=10-2t,\ z=21-9t+t^2$。原行 $H=4-5t+t^2=(1-t)(4-t)\ge0$。在 $0\le t<1/2$ 时有 $v>9$ 及 $\varphi=t-1/2<0$，但 $\dot\varphi+\varphi=t+1/2>0$。式 (4.35) 对这一有限时域的原硬约束可行性并非必要。由于候选初值为负，这条轨迹不适用以 $\varphi(0)\ge0$ 为前提的候选安全集保持结论。

**使用修正版时。** 在正速度域内，若[比较条件](../ILeanSafeAutonomyCBF/Feasibility/Comparison.lean#L43)成立、候选增益为非负半轴上的 $\mathcal K$ 类函数且 $\varphi\ge0$，则 $B\ge0$ 与三行存在[共同合法输入](../ILeanSafeAutonomyCBF/Feasibility/Comparison.lean#L74)等价。若要在给定留域解上保持 $L,\varphi\ge0$，需核对两者初值、正则性和增益条件，并检查实际控制[共同执行原行和候选行](../ILeanSafeAutonomyCBF/Feasibility/Comparison.lean#L85)。另可在常值最大制动力的解存在、留域且满足相应初值等条件时，应用[固定输入构造](../ILeanSafeAutonomyCBF/Feasibility/Comparison.lean#L104)。以上正例只证明指定区间的硬约束可行性，未讨论最优性。

## 第 4.3 节 · 物理可行性与递归可行性

<a id="acc-unit-checks"></a>

### 混用归一化尺度或忽略阻力的四种误判

下面的反例逐一否定错误的力界判据。它们只检查给定力能否通过执行器限幅。与[反例 60](#units-60)的力界和安全行求交、[反例 67](#acc-matrix-67)的印刷符号分别核对。表 4.1 取 $M=1650$、$g=9.81$、$c_a=c_d=0.4$，物理力区间为 $[-6474.6,6474.6]$ N。

| 被误用的判据 | 输入 $u$（N） | 错误判断与物理结果 |
|---|---:|---|
| 将 $u/M$ 与 $\pm0.4$ 比较 | [1650](../Tests/ACCUnitMismatch.lean#L18) | $u/M=1$，错误判据拒绝了合法力。 |
| 将 $u/(Mg)$ 与 $\pm3.924$ 比较 | [16186.5](../Tests/ACCUnitMismatch.lean#L26) | $u/(Mg)=1$，错误判据放过了超限力。 |
| 将 $a(6,u)$ 与 $\pm3.924$ 比较 | [$-6474.6$](../Tests/ACCUnitMismatch.lean#L37) | $a=-65137/16500<-3.924$，错误判据拒绝了合法制动力。 |
| 仍将 $a(6,u)$ 与 $\pm3.924$ 比较 | [6513.7](../Tests/ACCUnitMismatch.lean#L47) | $a=3.924$，错误判据允许驱动力超过上界 $39.1$ N。 |

**修正与正例。** 对 $u/M$ 用 $\pm3.924$ m/s²，对 $u/(Mg)$ 用 $\pm0.4$。用实际加速度判别时，两端都要减去 $F_r(v)/M$。在 $v=6$ m/s 时，[零力与阻力补偿力](../Tests/ACCUnitMismatch.lean#L57)都合法，前者产生 $-391/16500$ m/s² 的加速度，后者取 $39.1$ N 恰好令加速度为零。

这些算例服务于[图 4.8 单位核查](Chapter4Coverage.md#acc-units)，不另设全库反例编号。它们没有把任何一种错误判据归于原书程序。

<a id="acc-matrix-67"></a>

### 反例 67 · 印刷矩阵允许超过制动能力的力

**检验的命题。** 在相同状态和增益下，式 (4.36) 的印刷版有可行决策，能否推出满足式 (4.3) 的物理版也有可行决策？[反例 67](../Tests/Counterexamples/ACCMatrix.lean#L49)给出否定答案。此处仅比较印刷公式与物理力界，无法据此确定原书 MATLAB 程序的实现。

[表 4.1](../Examples/ACCTable.lean)取 $M=1650$、$v_p=13.89$、$l_0=10$、$c_a=c_d=0.4$、$g=9.81$、$F_r(v)=0.1+5v+v^2/4$（$v>0$），$v_d=24$、$\epsilon=10$、$p_{\rm acc}=1$。沿用图 4.5 的 $(p_1,p_2)=(1,2)$，另选 $(v,z)=(19,15.2)$，不假设它从表中初态可达。下表数值都是有理数运算。

| 检查对象 | 值 | 推论 |
|---|---:|---|
| $b,\psi_1$ | $5.2,\ 0.09$ | 已在两层高阶交集内 |
| 速度上界、候选值 | $19.776,\ 194/375$ | 速度有严格余量 |
| 阻力、最小允许力 | $185.35,\ -6474.6$ N | 物理约束要求 $u\ge -6474.6$ |
| 高阶末行力上界 | $-7949.15$ N | [物理版无解](../Tests/Counterexamples/ACCMatrix.lean#L41)，最大行值为 $-2681/3000$ |
| 印刷版决策 | $u=-8000$ N，$\delta=300$ | [所有印刷行通过](../Tests/Counterexamples/ACCMatrix.lean#L35)，跟踪残差为 $329569/1100<300$ |

**修正与边界。** 把第二行的 $u\le -c_dMg$ 改为 $-u\le c_dMg$，从而恢复物理力界。修正前，全部硬行仅给上界，松弛量又能任意增大，正增益下[总能选出一对决策](../Examples/ACCInterval.lean#L34)。修正后满足速度界仍须检查高阶最大裕度，见[精确判据](../Examples/ACCQP.lean#L73)。这个状态没有初始物理可行性，不能用来推翻以初始可行为前提的保持命题。

<a id="acc-hold-68"></a>

### 反例 68 · 当前唯一最优的控制力保持一个周期后无可行后继决策

**检验的命题。** 对修正后的式 (4.36)，若正速、两层高阶初值与式 (4.35) 均满足，当前 QP 可行且选取唯一最优解，保持控制力 $\Delta=0.1$ 秒能否保证下一次 QP 仍然可行？[反例 68](../Tests/Counterexamples/ACCHold.lean#L123)同时给出真实解、允许后继和对定义 4.1 相应命题的否证。

沿用表 4.1 的车辆、目标、罚权与周期，**改用** $p_1=p_2=8$ 和 $(14.69,10.2)$。这是对一般保证的检验，未声称原书图中出现这组数据。初始高阶行要求 $u\le F_r(14.69)$，此时实际车速低于目标，任何更小的控制力都会增加所需松弛。满足其余行的[唯一最优决策](../Tests/Counterexamples/ACCHold.lean#L71)为

$$
u_*=\frac{5099961}{40000}=127.499025\ {\rm N},\qquad
\delta_*=\frac{866761}{1000}=866.761 .
$$

只保持力 $u_*$。由[实际动力学](../Tests/Counterexamples/ACCHold.lean#L39)有 $v(t)=14.69$、$z(t)=10.2-0.8t$。在 $0\le t\le0.1$ 上，$b=0.2-0.8t\ge0.12$、$\psi_1=0.8-6.4t\ge0.16$、$\varphi=0.724$，候选导数行全程成立。

| 时间 | 原保持力的高阶行 | 允许重新优化时的情况 |
|---|---|---|
| $t=0$ | 行值为零 | 唯一最优决策存在 |
| $0<t\le t_*$ | $H(t,u_*)=-51.2t<0$ | 仍有可行力，等号时裕度为零 |
| $t_*<t\le0.1$ | 行值仍为负 | 无合法力能满足高阶行 |

[精确截止时刻](../Tests/Counterexamples/ACCHold.lean#L143)是 $t_*=(u_*/M+c_dg)/51.2=88027987/1126400000\approx0.07815$ 秒。车距仍安全、当前力不再满足原行、没有任何力可满足原行，三件事可以分别发生。该例不主张出现碰撞，也没有假定整个高阶交集上存在有界输入的全域证书。

**补充条件。** [保持段检查](../Examples/ACCSampled.lean#L27)对这个输入的任意速率参数均[拒绝](../Tests/Counterexamples/ACCHold.lean#L149)。它是充分条件，拒绝本身并不推出无解。反例的无解结论直接来自[精确裕度](../Tests/Counterexamples/ACCHold.lean#L102)。对照[表中初值的首步最优执行](../Tests/ACCFirstHold.lean#L41)及[另一控制器任意步可行的正例](../Tests/ACCSampled.lean#L124)，详见[采样核查](Chapter4Coverage.md#acc-holds)。

<a id="candidate-kink-69"></a>

## 反例 69 · 代数残差通过时，实际辅助行可以为负

**问题。** 原书定义 4.3 与式 (4.14)–(4.15)。在原输出光滑、原 CBF 有效、输入系数不退化、两项增益均为 K 类时，能否仅凭直接依赖输入和残差非负，给代数辅助行赋予实际导数的含义？[完整反例](../Tests/Counterexamples/CandidateKink.lean#L152)给出否定答案。

取 $\dot x=-u,\ U=[-1,1],\ b(x)=x$。令 $\alpha(s)=2s+\max(0,s-1)$，$\alpha_f(s)=s/2$。固定最大化输入 $\bar u=-1$ 得到 $B(x)=1+\alpha(x)$。它在 $x=1$ 处左右斜率为 2 和 3，故[不可微](../Tests/Counterexamples/CandidateKink.lean#L77)。此处 `fderiv` 按约定取零，其余点导数为 2 或 3，三者都不等于原输出的导数 1。因此残差[处处依赖输入](../Tests/Counterexamples/CandidateKink.lean#L87)，全空间上的 [`IsCandidateOn` 成立](../Tests/Counterexamples/CandidateKink.lean#L107)，[经典证书不成立](../Tests/Counterexamples/CandidateKink.lean#L110)。

固定 $x(0)=1$、实际输入 $u=1$。在 $0\le t\le1$ 上，[实际解](../Tests/Counterexamples/CandidateKink.lean#L131)为 $x(t)=1-t$，于是 $B(x(t))=3-2t$。同一初值下有以下差异。

| 取值方式 | 原行 | 辅助行 | 辅助行减原行 |
| --- | ---: | ---: | ---: |
| [代数计算](../Tests/Counterexamples/CandidateKink.lean#L113) | $1$ | $0+3/2=3/2$ | $1/2$ |
| [沿解右导数](../Tests/Counterexamples/CandidateKink.lean#L145) | $1$ | $-2+3/2=-1/2$ | $-3/2$ |

[代数约束接受该输入](../Tests/Counterexamples/CandidateKink.lean#L124)，但沿解的辅助不等式在初始时刻失败。表中最后一列由前两列相减。该例只否定缺少可微性时的沿解解释。此段上 $x(t)\ge0$ 且 $B(x(t))\ge1$，没有发生状态越界。[FEAS-010](TheoremIndex.md#feas-010) 和 [FEAS-011](TheoremIndex.md#feas-011) 已要求辅助障碍连续可微，本例不满足其前提。

**修正与对照。** 应用[经典候选证书](Chapter4Coverage.md#classical-candidate)前先核验两个函数在相关点的环境可微性。[光滑正例](../Tests/ClassicalCandidate.lean#L51)取线性增益，验证导数为 $-1,-2$，原行与辅助行在区间右端同时达到零。

<a id="candidate-escape-70"></a>

## 反例 70 · 处处有共同输入，仍无整段可行解

**来源及判定。** 原书第 39、41、42 页，定理 4.2、4.3 和式 (4.17)。[审查报告](第4章_可行性保证理论库只读审查报告_5d70dc5.pdf)第 13 页的候选现已通过 Lean 4 验证，登记为 [`Counterexamples.CandidateEscape.counterexample70`](../Tests/Counterexamples/CandidateEscape.lean#L185)。在同一初值和 $T=1/2$ 下，原始 OCP 可行，每个安全状态的增广 QP 都可行，式 (2.20) 和 (4.17) 却都没有整段可行解。

### 固定问题数据

取 $z=(x,y)$、$z(0)=(1,1)$、$U=[-1,1]$，经典解须覆盖闭区间 $[0,1/2]$。[二次运行代价和自由 CLF 松弛](../Tests/Counterexamples/CandidateEscape.lean#L26)不影响下述硬约束矛盾。记 $r_+=\max(r,0)$，令

$$
\dot x=-u,\qquad \dot y=64(x-1/4)_+(1-u)y^2.
$$

[系统](../Tests/Counterexamples/CandidateEscapeModel.lean#L38)的漂移和输入系数局部 Lipschitz。令 $X=\{x\ge0\}$，$b=x$，$\alpha=\alpha_u=\mathrm{id}$，$\alpha_f(s)=2s$。固定最大化输入 $-1$。原障碍和辅助障碍[均有 CBF 证书](../Tests/Counterexamples/CandidateEscapeModel.lean#L114)，且 [`CandidateConditions` 的证明](../Tests/Counterexamples/CandidateEscapeModel.lean#L135) 与 [P1-01 经典候选证书](../Tests/Counterexamples/CandidateEscapeModel.lean#L150)成立。

| 函数 | 对应约束行 | 在 $X$ 取 $u=0$ |
| --- | --- | --- |
| $b=x$ | $H=x-u$ | $x\ge0$ |
| $B=x+1$ | $H_F=2x+2-u$ | $2x+2\ge2$ |
| $\psi=H_F-H=x+2$ | $H_\psi=x+2-u$ | $x+2\ge2$ |

因此每个 $z\in X$ 都有[同一个合法输入](../Tests/Counterexamples/CandidateEscape.lean#L85)通过三行，增广点问题也可行。甚至在更大的辅助安全集 $\{x\ge-1\}$ 上，[常值反馈 $-1$](../Tests/Counterexamples/CandidateEscape.lean#L98) 也同时满足三行。这里不存在选不出局部 Lipschitz 共同反馈的困难。

### 原始 OCP 和辅助控制均有实际解

[辅助控制器及轨迹](../Tests/Counterexamples/CandidateEscapeAux.lean#L26)取

$$
\begin{aligned}
u(t)&=\max(0,\min(1,4-4t)),\\
x(t)&=1-t+2(t-3/4)_+^2-2(t-1)_+^2,\qquad y(t)=1 .
\end{aligned}
$$

前 $3/4$ 时间内 $1-u=0$，之后 $x\le1/4$，故 $\dot y=0$。两处切换满足经典导数要求。[全半轴解](../Tests/Counterexamples/CandidateEscapeAux.lean#L112)始终有 $x\ge1/8$，从 $t=1$ 起停在 $(1/8,1)$。实际输入合法且满足辅助行、候选行，[初始时刻还通过原行](../Tests/Counterexamples/CandidateEscape.lean#L72)。在 $[0,1/2]$ 上[原行值为 $-t$](../Tests/Counterexamples/CandidateEscape.lean#L80)，故这条安全轨迹从正时间起不满足原行。仅凭此例仍不能排除其他输入。

### 任意合法输入都不能全程执行原行

反设存在覆盖 $[0,1/2]$ 的经典解，且实际输入全程满足 $u\le1$、$H\ge0$。

1. 由 $\dot x=-u\ge-x$ 和 $x(0)=1$，[标量比较](../Tests/Counterexamples/CandidateEscapeBound.lean#L27)给出 $x(t)\ge e^{-t}\ge (1-t/2)^2\ge9/16$。因此 $64(x-1/4)_+\ge20$。
2. 由 $1-u\ge0$ 得 $\dot y\ge0$，故 [$y(t)\ge1$](../Tests/Counterexamples/CandidateEscapeBound.lean#L46)，可以对倒数求导。
3. 由 $(1/y)'=-64(x-1/4)_+(1-u)\le-20(1+\dot x)$，对 $1-20(t+x(t)-1)-1/y(t)$ 作[区间比较](../Tests/Counterexamples/CandidateEscapeBound.lean#L59)。在终点得到

$$
0<\frac1{y(1/2)}
\le 1-20\left(x(1/2)-\frac12\right)
\le 1-20\left(\frac9{16}-\frac12\right)=-\frac14 .
$$

矛盾。这里直接用下界 20，较报告中放宽到 16 的估计更强。[不可行性证明](../Tests/Counterexamples/CandidateEscape.lean#L118)对所有合法输入、所有松弛量成立。由于 $H_\psi=H+2$，本例的附加行[完全冗余](../Tests/Counterexamples/CandidateEscape.lean#L107)，删去它也无法恢复式 (2.20) 的可行性。

### 逃逸时刻与可用的补充条件

[零输入轨迹](../Tests/Counterexamples/CandidateEscape.lean#L155)为 $x=1,\ y=(1-48t)^{-1}$。当 $t\uparrow1/48$ 时，$y$ [趋于正无穷](../Tests/Counterexamples/CandidateEscapeBound.lean#L104)。这是零输入的逃逸时刻，不能将其当作所有控制的统一截止时刻。固定其他问题数据，只缩短时域，则[任意 $0<T<1/48$](../Tests/Counterexamples/CandidateEscape.lean#L175) 都能用零输入构造式 (4.17) 的可行解，尽管该反馈[不前向完备](../Tests/Counterexamples/CandidateEscape.lean#L165)。

[反例七](../Tests/Counterexamples/FiniteEscape.lean)已展示原 CBF 与完整解之间的区别。[反例 62](#candidate-62)检验特定控制的后果。本例进一步保留辅助 CBF、经典候选、全时域辅助解和共同反馈，并排除给定时域内的**所有**原行轨迹。因此，从逐点可行推到整段可行仍需解存在性依据。具体修正与正例见[覆盖表](Chapter4Coverage.md#realized-input)及[独立下游](LibraryUsage.md#realized-input)。

<a id="hold-conservative-71"></a>

## 反例 71 · 最优保持全段安全，保守检查仍会拒绝

**被否定的推断。** 如果一个最优力保持后全段安全、原有硬行全程成立且终点仍可解，则总能找到速率界 $d$ 使 [`HoldCheck`](../Examples/ACCSampled.lean#L27) 通过。[`Counterexamples.ACCHoldConservative.counterexample71`](../Tests/Counterexamples/ACCHoldConservative.lean#L130)给出相反的实例。

**数据。** 采用[表 4.1 的物理参数](../Examples/ACCTable.lean#L16)和增益 $(1,2)$，自选起点 $(19.776,100)$。车速恰为候选速度上界，前车速度 $13.89$。保持 $u=F_r(19.776)=196.752544$ N，取 $\delta=10(24-19.776)^2$。

1. [实际解](../Tests/Counterexamples/ACCHoldConservative.lean#L69)为 $v(t)=19.776$、$z(t)=100-5.886t$，$0\le t\le0.1$。终点车距为 $99.4114$ m。整个闭段上两层距离条件和物理硬行成立，候选值为零，候选导数行取等号。
2. [最优性](../Tests/Counterexamples/ACCHoldConservative.lean#L97)来自候选行只允许非正加速度。当前速度低于目标，制动只会提高松弛下界。零加速度和最小松弛在每个时刻都取得最小值，正罚权给出[唯一性](../Tests/Counterexamples/ACCHoldConservative.lean#L122)。
3. [严格性引理](../Tests/Counterexamples/ACCHoldConservative.lean#L28)证明，对任意正增益和正时长，检查通过就要求起点的两条导数行均有严格余量。即使加速度为零，也要求 $d>0$，因而用 $v+d\Delta$ 估算相对速度会严格收紧候选行。起点的等号排除了[所有实数 $d$](../Tests/Counterexamples/ACCHoldConservative.lean#L126)。

**结论范围。** 检查仍是充分条件。拒绝时既可能像[反例 68](#acc-hold-68)一样失去可行性，也可能像本例一样保留唯一最优解。[对照测试](../Tests/ACCOptimalExecution.lean#L71)还验证两例均未从表中初态出发。五组增益的[多步证明](Chapter4Coverage.md#optimal-holds)直接跟踪状态和重新求解的裕度，无需每步通过该检查。

<a id="restricted-65"></a>

## 反例 65 的限制版本 · 同值表达式的候选资格

沿用[反例 65](#high-candidate-65)的系统和状态残差 $\psi(x,y)=y+2$。在 $D=\{y\ge0\}$ 及其内部 $D^\circ=\{y>0\}$ 考察

$$
\varphi_1(x,y,u)=y+2,\qquad
\varphi_2(x,y,u)=y+2+\min(y,0)^2u.
$$

两表达式在两个域上对任意输入相同，都等于式 (4.14) 的残差，第二个表达式[关于状态与输入联合连续可微](../Tests/Counterexamples/RestrictedCandidate.lean#L89)。但在域外点 $(0,-1)$，合法输入 $0,1$ 使第二个表达式分别取 $1,2$。因此它在域内没有直接输入依赖，又无法写成全空间忽略输入的函数。[原判据](../Tests/Counterexamples/RestrictedCandidate.lean#L97)在两个域均接受第一种表示、拒绝第二种。

[新接口](../Tests/CandidateDomain.lean#L84)允许对两者指定同一状态延拓 $\psi$。固定任意输入取切片，在[开域](../Tests/CandidateDomain.lean#L96)及[包含边界的闭域](../Tests/CandidateDomain.lean#L103)均验证 Lie 项相同。这个变体检验原模型在限制定义域后的表示问题，沿用编号 65，不改变原反例针对控制器量词的结论。

<a id="candidate-extension-72"></a>

## 反例 72 · 同一单点域的两种光滑状态延拓

**被否定的推断。** 只要工作域非空、两种延拓在域内同值且都满足定理 4.3 的状态条件，式 (4.16) 就唯一确定。[反例总声明](../Tests/Counterexamples/CandidateExtension.lean#L111)来自原书第 40–41 页的定义 4.3 与初审报告第 12 页的延拓问题。

复用[反例 61](#degree-61)的零漂移模型 $\dot x=-u$，$U=[-1,1]$，$b=x$，$\alpha=\alpha_f=\mathrm{id}$，固定最大化输入 $-1$。此时 $B=x+1$，故 $H_F-H_b\equiv1$。仅在 $X=\{0\}$ 指定候选数据，取 $\psi_k(x)=1+kx$。任意 $k>0$ 时它在该域取值为 1，满足[状态条件](../Tests/Counterexamples/CandidateExtension.lean#L43)和[经典候选要求](../Tests/Counterexamples/CandidateExtension.lean#L58)。漂移项为零，输入项为 $-ku$，平行系数 $\gamma=k$。

| 单位增益下的量 | $\psi_1$ | $\psi_2$ |
| --- | --- | --- |
| 式 (4.16) 在零点的行值 | $1-u$ | $1-2u$ |
| 原始半空间 | $u\le1$ | $u\le1/2$ |
| 与物理输入界相交 | $[-1,1]$ | $[-1,1/2]$ |
| 合法输入 $3/4$ | 通过 | 拒绝 |

[阈值与区间](../Tests/Counterexamples/CandidateExtension.lean#L68)、[分离输入与严格包含](../Tests/Counterexamples/CandidateExtension.lean#L85)均已验证。同一个常值表示在新接口下可选这两种延拓，但在零点既不具备域内唯一微分性，两个延拓也不在任何环境邻域内相等，见[单点域测试](../Tests/CandidateDomain.lean#L64)。

**结论边界。** 原安全行在该点已经要求 $u\le0$，所以和它再相交后，两种情况下的[联合输入集相同](../Tests/Counterexamples/CandidateExtension.lean#L99)。本例否定的是仅由域内函数值确定候选行及其输入集，不否定给定延拓后的共同输入定理。完整导数不同也未必导致行不同，见[切向正例](../Tests/CandidateTangent.lean#L72)和[替换条件](Chapter4Coverage.md#candidate-domain)。

<a id="lower-initial-73"></a>

## 反例 73 · 初始原行可行不能替代保守下界初始非负

[Lean 声明](../Tests/Counterexamples/LowerBound.lean#L73) · [沿实际闭环解的定理](TheoremIndex.md#feas-089) · [第 4 章 P2-02](Chapter4Remediation.md#p2-02)

**检验的命题。** 沿一条给定轨迹，已找到光滑的可行下界，且实际输入始终满足下界比较行。如果只知道初始原行可行，能否保证以后每个状态的原行都有合法可行输入？

取 $\dot x=-u$、$U=[-1,1]$、$b(x)=x$、$\alpha=\beta=\mathrm{id}$。原行是 $H(x,u)=x-u\ge0$，最大裕度为 $x+1$。实际控制 $k=1$ 合法，解 $x(t)=1-t$ 在 $[0,3]$ 上留在 $X=[-2,1]$。原输出具备 CBF 证书。

1. **下界确实成立。** 取 $\sigma=1$，$L(x)=-2e^{x+2}$。对 $x\in X$，$L(x)\le-2\le x=H(x,0)$，因而 $u=0$ 是[合法见证](../Tests/Counterexamples/LowerBound.lean#L61)。它无需最大化原行。
2. **实际比较处处成立。** $L$ 光滑且 $dL/dx=L$。由于 $\dot x=-1$，有 $\dot L+L=0$，见[精确等式](../Tests/Counterexamples/LowerBound.lean#L66)。但 $L(x(0))=-2e^3<0$，比较等式允许下界一直从负侧靠近零。
3. **初末情况相反。** $H(1,1)=0$，所以初始时刻连实际输入都满足原行。到 $t=3$ 时，任意合法输入都有 $H(-2,u)\le-1<0$，[输入集为空](../Tests/Counterexamples/LowerBound.lean#L48)。

**结论边界。** 反例排除了在一般保守下界定理中直接用初始原行可行替换 $L(x(0))\ge0$。下界非负是这一路径的充分条件，不能由负下界判断原行无解。改用可达的精确最大裕度时，初始原行可行等价于初始裕度非负。此例另外选择了不始终执行原行的控制器，未否定执行原安全行的前向不变性定理。

**同一轨迹上的对照。** 改用精确下界 $L_*(x)=x+1$ 和 $\beta(r)=2r$，比较行值为 $3-2t$。初值和初始比较行均严格为正，[只检查初始时刻](../Tests/Counterexamples/LowerBound.lean#L98)仍无法保证 $t=3$ 可行。在 $[0,3/2]$ 内比较条件确实全程成立，[Lean 验证](../Tests/Counterexamples/LowerBound.lean#L105)了原行始终可行，同时实际输入在 $0<t\le3/2$ 时均违反原行，因为 $H(1-t,1)=-t$。

**缩放和输入界的独立检验。** 同一模型在 $x=-2$ 处取 $L=1$。非法输入 $u=-3$ 能给出 $H=1$。另取合法输入 $u=-1$ 和负缩放 $\sigma=-1$，仍有 $\sigma L=H=-1$。两种数值比较都无法给出合法可行输入，见[边界检验](../Tests/LowerBound.lean#L81)。$\sigma=0$ 则已预设全域逐点可行，见[零缩放判据](TheoremIndex.md#feas-084)。

<a id="rotation-hold-74"></a>

## 反例 74 · 相同端点不能确定实际保持段是否合格

[Lean 打包声明](../Tests/Counterexamples/RotationHold.lean#L118) · [时长与重复执行](../Tests/CertifiedHold.lean#L36) · [P2-03 的修正条件](Chapter4Coverage.md#certified-hold)

**检验的推论。** 设某对端点已通过 `HasCertifiedHold` 验证。若实际保持段也连接这两个端点，能否直接推断该段全程留域、满足辅助行且水平非负？

取 $U=[0,1]$、初态 $p=(1,0)$，保持时长 $2\pi$。系统与检验水平为

$$
\dot x=-uy,\qquad \dot y=ux,\qquad B(x,y)=x,\qquad \alpha_f(r)=r.
$$

沿常输入解，辅助行值 $H_B=\dot B+\alpha_f(B)=x-uy$。两条轨迹在每个时刻都满足各自的微分方程，且输入合法。

| 比较项 | 静止段 | 旋转段 |
| --- | --- | --- |
| 常输入 | $0$ | $1$ |
| [真实解](../Tests/Counterexamples/RotationHold.lean#L67) | $(1,0)$ | $(\cos t,\sin t)$ |
| 起点与终点 | 均为 $p$ | 均为 $p$ |
| 起点和终点的辅助行值 | $1$ | $1$ |
| $t=\pi$ 时的水平与辅助行值 | $1,\ 1$ | $-1,\ -1$ |
| $B$ 的全段最小值 | $1$ | [$-1$](../Tests/Counterexamples/RotationHold.lean#L92) |
| 指定执行证书 | 成立 | 不成立 |

**第一项检验，改变输入。** 在单点工作域 $X=\{p\}$ 上，静止段能给出原端点证书。旋转段在半程到达 $(-1,0)$，既离开工作域，也违反辅助行。把工作域放宽到整个状态空间后，离域问题消失，旋转段仍违反辅助行。[两个域的证明](../Tests/Counterexamples/RotationHold.lean#L111)说明仅凭端点证书不能给指定执行出具全段保证。保持输入 $1$ 和时长 $2\pi$ 固定时，解唯一性还排除了[改用另一条合格解](../Tests/CertifiedHold.lean#L20)的可能。

**第二项检验，改变时长。** 仍取 $p$ 和输入 $1$。在 $[0,\pi/4]$ 上，$\cos t-\sin t\ge0$，短段通过认证。延长至 $9\pi/4$，终点仍是 $(\cos(\pi/4),\sin(\pi/4))$，但长段经过 $t=\pi$。因此即使输入和端点都一致，也要核对时长。见[同一旋转系统的时长对照](../Tests/CertifiedHold.lean#L36)。

**第三项检验，重复采样。** 令采样周期为 $2\pi$。恒定命令 $1$ 产生[真实保持执行](../Tests/CertifiedHold.lean#L67)，每次采样都回到 $p$，每对相邻采样状态都可由静止段给出旧证书，实际状态仍在首段内越界。改用[恒零命令](../Tests/CertifiedHold.lean#L85)后，各段局部证明与实际执行匹配，可验证整个非负时间轴上的留域和水平非负。

**适用边界。** 此例检验的是定义 4.1 中从端点性质推断执行过程的量词。$B$ 连续可微，但在原点有 $B=0$、$L_gB=0$，Lean 已验证它[不满足本库定义 2.3 的全局 CBF 判据](../Tests/Counterexamples/RotationHold.lean#L56)。反例不否定原有终点定理，也没有给旋转输入附加 QP 最优性假设。对于已有的实际常输入解，给出同初值、同输入和同时长的合格局部解即可[恢复指定证书](TheoremIndex.md#feas-097)。

<a id="endpoint-switch-75"></a>

## 反例 75 · 终点存在合法见证，切换后的命令仍可违反原行

**被检验的推断。** 在 $[a,d)$ 实际执行合法控制，且原行与残差均非负，状态连续到 $d$。能否直接判定 $k(d)$ 通过终点原行？[Lean 反例](../Tests/Counterexamples/EndpointSwitch.lean#L146)给出否定答案。此例对应[第 4 章 P2-04](Chapter4Coverage.md#hold-endpoint)，区分终点存在量词与新命令的成员关系。

**系统与时钟。** 取 $\dot x=u$，$U=[-1,0]$，$b(x)=x$，两个增益均为恒等函数。原行 $H(x,u)=x+u$ 在 $\ell=0$ 时最大，所以 $B(x)=x$，辅助行等于原行，残差恒为零。取采样时刻 $t_i=i$、初值 $x(0)=0$，首个命令为 $0$，以后所有命令为 $-1$。各段是[满足状态拼接条件的真实常输入解](../Tests/Counterexamples/EndpointSwitch.lean#L39)。

| 时刻 | 状态与实际命令 | 结论 |
| --- | --- | --- |
| $0\le t<1$ | $x=0,\ u=0$ | 物理合法，$H=R=0$，首段也具备[指定证书](../Tests/Counterexamples/EndpointSwitch.lean#L66) |
| $t=1$ | $x=0,\ u=-1$ | $0$ 仍是合法见证，逐点 QP 可行。新命令满足输入界，但 $H=-1$ |
| $1<t\le2$ | $x=1-t,\ u=-1$ | $B=1-t<0$，任一合法输入的行值都严格为负 |

**终点证明为何有效。** 以首段为例，[数值比较](../Tests/Counterexamples/EndpointSwitch.lean#L127)从零初值保持 $B\ge0$，[左极限证明](../Tests/Counterexamples/EndpointSwitch.lean#L138)从切换前存在见证恢复 $0$。切换点处旧段的左导数为 $0$，新命令给出的导数为 $-1$。Lean [通过导数唯一性证明](../Tests/Counterexamples/EndpointSwitch.lean#L94)，实际信号对应的方程不能直接从 $[0,1)$ 改成 $[0,1]$。这与旧命令驱动的闭段解相容。下一段仍需检查新命令。

**同一模型的两个边界检验。**

- [去掉终点左连续性](../Tests/Counterexamples/EndpointSwitch.lean#L168)。保留 $[0,1)$ 上的状态、控制、方程与两行，把终点状态单独改为 $-1$。该点仍属于 $X=(-\infty,1]$，却没有可行输入。这条改动后的路径只在半开段上解方程，不满足实际拼接条件。
- [去掉正时长且不给初值](../Tests/Counterexamples/EndpointSwitch.lean#L197)。在 $[1,1)$ 上逐点可行的全称命题为空真，常值路径 $x=-1$ 连续但终点不可行。比较路线在单点段上仍可直接使用非负初值。

**二阶对照。** 以下是同一整改项的行值条件测试，沿用[反例 65 的模型](#high-candidate-65)，不另编反例号。此时 $U=[-1,1]$，$H_2=y-u$，$\alpha_f(s)=2s$。

1. [数值前提严格更弱](../Tests/EndpointValues.lean#L70)。取 $k=-2$ 和实际方程解 $(x,y)=(12t+6r-72,2t+r)$。对 $\ell=-1$，有 $B=2t+r+1$、$H_2=R=2t+r+2$。$r\ge-1$ 时闭段上能恢复合法输入 $-1$，虽然驱动值 $-2$ 始终越界。这是数学前提的独立性检验，不能将该驱动值用作物理命令。
2. [去掉初值条件](../Tests/EndpointValues.lean#L100)。改取 $r=-2$，两行仍非负，且在 $t=1/4$ 时均为 $1/2$，此刻最大余量却为 $-1/2$，整个合法输入集里没有见证。
3. [去掉残差条件](../Tests/EndpointValues.lean#L140)。改取实际命令 $1/2$、固定参考输入 $\ell=1$ 和轨迹 $(24-3t,1-t/2)$。参考输入起初合格，残差为 $-1-t/2$，终点 $t=1$ 时参考输入失效。实际命令 $1/2$ 仍可行。此处检验的是指定见证的保持，$\ell=1$ 并非极大角点。

**使用建议。** 若目标只涉及终点输入集非空，按[终点接口](LibraryUsage.md#hold-endpoint)取出见证。要在下一段继续执行，应另证所选新命令的约束及段内保持条件。此例未给新命令附加最优性假设，也未否定原定理在给定闭段解和全程成员关系下的结论。

<a id="direct-residual-76"></a>

## 反例 76 · 原行和辅助行共同可行，直接残差却与输入界冲突

**检验的推断。** 同一个输入使原高阶行 $H$ 和辅助行 $H_F$ 都非负，能否保证式 (4.27) 的直接分支可行？[Lean 反例](../Tests/Counterexamples/DirectResidual.lean#L169)同时排除逐点可行性与整段可行性。两行非负只限制各自的符号，直接分支额外要求 $H_F\ge H$。

**固定模型。** 取 $U=[-1,1]$、$\dot x=v$、$\dot v=-x-2v-u$，输出 $b=x$，两级增益为恒等函数和三倍恒等函数，辅助增益为恒等函数。令 $W=x+v$。由[原行与辅助行计算](../Tests/DirectPlant.lean#L86)得到 $H=2W-u$、$H_F=1-2u$、$R=1-2W-u$。两例均在 $[0,1]$ 上使用同一个目标、权重和 CLF，松弛取实际 CLF 行值。

| 初态 | 原行允许的输入 | 原行与辅助行的交集 | 原行与直接残差的交集 |
| --- | --- | --- | --- |
| $(1/2,0)$ | $[-1,1]$ | $[-1,1/2]$ | $[-1,0]$ |
| $(2,0)$ | $[-1,1]$ | $[-1,1/2]$ | 空集 |

**正例与反例共用的轨迹。** 令 $(x(0),v(0))=(a,0)$，控制恒为 $0$。解析解为

$$
x(t)=a(1+t)e^{-t},\qquad v(t)=-at e^{-t},\qquad W(t)=a e^{-t}.
$$

对每个 $a\ge0$，这条轨迹[满足原高阶行](../Tests/DirectTrajectory.lean#L108)和[辅助行](../Tests/DirectTrajectory.lean#L117)，具有[可积代价](../Tests/DirectTrajectory.lean#L99)，且[保持高阶交集与原输出安全](../Tests/DirectTrajectory.lean#L152)。

- **正例。** 取 $a=1/2$，则 $R=1-e^{-t}\ge0$。在初始时刻约束取等号，[输入区间严格缩小](../Tests/Counterexamples/DirectResidual.lean#L83)。[整段解](../Tests/DirectTrajectory.lean#L161)给出各时刻真实的逐点可行决策。
- **反例。** 取 $a=2$，初始时 $H(0)=4$、$H_F(0)=1$（均按零输入计算），但 $R(0)=-3$。即便换输入，初始直接行仍要求 $u\le-3$，与 $u\ge-1$ 冲突。[初态逐点问题](../Tests/Counterexamples/DirectResidual.lean#L143)已经无解。任何整段可行轨迹都须在规定初态提供合法决策，所以任意控制和任意 CLF 松弛都无法恢复增广可行性。

**结论边界。** 在反例中，直接残差本身就与输入界冲突。原行和辅助行全程有共同物理输入，且原高阶初值合格。该例否定由两行共同可行反推残差分支可行，保留由直接分支推出辅助行的充分性。若希望允许所有满足原行与辅助行的控制，可直接执行这两行，须明确这会改变式 (4.27) 直接分支的可行域。若必须保持原问题，应另外核验[精确非空条件](Chapter4Coverage.md#direct-residual)。本例没有比较最优控制或最优代价。

<a id="acc-boundary-77"></a>

## 反例 77 · 相对阶为一的保守辅助障碍在边界没有可行力

**检验的推断。** 例 4.4 式 (4.30) 的保守水平 $B_c$ 和归一化水平 $L$ 全域一阶，能否据此对其整个非负集使用定义 2.3？

**数据。** [表 4.1 的车辆](../Examples/ACCTable.lean#L16)取单位增益，另选测试状态 $(v,z)=(24,26.296)$。记 $w=v_p-v=-10.11$，$A=2$，$P=1$，$D=3.924$。[精确计算](../Tests/Counterexamples/ACCBarrierBoundary.lean#L28)给出 $b=16.296$、$\psi_1=6.186$、$B_c=L=0$、$B=r=2641/16500>0$。最强制动满足原高阶行。

**反证。** $\varphi=-1.131$，任何满足 $\alpha(0)=0$ 的增益都无法改变该点的行值。两条辅助行都随力严格递减，故在合法下端点 $-6474.6$ N 取到最大值。对 $L$，[最大值](../Tests/Counterexamples/ACCBarrierBoundary.lean#L63)为 $r+\varphi=-32041/33000$。对 $B_c$，[最大值](../Tests/Counterexamples/ACCBarrierBoundary.lean#L72)为 $-32041/16500$。两者均严格负，上确界检验失败。

**Lean 结论。** [`counterexample77`](../Tests/Counterexamples/ACCBarrierBoundary.lean#L115)同时证明原行可行、两个辅助输入集为空、两个水平全域一阶但均非全域 CBF。[包含该点的任意域](../Tests/Counterexamples/ACCBarrierBoundary.lean#L99)也无法通过受限证书检验。

**适用边界。** $24>21.738$，该点不满足式 (4.35)。它不反驳[速度带内的共同力](Chapter4Coverage.md#acc-certificate)。[反例 66](#case-66)中排除全域高阶证书的对象是原车距输出。

<a id="acc-degree-78"></a>

## 反例 78 · 精确裕度在可行域内部失去一阶相对阶

**检验的推断。** 式 (4.29) 精确裕度 $B$ 是否与式 (4.30) 的 $B_c$ 一样保持一阶，能否把式 (4.34) 直接认作由 $B$ 得到的式 (4.26) 残差？

**数据。** 沿用[反例 66 的测试车辆](../Tests/Counterexamples/ACCCandidate.lean#L33)，$M=1$、$v_p=l_0=1$、$D=4$、$(f_0,f_1,f_2)=(1/5,1/50,1/100)$。改取 $p_1=p_2=9/100$、$(v,z)=(8,101)$。[此点](../Tests/Counterexamples/ACCMarginDegree.lean#L29)满足 $b=100$、$\psi_1=2$、$B=91/20$、$B_c=71/20$、$\varphi=737/200$，低于速度上限，且 $H(0)=11/20>0$。

**退化与残差。** 此时 $r'=(f_1+2f_2v)/M=9/50=A$，所以[三个力系数](../Tests/Counterexamples/ACCMarginDegree.lean#L52)依次为 $0,-9/50,-1$。在同一状态对合法力 $1$ 和 $0$ 比较，任意增益下[精确残差差值](../Tests/Counterexamples/ACCMarginDegree.lean#L61)都为 $1$。这里只要求两个力在物理输入集内。力 $1$ 未通过原行。由于精确行对力没有响应，乘任何[固定比例](../Tests/Counterexamples/ACCMarginDegree.lean#L69)也无法写成原行加一个状态项。

**Lean 结论。** [`counterexample78`](../Tests/Counterexamples/ACCMarginDegree.lean#L91)排除每个含此点的域上 $B$ 的一阶相对阶。[同一结论](../Tests/Counterexamples/ACCMarginDegree.lean#L82)覆盖库中的精确高阶可行裕度。该点位于 $B>0$ 的内部，无法据此否定 $B=0$ 处的正则性或判定全域 CBF 证书。用 $L=B_c/A$ 匹配原行的[修正路线](Chapter4Coverage.md#acc-certificate)依然成立。

<a id="optimal-target-79"></a>

## 反例 79 · 严格满足式 (4.37) 仍不能保证最优采样控制精确触达目标

**检验的推断。** 若速度上限严格高于目标速度，且确实存在一条满足约束并触达目标的连续控制轨迹，能否进一步推出按式 (4.36) 逐次最优并零阶保持的控制也能在有限时间精确触达？

**共同数据。** 原书印刷第 48–49、51 页，表 4.1 和图 4.8 的增益 $(p_1,p_2)=(1/2,1)$。初态 $(v,z)=(6,100)$，目标速度 $24$ m/s，上限 $25.662$ m/s。采用修正后的双侧物理力界，保留原高阶行、速度候选行和软跟踪行。比较两种选力规则。

| 规则 | 初始力 | 12 秒内的结果 |
| --- | --- | --- |
| [连续补偿控制](../Tests/Counterexamples/ACCOptimalTarget.lean#L48) | $2514.1$ N | $v(t)=6+1.5t$，$z(t)=100+7.89t-0.75t^2$，全程逐点可行，12 秒达到 $(24,86.68)$。 |
| [每 0.1 秒重新求物理 QP 最优解](../Tests/Counterexamples/ACCOptimalTarget.lean#L28) | $6474.6$ N | 执行存在，所有执行在 $0\le t\le12$ 期间均有 $24-v(t)>0.045$ m/s。 |

**证明。** 连续控制用阻力补偿和常加速度，初始力配合[任何松弛量](../Tests/Counterexamples/ACCOptimalTarget.lean#L36)都不构成初始 QP 最优解。最优采样执行满足[三次加速度上界与逆平方估计](Chapter4Coverage.md#optimal-target)，故 $24-v(t)\ge1/\sqrt{1/324+40t}>0$。该式覆盖所有采样点、切换时刻和段内时刻。

**Lean 结论。** [`counterexample79`](../Tests/Counterexamples/ACCOptimalTarget.lean#L62)同时包含目标严格兼容、连续可行触达、物理最优执行非空，以及不存在任何有限时刻精确触达的物理最优执行。不可达结论不依赖可行执行集合为空。

**适用边界。** 这是指定模型、目标、采样周期和精确求解规则下对有限时间精确到达的反例。它保留原书式 (4.37) 作为速度上限兼容判据的意义。误差下界只限制接近速度，不能由此推断数值求解器的显示效果、何时实际进入容差带或长期极限。后者需另用[安全车距与前车速度](../Tests/ACCOptimalTarget.lean#L42)。

<a id="stopping-hold-80"></a>

## 反例 80 · 制动距离集内的唯一最优输入保持一段后导致下一步无解

**待检验的推断。** 仅用式 (4.38) 的导数约束作安全硬行，若采样时刻制动距离裕度为正、最优输入严格满足该行，将它恒力保持一个周期，下一采样点是否仍存在合法输入？

**结论。** [`counterexample80`](../Tests/Counterexamples/ACCStoppingHold.lean#L59) 给出否定答案。它同时证明初始决策唯一最优、真实解存在，以及每条这样的解都在终点失去可行性。以下数值为有理数界。

| 核对项 | 证据 |
| --- | --- |
| 约束与代价 | 使用表 4.1 的速度相关阻力，$D=3.924$，$w=v-v_p$，$b=z-10$，$S=b-w^2/(2D)$。硬约束为物理力界及 $R=-w(D+a)/D+2S\ge0$。保留软跟踪项，代价为 $a^2+\delta^2$。不另加式 (4.6) 或速度候选行。 |
| 起点 | 自选 $(v,z)=(13.90,10.025)$，$w=0.01$，$b=0.025$，$S>0$。最大推进力 $6474.6$ N 使 $R>0.03$，与最小允许松弛组成[唯一最优决策](../Examples/ACCStoppingQP.lean#L123)。 |
| 实际转移 | [保持力而允许阻力变化](../Examples/ACCStoppingFlow.lean#L31)，在 $[0,0.1]$ 有 $3.8\le a\le4$，$b\ge0.004$ 米。终点 $0.39\le w\le0.41$，$0.004\le b\le0.005$。 |
| 下一步 | $S\le0.005-0.39^2/7.848<-0.014$。利用物理制动力下界和单位质量阻力上界，[每个合法力](../Tests/Counterexamples/ACCStoppingHold.lean#L34)都满足 $R<-0.019$。松弛跟踪无法恢复硬行。 |

**边界。** 全段普通车距仍满足要求，失效的是制动距离裕度及下一次求解的可行性。保留原高阶行并取增益 $(1/2,1)$ 时，[起点要求](../Examples/ACCStoppingQP.lean#L128) $a\le-0.0025$，最大推进不合法，零力仍可同时满足两行。该反例不说明原书图 4.8 的轨迹曾到达此状态。

**补充条件。** [整段间距估计](Chapter4Coverage.md#stopping-hold)给出充分条件。相同起点下，[最优力保持 0.05 秒](../Tests/ACCStoppingHold.lean#L44)和[抵消阻力保持 0.1 秒](../Tests/ACCStoppingHold.lean#L98)均可保证后继可行。后者放弃了起点最优性。延伸至多步还需逐段满足相应条件。

<a id="acc-cost-81"></a>

## 反例 81 · 首步 QP 的唯一最优力可以严格劣于纯加速度积分最优力

**待检验的推断。** 从同一初态出发，把物理版式 (4.36) 的最优力保持一个采样周期，所得实际轨迹必定使原书第 47 页的 $\int_0^T a(t)^2\,dt$ 最小。

**结论。** [`counterexample81`](../Tests/Counterexamples/ACCCost.lean#L42)否定该推断。采用表 4.1、增益 $(1,2)$、初态 $(6,100)$、时域 $[0,0.1]$。两条执行均满足[同一组约束](../Examples/ACCCostFlow.lean#L28)。被保持的是力，实际阻力随速度变化，跟踪松弛允许随时间取值。

| 核查项 | 结果 |
| --- | --- |
| 采样点 | $(6474.6,852387/275)$ 是物理 QP 唯一最优决策。$(39.1,3240)$ 也可行。保持 $39.1$ N 时，任何初始可行松弛都使点态代价[严格较大](../Tests/ACCCost.lean#L54)。 |
| 恒速执行 | 阻力恰为 $39.1$ N。速度保持 6 m/s，车距为 $100+7.89t$，全段 $a=0$。在可行恒力中，[唯有此力](../Tests/ACCCost.lean#L74)使纯积分代价达到零。 |
| 最优推进执行 | [实际解存在](../Examples/ACCCostFlow.lean#L128)。每条解都有 $a(0)=12871/3300$ 且全段 $a\ge3.89$，故平方积分至少为 $1.51321$。 |
| 目标移项 | 两条轨迹的阻力平方移项[积分不同](../Tests/ACCCost.lean#L65)。固定状态可以消项，跨轨迹比较须计入差值。[独立下游](../integration/Downstream/IntegralDemo/CostComparison.lean#L146)另证状态移项可能逆转积分排序。 |

**适用边界。** 纯积分不含松弛惩罚、终端罚项和终端硬跟踪要求。把这些条件加入后应重新验证可行性和排序。此例没有断言原书声称了上述蕴含，也不否定既有的采样安全性、递归可行性或固定状态最优性。详见[积分比较的充要条件与充分条件](Chapter4Coverage.md#acc-cost)。

<a id="fit-82"></a>

## 反例 82 · 拟合正确、分类器行始终成立，仍可在第三次求解失败

**待检验的推断。** 原书式 (5.8)–(5.10)，印刷 57–59 / PDF 73–75。若分类样本全对、搜索从真实可行点出发并连续满足方向约束，则新参数必使 (5.3) 在整个时域可行。原书随后也指出分类误差可能导致失败。本例检验把预测当作保证时需要补充的前提。

**构造。** 取[标量系统](../Tests/Counterexamples/ParameterSearch.lean#L27) $\dot x=-1+u$，$0\le u\le 13/16$，$x(0)=2$，障碍 $b=x$。控制保持一秒，在 $t=0,1,2$ 解三次，至 $t=3$ 停止，无额外终端目标。取 $q=1$，增益 $p>0$，$V=x^2$，衰减率 $1/2$。每次最小化 $u^2+\delta^2$，硬行和软行分别为

$$
-1+px+u\ge0,\qquad 2x(-1+u)+x^2/2\le\delta .
$$

下表的两种评分均取首次行等号时的 $x$。失败行只给出已执行前缀的观测，不能作为成功记录。

| 增益 | 最优输入序列 | 采样状态至停止 | 采样评分 | 物理评分 | SP1 |
| --- | --- | --- | --- | --- | --- |
| $1/2$ | $0,1/2,3/4$ | $2,1,1/2,1/4$ | 2 | 2 | 完成 |
| $3/4$ | $0,1/4,13/16$ | $2,1,1/4,1/16$ | 1 | $4/3$ | 完成 |
| $1$ | $0,0$ | $2,1,0$ | 1 | 1 | 第三次无解 |

[最优性](../Tests/Counterexamples/ParameterSearch.lean#L87)用输入下界和零松弛证明。[两次成功执行](../Tests/Counterexamples/ParameterSearch.lean#L198)和[失败前缀](../Tests/Counterexamples/ParameterSearch.lean#L209)分别验证实际 ODE。对每个 $p\ge1$，头两次零成本迫使输入为零，恒定输入的解唯一，第三次必到 $x=0$，硬行要求 $u\ge1$。因此[排除全部最优回放](../Tests/Counterexamples/ParameterSearch.lean#L131)。换成非最优控制策略属于另一个问题。

取 $H(p)=3/2-p$，样本 $1/2,2$ 的正负标签均正确。令搜索参数 $p(s)=1/2+s/2$，$0\le s\le1$，$\beta=\mathrm{id}$。始终有 $H\ge1/2$、$\dot H+H\ge0$。终点 $p=1$ 仍被接受。见[样本检验](../Tests/Counterexamples/ParameterSearch.lean#L281)、[连续搜索](../Tests/Counterexamples/ParameterSearch.lean#L363)及[两种评分的比较](../Tests/Counterexamples/ParameterSearch.lean#L388)。

**修正。** 若只关心可评分记录，所需的[充要条件](TheoremIndex.md#learn-019)只在筛选域内且有评分的接受点上排除假阳性。若要求整条搜索路径上的每个点都成功，可用[定量覆盖](TheoremIndex.md#learn-021)证明可靠性，再用[连续传递](TheoremIndex.md#learn-037)。

<a id="retry-83"></a>

## 反例 83 · GD 回退只比较前缀评分可能接受失败参数

**待检验的推断。** 算法 1（印刷 60 / PDF 76）重新求解 GD 点后，若仍能读取一个较小的数值，单凭该数值即可更新记录。

沿用反例 82。采样模式下由两个成功点 $1/2,3/4$ 得到[前向差商](../Tests/Counterexamples/ParameterSearch.lean#L298) $(1-2)/(1/4)=-4$。物理模式中第二个点在 $t=2/3$ 已激活，其评分为 $4/3$，两种评分不可混用。方向限制为 $[-1/2,1/2]$，起点 $1/2$。[带分类行与去掉该行的两个 LP](../Tests/Counterexamples/ParameterSearch.lean#L319)都能取最优方向 $1/2$。

- 步长 1 时两分支都提出 $p=1$，前缀评分 1 小于初值 2，但第三次无解。受检版本拒绝回退更新，保留初值。
- 步长 $1/2$ 时提出 $p=3/4$，评分同为 1，三次求解和实际执行全部完成。两次运行都由[同一验收规则](../Tests/Counterexamples/ParameterSearch.lean#L338)验证。由此也可见，停止时保留可行记录不蕴含全局最优。

**适用边界。** 反例针对失败后仍比较前缀数值的实现。如果求解器在任何失败时使评分不可用，并强制拒绝此次更新，该路径已被排除。可用[评分更新判据](TheoremIndex.md#learn-036)核查实现。

<a id="overshoot-84"></a>

## 反例 84 · 起点的严格下降方向不能保证任意有限步改善

对式 (5.10)–(5.12) 作参数层检验。取 $H(p,q)=2-p$，$D(p,q)=(p-2)^2$，方向盒为 $[-1,1]^2$，$\beta=\mathrm{id}$。从 $(1,2)$ 出发，最优方向 $(1,0)$ 的真实斜率为 $-2$。步长 3 到 $(4,2)$ 时，H 从 1 变为 −2，D 从 1 升至 4。见[精确 LP 反例](../Tests/GuidedStep.lean#L61)。

这里 D 是自选光滑目标，仅检验从导数推出有限变化的逻辑。可逐时施加约束或用[严格内向条件下的短步](../Tests/GuidedStep.lean#L67)。带估计误差时需核验[真实下降所需的斜率差](TheoremIndex.md#learn-032)。

<a id="empty-85"></a>

## 反例 85 · 参数约束相对阶为一仍可能无合法方向

沿用反例 84 的积分器、方向盒和 H。其[相对阶在全空间为一](../Tests/GuidedStep.lean#L82)。在 $(4,2)$ 处 $H=-2$，分类器行要求 $-\nu_1\ge2$，但最大值只有 1。

式 (5.12) 在接受域内、H 可微、增益范围合格且方向盒含零时有[零方向见证](TheoremIndex.md#learn-022)。这个反例位于接受域外，针对不附带域限制的可行性推断。任意点可用[最大斜率判据](TheoremIndex.md#learn-023)。

<a id="robot-86"></a>

## 反例 86 · 离圆障碍仍有一米裕度，高阶初值合格但首步无解

原书第 5.1.5 节，印刷 62–63 / PDF 78–79。使用书中 $(p_1,p_2,q_1,q_2)=(0.7426,1.9745,1.9148,0.7024)$、圆心 $(32,25)$ 与安全半径 7。选取新初态 $(24,25,0,0.7426)$。速度和位置合格，$b=1$，$\psi_1=-v+p_1 b^{q_1}=0$。由[二阶行精确展开](../Examples/RobotLearning.lean#L306)及 $u_2\ge-0.5$ 得

$$
\psi_2=-u_2-1.9148\,(0.7426)^2\le -0.555925574448<0 .
$$

[初值筛选通过但硬约束冲突](../Examples/RobotLearning.lean#L316)，无论怎样改变 CLF 松弛都无法消除冲突。[同位置静止](../Examples/RobotLearning.lean#L343)时零输入可行。[原训练初态](../Examples/RobotLearning.lean#L372)的 $b=20$ 且 $\psi_1\ge145$。取目标横向偏移 0 和自选跟踪函数，验证[零输入第一段 0.1 秒最优且安全](../Tests/RobotLearning.lean#L44)，再仅改初态得到[可行性差异](../Tests/RobotLearning.lean#L79)。未断言原仿真途经这个自选状态。

第二指数 $0.7024<1$ 落在实验采样域内，超出式 (5.4) 的指数域。第二增益在任何 $[0,d)$ 上[不满足本库 K 类所需的 Lipschitz 条件](../Examples/RobotLearning.lean#L188)。仅要求 $b$ 远离零仍可使 $\psi_1=0$。对第二增益的实际自变量给出[正下界和有限上界](../Examples/RobotLearning.lean#L178)可恢复区间 Lipschitz 性，输入可行性仍要单独检查。

<a id="hold-87"></a>

## 反例 87 · 评分相同、完整 SP1 成功，保持段安全性却不同

取 [一段两秒的系统](../Tests/Online.lean#L23) $\dot x=-1+u$，$u\in[-1,1]$，$p=q=1$，$b=x$。从 $a\in[1,4]$ 出发，唯一需解的采样点有零输入、零松弛的[最优解](../Tests/Online.lean#L99)，且 $x(t)=a-t$。不要求额外终端目标。

对 $1\le a\le3$，连续首次激活在 $a-1$，故[物理评分均为 1](../Tests/Online.lean#L200)。$a>1$ 时[只查看采样点没有评分](../Tests/Online.lean#L210)。闭段安全[当且仅当 $a\ge2$](../Tests/Online.lean#L132)，而本例的行值[保持裕度当且仅当 $a\ge3$](../Tests/Online.lean#L145)。取 $a=1$ 即得到[完整 SP1 成功但越界](../Tests/Online.lean#L160)。取 $a=2$ 验证裕度条件只充分，取 $a=3$ 验证安全定理。

<a id="initial-88"></a>

## 反例 88 · 分类完全正确，末行恒成立，点态 QP 仍失去可行性

[候选系统与结论](../Tests/Counterexamples/LearnedInitial.lean#L341)检验定理 5.1 从零阶初值直接调用定理 3.2 的步骤。保留原候选的系统、初值和反馈，另选输入盒与原安全输出，使分类器的真值可独立验证。

$$
\dot x=v,\quad \dot v=-x-2v+u,\quad u\in[0,1],\quad
(x_0,v_0)=(1,-2),\quad k=0.
$$

- **原 QP**　取 $b=x-v$ 和增益 $3s$，得到[硬约束](../Tests/Counterexamples/LearnedInitial.lean#L205) $4x-u\ge0$。存在允许输入当且仅当 $x\ge0$。因此 $H=x$ 是[全域准确的单步分类器](../Tests/Counterexamples/LearnedInitial.lean#L256)。补取 $V=x^2+(x+v)^2/2$，衰减率 $1/2$，在可行点[零控制与零松弛最优](../Tests/Counterexamples/LearnedInitial.lean#L241)。
- **学习约束**　$H$ 具有相对阶 2，两级增益均为恒等函数。$\psi_1=x+v$，式 (5.21) 的[书式](../Tests/Counterexamples/LearnedInitial.lean#L141)与[递推式](../Tests/Counterexamples/LearnedInitial.lean#L134)均化为 $u\ge0$。零反馈全局 Lipschitz，在每个状态满足这条约束。但 $H(0)=1$，$\psi_1(0)=-1$。
- **失效位置**　[实际解](../Tests/Counterexamples/LearnedInitial.lean#L76)为 $x(t)=(1-t)e^{-t}$、$v(t)=(t-2)e^{-t}$。点态问题在 $t=1$ 仍可行，之后无解。取步长 $1/4$，在 $t=5/4$ 已无解，尽管此时原始安全裕度 $b=(3-2t)e^{-t}>0$。

对任意初态，零反馈给出 $x(t)=(x_0+t(x_0+v_0))e^{-t}$。若斜率 $x_0+v_0<0$，括号内终将变负。反向由完整高阶初值和逐时选控证明。Lean 验证了[所有给定全局解都保持点态可行的充要条件](../Tests/Counterexamples/LearnedInitial.lean#L300)为 $x_0\ge0$ 且 $x_0+v_0\ge0$。原 OCP 的重启可行性由反例 90 独立检验。

<a id="labels-89"></a>

## 反例 89 · 有限样本全对仍会误收两步不可行状态

[一维系统](../Tests/Counterexamples/StateLabels.lean#L25)取 $\dot x=-2+u$，$0\le u\le1$，$b=x$，单位增益，步长 $1/4$。在 $D=[1/2,2]$ 上，每个初态都能以 $u=1$ 安全执行 $1/2$ 秒，[原 OCP 可行](../Tests/Counterexamples/StateLabels.lean#L70)。单步 QP 要求 $u\ge2-x$，故阈值为 1。在可行点，所有最优首控都取 $2-x$，[下一状态](../Tests/Counterexamples/StateLabels.lean#L157)为 $3x/4$，故[两步阈值](../Tests/Counterexamples/StateLabels.lean#L178)是 $4/3$。

取 $H(x)=x-7/6$。在 $1$ 和 $3/2$ 两个训练点分别判负、判正，均正确。未采样的 $5/4$ 被严格接受，首步可行，下一状态却是 $15/16<1$，有[失败记录](../Tests/Counterexamples/StateLabels.lean#L205)且[不存在其他成功选解](../Tests/Counterexamples/StateLabels.lean#L215)。

对[任意有限样本](../Tests/Counterexamples/StateLabels.lean#L233) $s\subseteq D$，都能找到一个在 $s$ 上完全正确、在 $D$ 内另有严格假阳性的仿射分类器。将阈值放在最大负样本与 $4/3$ 之间即可，构造中还加入 1 以处理没有负样本的情形。这否定了从拟合结果直接推出全域准确的推断，没有假设定理 5.1 的全域精度前提成立。

固定两次决策时，该障碍在 $D$ 上[非规则](../Tests/Counterexamples/StateLabels.lean#L197)。改用 $[1/2,3/4]$ 则[全部失败且规则](../Tests/Counterexamples/StateLabels.lean#L256)。因此规则性必须注明比较域，推出全部成功还需要一次成功见证。

<a id="ocp-90"></a>

## 反例 90 · 真实 OCP 全域准确分类与固定时长重启失败

[完整命题](../Tests/Counterexamples/FeasibilityOCP.lean#L473)按定义 5.2 的固定时长解释检验定理 5.1。对每个到达状态替换原 OCP 的初态，重新要求一秒可行。取

$$
\dot q=-q-e^v,\quad \dot v=u,\quad -2\le u\le0,\quad
c=1-e^{-1},\quad b(q,v)=q+c e^v,\quad H(q,v)=q .
$$

**第一步，求出真实可行域。** 对任意允许的状态和输入，令 $W(t)=e^t q(t)+(e^t-1)e^{v(t)}$。有

$$
W'(t)=(e^t-1)e^{v(t)}u(t)\le0,\qquad
e\, b(q(1),v(1))=W(1)\le W(0)=q_0 .
$$

[终点界](../Tests/Counterexamples/FeasibilityOCP.lean#L78)证明 $q_0\ge0$ 必要。若 $q_0\ge0$，用[零输入轨迹](../Tests/Counterexamples/FeasibilityOCP.lean#L116)可保持整个首段安全。这给出[固定时长 OCP 的精确可行域](../Tests/Counterexamples/FeasibilityOCP.lean#L138)。原安全输出取一阶增益 $s/c$ 时，式 (5.3) 硬行化为 $(1/c-1)q+c e^v u\ge0$，故[点态 QP 的可行域](../Tests/Counterexamples/FeasibilityOCP.lean#L202)也恰为 $\{q\ge0\}$。原安全输出的行在整个安全集上不保证有允许输入。

**第二步，核验控制器。** 学习输出 $H$ 的[相对阶为二](../Tests/Counterexamples/FeasibilityOCP.lean#L258)，取 $\alpha_1(s)=2s,\ \alpha_2(s)=s$。第一层 $\psi_1=q-e^v$。末行 $-e^v(u+2)\ge0$ 和输入盒只允许[恒定输入 $u=-2$](../Tests/Counterexamples/FeasibilityOCP.lean#L314)。该反馈全局 Lipschitz，闭环[前向完备](../Tests/Counterexamples/FeasibilityOCP.lean#L398)，逐时满足式 (5.21)。

**第三步，对照两个时域。** 从 $(1/2,0)$ 出发，$H(0)>0$ 但 $\psi_1(0)=-1/2$。有 $v(t)=-2t$、$q(t)=e^{-2t}-e^{-t}/2$。施加 $-2$ 后，[首个时域内原 OCP 的全部硬约束成立](../Tests/Counterexamples/FeasibilityOCP.lean#L442)，然而 $q(1)=e^{-2}-e^{-1}/2<0$，不能从此处再求得一秒可行轨迹。由此[否定所有可行初态都能保持可行](../Tests/Counterexamples/FeasibilityOCP.lean#L463)。没有要求 $-2$ 同时是原 QP 或原 OCP 的最优输入，也未假设它满足原 QP 的每一行。此处检验原文对满足学习约束的任意 Lipschitz 控制器的量词。

**修正与必要性。** 任意初态的显式解满足 $e^t q(t)=q_0-e^{v_0}+e^{v_0-t}$。故沿该解一切时刻均能重启[当且仅当](../Tests/Counterexamples/FeasibilityOCP.lean#L408) $q_0\ge e^{v_0}$。正例 $(1,0)$ 位于这个非空高阶域的边界。[独立调用测试](../Tests/CertifiedRegion.lean#L18)另证所有从此域出发的给定全局解都保持在此域内。遗漏层在该模型中确有必要。

<a id="joint-91"></a>

## 反例 91 · 每个障碍的状态标签都精确，共同决策仍可能不存在

取 $\dot x=-1+u,\ \dot y=-1-u$，$u\in[-1,1]$，两个安全输出和分类器分别取 $x,y$，均为单位增益一阶条件。[两条硬行](../Tests/Counterexamples/JointLabels.lean#L50)分别要求 $u\ge1-x$ 和 $u\le y-1$。[各自单步标签](../Tests/Counterexamples/JointLabels.lean#L61)在全平面上分别等价于 $x\ge0$ 和 $y\ge0$。在第一象限内，[联合可行当且仅当](../Tests/Counterexamples/JointLabels.lean#L78) $x+y\ge2$。

在[原点](../Tests/Counterexamples/JointLabels.lean#L99)两个分类器都接受，但必须分别取 $1$ 和 $-1$，没有共同输入。在[点 $(1,1)$](../Tests/Counterexamples/JointLabels.lean#L111)则可以取零。该例检验从逐项判定到联合判定的缺口，不满足定理要求的共同控制器前提，不能据此否定补充该前提的版本。

<a id="augmented-92"></a>

## 反例 92 · 精确可行域与严格高阶初值不能保证式 (5.22) 可行

**要检验的推断。** 固定同一状态，已知原 OCP、式 (5.3) 和学习约束各自有解，学习分类完全准确，初始各层严格为正。能否直接断言加入学习行的式 (5.22) 仍有解？下面两个模型都给出否定答案。它们检验同一个推断，按一个编号登记。原书的定理 5.1 讨论给定控制器下的可行性保持，未证明该控制器同时满足两组硬行。

### 92a · 原障碍一阶，学习输出二阶

沿用[反例 90](#ocp-90)的系统 $\dot q=-q-e^v,\ \dot v=u\in[-2,0]$。令 $c=1-e^{-1}$，$b=q+ce^v$，$H=q$。重启一秒的原 OCP 和式 (5.3) 的可行域均为 $q\ge0$。学习初值还需 $\psi_1=q-e^v\ge0$。两组硬行分别要求

$$
(1/c-1)q+c e^v u\ge0,\qquad -e^v(u+2)\ge0.
$$

输入盒和第二行强制 $u=-2$。代入第一行并利用 $0<c<1$ 得到[全域充要条件](../Tests/Counterexamples/AugmentedQP.lean#L116)

$$
\mathrm{Feasible}_{5.22}(q,v)\ \Longleftrightarrow\
q\ge\kappa e^v,\qquad
\kappa=\frac{2c^2}{1-c}=\frac{2(e-1)^2}{e},\quad \frac32<\kappa<3 .
$$

在[严格内点 $(3/2,0)$](../Tests/Counterexamples/AugmentedQP.lean#L135)，$\psi_1=1/2$。原最优对为 $(0,0)$，学习行单独允许 $-2$。后者代入原行得到 $(1/c-1)(3/2-\kappa)<0$。增加 CLF 松弛不会改变这一负值。沿 $-2$ 的实际轨迹甚至始终能重启原 OCP。

**修正与正例。** [边界 $(\kappa,0)$ 与内点 $(3,0)$](../Tests/Counterexamples/AugmentedQP.lean#L190)分别使原行在 $-2$ 处取零和正值。两个点的增广最优对都是 $(-2,0)$，代价由 0 升至 4。[一般最优对](../Tests/Counterexamples/AugmentedQP.lean#L163)每次按当前 CLF 残差重算最佳松弛。由 $q(t)/e^{v(t)}=1+(q_0/e^{v_0}-1)e^t$ 及 $\kappa>1$，精确阈值在保持段内不丢失。[任意实际保持段](../Tests/Counterexamples/AugmentedQP.lean#L232)上逐时存在新的最优对，且原安全严格成立。[采样执行](../Tests/Counterexamples/AugmentedQP.lean#L257)从零时刻开始，可按任意严格递增采样网格连续执行任意多步。若网格有有限时间累积，覆盖整个时间半轴还需单独处理。

### 92b · 两个输出均为一阶的补充核查

[同阶模型](../Tests/Counterexamples/EqualOrderQP.lean#L78)使用欧氏输入 $(u,w)\in[-2,0]\times[-1,0]$，二次努力代价和单位增益。取

$$
\dot q=u,\quad
\dot v=-1-\frac{4(2q-1)}{1+q^2}-2u+w,\qquad
b=q,\quad H=q e^v .
$$

[两者的相对阶](../Tests/Counterexamples/EqualOrderQP.lean#L99)均为一，$L_gH=e^v(1-2q,q)$ 不会整体消失。安全域、[原 OCP 可行域](../Tests/Counterexamples/EqualOrderQP.lean#L258)、[原 QP 可行域](../Tests/Counterexamples/EqualOrderQP.lean#L173)和学习接受域均为 $q\ge0$。令 $r(q)=4q/(1+q^2)$，消去正因子 $e^v$ 后两行化为

$$
q+u\ge0,\qquad (1-2q)(u+r(q))+qw\ge0 .
$$

在 $q\ge0$ 上第一行可取零输入，第二行可取 $(-r(q),0)$。在[点 $(1,0)$](../Tests/Counterexamples/EqualOrderQP.lean#L281)前者要求 $u\ge-1$，后者要求 $u\le w-2\le-2$。更一般地，[精确增广可行域](../Tests/Counterexamples/EqualOrderQP.lean#L210)是 $q\ge0$ 且 $(q\le1/2\ \lor\ q^2\ge3)$。因此整条开带 $1/2<q<\sqrt3$ 都会丢失，两个边界仍有解。

把旧学习函数 $q$ 替换成 $q e^v$，全域接受集不变。[同一状态的三次实际标记](../Tests/AugmentedQP.lean#L46)依次为原 QP 的 $+1$、旧增广 QP 的 $+1$ 和新增广 QP 的 $-1$。应对[共同输入集](TheoremIndex.md#learn-074)进行核查。比较两轮时，[保留旧学习输入](TheoremIndex.md#learn-096)是充分条件，单独保持分类符号不够。

<a id="accuracy-93"></a>

## 反例 93 · 训练全对，固定测试集准确率仍可下降

[预训练批次](../Tests/Counterexamples/FeedbackTraining.lean#L57)编号为 4–7，未使用后续四点。后续批次编号 0–3 的标签依次为 $-1,+1,-1,+1$，取 0、1 训练并固定 2、3 测试。旧模型全部预测为正。新模型仅在 0、3 预测为负。[更新轮](../Tests/Counterexamples/FeedbackTraining.lean#L70)满足图 5.5 的筛选和替换关系，训练准确率为 1，测试准确率从 $1/2$ 降到 0，测试集上的预测不可行子集从空集扩大到 $\{3\}$。

本例使用固定抽象标签，检查流程本身能推出什么。训练与测试各两条，替换轮两组都含正负标签。等量和编号互斥仅是划分条件，未建模概率无偏性。固定相同标签时，[保持原来判对的点](TheoremIndex.md#learn-086)可保证准确率不降。[保留原先接受的点](TheoremIndex.md#learn-087)刻画预测不可行域不扩大的条件。二者与真实增广可行性的关系另见反例 92b。

<a id="stopping-94"></a>

## 反例 94 · 筛选可使失败率归零，严格停止也可能永远不触发

沿用四点固定标签，每点调用一次，阈值 $\varepsilon=1/2$。首轮失败率 $2/4$ 恰等于阈值，继续训练。取 1、3 训练并保留 0、2 测试。两个学习结果都拟合训练行。

- [提前停止](../Tests/Counterexamples/FeedbackTraining.lean#L94)时，下一轮初筛剔除 0、2，只留下 1、3。保留集失败率为零，原抽样池没有变化，被剔除点的原失败也未消失。
- [永不停止](../Tests/Counterexamples/FeedbackTraining.lean#L118)时，每轮都用全接受模型，所有轮次合法，失败率一直等于阈值，始终不满足严格小于。

筛选后的比例描述条件样本。记录抽样池、剔除数、实际调用数和独立评估标签，才能解释跨轮变化。可用[未停轮失败数严格下降](TheoremIndex.md#learn-091)证明有限停止。该假设需要另证。若人为限制迭代次数，达到上限应与合格停止分别记录。

<a id="distant-95"></a>

## 反例 95 · 有限样本全对和全局 Lipschitz 界仍允许远处误判

取 $\dot p=a-p+u,\ \dot v=-v,\ 0\le u\le1$，障碍输出 $p-(c+2)$，增益为 $2s$。[原单步 QP](../Tests/Counterexamples/Generalization.lean#L68) 可行当且仅当 $p+a\ge2c+3$。取 $a=c=0$。任给有限样本，选择 $R\ge3$ 不小于所有样本的第一坐标，令

$$
H(p,v)=\min(p-3,R-p).
$$

[Lean 证明](../Tests/Counterexamples/Generalization.lean#L84)该分数全局 1-Lipschitz，拟合全部样本，但把所有 $p>R$ 的可行状态判成负类。此处分数仅用于分类，不假定折点可微。若要把结论推广到一个指定域，可以补充[覆盖与分数裕量](TheoremIndex.md#learn-097)。若要排除假阳性，须另用[物理行证据](TheoremIndex.md#learn-100)。

<a id="transfer-96"></a>

## 反例 96 · 同类障碍的相对特征相同，真实单步标签相反

仍取 $a=0$，仅将障碍参数和位置从 $(c,p,v)=(0,4,0)$ 改成 $(2,6,0)$。两处相对特征 $(p-c,v)$ 都为 $(4,0)$，安全输出都为 2。然而前者满足 $4\ge3$，后者不满足 $6\ge7$。[因此不存在一个相对分数同时拟合这两个标签](../Tests/Counterexamples/Generalization.lean#L108)。这里的动力学含有绝对位置项 $-p$。

[正例](../Tests/Generalization.lean#L52)把 $a$ 也同步平移，核验时钟、向量场和完整点问题的对应关系。[迁移定理](TheoremIndex.md#learn-105)在此条件下把相对分数与多步路径真值一起迁移。对多个障碍，还须检查同一个允许输入满足全部约束。

<a id="horizon-97"></a>

## 反例 97 · 物理可行且首步最优可行，第二次 QP 仍无解

**统一设置。** 反例 97–101 使用第 5.2.6 节的[四维模型与项目参数](Chapter5Coverage.md#composite)。固定两个半径 7 的避障约束、单位线性增益、周期 $0.1$ 秒、最小平方和代价。记 $z(x,v)=(x,28,0,v)$，决策为转向角速度 $\omega$、纵向加速度 $a$ 和 CLF 松弛量 $\delta$。在 $x\le15$ 的这条接近线上，近圆盘的末级硬约束为

$$
R=15-x-2v-a\ge0,\qquad -0.5\le a\le0.5.
$$

**候选初态。** $z(12.5,1.5)$ 的近端净空为 $2.5$，一阶初值为 $1$，两个圆盘的[所有起始层均通过](../Tests/Counterexamples/RobotHorizon.lean#L56)。此时必须 $a\le-0.5$。取 $a=-0.5$、$\omega=\delta=0$ 同时满足远端行和软行。由于代价为 $\omega^2+a^2+\delta^2$，这是[唯一最优决策](../Tests/Counterexamples/RobotHorizon.lean#L106)。

第一段真实解为 $x(t)=12.5+1.5t-t^2/4$、$v(t)=1.5-t/2$。由[首段唯一性](../Tests/Counterexamples/RobotHorizon.lean#L164)，改变求解器的最优解选择无法改变末态。$t=0.1$ 时有

$$
x_1=\frac{5059}{400},\quad v_1=\frac{29}{20},\quad
b_1=\frac{941}{400},\qquad
\max_{u\in U}R=15-x_1-2v_1+\tfrac12=-\frac{19}{400}.
$$

[最大值在允许制动端点取得](../Tests/Counterexamples/RobotHorizon.lean#L139)。因此[第二次无解](../Tests/Counterexamples/RobotHorizon.lean#L179)，任意更长的正回放也不存在。这里的失败由硬行推出，增大 CLF 松弛量没有帮助。

**物理可行性对照。** 在 $[0,2.5]$ 秒取 $a=-1/2$，接着一秒按 $a=(t-3.5)/2$ 连续释放制动，之后停车。首段与[最优执行完全一致](../Tests/RobotComposite.lean#L70)。该轨迹在六秒内满足输入与状态约束，两盘[最小净空](../Examples/RobotDiskOCP.lean#L157)为 $11/48$ 米。在第二次判定失败时，[物理轨迹仍然安全](../Tests/RobotComposite.lean#L90)。换到 $z(1,1.5)$ 则能按零输入匀速通过全部 60 次判定，且连续安全。两个起点的[深度比较](../Tests/RobotComposite.lean#L59)只在深度 1 给出相同标签。

**加强版 · 正好跨过 60 步。** 保持同一组参数，改从 $z(3.9,1.5)$ 出发。令 $i$ 从 0 开始计数。第 $0$ 至 $54$ 个时刻均选零输入。在 $i=54$ 有 $x=12$。从 $i=55$ 到 $59$，近端行迫使制动。这五步均有 $v\le1.5$，最小 CLF 松弛量为 $2(v-1.5)a+10(v-1.5)^2$。更强制动不会降低所需的松弛量，只有 $v<1.5$ 时才严格增加。在 $i=55$，$(x,v)=(12.15,1.5)$，取 $a=-0.15$ 或 $a=-0.5$ 时最小松弛量均为零，对应的加速度平方代价分别为 $0.0225$ 和 $0.25$。[唯一最优加速度](../Examples/RobotDiskPolicy.lean)为 $a_i=15-x_i-2v_i$，转向为零。按[恒加速度精确解](../Examples/RobotDiskHold.lean)更新

$$
x_{i+1}=x_i+v_i/10+a_i/200,\qquad v_{i+1}=v_i+a_i/10.
$$

| 时刻编号 $i$ | $x_i$ | $v_i$ | 硬行给出的加速度上界 |
| --- | ---: | ---: | ---: |
| 55 | 12.15 | 1.5 | −0.15 |
| 56 | 12.29925 | 1.485 | −0.26925 |
| 57 | 12.44640375 | 1.458075 | −0.36255375 |
| 58 | 12.59039848125 | 1.421819625 | −0.43403773125 |
| 59 | 12.73041025509375 | 1.378415851875 | −0.48724195884375 |
| 60 | 12.86581563048703125 | 1.329691655990625 | −0.52519894246828125 |

[拼接证明](../Examples/RobotDiskPrefix.lean)同时给出真实最优保持解存在性和任意最优选择的终点唯一性。以上均为精确小数。[所有 60 段都安全](../Tests/Counterexamples/RobotDeadline.lean#L115)，但在 $t=6$ 秒第 61 次调用时，最大残差恰为 $-0.02519894246828125$。对每个 $n>0$，[判定成功当且仅当 $n\le60$](../Tests/Counterexamples/RobotDeadline.lean#L138)。[同一试验](../Tests/Counterexamples/RobotDeadline.lean#L143)按深度 60 给正标签，按深度 61 给负标签。

**补充条件。** 若要延长判定窗口，须先给出最后一次的最优输入和保持解，再在新状态检验共同输入。若要持续重启，可另证执行后继仍在有解域内且真实保持段可以延拓。终点位于安全集只解决了状态约束。

<a id="tangent-98"></a>

## 反例 98 · 离开圆心仍可能失去二阶相对阶

对任一圆盘圆心 $(c_x,c_y)$，取静止状态 $(c_x,c_y+7,0,0)$。机器人正对水平方向，与该圆相切。另一圆盘的安全距离和速度界也成立。此处径向分量 $N=0$、速度 $v=0$，所以二阶输入行 $(vK,N)$ 为零。由于 $b=0$，该盘末级残差对所有输入都为零。[两处构造](../Examples/RobotDiskRows.lean#L254)同时否定[在整个安全集上的统一二阶相对阶](../Examples/RobotDiskRows.lean#L273)。

**修正。** 在避开该圆心的非空域上，二阶相对阶[恰好要求](../Examples/RobotDiskRows.lean#L231)每个点都有 $v\ne0$ 或 $N\ne0$。两盘共同使用时逐盘检验。仍可直接计算退化点的残差，但不能在该点调用要求非零输入行的定理。

<a id="projection-99"></a>

## 反例 99 · 平面图上相同的位置具有相反的单步标签

[首步判据](../Tests/RobotDiskTable.lean#L99)在 $x\le15$、$0\le v\le2$ 的接近线上为 $2v\le15-x+0.5$。取 $x=12.5$，右端为 3。$v=1$ 和 $v=2$ 都通过原高阶初筛，但前者有解，后者无解。两点的平面位置和航向相同。[不存在只看位置的精确分类器](../Tests/RobotDiskTable.lean#L131)能覆盖整个初筛域。

**适用范围。** 这是单步标签的结论。原书图 5.6 已说明用二维图展示四维样本。图上点的重叠不能证明原分类器丢弃速度。若要降维，须检查[同一特征对应的标签一致](Chapter5Coverage.md#state-labels)。

<a id="stationary-100"></a>

## 反例 100 · 所有最优回放都静止，但目标在物理上可达

初态 $z(15,0)$ 通过初筛。近端行要求 $a\le0$，软行要求 $\delta\ge22.5-3a$。[精确可行域](../Examples/RobotDiskStop.lean#L45)和[唯一最优决策](../Examples/RobotDiskStop.lean#L85)给出 $(0,0,22.5)$。向量场为零。每次求解都能成功，闭区间上[任意最优保持轨迹](../Tests/Counterexamples/RobotStationary.lean#L42)始终距目标 $(45,28)$ 横向相差 30 米。

取 $\omega=0.2$、$a=0$，松弛量不变。这个[可行的起始转向](../Tests/Counterexamples/RobotStationary.lean#L51)仅多付 $1/25$。另有一条[十二段安全路线](../Examples/RobotDiskDetour.lean#L124)，途经 $(15,40)$ 和 $(45,40)$，在 $39+15\pi/2$ 秒后到达目标并停车。各段满足输入、速度、两盘净空和真实动力学，在接点匹配完整状态，允许输入切换。未要求绕行的每步都满足该 QP。[比较窗口覆盖完整绕行时长](../Tests/Counterexamples/RobotStationary.lean#L64)，因此结论不依赖六秒时域太短。

**补充条件。** 若学习行继续允许平衡输入，[静止性仍保持](TheoremIndex.md#learn-112)。排除平衡输入后仍须证明替代方案可行且确有进展。一种充分条件是[目标外逐步下降及时间预算](TheoremIndex.md#learn-116)。

<a id="conservative-101"></a>

## 反例 101 · 拟合两个 60 步标签却提高代价或使增广 QP 无解

为整个复合障碍构造 $H_k=1.5-v-k(x-1)$，使用一阶单位增益。每个 $k>0$ 都能[精确拟合反例 97 的两个起点](../Tests/Counterexamples/RobotLearning.lean#L23)。在正样本 $z(1,1.5)$，$H_k=0$ 且通过一阶初筛。然而学习行要求 $a\le-1.5k$。在 $k\ge0$ 下，[共同输入存在当且仅当 $k\le1/3$](../Examples/RobotDiskLearning.lean#L92)。

- $k=1/4$ 时，[首步最优代价从 0 上升到 $9/64$](../Tests/Counterexamples/RobotLearning.lean#L49)，加速度为 $-3/8$。
- $k=1/2$ 时，加速度必须不大于 $-3/4$，违反输入界。[增广问题无解](../Tests/Counterexamples/RobotLearning.lean#L40)。
- $k=0$ 时，[原巡航的 60 段最优控制与连续安全性均保留](../Tests/Counterexamples/RobotLearning.lean#L79)，但两点的分类不再都正确。
- $k=1/10$ 时，加入反例 100 的静止点后[三个标签都正确，最优回放仍静止](../Tests/Counterexamples/RobotLearning.lean#L88)。

**适用范围。** 这些分数用于检验推论。代价比较固定同一时刻、状态和目标函数，只涉及当次 QP。保留整条原轨迹的[充要条件](TheoremIndex.md#learn-110)是沿原轨迹逐步检查同一输入满足学习行。[反例 115](#cap-115)另证在同一六秒时域内，$k=1/4$ 会严格减少行程并增加加速度平方加权和。某次 SVM 训练的表现还需另外验证。

<a id="choice-102"></a>

## 反例 102 · 同一初态、同一代价和时钟，不同最优回放产生相反标签

**问题。** 第 5 章初审 P1-01 检验一个额外推断。若某条最优回放遇到无解点，能否排除同一初态的所有正路径？[原有互斥定理](TheoremIndex.md#learn-047)只比较同一条试验。

**模型。** 沿用反例 89 的标量动力学，令 $x'=-2+a$，增加不影响状态的输入 $w$。取 $1≤w≤2$，$0≤a≤1$，初态 $5/4$，步长 $1/4$，$b=x$，单位增益，$V=x^2$，衰减率 $1/2$。在 [Online 实例](../Tests/Counterexamples/ReplayAmbiguity.lean#L25) 中使用 Lean 的实数对最大范数，代价为 $\max(w^2,a^2)+δ^2$。由于 $w≥1≥a≥0$，在输入盒内代价恒为 $w^2+δ^2$。该例利用通用径向代价在最优集合上的平坦方向，不能推广到严格凸目标下的凸 QP。

硬行为 $-2+x+a≥0$，[存在允许输入恰需](../Tests/Counterexamples/ReplayAmbiguity.lean#L57) $x≥1$。起点允许 $3/4≤a≤1$，此时零松弛已满足软行。达到代价下界 1 当且仅当 $w=1$ 且 $δ=0$，得到[完整最优集合](../Tests/Counterexamples/ReplayAmbiguity.lean#L103)。保持后 $x_1=5/4+(-2+a)/4$，在这个最优集合中[第二次可行恰需 a=1](../Tests/Counterexamples/ReplayAmbiguity.lean#L150)。

| 首控 $(w,a)$ | 第一段末态 | 第二次最大硬行余量 | 深度 2 的符号与调用数 | 显式查询深度 3 |
| --- | ---: | ---: | --- | --- |
| $(1,3/4)$ | $15/16$ | $-1/16$ | 负，2 次 | 负，2 次 |
| $(1,1)$ | $1$ | $0$ | 正，2 次 | 再用同一最优输入到 $3/4$，负，3 次 |

[两种记录与正路径](../Tests/Counterexamples/ReplayAmbiguity.lean#L174)同时存在。[同批两个标识](../Tests/Counterexamples/ReplayAmbiguity.lean#L205)甚至可以记录同一状态的相反符号。[深度 3 的两条负记录](../Tests/Counterexamples/ReplayAmbiguity.lean#L233)显示相同符号也不能确定调用数。这里显式改变查询深度，实例的在线步数仍为 2。

**修正与边界。** 可保留存在正路径的语义，或预先指定所有样本共用的最优选解规则。[不同固定规则](../Tests/ReplayChoice.lean#L48)各自产生唯一但相反的判定。在可达前缀上证明最优物理输入唯一，即可从一条负记录排除所有正路径。反过来，若要从不存在正路径推出一定有负记录，还应保证[判定存在](Chapter5Coverage.md#replay-choice)。控制分量唯一已足够，即使[零罚权下松弛量不唯一](../Tests/ReplayChoice.lean#L95)。

**没有记录的两种情形。** 首例复用反例 49，点问题总有最优决策，但常输入解无法覆盖首段至 $π/2$ 的闭端点。次例有全部常输入解，取严格递增但不连续的 $C(d)=d+\mathbf{1}_{d≥1}$，首个点问题可行却取不到极小值。二者都在深度 1 判正，在任何大于 1 的深度[不产生任一符号](../Tests/ReplayMissing.lean#L61)的[有效记录](../Tests/ReplayMissing.lean#L178)。它们是本项边界测试，不另设编号。

<a id="depth-103"></a>

## 反例 103 · 规则障碍允许一次采样，整个子域却都被误收

**来源与命题。** 第 5 章初审 P1-02（报告第 10 页），涉及定义 5.1 与 §5.2.3。反驳的推断是“在物理可行的非空域上，若完整判定不随初态改变，则查一次就与查完整窗口等价”。[反例 89](../Tests/Counterexamples/StateLabels.lean#L215)研究有限样本拟合，本项仅收窄其比较域，不需要分类器。[反例 102](#choice-102)涉及选解差异，本项对所有首步最优解都成立。

**参数。** 取[同一系统](../Tests/Counterexamples/StateLabels.lean#L25) $\dot x=-2+u$，$0\le u\le1$，障碍输出 $b=x$，单位线性增益。取 $V=x^2$，衰减率 $1/2$，代价 $u^2+\delta^2$。采样周期 $1/4$ 秒，$N=2$，[比较域](../Tests/Counterexamples/RegularDepth.lean#L23) $D=[1,5/4]$。

1. **物理可行。** 取常输入 $u=1$，轨迹 $x(t)=x-t$ 在半秒内始终非负。[逐点 OCP 见证](../Tests/Counterexamples/RegularDepth.lean#L31)覆盖两个端点。
2. **首步通过。** 硬约束为 $-2+x+u\ge0$。域内每点都满足 $x\ge1$，故 $u=2-x$ 在输入盒内，$\delta=0$ 已满足软行。这对决策[达到最优](../Tests/Counterexamples/StateLabels.lean#L114)。任意最优输入也必须取到该下界，否则平方代价严格更大。
3. **第二次必败。** [任一最优保持](../Tests/Counterexamples/StateLabels.lean#L157)到达 $x_1=3x/4$。此时即使取最大输入 $1$，硬行的[最大余量](../Tests/Counterexamples/RegularDepth.lean#L43)也只有
   $$\max_{0\le u\le1}(-2+x_1+u)=3x/4-1\le -1/16<0.$$
   因而[所有最优保持首段](../Tests/Counterexamples/RegularDepth.lean#L55)都到达不可行点。[同一条试验](../Tests/Counterexamples/RegularDepth.lean#L62)给出[两种记录](../Tests/Counterexamples/RegularDepth.lean#L70)，分别为 $(+1,1)$ 与 $(-1,2)$，二元组按符号、调用次数排列。
4. **规则性与误判。** 两次判定在域内恒假，因此[规则性](../Tests/Counterexamples/RegularDepth.lean#L77)成立，[允许一次采样](../Tests/Counterexamples/RegularDepth.lean#L81)。然而一次判定恒真。[全域假阳性](../Tests/Counterexamples/RegularDepth.lean#L85)给出[单步不可靠](../Tests/Counterexamples/RegularDepth.lean#L92)的独立证明。该现象无需假设求解器出错、取优失败或回放无法延拓。

**修正。** 对同一孤立障碍与规则域，另证至少一个完整正见证，或全域首步均失败。两者的析取就是[充要条件](TheoremIndex.md#learn-135)。原比较域 $[1/2,2]$ 内[精确误收区间](../Tests/RegularDepth.lean#L73)为 $[1,4/3)$，首先满足一步阈值的 $1$ 被误收，两步阈值 $4/3$ 已通过。见[三组区间对照](Chapter5Coverage.md#regular-depth)。

<a id="rate-104"></a>

## 反例 104 · 反馈训练首轮达到停止阈值，保留样本仍全部失败

**所检验的推断。** 图 5.5 按原书不可行率 $r$ 严格达标，能否保证同一阈值下的保留样本失败率 $f$ 也达标，并能取得一个已训练模型？两条推断均可失败。本项沿用[反例 97 的加强版](../Tests/Counterexamples/RobotDeadline.lean#L143)的实际双圆盘 QP，独立检验统计分母与首停语义。原书以每次求解计数的定义保持不变。

**真实回放。** 固定双圆盘、两条障碍行、输入盒、目标函数、增益和 $0.1$ 秒采样周期。初始航向沿横轴、速度为 $1.5$。两个起点均通过[物理安全](../Tests/Counterexamples/RobotStopping.lean#L32)和[高阶初筛](../Tests/Counterexamples/RobotStopping.lean#L40)。调用序号从 1 开始，首个 QP 在 $t=0$ 求解。

1. 取 $x_0=3.9$。60 个最优保持段到达安全终点。第 61 次调用在 $t=6$ 失败，给出[真实负记录](../Tests/Counterexamples/RobotStopping.lean#L58)。
2. 原轨迹的首个最优保持段使用零输入，终点为 $3.9+1.5\times0.1=4.05$，速度不变。[首段终点](../Tests/Counterexamples/RobotStopping.lean#L45)作为新初态。由[可行集不变](../Tests/Counterexamples/RobotStopping.lean#L63)与[代价不变](../Tests/Counterexamples/RobotStopping.lean#L74)得到[最优性随时间平移保持](../Tests/Counterexamples/RobotStopping.lean#L84)，[删去首段](../Tests/Counterexamples/RobotStopping.lean#L119)可得到 59 个最优保持段。反过来，任一这样的回放均可拼回首段，故[末状态唯一](../Tests/Counterexamples/RobotStopping.lean#L166)。
3. 新轨迹在 $[0,5.9]$ 上[连续安全](../Tests/Counterexamples/RobotStopping.lean#L175)。在共同终点，原问题中 `j = false` 对应的障碍行在输入盒上的[最大余量](../Tests/Counterexamples/RobotDeadline.lean#L121)为 $-0.02519894246828125$。因此新轨迹[第 60 次首次失败](../Tests/Counterexamples/RobotStopping.lean#L186)，[任意正深度判定通过当且仅当深度不超过 59](../Tests/Counterexamples/RobotStopping.lean#L189)。无解发生在决策点，没有据此推断已经碰撞。

**首轮停止。** 在[通用协议](../Tests/Counterexamples/StoppingRate.lean#L28)中同时检查两个圆盘。每次联合 QP 求解计一次。取项目检验阈值 $\varepsilon=\delta=1/50$，首轮模型为空。两个算例各抽一个样本，无退样，均有[完整计数](../Tests/Counterexamples/StoppingRate.lean#L104)。

| 起点 | 深度 $H$ | 保留 $N$ | 失败 $F$ | 调用 $Q$ | 原书比例 $r$ | 样本率 $f$ | 原规则 | 按 $\delta/H$ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| [3.9](../Tests/Counterexamples/StoppingRate.lean#L110) | 61 | 1 | 1 | 61 | $1/61$ | 100% | 首停 | 不停 |
| [4.05](../Tests/Counterexamples/StoppingRate.lean#L113) | 60 | 1 | 1 | 60 | $1/60$ | 100% | 首停 | 不停 |

两批均有 $f=Hr=1$，达到未截断上界。[首停证据](../Tests/Counterexamples/StoppingRate.lean#L47)同时包含合法回放、严格停止、样本目标失败以及 `Run ... 0`。首轮已停止，无需分割数据或重新训练，当前模型仍为 `none`。这与[反例 94](#stopping-94)中由筛选排除失败样本的机制不同。

**批次大小。** [重复组证明](../Tests/Counterexamples/StoppingRate.lean#L64)允许任意非空有限编号集。每个编号重复同一个合法起点，$F=N$、$Q=HN$。只要有深度 $H>50$ 的末次失败记录，便可得到 $r=1/H<1/50$ 且 $f=1$。没有假设重复状态的抽样概率，也没有断言不同初态全部失败。

**修正。** 预先固定深度时，可要求 $r<\delta/H$。已有当批计数时，可精确检查 $r<\delta N/Q$。要求训练模型的调用还须验证首停前至少更新一次。见[证明与条件](Chapter5Coverage.md#stopping-rate)、[模型存在性](TheoremIndex.md#learn-153)及[独立下游](LibraryUsage.md#stopping-rate)。

<a id="hold-105"></a>

## 反例 105 · 当前增广 QP 有唯一最优解，保持后越界且后继不可行

**对应问题。** 第 5 章审查报告第 12 页，P1-04。式 (5.22) 在采样点上优化。即使初态通过物理与学习两类筛选，且学习核心的每个状态都有共同输入，当前最优输入也未必能安全保持一个采样周期。本例检验从静态点值到实际执行的推论。[LEARN-081](TheoremIndex.md#learn-081) 要求学习行在沿解的整个保持段上成立，此处该假设失效。

**构造。** [一阶积分器](../Tests/Counterexamples/AugmentedHold.lean#L26)满足 $\dot x=u$，$-1\le u\le 1$，物理和学习障碍均为 $x$，增益均为 $25x$。学习核心为 $x\ge 0$，其中 $u=0$ 是[静态共同见证](../Tests/Counterexamples/AugmentedHold.lean#L134)。取 $V(x)=12.5x^2$，衰减率 100，松弛罚权 1。两行残差在本例相同。代入[增广约束](../Tests/Counterexamples/AugmentedHold.lean#L174)和[代价](../Tests/Counterexamples/AugmentedHold.lean#L186)得

$$
\min_{u,\delta} u^2+\delta^2,\qquad
-1\le u\le 1,\quad u+25x\ge 0,\quad \delta\ge 25xu+1250x^2.
$$

**最优与执行。** $x_0=0.04$ 时 $\delta\ge u+2\ge 1$。故目标至少为 $u^2+(u+2)^2=2+2(u+1)^2$，仅在 $(-1,1)$ 取到 2。Lean 先证明[一般目标差界](../Tests/Counterexamples/AugmentedHold.lean#L195)，再验证[起点唯一最优与双重筛选](../Tests/Counterexamples/AugmentedHold.lean#L242)。[每条最优单段执行](../Tests/Counterexamples/AugmentedHold.lean#L260)均有 $x(t)=0.04-t$。保持 $u=-1$ 后，[两行残差](../Tests/Counterexamples/AugmentedHold.lean#L272)均为 $-25t$，在任意正时刻严格为负。

| 检验对象 | 对任意 $\Delta>0$ 的精确结果 |
| --- | --- |
| [物理安全](../Tests/Counterexamples/AugmentedHold.lean#L284)与[核心隶属](../Tests/Counterexamples/AugmentedHold.lean#L292) | 整段成立当且仅当 $\Delta\le 0.04$。 |
| [重新选取输入](../Tests/Counterexamples/AugmentedHold.lean#L303) | 在终点两行的最大值均为 $2-25\Delta$，由 $u=1$ 同时达到。 |
| [后继增广 QP](../Tests/Counterexamples/AugmentedHold.lean#L296) | 可行当且仅当 $\Delta\le 0.08$，松弛变量只放松 CLF 行。 |
| [边界 0.04](../Tests/Counterexamples/AugmentedHold.lean#L317) 与 [0.08](../Tests/Counterexamples/AugmentedHold.lean#L324) | 前者刚好触及安全边界，后者状态为 $-0.04$，仍能重新选取输入使硬行取等。 |
| [周期 0.1](../Tests/Counterexamples/AugmentedHold.lean#L340) | 终点 $x=-0.06$，即使重新选取输入两行也至多为 $-0.5$。[所有最优执行](../Tests/Counterexamples/AugmentedHold.lean#L353)均在第二次求解失败。[深度 1 和 2 的记录](../Tests/Counterexamples/AugmentedHold.lean#L360)分别为 $(+1,1)$ 和 $(-1,2)$。 |

**适用边界。** 在 $0.04<\Delta\le 0.08$ 时，后继可行与已经越界同时发生。在 $0<\Delta\le 0.04$ 时，[短段安全且后继可行](../Tests/Counterexamples/AugmentedHold.lean#L371)，然而[保持裕量不存在](../Tests/Counterexamples/AugmentedHold.lean#L383)，[任何包含起点的域](../Tests/Counterexamples/AugmentedHold.lean#L392)均无法满足本项目的局部延拓条件。因此[双重裕量方案](Chapter5Coverage.md#augmented-hold)是充分条件，可能排除实际安全的保持段。本例没有否定原书式 (5.22) 的静态定义。

<a id="score-106"></a>

## 反例 106 · 三步最优解唯一，首次激活的网格评分仍然跳跃

**检验的推论。** 式 (5.5) 按指定试验给出唯一的首次激活评分，是否就能在式 (5.11)–(5.12) 中使用它的梯度？评分降低是否保证以后的每个时刻都有更大的可行输入集？[反例 82](#fit-82)保留原编号和分类器误收结论。本条对同一模型的整个参数区间作独立验证，针对的是评分及其导数。

**同一个实际试验。** 复用[三段轨迹](../Tests/Counterexamples/ParameterSearch.lean#L153)。取 $\dot x=-1+u$，$x(0)=2$，保持周期为 1，$p\in[1/2,3/4]$，$b(x)=x$。在时刻 $0,1,2$ 求解

$$
\min_{u,\delta}u^2+\delta^2,\qquad
0\le u\le 13/16,\quad R=-1+px+u\ge0,\quad
2x(-1+u)+x^2/2\le\delta.
$$

在三次决策中，取 $u=\max(0,1-px)$ 均允许 $\delta=0$。第三次的输入上界由 $p(1-p)\ge3/16$ 保证。更大的非负输入或非零松弛都会严格增加代价。[唯一取优](../Tests/Counterexamples/ActivationScore.lean#L63)和[常输入解唯一性](../Tests/Counterexamples/ActivationScore.lean#L84)共同给出

$$
(u_0,u_1,u_2)=(0,1-p,1-p(1-p)),\qquad
(x_0,x_1,x_2,x_3)=(2,1,1-p,(1-p)^2).
$$

**观测差异。** 首次激活取 $R=0$ 的最早时刻，评分读取该时刻的 $b(x)$。同一组控制和状态产生下表中的两种结果。

| 增益 | 网格首触 | 网格评分 | 连续首触 | 连续评分 |
| --- | ---: | ---: | ---: | ---: |
| $p=1/2$ | 0 | 2 | 0 | 2 |
| $1/2<p\le 3/4$ | 1 | 1 | $2-1/p$ | $1/p$ |

- [网格](../Tests/Counterexamples/ActivationScore.lean#L121)只看三次决策。第一行残差为 $2p-1$，第二次换用新输入后残差为 0。
- [连续观测](../Tests/Counterexamples/ActivationScore.lean#L203)在第一段读到 $R(t)=-1+p(2-t)$。其零点在 $[0,1)$ 内，更早时刻残差严格为正。[网格试验](../Tests/Counterexamples/ActivationScore.lean#L153)与[连续试验](../Tests/Counterexamples/ActivationScore.lean#L223)均已验证参数域、完整执行与实际评分。
- [切换处](../Tests/Counterexamples/ActivationScore.lean#L242)在 $t=1,2$ 的左极限分别为 $p-1$、$-p^2$，实取值与右极限均为 0。[末端](../Tests/Counterexamples/ActivationScore.lean#L259) $t=3$ 不属于决策网格，连续观测沿用最后输入，残差为 $-p^2(1-p)<0$。连续观测允许信号跳变。

**右差商。** 对每个 $0<h\le1/4$，两端的参数都通过原在线试验，且

$$
\frac{D_{\rm grid}(1/2+h)-D_{\rm grid}(1/2)}{h}=-\frac1h
\longrightarrow-\infty\qquad(h\downarrow0).
$$

[差商](../Tests/ActivationScore.lean#L32)与[极限](../Tests/ActivationScore.lean#L43)排除有限右导数。[不连续性](../Tests/ActivationScore.lean#L53)适用于在该区间上与真实网格评分一致的任何延拓。原例取 $h=1/4$ 的有限差商为 $-4$，数值碰巧等于[连续评分的右导数](../Tests/ActivationScore.lean#L100)，不能把它当作网格评分的导数。内点上[网格导数](../Tests/ActivationScore.lean#L134)为 0，[连续评分导数](../Tests/TransverseEvent.lean#L122)为 $-1/p^2$。

**输入集的比较。** 在相同物理时刻 $t=2$，沿各自的最优轨迹有

$$
U_p(2)=[1-p(1-p),13/16],\qquad
U_{3/4}(2)=\{13/16\}\subsetneq[3/4,13/16]=U_{1/2}(2).
$$

[严格包含](../Tests/Counterexamples/ActivationScore.lean#L299)与网格评分从 2 降至 1 同时成立，连续评分也由 2 降至 $4/3$。这只比较两条轨迹在同一时刻的硬约束输入集，状态分别为 $1/2$ 和 $1/4$。不能据此断言固定同一状态时输入集也会缩小，或原书的经验指标没有用途。

**全区间加强。** [消去自由松弛变量](../Tests/ActivationScore.lean#L163)可知，$U_p(2)$ 恰为原 QP 可行集在输入坐标上的投影。任取 $1/2\le p<q\le3/4$，两者的下界之差为

$$
[1-q(1-q)]-[1-p(1-p)]=(q-p)(p+q-1)>0.
$$

上界同为 $13/16$，且两个区间均非空。故[每一对这样的参数](../Tests/ActivationScore.lean#L177)都满足 $D_{\rm cont}(q)<D_{\rm cont}(p)$ 和 $U_q(2)\subsetneq U_p(2)$。此处严格下降指连续评分，网格评分在左端点以右恒为 1。

**补充条件。** 见[首次激活评分的可微性](Chapter5Coverage.md#score-derivative)。可微性需要局部证据。无首次等号时保留无评分分支，代理目标则须明确标注。

<a id="priority-107"></a>

## 反例 107 · 同一条实测零割线允许停止，也允许严格改进

**检验的推论。** 原书第 59–60 页（PDF 75–76），算法 1。能否由旧 `Search.Run` 的返回值已验且评分不增，推出本轮计算出零估计时必定优先停止？[第 5 章只读审查第 14 页](第5章_机器学习与可行性理论库只读审查报告_7fd4b10.pdf#page=14)指出了分支重叠。这里在同一组数据、同一个起点和同一预算下分别构造两条运行。

**数据与测量。** 在[原离线算例](../Tests/Offline.lean#L16)中取 $p\in[0,3]$，成功条件 $p\ge1$。观测窗为 $[0,1]$，残差为 $t$，首次等号在 $t=0$，评分 $D(p)=(p-2)^2$。分类器 $H(p)=p-3/2$，$\beta$ 为恒等，方向盒 $[-1,1]$，步长 1，预算 1。以 3、0 分别作训练正负样本，2、$1/2$ 作测试正负样本，[两组均平衡且四点全部分类正确](../Tests/Counterexamples/SearchPriority.lean#L24)。

起点及扰动点的参数评分对分别为 $(3,1)$、$(1,1)$。虽然 $H(1)<0$，扰动点确实通过离线试验。沿唯一坐标取 $h=-2$，得到

$$
\widehat g=\frac{D(1)-D(3)}{-2}=0,\qquad D'(3)=2.
$$

[割线值唯一且有真实测量](../Tests/Counterexamples/SearchPriority.lean#L53)，排除了全缺和缺坐标补零。[域内导数](../Tests/Counterexamples/SearchPriority.lean#L65)也为 2。这个例子同时说明单次有限差商为零不能证明驻点。

**同一轮的两个见证。** 引导方向 $v=-1$ 满足 $H'(3)v+H(3)=1/2\ge0$。零目标在整个可行方向集恒为零，故该方向[确实最优](../Tests/Counterexamples/SearchPriority.lean#L79)。

| 旧运行构造 | 具体结果 | 返回值检查 |
| --- | --- | --- |
| `Run.stationary` | 估计为零，保留 $(3,1)$ | 评分 $1\le1$，起点未达全局最优 |
| `Run.update` 后接 `Run.done` | $3+1\cdot(-1)=2$，更新为 $(2,0)$ | 评分 $0<1$，新点达到全局最优 |

[同时成立的两条运行](../Tests/Counterexamples/SearchPriority.lean#L101)均满足[原返回值定理](../Tests/Counterexamples/SearchPriority.lean#L109)。因此反例否定的是从这些条件推出唯一停止行为的推论。它不否定返回值不变量，也不说明原书的每一种实现都会更新。

**修正与验证。** [严格规则](Chapter5Coverage.md#search-priority)要求全缺先跳过，估计存在且为零时立即停止，只有非零时才能产生更新。给定此例的平衡样本和已验起点，[严格运行存在](../Tests/SearchPriority.lean#L24)且[不可能更新到 $(2,0)$](../Tests/SearchPriority.lean#L30)。[投影](TheoremIndex.md#learn-193)保留原保证，逆向转换一般不成立。另见[反例 83](#retry-83)，其研究的是回退候选的重新验证。

<a id="power-108"></a>

## 反例 108 · 三阶系统参数合法、初值合格且最优回放安全，第二层仍无有限右导数

**检验的推论。** 原书式 (5.4)、(5.21)，印刷第 56、68 页（PDF 72、84）。若参数满足 $p_i>0,\ q_i\ge1$，相对阶正确且高阶初值满足要求，能否把计算所得末行直接解释成真实变化率？[第 5 章初审第 15 页](第5章_机器学习与可行性理论库只读审查报告_7fd4b10.pdf#page=15)给出的候选在 Lean 中成立。以下另验证一次完整的最优保持，并比较两种末行的判定。

**三阶模型。** 在[三阶积分器](../Tests/Counterexamples/PowerRegularity.lean#L34)上取状态 $z=(x,y,w)$，$\dot x=y,\ \dot y=w,\ \dot w=u$，$u\in[-2,2]$，$b(z)=x$。原输出的前两个输入系数为零，第三个为 1，[相对阶确为 3](../Tests/Counterexamples/PowerRegularity.lean#L103)。取所有尺度为 1，指数依次为 $3/2,1,1$。首层增益按库中约定作带符号延拓，记 $a(x)=\operatorname{sgn}(x)|x|^{3/2}$，后两层用恒等函数。

$$
\psi_0=x,\qquad \psi_1=y+a(x),\qquad
\psi_2=w+\tfrac32\sqrt{|x|}\,y+\psi_1.
$$

[首层增益在整个实轴可微](../Tests/FractionalPower.lean#L28)，在零点的导数为 0。[第二层公式](../Tests/Counterexamples/PowerRegularity.lean#L159)因此在初态 $z_0=(0,1,0)$ 也成立。[参数](../Tests/Counterexamples/PowerRegularity.lean#L73)和[初值](../Tests/Counterexamples/PowerRegularity.lean#L187)都通过，三层值为 $(0,1,1)$，初态也在[分类器核心](../Tests/Counterexamples/PowerRegularity.lean#L176)内。

**沿真实轨迹失效。** 取单段 $[0,1]$，保持 $u=0$，得到 $z(t)=(t,1,0)$。在 $t>0$ 时，

$$
\frac{\psi_2(z(t))-\psi_2(z(0))}{t}
=\frac{3}{2\sqrt t}+\sqrt t \longrightarrow +\infty
\quad(t\downarrow0).
$$

[右差商发散](../Tests/FractionalPower.lean#L63)排除了[沿实际解的有限右导数](../Tests/Counterexamples/PowerRegularity.lean#L204)。这条路径始终满足 $x\ge0$，即使只在原书的非负一侧观察，问题依然存在。由链式法则的逆否命题，$\psi_2$ 在 $z_0$ 也不可微。故[在线正则证书](../Tests/Counterexamples/PowerRegularity.lean#L219)与[分类器正则证书](../Tests/Counterexamples/PowerRegularity.lean#L222)均不成立。

**代数行为何分歧。** Lean 中不可微函数的 `fderiv` 在该点按定义取零映射。若对整个 $\psi_2$ 求导，漂移项和输入项都成为零；若先展开各项，奇异的增益导数项取零，原输出的最高阶输入项 $u$ 仍保留。缺少可微性时，不能直接交换展开与求导的顺序。

| 在 $z_0$ 处计算的表达式 | 任意 $u$ | $u=0$ | $u=-2$ |
| --- | --- | --- | --- |
| [递推末行](../Tests/Counterexamples/PowerRegularity.lean#L227) | $1$ | 通过 | 通过 |
| [式 (5.21) 的分项展开](../Tests/Counterexamples/PowerRegularity.lean#L248) | $u+1$ | 通过 | 拒绝 |

[两种输入判定](../Tests/Counterexamples/PowerRegularity.lean#L270)使用同一系统、同一输出和增益。$-2$ 是用来区分两种代数判定的允许输入，实际保持采用的是 0。即使两行在零输入处同值，也无法据此恢复缺失的真实导数。

**最优与安全。** 在 SP1 中取 $V=(x-y)^2+y^2+w^2$、衰减系数 1、代价 $u^2+\delta^2$。初态的[松弛行左端为 0](../Tests/Counterexamples/PowerRegularity.lean#L277)，故 $(u,\delta)=(0,0)$ 可行并取得代价下界 0。已验证[采样最优](../Tests/Counterexamples/PowerRegularity.lean#L286)、[完整回放](../Tests/Counterexamples/PowerRegularity.lean#L298)及[整段安全](../Tests/Counterexamples/PowerRegularity.lean#L311)。这里直接用 $x(t)=t$ 证明安全，未调用缺少前提的正则性定理，也未声称 $V$ 是全局 CLF。

**结论与修正。** [反例汇总](../Tests/Counterexamples/PowerRegularity.lean#L318)排除了从参数、相对阶、初值与求解事实直接推出正则性的推论。它不推翻显式要求 `Regular` 的安全定理。把首层增益改为线性后，同一轨迹的末行变为 $t+3+u$，[可通过原定理证明安全](../Tests/PowerChain.lean#L167)。另见[逐层可微性与正阶检查](Chapter5Coverage.md#power-regularity)。

<a id="escape-109"></a>

## 反例 109 · 可行起点非空，定理 5.1 的全称前提仍可能空真

**待检验的推论。** 原书定义 5.2、定理 5.1 与式 (5.21)，[第 5 章初审第 16 页](第5章_机器学习与可行性理论库只读审查报告_7fd4b10.pdf#page=16)。当可行性前向不变只对全局解量化时，能否单凭这条性质就从每个可行初态取得一条闭环执行？[Lean 汇总](../Tests/Counterexamples/FeasibilityEscape.lean#L202)给出否定答案。

**固定物理问题。** 取一秒时长，$U=[0,1]$，$b=H=\mathrm{id}$，一阶增益为恒等函数，系统为

$$
\dot x=(1+x^2)(u-1).
$$

在每个 $z\ge0$ 上，常值输入 $1$ 与常轨迹 $x(t)=z$ 构成[可行计划](../Tests/Counterexamples/FeasibilityEscape.lean#L68)。反向用物理初值约束，得到[可行域](../Tests/Counterexamples/FeasibilityEscape.lean#L73) $D=[0,\infty)$。分类器精确，输入系数 $1+x^2>0$，已证[相对阶 1](../Tests/Counterexamples/FeasibilityEscape.lean#L80)与[正则性](../Tests/Counterexamples/FeasibilityEscape.lean#L92)。

**把实际反馈固定为 $k=0$。** 零输入满足物理输入界。但式 (5.21) 左侧为 $x-1-x^2=-(x-1/2)^2-3/4<0$，[在所有状态都不合格](../Tests/Counterexamples/FeasibilityEscape.lean#L117)。对任一从 $z$ 出发、定义在 $[0,d]$ 上的解，链式法则和中值定理给出

$$
\arctan x(d)=\arctan z-d.
$$

由于反正切的值严格大于 $-\pi/2$，必有 $d<\arctan z+\pi/2$。反之，该界内可以直接验证 $x(t)=-\tan(t-\arctan z)$。因此对 $d\ge0$，这个严格不等式是[闭段解存在的充要条件](../Tests/Counterexamples/FeasibilityEscape.lean#L161)。等号时也无解。论证针对**任意解**，由此排除了[所有全局解](../Tests/Counterexamples/FeasibilityEscape.lean#L170)，也排除了[逐时可重启的实际运行](../Tests/Counterexamples/FeasibilityEscape.lean#L219)。

**为何不构成定理自身的反例。** [沿所有全局解检验](../Tests/Counterexamples/FeasibilityEscape.lean#L188)的前提在这里没有实例，故能[直接调用 LEARN-067](../Tests/Counterexamples/FeasibilityEscape.lean#L193)得到全称不变性。可行域仍包含零。从零出发的局部解 $-\tan t$ 在 $0<t<\pi/2$ 时[立即越域](../Tests/Counterexamples/FeasibilityEscape.lean#L178)，在 $\pi/2$ 左侧[趋向负无穷](../Tests/Counterexamples/FeasibilityEscape.lean#L184)。这条局部解不满足学习行，也没有定义在整个非负时间轴上。观察到的失效是把全称性质直接用于断言有解。

**只换反馈的对照。** 取 $k=1$ 后末行等于 $x$。从任意非负起点构造保持一秒的常值解段，逐段检查学习行，再由 [LEARN-219](TheoremIndex.md#learn-219) 拼接。[修正正例](../Tests/Counterexamples/FeasibilityEscape.lean#L229)给出同一全局解上的各层、实际输入和每个时刻的新计划。另一条路线是沿所有解检验，并独立给出[可行域内的存在性](Chapter5Coverage.md#global-restarts)。

<a id="half-open-110"></a>

## 反例 110 · 物理可行域恰为半开区间，恒等特征仍无法连续精确分类

**要检验的推断。** 特征保留了判定标签所需的全部信息，能否据此得到式 (5.20) 所需的连续精确分数，进而使用式 (5.21) 的导数？[Lean 汇总](../Tests/Counterexamples/ContinuousClassifier.lean#L80)给出否定答案。这里的正类取物理 OCP 的可行起点，接受条件是 $H\ge0$。本例与[反例 109](#escape-109)分别登记，后者检验全局解的存在量词。

**第一步，直接求物理可行域。** [系统与 OCP](../Tests/Counterexamples/HalfOpenOCP.lean#L28)取

$$
\dot x=x^2+u,\qquad 0\le u\le1,\qquad b(x)=x,\qquad x(0)=z,\qquad T=1.
$$

要求在整个闭时间段上有解、输入合格且 $x(t)\ge0$。负起点已违反初值安全。对 $z,d\ge0$，Lean 证明了[精确时限](../Tests/Counterexamples/HalfOpenOCP.lean#L133)

$$
[0,d]\ \text{上存在安全计划}\quad\Longleftrightarrow\quad zd<1.
$$

- 若 $zd<1$，取 $u=0$，[显式轨迹](../Tests/Counterexamples/HalfOpenOCP.lean#L62)为 $x(t)=z/(1-zt)$，分母在整个闭段内为正。$z=0$ 时轨迹恒为零。
- 若 $z>0$，对[任一合格输入和解](../Tests/Counterexamples/HalfOpenOCP.lean#L102)，由 $\dot x\ge0$ 得 $x(t)\ge z>0$。于是 $(1/x(t)+t)'=-u(t)/x(t)^2\le0$，从而 $d<1/x(d)+d\le1/z$。严格不等号来自闭段终点的有限正值。此论证也排除了通过改用其他输入延长至临界时刻的可能。

令 $d=1$ 得 [可行起点集](../Tests/Counterexamples/HalfOpenOCP.lean#L149) $D=[0,1)$。从 $z=1$ 出发，零输入解在 $[0,1)$ 上成立并在 $t\uparrow1$ 时[趋于正无穷](../Tests/Counterexamples/ContinuousClassifier.lean#L69)。这个解无法作为一秒闭段计划。

**第二步，核对精确分类。** 恒等特征没有异类同特征冲突，[任意函数类中存在精确分数](../Tests/Counterexamples/ContinuousClassifier.lean#L28)。此处以 $\phi$ 表示特征映射。若 $H\circ\phi$ 在 $[0,1]$ 上连续并接受所有可行点，则必[同时接受不可行点 1](../Tests/Counterexamples/ContinuousClassifier.lean#L49)。因此全域上不存在连续或可微的恒等特征精确分数，也[不存在精确的正则分数族](../Tests/Counterexamples/ContinuousClassifier.lean#L43)。换用其他特征而保留复合连续性，结论仍成立。[只比较 $x<1$](../integration/Downstream/IntegralDemo/ContinuousLabels.lean#L127) 时可用 $H(x)=x$。

**第三步，检验保守替代。** 取 $0<a<1$，光滑分数 $H_a(x)=x(a-x)$ 的接受集为 $[0,a]\subsetneq D$。[所有接受点均有物理计划](../Tests/ConservativeScore.lean#L47)，但区间 $(a,1)$ 内的所有可行点均被拒绝。在本系统中 $L_gH_a(x)=a-2x$，在 $a/2$ 消失而在 $0$ 非零，故接受区间内[没有统一相对阶](../Tests/ConservativeScore.lean#L77)。在上界 $a$，取恒等增益的一阶行化为 $-a(a^2+u)<0$，因此[共同输入为空](../Tests/ConservativeScore.lean#L111)。

从 $a$ 出发，零输入是合格的一秒计划，却在每个 $0<t\le1$ 离开内域。[闭段不变性失效](../Tests/ConservativeScore.lean#L119)与能否再规划是两个问题。对这条轨迹，$x(1)=a/(1-a)$，故[全段每一时刻均能重启一秒计划](../Tests/ConservativeScore.lean#L139)当且仅当 $a<1/2$。等号时终点恰为不可行起点 $1$。

**适用边界。** 本例检验[连续分类器的存在条件](Chapter5Coverage.md#continuous-labels)。它没有推翻定理 5.1 的条件性结论，也没有将物理可行性与采样 QP 的判定等同。若采用保守内域，还需为实际轨迹另证保持条件。

<a id="joint-111"></a>

## 反例 111 · 原计划仍然安全，任意正时刻都无法重启完整时域

**检验对象。** 沿用[反例 91 的模型](../Tests/Counterexamples/JointLabels.lean#L25)及其单位增益和输入盒。反例 91 比较单行标签与联合 QP。本例直接解出任意正时长的共同物理可行域，并检验定义 5.2 的重启量词。[Lean 汇总](../Tests/Counterexamples/JointHorizon.lean#L234)独立登记为反例 111。原测试的采样步长仍为 1。本例改变物理规划时长 $T$，保留原 QP 的行和参数。

$$
\dot x=-1+u,\qquad \dot y=-1-u,\qquad -1\le u\le1,
\qquad x\ge0,\quad y\ge0.
$$

### 三类可行性的充要条件

记 $s_0=x_0+y_0$，设 $T>0$。下表包括初始状态的限制。

| 检验 | 当且仅当 | 证明要点 |
|---|---|---|
| [每行分别可行](../Tests/Counterexamples/JointHorizon.lean#L83) | 第一行要求 $x_0\ge0$，第二行要求 $y_0\ge0$ | 单行 QP 与单行物理计划的判据相同。分别取 $u=1$ 和 $u=-1$ 可固定对应分量，两个输入不能同时施加。 |
| [起点联合 QP 可行](../Tests/Counterexamples/JointHorizon.lean#L43) | $x_0,y_0\ge0$ 且 $s_0\ge2$ | 同一输入满足 $1-x_0\le u\le y_0-1$，并落在输入盒内。CLF 可松弛。 |
| [共同物理计划可行](../Tests/Counterexamples/JointHorizon.lean#L135) | $x_0,y_0\ge0$ 且 $s_0\ge2T$ | 同一轨迹和输入在整个 $[0,T]$ 上满足两行。必要性覆盖任意合格输入，充分性只用常输入。 |

**物理判据的证明。** 对任意经典解，两个分量的输入项抵消。[沿整段求导](../Tests/Counterexamples/JointHorizon.lean#L89)得

$$
x(t)+y(t)=s_0-2t.
$$

终点两分量非负迫使 $s_0\ge2T$。反过来，在上述条件下

$$
\max(-1,1-x_0/T)\le \min(1,y_0/T-1).
$$

取区间内的一个常输入，两分量均单调不增且终点非负，故全段安全。Lean 在归一化状态 $(x_0/T,y_0/T)$ 上[提取一个共同常输入](../Tests/Counterexamples/JointHorizon.lean#L110)，然后逐时核对原动力学及物理约束。

### 物理计划与当前 QP 可以双向分离

- $x_0=y_0=1/2$、$T=1/2$ 时，取 $u=0$ 得 $x(t)=y(t)=1/2-t$，[计划](../Tests/Counterexamples/JointHorizon.lean#L176)在[终点恰好到达原点](../Tests/Counterexamples/JointHorizon.lean#L182)。起点联合 QP 却同时要求 $u\ge1/2$ 和 $u\le-1/2$。
- $x_0=y_0=1$、$T=2$ 时，$u=0$ 满足起点联合 QP，但 $2<4$，[无任何共同两秒安全计划](../Tests/Counterexamples/JointHorizon.lean#L226)。
- $T=1$ 时，本系统两个判据[恰好一致](../Tests/Counterexamples/JointHorizon.lean#L150)。这是该动力学和单位增益下的结论。

### 固定时域重启的精确阈值

沿**任一**原时长 $T$ 的共同安全计划，在 $t\in[0,T]$ 时允许重新选取一对轨迹与输入，两行共用这一对见证。[新时长 $R>0$ 可行](../Tests/Counterexamples/JointHorizon.lean#L155)当且仅当

$$
s_0\ge 2(t+R).
$$

因为当前两分量非负且总和为 $s_0-2t$，可直接将物理判据用于当前状态。取 $R=T$，最严格的时刻为 $t=T$，故[原计划全段逐时可重启完整 $T$](../Tests/Counterexamples/JointHorizon.lean#L163)当且仅当 $s_0\ge4T$。这个判据只量化原闭段，不给出无限次重启保证。

在半秒例中，$s_0=1$。任意 $0<t\le1/2$ 时仍有[时长 $1/2-t$ 的原计划后缀](../Tests/Counterexamples/JointHorizon.lean#L194)，却不可能再规划完整半秒。终点后缀只含一个时刻。即使重新选控也无法补回消耗的总和。[零输入全局解](../Tests/Counterexamples/JointHorizon.lean#L212)还给出定义 5.2 失效的实际见证，排除了无解时的空真。

**结论边界。** 反例说明单行精确分类、一次共同计划和起点联合 QP 各自能保证什么。定理 5.1 的修正版另需对联合可行域、初始各层、沿实际解的共同输入及解存在性给出证据。[双圆盘与二阶正例](LibraryUsage.md#joint-restarts)展示如何取得真实的全时长重启计划。

<a id="feedback-112"></a>

## 反例 112 · 真实反馈训练首次停止，未见区间仍无共同输入

**待检验的推论。** 从空模型开始，按图 5.5 用真实 QP 标签训练。若留出集全对、当前模型精确分类原 QP、第二轮零失败并首次停止，是否每个通过初筛且原 QP 可行的状态都能满足式 (5.22)？这一推广在上述条件下不成立。这里审查的是从有限记录到全域的推论，未将它归为原书的无条件定理。

**同一运行。** [反例主命题](../Tests/Counterexamples/FeedbackGeneralization.lean#L76)沿用 $\dot x=-2+u$、$0\le u\le1$、$b=x$ 与单位增益。取深度 1，每轮抽取 0、2、3，编号分开。首轮用原行 $x+u-2\ge0$，负、正、正，失败率 $1/3$ 与阈值相等。由训练点 0 和 2 的中点拟合 $H=x-1$，留出点 3 分类正确。次轮退回 0，对 2 和 3 用包含学习行 $x+u-3\ge0$ 的 QP，均可行。[报告与首停](../Tests/Counterexamples/FeedbackGeneralization.lean#L25)分别核对抽样、退样、保留、失败、调用、深度及两种比率。两轮只发生一次拟合，划分按约定核验，无概率独立假设。

**未见点。** 取 $x=3/2$。原行只要求 $u\ge1/2$，分数 $H=1/2>0$。新行要求 $u\ge3/2$，与上界 1 冲突。若第二轮多抽这一个点，真实调用数从 2 增到 3，失败数从 0 增到 1。[替代批次](../Tests/Counterexamples/FeedbackGeneralization.lean#L99)的失败率等于阈值，不触发严格停止。保持训练数据和当前模型不变。

**区间和边界。** 原问题可行等价于 $x\ge1$，这也恰是学习器的接受条件。增广问题要求 $x\ge2$。所以[两轮都未抽到且标签由正转负](../Tests/Counterexamples/FeedbackGeneralization.lean#L62)的点恰为 $[1,2)$。在 1 处零分仍被接纳，在 2 处输入 1 已可行。即使改为严格正分，开区间 $(1,2)$ 仍然失效。

| 对阈值族 $H_a=x-a$ 的问题 | 由 Lean 核验的精确结论 |
| --- | --- |
| 原可行且获准的点如何失效？ | [失效集](../Tests/FeedbackPlant.lean#L93)为 $[\max(1,a),a+1)$，对所有此类点都[没有损失](../Tests/FeedbackPlant.lean#L123)当且仅当 $a\le0$。 |
| 只查物理安全和严格正分可以吗？ | [每个阈值都有失败点](../Tests/FeedbackPlant.lean#L140)。此问题去掉了原 QP 可行这一前提。 |
| 固定增广行，部署筛选另加分数余量 $m$，需要多大？ | 对所有 $x\ge0$，从 $H_a(x)\ge m$ 推出增广可行的[充要条件](../Tests/FeedbackPlant.lean#L164)为 $m\ge\max(1-a,1)$。本例 $a=1$ 时最小余量为 1。 |

**与已有反例的关系。** [89](#labels-89)考察有限标签的误判，[92](#augmented-92)考察增广行与输入的冲突，[93](#accuracy-93)和[94](#stopping-94)考察准确率与停止，[104](#rate-104)考察两个分母。这里分类器对原问题全域精确，两种分母又相同，仍有一整段未见状态失效。独立登记保留了从真实标签、训练、替换到首次停止的完整证据。推广到目标域需要额外依据，见[穷尽、有限覆盖和稠密推广](Chapter5Coverage.md#feedback-rounds)及[独立下游](LibraryUsage.md#feedback-rounds)。

<a id="translated-113"></a>

## 反例 113 · 同类障碍平移后，分类完全一致仍会失去增广可行性

**待检验的推论。** 对应位置上的原始 QP、分类结果和一阶初值条件都相同，能否直接迁移式 (5.22) 的可行性与最优解？[反例主命题](../Tests/Counterexamples/TranslatedScore.lean#L142)给出否定答案。这里检验第 5.2.5 节平移复用的一种加强解释，原书并未陈述这个无条件等价定理。

### 同一物理问题，两种精确分类器

沿用[反例 112](#feedback-112)的标量系统 $\dot x=-2+u$，$0\le u\le1$。取 $y=x+2$。物理障碍从 $b(x)=x$ 变为 $\widetilde b(y)=y-2$，CLF 从 $x^2$ 变为 $(y-2)^2$。同步平移初态，保留时钟、输入盒、目标与松弛权重。[物理平移证明](../Tests/ShiftedPlant.lean#L56)核对向量场和整个原始点问题。两个原始 QP 均在 $x\ge1$ 时可行。

令 $z=x-1=y-3$。取 $H(x)=z$，$\widetilde H(y)=\varphi(z)=z+z^3$。两者均用一阶、单位增益。因 $\varphi(z)=z(1+z^2)$，它们的符号及零点完全对应。$\varphi$ 光滑且严格递增，$\varphi'(z)=1+3z^2>0$。两侧分类器均[精确识别各自原始 QP](../Tests/Counterexamples/TranslatedScore.lean#L28)，且具备[相对阶与正则性证据](../Tests/ShiftedPlant.lean#L104)。[一阶初始层](../Tests/TranslationBoundary.lean#L26)也等价。

### 第一个见证，增广问题从可行变为不可行

物理行残差为 $x+u-2$。源与目标学习行残差分别为

$$
R=u-2+z,\qquad \widetilde R=(1+3z^2)(u-2)+z+z^3.
$$

| 对应量 | 源点 $x=2$ | 目标点 $y=4$ |
| --- | --- | --- |
| 分类分数 | 1 | 2 |
| 一阶导数 | 1 | 4 |
| 物理行 | $u\ge0$ | $u\ge0$ |
| 学习行 | $u-1\ge0$ | $4u-6\ge0$ |
| 增广可行输入 | $\{1\}$ | 空集 |
| 通过筛选的[实际单步记录](../Tests/Counterexamples/TranslatedScore.lean#L129) | 正，调用 1 次 | 负，调用 1 次 |

目标学习行要求 $u\ge3/2$。分类器的正分无法抵消导数变化。两边使用相同的单位增益，这一点对复核该反例很重要。

### 精确失效区间

由于学习残差随输入严格增加，目标侧取 $u=1$ 时残差最大，恰为

$$
G(z)=z^3-3z^2+z-1.
$$

[目标判据](../Tests/Counterexamples/TranslatedScore.lean#L43)为 $x\ge1$ 且 $G(x-1)\ge0$。当 $z\le2$ 时，$G(z)\le -z^2+z-1<0$。在 $[2,\infty)$ 上 $G$ 严格递增。由 $G(5/2)=-13/8$ 和 $G(3)=2$，存在[唯一实根](../Tests/Counterexamples/TranslatedScore.lean#L78) $r\in(5/2,3)$。源问题从 $x=2$ 开始增广可行，目标问题从 $x=r+1$ 开始增广可行。因此

$$
\text{源增广可行且目标增广不可行}\quad\Longleftrightarrow\quad x\in[2,r+1).
$$

[区间证明](../Tests/Counterexamples/TranslatedScore.lean#L101)使用精确实数与端点不等式。在右端点学习行可以取等号，所以右端点不属于失效区间。

### 第二个见证，双方有解但最优决策不同

取 $x=4$、$y=6$，此时 $z=3$。目标学习行为 $28u-26\ge0$。取目标 $u^2+\delta^2$，两侧最优决策和最优值为

| 对象 | 源点 | 目标点 |
| --- | --- | --- |
| [最优决策](../Tests/Counterexamples/TranslatedScore.lean#L213) $(u,\delta)$ | $(0,0)$ | $(13/14,0)$ |
| 最优值 | $0$ | $169/196$ |

源最优决策在目标侧甚至不可行。[两个存在命题都成立](../Tests/TranslationBoundary.lean#L36)仍不足以保留全部可行决策。若要平移每一个可行决策，精确条件是[原可行域上的学习输入等价](TheoremIndex.md#learn-245)。若只关心特定的一条最优回放，还需留意实际采用的[并列最优解选择](TheoremIndex.md#learn-255)。

**与既有证据的区别。** [反例 96](#transfer-96)中物理参考点没有同步移动。[反例 92](#augmented-92)的[零平移复验](../Tests/TranslationChecks.lean#L41)只替换学习模型。反例 113 保留了非零物理平移、精确分类、光滑严格单调变换和初始层等价，进一步给出整个失效区间和两边均有解时的严格代价差。[正例与下游](LibraryUsage.md#translated-replay)给出满足补充条件的迁移过程。

<a id="pair-114"></a>

## 反例 114 · 双圆盘分别有最优解，合并后首次 QP 即不可行

**待检验的推论。** 一个物理可行的初态满足所有严格高阶初值。每个障碍单独使用时都能求出最优控制，能否推出它们的联合 QP 可行？[主命题 `counterexample114`](../Tests/Counterexamples/RobotDiskPair.lean#L79) 给出否定答案。该推论由项目提出，用于检验第 5.2.6 节多障碍判定的适用条件。

**构造。** 圆心取 $(22,28)$、$(31,19)$，加入 1 米安全距离后要求机器人到每个圆心的距离至少为 7。取[初态](../Examples/RobotDiskPair.lean#L22) $(23.5,20.5,\pi/4,1)$，转向角速度和加速度的绝对值上界分别为 $0.2$ 和 $0.5$，两级均用单位增益。此点两盘的相对阶都是 2，$\psi_0>0$，$\psi_1>0.0938290$。用相同的输入盒、目标与 CLF 松弛，只改变保留的障碍行。

| 判定对象 | Lean 证据 |
| --- | --- |
| 每一盘都存在一个输入 | 两盘取相反转向、相同的最大制动，各自残差都超过 $0.0734041$。[单盘 QP 均有最优解](../Examples/RobotDiskPairQP.lean#L57)，各自的[单次回放](../Tests/Counterexamples/RobotDiskPair.lean#L25)均为 $(+1,1)$。 |
| 存在一个输入满足两盘 | [联合最大最小值](../Examples/RobotDiskPairQP.lean#L72)严格小于 $-0.0930058$。即使允许任意 CLF 松弛，两行也不可能同时非负。 |
| 存在一条物理安全轨迹 | [连续制动](../Examples/RobotDiskPairBrake.lean#L75)在 2.5 秒停车，累计路程 $49/48$ 米，静止至第 6 秒。两盘[最小净空](../Tests/Counterexamples/RobotDiskPair.lean#L64)均大于 0.133 米，速度始终在 $[0,1]$ 内。 |
| 存在联合 QP 回放 | 在初筛前，无论是否加入已有模型，任意正预算的[标签与调用次数](../Tests/Counterexamples/RobotDiskPair.lean#L41)都只能是 $(-1,1)$，包括 60 次预算。 |

**失效机制。** 两个控制分别存在，即 $\forall j\,\exists u$，不足以交换为 $\exists u\,\forall j$。物理制动在初态就不满足联合硬约束，仍能安全停车。这里的物理任务不要求抵达指定终点。[反例 97](#horizon-97)在首步已有最优解，保持一段后才失效。本例的冲突发生在执行任何保持段之前。

**补充条件。** 在[两行对称模型](Chapter5Coverage.md#opposed-rows)中，设 $M$ 是零转向、最大制动处的公共残差，$k$ 是转向系数的绝对值，$W$ 是转向界。[分别可行而联合不可行的精确区间](TheoremIndex.md#con-041)是 $-kW\le M<0$。保留本例增益时，只扩大转向界无效。改变加速度界需要[至少 $1/2-M\sqrt{13}/2$](../Examples/RobotDiskPairQP.lean#L131)。保留原输入界及第一层增益时，改用第二层正线性增益 [至少 $1-M/\psi_1$](../Tests/RobotDiskPairGain.lean#L59) 也能恢复点态可行性。两项修正均未证明闭环后继可行。

[独立下游的边界验证](LibraryUsage.md#opposed-rows) · [P2-09 验收](Chapter5Remediation.md#p2-09)

<a id="cap-115"></a>

## 反例 115 · 两次回放都成功，学习约束使六秒行程减少超过 48%

**待检验的推论。** 在相同初态、动力学、物理约束和目标下，学习分数在给定样本上完全正确，并且原始与增广 QP 都能连续成功 60 次，是否足以保证相同的行程或相同的加速度投入？[主命题 `counterexample115`](../Tests/Counterexamples/RobotCap.lean#L58)给出否定答案。它刻画了第 5.2.6 节图 5.8 所讨论的保守性，使用项目构造的分数，不涉及原书 SVM 的具体权重。

**对照设置。** 复用[反例 101](#conservative-101)的两个带标签起点。对 $H_k=1.5-v-k(x-1)$ 取 $k=1/4$，两点均分类正确。从 $(1,28,0,1.5)$ 开始，两组试验每 0.1 秒求解一次 QP 并保持输入，均得到 $(+1,60)$。两组都存在完整回放，包含第 60 段。

| 量 | [原始巡航](../Tests/Counterexamples/RobotCap.lean#L24) | [任意增广最优回放](../Tests/Counterexamples/RobotCap.lean#L47) |
| --- | ---: | ---: |
| 横坐标 $x(6)$（米） | 10 | $5.654796<x(6)<5.654797$ |
| 速度 $v(6)$（米/秒） | 1.5 | $0.334945<v(6)<0.334946$ |
| 加速度平方加权和 | 0 | 介于 0.268002 与 0.268003 之间 |
| 两圆盘与速度界 | 全程满足 | 全程满足，学习分数也始终非负 |

**为什么不能换一个最优解追回行程？** 学习行使首步加速度至多为 $-3/8$。之后每一步的[严格代价差估计](../Examples/RobotCapQP.lean#L52)固定了唯一最优决策。结合常输入解唯一性，[所有完整最优回放](../Examples/RobotCapWindow.lean#L33)的状态和决策都相同。本例没有因求解失败或缩短时域而少走。原巡航行程是 9 米，损失比例为 $100(10-x(6))/9$，严格在 48.28% 与 48.29% 之间。

**与其他反例的关系。** 反例 101 已说明首步代价增加及原巡航不再满足学习行。反例 115 进一步给出了另一条完整最优轨迹及其定量损失。[反例 114](#pair-114)在第一次调用时就没有共同输入，本例每一步均有共同输入。

**可修正的保证。** 本例允许的非负斜率恰为 $[0,1/3]$。[零斜率保留巡航、临界斜率可行和超界失效](../Tests/Counterexamples/RobotCap.lean#L77)均经验证。若还要保留两点分类，可用[正斜率预算条件](../Tests/Counterexamples/RobotCap.lean#L84)把损失控制到任意给定的正容差内。不据此推断一般学习模型的泛化性能或全时域最优性。

[完整推导](Chapter5Coverage.md#braking-loss) · [下游复用](LibraryUsage.md#braking-loss) · [P2-10 验收](Chapter5Remediation.md#p2-10)

<a id="score-116"></a>

## 反例 116 · 安全执行取得采样评分，所有最优回放却都没有评分

**待检验的推断。** 一条通过初筛、初态正确、输入可行且符合动力学的安全轨迹有采样评分，能否推出同一问题存在有采样评分的最优回放？[主命题 `counterexample116`](../Tests/Counterexamples/SampledScore.lean#L180)给出否定答案。原有 [LEARN-038](TheoremIndex.md#learn-038) 对给定记录的等价命题仍成立。

**同一问题。** [标量积分器](../Tests/Counterexamples/SampledScore.lean#L23)满足 $\dot x=u$，$x(0)=1$，$-1\le u\le 1$，步长 1、一步。取 $b(x)=x$、恒等增益、$V=x^2$、下降率和罚权均为 1。唯一网格决策在 $t=0$，式 (5.3) 的[约束](../Tests/Counterexamples/SampledScore.lean#L66)与[代价](../Tests/Counterexamples/SampledScore.lean#L83)化为

$$
\min_{u,\delta}\ u^2+\delta^2,\qquad -1\le u\le 1,\quad 1+u\ge 0,\quad 2u+1\le\delta.
$$

| 记录 | 决策 $(u,\delta)$ | 状态 $x(t)$ | 代价 | 首行残差 $1+u$ | 采样评分 |
| --- | --- | --- | ---: | ---: | --- |
| 安全制动 | $(-1,0)$ | $1-t$ | $1$ | $0$ | $1$ |
| [最优回放](../Tests/Counterexamples/SampledScore.lean#L119) | $(-2/5,1/5)$ | $1-2t/5$ | $1/5$ | $3/5$ | 不存在 |
| [错误轨迹](../Tests/Counterexamples/SampledScore.lean#L167) | $(-1,0)$ | $1$ | $1$ | $0$ | $1$，但违反 ODE |

**为什么排除了所有最优回放。** 对任一可行对，有

$$
u^2+\delta^2-\tfrac15=(u+\tfrac25)^2+(\delta-\tfrac15)^2+\tfrac25(\delta-2u-1).
$$

右侧各项非负，等号要求两个平方项同时为零。由[最优性及唯一性](../Tests/Counterexamples/SampledScore.lean#L88)，所有最优回放在同一起点都只能采用表中第二个决策。[行值严格为正](../Tests/Counterexamples/SampledScore.lean#L135)，唯一网格点没有激活。最优回放确实存在，排除结论不依赖空集。第一条轨迹在整个闭区间上安全，评分 1 是首次取等时的障碍函数值。第三条记录与第一条的网格数据相同，单看评分无法验证中间运动。

**即使补上逐点最优，仍需执行证据。** [独立下游对照](../integration/Downstream/IntegralDemo/ScoreEvidence.lean#L56)另取初态为 0 的积分器。在首尾状态均为 0、决策仍为最优的 $(0,0)$ 时，将中间轨迹由 $x(t)=0$ 改为 $x(t)=t(1-t)$。评分仍为 0。若它是合法前缀，由同初态同输入解的唯一性，$t=1/2$ 的状态须为 0，实际却为 $1/4$。这说明同时检查两个端点也不能省略保持段的动力学条件。

**改变罚权的对照。** 保持同一初态、约束和代价的控制项。罚权取 0 时，$(0,1)$ 全局最优，松弛无需唯一。改为 1 后，原决策失去最优性，最优控制变为 $-2/5$。[双向检验](../Tests/ScoreEvidence.lean#L107)证明这两个指定决策各自只在对应问题中最优。该对照归入反例 116，不额外计数。

**如何使用。** 若声称记录来自求解，需核实同一记录的最优性。若声称已执行，另查起点和保持段动力学。若声称离线接受，还要验参数、全长及目标。见[评分与执行证据](Chapter5Coverage.md#score-evidence)、[下游调用](LibraryUsage.md#score-evidence)及[P3-02 验收](Chapter5Remediation.md#p3-02)。

<a id="table-117"></a>

## 反例 117 · 准确率上升，优于 GD 的比例下降

**检验对象。** [表 5.1](Chapter5Coverage.md#table51)列出了 8 组训练量下的 FGO 结果。记第 $i$ 列的分类准确率为 $a_i$，相对 GD 获得更好目标值的比例为 $s_i$，最小距离为 $D_i$。下面两条命题的量词都只遍历表内 8 列。

$$
\forall i,j,\quad a_i<a_j\Longrightarrow s_i\le s_j ,
\qquad
\forall i,j,\quad a_i<a_j\Longrightarrow D_j\le D_i .
$$

**[Lean 反例](../Tests/Counterexamples/TrainingTable.lean#L62)。** 第一条取 $M=3500,4000$。准确率从 0.966 升至 0.970，增加 0.4 个百分点，而优于 GD 的比例从 0.288 降至 0.266，减少 2.2 个百分点。同期劣于 GD 的比例仍为 0.240，最小距离均为 4.6 米。第二条取 $M=1500,2000$。准确率从 0.939 升至 0.953，最小距离却从 4.6 米升至 4.8 米。后一列也高于 GD 的 4.6 米。两对列否定的是不同的单调性推断，合记为一个编号。

**误差与解释。** [半个末位单位的误差检验](../Tests/Counterexamples/TrainingTable.lean#L80)允许第一对的四个读数各自偏离报告值至多 0.0005。准确率仍至少上升 0.003，优于 GD 的比例仍至少下降 0.021。该误差假设只检验数字显示精度，不是置信区间。第二对比较的是书中的优化指标，不能把数值更大直接解释成控制更危险。

**复核边界。** 这组反例只依赖报告值，不判定准确率变化是否导致性能变化，也不能证明 FGO 或 GD 普遍更优。若要检验因果或统计结论，需取得同一测试环境下逐点配对的优化结果、选解与失败处理规则及重复试验记录。见[实验口径](LibraryUsage.md#experiment-evidence)和[P3-03 验收](Chapter5Remediation.md#p3-03)。

<a id="pacbf-118"></a>

## 反例 118 · 辅助罚权初值为正不保证全程非负

**原书位置与目标。** 第 6 章 PDF 第 92 页（书页 76），式 (6.9) 后的辅助初值说明，以及第 93–94 页定理 6.1 对辅助 HOCBF 的使用。考察 $m=3$ 时第一罚权的相对阶二辅助块。问题是仅有 $p(0)>0$ 和全程执行式 (6.11)，能否推出 $p(t)\ge0$。

令 $\dot p=q,\ \dot q=\nu$，两个辅助增益均取恒等函数。高阶量为 $\phi_1=q+p$ 和 $\phi_2=\nu+2q+p$。采用[全局 Lipschitz 反馈](../Tests/Counterexamples/PACBFInitial.lean#L37) $\nu=-2q-p$，故[末层](../Tests/Counterexamples/PACBFInitial.lean#L47)恒等于零。闭环有[全局解](../Tests/Counterexamples/PACBFInitial.lean#L43)。对初值 $(1,-3)$，

$$
p(t)=(1-2t)e^{-t},\qquad \phi_1(t)=-2e^{-t}.
$$

| 核查项 | 结果 |
| --- | --- |
| 相对阶与辅助证书 | [相对阶二、书式与递归式 HOCBF 证书](../Tests/Counterexamples/PACBFInitial.lean#L123)同时成立 |
| 初始层 | $p(0)=1>0$，但 $\phi_1(0)=-2$，未落入完整辅助交集 |
| 首次越界 | $p(1/2)=0$，且[严格负值恰好出现在](../Tests/Counterexamples/PACBFInitial.lean#L112) $t>1/2$，例如 $p(1)=-e^{-1}$ |
| 边界对照 | [初值 $(1,-1)$](../Tests/Counterexamples/PACBFInitial.lean#L98) 满足 $\phi_1(0)=0$，罚权全程非负 |

**参数化加强。** 同一反馈下，$p(t)=(p_0+(p_0+q_0)t)e^{-t}$。若 $p_0\ge0$ 而 $p_0+q_0<0$，可[显式选取有限时刻](../Tests/Counterexamples/PACBFInitial.lean#L68)使括号为 $-1$。反方向用完整辅助初值和末层约束保持非负。Lean 已证明[给定初态的所有全时解上罚权非负的充要条件](../Tests/Counterexamples/PACBFInitial.lean#L77)为 $p_0\ge0$ 且 $p_0+q_0\ge0$。

**独立登记的理由。** 复用[反例 42 的双积分器轨迹](../Tests/Counterexamples/AuxiliaryBounds.lean)，本项去掉上界，专门核查单侧罚权、初始层和指定反馈的充要条件。它否定辅助初值可任意选取的读法。若已将全时非负作为假设，该轨迹不满足前提，不能据此推翻整个定理。一般相对阶下可要求每条辅助链的全部高阶初值，或直接提供沿解非负的独立证明。见[定理 6.1 证明边界](Chapter6Coverage.md#safety)。

<a id="pacbf-119"></a>

## 反例 119 · 非负末罚权允许有限时间触零

**检验对象**　定理 6.2 的充分方向（书页 79，PDF 第 95 页）。即使原障碍初值严格为正，沿解逐时执行非负约束也可能只保证非负。这里没有对末罚权施加有限区间上界。

在单积分器 $\dot x=u$ 上取 $b=x$、$U=[-2,2]$、$\alpha(s)=s$。阶数为一，辅助块为空。零输入见证主链交集上每个非负末罚权的上确界条件。[递归证书](../Tests/Counterexamples/PACBFContact.lean#L62)和[原书行证书](../Tests/Counterexamples/PACBFContact.lean#L104)均成立。记 $s_+=\max(s,0)$，取

$$
x(t)=(1-t)_+^2,\qquad u(t)=-2(1-t)_+,\qquad
r(t)=\begin{cases}2/(1-t)&t<1,\\0&t\ge1.\end{cases}
$$

[反馈为全局 Lipschitz](../Tests/Counterexamples/PACBFContact.lean#L119)，在 $t=1$ 两侧的状态导数均趋于零，[联合解](../Tests/Counterexamples/PACBFContact.lean#L131)覆盖整个非负时间轴。沿解 $u+r x=0$，$x(0)=1$，但从 $t=1$ 起 $x=0$。[完整见证](../Tests/Counterexamples/PACBFContact.lean#L205)与[否定命题](../Tests/Counterexamples/PACBFContact.lean#L225)均已验证。对这条轨迹，任何通过实际行的罚权在 $0\le t<1$ 上都必须满足 $r(t)\ge 2/(1-t)$，因此[换一个可行罚权也无法取得有限上界](../Tests/Counterexamples/PACBFContact.lean#L183)。

**适用范围**　反馈的联合准入沿这条解检查。若要求末罚权也连续、在每个有限前缀有界或属于更小的许可函数类，须重新核对反例的适用性。本例不违反非负安全。见[严格保持条件](Chapter6Coverage.md#strict-comparison)。

<a id="pacbf-120"></a>

## 反例 120 · 严格正轨迹未必允许全时一致有界的罚权

**检验对象**　定理 6.2 必要方向证明中对比值上界的使用。复用反例 119 的紧输入盒和一阶系统。取

$$
x(t)=e^{-t^2},\qquad u(t)=-2t e^{-t^2},\qquad t\ge0.
$$

[全时解](../Tests/Counterexamples/PACBFRatio.lean#L50)满足 $0<x(t)\le1$、$u(t)\in[-2,2]$，且[反馈全局 Lipschitz](../Tests/Counterexamples/PACBFRatio.lean#L73)。恒等增益下，[实际行](../Tests/Counterexamples/PACBFRatio.lean#L88)等价于 $r(t)\ge2t$。这给出三个量词不同的答案。

| 问题 | Lean 结论 |
| --- | --- |
| 固定 $T\ge0$，在 $[0,T]$ 上能否取常数 $c$？ | [当且仅当 $c\ge2T$](../Tests/Counterexamples/PACBFRatio.lean#L96) |
| 整条射线上能否选一条连续罚权？ | [取 $r(t)=2t$](../Tests/Counterexamples/PACBFRatio.lean#L104)，实际行处处取等 |
| 能否换一个固定的项目 Class K 增益，使罚权全时有统一上界？ | [不能](../Tests/Counterexamples/PACBFRatio.lean#L114)。在 $[0,1]$ 上 $\alpha(x)\le Lx$，若 $r(t)\le M$，则 $2t\le ML$ 与时间无上界矛盾 |

[完整见证](../Tests/Counterexamples/PACBFRatio.lean#L136)表明状态与输入落在闭有界区间内，仍可能有 $\alpha(x(t))\to0$，不能仅据闭性宣称比值全时有界。本例保留了每个有限区间上的上界，也保留了全时连续选权。见[最小罚权判据](Chapter6Coverage.md#weight-choice)。

<a id="pacbf-121"></a>

## 反例 121 · 正且有界的罚权无法替代主链高阶初值

**检验对象**　定理 6.2 中仅由 $b(x(0))>0$ 推出严格保持的读法。反例 118 考察辅助链，本例固定一条合格的辅助轨迹，只让主链第一递推量在起点失效。

对 $\dot x=v,\ \dot v=u,\ b=x$ 取恒等增益，$p_1=p_2=1$、$\dot p_1=\nu=0$。令 $u=-x-2v$，则 $\psi_1=v+x$，$\psi_2=u+2v+x=0$。从 $(x_0,v_0)=(1,-2)$ 出发，

$$
x(t)=(1-t)e^{-t},\qquad v(t)=(t-2)e^{-t},\qquad \psi_1(t)=-e^{-t}.
$$

[两种证书、全局 Lipschitz 反馈、实际解、联合输入及辅助初值](../Tests/Counterexamples/PACBFMainInitial.lean#L103)都已核查。虽然实际末行恒等于零，$\psi_1(0)=-1$ 使主链初值不完整。物理输出于 $t=1$ 触零，随后为负。

**精确修正**　对该反馈的整族[显式解](../Tests/Counterexamples/PACBFMainInitial.lean#L74)，全程物理严格正当且仅当 $x_0>0$ 且 $x_0+v_0\ge0$，允许第一递推量初值为零。该判据针对指定反馈。参见[一般增广轨迹的充分条件](Chapter6Coverage.md#joint-strict)。

**第 6.2.2 节的过程检验**　[反例 133](#pacbf-133)在完整的增广优化约束下复用这条轨迹，证明即使三种积分目标均可积，缺失一级初值仍会使原问题的物理安全投影失效。

**第 6.2.3 节的恢复检验**　原书第 87 页（PDF 第 103 页）讨论噪声使 $\psi_1$ 暂时为负之后的恢复。以进入负值后的某一时刻为局部起点，上述实际解给出 $\dot\psi_1=e^{-t}>0$，但[任意有限时刻都有 $\psi_1(t)<0$](../Tests/PACBFRecovery.lean#L36)。进一步只把末权重改成 $p_2=1/2$，同一条轨迹上[实际主行严格为正](../Tests/PACBFRecovery.lean#L54)。尽管 $\dot\psi_1+p_2\psi_1=e^{-t}/2>0$，其[累计加权余量](../Tests/PACBFRecovery.lean#L73)在任何有限时刻仍小于初始亏损 1。

因此，从负值开始严格递增不足以保证有限时间恢复。若 $p_2\ge0$ 且实际主行在整个考察区间上有统一下界 $\varepsilon>0$，在[恢复定理](../ILeanSafeAutonomyCBF/Adaptive/Recovery.lean#L134)的正则性和解时域条件下，从 $a$ 时刻的负值出发，至迟在 $a-\psi_1(a)/\varepsilon$ 触零，随后在该区间内严格为正。参见[恢复的精确积分判据](Chapter6Coverage.md#acc-recovery)。此处检验从负值恢复的推理，未模拟噪声导致首次越界的过程。

<a id="pacbf-122"></a>

## 反例 122 · 提前激活的唯一最优采样输入仍可使后继无解

**检验对象**　[定理 6.3](Chapter6Coverage.md#theorem63) 的一种采样读法。每次优化在采样点满足 (6.11) 和真实主行，以执行行同时取等定义激活，之后将控制零阶保持。物理可行时域从同一原始初态出发计算。[Lean 汇总命题](../Tests/Counterexamples/PACBFActivation.lean#L168)连接证书、初态、时域、最优性、转移和失败结论。

**系统与证书**　取 $b=x$，物理输入 $0\le u\le1$，辅助输入 $\nu\in\mathbb R$，末罚权 $r\ge0$。

$$
\dot x=v,\qquad
\dot v=-2+\big[1+(1+v/2)^2\big]u,\qquad
\dot p=\nu,\qquad
g(x)=\frac{2x^3}{1+x^2}.
$$

物理输入系数处处为正。定义 $\psi_1=v+p g(x)$，末增益为恒等函数。辅助行和主行分别为

$$
\nu+p/2\ge0,\qquad
-2+\big[1+(1+v/2)^2\big]u+\nu g(x)+p g'(x)v+r\psi_1\ge0.
$$

[真实递推](../Examples/PACBFActivation.lean#L190)与[独立展开](../Examples/PACBFActivation.lean#L220)相等。$x>0$ 时可取充分大的 $\nu$，$x=0$ 且 $\psi_1\ge0$ 时有 $v\ge0$，可取 $u=1,\nu=-p/2$。[定义 6.1 的证书](../Examples/PACBFActivation.lean#L271)覆盖整个主链区域和所有 $r\ge0$。

**时域与首步**　从 $(x,v,p)=(1,0,1)$ 出发，物理控制 $u=1$ 保持 $(x,v)=(1,0)$。[物理可行前缀](../Tests/PACBFPhysical.lean#L79)覆盖任意非负有限长度，故在 $[0,2]$ 内有 $t_{\rm fea}=2$。取 $p^*=1/4,\ r^*=5/2,\ \epsilon=1$，$C(s)=s^2$。四个权重均为 $1/4$，物理、辅助、松弛和末罚权的尺度分别为 $1,1,1,3$。初始约束化为

$$
\nu\ge-1/2,\quad 2u+\nu+r\ge2,\quad (3/2)\nu+9/16\le\delta.
$$

损失为 $u^2/4+\nu/4+\delta^2/4+(r-5/2)^2/36$。线性项下界为 $-1/8$，其余三项非负。取 $(u,\nu,r,\delta)=(0,-1/2,5/2,0)$，松弛行左端为 $-3/16$，两条障碍行同时取等，损失恰达下界。取等锁定每一分量，故为[唯一最优解](../Tests/Counterexamples/PACBFActivation.lean#L93)，[首次激活](../Tests/Counterexamples/PACBFActivation.lean#L118)在 $t_a=0<2$。

**保持与失败**　[保持一秒的实际增广解](../Examples/PACBFActivation.lean#L304)为 $x=1-t^2,\ v=-2t,\ p=1-t/2$。闭段上 $x\ge0,\ p\ge1/2$，但辅助行余量为 $-t/4$。到 $t=1$ 时，$x=0,\ v=-2,\ \psi_1=-2,\ g(0)=g'(0)=0$。新决策的主行至多为

$$
-2+u-2r\le-1 .
$$

[后继无解](../Tests/Counterexamples/PACBFActivation.lean#L110)与辅助输入或 CLF 松弛量的大小无关。到达边界时仍满足 $b\ge0$，却已离开完整主链区域。

**适用边界**　[上确界核查](../Tests/Counterexamples/PACBFActivation.lean#L123)证明在 $x>0$ 时，按 (6.12) 原联合域逐字求上确界会得到 $+\infty$。本例使用实际输入取等。又因[辅助行一经保持即失效](../Tests/Counterexamples/PACBFActivation.lean#L141)，它不满足全段执行的前提。修正版见[保持端点条件与有限步归纳](Chapter6Coverage.md#theorem63)。

<a id="pacbf-123"></a>

## 反例 123 · 降低目标罚权可能失去第二个采样点的可行性

**检验对象**　[备注 6.3](Chapter6Coverage.md#remark63) 的有限两节点读法。采用 $m=1$，排除辅助链和松弛变量的影响。主障碍 $b=x$，$\dot x=-1-2y+u,\ \dot y=u$。[定义 6.1 的证书](../Tests/PACBFRemark.lean#L72)使用无限制的静态输入，实际决策按 (6.17) 另加 $0\le u\le1$。因此证书本身不保证收紧盒后的实取。

从 $(1,0)$ 出发，设 $0\le a<1/2$，目标 $q=1-2a$，最小化 $(u^2+(r-q)^2)/2$，初始主行为 $u+r\ge1$。[代价差下界](../Tests/PACBFRemark.lean#L176)和[唯一性](../Tests/PACBFRemark.lean#L192)确定 $u=a,\ r=1-a$。所有目标首次激活均为 0。[一秒保持](../Tests/PACBFRemark.lean#L269)得到 $x(t)=(1-t)(1+at)\ge0,\ y(t)=at$，终点为 $(0,a)$。此时主行 $-1-2a+u\le-2a$ 与新末罚权无关。

| 目标 | 唯一首步 $(u,r)$ | 终点 | 第二节点 |
| --- | --- | --- | --- |
| $1$ | $(0,1)$ | $(0,0)$ | 必须取 $u=1$，$(1,1)$ 最优 |
| $1/2$ | $(1/4,3/4)$ | $(0,1/4)$ | 最大余量 $-1/2$，无解 |

[两组同初态比较](../Tests/PACBFRemark.lean#L280)表明首个节点的目标改变了后继状态。在同一冻结状态上，硬域不变时仍有[重设目标的可行性等价式](TheoremIndex.md#pacbf-051)。本例只检查两个节点，未证明较大目标从激活开始在无限时域持续满足原备注的饱和要求。该问题另见[反例 135](#pacbf-135)。

<a id="pacbf-124"></a>

## 反例 124 · 采样点允许的制动力在零阶保持中立即越界

**检验对象**　[第 6.2.3 节式 (6.23)](Chapter6Coverage.md#acc-force)（原书第 83 页，PDF 第 99 页）。记 $U(t)=[-c_d(t)Mg,c_a(t)Mg]$。每个时刻都可以重新选择一个允许的力 $u_t$，并不能保证采样点选中的同一个力 $u_0$ 在整段保持期间都合格。[Lean 汇总命题](../Tests/Counterexamples/PACBFForce.lean#L43)给出一个满足 $u_0\in U(0)$ 却对所有 $t>0$ 都有 $u_0\notin U(t)$ 的例子。

**参数与时间范围**　取 $M=1650\,\mathrm{kg}$、$g=9.81\,\mathrm{m/s^2}$、$c_a=0.4$、采样周期 $h=0.1\,\mathrm{s}$。以制动能力开始下降的时刻为局部时间零点。图 6.1 给出 $c_d$ 从 $0.37$ 降至 $0.2$。本例为压力测试，自行选定在一个采样周期内线性下降，斜率为 $-1.7\,\mathrm{s^{-1}}$，原图未给出这一斜率。采用[严格正、全局 Lipschitz 的制动系数](../Examples/PACBFForce.lean#L27)

$$
c_d(t)=\max\{0.2,\ 0.37-1.7\max(t,0)\}.
$$

**越界证据**　令 $\ell(t)=-c_d(t)Mg$，取 $u_0=\ell(0)=-5989.005\,\mathrm N$。它同时满足车辆静态力界和起点时变力界。保持该力时，[下界与命令的差](../Tests/Counterexamples/PACBFForce.lean#L22)为

$$
\ell(t)-u_0=\frac{550341}{20}\,t\ \mathrm N,\qquad 0\le t\le h
$$

其中 $t$ 按秒计。该差在任意正的段内时刻都严格为正，故即使只检查半开段 $[0,h)$，保持命令仍会越界。到达 $h$ 时差为 $2751.705\,\mathrm N$，此后下界维持在 $\ell(h)$，[原命令始终不再允许](../Tests/Counterexamples/PACBFForce.lean#L29)。

**精确修正**　对这个单调收紧的输入盒，[整段允许的常力](../Examples/PACBFForce.lean#L101)恰为

$$
\bigcap_{t\in[0,h]} U(t)=U(h)=[-3237.3,\ 6474.6]\,\mathrm N.
$$

最强的整段允许制动命令是 $u_*=-3237.3\,\mathrm N$。在起点将下界抬高 $2751.705\,\mathrm N$ 可精确得到 $u_*$，[Lipschitz 余量检验](../Tests/Counterexamples/PACBFForce.lean#L59)在此例取到锐界。对非单调力界，可分别求[下界最大时刻和上界最小时刻](../ILeanSafeAutonomyCBF/Adaptive/TimedForce.lean#L84)，或用[整段变化率上界](../ILeanSafeAutonomyCBF/Adaptive/TimedForce.lean#L113)保守收紧。

**完整决策**　[起点可行性检验](../Tests/PACBFSample.lean#L51)采用本节初态、第一罚权 $0.1$、辅助输入零、末权 1 和一倍噪声预算。配合各自的松弛量，$u_0$ 与 $u_*$ 均通过同一个冻结程序。对任一 $t>0$，[任何保留原力的决策](../Tests/PACBFSample.lean#L39)均无法通过物理力界。

**适用范围**　失效的是指定保持命令。始终存在满足力界的共同输入，例如[零力](../ILeanSafeAutonomyCBF/Adaptive/TimedForce.lean#L75)。本例没有假设 QP 必定选择 $u_0$，也没有由单一力界的越界推断联合 QP 无解或车辆发生碰撞。

<a id="racbf-125"></a>

## 反例 125 · RACBF 主链保持非负时，物理输出仍可越界

**检验对象**　[定义 6.2 与定理 6.4](Chapter6Coverage.md#racbf-125)（原书第 88–89 页，PDF 第 104–105 页）。若只要求初态满足式 (6.29) 的主链条件和 $r(0)>0$，即使每个时刻都执行式 (6.27) 与 (6.30) 的两条不等式，也不能保证物理输出 $b\ge0$。[Lean 汇总命题](../Tests/Counterexamples/RACBFInitial.lean#L137)同时证明本例的主链交集前向不变。

**二阶系统**　[物理系统](../Examples/RACBFSecondOrder.lean#L31)取 $b=x$，辅助系统沿用[反例 118](#pacbf-118) 的二重积分器。令 $v=\dot x,\ q=\dot r$，两条链的增益均取恒等函数。

$$
\ddot x=-2v-x+u,\quad -1\le u\le1,\qquad \ddot r=\nu,\quad \nu\in\mathbb R.
$$

[主链初值](../Examples/RACBFSecondOrder.lean#L237)检查 $\psi_0=x-r$ 和 $\psi_1=v-q+x-r$。[辅助链初值](../Examples/RACBFSecondOrder.lean#L158)检查 $\phi_0=r$ 和 $\phi_1=q+r$。各链的两个量均须非负才能直接沿用高阶保持定理。令 $h=\nu+2q+r$，则[两条末行](../Examples/RACBFSecondOrder.lean#L261)分别为 $h$ 与 $u-h$。[联合输入判据](../Examples/RACBFSecondOrder.lean#L280)为 $u\in[-1,1]$ 且 $0\le h\le u$。[定义 6.2 证书](../Examples/RACBFSecondOrder.lean#L257)覆盖整个主链区域，式 (6.30) 的[上确界为 1](../Examples/RACBFSecondOrder.lean#L332)，并在 $u=1,\ \nu=-2q-r$ 时[实取](../Examples/RACBFSecondOrder.lean#L316)。

**实际执行**　选取[全局 Lipschitz 反馈](../Tests/Counterexamples/RACBFInitial.lean#L34) $u=0,\ \nu=-2q-r$。对所有增广状态，[两条末行均为零](../Tests/Counterexamples/RACBFInitial.lean#L73)，[按原书展开后也取等](../Tests/Counterexamples/RACBFInitial.lean#L127)。闭环从每个初态都有[全时解](../Tests/Counterexamples/RACBFInitial.lean#L60)。取 $(x,v)=(r,q)=(1,-3)$ 作为初态，则

$$
x(t)=r(t)=(1-2t)e^{-t},\qquad \psi_0(t)=\psi_1(t)=0.
$$

虽然 $r(0)=1$，但[辅助一级初值](../Tests/Counterexamples/RACBFInitial.lean#L83)为 $-2$。此后 $x(t)$ [恰在 $t>1/2$ 时为负](../Tests/Counterexamples/RACBFInitial.lean#L94)，特别地 $x(1)=-e^{-1}$。沿这条轨迹的[实际控制信号](../Tests/Counterexamples/RACBFInitial.lean#L99)为 $(0,(5-2t)e^{-t})$，在 $[0,\infty)$ 上满足常数为 7 的 Lipschitz 界。

**严格内点加强**　只把初始物理位置改为 $x(0)=2$，其余初值及反馈保持不变。[实际解](../Tests/Counterexamples/RACBFInitial.lean#L164)满足

$$
\psi_0(t)=(1+t)e^{-t},\qquad
\psi_1(t)=e^{-t},\qquad x(t)=(2-t)e^{-t}.
$$

对每个有限 $t\ge0$，[两项主链余量均严格为正](../Tests/Counterexamples/RACBFInitial.lean#L172)，但 $x(3)=-e^{-3}<0$。因此，把主链初值从非负加强到严格正，仍无法补足辅助链初值。

**正例与适用范围**　仍用上述反馈，改取 $(x,v)=(2,-2),\ (r,q)=(1,-1)$。此时两链一级初值均为零，且[全程保持](../Tests/Counterexamples/RACBFInitial.lean#L217) $x(t)=2e^{-t}>r(t)=e^{-t}>0$。进一步，在本例同一反馈和对角初值 $(x,v)=(r,q)=(a,c)$ 下，[所有全时解均满足物理安全的充要条件](../Tests/Counterexamples/RACBFInitial.lean#L192)恰为 $a\ge0$ 且 $a+c\ge0$。

上述必要性限于这一族初态与反馈。一般情形下可用[完整双链初值与实际执行条件](Chapter6Coverage.md#racbf-safety)保证 $b\ge r\ge0$。若已将 $r(t)\ge0$ 单列为全程前提，本例不满足该前提。

<a id="racbf-126"></a>

## 反例 126 · 有完整可行过程，仍无法持续逐点最优

**检验对象**　[第 6.3.1 节式 (6.33)](Chapter6Coverage.md#program631)，书页 89–90，PDF 第 105–106 页。问题有一条全程可行且成本可积的轨迹。每个可行的冻结 QP 都有唯一最优解。但沿真实解连续选取逐点最优，甚至只要求在前 $3/4$ 时段这样做，也无法获得全程可行过程。Lean 汇总见[反例 126](../Tests/Counterexamples/RACBFHorizon.lean#L316)。

### 共同的模型

取 $\dot x=u,\ \dot r=\nu$，$b(x)=x$，初态 $x(0)=r(0)=1$，两链采用恒等增益，$r^\ast=\epsilon=P_r=T=1$。静态物理域及辅助域均为全空间。取 $\mathcal C(s)=s^2$，在静态证书之外施加[时变物理输入盒](../Tests/Counterexamples/RACBFHorizon.lean#L32)。盒宽 $9-8t\ge1$，端点均为 Lipschitz 函数。

$$
-3\le u\le6-8t,\qquad 0\le \nu+r\le u+x,\qquad
2(r-1)\nu+(r-1)^2\le\delta_r.
$$

[执行行](../Tests/Counterexamples/RACBFHorizon.lean#L67)与上式等价。运行成本为 $u^2+\nu^2+\delta_r^2$。这是[有限行 QP](../Tests/Counterexamples/RACBFHorizon.lean#L290)，且[只要可行便有唯一最优解](../Tests/Counterexamples/RACBFHorizon.lean#L295)。

### 为什么最优前缀无法延续

1. 在 $(1,1)$，直到 $t=3/4$ 为止，唯一最优决策均为[零三元组](../Tests/Counterexamples/RACBFHorizon.lean#L88)。沿此解，$x=r=1$。
2. 还要排除从相同初值出发的其他逐点最优解。由双链安全 $x\ge r\ge0$，可将当前最优决策与 $(0,0,(r-1)^2)$ 比较。最优松弛不超过 $(r-1)^2$，因此 $2(r-1)\nu\le0$。平方误差从零出发且非增，故 $r=1$。比较代价随即为零，从而 $u=\nu=\delta_r=0$。[前缀唯一性证明](../Tests/Counterexamples/RACBFHorizon.lean#L228)不假定反馈唯一解存在。
3. 从 $x(3/4)=1$ 开始，任何后续控制都必须遵守物理上界。用原函数作[导数比较](../Tests/Counterexamples/RACBFHorizon.lean#L164)得到
   $$x(1)\le 1+\int_{3/4}^1(6-8t)\,dt=3/4.$$
   终点 $u(1)\le-2$，故 $u(1)+x(1)\le-5/4$，与共同硬行冲突。即使随意增加松弛也[无法延续](../Tests/Counterexamples/RACBFHorizon.lean#L183)。

### 为什么原时域问题仍然可行

选择 $u=\nu=6-8t$、$\delta_r=40$，则 $x=r=1+6t-4t^2$。主行取等号，辅助末行 $7-2t-4t^2\ge1$。由 $0\le r-1\le9/4$，CLF 残差至多 $2(9/4)6+(9/4)^2=513/16<40$。Lean 验证了[真实方程、全部闭段约束和代价可积性](../Tests/Counterexamples/RACBFHorizon.lean#L146)。该轨迹是可行见证，未声称它使积分最小。

### 采样读法和结论边界

对从零开始的严格递增网格，若要求每一步的最优控制保持、采样间硬行与安全、末点可行，则[当且仅当](../Tests/RACBFRecursion.lean#L130) $\tau_N\le3/4$。若只看孤立时刻的 QP，不能用这个判据代替实际保持检查。普通控制过程和保持过程之间的量词见[递归定理与正反例](Chapter6Coverage.md#recursion631)。

本例检验从“时域问题可行”推到“逐点最优策略可以全程执行”的额外推论。它没有违反定理 6.4 的条件版，也未假设收缩后的每个输入盒在每个安全状态都保留原静态证书的可行见证。

<a id="adaptive-127"></a>

## 反例 127 · 末罚权预算与物理输入的包含方向

**检验对象**　[第 6.3.2 节](Chapter6Coverage.md#projection632)，书页 91，PDF 第 107 页。若省略设计参数的选择权限，直接主张 PACBF 的物理输入投影总包含 RACBF 的投影，即使增益和安全状态都正常，也可能失败。原书 (6.22) 的归一化尺度没有额外限制末罚权，以下把有限预算作为独立的工程变体。

**共同数据**　$\dot x=u,\ b=x,\ x=2$，静态物理输入域为 $\mathbb R$，当前输入盒 $[-4,0]$。PACBF 取一阶、恒等增益，末罚权 $p\ge0$。RACBF 取 $\dot r=\nu,\ r=1$，两条增益均为恒等函数，辅助输入和 CLF 松弛自由。两侧分别验证[定义证书和合格初值](../Tests/Counterexamples/AdaptiveComparison.lean#L74)。例如 $b-r=r=1$，松弛安全条件处于严格内点。

**比较定理的调用**　[ADA-004](TheoremIndex.md#ada-004) 在[原调用](../Tests/Counterexamples/AdaptiveComparison.lean#L179)中取 `certificates.2.1` 作为 RACBF 证书。PACBF 侧使用正斜率和联合硬域非空。[独立复验](../Tests/AdaptiveComparisonPremises.lean#L50)改用标量 RACBF 证书和 $H(-3)=-1$，得到同一真包含结论。原反例的恒等增益及两侧证书均保留。

**消元**　两侧都在实际冻结程序中保留同一个物理输入再消元。

- PACBF 要求 $u+2p\ge0$。自由时可取 $p=-u/2$，因此[覆盖整个盒](../Tests/Counterexamples/AdaptiveComparison.lean#L114)。当 $0\le p\le M$ 且 $M\ge0$ 时，[可行集](../Tests/Counterexamples/AdaptiveComparison.lean#L121)恰为 $[\max(-4,-2M),0]$。
- RACBF 要求 $u-\nu+1\ge0$ 和 $\nu+1\ge0$，即 $-1\le\nu\le u+1$。故[可行集](../Tests/Counterexamples/AdaptiveComparison.lean#L138)恰为 $[-2,0]$。

| 末罚权条件 | PACBF 投影 | 与 RACBF 比较 | 见证 |
| --- | --- | --- | --- |
| 自由非负 | $[-4,0]$ | 真超集 | $u=-3$ 在 PACBF 可用，RACBF 无辅助解 |
| $M=1/2$ | $[-1,0]$ | 真子集 | $u=-2$ 可取 $\nu=-1$，但 PACBF 要求 $p\ge1$ |
| $M=1$ | $[-2,0]$ | 相等 | 共同左端点可取 $p=1$ 或 $\nu=-1$ |
| $M=2$ | $[-4,0]$ | 真超集 | $u=-4$ 时 $p=2$ 达上界 |

[全参数定理](../Tests/Counterexamples/AdaptiveComparison.lean#L151)核验了全部 $M\ge0$ 的三种情形。临界值 1 来自本例的初态、增益和物理盒，不是普适常数。[反例主声明](../Tests/Counterexamples/AdaptiveComparison.lean#L164)还给出两个方向的集合差见证。[非零时段检验](../Tests/Counterexamples/AdaptiveComparison.lean#L192)取 $x(t)=2-3t,\ u=-3,\ p=3$。在 $[0,1/3]$ 上实际导数正确，$x(t)\ge1$，PACBF 行和输入盒全段合格，RACBF 在起点便拒绝该命令。

**结论边界**　对于原书自由罚权的取法，本例支持 PACBF 投影更大。只有另加有限上界，才可能反驳推广到不同权限的包含断言。比较特定输入集合不决定最优策略能否延续，见[共同输入盒下的四步检验](Chapter6Coverage.md#recursion632)。

<a id="racbf-128"></a>

## 反例 128 · 安全物理过程不能单独保证 RACBF-QP 可行

**检验对象**　[第 6.3.3 节](Chapter6Coverage.md#acc633)末段，书页 94，PDF 第 110 页。从一条安全物理轨迹能否直接推出每步联合 QP 都有解？本例沿用[图 6.10 的车辆参数](Chapter6Coverage.md#racbf-figures)及 $c_d=0.23$，另取初态。项目检验针对一般推论，不判断图中某一条仿真曲线是否真实发生。

**车辆与轨迹**　设 $v(0)=18.89,\ z(0)=39,\ b(0)=29,\ s(0)=-5$。令 $u(t)=-825$ N，速度与加速度扰动均为零。车辆质量 1650 kg，阻力沿用原模型。[物理解存在](../Examples/RACBFPhysical.lean#L40)，恒力在整个时域合法。先用保持段速度界排除触零，再由正阻力得 $\dot v\le-0.5$。对任意此解，[连续时间估计](../Examples/RACBFPhysical.lean#L53)给出

$$
0<v(t)\le18.89-0.5t,\qquad
b(t)\ge29-5t+t^2/4=4+(t-10)^2/4,\quad 0\le t\le30.
$$

车速不超过 30 m/s，实际车距至少 14 米。物理解与[安全下界](../Examples/RACBFPhysical.lean#L82)使用同一恒力。

**联合约束**　取 $r_a=1$，主辅两链均用增益 $(0.1,1)$。任意辅助初态 $(r,q)$ 的双末行非负都要求 $a\le1.1s+0.1(b-1)=-2.7$。实际最大制动 $u=-0.23Mg$ 只能达到 $a=-2.3676685$，与上界的差给出[精确负余量](../Tests/Counterexamples/RACBFACC.lean#L26)

$$
\max_{u\in U(0)}(C-a)=-664663/2000000=-0.3323315.
$$

因此任意 $r,q$ 都[没有合法的联合输入](../Tests/Counterexamples/RACBFACC.lean#L51)，即便辅助加速度无限制、允许调整 CLF 目标和权重，[冻结程序仍无解](../Tests/Counterexamples/RACBFACC.lean#L32)。

**适用边界**　[反例主声明](../Tests/Counterexamples/RACBFACC.lean#L37)取 $r=3,q=0$，此时 $b-r=26$，$r-r_a=2$，主链一级为 $-2.4$。本例缺少定理 6.4 所需的高阶初值，也没有满足双行的闭环控制。它排除了从物理安全单独推出联合可行的推理。补充条件涉及[双链初值、实际末行和整段力界](Chapter6Coverage.md#robust633)以及[后继的延续性](Chapter6Coverage.md#optimal633)。

<a id="pacbf-129"></a>

## 反例 129 · 例 6.2 的受限域证书不能直接扩展到主链交集

**原书与目标。** 定义 6.1、式 (6.7)、(6.12) 及例 6.2 的式 (6.15)，对应书页 75–77、80。考察[固定恒等增益的两种量词](Chapter6Coverage.md#pacbf-safe-domain)。只把上确界检验从主链与辅助链共同合格的状态扩展到整个主链交集，其余数据保持不变。

取 $\dot v=u,\dot z=2-v,\dot p=\nu$，$u\in[-1,1]$，$b=z-1$。在[状态](../Tests/Counterexamples/PACBFSACCDomain.lean#L28) $(v,z,p)=(1,1,-3)$，有 $b=0$、$s=2-v=1$、$h=s+pb=1$。[主链两层合格](../Tests/Counterexamples/PACBFSACCDomain.lean#L30)，但 $p<0$，该点不在双链安全集。辅助行要求 $\nu\ge3$。由于 $b=0$，辅助输入无法改变主行，故

$$
V=-u-3+r,\qquad \sup_{-1\le u\le1,\ \nu\ge3} V=r-2.
$$

| 末罚权 | 上确界与输入 | 含义 |
| --- | --- | --- |
| $r=0$ | $-2$，无共同输入 | 定义 6.1 要求对每个非负末权检验，此处已失败。 |
| $r=1$ | $-1$，无共同输入 | 对应例 6.2 实际使用的单位末权。 |
| $r=2$ | $0$，[取 $(-1,3)$](../Tests/Counterexamples/PACBFSACCDomain.lean#L56) | 对所有 $r$，[共同输入存在当且仅当 $r\ge2$](../Tests/Counterexamples/PACBFSACCDomain.lean#L51)。 |

[反例总命题](../Tests/Counterexamples/PACBFSACCDomain.lean#L63)同时证明[精确上确界](../Tests/Counterexamples/PACBFSACCDomain.lean#L43)、受限证书成立、递归行及相同余项的书式宽域固定增益证书均失败。负罚权仅用于检验主链交集的量词，不把它当作可接受的实际初始化。

**修正与适用范围。** 保持原恒等增益时，限定主链和全部辅助低层初值，执行同一控制对。保留上述物理初态而改取 $p(0)=0$，[真实轨迹](../Examples/PACBFSACCDomain.lean#L302)满足闭段安全条件。若必须核验原主链域，可[另选第一主增益](../Examples/PACBFSACCAlternative.lean#L115)。对本例相同的物理系统、辅助输出和阶数，[允许选择增益的 IsPACBF 成立](../Tests/PACBFSACCAlternative.lean#L13)。本反例不推翻定理 6.1 已入库的沿解安全结论。

<a id="pacbf-130"></a>

## 反例 130 · 执行行和上确界在同一采样点取零，下一程序仍不可行

**检验对象**　定理 6.3，书页 82–83。保留[反例 122](#pacbf-122)，另验[两种激活](Chapter6Coverage.md#sampled-activation)。[总命题](../Tests/Counterexamples/PACBFSampled.lean#L174)使用一秒采样、三秒实验时域，在每个采样点求解原冻结程序，保持实际输入。末罚权 $r$ 为非负决策量。

**系统与目标**　取 $b=x$，初态 $(x,s)=(1,-1)$，$u\in[-1,0]^2$。时钟 $s$ 是物理状态。第一输入系数恒为 1，故[相对阶为一](../Examples/PACBFSampledModel.lean#L77)，辅助块为空。按[真实动力学](../Examples/PACBFSampledModel.lean#L52)和[书式展开](../Examples/PACBFSampledModel.lean#L106)有

$$
\dot s=1,\qquad
\dot x=-3s^2+u_1-3s^2(1+x)u_2,\qquad F=\dot x+rx .
$$

$x\ge0$ 时取 $(0,-1)$ 达到[上确界](../Examples/PACBFSampledModel.lean#L116) $(3s^2+r)x$，对每个非负末权均成立，原[宽域证书](../Examples/PACBFSampledModel.lean#L138)通过。冻结程序[全域可行的充要条件](../Examples/PACBFSampledQP.lean#L164)为 $x\ge0$ 或 $s=0$。后一项说明仅凭 $x<0$ 并不能证明程序无解。

使用欧氏范数，输入努力上确界为 [2](../Examples/PACBFSampledQP.lean#L39)，末权目标为 4、尺度为 1。两项系数均为 $1/2$，[归一化代价](../Examples/PACBFSampledQP.lean#L55)为

$$
J(u,r)=\frac{\lVert u\rVert_2^2}{4}+\frac{(r-4)^2}{2}.
$$

它只在 $(u_1,u_2,r)=(0,0,4)$ 时为零。该决策[最优当且仅当](../Examples/PACBFSampledQP.lean#L104) $3s^2\le4x$。从原初态另取 $(0,-1/2)$ 可保持 $x=1$ 至实验结束，故[最大物理可行前缀](../Examples/PACBFSampledPaths.lean#L154)为 3 秒。它与最优执行的可延续性是不同的问题。

| 秒 | $(x,s)$ | 执行行及上确界 | 冻结程序 |
| --- | --- | --- | --- |
| 0 | $(1,-1)$ | $r=4$ 时为 [1 和 7](../Tests/Counterexamples/PACBFSampled.lean#L43) | 零输入与末权 4 唯一最优。 |
| 1 | $(0,0)$ | 二者首次在采样点同为 0。此处[上确界](../Tests/Counterexamples/PACBFSampled.lean#L49)对全部非负末权均为 0。 | [同一指令仍唯一最优](../Tests/Counterexamples/PACBFSampled.lean#L100)，且 $1<3$。 |
| 2 | $(-1,1)$ | 任意合法物理输入的主行为 $-3+u_1-r$，[上确界](../Tests/Counterexamples/PACBFSampled.lean#L134)为 $-3-r\le-3$。 | 无可行决策。 |

零输入的[唯一保持轨迹](../Examples/PACBFSampledPaths.lean#L48)为 $s=t-1,\ x=(1-t)^3$。第一个保持段物理安全，[一步递归成立](../Tests/Counterexamples/PACBFSampled.lean#L152)，[两步递归失败](../Tests/Counterexamples/PACBFSampled.lean#L169)。实际行 $(1-t)^2(1-4t)$ 于 $1/4$ 秒首次取零，在 $(1/4,1)$ 为负。故[首次采样取等](../Tests/Counterexamples/PACBFSampled.lean#L76)和[连续时间首次取等](../Tests/Counterexamples/PACBFSampled.lean#L64)必须区分。该反例不否定要求整段逐时执行的版本。

**激活点的精确修正**　在第 1 秒，当前合法决策必须有 $u_1=0$。记 $v=u_2\in[-1,0]$。对每个这样的决策，[保持解存在](../Examples/PACBFSampledBoundary.lean#L77)且[唯一](../Examples/PACBFSampledBoundary.lean#L83)。当 $v=0$ 时，任意 $d>1$ 都有 $x(d)=(1-d)^3<0$。[缩短第二个保持段仍会失败](../Tests/Counterexamples/PACBFSampled.lean#L114)。当 $v<0$ 时，

$$
x(d)=\frac{1+v}{v}\left(\exp(-v(d-1)^3)-1\right).
$$

因此任意 $d>1$，从这一激活点出发，[后继程序可行](../Examples/PACBFSampledBoundary.lean#L131)与[整段安全且执行真实行](../Examples/PACBFSampledBoundary.lean#L146)都等价于 $v=-1$。仅在此状态补入 $u_2=-1$，[修正后的可行域](../Examples/PACBFSampledBoundary.lean#L169)恰好保留有保持解且所有保持解都能继续的决策。目标函数不变，[唯一最优解](../Examples/PACBFSampledBoundary.lean#L208)为 $(0,-1,4)$，[代价](../Examples/PACBFSampledBoundary.lean#L199)为 $1/4$，整段保持 $x=0$。这个点上的判据只针对从该点出发的一段。

**一次改动后的多步延续**　[修正程序](../Examples/PACBFSampledContinuation.lean#L23)仅在第 1 秒且状态为 $(0,0)$ 时增加 $u_2=-1$，[每个节点的目标函数保持不变](../Examples/PACBFSampledContinuation.lean#L26)。自此沿 $x=0,\ s=t-1$ 运行。对 $t>1$，原程序要求 $u_1-3s^2(1+u_2)\ge0$，而 $u_1\le0,\ 1+u_2\ge0$。这已经[强制 $u_1=0,\ u_2=-1$](../Examples/PACBFSampledContinuation.lean#L32)，目标再选出 $r=4$。所有真实保持解都到达[同一个边界后继](../Examples/PACBFSampledContinuation.lean#L67)。因此，从原初态开始，[修正程序对任意有限步递归可行](../Examples/PACBFSampledContinuation.lean#L97)，三秒实验对应三次转移。此修正保留了第一个保持段内执行行曾为负的事实。其他系统或初值须另查[一般的多步条件](Chapter6Coverage.md#sampled-recursion)。

<a id="pacbf-131"></a>

## 反例 131 · 初始唯一最优的 PACBF 命令在保持中立即违反鲁棒主行

**反驳的推断**　给定满足式 (6.23) 的恒定力盒，若一倍扰动下的收紧 QP 有唯一最优解，则固定其物理力、第一罚权导数和末权，可以在整个首段维持同一鲁棒主行。参见[汇总定理](../Tests/Counterexamples/PACBFHold.lean#L34)及[报告第 11 页](第6章_自适应控制障碍函数理论库只读审查报告_92558e0.pdf#page=11)。这是对[库内冻结模型](Chapter6Coverage.md#acc-robust)的采样推论的检验。原书第 83–87 页给出了参数和仿真，未指定本库的鲁棒收紧程序。

**同一完整优化问题**　取 $v_0=20,\ z_0=100,\ p_0=0.1,\ b_0=90,\ s_0=-6.11$，$c_d=0.23,\ c_a=0.4$，力以 N 计。令 $\rho=2,\ \sigma=0.45,\ H=s-\rho+pb$，初始 $H_0=0.89$。用 $\eta=e^{-12}$、$D=(0.4g)^2$，沿用[完整目标](../Examples/PACBFACC.lean#L34)及两项软约束。记 $a=(u-200.1)/1650$，其中 $200.1$ 是初始阻力。为同时检查修正程序，要求主行 $R\ge m$，原问题取 $m=0$。

$$
\begin{aligned}
D J &= \eta\big[(u/1650)^2+2\nu+\delta_v^2\big]
       +\tfrac12\big[\delta_p^2+(r-1)^2\big],\\
90\nu &\ge a+1.261-0.89r+m,\qquad \nu\ge-0.1,\quad r\ge0,\\
\delta_p&\ge0,\qquad \delta_v\ge160-8a>0.
\end{aligned}
$$

对任意 $m\ge0$，[最优候选](../Examples/PACBFHoldData.lean#L28)取
$$
u_*=6474.6,\quad a_*=(u_*-200.1)/1650,\quad
r_*=1+1.78\eta/90,\quad
\nu_m=(a_*+1.261-0.89r_*+m)/90,\quad
(\delta_p,\delta_v)=(0,160-8a_*).
$$

[完整可行性](../Examples/PACBFHoldOptimum.lean#L49)包括力盒和辅助行。令 $d=a_*-a,\ q=160-8a,\ E=90\nu-a-1.261+0.89r-m$。将[目标差逐项分解](../Examples/PACBFHoldOptimum.lean#L77)得

$$
D(J-J_*)=\eta\left[d(65d+G)+E/45+(\delta_v-q)(\delta_v+q)\right]
+\tfrac12\left[\delta_p^2+(r-r_*)^2\right],
\qquad G=2560-128a_*-2u_*/1650-1/45>0.
$$

每项非负。等号依次固定力、主行余量、两项松弛与末权，因此[最优解唯一](../Examples/PACBFHoldOptimum.lean#L146)。这里没有把参考归一化常数改作决策上限。

**一个实际的允许扰动**　取 $(w,e)=(-2,0.45)$ 并保持 $(u_*,\nu_0,r_*)$，使 $p(t)=0.1+\nu_0t$。对每对允许的连续扰动，带物理阻力的解在 $[0,0.1]$ 上[存在](../Examples/PACBFHoldFlow.lean#L144)且[唯一](../Examples/PACBFHoldFlow.lean#L160)。这个常值扰动使[鲁棒下界恰等于实际导数行](../Examples/PACBFHoldDerivative.lean#L42)。用 $F_R'(20)=15$、$\dot b(0)=-8.11$ 及 $\dot p=\nu_0$，得到

$$
R(0)=0,\quad H'(0^+)=-0.89r_*,\qquad
R'(0^+)=\left(15/1650-0.1\right)(a_*+0.45)-16.22\nu_0-0.89r_*^2.
$$

[严格界](../Examples/PACBFHoldDerivative.lean#L100)为 $-2.03<R'(0^+)<-2.02$。因此存在 $0<\varepsilon\le0.1$，每个 $0<t<\varepsilon$ 均有 $R(t)<0$。[即使重新选择两项松弛](../Tests/Counterexamples/PACBFHold.lean#L25)也不能修复这组三个固定决策。

**结论边界**　对所有允许扰动，整段仍有 $b\ge89.1$ m、$H\ge0.37$，[重新选择决策时每个冻结程序仍可行](../Examples/PACBFHoldReserve.lean#L60)。这与[反例 130](#pacbf-130)的后继无解不同，也与[反例 124](#pacbf-124)的力盒收缩不同。这里的力始终合法。失效的是保持命令的微分不等式，不能推出碰撞、下一程序无解或仿真失败概率。只缩短到另一个正采样间隔无法消除起点右侧的失效。[保持裕量和备用反馈](Chapter6Coverage.md#hold-margin)分别给出首段和多步修正。首段的[临界裕量](../Examples/PACBFHoldThreshold.lean#L88)严格为正，取其一半仍不足。

<a id="racbf-132"></a>

## 反例 132 · RACBF 唯一最优输入在首段立即违反辅助硬约束

**待检验的推断**　全幅扰动下，若最初的鲁棒 QP 有唯一最优解、两条硬行均合格，保持该输入对是否足以满足首段执行条件？[汇总定理](../Tests/Counterexamples/RACBFHold.lean#L40)给出否定答案。参见[第 6 章初审第 12 页](第6章_自适应控制障碍函数理论库只读审查报告_92558e0.pdf#page=12)与[联合保持判据](Chapter6Coverage.md#joint-hold)。

**适用范围**　原书第 6.3.3 节，印刷第 91–94 页。第 93 页比较实验取 $c_d=0.23$、$c_0=p_{\rm acc}=0.005$、$P_r=0.495$、$r_a=1$，扰动幅值为 $4$ 和 $0.9$。第 93 页的第一主增益为 $0.1$。按[正文设定与库内扰动约定](Chapter6Coverage.md#racbf-figures)，在 $(20,100,3,0)$ 处以该增益全幅收紧时[初态无解](../Tests/RACBFACCNoise.lean#L47)。[反例 128](#racbf-128)另用车辆初态 $(18.89,39)$。这里研究[主增益修正至 $0.12$ 的程序](../Examples/RACBFHoldData.lean#L21)。本例没有从图 6.10 反推控制器，也不涉及噪声出现的概率。

### 完整冻结问题与唯一性

取 $(v,z,r,q)=(20,100,3,0)$、$b=z-10=90$、$s=13.89-v=-6.11$，主链增益 $(0.12,1)$，辅助链增益 $(0.1,1)$。主链一级下界 $H=s-4-q+0.12(b-r)=0.33$。辅助一级为 $q+0.1(r-1)=0.2$。两条末行在起点同时取等号时，导出候选解。设 $a=(u-200.1)/1650$，$D=(0.4g)^2$，完整问题可写成

$$
\begin{aligned}
D J&=0.005\big[(u/1650)^2+\delta_v^2\big]+0.495\big[\nu^2+\delta_r^2\big],\\
-0.23Mg&\le u\le0.4Mg,\quad \nu\ge-0.2,\quad a+\nu\le-1.7832,\\
\delta_r&\ge0,\quad \delta_v\ge160-8a .
\end{aligned}
$$

[冻结可行的等价条件](../Examples/RACBFHoldOptimum.lean#L58)保留了两项软松弛。取 $a_*=-1.5832$，得到

$$
(u_*,\nu_*,\delta_{r*},\delta_{v*})=(-2412.18,-0.2,0,172.6656).
$$

其中力的单位为 N。对任意竞争解，令 $d=(u_*-u)/1650,\ n=\nu-\nu_*,\ S=\delta_v-\delta_{v*}$。两硬行和速度软行给出 $0\le n\le d,\ S\ge8d$。[精确目标差](../Examples/RACBFHoldOptimum.lean#L109)为

$$
\begin{aligned}
200D(J-J_*)&=d^2+99n^2+99\delta_r^2+S^2\\
&\quad +(16\delta_{v*}-2u_*/1650-40)d+(40+198\nu_*)n\\
&\quad +40(d-n)+2\delta_{v*}(S-8d).
\end{aligned}
$$

右侧每项非负。等号迫使四个决策都与候选解相同。[原完整程序的解唯一](../Examples/RACBFHoldOptimum.lean#L187)，同一分解还适用于下文的双裕量程序。

### 保持失效和终点重新求解

在 $[0,0.1]$ 内固定 $(u_*,\nu_*)$。对于段内连续、逐时满足给定幅值的每一对扰动，[四维增广解存在](../Examples/RACBFHoldFlow.lean#L117)。对任意这样的解，[辅助双积分器](../Examples/RACBFHoldFlow.lean#L57)满足

$$
q(t)=-t/5,\qquad r(t)=3-t^2/10,\qquad
A(t)=\nu_*+1.1q(t)+0.1(r(t)-1)=-0.22t-0.01t^2.
$$

于是 $A(0)=0$，在每个 $0<t\le0.1$ 均有 $A(t)<0$，终点为 $-0.0221$。这与物理扰动的取值无关。即使允许两项松弛随时重选，[固定输入对仍不可行](../Examples/RACBFHoldJoint.lean#L88)。因此连要求段内合格的一步 `Run` 都不成立。

**哪些性质仍然成立**　[实际轨迹](../Examples/RACBFHoldEndpoint.lean#L72)满足 $b\ge1$ 和受扰一级非负。若可同时重选两个输入，则[投影裕量](../Examples/RACBFHoldEndpoint.lean#L30)在整段至少为 $0.7$，包括终点在内的每个时刻均[有最优解](../Examples/RACBFHoldEndpoint.lean#L79)。这项投影裕量与旧命令的辅助残差是两个不同的量。反例不否定带 `Held` 假设的递归定理，也不表示车辆发生碰撞。

### 为什么还要同时检查主行

只把辅助行初始裕量提高到 $0.02$，最优命令变为 $(-2445.18,-0.18)$。此时辅助行全段合格。取常扰动 $(w,e)=(-4,0.9)$，实际主行 $B$ 满足 $B(0)=0$，且
$$
B'(0^+)=-79203/343750<0.
$$
[只加辅助裕量的检验](../Tests/RACBFHoldReserve.lean#L23)证明，充分小的正时刻主行立即失败。这是反例 132 的补充检验。再预留主行裕量 $0.07$ 后，[双裕量正例](../Tests/RACBFHoldReserve.lean#L45)在所有允许扰动下覆盖首个闭段。另见[备用反馈的有限步保证](Chapter6Coverage.md#joint-hold)。

<a id="pacbf-133"></a>

## 反例 133 · 增广可行过程缺少主链初值时的投影失效

**待检验的推断**　给定式 (6.21)–(6.22) 的增广可行过程，若只要求 $b(x(0))>0$ 和辅助链初值合格，能否省去主链的高阶初值，仍推出原物理过程可行？[汇总定理](../Tests/Counterexamples/PACBFProcess.lean#L189)给出否定答案。

**与反例 121 的关系**　[原例](#pacbf-121)检验严格安全。这里复用[同一条轨迹](../Tests/Counterexamples/PACBFMainInitial.lean#L90)和[同一个反馈](../Tests/Counterexamples/PACBFMainInitial.lean#L24)，将标量辅助输入[写成单通道输入](../Tests/Counterexamples/PACBFProcess.lean#L58)，新增时变输入盒、跟踪行、积分目标及两个完整过程谓词的检验。失败的结论是原问题要求的非负安全，故独立登记。

取 $\dot x=v,\ \dot v=u,\ \dot p=\nu_1$，$b=x$，全部增益取恒等函数。规定 $T=2$、$(x_0,v_0,p_0)=(1,-2,1)$，$u=-x-2v$，$p=r=1$，$\nu_1=0$。于是

$$
x(t)=(1-t)e^{-t},\qquad v(t)=(t-2)e^{-t},\qquad u(t)=(3-t)e^{-t}.
$$

| 检验项 | 在 $[0,2]$ 上的证据 |
| --- | --- |
| 证书与初值 | [全域证书](../Tests/Counterexamples/PACBFProcess.lean#L71)、[正则性](../Tests/Counterexamples/PACBFProcess.lean#L81)及符号条件成立。$p(0)=1$，$b(0)=1$，但 $\psi_1(0)=-1$。 |
| 时变输入 | [上下限](../Tests/Counterexamples/PACBFProcess.lean#L95)取 $-3$ 和 $\max(1,3-\max(t,0))$，均为 Lipschitz 函数。本段上 $0\le u(t)\le 3-t$，通过[逐时检验](../Tests/Counterexamples/PACBFProcess.lean#L137)。 |
| 实际执行 | 辅助行 $\nu_1+p=1$。跟踪误差 $p-2=-1$，$V=(p-2)^2=1$，故 $\dot V+V=1=\delta_1$。实际主行 $u+2v+x=0$。两路实际解与所有行组成[增广可行过程](../Tests/Counterexamples/PACBFProcess.lean#L146)。 |
| 积分代价 | [目标数据](../Tests/Counterexamples/PACBFProcess.lean#L103)取 $C(s)=s^2$，末权目标为 1，四个系数均为 $1/4$。尺度为 $(9,1,1,1)$，其中 9 是[参考盒](../Tests/Counterexamples/PACBFProcess.lean#L112) $[-3,3]$ 上的能耗上确界。沿该过程三项被积函数为 $u^2$、$u^2+1/4$、$u^2/36+1/4$，[分别可积](../Tests/Counterexamples/PACBFProcess.lean#L168)。 |

**输入集与代价的范围**　全域证书使用系统的静态输入集 $\mathbb R$。有限时变盒是设计另加的约束，须再核对实际的 $u(t)$。能耗尺度的参考集合取整个时域内输入盒的并集 $[-3,3]$。沿例子分别检查三项目标的可积性，没有假定式 (6.21) 和式 (6.22) 的两组系数满足共同正比例标定。

**失效原因**　$\psi_1(t)=v(t)+x(t)=-e^{-t}$。末行取等号只能使这一负值趋近零。$b(1)=0$，此后物理输出转负，特别是 $b(2)=-e^{-2}<0$。因此同一投影满足 `Admissible`，却不满足 `OriginalFeasible`。这只否定删去主链初值后的普遍推论，未排除其他控制在同一初态下满足安全约束。

[正例](LibraryUsage.md#pacbf-process)仅改变初速度，保持系统、增益、输入盒、目标和控制律，得到 $\psi_1(0)=1$。完整条件及证明见[过程投影](Chapter6Coverage.md#pacbf-process)与 [PACBF-105](TheoremIndex.md#pacbf-105)。

<a id="racbf-134"></a>

## 反例 134 · RACBF 双链始终合格，闭环仍在有限时间逃逸

**待检验的推断**　定理 6.4 的反馈若全局 Lipschitz、在所有状态都选取合法输入，且完整双链初值合格，能否仅据此推出从该初值出发存在全时安全解？[反例汇总](../Tests/Counterexamples/RACBFEscape.lean#L100)给出否定答案。这里全时指从 $t=0$ 起覆盖整个 $[0,+\infty)$。

**模型与证书**　取[一阶系统](../Examples/RACBFEscape.lean#L25)
$$
\dot x=x^2-x+u,\qquad \dot r=\nu,\qquad
u\in[-1,1],\quad \nu\in\mathbb R,\qquad k(t,x,r)=(0,-r).
$$
物理障碍、松弛输出和两条增益均取恒等映射。[联合安全集](../Examples/RACBFEscape.lean#L52)为 $0\le r\le x$。[反馈](../Examples/RACBFEscape.lean#L41)的 Lipschitz 常数为 1。辅助行 $\dot r+r=0$，[主行](../Examples/RACBFEscape.lean#L102)为 $\dot x-\dot r+x-r=x^2\ge0$。因此[全域执行与证书](../Examples/RACBFEscape.lean#L113)成立，任一安全起点的解在[已有的闭时间段](../Examples/RACBFEscape.lean#L134)上保持安全。联合场局部 Lipschitz，却在安全集上也[超过任意仿射增长上界](../Tests/Counterexamples/RACBFEscape.lean#L34)。

**精确阈值**　记 $D(t)=x_0+(1-x_0)e^t$。在 $D(t)>0$ 的区间内，[显式解](../Examples/RACBFEscapeFlow.lean#L36)为
$$
x(t)=\frac{x_0}{D(t)},\qquad r(t)=r_0 e^{-t}.
$$

| 问题 | Lean 验证的充要条件 |
| --- | --- |
| 任意初态的[全时解存在性](../Tests/Counterexamples/RACBFEscape.lean#L56) | $x_0\le1$，对 $r_0$ 没有要求。 |
| [全时联合安全解存在性](../Tests/Counterexamples/RACBFEscape.lean#L61) | $0\le r_0\le x_0\le1$，含 $x_0=1$。 |
| $0\le r_0\le x_0$ 且 $x_0>1$ 时，[闭段 $[0,d]$ 上有安全解](../Tests/Counterexamples/RACBFEscape.lean#L76)，$d\ge0$ | $d<\tau$，其中 $\tau=\log(x_0/(x_0-1))$。 |

当 $x_0\le1$ 且 $t\ge0$ 时，$D(t)=1+(1-x_0)(e^t-1)\ge1$，因此[显式解在整个半轴上成立](../Examples/RACBFEscapeFlow.lean#L84)。此步不要求初值安全。若再要求联合安全，则 $t=0$ 给出必要的初值约束，双链不变性保证其充分性。

**为何不能换一条解延拓**　对任意闭段解令 $H(t)=x(t)D(t)-x_0$。有 $H'=xH$、$H(0)=0$。在该段上 $x$ 连续有界，由 Grönwall 估计得[恒等式](../Examples/RACBFEscapeFlow.lean#L125) $x(t)D(t)=x_0$。这一推导没有先除以 $D(t)$。若解到达 $\tau$，左端为零，右端大于 1，矛盾。在 $[0,\tau)$ 上 $D(t)>0$，且 $D(t)\to0^+$，故[任意覆盖该半开区间的解](../Tests/Counterexamples/RACBFEscape.lean#L94)均满足 $x(t)\to+\infty$。

**独立见证**　取 $(x_0,r_0)=(2,1)$，两条初始裕量均为 1。此时 $x(t)=2/(2-e^t)$、$r(t)=e^{-t}$，最大前向存在区间恰为 $[0,\log 2)$。整个区间内都满足联合安全条件。失效的是在该反馈下把执行延至任意未来时刻的推断。若另有前向完备假设，本例不满足该假设。它也未排除其他反馈的可能性。

**补充条件**　[三条延拓路线](Chapter6Coverage.md#adaptive-existence)分别检查闭环场的统一状态 Lipschitz 条件、分时间窗线性增长或紧集内的有限段保持。[同系统紧集正例](../Tests/RACBFEscapeCompact.lean#L116)限制初态，[独立下游正例](LibraryUsage.md#adaptive-existence)保留初态并去掉二次漂移项。

<a id="pacbf-135"></a>

## 反例 135 · 大目标持续最优饱和，小目标仍会失去后继

**检验对象**　原书第 83 页（PDF 第 99 页）备注 6.3。[反例 123](#pacbf-123)只比较两个采样点。这里保留相同的物理障碍、初始状态、输入盒与目标，只将第二条动力学从 $\dot y=u$ 改为 $\dot y=5u-1$。较大目标的最优输入从首次执行行取等开始始终取下界。较小目标的唯一首步最优决策保持一秒后，下一次求解已无可行输入。[汇总证明](../Tests/Counterexamples/PACBFSaturation.lean#L151)与[实际采样递归](../Tests/PACBFSaturationRecursive.lean#L87)分别核查这两个层面。

### 模型与首步最优性

[控制仿射系统](../Examples/PACBFSaturation.lean#L33)为
$$
\dot x=-1-2y+u,\qquad \dot y=5u-1,\qquad b=x,\qquad (x_0,y_0)=(1,0).
$$

[静态证书](../Examples/PACBFSaturation.lean#L71)使用自由物理输入，辅助块为空，一阶增益取恒等映射。另验[原书展开行](../Examples/PACBFSaturation.lean#L90)、[正则性、符号和联合初值](../Tests/Counterexamples/PACBFSaturation.lean#L20)。实际冻结程序另加式 (6.17) 的输入盒。设 $q$ 为目标罚权，$r$ 为优化变量，[代价](../Examples/PACBFSaturation.lean#L134)和[可行条件](../Examples/PACBFSaturation.lean#L146)为
$$
J_q=\tfrac12\bigl(u^2+(r-q)^2\bigr),\quad
0\le u\le1,\quad r\ge0,\quad V=-1-2y+u+rx\ge0 .
$$

初态给出 $u+r\ge1$。写 $q=1-2a$，$0\le a<1/2$。对任一可行决策，
$$
J_q(u,r)-J_q(a,1-a)
=\tfrac12\bigl((u-a)^2+(r-1+a)^2\bigr)+a(u+r-1).
$$
[代价差下界](../Examples/PACBFSaturation.lean#L175)给出[唯一最优解](../Examples/PACBFSaturation.lean#L191) $(a,1-a)$。两次最优解的执行行都在初始时刻取等。固定各自的 $r>0$，另选 $u=1$ 即可使残差严格为正，因此[上确界激活](../Tests/PACBFSaturationScope.lean#L262)在初态不成立。

### 同一初态的两条执行

[恒输入解](../Examples/PACBFSaturation.lean#L211)满足 $x=1+(u-1)t-(5u-1)t^2$、$y=(5u-1)t$。

| 性质 | 大目标 $q=1$ | 小目标 $q=1/2$ |
| --- | --- | --- |
| 唯一首步决策 $(u,r)$ | $(0,1)$ | $(1/4,3/4)$ |
| 物理状态 | $x=1-t+t^2\ge3/4$，$y=-t$ | $x=(1-t)(1+t/4)$，$y=t/4$ |
| 保持原命令时的执行行 | $t+t^2\ge0$，$t\ge0$ | $-(17t+3t^2)/16<0$，$t>0$ |
| 一秒后 | $(1,-1)$，仍有零代价解 | $(0,1/4)$，所有决策均有 $V\le-1/2$ |

- [大目标](../Tests/Counterexamples/PACBFSaturation.lean#L132)沿整条轨迹的代价恒为零，每次最优解均唯一。任意从 0 开始的严格递增采样时刻下，[保持段唯一性](../Tests/PACBFSaturationRecursive.lean#L30)保证所有实际后继都与该解一致，故[任意有限步均递归可行](../Tests/PACBFSaturationRecursive.lean#L55)。
- [小目标](../Examples/PACBFSaturation.lean#L281)在 $[0,1]$ 物理安全，期间[原命令的执行行立即转负](../Examples/PACBFSaturation.lean#L221)。到一秒时，$rx=0$，而 $-1-2y+u\le-1/2$，即便改变目标或重新选择 $r$ 也[无法修复该状态](../Examples/PACBFSaturation.lean#L301)。实际一秒保持已足以[否定一步递归可行性](../Tests/PACBFSaturationRecursive.lean#L79)。

### 哪一种饱和

[冻结程序可行](../Tests/Counterexamples/PACBFSaturation.lean#L70)当且仅当 $x>0$ 或 $y\le0$。[存在严格内部输入](../Tests/Counterexamples/PACBFSaturation.lean#L45)当且仅当 $x>0$ 或 $y<0$。因此[可行且所有可行输入均饱和](../Tests/Counterexamples/PACBFSaturation.lean#L86)当且仅当 $x\le0$ 且 $y=0$。在物理安全集内只有原点满足该条件，此时必须取 $u=1$。

大目标沿途都可用[内部输入 $(1/2,1)$](../Examples/PACBFSaturation.lean#L275)。该例检验最优控制始终取边界的读法。若要求可行性本身强制取边界，或者把激活理解为上确界取等，该例不满足相应前提。

### 连续重求解与可行控制的区别

沿原保持轨迹，$0\le t<1$ 的[冻结问题均有唯一最优解](../Tests/PACBFSaturationScope.lean#L190)，正时刻的最优决策已[不同于原命令](../Tests/PACBFSaturationScope.lean#L214)。若实际更换输入，必须重新求解状态方程。

对从同一初态出发、每一时刻都执行小目标最优解的[经典闭段解](../Tests/PACBFSaturationScope.lean#L34)，已证明[短时存在](../Tests/PACBFSaturationScope.lean#L227)。在 $x\le1,y\ge0$ 时，若 $u<1/4$，将输入提高到 $1/4$ 并等量减少 $r$ 仍可行且严格降低代价，故[最优输入至少为 $1/4$](../Tests/PACBFSaturationScope.lean#L41)。连续归纳与微分不等式给出[状态界](../Tests/PACBFSaturationScope.lean#L109) $y(t)\ge t/4$、$x(t)\le1-t^2/4$。若能运行至 2，则 $x\le0,y>0$ 与冻结可行性矛盾。故任意这样的闭段均有 [$T<2$](../Tests/PACBFSaturationScope.lean#L131)。这里没有确定精确最大时长，也没有把一秒保持的终点当作新轨迹的终点。

若只问能否找到一条可行执行，小目标可以沿大目标轨迹始终采用 $(0,1)$，[全时可行且安全](../Tests/PACBFSaturationScope.lean#L279)。失效的是对最优执行的普遍保证。充分条件及独立正例见[目标调整与递归可行性](Chapter6Coverage.md#pacbf-retarget)。

<a id="pacbf-136"></a>

## 反例 136 · PACBF 辅助链严格可行且跟踪误差恒零，位置仍不收敛

**被检验的推断**　式 (6.19) 的所有反馈系数为正，且实际解全程通过辅助 HOCBF 和零松弛的式 (6.20)，是否就能保证 $p(t)\to p^\ast$？

**构造**　取 $m-i=4$ 的[四阶积分链](../Examples/PACBFTrackingFourth.lean#L38)，$p^\ast=5$，$k=(1,1,1)$。设 $\nu(t)=\cos t$。[实际解](../Tests/Counterexamples/PACBFTrackingCycle.lean#L32)为

$$
(p,p',p'',p''')=(5+\cos t,-\sin t,-\cos t,\sin t).
$$

[相对阶](../Examples/PACBFTrackingFourth.lean#L77)为 4，[四阶导数](../Tests/Counterexamples/PACBFTrackingCycle.lean#L41)正是输入，含初点右导。令 $z=p-5$，则 $e=z'''+z''+z'+z=0$，故 $V=e^2=0$、$\delta=0$ 且[软行取等](../Tests/Counterexamples/PACBFTrackingCycle.lean#L61)。三个正系数给出的多项式为 $(\lambda+1)(\lambda^2+1)$，其中一对纯虚根允许振荡持续存在。

**硬约束核查**　恒等增益下已有[辅助 HOCBF 证书](../Examples/PACBFTrackingFourth.lean#L153)。[前四级](../Tests/Counterexamples/PACBFTrackingCycle.lean#L76)依次为 $5+\cos t$、$5+\cos t-\sin t$、$5-2\sin t$、$5-2\cos t-2\sin t$。代入实际输入后，[末行](../Tests/Counterexamples/PACBFTrackingCycle.lean#L87)为 $5-4\cos t$。五个值均至少为 1。

**结论**　沿 $2n\pi$ 和 $(2n+1)\pi$ 分别得到 6 和 4，所以[不存在任何实数极限](../Tests/Counterexamples/PACBFTrackingCycle.lean#L95)。[总定理](../Tests/Counterexamples/PACBFTrackingCycle.lean#L109)只检验这个辅助块，不假设它来自完整物理 QP 的最优解。改用稳定因子和衰减误差可保证[四坐标收敛](Chapter6Coverage.md#tracking-convergence)。

<a id="racbf-137"></a>

## 反例 137 · RACBF 代数软行通过，实际右导数却违反软行

**被检验的推断**　通用 `Design.error` 允许任意状态函数。如果没有可微性保证，能否直接从式 (6.32) 的代数检验推出沿解的逐点微分不等式？

**构造**　物理系统与辅助系统均为积分器，取 $(u,\nu)=(1,1)$，在 $[0,1]$ 上令 $(x,r)=(2+t,1+t)$。取 $e(r)=1+|r-1|$，$V=e^2$，衰减率为 1。令 $\delta(0)=1$，在 $0<t\le1$ 时令 $\delta(t)=8$。该[可行过程](../Tests/Counterexamples/RACBFNonsmooth.lean#L123)满足两条硬约束，$x-r=1$ 且 $r>0$。[运行代价](../Tests/Counterexamples/RACBFNonsmooth.lean#L140)在 $(0,1]$ 为 66，初点的松弛跳变不破坏可积性。

| 初点检验 | Lean 验证结果 |
| --- | --- |
| 状态函数 | $V$ 在 $r=1$ 的左右导数分别为 $-2$ 和 $2$，[不可微](../Tests/Counterexamples/RACBFNonsmooth.lean#L51)。此处 [`fderiv` 默认取零](../Tests/Counterexamples/RACBFNonsmooth.lean#L57)。 |
| 代数软行 | [残差](../Tests/Counterexamples/RACBFNonsmooth.lean#L106)为 $0+V(1)=1=\delta(0)$。 |
| 实际轨迹 | $V(1+t)=(1+t)^2$ 在初点的[区间内导数](../Tests/Counterexamples/RACBFNonsmooth.lean#L157)为 2，[真实残差](../Tests/Counterexamples/RACBFNonsmooth.lean#L166)为 $2+1=3>1$。 |

[总定理](../Tests/Counterexamples/RACBFNonsmooth.lean#L173)否定无正则性假设的逐点推广。违例只在初点出现，未否定几乎处处的说法，也未否定原书光滑正规形。[对照](../Tests/Counterexamples/RACBFNonsmooth.lean#L63)把误差换成 $|r-1|$，误差仍有尖点，平方却是光滑函数。可直接对平方施加[沿解求导所需的条件](Chapter6Coverage.md#tracking-convergence)。

<a id="pacbf-138"></a>

## 反例 138 · 辅助输入方向反转后，冻结代价可无下界

**被检验的推断**　将式 (6.21)–(6.22) 中的正系数线性罚项直接用于负方向的辅助输入。即使有完整 PACBF 证书、正权重、有限物理输入盒和可行决策，冻结优化是否一定能取到最小值？

**模型与证书**　[物理系统与辅助系统](../Examples/PACBFOrientation.lean#L49)为 $\dot x=v,\ \dot v=u\in[-1,1],\ \dot p=g\nu$。取 $b=x$、$\alpha(x)=2x^3/(1+x^2)$，其余增益为恒等函数。这里 $r$ 表示末权。第一层为 $h=v+p\alpha(x)$，[辅助行](../Examples/PACBFOrientation.lean#L65)与[真实主行](../Examples/PACBFOrientation.lean#L165)分别为

$$
p+g\nu\ge0,\qquad u+g\nu\alpha(x)+p\alpha'(x)v+rh\ge0.
$$

[完整主链域的见证](../Examples/PACBFOrientation.lean#L216)适用于每个 $g\ne0$、每个满足 $x\ge0,h\ge0$ 的状态和每个 $r\ge0$。令 $u=0$、$q=g\nu$。当 $x>0$ 时取 $q=\max(-p,-p\alpha'(x)v/\alpha(x))$。当 $x=0$ 时，$\alpha(0)=\alpha'(0)=0$，取 $q=-p$，主行只剩 $rh\ge0$。由此得到[递归定义的证书](../Examples/PACBFOrientation.lean#L238)和[原书展开式的证书](../Examples/PACBFOrientation.lean#L257)。

**冻结见证**　固定 $g=-1$、$t=0$、$(x,v,p)=(1,0,1)$，两个跟踪目标都为 1。努力函数取平方，四项归一化权重均为 $1/4$，四种尺度均为 1，已核对[权重和物理尺度](../Examples/PACBFOrientation.lean#L271)。此时 $\nu\le1$，主行为 $u-\nu+r\ge0$。对任意 $N\ge0$ 取

$$
(u,\nu,r,\delta)=(0,-N,1,0).
$$

| 检查项 | Lean 结论 |
| --- | --- |
| [冻结程序可行](../Tests/Counterexamples/PACBFNegativeChannel.lean#L32) | 物理输入满足静态和时变约束，末权非负。 |
| [各行裕量](../Tests/Counterexamples/PACBFNegativeChannel.lean#L38) | 主行与辅助行均为 $1+N$，误差为零，松弛为零，软行取等。 |
| [两种代价](../Tests/Counterexamples/PACBFNegativeChannel.lean#L46) | 物理努力、松弛和末权偏差的代价均为零，故两式在该射线上都等于 $-N/4$。 |

给定任何候选下界 $b_0\in\mathbb R$，取 $N=\max(0,1-4b_0)$ 即得代价严格小于 $b_0$。[总定理](../Tests/Counterexamples/PACBFNegativeChannel.lean#L71)同时证明两个冻结问题可行、可行代价无下界、均无最优解。见[正通道对照与变量替换](Chapter6Coverage.md#pacbf-attainment)。

**边界**　原书式 (6.18) 写出下界时已限定通道系数为正。本例针对保留原线性罚项的负通道扩展。取 $\mu=-\nu$ 使动力学变成 $\dot p=\mu$ 后，同一代价中的线性项是 $-\mu/4$。改用 $+\mu/4$ 会改变优化目标。这里没有证明整段轨迹上积分目标无下界。

<a id="racbf-139"></a>

## 反例 139 · 联合安全域上处处唯一最优，仍无局部 Lipschitz 最优反馈

**待检验的推论**　若式 (6.33) 对应的每个冻结 QP 都有唯一最优解，能否直接取得定理 6.4 所需的控制器正则性？[Lean 总定理](../Tests/Counterexamples/RACBFFeedback.lean#L190)给出否定答案。失效点处两条安全裕量均为 1。

**完整系统**　取 $\dot x=u-1,\ \dot r=\nu$，两链一阶，增益为恒等函数。令 $x_+=\max(x,0)$，取

$$
b(x)=2+x+\frac23 x_+^{3/2},\qquad b'(x)=1+\sqrt{x_+}.
$$

[实现](../Examples/RACBFMoving.lean#L148)使用 $x\sqrt{x}$，Lean 中 `Real.sqrt` 在非正半轴取零。[导数证明](../Examples/RACBFMoving.lean#L150)在零点直接检查差商。导数连续且至少为 1，在[零点附近没有 Lipschitz 界](../Tests/Counterexamples/RACBFFeedback.lean#L168)。静态输入均无限制，[定义 6.2 的证书](../Examples/RACBFMoving.lean#L172)成立。冻结程序另有物理盒 $[-2,2]$，跟踪目标、衰减率与罚权均取 1，代价为 $u^2+\nu^2+\delta^2$。

**排除不可行和多解的干扰**　对任意 $t\ge0$ 和联合安全点 $0\le r\le b(x)$，常输入 $(1,0)$ 满足[全部硬约束](../Tests/Counterexamples/RACBFFeedback.lean#L39)，软约束可用松弛补足。物理盒紧、代价严格凸，调用 [RACBF-043](TheoremIndex.md#racbf-043) 得到[逐点唯一最优](../Tests/Counterexamples/RACBFFeedback.lean#L53)。因此确实存在[全域最优选择](../Tests/Counterexamples/RACBFFeedback.lean#L69)。

**破坏局部估计**　固定 $r=1$，比较 $(0,1)$ 和 $(s^2,1)$，其中 $0<s\le1/4$。记 $a=1+s,\ d=s-s^2-\frac23s^3$，两点都在[严格安全域](../Examples/RACBFMoving.lean#L187)。[完整约束](../Examples/RACBFMoving.lean#L198)为 $-2\le u\le2,\ \nu\ge-1,\ au-\nu\ge d,\ \delta\ge0$。对应[唯一最优解](../Examples/RACBFMoving.lean#L262)在 $s=0$ 取零，在 $s>0$ 时为

$$
(u^*,\nu^*,\delta^*)=\left(\frac{ad}{1+a^2},-\frac{d}{1+a^2},0\right).
$$

由 $d\ge s/2$ 和 $1+a^2\le3$，得 $|u^*|,|\nu^*|\ge s/6$，而状态距离只有 $s^2$。给定任意有限常数 $K\ge0$ 和任意相对邻域，可在其中[选取](../Tests/Counterexamples/RACBFFeedback.lean#L102)满足 $K s^2<s/6$ 的点。即使只要求在某个相对邻域内逐点最优，两个分量及联合输入都[无法满足局部 Lipschitz 估计](../Tests/Counterexamples/RACBFFeedback.lean#L130)。

**边界**　该例没有否定定理 6.4 的条件命题。它排除了从逐点唯一性直接推出最优状态反馈正则性的推论。常输入仍是 Lipschitz 的可行控制。这里没有断言最优反馈不连续、沿某条解的时间信号不规则、闭环无解或实际失去安全性。见[投影充分条件与正例](Chapter6Coverage.md#racbf-feedback)。

<a id="pacbf-140"></a>

## 反例 140 · 只保留安全分支会漏掉越界解

**待检验的推论**　[ADA-017](TheoremIndex.md#ada-017) 的端点递归通过，能否据此认定每个允许扰动下的保持段都安全？[Lean 总定理](../Tests/Counterexamples/PACBFBranches.lean#L205)给出否定答案。所审查的是从端点到执行的推论。原等价定理仍然成立。

**冻结程序**　复用[反例 119](#pacbf-119) 的一阶名义积分器与 PACBF 证书，另加冻结物理输入盒 $\{0\}$。由[可行判据](../Tests/Counterexamples/PACBFBranches.lean#L38)，决策满足 $u=0,\ r\ge0,\ rx\ge0$。在 $x(0)=1$ 处最小化 $u^2+(r-1)^2$，[唯一最优决策](../Tests/Counterexamples/PACBFBranches.lean#L65)为 $u=0,r=1$。整个保持段使用同一命令。

**实际执行**　在 $[0,1]$ 上取 $x'=u+w$，常扰动 $w\in\{0,-2\}$。[每种扰动都有解](../Tests/Counterexamples/PACBFBranches.lean#L88)，[每条解](../Tests/Counterexamples/PACBFBranches.lean#L96)都等于对应的仿射路径。安全条件为整段 $x\ge0$。

| 扰动 | 轨迹 | 端点 | 检查结果 |
| --- | --- | --- | --- |
| $0$ | $1$ | $1$ | 全段通过 |
| $-2$ | $1-2t$ | $-1$ | 在 $t=1/2$ 触边，在 $(1/2,1]$ 越界 |

[预筛端点](../Tests/Counterexamples/PACBFBranches.lean#L145)只剩 $1$，漏掉 $-1$。即使保留两个端点，[终端程序](../Tests/Counterexamples/PACBFBranches.lean#L56)仍可取 $r=0$，两种端点关系都通过一步递归。这说明补全端点还需要逐轨迹检查。若把安全直接写入轨迹关系，[筛后模型](../Tests/Counterexamples/PACBFBranches.lean#L193)的 `AllRuns` 成立，却不能为 $w=-2$ 提供解。使用[真实关系](../Tests/Counterexamples/PACBFBranches.lean#L173)时，逐扰动有解，`SomeRun` 成立，`AllRuns` 和 `RobustOptimal` 均失败。

**修正**　先保留所有允许扰动及其全部解，再独立证明[覆盖、有解与整段检查](Chapter6Coverage.md#execution)。名义 PACBF 证书没有吸收这里外加的扰动。此例不反驳已满足鲁棒假设的安全定理。

<a id="pacbf-141"></a>

## 反例 141 · 相同物理力掩盖实际辅助指令的变化

**待检验的推论**　把[固定巡航策略](../Examples/PACBFPolicy.lean#L83)的保持检查直接用于其他可行决策，物理力相同能否保证实际硬行也可行？[Lean 总定理](../Tests/Counterexamples/PACBFCommand.lean#L222)证明，即使只在首个采样点改变辅助输入，原守卫也会漏检。

**初值与指令**　沿用[反例 131](#pacbf-131)的巡航初态 $(v,z)=(20,100)$，净间距 $b=90$，相对速度 $s=-6.11$，首层罚权 $p_0=1/10$。保持力 $F=-2475\,\mathrm N$、末权 $r=1$ 和原松弛不变。仅把首段的 $\nu=0$ 换为

$$
\nu=-\frac{13753}{990000},\qquad p(t)=\frac1{10}+\nu t,\quad 0\le t\le\frac1{10}.
$$

[起点](../Tests/Counterexamples/PACBFCommand.lean#L53)可行，辅助行 $\nu+p_0=85247/990000>0$，主行恰好取零。[改动后的策略](../Tests/Counterexamples/PACBFCommand.lean#L115)通过原守卫的 300 段检查，因为物理流和原守卫只读取力并按固定参数重建。实际 $p(1/10)=976247/9900000\ne 1/10$，不能把下段罚权默认为初值。[一致性检查](../Tests/Counterexamples/PACBFCommand.lean#L126)在第一段起点就拒绝改动。

**主行立即失效**　取允许的常扰动 $(w,e)=(-2,9/20)$，记 $a$ 为当前力下的名义加速度，$H=s-2+pb$。沿[每条对应解](../Tests/Counterexamples/PACBFCommand.lean#L141)有 $b'=s-2$、$s'=-a-9/20$ 和 $H'=R-H$，其中

$$
R=-a-\frac9{20}+\nu b+p(s-2)+H.
$$

起点 $a_0=-8917/5500,\ H_0=89/100,\ R_0=0$。由阻力在初速处的导数及 $p'=\nu$ 可得[精确右导数](../Tests/Counterexamples/PACBFCommand.lean#L156)

$$
R'_+(0)=\left(\frac{15}{1650}-\frac1{10}\right)\left(a_0+\frac9{20}\right)
-16.22\,\nu-\frac{89}{100}=-\frac{303936487}{544500000}<0.
$$

所以对每条这样的解，都存在 $0<\varepsilon\le1/10$，使 $0<t<\varepsilon$ 时 $R(t)<0$，[重选松弛也无法修复](../Tests/Counterexamples/PACBFCommand.lean#L185)。与此同时，首段对所有允许扰动和每条解均有 $p\ge49/500,\ b\ge891/10,\ H\ge3/5$，辅助行严格为正，[当前程序仍有可行决策](../Tests/Counterexamples/PACBFCommand.lean#L199)。

**边界**　改动后的命令[并非最优](../Tests/Counterexamples/PACBFCommand.lean#L68)。本例说明用代理指令替代实际硬指令会误判，未发生首段碰撞，也未证明重新求解失败。原指定策略及预留 $1/4$ 裕量的策略均通过[强化后的 300 段回归](../Tests/PACBFCommand.lean#L115)。见[硬指令判据](TheoremIndex.md#pacbf-128)与[使用方式](LibraryUsage.md#execution)。

<a id="adaptive-142"></a>

## 反例 142 · 高阶边界上，末罚权上限与辅助输入上限作用不同

**待检验的推论**　在同一物理状态下，若 PACBF 的末罚权可以任意增大，它的可行物理输入集合就一定包含 RACBF 的集合吗？当动态辅助输入另受限时，[Lean 总定理](../Tests/Counterexamples/AdaptiveBoundary.lean#L101)给出否定答案。这是[反例 127](#adaptive-127)的二阶边界扩展，检验的是把原书第 6.3.2 节的比较推广到额外工程约束时所需的条件。

**共同数据**　采用 $\dot x=v,\ \dot v=u,\ b(x,v)=x$，在 $t=0$ 取 $(x,v)=(1,-2)$。两种设计的静态输入均自由。先验证[两组证书与低层初值](../Tests/Counterexamples/AdaptiveBoundary.lean#L30)，再给两个冻结程序施加[同一个物理盒](../Tests/PACBFBoundary.lean#L32) $[-4,4]$。以下只比较能通过全部约束的物理输入，各自的辅助输入可以不同。

**PACBF**　两级增益均为恒等函数，$p_1=2,\ \dot p_1=\nu_P$，末罚权记作 $p_2\ge0$。主链[低层值](../Tests/PACBFBoundary.lean#L38)为 $1$ 和 $v+p_1x=0$。由乘积求导得到

$$
\dot\psi_1+p_2\psi_1=u+p_1v+\nu_P x+p_2(v+p_1x)=u-4+\nu_P .
$$

[联合输入域](../Tests/PACBFBoundary.lean#L90)要求 $\nu_P\ge-2$。[软行](../Tests/PACBFBoundary.lean#L100)为 $\delta_P\ge2\nu_P+1$，可用同一个 $\nu_P$ 取等。对任意 $u\in[-4,4]$ 取 $\nu_P=4-u$ 即可。即使另加 $0\le p_2\le B$，只要 $B\ge0$，[物理投影仍是全盒](../Tests/Counterexamples/AdaptiveBoundary.lean#L49)。

**RACBF**　令 $\dot r=q,\ \dot q=\nu_R$，初值 $(r,q)=(1/2,-1)$，主链与辅助链各级增益均为 $4z$。[两链](../Tests/RACBFBoundary.lean#L158)的零层均为 $1/2$、一级均为 $1$。[冻结程序](../Tests/RACBFBoundary.lean#L233)要求 $u-\nu_R\ge0,\ \nu_R\ge0,\ \delta_R\ge3-2\nu_R$。相加消去辅助输入得到 $u\ge0$，反向可取 $\nu_R=0,\ \delta_R=3$，故 $U_R=[0,4]$。

**只限制 PACBF 的动态辅助输入**　在冻结程序中额外要求 $\nu_P\le M$，$M\ge0$。由 $u-4+\nu_P\ge0$ 得 $u\ge4-M$。反向取 $\nu_P=M,\ \delta_P=2M+1$，对任意非负末权均为[完整可行决策](../Tests/Counterexamples/AdaptiveBoundary.lean#L65)。因此

$$
U_P(M)=[\max(-4,4-M),4].
$$

| 上限 | [严格包含与相等的充要条件](../Tests/Counterexamples/AdaptiveBoundary.lean#L75) | [具体区分输入](../Tests/Counterexamples/AdaptiveBoundary.lean#L93) |
| --- | --- | --- |
| $0\le M<4$ | $U_P(M)\subsetneq U_R$ | $M=2$ 时，$u=0$ 属于 $U_R$，但即使末权自由也不属于 $U_P(2)$。 |
| $M=4$ | $U_P(M)=U_R$ | 两者都是 $[0,4]$。 |
| $M>4$ | $U_R\subsetneq U_P(M)$ | $M=6$ 时，取 $u=-2$，即使固定 $p_2=0$ 仍可行，而 RACBF 拒绝。 |

**两个不同门槛**　匹配 $U_R$ 的上限是 $4$，[恢复整个物理盒](../Tests/Counterexamples/AdaptiveBoundary.lean#L83)则当且仅当 $M\ge8$。原自由辅助输入设定下，$u=-4$ 可取 $\nu_P=8,\ p_2=2,\ \delta_P=17$。[这个可行见证](../Tests/PACBFBoundary.lean#L125)同时超过式 (6.22) 算例中三个取值为 1 的归一化尺度。把分母当作硬上限会改变问题。

**适用边界**　这个例子不反驳 [ADA-003](TheoremIndex.md#ada-003) 与 [ADA-004](TheoremIndex.md#ada-004) 的正斜率结论。这里的末权系数为零。若不增加辅助限幅，PACBF 的投影仍严格包含 RACBF 的投影。集合比较仅针对指定状态的冻结可行性，不推出最优控制相同、可行轨迹包含或递归安全。见[一般判据](Chapter6Coverage.md#adaptive-boundary)及[独立下游](LibraryUsage.md#adaptive-boundary)。

<a id="racbf-143"></a>

## 反例 143 · 双链四个低层值严格为正，收紧后的 RACBF-QP 仍可无解

**待检验的推论**　原书第 6.3.3 节的 ACC 模型中，若主链与辅助链的零层和一级均严格合格，给定制动力界能否保证冻结程序可行？[Lean 总定理](../Tests/Counterexamples/RACBFThreshold.lean#L97)给出否定答案。这里检验全幅预算对应的逐点鲁棒约束，使用另选的初态。

**数据与低层值**　两链均取增益 $(0.1,1)$，预留量 $r_a=1$，$(v,z,r,q)=(30,213,3,-3/20)$，$(\rho,\sigma)=(4,9/10)$，$c_d=23/100$。净间距 $b=z-10=203$，收紧相对速度 $d=13.89-v-\rho=-20.11$。由[精确低层值](../Tests/Counterexamples/RACBFThreshold.lean#L30)得到

| 链 | 零层 | 一级 |
| --- | --- | --- |
| 主链 | $b-r=200$ | $H=d-q+(b-r)/10=1/25$ |
| 辅助链 | $r-r_a=2$ | $J=q+(r-r_a)/10=1/20$ |

四个量都严格为正。[名义安全集合成员资格](../Tests/Counterexamples/RACBFThreshold.lean#L43)也已验证。速度 $v=30$ 在允许速度域 $(0,30]$ 的上端，严格性只针对双链低层值。

**联合余量**　消去辅助加速度 $\nu$ 后，[允许的加速度上限](../Tests/Counterexamples/RACBFThreshold.lean#L49)为 $C=H+J+d/10-\sigma=-2821/1000$。在速度 $30$ 处，阻力为 $375.1$ N。取最大制动力时的[最小净加速度](../Tests/Counterexamples/RACBFThreshold.lean#L55)为

$$
a_{\min}=-9.81\times0.23-\frac{375.1}{1650}=-\frac{74509}{30000}.
$$

因此 $C-a_{\min}=-10121/30000<0$。[逐点消元](../Examples/RACBFProjection.lean#L43)表明，任意允许的输入都不可能使联合程序可行。改变[目标、权重或跟踪参数](../Tests/Counterexamples/RACBFThreshold.lean#L65)也无法修复硬约束冲突。

**直接检查两个硬行**　辅助行要求 $\nu\ge-7/200$，主行即使使用最大制动仍要求 $\nu\le-11171/30000$。后者严格小于前者，故[联合硬约束域为空](../Tests/Counterexamples/RACBFThreshold.lean#L72)。

**同点正对照**　保持状态、力盒和增益不变，改取半幅预算 $(2,9/20)$。取物理力 $u=0$、辅助加速度 $\nu=0$，由原策略构造两个软行松弛即可[满足完整冻结程序](../Tests/Counterexamples/RACBFThreshold.lean#L89)。全域判据及三组精确门槛见[逐式说明](Chapter6Coverage.md#racbf-threshold)。

**与反例 128 的区别**　[反例 128](#racbf-128)给出 30 秒物理安全过程，但主链一级为 $-12/5$。反例 143 排除了低层初值不合格这一解释。二者初态不同，[联合回归](../Tests/RACBFThreshold.lean#L73)分别保留了这两项证据。反例 143 没有证明同一初态存在 30 秒安全过程，也没有声称原书某条仿真曲线必然失效。

<a id="racbf-144"></a>

## 反例 144 · 起点存在最优解，全部可行控制保持一段后均无法重求解

**被否定的推论**　对第 6.3.3 节的修正增益程序，所有 `Ready` 状态均有某个起点可行控制，能在任意允许扰动下保证下一次 QP 可行。[Lean 汇总定理](../Tests/Counterexamples/RACBFExit.lean#L46)给出同一固定扰动下所有可行决策均失效的见证。

**固定参数**　[初态与扰动](../Examples/RACBFExitFlow.lean#L31)为 $(v,z,r,q)=(25,139.65,3,0)$ 和 $(w,e)=(-4,0.9)$。保持物理力及辅助加速度 $0.1$ 秒。取 $c_d=0.23$，主增益 $(0.12,1)$，辅助增益 $(0.1,1)$，预留量 1。扰动在全幅预算内。净间距 $b=z-10$。

| 检查 | Lean 结论 |
| --- | --- |
| [起点](../Examples/RACBFExitData.lean#L45) | $b-r=126.65,\ H=0.088,\ r-1=2,\ J=0.2$。联合余量 $533/330000>0$，[最优解存在](../Examples/RACBFExitData.lean#L59)。 |
| [任意可行决策](../Examples/RACBFExitData.lean#L64) | $-3722.895\le u\le-3720.23$，$-0.2\le\nu\le-0.2+533/330000$，不依赖最优解的选择。 |
| [实际保持解](../Examples/RACBFExitData.lean#L76) | 每个可行决策至少有一条四维解。[所有解](../Examples/RACBFExit.lean#L57)均有 $b\ge128,\ b>r>1,\ H\ge0.07848,\ J>0$，速度合格。 |
| [余量导数](../Examples/RACBFExit.lean#L105) | 每条解都满足 $m'\le-0.07936$。故 $m(0.1)\le533/330000-0.007936<-0.00632$。 |
| [重选决策](../Examples/RACBFExit.lean#L127) | 终点的硬约束冲突，允许重选两个输入、两项松弛或改变代价参数也无解。 |

**推论边界**　[反例 132](#racbf-132)中原指令失效仍可重选。[反例 143](#racbf-143)中起点已不可行。本例起点有解，终点无解，且全段物理安全。一个允许扰动足以否定鲁棒重启保证。未证明这个另选的初态可由原书初态沿最优轨迹到达。

**补充条件**　[导数下界和初始余量](TheoremIndex.md#racbf-093)可保证终点有解。进一步限制到[可延续子域](Chapter6Coverage.md#racbf-exit)并使用备用反馈，可得所有允许扰动下的任意有限步保证。另见[下游复验](LibraryUsage.md#racbf-exit)。

<a id="coordinate-145"></a>

## 反例 145 · 坐标的相对阶全部匹配，安全函数的相对阶仍不同

**被否定的推断**　已知真实系统每个状态分量的相对阶，且仿射模型的各对应分量相对阶全部相同，就能推出任意指定安全函数也同阶。[假设 7.1](Chapter7Coverage.md#coordinates)只要求其中的真实侧。原书第 7.1 节第 1 步另提出安全约束同阶这一建模目标。

在 $\mathbb R^2$ 上令 $\dot z_1=z_2+au,\ \dot z_2=u$，允许所有实数输入，取 $b(z)=z_1-z_2$。在同一输入下有 $\dot b=z_2+(a-1)u$。

| 量 | 真实系统 $a=1$ | 仿射模型 $a=2$ |
| --- | --- | --- |
| 两个坐标的阶 | $(1,1)$ | $(1,1)$ |
| 安全函数的一阶导数 | $x_2$ | $\bar x_2+u$ |
| 首次出现输入 | $\ddot b=u$ | $\dot b=\bar x_2+u$ |
| 安全函数的阶 | 2 | 1 |

[坐标证书](../Tests/Counterexamples/CoordinateDegree.lean#L124)包含真实侧已知的完整坐标表和模型侧的逐项验证。[沿解导数](../Tests/Counterexamples/CoordinateDegree.lean#L90)只要求给定两条解、相同的输入和时间集导数唯一。[`counterexample145`](../Tests/Counterexamples/CoordinateDegree.lean#L144)排除任何共同阶数，不依赖某条采样轨迹。

**精确修正**　在上述族中，第二个输入系数固定为 1。要与真实输出同阶，必须消去一阶行 $a-1$，故 $a=1$。此时二阶行等于 1，条件也充分。见[充要条件](../Tests/Counterexamples/CoordinateDegree.lean#L154)。对其他系统可用[逐行判据](TheoremIndex.md#mdl-008)或[速度集合条件](TheoremIndex.md#mdl-009)。[一、二阶正例](../Tests/UnknownPlant.lean#L17)说明非仿射真实场也可能匹配。

<a id="vector-trigger-146"></a>

## 反例 146 · 等待整组分量同时触界会漏报

**被否定的推断**　把式 (7.18) 中的每个向量等号都解释为该组分量同时达到各自半径，仍能保证在下次事件前满足式 (7.9)–(7.11)。原书的文字强调分量界，按箱形区域的任一面首次接触来触发可以避免这个问题。详见[逐式核查](Chapter7Coverage.md#trigger721)。

在 $\mathbb R^2$ 上取真实系统 $\dot x=(u-2x_2,u)$，模型 $\dot y=(u,u)$。两侧从零出发，在 $[-1,1]$ 中选同一固定输入 $u=1$。两个坐标及安全输出 $b(x)=x_1$ 在两侧均为一阶，已验证[完整坐标表](../Tests/Counterexamples/VectorTrigger.lean#L52)与[输出匹配](../Tests/Counterexamples/VectorTrigger.lean#L63)。

[实际解](../Tests/Counterexamples/VectorTrigger.lean#L84)和[误差导数](../Tests/Counterexamples/VectorTrigger.lean#L91)给出

$$
x(t)=(t-t^2,t),\qquad y(t)=(t,t),\qquad
e(t)=(-t^2,0),\qquad \dot e(t)=(-2t,0).
$$

令 $w=\nu=(1,1)$，$s=(2,2)$。三组量在[初始时刻严格达标](../Tests/Counterexamples/VectorTrigger.lean#L121)且[连续](../Tests/Counterexamples/VectorTrigger.lean#L148)。前两组的第二分量恒为零，故这两组永远无法满足整组等号。

| 时刻 | 同一条未重置轨迹上的事实 |
| --- | --- |
| $1/2$ | 速差第一分量的绝对值达到 1，[任一分量触界](../Tests/Counterexamples/VectorTrigger.lean#L153)首次发生。 |
| $1$ | 状态误差第一分量触界，真实输出回到零。 |
| $1<t<2$ | 真实输出为负，模型输出为正。 |
| $2$ | 模型位移的两个分量同时达到 2，[整组等号读法](../Tests/Counterexamples/VectorTrigger.lean#L144)才首次触发。 |

在 $t\ge 0$ 上，[三组闭界成立当且仅当 $t\le 1/2$](../Tests/Counterexamples/VectorTrigger.lean#L181)，[真实输出非负当且仅当 $t\le 1$](../Tests/Counterexamples/VectorTrigger.lean#L96)。[汇总证明 `counterexample146`](../Tests/Counterexamples/VectorTrigger.lean#L193)比较同一保持输入下的触发规则。若在 $1/2$ 已重新求解，后续轨迹可能改变。此处未检验式 (7.16) 或定理 7.1 的全部假设，未断言修正后的闭环仍会失守。

**修正条件**　任一通道的任一分量触界即触发。在严格起步和段内连续的条件下，[首次触界前严格达标，终点满足闭界](TheoremIndex.md#evt-011)。重置后以新指令复查[速差条件](TheoremIndex.md#evt-020)。没有后继事件时须明确执行段的时间域，见[无触界情形](TheoremIndex.md#evt-015)。

<a id="robust-trigger-147"></a>

## 反例 147 · 已满足鲁棒行，等待整组触界仍可失安

**被否定的推断**　把式 (7.18) 读作任一整组向量同时取等号，即使真实系统和模型都有一阶 HOCBF、满足输出匹配、精确计算式 (7.12)–(7.15) 且保持输入满足式 (7.16)，仍能保证下一事件前的真实安全。此处检验的是这一种读法下的单个保持段。原书对分量界的文字也支持另一种读法，见[修正版定理](Chapter7Coverage.md#safety721)。

**为何要加强反例 146。** 保留相同的监测轨迹，改用下列[真实系统](../Tests/Counterexamples/RobustVectorTrigger.lean#L29)和[模型](../Tests/Counterexamples/RobustVectorTrigger.lean#L42)，两侧输入集均为 $[-2,2]$，$b(z)=z_1$，$\alpha_1(r)=r$，初态均为零。

$$
\dot x=\bigl(u-2x_2+(u-1)x_2^2,\ u\bigr),\qquad
\dot y=(u,u).
$$

第一坐标的输入系数为 $1+x_2^2>0$，第二坐标为 1，两个系统的[坐标相对阶](../Tests/Counterexamples/RobustVectorTrigger.lean#L73)和[输出相对阶](../Tests/Counterexamples/RobustVectorTrigger.lean#L85)均为一。取 $u=2$，真实输出导数为 $(x_2-1)^2+1$，模型输出导数为 2，因此在整个安全半空间均有可行见证。已分别验证[真实系统 HOCBF](../Tests/Counterexamples/RobustVectorTrigger.lean#L119)与[模型 HOCBF](../Tests/Counterexamples/RobustVectorTrigger.lean#L126)。这说明有安全控制可选，下面实际执行的是另一个输入。

**在起点求解。** 设 $w=\nu=(1,1)$，$s=(2,2)$，$X=\mathbb R^2$。取 $y=e=0$、$d=(-1,0)$，在同一点实现漂移下界 0、比较项下界 0、速差贡献下界 $-1$、输入系数上下界 1 和 1。见[精确极值证书](../Tests/Counterexamples/RobustVectorTrigger.lean#L165)。式 (7.16) [化为](../Tests/Counterexamples/RobustVectorTrigger.lean#L199) $u-1\ge0$。选 $u=1$，等号成立，且在输入盒与这条硬约束下[平方控制量最小](../Tests/Counterexamples/RobustVectorTrigger.lean#L204)。未据此断言包含 CLF 松弛的完整式 (7.17) 也选取该输入。备注 7.1 的联合下界[同为 $-1$](../Tests/RobustHold.lean#L58)。

**在旧输入下继续执行。** [共同解](../Tests/Counterexamples/RobustVectorTrigger.lean#L143)为 $x(t)=(t-t^2,t)$，$y(t)=(t,t)$，对应的[监测轨迹](../Tests/Counterexamples/RobustVectorTrigger.lean#L147)与反例 146 相同。误差和速差分别为 $(-t^2,0)$ 和 $(-2t,0)$。[真实一阶 CBF 表达式](../Tests/RobustHold.lean#L88)是 $1-t-t^2$。

| 时刻 | 已验证的现象 |
| --- | --- |
| $t=1/2$ | 速差第一分量达到下界，首次分量触界。直到这个时刻真实输出和真实 CBF 表达式均非负。 |
| $t=1$ | 输出回到零，模型状态和状态误差还在各自闭盒内，但第一分量速差为 $-2$，式 (7.6) 左端为 $-1$，见[边界失效](../Tests/Counterexamples/RobustVectorTrigger.lean#L214)。 |
| $1<t<2$ | 真实输出为负，模型输出为正，整组等号尚未出现。 |
| $t=2$ | 模型位移两分量同时触界，整组读法首次触发。 |

[汇总证明 `counterexample147`](../Tests/Counterexamples/RobustVectorTrigger.lean#L230)同时给出两种首次时间及失安区间。**修正条件**是在新指令下严格起步并连续监测，任一分量触界即结束旧段，使用[零点处的严格比较](Chapter7Coverage.md#boundary721)补齐安全论证。直接调用修正版验证了[首次触界段](../Tests/RobustHold.lean#L48)和[更短的无触界段](../Tests/RobustHold.lean#L78)。若在 $1/2$ 重置并更换输入，之后的轨迹需重新分析。

<a id="mixed-evaluation-148"></a>

## 反例 148 · 两侧输出同阶，混合评价点仍不能直接消项

[第 7.2.2 节式 (7.21)](Chapter7Coverage.md#chain722)涉及把模型输入方向代入真实状态处的输出微分。能否由两侧输出均为二阶，直接推出 $Db(x)g_a(y)=0$？[Lean 汇总证明](../Tests/Counterexamples/MixedEvaluation.lean#L232)给出否定答案。

**系统与相对阶。** 取输入 $u\in[-1,1]$，$b(z)=z_1+z_2^2$。真实系统与模型共用输入方向 $g(z)=(-2z_2,1)$，漂移只差一个常量。

$$
\dot x=((1-2u)x_2,u+1/2),\qquad
\dot y=((1-2u)y_2,u).
$$

在 $z_2>0$ 上，[两个坐标各为一阶](../Tests/Counterexamples/MixedEvaluation.lean#L79)。对任意 $z$ 都有 $Db(z)g(z)=0$。实际与模型输出的一阶导数分别为 $2x_2$ 和 $y_2$，再求导得 $2u+1$ 和 $u$，故[两侧输出在全空间同为二阶](../Tests/Counterexamples/MixedEvaluation.lean#L131)。

**共同保持解。** 从 $(0,1)$ 同步出发，保持 $u=1/2$。[真实与模型轨迹](../Tests/Counterexamples/MixedEvaluation.lean#L149)为 $x(t)=(0,1+t)$ 和 $y(t)=(0,1+t/2)$。取 $0\le t\le1$，$e=(0,t/2)$，$\dot e=(0,1/2)$，$\ddot e=0$。误差、两阶导数及模型位移均[严格处于单位盒内](../Tests/Counterexamples/MixedEvaluation.lean#L204)。两侧 $b$ 和 $\dot b+b$ 均非负。

**漏掉的项。** 在同一对状态处代入候选指令 $u$，有

$$
Db(x(t))g_a(y(t))u=tu,\qquad
Db(x(t))(F(x(t),u)-F_a(y(t),u))=1+\tfrac32t-tu.
$$

[完整求和](../Tests/Counterexamples/MixedEvaluation.lean#L220)时两项中的 $tu$ 抵消，提前删去第一项会破坏这个抵消。在实际指令下，[真实第一层减去纯漂移候选层](../Tests/Counterexamples/MixedEvaluation.lean#L303)等于 $t/2$。对 $t>0$，即便任意改变最高阶误差导数，也[无法使该低层等式成立](../Tests/Counterexamples/MixedEvaluation.lean#L393)。

| $t=1$ 的单位输入系数 | 精确值 | 固定的对象 |
| --- | --- | --- |
| [冻结模型列](../Tests/Counterexamples/MixedEvaluation.lean#L324) | 1 | 冻结误差再对模型状态求 Lie 导数 |
| [真实系统列](../Tests/Counterexamples/MixedEvaluation.lean#L347) | 2 | 在真实系统上求二阶输出 |
| [候选增广列](../Tests/Counterexamples/MixedEvaluation.lean#L339) | 3 | 对纯漂移生成的第一层取模型输入方向，值为 $2+t$ |

[三列比较](../Tests/Counterexamples/MixedEvaluation.lean#L413)同时验证该点属于候选搜索域。第三列对应的递推已经失配，不能把它解释成真实系统的输入系数。

**修正与限度。** 先核对[低层递推](TheoremIndex.md#evt-066)和[真实链](TheoremIndex.md#evt-068)，再计算[完整末行](TheoremIndex.md#evt-080)。若使用冻结列，应补验[系数识别条件](TheoremIndex.md#evt-081)。本例只反驳由同阶推出混合点直接消项及无条件换列的推理。两条轨迹均安全，不能据此断定[定理 7.2 的安全结论](Chapter7Coverage.md#safety722)为假。

<a id="event-zeno-149"></a>

## 反例 149 · 每次严格起步，安全事件仍可在有限时间聚积

**被检验的推断。** 若每次同步后监测量都严格在界内，所选保持指令满足鲁棒行，且每段在首次触界时结束，是否一定有 $t_n\to+\infty$？[反例 53](#accumulation-53)已经给出不覆盖终点的采样表。本例进一步验证[真实系统与模型的共同执行](../Tests/Counterexamples/EventZeno.lean#L150)，并证明每个时刻确实由监测规则首次触发。

**系统和初值。** 两个状态、两个输入，$u\in[-1,1]^2$，真实与模型均从 $(0,3)$ 出发。令 $b(x)=x_2$，$\alpha=\mathrm{id}$。所有分量的误差、速差和模型位移阈值均为 1。

$$
\dot x=(1+u_1,x_1+2u_2),\qquad
\dot y=(1+u_1,u_2).
$$

[两侧坐标和指定输出都为一阶](../Tests/Counterexamples/EventZeno.lean#L57)。记 $a_n=1-2^{-n}$，$\Delta_n=(1-a_n)/2$，故 $a_0=0$、$a_{n+1}=a_n+\Delta_n$。在第 $n$ 段同步 $y(a_n)=x(a_n)$，保持 $u_n=(0,\Delta_n)$。实际控制序列也可按当前时刻算出，无需在控制律中读取下次触发时刻。

**逐段解。** 令 $s=t-a_n$ 及 $h_n=3+a_n+[1-(1-a_n)^2]/6$。[轨迹](../Tests/Counterexamples/EventZeno.lean#L106)为

$$
x_n(t)=(t,h_n+s+s^2/2),\qquad
y_n(t)=(t,h_n+\Delta_n s).
$$

在 $s=\Delta_n$ 时有 $h_{n+1}=h_n+\Delta_n+\Delta_n^2/2$，所以[真实状态在相邻段衔接](../Tests/Counterexamples/EventZeno.lean#L120)。[模型重置](../Tests/Counterexamples/EventZeno.lean#L127)采用零漂移修正。真实轨迹满足[有界性](../Tests/Counterexamples/EventZeno.lean#L353)，$0\le x_1<1$、$3\le x_2<5$。

**首次触界。** 第二速差分量满足

$$
\dot e_2(t)=t+\Delta_n=1-\Delta_n+s.
$$

故起点尚有正裕量 $\Delta_n$，在 $0\le s<\Delta_n$ 严格小于 1，到 $s=\Delta_n$ 恰好等于 1。[其他监测分量](../Tests/Counterexamples/EventZeno.lean#L166)在闭段上保持严格内点，因而[首次触界](../Tests/Counterexamples/EventZeno.lean#L207)恰在 $a_{n+1}$。这里每段都可用[同一增长常数 1](../Tests/Counterexamples/EventZeno.lean#L392)，却[不存在统一的严格正裕量](../Tests/Counterexamples/EventZeno.lean#L433)。

**逐段安全。** [精确极值](../Tests/Counterexamples/EventZeno.lean#L244)给出漂移、比较和速差项下界 $0,h_n-2,-1$，输入列为 $(0,1)$。所选指令的[鲁棒行](../Tests/Counterexamples/EventZeno.lean#L283)为

$$
\rho_n=h_n-3+\Delta_n>0.
$$

[单段验证](../Tests/Counterexamples/EventZeno.lean#L291)给出真实输出与一阶残差非负。[汇总证明](../Tests/Counterexamples/EventZeno.lean#L368)同时给出 $a_n\to1$、覆盖 $[0,1)$、不覆盖 $[0,1]$ 和不覆盖 $[0,+\infty)$。[多段调用](../Tests/Counterexamples/EventZeno.lean#L486)在真实拼接轨迹上证明 $[0,1)$ 内安全。结论针对时间覆盖，未声称在 $t=1$ 发生碰撞，也没有证明极限时刻无法另行延拓。

**适用范围。** 上述指令是可行选择。[零指令](../Tests/Counterexamples/EventZeno.lean#L312)同样通过硬约束且输入范数平方更小，比较未计 CLF 松弛，不能判定完整 QP 最优性。按起点补零、以后取旧段末速差样本的约定，式 (7.20) 的累积修正第二分量在第 $n+1$ 次事件为 $n+1$，与本例的零漂移修正[不相容](../Tests/Counterexamples/EventZeno.lean#L344)。本例未反驳指定累积补偿或特定最优选解算法的非 Zeno 性。

**补充条件。** 可要求统一正裕量与统一增长上界，或要求[各段可证驻留下界的部分和发散](Chapter7Coverage.md#dwell-multi)。单独要求每段间隔严格为正无法排除聚积。

<a id="sign-150"></a>

## 反例 150 · 从零出发的输入列使第七类事件没有首次时刻

**待检验命题。** 第 7.2.3 节在前六类盒约束以外加入控制系数的符号事件。若把变号解释为当前三值符号与段首三值符号不同，在连续监测、严格盒裕量和安全输出一阶的条件下，只要未来存在事件，能否保证有首个正延迟的全局更新？

**真实执行。** 取两台二维积分器及其精确模型，受控智能体与邻居都从各自当前状态开始保持。分别施加常输入 $(1,0)$ 和 $(0,0)$，得到

$$
x(t)=(t,2),\qquad y(t)=(0,0),\qquad
b(x,y)=(x_1-y_1)^2+(x_2-y_2)^2-1.
$$

[坐标匹配](../Tests/Counterexamples/SignEvent.lean#L56)、[自车执行](../Tests/Counterexamples/SignEvent.lean#L74)及[邻居执行](../Tests/Counterexamples/SignEvent.lean#L81)均已验证。平方距离按两个坐标显式相加，避免把 Lean 乘积空间的默认范数当作欧氏范数。固定邻居在原点，安全输出在 $x_2>0$ 上具有[相对阶一](../Tests/Counterexamples/SignEvent.lean#L103)。取 $\alpha=\mathrm{id}$ 后有

$$
b=t^2+3>0,\qquad \dot b+b=(t+1)^2+2>0.
$$

**触发时刻。** 误差、速差、位移的各坐标半径均为 1。两方的误差与速差都为零，只有自车第一坐标位移会在 $t=1$ 首次触界，见[前六类事件](../Tests/Counterexamples/SignEvent.lean#L144)。安全函数对自车的微分作用于两列单位输入方向，得到[完整系数行](../Tests/Counterexamples/SignEvent.lean#L97)

$$
(c_1(t),c_2(t))=(2t,4).
$$

整行从未消失，第一列却在段首为零。对任意 $t>0$，$\operatorname{sgn}(c_1(t))=1\ne 0=\operatorname{sgn}(c_1(0))$。因此任意候选首个时刻 $t$ 之前还有一个事件时刻 $t/2$。第七类事件的时刻集合为 $(0,+\infty)$，下确界 0 不属于该集合。

**Lean 结论。** [汇总定理](../Tests/Counterexamples/SignEvent.lean#L163)验证了动力学、相对阶、实际安全与七类事件无首个正时刻。[全局接口对照](../Tests/Counterexamples/SignEvent.lean#L220)复用同一组轨迹，去掉符号监测后首个盒事件恢复为 1。此处故障发生在选择第一个更新时刻时，与[反例 149](#event-zeno-149)中每段都存在首个正时刻、无穷多个时刻在有限时间聚积的机制不同。

**修正选择。**

- 如果控制方法依赖系数保持同号，可在重置后检验所有被监测列初值非零，并在首次触零时更新。[触零等价性](TheoremIndex.md#evt-136)包含相切而未穿过的情形。下一段若仍从零起步，必须重新处理该列。
- 如果采用[全域两端约束](TheoremIndex.md#evt-146)，证明不依赖列在段内保持符号，可以只监测证明真正用到的列。省去某列之前需保留它对鲁棒不等式的贡献。
- 若改为与段首严格异号，连续列 $2(t-1)$ 的严格异号集合为 $(1,+\infty)$，仍没有最小元。三值符号在 1 首次改变。[对照测试](../Tests/Counterexamples/SignEvent.lean#L197)与[同时触发测试](../Tests/Counterexamples/SignEvent.lean#L234)分别验证两种语义及触零与盒事件并发的处理。

**适用范围。** 反例针对[第七类事件](Chapter7Coverage.md#sign723)的一种精确定义。未断言原书唯一采用这种读法，也未为该例断言给定 QP 最优性或全部搜索域上的鲁棒约束成立。实际安全与事件选择是否有定义是两项不同的性质。

<a id="acc-sampling-151"></a>

## 反例 151 · 20 Hz 相邻样点均合格，真实车距在中间越界

**待检验推断。** 在[第 7.3 节](Chapter7Coverage.md#acc73)的确定性扰动幅值范围内，起点执行全盒鲁棒 QP 的唯一最优力，两个采样点的误差及前两阶导数都为零，且车距的三个 HOCBF 量均严格为正。这些条件能否保证中间所有时刻也安全？[Lean 汇总证明](../Tests/Counterexamples/InterSampleACC.lean#L333)给出否定答案。

**轨迹与动力学。** 沿用[表 4.1](../Examples/ACCTable.lean#L16)的质量、力界、阻力、前车速度、安全距离和跟踪参数。自选初态为 $(13.89,10.0025)$，偏移均为零。令 $t\in[0,1/20]$，$s=20t$，$w=s(1-s)$，取

$$
b(t)=\frac1{400}-\frac8{25}w^3,\qquad
v(t)=\bar v(t)=v_p,\qquad z(t)=10+b(t),\qquad \bar z(t)=10+\frac1{400}.
$$

选 $\sigma_1=0,\ \sigma_2=\dot b,\ \sigma_3=1$。由于 $0\le w\le1/4$ 且 $|1-2s|\le1$，有 $|\sigma_2|=\frac{96}{5}w^2|1-2s|\le6/5<2$，见[整段证明](../Tests/Counterexamples/InterSampleACC.lean#L61)。名义阻力系数 $(13.99,4,1/4)$ 与真实系数 $(0.1,5,1/4)$ 不同，却在 $v_p$ 处同为 $u=117.783025$ N。该恒力同时产生[真实轨迹](../Tests/Counterexamples/InterSampleACC.lean#L91)和[模型轨迹](../Tests/Counterexamples/InterSampleACC.lean#L98)，且满足力界。

**为何确实是最优力。** 采用[第 7 章覆盖表中的独立盒问题](Chapter7Coverage.md#program73)。取 $s_v=w_2=\nu_{2,1}=\nu_{2,2}=10^{-4}$，各用对应物理单位。名义车距半径取

$$
s_z=\frac{19}{10000}+\frac{437801}{660000000000}.
$$

这是为检验命题而选的[见证参数](../Tests/Counterexamples/InterSampleACC.lean#L212)，使[鲁棒力上限](../Tests/Counterexamples/InterSampleACC.lean#L264)恰等于上述恒力。目标速度仍为 24，跟踪率为 10，松弛罚权为 1，成本参考力在该状态等于真实阻力。更小的力会提高跟踪所需松弛并增加力偏差。Lean 验证了[全盒非负](../Tests/Counterexamples/InterSampleACC.lean#L272)和[唯一最优对](../Tests/Counterexamples/InterSampleACC.lean#L315)，对应松弛量为 1022.121。若五个半径都取 $10^{-4}$，同一力的[角点行严格为正](../Tests/Counterexamples/InterSampleACC.lean#L227)，不在该组半径下声称同样的最优性。

| 时刻 | 真实安全余量 $b$ | 关键事实 |
| --- | --- | --- |
| 0 和 50 ms | $1/400$ m | [三个误差通道清零](../Tests/Counterexamples/InterSampleACC.lean#L140)，两模型状态重合，三层都严格为正 |
| 12.5 ms | $1/2560$ m | 车距仍安全，[真实末行已降为 $-24767/2560$](../Tests/Counterexamples/InterSampleACC.lean#L132)，实际读数已出盒 |
| 25 ms | $-1/400$ m | [车距低于安全距离 2.5 mm](../Tests/Counterexamples/InterSampleACC.lean#L143)，此刻 $\dot b=0$，$\ddot b=48$ |

**失效环节。** 起点鲁棒约束只对指定盒内的量成立。[两端在盒](../Tests/Counterexamples/InterSampleACC.lean#L321)无法推出中途在盒。对完全相同的候选轨迹，若改为连续监测，则[首次触界](../Tests/Counterexamples/InterSampleACC.lean#L185)发生在 $0<t<1/80$，截至该时刻三层都严格为正。其后若换力，原候选轨迹未必继续成立。

**范围与补充条件。** 这是一条满足幅值限制的确定性路径，未指定随机过程的时间相关性，也未估计违反概率。它不否定定理 7.2 的条件版、图 7.2 的特定运行或带[采样裕量](Chapter7Coverage.md#hold73)的策略。还需分别核查重启后的误差、保持段内的变化以及下一次 QP 是否可行。

<a id="restart-conflict-152"></a>

## 反例 152 · 冻结问题唯一最优，所有可行指令均无法严格重启

**待检验推断。** 在算法 1 中，状态同步、旧指令速差为零并且冻结问题有唯一最优解，能否推出新指令作用后严格入盒？[Lean 汇总证明](../Tests/Counterexamples/RestartConflict.lean#L236)给出否定答案，失败甚至发生在标量情形，与向量触发等号的解释无关。

**共同假设。** 真实系统 $\dot x=-u$、模型 $\dot y=u$，共享 $[-2,2]$。取 $b=\alpha=\mathrm{id}$，两侧坐标与安全输出相对阶均为一，并分别满足 CBF 与一阶 HOCBF 条件。起点、模型中心、目标、旧指令、历史读数与累计漂移校正均为零，三个阈值、CLF 系数和松弛罚权均为 1。

| 核查环节 | 解析结果 | Lean 证据 |
| --- | --- | --- |
| 式 (7.12)–(7.16) | 漂移、比较、速差项下界分别为 $0,0,-1$，输入列上下界均为 $1$。各极值可在同一点取到，硬可行集为 $[1,2]$。 | [精确极值](../Tests/Counterexamples/RestartConflict.lean#L109) · [硬可行集](../Tests/Counterexamples/RestartConflict.lean#L139) |
| 式 (7.17) 的冻结决策 | 在 $\delta\ge0$ 下最小化 $u^2+\delta^2$，唯一最优对为 $(1,0)$。 | [最优解唯一](../Tests/Counterexamples/RestartConflict.lean#L158) |
| 切换后的速差 | $\dot e=-2u$，严格重启要求 $-1/2<u<1/2$。任何硬可行指令均有 $\lvert\dot e\rvert\ge2>1$，连闭界也不能满足。 | [全体越界](../Tests/Counterexamples/RestartConflict.lean#L174) · [开区间](../Tests/Counterexamples/RestartConflict.lean#L180) |
| 若仍保持至首次等号 | 执行 $u=1$ 得 $x=-t,\ y=t$，速差幅值恒为 2。状态误差在 $t=1/2$ 首次取到阈值，模型位移在 $t=1$ 才取到阈值。整个 $(0,1/2)$ 已失安。 | [共同解](../Tests/Counterexamples/RestartConflict.lean#L193) · [首次触界](../Tests/Counterexamples/RestartConflict.lean#L216) |

**结论边界。** 该例否定由原冻结可行性自动推得严格起步的推断。[定理 7.1 的单段版本](TheoremIndex.md#evt-051)明确要求起点严格入盒，故不受影响。对本例，任何可靠上界与非负裕量组合都会[拒绝所有候选](../Tests/RestartProgram.lean#L22)。此时需停止下发或单独证明备用策略。参见[整改条件](Chapter7Coverage.md#restart-program)与[增益同向的正例](LibraryUsage.md#restart-program)。

<a id="moving-search-153"></a>

## 反例 153 · 补回混合输入项后，安全搜索域随指令改变

**待检验推断。** 在式 (7.21) 中修正低层递推后，式 (7.23) 的安全搜索域能否仍由同一固定集合精确表示，供式 (7.24)–(7.28) 对所有指令统一取极值？[Lean 汇总证明](../Tests/Counterexamples/MovingSearch.lean#L124)排除了这种一般推断。

**系统与误差。** 沿用[反例 148](#mixed-evaluation-148)的真实场、模型和单位半径监测盒。对 $u\in[-1,1]$，两侧向量场取

$$
F(x,u)=((1-2u)x_2,u+1/2),\qquad A(y,u)=((1-2u)y_2,u).
$$

输出 $b(z)=z_1+z_2^2$ 在两侧相对阶均为二。记 $x=y+e$，取恒等增益。模型输入列在 $y$ 评价，输出微分在 $y+e$ 评价。[输入贡献](../Tests/Counterexamples/MovingSearch.lean#L34)为 $2e_2u$，故完整第一层为

$$
H_1^u=y_2+\dot e_1+2(y_2+e_2)\dot e_2+b(y+e)+2e_2u.
$$

[修正后递推](../Tests/Counterexamples/MovingSearch.lean#L41)对每个固定指令、每个扩展状态和每个最高阶误差导数都满足 `Consistent`。取独立搜索盒中的[见证点](../Tests/Counterexamples/MovingSearch.lean#L26)

$$
y=(-1/4,1/4),\qquad e=(0,1/4),\qquad \dot e=\ddot e=(0,0).
$$

此时 $H_0=0$，原漂移第一层等于 $1/4$。故此点[属于原搜索域](../Tests/Counterexamples/MovingSearch.lean#L71)。修正后 $H_1^u=1/4+u/2$，[成员关系等价于](../Tests/Counterexamples/MovingSearch.lean#L90) $u\ge-1/2$。在阈值处第一层为零，仍属于闭安全域。

| 允许的指令 | 完整第一层 | 属于修正后的搜索域 |
| ---: | ---: | --- |
| $-1$ | $-1/4$ | 否 |
| $-1/2$ | $0$ | 是 |
| $1$ | $3/4$ | 是 |

**结论边界。** [同一个集合无法精确表示所有搜索域](../Tests/Counterexamples/MovingSearch.lean#L106)。对这对真实场和模型，实际必须满足 $\dot e_2=(u+1/2)-u=1/2$，与见证点的零读数[直接矛盾](../Tests/Counterexamples/MovingSearch.lean#L116)。因此这个见证不能来自这对系统的真实共同执行。它检验了独立盒中的集合关系，未展示失安轨迹，也没有证明不同搜索域的每个极值都不同。

**补充条件。** 固定漂移递推在本例中[只对零输入统一有效](../Tests/HighUniform.lean#L37)。修正递推后仍然[存在覆盖全部输入的共同界](../Tests/HighUniform.lean#L130)，但这些界构成的鲁棒行能否由某个输入满足，需要另证。见[两条修正路线](Chapter7Coverage.md#high-uniform)。

<a id="optimal-zeno-154"></a>

## 反例 154 · 状态有界、累计校正与逐段最优仍允许 Zeno

**待检验推断。** 采用分量首次触界，若每次状态同步、按式 (7.20) 累计更新漂移、冻结 QP 有唯一最优解，且最优指令严格重启，事件能否覆盖任意未来时刻？[Lean 汇总证明](../Tests/Counterexamples/OptimalZeno.lean#L98)给出否定答案。与[反例 149](#event-zeno-149)相比，这里另外验证了累计创新和含松弛的完整优化问题。

**设置。** 真实场 $F=(4u,u)$，$u\in[1,2]$，初态为原点，安全输出 $b=x_2$，比较函数为恒等函数。两坐标的误差、速差、模型位移阈值分别为 $4,1,4$。令 $t_n=1-2^{-n}$，$h_n=t_{n+1}-t_n=2^{-n-1}$。模型每段从真实状态重新出发，允许更新输入增益，段内固定为

$$
\dot y_1=c_n+[4-c_n-\sigma_n(1+y_2-t_{n+1})]u,\qquad \dot y_2=u .
$$

| $n\bmod 4$ | 0 | 1 | 2 | 3 |
| --- | ---: | ---: | ---: | ---: |
| $\sigma_n$ | 1 | −1 | −1 | 1 |
| $c_n$ | 0 | 1 | 1 | 0 |
| 截至第 $n$ 段末的第一分量累计创新 | 1 | 0 | −1 | 0 |

初始样本补零，后续在旧指令下读段末速差。第一分量读数为 $\sigma_n$，第二分量为零。[累计和](../Tests/Counterexamples/OptimalZenoHold.lean#L107)等于漂移增量 $c_{n+1}-c_n$，故[每次重置](../Tests/Counterexamples/OptimalZenoHold.lean#L121)均满足更新关系。模型第二坐标限制在 $[0,1]$，坐标与输出[相对阶均匹配](../Tests/Counterexamples/OptimalZenoModel.lean#L135)。

**最优解与触界。** [分项精确极值](../Tests/Counterexamples/OptimalZenoQP.lean#L21)给出鲁棒行 $u-1$。松弛 CLF 行使用到原点的欧氏距离平方，衰减系数和罚权均可取任意正数。在同步点，约束所需的最小非负松弛随输入不减，输入代价严格递增，故[完整决策唯一最优](../Tests/Counterexamples/OptimalZeno.lean#L92)，物理输入为 $1$。这不要求无松弛时原点可稳定。

此时 $x(t)=(4t,t)$，$y_2=t$。真实与模型状态范数均小于 5。第一速差是 $\sigma_n(1+t-t_{n+1})$，幅值从 $1-h_n$ 增长到 1。模型位移和误差均未抢先触界，故[首次触界](../Tests/Counterexamples/OptimalZenoHold.lean#L197)恰在 $t_{n+1}$。各监测量[相对段首的增长界](../Tests/Counterexamples/OptimalZenoHold.lean#L204)可统一取 5，但[正裕量不能统一](../Tests/Counterexamples/OptimalZenoHold.lean#L241)。

**结论边界。** 事件时钟覆盖 $[0,1)$ 且漏掉 1，定理 7.1 的多段条件版仍保证已覆盖时刻安全。物理轨迹本身可按同一公式延长。本例允许段间改增益，未判定固定增益且状态有界的情形。见[固定模型的独立反例](#fixed-escape-155)和[全时执行的充分条件](Chapter7Coverage.md#full-execution)。

<a id="fixed-escape-155"></a>

## 反例 155 · 固定精确模型与统一重启裕量仍允许有限时间逃逸

**待检验推断。** 真实场与模型固定且完全相同，若所有段均有统一正重启裕量，逐段安全且最优，能否保证全时可执行？[Lean 汇总证明](../Tests/Counterexamples/FixedEscape.lean#L197)验证了固定模型下的独立失败机制。

**动力学。** 取 $u\in[0,1]$，两侧系统均为

$$
\dot p=v,\qquad \dot v=u,\qquad \dot r=r^2+u,\qquad (p,v,r)(0)=(2,0,1).
$$

安全输出为 $p$，相对阶二，两层比较函数均取恒等。误差、各阶误差导数与模型位移阈值均取 $1/8$，仅第三坐标的位移阈值取 1。目标为 $(2,0,0)$，采用欧氏平方距离、单位衰减系数和单位罚权。在同步点 $(2,0,r)$，[高阶精确界](../Tests/Counterexamples/FixedEscapeModel.lean#L195)给出鲁棒行 $u+9/8$。[松弛行残差](../Tests/Counterexamples/FixedEscapeModel.lean#L244)为 $2r^3+r^2+2ru$。对 $r\ge0$，[唯一最优决策](../Tests/Counterexamples/FixedEscapeModel.lean#L279)是 $(0,2r^3+r^2)$。

**为什么仍会聚积。** 在 $[0,1)$ 上，$p=2$、$v=0$、$r(t)=1/(1-t)$。模型与真实轨迹一致，创新恒为零，各物理安全层均为 2。令 $t_n=n/(n+1)$，则 $r(t_n)=n+1$。每次由第三坐标位移达到 1 首次触发。各段均可用[同一裕量](../Tests/Counterexamples/FixedEscape.lean#L104)，但

$$
t_{n+1}-t_n=\frac{1}{(n+1)(n+2)},\qquad L_n^{\min}=(n+1)(n+2).
$$

这里 $L_n^{\min}$ 是[相对段首的增长界下限](../Tests/Counterexamples/FixedEscape.lean#L135)，由终点位移除以段长得到，段内也可达到该估计。它不表示任意两点之间的 Lipschitz 常数。与[反例 154](#optimal-zeno-154)中正裕量消失的机制不同，此处增长界趋于无穷。

**结论边界。** 输出在 $[0,1)$ 上[始终安全](../Tests/Counterexamples/FixedEscape.lean#L184)，完整状态[不能连续延长到 1](../Tests/Counterexamples/FixedEscapePath.lean#L102)。甚至允许更换输入时，由 $\dot r\ge r^2$ 得 $r\ge1$ 和 $(1/r)'\le-1$。因此对每个 $b\ge0$，存在允许输入与从给定初态出发的 $[0,b]$ 经典解[当且仅当 $b<1$](../Tests/Counterexamples/FixedEscapePath.lean#L178)。这是局部 Lipschitz 场，未否定全局增长约束下的延拓定理。输出安全、逐段可行和[全时执行](Chapter7Coverage.md#full-execution)应分别检验。

<a id="force-jump-156"></a>

## 反例 156 · 两次 ACC 求解均有唯一最优对，第二次换力后无法严格重启

**待检验推断。** 审查报告第 9 页追问，在式 (7.36)–(7.37) 中，若两次均满足原制动预算、车距约束可行且冻结 QP 唯一取优，第二个最优力是否必然满足下一保持段的监测条件？[Lean 汇总证明](../Tests/Counterexamples/ForceJump.lean#L143)给出否定答案。它检验的是新力能否实际执行，与单纯检验采样点读数的问题有别。

**第一段。** 质量为 1，初速 1，前车速度 2，力界 $[-10,10]$。正速区的真实、名义阻力分别为 $1+v+v^2$ 与 $1/2+v+3v^2/2$。安全距离取 1，初始车距余量 $b_0=237/800$。模型车距位移半径为 2，其余四个半径均为 $1/20$。两层比较函数取恒等，跟踪目标 2，参考力 3，CLF 衰减系数 5，罚权 1。零时旧力和初始偏移均为零。在 $[0,2]$ 取

$$
\sigma_1(t)=3t/40,\qquad \sigma_2(t)=0,\qquad \sigma_3(t)=1-t/40.
$$

[实际轨迹](../Tests/Counterexamples/ForceJumpPath.lean#L63)在力 3 下有真实速度与模型速度恒为 1，余量为 $b_0+t$。在 $t=2$，模型车距位移[首次达到 2](../Tests/Counterexamples/ForceJumpPath.lean#L110)。零时用旧力 0，段末用旧力 3，两次创新均为零。按原式累计，[两次更新后的偏移也均为零](../Tests/Counterexamples/ForceJumpPath.lean#L147)。

**两次求解。** [最坏速度](../Tests/Counterexamples/ForceJumpQP.lean#L47)为 $19/20$，名义阻力为 $2243/800$。以当前车距余量 $b$ 为中心，力上限为 $b-b_0+3$。取 $C=0$ 时原制动预算两侧为 $2.4$ 和 $12.80375$。令 $a=u-3$，消去松弛后的代价为 $a^2+\max(0,5-2a)^2$。

| 决策时刻 | 硬力区间 | [唯一最优对](../Tests/Counterexamples/ForceJumpOpt.lean#L64) | 换力后的二阶误差幅值 | 阈值 |
| --- | --- | --- | ---: | ---: |
| $0$ | $[-10,3]$ | $(3,5)$ | $0$ | $1/20$ |
| $2$ | $[-10,5]$ | $(5,1)$ | $1/10$ | $1/20$ |

[首段满足 EVT-192](../Tests/Counterexamples/ForceJump.lean#L116)。在第二次决策点，同步状态、保留更新后的偏移并施加力 $u$，两阶导数读数精确为 $(0,(u-3)/20)$。换力至 5 后立即越界，[任意正段长都不能满足原两段执行条件](../Tests/Counterexamples/ForceJump.lean#L127)。把扰动在 2 秒后保持为端点值，[局部解存在](../Tests/Counterexamples/ForceJumpFlow.lean#L64)，并可在一个正时长区间上[持续违反二阶误差界](../Tests/Counterexamples/ForceJumpFlow.lean#L125)。这说明监测证书失效，未推出碰撞。

**开约束与闭裕量。** 严格重启[当且仅当 $2<u<4$](../Tests/Counterexamples/ForceJumpPath.lean#L174)。保留 3 可行，代价在该开区间内严格递减，[下确界为 10](../Tests/Counterexamples/ForceJumpOpt.lean#L93)，[没有最优解](../Tests/Counterexamples/ForceJumpOpt.lean#L109)。直接闭合为 $[2,4]$ 则取到 $(4,3)$，但二阶误差幅值[恰好等于阈值](../Tests/Counterexamples/ForceJump.lean#L80)。

在本例零基线下，设闭窗口为 $\lvert u-3\rvert\le\rho$，预留二阶误差裕量 $1/40$。对 $0\le\rho\le1$，[唯一最优对](../Tests/Counterexamples/ForceJumpOpt.lean#L127)为 $(3+\rho,5-2\rho)$，严格重启当且仅当 $\rho<1$。

| 可用增益信息 | 半径 | 修正最优对 | 代价 |
| --- | ---: | --- | ---: |
| [当前增益 $19/20$](../Tests/Counterexamples/ForceJump.lean#L37) | $1/2$ | $(7/2,4)$ | $65/4$ |
| [增益属于 $[9/10,1]$](../Tests/Counterexamples/ForceJump.lean#L45) | $1/4$ | $(13/4,9/2)$ | $325/16$ |

第二行只对零基线下的换力项取全范围界。若累计历史引入新的残差，须另给基线预算。两种修正力与保留旧力 3 均有[局部安全保持段](../Tests/Counterexamples/ForceJumpFlow.lean#L213)，该段时长依赖实际增长界。见[一般修正条件](Chapter7Coverage.md#gap-margin)和[另设参数的周期采样正例](LibraryUsage.md#gap-margin)。

<a id="restricted-cubic-157"></a>

## 反例 157 · 相对阶和全空间速度像均相同，受限输入下真实边界仍不可行

**待检验推断。** 第 7.1 节按 [MDL-009](TheoremIndex.md#mdl-009) 得到输出同阶后，模型在物理输入界内有一条边界可行指令，能否推出真实系统也有这样的指令？[Lean 汇总证明](../Tests/Counterexamples/RestrictedCubic.lean#L109)给出否定答案，连允许真实侧重选输入也不够。

**共同条件。** 取 $b(z)=z$，安全集为非负半轴，评价点 $x=y=0$。两侧允许输入均为 $U=[-1/2,1/2]$，真实速度和模型速度为

$$
F(x,u)=u^3-\tfrac14,\qquad G(y,u)=u-\tfrac14.
$$

两场的[零输入值](../Tests/Counterexamples/RestrictedCubic.lean#L35)均为 $-1/4$。允许任意实输入时，[三次映射](../Tests/Counterexamples/RestrictedCubic.lean#L38)和[仿射映射](../Tests/Counterexamples/RestrictedCubic.lean#L51)的速度像均为 $\mathbb R$。真实侧[一阶证书](../Tests/Counterexamples/RestrictedCubic.lean#L55)与上述条件共同给出[输出同阶](../Tests/Counterexamples/RestrictedCubic.lean#L67)。

**加入限幅。** 因为 $Db(0)=1$，边界检验就是速度非负。两个输入律都单调递增，最大速率均在同一个端点 $u=1/2$ 取得。

| 系统 | 最大输出速率 | 满足边界条件的允许输入 |
| --- | ---: | --- |
| 仿射模型 | [$1/4$](../Tests/Counterexamples/RestrictedCubic.lean#L81) | [闭区间](../Tests/Counterexamples/RestrictedCubic.lean#L88) $[1/4,1/2]$ |
| 真实系统 | [$-1/8$](../Tests/Counterexamples/RestrictedCubic.lean#L73) | [空集](../Tests/Counterexamples/RestrictedCubic.lean#L94) |

因此模型的受限速度像[不包含于真实侧的受限速度像](../Tests/Counterexamples/RestrictedCubic.lean#L100)。失效发生在把结构上的同阶推到受限可行性的环节。原相对阶定理仍可使用。

**修正与对照。** [迁移判据](Chapter7Coverage.md#boundary-transfer)分别核对是否允许换指令、速率上确界能否取到以及是否满足同一指令的误差预算。[下游正例](LibraryUsage.md#boundary-transfer)保留模型和输入区间，另取真实速度 $2u-1/4$，验证模型的全部可行指令均能通过真实边界检验。见 [P2-01 验收](Chapter7Remediation.md#p2-01)。

<a id="max-norm-158"></a>

## 反例 158 · 最大范数平方不可微时，模型 CLF 代数行低估起点松弛

[Lean 汇总证明](../Tests/Counterexamples/MaxNormCLF.lean#L171) · [式 (7.8) 的两种修正](Chapter7Coverage.md#model-clf) · [P2-02 验收](Chapter7Remediation.md#p2-02)

**待检验的推论。** 在任意实赋范状态空间中，仅凭 `Program.point` 的可行性，能否用同一个松弛量保证式 (7.8) 沿模型轨迹的右导数不等式？进一步，`FeasibleOn` 是否自动给出闭保持段上逐点的微分不等式？

**构造。** 使用 Lean 默认的乘积最大范数。令 $K=0$，$\epsilon=p=1$，$V(z)=\max(z_1^2,z_2^2)$。真实系统与模型均为 $\dot z=(u,-u)$，指令 $u=1$ 同时满足输入界 $[-2,2]$ 和硬约束 $u-1\ge 0$。[共同解](../Tests/Counterexamples/MaxNormCLF.lean#L67)为 $x(t)=y(t)=(1+t,1-t)$，保持段为 $[0,1]$。

沿这条直线延拓到整个实轴有 [$V(y(t))=(1+|t|)^2$](../Tests/Counterexamples/MaxNormCLF.lean#L75)。在零点，左导数为 $-2$，右导数为 $2$。若 $V$ 在 $(1,1)$ 处可微，链式法则将给出双侧导数，产生矛盾。因此 [`fderiv` 在此返回零算子](../Tests/Counterexamples/MaxNormCLF.lean#L115)。这是 Mathlib 对不可微情形的约定。

| 起点检验 | 导数项 | 加上 $\epsilon V(y(0))=1$ 后的精确条件 |
| --- | ---: | --- |
| [代数行](../Tests/Counterexamples/MaxNormCLF.lean#L127) | $0$ | $\delta(0)\ge 1$ |
| [保持段右导数](../Tests/Counterexamples/MaxNormCLF.lean#L132) | $2$ | $\delta(0)\ge 3$ |

**保持段检验。** 取 $\delta(0)=1$，在 $0<t\le 1$ 时取 [$\delta(t)=2(1+t)+(1+t)^2$](../Tests/Counterexamples/MaxNormCLF.lean#L154)。正时间内第一坐标的绝对值严格占优，代数行与微分行一致。原接口允许松弛在起点跳变，故[整段代数检验通过](../Tests/Counterexamples/MaxNormCLF.lean#L163)，微分行在起点仍差 $2$。该见证使用变松弛，不能解读为常数 $1$ 在整段可行。

**适用范围。** 此例排除了将式 (7.8) 的导数解释无条件推广到任意赋范空间的做法。欧氏平方范数满足方案 A 的假设。[最大范数正例](../Tests/ModelCLF.lean#L103)验证方案 B 只需在模型访问的状态处可微。[独立下游](LibraryUsage.md#model-clf)另验模型穿越目标的时刻。

<a id="objective-159"></a>

## 反例 159 · 两组全段可行决策的代价排序反转

[Lean 汇总证明](../Tests/Counterexamples/ObjectiveReversal.lean#L202) · [监测与极值](../Tests/ObjectiveMonitor.lean#L58) · [最优性迁移条件](Chapter7Coverage.md#objective-transfer) · [P2-03 验收](Chapter7Remediation.md#p2-03)

**待检验的推论。** 取相同的初态、动力学、时间区间和目标。若式 (7.17) 的冻结点最优决策能执行至终点，沿途所有约束均成立，是否保证其物理控制也使式 (2.17) 的原始代价最小？

**构造。** 令 $\dot x=\dot y=u$，$x(0)=y(0)=0$，$T=K=1$，$u\in[-1,1]$，$b(z)=z+10$，取恒等增益。原始运行代价为控制平方，终端权重、松弛罚权和 CLF 衰减系数均为 $1$。对每个常指令都使用[同一对真实和模型解](../Tests/Counterexamples/ObjectiveReversal.lean#L75) $x(t)=y(t)=ut$。

- 三个监测半径均为 $1$。状态误差和速差恒为零，两组指令下 $0\le ut\le 1/2$，包括终点在内均未触界。[包络极值](../Tests/ObjectiveMonitor.lean#L76)给出硬约束 $7+u\ge0$，在输入盒上[至少有 $6$ 的裕量](../Tests/ObjectiveMonitor.lean#L111)。
- 原始安全函数满足 $b(x(t))\ge 10$。对照[原始可行与可积性](../Tests/Counterexamples/ObjectiveReversal.lean#L87)、[CLF 左端](../Tests/Counterexamples/ObjectiveReversal.lean#L97)及[整段可行](../Tests/Counterexamples/ObjectiveReversal.lean#L115)，两组常松弛均覆盖 $(1-ut)(1-2u-ut)$ 在 $[0,1]$ 上的全部值。

| 决策 | $(u,d)$ | 冻结点代价与单位时长事件积分 $u^2+d^2$ | 原始代价 $u^2+(1-u)^2$ | 罚项差 $\Delta$ |
| --- | --- | ---: | ---: | ---: |
| A | $(2/5,1/5)$ | $1/5$ | $13/25$ | $8/25$ |
| B | $(1/2,0)$ | $1/4$ | $1/2$ | $1/4$ |

**为何 A 唯一最优。** [冻结约束](../Tests/Counterexamples/ObjectiveReversal.lean#L106)要求 $2u+d\ge1$。对任意可行点，

$$
u^2+d^2-\tfrac15
=(u-\tfrac25)^2+(d-\tfrac15)^2+\tfrac25(2u+d-1).
$$

右侧各项非负，等号只在 A 取得。[唯一性证明](../Tests/Counterexamples/ObjectiveReversal.lean#L161)覆盖整个实数松弛域。A 在事件积分中节省 $1/20$，但相对 B 的罚项差多出 $7/100$，故原始代价反而高出 $1/50$。由[严格反序](../Tests/Counterexamples/ObjectiveReversal.lean#L185)和 B 的原始可行性立即得到 [A 在原问题中非最优](../Tests/Counterexamples/ObjectiveReversal.lean#L195)。证明反序只需要一个更便宜的竞争者。[下游交叉核验](LibraryUsage.md#objective-transfer)还证明 B 的物理控制 $1/2$ 达到了同一原问题的全局最小值。

**再放开松弛。** 保持 A 的物理指令与轨迹，取 $\delta(t)=(1-t)/5$。它在起点仍为 $1/5$，[全段可行](../Tests/ObjectiveTransfer.lean#L77)，[精确积分](../Tests/ObjectiveTransfer.lean#L90)为 $13/75<1/5$。故 A 作为一对常值决策也[不满足允许时变松弛的 `IsOptimalOn`](../Tests/ObjectiveTransfer.lean#L101)。这一步没有证明所有使用控制 $2/5$ 的松弛方案都次优。

**边界。** 同一冻结约束和相同正时长的[积分等价](TheoremIndex.md#evt-058)仍然成立。这里排除的是无条件的跨目标最优性迁移，未否定 CBF 安全保证。另见[等罚项差正例](../Tests/ObjectiveTransfer.lean#L65)和[覆盖全体原始竞争者的下游正例](LibraryUsage.md#objective-transfer)。

<a id="drift-160"></a>

## 反例 160 · 同一最优指令下，重复加入历史速差会破坏严格重启

[Lean 汇总证明](../Tests/Counterexamples/DriftReplay.lean#L130) · [三种更新规则](Chapter7Coverage.md#drift-history) · [两种修正](../Tests/DriftCorrection.lean#L87) · [P2-04 验收](Chapter7Remediation.md#p2-04)

**待检验的推论。** 式 (7.19) 让模型状态在事件时刻与真实状态一致。若按式 (7.20) 把包含本次在内的全部历史速差加到上次漂移上，即使物理指令和增益保持不变，是否每次都能从速差盒内部重新启动？

**系统。** 在实二维欧氏空间取[真实系统与模型](../Tests/DriftPlant.lean#L31)

$$
\dot x=(x_2+u,u),\qquad \dot y=(a+u,u),\qquad
x(0)=y(0)=(0,0),\quad a_0=0,\quad 1\le u\le2 .
$$

安全函数 $b(x)=x_2$，增益取恒等函数，CLF 目标为原点，衰减系数和松弛罚权都为 $1$。两个坐标的状态误差、速差与模型位移半径依次为 $10,1,10$。[坐标](../Tests/DriftPlant.lean#L140)和[安全输出](../Tests/DriftPlant.lean#L169)的相对阶均匹配。鲁棒硬行为 $u-1\ge0$，所有相关冻结点的[唯一最优物理指令](../Tests/DriftOptimum.lean#L116)都是 $1$。

真实轨迹为 $x(t)=(t^2/2+t,t)$。若本段在 $s$ 同步并固定漂移 $a$，则模型为 $y(t)=x(s)+(t-s)(a+1,1)$。在段末读取旧段的第一分量速差 $d=t-a$，第二分量始终为零。用[误差的段内导数](../Tests/Counterexamples/DriftReplay.lean#L76)核对每个读数，避免对重置跳点求跨段导数。

**更新记录。** 初始时刻记为索引零，明确置 $d_0=0$。正索引按更新次数编号。下表只列第一分量，三个读数均来自实际旧段。

| 更新时刻 | 旧漂移 | 本次速差 | 加入的完整历史和 | 新漂移 | 新速差 | 重启检查 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| $1$ | $0$ | $1$ | $1$ | $1$ | $0$ | 严格在盒内 |
| $2$ | $1$ | $1$ | $2$ | $3$ | $-1$ | 首次失去严格裕量，仍在闭盒内 |
| $4$ | $3$ | $1$ | $3$ | $6$ | $-2$ | 仅在下述继续搜索的解释下，首次越出闭盒 |

[实际样本](../Tests/Counterexamples/DriftReplay.lean#L44)、[每次补偿量](../Tests/Counterexamples/DriftReplay.lean#L48)、[漂移递推](../Tests/Counterexamples/DriftReplay.lean#L56)和[共同解、首次触界与重置](../Tests/Counterexamples/DriftReplay.lean#L83)使用同一时钟。三段内每个坐标的[状态误差绝对值至多 $1/2$，模型位移绝对值至多 $8$](../Tests/DriftClock.lean#L121)，这两个通道都未提前触发。

**首次失效在 $t=2$。** [第二次重置](../Tests/Counterexamples/DriftReplay.lean#L123)后已不能调用要求严格内点的保持段定理。若仍按式 (7.18) 只搜索严格晚于段首的下一次等号，速差 $t-3$ 在 $2<t<4$ 时[回到内点](../Tests/DriftClock.lean#L82)，到 $t=4$ 首次再取等。[第三段的闭界](../Tests/DriftClock.lean#L111)由显式表达式另证。第三次重置后的速差为 $-2$，[连闭界也不满足](../Tests/DriftClock.lean#L95)。

真实输出始终为 [$x_2(t)=t\ge0$](../Tests/DriftPlant.lean#L74)。反例排除了上述累计规则自动保证重启的推论，没有给出物理安全性失效的轨迹。改用[单次增量或固定基准重构](Chapter7Coverage.md#drift-history)后重新生成时钟。另见[异号样本与切换指令](LibraryUsage.md#drift-history)。

<a id="rate-161"></a>

## 反例 161 · 两侧空间 Lipschitz 常数之差高估事件 2 的驻留时间

[Lean 汇总证明](../Tests/Counterexamples/RateDifference.lean#L96) · [时间变化界与修正条件](Chapter7Coverage.md#rate-dwell) · [非零初始速差](LibraryUsage.md#rate-dwell) · [P2-05 验收](Chapter7Remediation.md#p2-05)

**检验对象。** 原书第 102 页在算法 1 之前以真实速度各分量的最大空间 Lipschitz 常数 $L$ 和模型速度各分量的最小空间常数 $\bar L$ 构造 $\nu_{\min}/(L-\bar L)$。以下固定输入，采用全域最小可用常数，并按式 (7.18) 的任一分量首次触界解释事件。两个分母都严格为正。

**系统与决策。** 在二维欧氏空间中，令 $1\le u\le2$，取[真实场](../Tests/RatePlant.lean#L43)与[仿射模型](../Tests/RatePlant.lean#L45)

$$
\dot x=(u+2x_2,u),\qquad \dot y=(u-y_2,u),\qquad x(0)=y(0)=0.
$$

安全输出 $b(x)=x_2$，比较函数为恒等函数。[两个坐标](../Tests/RatePlant.lean#L147)和[安全输出](../Tests/RatePlant.lean#L176)均满足相对阶匹配。[监测量](../Tests/RatePlant.lean#L56)的误差、速差、模型位移半径分别为 $2,1,2$，两坐标取相同半径。[原点冻结 QP](../Tests/RateOptimum.lean#L26) 取目标为零，衰减系数与罚权均为 $1$。搜索域中的[共同极值点](../Tests/RateOptimum.lean#L71)为 $(y,e,\dot e)=(0,0,(0,-1))$，用于认证最小值，不要求它是实际轨迹上的读数。[鲁棒行的精确最小值](../Tests/RateOptimum.lean#L118)为 $u-1$。[可行域](../Tests/RateOptimum.lean#L133)为 $[1,2]\times[0,\infty)$，目标为 $u^2+\delta^2$，[唯一最优对](../Tests/RateOptimum.lean#L155)为 $(1,0)$。

**首次触界。** 在该指令下，[共同解](../Tests/RatePlant.lean#L127)及[误差的段内导数](../Tests/RatePlant.lean#L142)给出

$$
x(t)=(t+t^2,t),\qquad y(t)=(t-t^2/2,t),\qquad
e(t)=(3t^2/2,0),\qquad \dot e(t)=(3t,0).
$$

段首状态和速差均为零。在 $0\le t\le 1/3$ 上，状态误差与模型位移各分量的绝对值[不超过 $t$](../Tests/Counterexamples/RateDifference.lean#L27)，第二速差分量恒为零。其余五项[全段严格在界内](../Tests/Counterexamples/RateDifference.lean#L35)。第一速差分量在 $t=1/3$ 首次达到 $1$。这是[事件 2 的首次触界](../Tests/Counterexamples/RateDifference.lean#L60)，也是[三类事件的首次触界](../Tests/Counterexamples/RateDifference.lean#L56)。若要求整组分量同时取等，[本段没有这样的向量事件](../Tests/Counterexamples/RateDifference.lean#L63)，相关语义见[反例 146](#vector-trigger-146)。

**计算对照。** 对任意固定输入，[真实场](../Tests/RateConstants.lean#L42)和[模型场](../Tests/RateConstants.lean#L50)两分量的最小空间常数分别是 $(2,0)$ 和 $(1,0)$。沿第二坐标移动一个单位即能达到相应上界。[极值与阈值](../Tests/Counterexamples/RateDifference.lean#L74)给出 $L=2,\ \bar L=0,\ \nu_{\min}=1$。即使改用第一坐标的两个常数，或[真实向量场](../Tests/RateConstants.lean#L58)与[模型向量场](../Tests/RateConstants.lean#L64)各自的最小常数，差值公式仍然失效。

| 计算方法 | 候选下界 | 与实际 $1/3$ 秒比较 |
| --- | ---: | --- |
| 按原书取最大与最小分量常数 | $1/(2-0)=1/2$ | [高估](../Tests/Counterexamples/RateDifference.lean#L91) |
| 仅取第一分量的常数 | $1/(2-1)=1$ | 同样高估 |
| 两侧速度范数均用上界 $2$ | $1/(2\cdot2+1\cdot2)=1/6$ | [有效，偏保守](../Tests/RateBounds.lean#L27) |
| 沿实际轨迹估计两个速度分量 | $1/(2+1)=1/3$ | [有效且取等](../Tests/RateBounds.lean#L109) |

**反例的边界。** 两侧第一分量速度分别为 $1+2t$ 和 $1-t$，速差的增长率为 $3$。这是单个保持段的定量反例。[物理安全输出](../Tests/RatePlant.lean#L74)在本段为 $t\ge0$，没有构造有限时间内的无限事件序列。不能据此推出失安或 Zeno 现象。

<a id="late-162"></a>

## 反例 162 · 允许迟检时，精确首次触界不能单独保证处理前安全

[Lean 汇总证明](../Tests/Counterexamples/LateDetection.lean#L105) · [逐式核查](Chapter7Coverage.md#sample-guard) · [提前阈值与重启](LibraryUsage.md#sample-guard) · [P2-06 验收](Chapter7Remediation.md#p2-06)

**检验的量词。** 原书第 102 页算法 1 没有明确给出 $\varepsilon$ 的单位与方向。这里专门检验一种解释，即真实首次触界后，旧输入还可以保持至多 $\varepsilon$ 秒。对每个 $\varepsilon>0$ 都存在满足以下条件的系统和允许的处理时刻，使系统在处理前已经失安。结论不涵盖只许提前触发或仅有读数误差的实现。

**系统和优化。** 取 $k\ge1$，输入 $u\in[-2,2]$，初态为零，安全函数 $b(x)=x_1$。真实场、模型场分别为

$$
F_k(x,u)=(u-2kx_2+(u-1)k^2x_2^2,u),\qquad A(y,u)=(u,u).
$$

状态误差、速差、模型位移的各分量半径依次为 $1,1,2$。[参数化系统](../Tests/DelayedPlant.lean#L33)的两坐标与安全输出均匹配一阶相对阶，真实系统与模型均有一阶 HOCBF 证书。原点取目标状态为零，CLF 增益、松弛权重均为 1。[冻结 QP](../Tests/DelayedPlant.lean#L223) 的鲁棒行为 $u-1$，代价为 $u^2+\delta_{\rm clf}^2$，[唯一最优对](../Tests/DelayedPlant.lean#L274) 为 $(1,0)$。因此失安见证无需选取一个次优的指令。

**旧输入持续执行。** [共同解](../Tests/DelayedPlant.lean#L114)为 $x(t)=(t-kt^2,t)$、$y(t)=(t,t)$，故 $\dot e_1(t)=-2kt$。$k=1$ 时恢复[反例 147 的轨迹和监测量](../Tests/DelayedPlant.lean#L93)。

| 时刻或区间 | 连续监测 | 真实安全函数 |
| --- | --- | --- |
| $h=1/(2k)$ | [第一速差分量首次触界](../Tests/DelayedPlant.lean#L187) | $b=1/(4k)>0$ |
| $h<t<1/k$ | [监测闭界已失效](../Tests/DelayedPlant.lean#L191) | $b>0$ |
| $t=1/k$ | [第一速差为 $-2$，式 (7.6) 左侧为 $-1$](../Tests/Counterexamples/LateDetection.lean#L45) | $b=0$，模型输出仍严格为正 |
| $t>1/k$ | 第一速差幅值继续增大 | [真实输出为负，模型输出为正](../Tests/Counterexamples/LateDetection.lean#L39) |

**精确容许时间。** 固定 $k$ 后，对任意迟检时间 $\delta\ge0$，[旧输入执行至 $h+\delta$ 的整段安全](../Tests/DelayedPlant.lean#L211)当且仅当 $\delta\le h$。因此，[窗口内所有迟检均安全](../Tests/Counterexamples/LateDetection.lean#L33)当且仅当 $\varepsilon\le h$。取等时只保证切换状态仍在安全集内，后继指令需要另证。

**不能统一取正迟检量。** 给定 $\varepsilon>0$，取 $k=4+1/(2\varepsilon)$，则 $h<\varepsilon$。开区间 $(1/k,\min\{2/k,h+\varepsilon\})$ 非空。在其中[选取见证](../Tests/Counterexamples/LateDetection.lean#L85)，真实输出已为负，从起点到见证时刻其余五个监测分量仍严格在界内。该构造允许增大 $k$，第一速差的时间变化率 $2k$ 随之增大。固定统一变化界并预留采样和响应裕量后，可改用[单段安全充分条件](TheoremIndex.md#evt-309)。

**数值核对。** 取 $\varepsilon=1/8$ 秒，构造给出 $k=8$。第 $1/16$ 秒首次触界，第 $1/8$ 秒安全函数回到零。若仍保持到最迟处理时间 $3/16$ 秒，则在更早的 $5/32$ 秒，$b=-5/128$、$\dot e_1=-5/2$。此时模型输出为 $5/32>0$，另五个通道一直没有触界。对同一系统，迟检恰为 $1/16$ 秒时仍有整段非负性。

<a id="flat-163"></a>

## 反例 163 · 真实相对阶不能替代一般递推层的严格改善条件

[Lean 汇总证明](../Tests/Counterexamples/FlatHighest.lean#L59) · [规范层与严格改善](Chapter7Coverage.md#highest-tower) · [下游正例](LibraryUsage.md#highest-tower) · [P2-07 验收](Chapter7Remediation.md#p2-07)

**检验的命题。** 在 [EVT-097](TheoremIndex.md#evt-097) 的一般递推层接口中，保留真实与模型相对阶匹配、沿实际解的递推一致性、非负鲁棒行和其余单段条件，删去“鲁棒行严格为正或最高阶误差系数非零”。以下构造还具备精确极值与首次触界，因而也能检验 [EVT-098](TheoremIndex.md#evt-098) 去掉非零系数假设后的弱化版本。两条已入库定理均保留原假设。

**系统。** 真实与模型使用[同一控制仿射系统](../Tests/FlatPlant.lean#L42)，输入 $u\in[-1,1]$，初态为零。令 $b=p$，增益均为恒等函数。

$$
\dot p=v-r^2,\qquad \dot v=u,\qquad \dot r=1+u.
$$

模型域为 $X=\{p\le0,\ v\le0,\ \lvert r\rvert\le1/4\}$。三坐标的各阶误差半径均为 1，模型位移半径均为 $1/4$。在 $X$ 上，[各坐标相对阶](../Tests/FlatPlant.lean#L157)为 $(2,1,1)$，两侧输出均为二阶，且 [真实二阶输入系数](../Tests/FlatPlant.lean#L111)为 $1-2r\ge1/2$。取 $u=0$ 得到共同解

$$
x(t)=y(t)=(-t^3/3,0,t),\qquad 0\le t\le 1/4.
$$

**层值和偏微分。** 用 $p,v,r$ 表示模型状态，$e_{0,p},e_{1,p}$ 表示位置误差及其一阶导数。故意选取

$$
H_0=p+e_{0,p},\qquad H_1=p+v-r^2.
$$

[低层递推一致的充要条件](../Tests/FlatRow.lean#L74)为 $e_{0,p}+e_{1,p}=0$。这沿整条零误差轨迹成立，独立误差盒中却存在[不一致点](../Tests/FlatRow.lean#L119)。真实输出微分是非零的位置投影，$H_1$ 对 $e_1$ 的[偏微分却恒为零](../Tests/FlatRow.lean#L51)。相对阶决定的输入系数与这里要检验的误差系数是两个不同的线性映射。

**冻结极值。** 在式 (7.23) 的受限搜索域上，$H_1\ge0$ 和 $p,v\le0$ 强制[模型状态为原点](../Tests/FlatRow.lean#L87)。误差变量仍允许独立变化。漂移、余项、比较项、最高误差项全为零，输入列恒为 1。[四项最小值和列极值](../Tests/FlatRow.lean#L202)均可取到，[联合最小值](../Tests/FlatRow.lean#L218)也为零，鲁棒行恰为 $u$。选取零指令时，行取等且最高阶误差系数为零，严格改善条件的两个分支同时失效。

| 核验点 | 结果 |
| --- | --- |
| 初始时刻 | [两层均为零](../Tests/Counterexamples/FlatHighest.lean#L31)，各监测分量严格在界内，实际末行取零。 |
| $0<t<1/4$ | [监测仍严格达标](../Tests/FlatPlant.lean#L195)，真实数据已[离开受限搜索域](../Tests/Counterexamples/FlatHighest.lean#L38)。输出 $-t^3/3<0$，实际末行为 $-t^3/3-2t^2-2t<0$。 |
| $t=1/8$ | [具体见证](../Tests/Counterexamples/FlatHighest.lean#L49)给出 $b=-1/1536$，末行为 $-433/1536$。 |
| $t=1/4$ | [第三坐标位移首次触界](../Tests/FlatPlant.lean#L219)。状态误差及其各阶导数一直为零。 |

**改用规范层。** 补回 $e_{0,p}+e_{1,p}$ 后，两层沿原轨迹的[数值完全相同](../Tests/FlatCanonical.lean#L77)，同时恢复全盒低层一致性和非零最高系数。此时原点允许独立的最高误差导数 $d_p=-1$，使零输入下的[末行为 $-1$](../Tests/FlatCanonical.lean#L116)。进一步取模型状态 $(0,0,1/4)$、$e_{0,p}=1$、$e_{1,p}=-15/16$、$d_p=-1$，其他误差分量均为零。[这个盒内点](../Tests/FlatCanonical.lean#L191)的末行为 $-5/2+u/2$。每个允许输入的鲁棒行都[至多为 $-2$](../Tests/FlatCanonical.lean#L233)，并有[有效包络达到该上界](../Tests/FlatCanonical.lean#L245)。

**适用边界。** 纠正层结构会改变独立误差方向的导数及搜索域，必须重算包络。最后一个盒内见证不要求由真实零误差轨迹实现，因此结论只说明该独立盒上的鲁棒约束无允许解。反例没有推翻原书规范 HOCBF 构造下的全部安全结论，也未证明物理问题不可行。

<a id="restart-164"></a>

## 反例 164 · 非零起步的输入列首次触零后无法按原符号规则重启

[Lean 汇总证明](../Tests/Counterexamples/RestartSign.lean#L93) · [两种修正方案](Chapter7Coverage.md#sign-restart) · [下游复用](LibraryUsage.md#sign-restart) · [P2-08 验收](Chapter7Remediation.md#p2-08)

**检验的命题。** 原书第 7.2.3 节给出的第七类事件比较输入系数与最近更新时的符号。若按三值符号解释，即使首段从非零列开始、各列连续、始终具有一阶相对阶、同步后六类盒面均严格在内，也不能保证下一次事件存在最早时刻。[反例 150](#sign-150)在初始时刻已给出零列。本例从合法的首次触发到达这个状态。

**同一条物理轨迹。** [真实系统与模型](../Tests/SignPlant.lean#L31)相同。自车状态为 $(q,r)$，邻居静止在原点，$y$ 为邻居的第一坐标，另一坐标保持为零。令

$$
\dot q=1+u_1,\quad \dot r=u_2,\quad
b=100+\frac{q^2}{2}+r-y,\qquad u=(0,0).
$$

[联合解](../Tests/SignPlant.lean#L61)为 $q=t-1,r=y=0$，误差与速差阈值均为 1，位移半径为 2。[物理输入行](../Tests/SignPlant.lean#L97)为 $(t-1,1)$，全程非零。取恒等增益，$b=100+(t-1)^2/2$，$\dot b+b=(t-1)+100+(t-1)^2/2>0$。

| 时刻 | 第七类事件 | 其他六类及执行 |
| --- | --- | --- |
| $t=0$ | 两列为 $(-1,1)$，可取[裕量与增长界均为 1](../Tests/Counterexamples/RestartSign.lean#L32)。 | 真实与模型同步，误差与速差均为零。 |
| $0<t\le1$ | 第一列在 $t=1$ [首次触零并赢得共同竞争](../Tests/Counterexamples/RestartSign.lean#L59)。 | 位移至多 1，全部盒面严格在内。 |
| $t=1$ 更新 | 第一列参考符号变为 0，第二列仍为 1。 | [同步](../Tests/SignPlant.lean#L69)后仍用相同增益、方向和零输入，位移重新起算。 |
| 任意 $t>1$ | 第一列为正，相对新参考符号[已经变化](../Tests/Counterexamples/RestartSign.lean#L68)。 | 新段的六类盒面本应在 $t=3$ 首次触界。 |

任取候选时刻 $s>1$，$(1+s)/2$ 更早且仍满足事件条件。共同事件时间集为 $(1,\infty)$，[没有最小元](../Tests/Counterexamples/RestartSign.lean#L76)，也不满足永久静默。因 $\lvert c_1(1)\rvert=0$，任何正裕量都无法满足[原列驻留证书](../Tests/Counterexamples/RestartSign.lean#L87)。

**结论边界。** 这里没有产生可枚举的无限更新序列，不能由此断言已经发生 Zeno 累积。真实安全输出始终严格为正。故障出在以零为新参考的首次事件定义。[保留第二列监测](../Tests/SignPolicies.lean#L25)或[采用单位迟滞带](../Tests/SignPolicies.lean#L46)分别得到终点 3 和 2。两者均保留全部物理输入列的[双端鲁棒约束](../Tests/SignBounds.lean#L66)。[无限执行](../Tests/SignExecution.lean)进一步证明，两种修正均能在本例上覆盖整个未来半轴并保持安全。

<a id="projection-165"></a>

## 反例 165 · 逐对可实现且指令相同，仍可能没有共同自车

[Lean 汇总证明](../Tests/Counterexamples/IncompatiblePairs.lean#L81) · [相容性判据](Chapter7Coverage.md#shared-ego) · [独立下游](LibraryUsage.md#shared-ego) · [P2-09 验收](Chapter7Remediation.md#p2-09)

**要检验的推论。** 第 7.2.3 节推广到高阶时，[EVT-166](TheoremIndex.md#evt-166)允许为每一对给出轨迹和向量场。即使各对都能在同一输入下由真实自车实现，也不能将每一对各自存在的自车直接换成一辆共同自车。

**构造。** 状态按位置、速度排列。两辆邻车分别静止在 $y_1=(0,0)$ 和 $y_2=(1,0)$，两份相对记录均为 $d_i=(4,0)$，约定 $d_i=z-y_i$。各车服从双积分器，公共指令 $u=0$。以相对位置为输出，增益取恒等映射。

| 检查 | Lean 证明的结果 |
| --- | --- |
| [单对动力学和阶次](../Tests/Counterexamples/IncompatiblePairs.lean#L35) | 两对均有真实与模型联合轨迹，输出相对阶为 2。 |
| [递推各层](../Tests/Counterexamples/IncompatiblePairs.lean#L42) | $b=\psi_1=\psi_2=4>0$，常值导数在任意限制域上均为零。 |
| [逐对还原](../Tests/Counterexamples/IncompatiblePairs.lean#L56) | 每一对都能单独取一条满足动力学的静止自车轨迹。 |
| [共同还原](../Tests/Counterexamples/IncompatiblePairs.lean#L67) | $d_1+y_1=(4,0)$，$d_2+y_2=(5,0)$。任意非空时域上都不可能有共同的 $z$，一个时刻已经足以排除。 |

**结论范围。** 这排除了从逐对证书直接推出物理相容性的解释。它不否定逐对安全定理，也没有展示碰撞。把第二份相对位置改为 3 就能[还原同一辆静止自车](../Tests/RelativeChecks.lean#L22)。若只核对位置，仍可能漏掉速度冲突。若要求给定的物理动力学，还需[检查重构轨迹的微分方程](TheoremIndex.md#evt-350)。

<a id="flip-166"></a>

## 反例 166 · 每个时刻均匀分布，切换时第一层仍可失效

[Lean 汇总证明](../Tests/Counterexamples/GapFlip.lean#L223) · [真实局部轨迹](../Tests/Counterexamples/GapFlip.lean#L200) · [两种修正](Chapter7Coverage.md#gap-jump) · [独立下游](LibraryUsage.md#gap-jump) · [P2-10 验收](Chapter7Remediation.md#p2-10)

**要检验的推论。** 原书第 7.3 节在书页 108 指定 $\sigma_2(t)$ 在 $[-2,2]$ 上均匀分布。逐时分布只约束每个固定时刻的随机变量。它能否保证车距速率在切换时有共同端点值，或至少把旧段第一层非负性传给新段？

**同一次抽样。** 在 $[-2,2]$ 的归一化勒贝格测度下抽取一次 $U$。固定切换时刻 $s$，取

$$
\sigma_2(t)=
\begin{cases}
 U,&t<s,\\
 -U,&t\ge s.
\end{cases}
$$

[取反保持均匀分布](../Tests/Counterexamples/GapFlip.lean#L44)。[每个固定时刻](../Tests/Counterexamples/GapFlip.lean#L59)的边缘分布相同，几乎处处整条路径的幅值都不超过 2。切换处左极限为 $U$，右值为 $-U$。除 $U=0$ 外，[路径不连续](../Tests/Counterexamples/GapFlip.lean#L79)。

**切换状态。** 取车距余量 $b=1$、$v=v_p=1$，恒等增益下 $\psi_1=q+b$。由式 (7.33) 得 $q^-=U$、$q^+=-U$，因此 $\Delta q=-2U$。当 $U=3/2$，左右第一层分别为 $5/2$ 和 $-1/2$。当 $U=1$，右侧恰为零，仍满足闭安全条件。参见[等号与失败样本](../Tests/Counterexamples/GapFlip.lean#L173)及[共同速率排除证明](../Tests/Counterexamples/GapFlip.lean#L178)。

| 事件 | 对应样本 | Lean 验证 |
| --- | --- | --- |
| 切换前第一层非负 | $1+U\ge0$，即 $U\ge-1$ | [概率 $3/4$](../Tests/Counterexamples/GapFlip.lean#L242) |
| 切换前非负且切换后为负 | $1+U\ge0$ 且 $1-U<0$，即 $U>1$ | [联合概率 $1/4$](../Tests/Counterexamples/GapFlip.lean#L98) |
| 已知切换前第一层非负，切换后为负 | 在 $[-1,2]$ 内取 $(1,2]$ | [条件概率 $1/3$](../Tests/Counterexamples/GapFlip.lean#L253) |

**概率由时间上的关联方式决定。** 若整条路径保持 $\sigma_2(t)=U$，各固定时刻的分布完全相同，联合失败概率却为零。[两种过程的对照](../Tests/GapCoupling.lean#L52)给出两个端点。在这里固定的切换状态下，联合失败事件包含于右侧扰动小于 $-1$ 的事件。只要右侧扰动均匀，其概率就[至多为 $1/4$](../Tests/GapCoupling.lean#L28)，上述取反过程达到该上界。

**物理可实现性与限制。** 在局部轨迹中，质量、三个阻力系数和最小车距取 1，$\sigma_1=0,\ \sigma_3=1$，恒力 3 恰好抵消速度 1 时的阻力。两段都满足[真实车辆方程](../Tests/Counterexamples/GapFlip.lean#L136)。旧段使用左极限延拓至端点，新段使用右值。分别取 $b(t)=1+(t-s)U$ 和 $b(t)=1-(t-s)U$，两侧各 $1/4$ 秒均有 $b(t)\ge1/2$。在失败样本上，旧段第一层全程严格为正。

该构造单独检验 $\sigma_2$ 的分布假设，其他扰动在局部例中固定。它没有指定三种噪声的完整联合模型，也没有计算闭环到达该状态的概率。这里的 $1/4$ 和 $1/3$ 都不能解释为碰撞率。原有 [EVT-192](TheoremIndex.md#evt-192) 和 [EVT-252](TheoremIndex.md#evt-252) 假定公共物理速率，不能把本例的两个单侧值当成该公共速率。

<a id="speed-167"></a>

## 反例 167 · 速度中心严格为正，闭盒内仍无最小点

[Lean 汇总证明](../Tests/Counterexamples/SpeedInfimum.lean#L39) · [边界样本](../Tests/Counterexamples/SpeedInfimum.lean#L61) · [两种修正](Chapter7Coverage.md#speed-floor) · [判据](TheoremIndex.md#evt-395) · [P2-11 验收](Chapter7Remediation.md#p2-11)

**被否定的推论。** 中心速度为正，速度盒紧，因此带符号阻力的速度项能提供 `Gap.Minimum`。

**构造。** 在第 7.3 节的归一化算例中，质量和三个阻力系数均为 1。取中心 $1/40$、半径 $1/20$。盒为 $[-1/40,3/40]$，速度项为 $f(v)=\operatorname{sgn}(v)-v+v^2$。当 $v<0$ 时，$f(v)=-1-v+v^2>-1$，沿负半轴趋近零时趋于 $-1$。零点值为 0，正支为 $(v-1/2)^2+3/4$。因此 $-1$ 是下确界，盒内没有任何点取到它。

**影响范围。** 这组模型和盒无法填入旧 `Decision` 的最小点字段。该事实本身不能判定鲁棒控制集合为空。若只从右侧触零，单位系数时可在零点取最小值，但正速多项式仍不能覆盖零点。系数变化后，跨零盒也可能在正支取到最低值。见[下确界与取得判据](Chapter7Coverage.md#speed-floor)及[可执行的下游正例](LibraryUsage.md#speed-floor)。

<a id="rest-168"></a>

## 反例 168 · 输入允许且初距充足，零速仍无正时长经典解

[Lean 汇总证明](../Tests/Counterexamples/NoRestSolution.lean#L94) · [初始右导数](../Tests/Counterexamples/NoRestSolution.lean#L52) · [平衡正例](../Tests/Counterexamples/NoRestSolution.lean#L104) · [两种修正](Chapter7Coverage.md#speed-floor) · [判据](TheoremIndex.md#evt-414) · [P2-11 验收](Chapter7Remediation.md#p2-11)

**被否定的推论。** 物理输入允许且初始车距满足要求，就可以从静止状态按原带符号阻力经典地执行一段。

**构造与矛盾。** 质量、阻力系数、前车速度和最小车距均为 1。实际扰动取 $(0,0,1)$，模型偏置为零，初始速度和车距为 $(0,2)$，恒力 $u=1/2$ 在允许区间内。真实场与自适应场相同。若在 $[0,T]$ 上有解，$T>0$，则

$$
v'(t)=1/2-\operatorname{sgn}(v(t))-v(t)-v(t)^2,\qquad v(0)=0.
$$

由初始右导数 $1/2$，足够小的正时间内速度严格为正。此时导数小于 $-1/2$，对从零到该时间的区间用中值定理却得到负速度，矛盾。整个论证不要求导数连续。正速公式的光滑延拓给出的零点加速度为 $-1/2$，[与原式相差 1](../Tests/Counterexamples/NoRestSolution.lean#L82)。

**限制与修正。** 零力时两场都有静止跟车解，车距随前车前进而增大。对于冻结的连续驱动项，见[平衡判据](Chapter7Coverage.md#speed-floor)。本例要求初始右导数满足微分方程，未讨论微分包含、仅几乎处处成立的方程或更换零速阻力律。[下游加强验证](../integration/Downstream/IntegralDemo/GapEnvelope.lean#L118)另取模型车距余量 2，证明唯一最优力也可能缺少保持解。

<a id="free-normalization-169"></a>

## 反例 169 · 按各自时域归一化，两个问题均取到最小值却无共同最优解

[反例 169 汇总](../Tests/Counterexamples/FreeNormalization.lean#L237) · [反例 169 源文件](../Tests/Counterexamples/FreeNormalization.lean) · [式 (8.5)–(8.6) 的适用条件](Chapter8Coverage.md#normalization)

**待检验的推论。** 原书第 8.1 节（书页 111，PDF 第 127 页）用状态、输入和时间上的代价上确界作归一化尺度。若终止时间 $T$ 也参与优化，对每个候选过程只在它自己的 $[0,T]$ 上取上确界，式 (8.6) 还能保留式 (8.1) 的全局最优解吗？

**构造。** 取 $\dot x=u$，$x(0)=0$，$x(T)=1$，$x,u\in[0,1]$，硬安全条件为 $b(x)=x\ge0$。运行代价 $C(x,u,t)=1+48\max(0,t-1)^2$ 连续且严格为正。由 $\dot x\le1$ 和终端条件，用中值定理得到[任一可行过程均有 $T\ge1$](../Tests/Counterexamples/FreeNormalization.lean#L89)。代价随时间单调不减，在整个 $[0,1]^2\times[0,T]$ 上的[最大值](../Tests/Counterexamples/FreeNormalization.lean#L102)于 $t=T$ 取得。该最大值与[沿轨迹的积分](../Tests/Counterexamples/FreeNormalization.lean#L120)分别为

$$
M(T)=1+48(T-1)^2,\qquad I(T)=\int_0^T C(x(t),u(t),t)\,dt=T+16(T-1)^3.
$$

取两条[可行的常输入轨迹](../Tests/Counterexamples/FreeNormalization.lean#L71) $x(t)=ut$。原问题固定 $\beta=1$。另取 $\alpha=1/2$，按式 (8.5) 逐个时域换算得到 $\beta(T)=M(T)$，式 (8.6) 给出 $J_{\rm n}=(T+I(T)/M(T))/2$。

| 轨迹 | $(T,u)$ | $M(T)$ | $I(T)$ | 固定权重 $T+I(T)$ | 逐个时域换权 $M(T)T+I(T)$ | 归一化 $J_{\rm n}$ |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| [A](../Tests/Counterexamples/FreeNormalization.lean#L175) | $(1,1)$ | $1$ | $1$ | $2$ | $2$ | $1$ |
| [B](../Tests/Counterexamples/FreeNormalization.lean#L182) | $(5/4,4/5)$ | $4$ | $3/2$ | $11/4$ | $13/2$ | $13/16$ |

**全局最优性。** 对全部可行过程，[固定权重代价](../Tests/Counterexamples/FreeNormalization.lean#L161) $2T+16(T-1)^3\ge2$，等号恰在 $T=1$ 时成立。因 $M(T)\ge1$ 且 $M(1)=1$，[逐个时域换权](../Tests/Counterexamples/FreeNormalization.lean#L164)也有相同的最优解集。A 取得这两项的下界。所有原问题最优解的归一化代价都为 $1$，而 B 只需 $13/16$，故[没有一个原问题最优解在归一化后仍最优](../Tests/Counterexamples/FreeNormalization.lean#L198)。这里仅用 B 作严格更优的见证，未断言 B 在归一化问题中最优。

**归一化问题也有最优解。** 对每个 $T\in[1,2]$，常输入 $u=1/T$ 都能实现该终止时间。$M(T)>0$，故 $J_{\rm n}$ 在这个紧区间上连续并取到最小值。对 $T>2$，仅时间项就有 $T/2>1$，已经超过 A 的归一化代价。因此[区间上的最小值也是全局最小值](../Tests/Counterexamples/FreeNormalization.lean#L210)。

**反序的原因。** 即使逐个时域代入式 (8.5)，A 与 B 的代价次序仍与归一化结果相反。每个候选上都有 $J_{\rm n}=(M(T)T+I(T))/(2M(T))$，但两个乘数分别为 $1/2$ 和 $1/8$。若所有候选共用同一个正尺度并按式 (8.5) 匹配固定权重，缩放因子相同，排序就会保留。本例若另选一个共同常数作尺度，它就无法同时等于两个时域上的上确界。

## 更新规则

新增或修改定理时，记录原书位置或项目来源、Lean 声明、假设变化、解的时间域、结论与已知反例。同步更新[定理索引](TheoremIndex.md#maintenance)、相关[验收清单](BookMap.md)和可运行测试。按[本地验证](../README.md#本地验证)检查代码、索引及公理依赖，另行人工核对数学含义。

<a id="stationarity-170"></a>

## 反例 170 · 满足一阶条件、逐时极小与终时局部最优，仍可失去全局最优性

[反例 170 汇总](../Tests/Counterexamples/FreeStationarity.lean#L207) · [反例 170 源文件](../Tests/Counterexamples/FreeStationarity.lean) · [第 8.2.1 节的必要条件](Chapter8Coverage.md#stationarity)

**待检验的推论。** 原书印刷第 112–113 页（PDF 第 128–129 页）。若自由终时过程可行，全部路径不等式严格成立，且满足式 (8.11)–(8.14)，即使再要求 Hamiltonian 逐时最小，能否据此判定全局最优？

**构造。** 取 $\dot x=u$、$x(0)=0$、$x(T)=1$、$x,u\in[-2,2]$、$b(x)=x+1$、$\beta=1/8$，令 $C(x,u,t)=u^2+7(2-t)^2/8$。A 与 B 的输入、状态盒及安全约束在各自闭段上[全部严格](../Tests/Counterexamples/FreeStationarity.lean#L166)。两条轨迹均达到硬终点。

| 轨迹 | 终时 | 状态与控制 | 原始代价 |
|---|---:|---|---:|
| [A](../Tests/Counterexamples/FreeStationarity.lean#L104) | 1 | $x=t,\ u=1$ | $19/6$ |
| [B](../Tests/Counterexamples/FreeStationarity.lean#L107) | 2 | $x=t/2,\ u=1/2$ | $37/12$ |

**一阶条件。** A 取常协态 $\lambda=\nu=-2$。[协态方程、驻值条件、终端横截条件及协态边界条件](../Tests/Counterexamples/FreeStationarity.lean#L175)全部成立。把输入留作变量 $v$，有

$$
H(t,v)=(v-1)^2+\frac78\big((2-t)^2-1\big).
$$

在每个时刻，$v=1$ 都是[全实轴上的唯一极小点](../Tests/Counterexamples/FreeStationarity.lean#L191)。但[终端与初值的比较](../Tests/Counterexamples/FreeStationarity.lean#L196)给出 $H(1,1)=0$ 而 $H(0,1)=21/8$，显含时间的代价不允许将终端等式直接推广到整段。

**局部与全局。** [可行终时](../Tests/Counterexamples/FreeStationarity.lean#L75)恰为 $T\ge1/2$。每个这样的 $T$ 下，常输入 $u=1/T$ [在所有有效过程之中取到最小值](../Tests/Counterexamples/FreeStationarity.lean#L89)。积分并[因式分解](../Tests/Counterexamples/FreeStationarity.lean#L53)得到

$$
F(T)=\frac1T+\frac{T}{8}+\frac7{24}\big((T-2)^3+8\big),\qquad
F(T)-F(1)=\frac{(T-1)^2\big(7(T-2)^2-4\big)}{24T}.
$$

当 $0<\lvert T-1\rvert<1/5$，上式严格为正。故 [A 在终时邻域内最优](../Tests/Counterexamples/FreeStationarity.lean#L110)，其中异时竞争者都严格落后，同终时竞争者不能改善。[邻域内的并列者](../Tests/Counterexamples/FreeStationarity.lean#L124)还必须在整个闭段上满足 $x(t)=t$、$u(t)=1$，没有约束区间外的函数值。这里的邻域仅限制终时，比较域包括该范围内所有有效轨迹。然而 [B 比 A 节省 $1/12$](../Tests/Counterexamples/FreeStationarity.lean#L138)，且 [B 自身也不满足终时局部最优的必要条件](../Tests/Counterexamples/FreeStationarity.lean#L200)。

全局最小值[确实存在](../Tests/Counterexamples/FreeStationarity.lean#L146)。在 $[1/2,26]$ 上连续的 $F$ 能取到最小值，$T>26$ 时仅时间项就超过 A 的代价。这一反例否定所列条件的一般充分性，保留其在相应假设下的必要性。

**同模型对照。** 仅改时间权重为 $65/288$。此时 $T=3/2$ 的匀速过程满足全部简化极值方程，且逐时唯一极小，仍可在任意小的终时邻域找到改进。[直接证明](../Tests/Counterexamples/FreeStationarity.lean#L247)与[代价差公式](Chapter8Coverage.md#stationarity)说明，方程也不足以推出终时局部最优。此组参数与 A、B 的代价分开比较。

<a id="frozen-target-171"></a>

## 反例 171 · 冻结移动参考时，名义下降判据通过但实际误差增大

[反例 171 汇总](../Tests/Counterexamples/FrozenTarget.lean#L85) · [反例 171 源文件](../Tests/Counterexamples/FrozenTarget.lean) · [式 (8.23) 与完整链式法则](Chapter8Coverage.md#moving822)

**待检验的推论。** 对 $V(t,x)=(x-r(t))^2$，若只对 $x$ 求导后代入系统速度，并得到 $D_x V\,\dot x+\epsilon V\le\delta$，是否必有 $\dot V+\epsilon V\le\delta$？这里 $\dot V$ 表示沿实际轨迹的完整导数。

**同一初值和规划时域。** 在 $[0,1]$ 取 $\dot x=u$、$x(0)=0$、$\lvert u\rvert\le2$、$\lvert x\rvert\le2$、$b=x+1$。以单位位移、时间权重 1、运行代价 $u^2$ 规划，[最优计划](../Tests/Counterexamples/FrozenTarget.lean#L38)的终时为 1，$x^*(t)=r(t)=t$。取实际控制 $u=1/2$、轨迹 $x(t)=t/2$。[物理可行性](../Tests/Counterexamples/FrozenTarget.lean#L67)包括真实动力学、初值、输入、状态及安全约束。执行层不要求命中规划终点。

**计算。** 取 $\epsilon=1$、$\delta=w=0$。初始误差为零，但沿解 $y=-t/2$，$V=t^2/4$。在相同轨迹上比较两个量。

| 检验 | 左端 | $t=1$ |
| --- | --- | --- |
| [固定 $t$ 后只取状态偏导](../Tests/Counterexamples/FrozenTarget.lean#L41) | $2yu+V=-t/2+t^2/4\le0$ | $-1/4$ |
| [沿实际轨迹求导](../Tests/Counterexamples/FrozenTarget.lean#L51) | $2y(u-\dot r)+V=t/2+t^2/4$ | $3/4$ |

遗漏项是 $-2y\dot r=t$。[每个正时刻](../Tests/Counterexamples/FrozenTarget.lean#L57)真实左端都严格为正，[终点对照](../Tests/Counterexamples/FrozenTarget.lean#L62)的差恰为 1。

**适用边界。** 反例否定冻结移动参考的蕴含关系。若原书式 (8.23) 的 Lie 导数已经在含参考运动的误差系统上计算，以上构造不反驳该解释。这里没有声称 $u=1/2$ 是跟踪优化器的最优输出。补充条件是使用真实误差动力学，显式处理时间、反馈和扰动项，详见[受扰估计](Chapter8Coverage.md#estimate822)。

<a id="hard-noise-172"></a>

## 反例 172 · 三条标称硬约束全程严格成立，受扰轨迹仍越过安全边界

[反例 172 汇总](../Tests/Counterexamples/HardSafety.lean#L200) · [反例 172 源文件](../Tests/Counterexamples/HardSafety.lean) · [原书三式的适用条件](Chapter8Coverage.md#hard8222)

取 $t\in[0,1]$，$\dot x=u+w$，$x(0)=1/4$，输入盒 $[-1,1]$、状态盒 $[-2,2]$、安全函数 $b=x$。安全行与状态两侧都是[相对阶一](../Tests/Counterexamples/HardSafety.lean#L168)，单位罚权，增益在整个实轴取恒等函数。原计划用 $u^*=1/2$ 到达目标 $3/4$，[满足无扰动规划约束](../Tests/Counterexamples/HardSafety.lean#L57)。

实际执行精确回放该输入，取 $w=-1$，于是 $x(t)=1/4-t/2$。三条[原书展开行](../Tests/Counterexamples/HardSafety.lean#L193)与[递推行](../Tests/Counterexamples/HardSafety.lean#L145)在整个区间一致。

| 行 | 标称残差 | 闭段最小值 |
| --- | --- | --- |
| (8.24) 安全 | $x+u=3/4-t/2$ | $1/4$ |
| (8.25) 上界 | $2-x-u=5/4+t/2$ | $5/4$ |
| (8.26) 下界 | $2+x+u=11/4-t/2$ | $9/4$ |

实际轨迹不离开状态盒，却在 $t=1/2$ 以速度 $-1/2$ 穿过零点，此后[每个时刻均不安全](../Tests/Counterexamples/HardSafety.lean#L97)，终点为 $-1/4$。即使只在非负半轴定义增益，第一次接触时标称行仍有 $1/2$ 的正裕量。三行在越界后仍成立的陈述使用了上述线性延拓。

**结论边界。** `Tracking.Feasible` 中的允许集取成三条标称行，状态盒和输入盒均合法，但 `Tracking.Physical` 失败。这否定的是将标称三式直接用于式 (8.7) 受扰执行的充分性，不否定无扰动比较定理，也没有假设回放输入由某个优化器选出。

**同一初值和扰动下的修正。** 对半径 $M=1$ 的对称区间，三行统一要求残差至少为 1。前两行合起来只能取 $u=1-x$。此时[实际解](../Tests/Counterexamples/HardSafety.lean#L231)为 $e^{-t}/4$，始终严格为正。[精确门槛与逐行冲突](Chapter8Coverage.md#joint8222)区分控制能力与安全证明。

<a id="lower-noise-173"></a>

## 反例 173 · 二阶末行对整个扰动球成立，位置层仍越界

[反例 173 汇总](../Tests/DisturbedHOCBF.lean#L124) · [反例 173 源文件](../Tests/DisturbedHOCBF.lean) · [逐层扰动](Chapter8Coverage.md#disturbed8222)

**检验的推断。** [反例 172](#hard-noise-172) 提示应当收紧末行。如果相对阶是二，初始两层合格，末行已按已知半径对全部方向收紧，是否就够了？

取双积分器 $\dot q=v+w_q,\ \dot v=u+w_v$，障碍 $b=q$，两层增益均为恒等函数，$\psi_1=q+v$。采用 Lean 乘积空间上的最大范数，故 [末层梯度的对偶范数](../Tests/DisturbedHOCBF.lean#L53) 为 2。令 $0\le t\le 1/4$，

$$
u=4,\qquad w=(-1-4t,0),\qquad (q,v)=(-t,4t).
$$

- 初始 $q=\psi_1=0$，标称相对阶为二。给定过程满足实际微分方程，$\lVert w\rVert_\infty\le 2$。
- 标称末行 $u+2v+q=4+7t\ge4$，恰能覆盖半径 2 所需的最坏损失 4。对每个允许的扰动，末行均成立。
- 低层投影为 $w_q=-1-4t<0$。尽管 $\psi_1=3t\ge0$，实际 $\dot q+q=\psi_1+w_q=-1-t<0$，终点 $q=-1/4$。

这说明只收紧末层不能处理任意低层扰动。若已知扰动只作用于速度通道，位置层投影为零，可以使用[二阶等号正例](../Tests/DisturbedHOCBF.lean#L102)中的比较方法。逐层投影非负是这里采用的一组充分条件，并非所有安全轨迹都必须满足的条件。

<a id="ocbf-hold-174"></a>

## 反例 174 · 连续参考代价为零，保持首个最优输入仍会越界

[反例 174 汇总](../Tests/Counterexamples/OCBFHold.lean#L304) · [反例 174 源文件](../Tests/Counterexamples/OCBFHold.lean) · [保持裕量与后继可行](Chapter8Coverage.md#hold8223)

**所检验的推断**　如果参考沿途满足全部硬行，而且不断重算时具有唯一最优输入，采样后能否一直使用第一条命令？

取 $\dot x=u$，$x(0)=1$，状态和输入盒均为 $[-2,2]$，另要求 $b(x)=x\ge0$。三行均为一阶，安全增益 $2x$，上下界增益为恒等函数。无扰动，衰减率和松弛权重均为 1。参考为

$$
x^*(t)=1-t+t^2/2,\qquad u^*(t)=t-1,\qquad 0\le t\le3/2 .
$$

该规划取终点 $5/8$、时间权重 0 和运行成本 $(u-(t-1))^2$，全局最优。输入参考和状态参考直接取上述两条曲线。沿参考的安全行、上界行、下界行分别为 $t^2-t+1$、$2-t^2/2$ 和 $2+t^2/2$，均严格为正。连续跟踪及联合积分代价均为零，每个点的唯一最优对是 $(u^*(t),0)$。

首点取 $(-1,0)$，保持物理输入 $-1$ 得到 $x(t)=1-t$。对 $0\le h\le3/2$，以下三种要求有不同的临界值。

| 闭段 $[0,h]$ 内的要求 | 精确条件 | 原因 |
| --- | --- | --- |
| [保持原决策对](../Tests/Counterexamples/OCBFHold.lean#L272) | $h=0$ | 软残差为 $t^3+t^4/4$，任意正时刻均需正松弛。 |
| [保持原输入，逐时可重选松弛](../Tests/Counterexamples/OCBFHold.lean#L249) | $h\le1/2$ | 安全硬行为 $1-2t$。在 $h=1/2$ 可取[新松弛 $9/64$](../Tests/OCBFHold.lean#L120)。 |
| [实际状态满足安全约束](../Tests/Counterexamples/OCBFHold.lean#L291) | $h\le1$ | 安全函数值为 $1-t$，终时为 $-1/2$。状态盒和输入盒本身未被违反。 |

即使沿这条越界轨迹，每个时刻[另选输入 1 仍有可行决策](../Tests/Counterexamples/OCBFHold.lean#L282)。这一区别来自量词。允许重选的输入可随时间变化，安全证书则必须覆盖实际施加的命令。本例只否定从采样点最优性直接推断任意保持长度安全。

<a id="ocbf-cost-175"></a>

## 反例 175 · 逐时唯一最优与原跟踪最优同时成立，联合积分代价仍较高

[反例 175 汇总](../Tests/Counterexamples/OCBFCost.lean#L321) · [反例 175 源文件](../Tests/Counterexamples/OCBFCost.lean) · [最优性迁移](Chapter8Coverage.md#cost8223)

取 $t\in[0,1]$，$x(0)=0$，输入盒 $[-3,3]$，状态盒 $[-4,4]$，$b=x+4$。标称计划 $x^*=-t,\ u^*=-1$ 在终点 $-1$、时间权重 0、运行代价 $(u+1)^2$ 下全局最优。实际动力学为 $\dot x=u+1$。保留输入参考 $-1$，输出为 $x$，可微参考映射 $F(z,x)=x-x^2+z^2$ 满足 $F(x,x)=x$。取 $z=-t$，于是误差 $e=x^2-t^2$。软预算取零，衰减率及松弛权重均为 1。

| 同初态、同终时的执行 | 实际状态 | 最小平方松弛对应的 $\delta$ | 式 (8.15) | 式 (8.27) |
| --- | --- | --- | --- | --- |
| 保留输入 $u=-1$ | $0$ | $t^4+4t^3$ | $0$ | $214/63$ |
| 保留状态 $u=-2$ | $-t$ | $0$ | $1$ | $1$ |

两者都物理可行，且在每个常值硬预算 $0\le M\le1$ 下均满足联合约束。只有 $M=1$ 覆盖本例实际扰动的范数。物理输出具有一阶相对阶，反馈参考却使[误差的输入系数](../Tests/Counterexamples/OCBFCost.lean#L187)在 $x=0$ 消失。此时软残差与当前输入无关，逐时唯一最优输入始终为 $-1$。沿该轨迹，任何满足联合行且平方可积的松弛，其费用至少为

$$
\int_0^1(t^4+4t^3)^2\,dt=\frac19+1+\frac{16}7=\frac{214}{63}>1 .
$$

因此第一条轨迹即使重选任意可行松弛也无法在式 (8.27) 取到最优。第二条只提供严格更优的竞争者。本例适用于允许上述反馈参考的模型，未检验额外要求误差输入系数处处非零的更强命题。两条轨迹使用各自的状态，固定一个状态做瞬时代价比较无法排除跨轨迹改进。

<a id="recovery-rate-176"></a>

## 反例 176 · 每时增长最快且整段最优，仍然到不了边界

[反例 176 汇总](../Tests/Counterexamples/Recovery.lean#L315) · [反例 176 源文件](../Tests/Counterexamples/Recovery.lean) · [第 8.2.3.1 节核查](Chapter8Coverage.md#cost8231)

考察一阶安全函数 $b(x)=x$、输入 $0\le u\le1$、状态盒 $[-2,2]$ 及无扰动系统 $\dot x=-x-1+u$。从零出发的[原规划](../Tests/Counterexamples/Recovery.lean#L87)取 $x^*=0,u^*=1$，代价为零。另从越界状态 $x(0)=-1$ 开始恢复。这一步直接给出负初值，没有主张原无扰动最优轨迹自行越界。

任取有限 $T>0$ 与奖励系数 $K>0$。令 $u=1,\ \delta=0,\ c(t)=e^{-t}$，则 $x(t)=-e^{-t}$，实际增长率等于处处严格正的 $c$。保留的硬行与软行同时可行。沿此轨迹，三元决策[逐时唯一最优](../Tests/Counterexamples/Recovery.lean#L201)，增长率也已最大。它还是[整段积分最优解](../Tests/Counterexamples/Recovery.lean#L288)，代价为 $-K(1-e^{-T})$。

为何换一个输入也无济于事？任意允许输入都满足 $\dot x+x=u-1\le0$。因此 $e^t x(t)$ 不增，[所有执行均有](../Tests/Counterexamples/Recovery.lean#L111) $x(t)\le-e^{-t}<0$。任一合格恢复决策的[累计增长](../Tests/Counterexamples/Recovery.lean#L262)满足

$$
\int_0^T c(t)\,dt\le 1-e^{-T}<1=-b(x(0)).
$$

即使时域取得很长，有限时刻依然差一个正数。若 $T\ge 1/\varepsilon$，则没有合格决策能在整个时域保持 $c\ge\varepsilon>0$。这也说明额外的正下限需要检查可行性。修正结论见[累计下界和首次到达](Chapter8Coverage.md#deadline8231)。

<a id="recovery-noise-177"></a>

## 反例 177 · 正的标称速率被有界均匀扰动抵消

[反例 177 汇总](../Tests/Counterexamples/RecoveryNoise.lean#L306) · [反例 177 源文件](../Tests/Counterexamples/RecoveryNoise.lean) · [第 8.2.3.1 节核查](Chapter8Coverage.md#executed8231)

取 $\dot x=u+Z$、$u\in[0,1]$、$b(x)=x$，状态盒为 $[-5,5]$。在区间 $[-3,-2]$ 上均匀抽取一次 $Z$，整条轨迹使用同一个样本。每一时刻都有[相同的均匀边缘分布](../Tests/Counterexamples/RecoveryNoise.lean#L36)，时间之间完全相关。无扰动原规划从 $t=-1,x=0$ 出发，取 $x^*(t)=t+1,u^*=1$。实际先执行 $u=1$，在 $t=0$ 已有 $x(0)=1+Z\le-1$。

在 $[0,1]$ 上重启，使用满足 $F(x,x)=x$ 的参考映射 $F(r,x)=x-(x-r)x$。任意 $K>0$ 下，$(u,\delta,c)=(1,0,1)$ 沿 $x(t)=(1+Z)(t+1)$ [逐时最优](../Tests/Counterexamples/RecoveryNoise.lean#L210)，该执行也[积分最优](../Tests/Counterexamples/RecoveryNoise.lean#L228)。但任何允许输入均有 $\dot b=u+Z\le-1$，[全部执行](../Tests/Counterexamples/RecoveryNoise.lean#L244)均满足 $x(t)\le-1-t$。

[失败事件的概率等于 1](../Tests/Counterexamples/RecoveryNoise.lean#L294)只针对上述概率模型和恢复时域。已知有界或各时刻边缘均匀，仍需核实扰动方向及控制能力。可改用实际投影下界，或从标称增长中扣除覆盖整组扰动的裕量。本例即使知道完整支持集，也没有足够的输入能力保证正净增长。

<a id="recovery-attainment-178"></a>

## 反例 178 · 严格正约束可使最优值不取到，奖励也可能选慢速

[反例 178 汇总](../Tests/Counterexamples/RecoveryAttainment.lean#L268) · [反例 178 源文件](../Tests/Counterexamples/RecoveryAttainment.lean) · [第 8.2.3.1 节核查](Chapter8Coverage.md#optimum8231)

取 $\dot x=u$、$u\in[-1,1]$、$b(x)=x$，原规划 $x^*=1-t,\ u^*=-1$。仅比较越界重启点 $t=0,x=-1$ 的[三元决策](../Tests/Counterexamples/RecoveryAttainment.lean#L129)。保留其他行后，约束为 $0<c\le u\le1,\ \delta\ge-4u$，代价为 $(u+1)^2+\delta^2-Kc$。当 $K>0$，固定 $u$ 取 $\delta=0,c=u$ 最优。于是只需求 $1+(2-K)u+u^2$ 在 $(0,1]$ 上的最小值。

| 本例的奖励系数 | 单点结果 |
| --- | --- |
| $0<K\le2$ | [下确界为 1](../Tests/Counterexamples/RecoveryAttainment.lean#L181)，只有趋近被排除的 $u=0$ 才能逼近，[无最优解](../Tests/Counterexamples/RecoveryAttainment.lean#L196)。 |
| $2<K<4$ | [唯一最优](../Tests/Counterexamples/RecoveryAttainment.lean#L230)为 $u=c=(K-2)/2,\ \delta=0$。例如 $K=3$ 只取一半的最大速率。 |
| $K\ge4$ | [唯一最优](../Tests/Counterexamples/RecoveryAttainment.lean#L236)为 $u=c=1,\ \delta=0$，此时才达到最大可行速率。 |

加入 $c\ge\varepsilon>0$ 时，[修正问题存在最优解当且仅当](../Tests/Counterexamples/RecoveryAttainment.lean#L160) $\varepsilon\le1$。这些阈值来自本例的参考及代价系数，不能直接套用到其他系统或整段积分优化。

<a id="positive-degree-179"></a>

## 反例 179 · 正阶下降时关键层可为负，逐时递推发生跳变

[反例 179 汇总](../Tests/Counterexamples/PositiveDegree.lean#L179) · [反例 179 源文件](../Tests/Counterexamples/PositiveDegree.lean) · [第 8.2.3.2 节核查](Chapter8Coverage.md#rows8232)

**检验的推断**　原书由定义 8.1 推断当前关键层严格为正，继而使用高阶不变性。式 (8.39) 检查的是原始导数的符号，式 (8.40) 的关键行还要减去 $\varepsilon$。逐时重算正阶会改变递推分支。

令 $\dot x=v,\ \dot v=u,\ u\in[-1,1]$，$b=x$，$\varepsilon=1$。取合法常值输入 $u=1$，初值 $(-1/2,-1)$。已核实[相对阶为 2](../Tests/Counterexamples/PositiveDegree.lean#L30)及[真实执行](../Tests/Counterexamples/PositiveDegree.lean#L58)

$$
x(t)=\tfrac12(t-1)^2-1,\qquad v(t)=t-1.
$$

在 $[0,2]$ 上始终有 $x\le-1/2$。令上层增益为恒等函数，以下仅在各段内部计算通常导数。

| 时域 | 正阶 | 第一层 $\psi_1$ | 第二层 $\psi_2$ |
| --- | --- | --- | --- |
| $0\le t<1$ | 2 | $t-1$ | $1-1=0$ |
| $t=1$ | 2 | $0$ | 整个区间内不存在所需导数 |
| $1<t\le2$ | 1 | $t-2$ | $1+(t-2)=t-1$ |

这给出两个独立的检查点。

1. 在 [$t=3/2$](../Tests/Counterexamples/PositiveDegree.lean#L124) 处，$\rho=1$，速度为 $1/2>0$，但 $\psi_1=-1/2$。在 [$t=2$](../Tests/Counterexamples/PositiveDegree.lean#L131) 处速度恰等于 $\varepsilon$，关键层只达到零。定义 8.1 没有给出所需的严格裕量。
2. [切换点的值为 0](../Tests/Counterexamples/PositiveDegree.lean#L96)，[右极限为 $-1$](../Tests/Counterexamples/PositiveDegree.lean#L100)，因此不存在右导数。即使[除切换点外末行均非负](../Tests/Counterexamples/PositiveDegree.lean#L138)，仍[不存在整段逐时递推](../Tests/Counterexamples/PositiveDegree.lean#L160)。证明用导数唯一性确定第一层，再用其跳变排除任何满足条件的辅助函数、斜率及增益。

**适用范围**　反例否定上述推理和逐时切换时自动可导的假设。它没有否定这条轨迹稍后恢复的可能性。[同一双积分器的下游正例](LibraryUsage.md#high-recovery)把第一阶段固定到 $3/2$，以 $\varepsilon=1/2$ 重启第二阶段，在 $1+\sqrt2$ 首次到零。分段证书允许重算辅助函数，并各自在所属闭区间内取导数。

<a id="recovery-authority-180"></a>

## 反例 180 · 输入确实出现于二阶导数，仍可能无法取得正加速度

[反例 180 汇总](../Tests/Counterexamples/RecoveryAuthority.lean#L141) · [反例 180 源文件](../Tests/Counterexamples/RecoveryAuthority.lean) · [第 8.2.3.2 节核查](Chapter8Coverage.md#authority8232)

**检验的推断**　当 $\rho=m$ 时，相对阶证书只说明最高阶导数依赖输入。其值能否为正，还受漂移、允许输入和扰动限制。

取 $\dot x=v,\ \dot v=-1+u,\ u\in[0,1]$，$b=x$，从 $(-1,0)$ 出发。[相对阶为 2](../Tests/Counterexamples/RecoveryAuthority.lean#L41)，二阶输入系数为 1。[常值输入 1](../Tests/Counterexamples/RecoveryAuthority.lean#L80) 给出全时静止解，正阶始终为 2，最高阶导数为 0。对于任意允许的控制和已有解，

$$
\ddot x=-1+u\le0,\qquad v(t)\le0,\qquad x(t)\le-1.
$$

[不可能性证明](../Tests/Counterexamples/RecoveryAuthority.lean#L105) 对任意有限时域逐层使用导数符号，不依赖某一优化器的选取。即使延长执行时间，也无法使此例恢复。

**修正与边界**　改用输入区间 $[0,U]$，取范数球半径 $W$。对于这个模型的最高层行，[存在正的鲁棒加速度下界当且仅当](../Tests/RecoveryAuthority.lean#L37) $U>1+W$。取 $U=3,W=2$ 时最坏加速度为零，[扰动 $(0,-2)$ 达到等号](../Tests/RecoveryAuthority.lean#L27)。取 $U=3,W=1$、$u=3$、$w=(0,-1)$ 时，[执行](../Tests/RecoveryAuthority.lean#L86)为 $x=-1+t^2/2,\ v=t$，两秒时到达 $(1,2)$。最高层行的结论应用到位置导数链时，还需低层相容性。[同样大小的水平扰动](../Tests/RecoveryAuthority.lean#L108)可使实际位置导数与漂移速度不相等。

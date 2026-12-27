# 第 7 章逐式核查 · 未知动力学与事件触发控制

[路线 11](BookMap.md#step-11) · [相对阶接口](Architecture.md#model-matching) · [反例 145](Assumptions.md#coordinate-145) · [独立下游](LibraryUsage.md#model-matching) · [复验方法](#verification) · [维护规则](#update)

**当前范围**　仅第 7.1 节，书页 95–96，PDF 第 111–112 页。以 [v0.6.0](Release.md#v0-6-0) 为稳定基线，以 [`3ba2c29`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/commit/3ba2c2923894f302b22d65ed81d0e0575258a650) 为开发基线。第 7.1 节收录 11 条主库结论。误差界、触发、重置和定理 7.1–7.2 均未开展。

| 原书对象 | 本次处理 | 证明边界 |
| --- | --- | --- |
| 假设 7.1 及脚注 | [真实系统的坐标相对阶表](#coordinates) | 表是外部给定的数据。验证它对真实动力学成立，不从传感器数据识别阶数。 |
| OCP-U | [核查目标和约束](#ocpu) | 本节仅明确数学任务，未构造最优控制器。 |
| 式 (7.1) 与第 1 步 | [仿射模型及共同输入](#joint) · [安全函数匹配](#matching) | 仿射性只施加于模型。坐标表相同不足以保证安全输出同阶。 |
| 第 2–4 步 | 原书给出的后续求解路线 | 本批没有证明安全、可行性或代价最优性。 |

<a id="coordinates"></a>

## 从真实系统的坐标表读出什么

原书假设已知真实动力学下每个状态分量的相对阶。令真实场为 $F(x,u)$，状态空间为 $E$。在 Lean 中，$F$ 是对证明者任意给定的函数，控制器不因这一定义获得 $F$ 的数值实现。[`KnownCoordinateDegrees`](../ILeanSafeAutonomyCBF/Dynamics/ModelMatching.lean#L26) 使用有限、非空索引集以及连续线性坐标 $c_i$。要求 $x\mapsto(c_i(x))_i$ 为双射，排除只选部分状态、遗漏其他分量的情形。相对阶表 $d$ 独立给定，要求每个 $c_i$ 在非空指定域 $D$ 都有阶 $d_i>0$。

### 项目的非仿射解释

脚注指向定义 3.1。为避免把未知的真实场预先限定为控制仿射，项目将“输入首次显式出现”解释为相对于整个输入空间的**非恒定依赖**。写

$$
R_F h(z,u)=Dh(z)[F(z,u)],\qquad
h_0=b,\qquad h_{i+1}(z)=R_F h_i(z,0).
$$

[`HasInputDegreeOn`](../ILeanSafeAutonomyCBF/Dynamics/InputDegree.lean#L41) 要求 $h_0,\ldots,h_{m-1}$ 在 $D$ 每点可微。对每个 $z\in D$，当 $i+1<m$ 时所有输入的速率均等于零输入速率。当 $i=m-1$ 时存在某个输入使二者相异。见证可随状态改变。零输入只作比较基准，不要求可执行。本定义不要求对输入求导，也不保证在给定受限输入集内能观察到差异。

| 结论 | 证据 |
| --- | --- |
| 相同场、输出和非空域上的阶唯一，整张坐标表也唯一 | [MDL-001](TheoremIndex.md#mdl-001) · [MDL-006](TheoremIndex.md#mdl-006) · [坐标表测试](../Tests/UnknownPlant.lean#L27) |
| 若给定解全段留在 $D$ 且时间集合具有唯一导数，则低阶导数等于参考链，首个含输入的导数使用实际 $u(t)$ | [MDL-002](TheoremIndex.md#mdl-002) · [MDL-003](TheoremIndex.md#mdl-003) · [非仿射轨迹测试](../Tests/UnknownPlant.lean#L58) |
| 对仿射场 $f+gu$，参考链为漂移 Lie 导数链，证书与第 3 章定义等价 | [MDL-004](TheoremIndex.md#mdl-004) · [MDL-005](TheoremIndex.md#mdl-005) |

非仿射解释属于项目推广。沿解结论明确要求给定解以及驻域条件，未推断解的存在或全时延拓。

<a id="matching"></a>

## 为什么需要单独检查安全函数

[`CoordinatesMatch`](../ILeanSafeAutonomyCBF/Dynamics/ModelMatching.lean#L45) 在假设 7.1 之外要求仿射模型的完整坐标表也为 $d$。[`MatchesOutput`](../ILeanSafeAutonomyCBF/Dynamics/ModelMatching.lean#L51) 直接要求 $b$ 在真实域 $D$ 和模型域 $B$ 都为同一正阶 $m$。原书第 1 步要求匹配的是安全约束的阶。若 $b=c_i$，可以用 [MDL-007](TheoremIndex.md#mdl-007) 取出对应证书。对一般 $b$，组合时输入项可能抵消。

**[反例 145](Assumptions.md#coordinate-145)**　取 $F_a(z,u)=(z_2+au,u)$ 和 $b(z)=z_1-z_2$。真实系统取 $a=1$，模型取 $a=2$。两张坐标表均为 $(1,1)$。输出的一阶输入项为 $(a-1)u$，真实系统中它消失，模型中保留。真实二阶而模型一阶。[汇总证明](../Tests/Counterexamples/CoordinateDegree.lean#L144)排除了所有可能的共同阶数。在这一族中，保持第二个输入系数为 1 时，[输出同阶当且仅当 $a=1$](../Tests/Counterexamples/CoordinateDegree.lean#L154)。这个参数条件只适用于该族。

### 三种核对方法

1. **已知真实输出的阶，检查模型各行。** 给定真实侧 $m$ 阶证书、模型非空域及模型链所需可微性，[MDL-008](TheoremIndex.md#mdl-008) 给出充要条件。对每个 $i<m$ 和 $z\in B$，$L_{g_a} L_{f_a}^{i} b(z)\ne 0$ 当且仅当 $i+1=m$。这允许模型漂移不同。[位置输出测试](../Tests/UnknownPlant.lean#L34)直接验算两行。
2. **需要同时迁移多个输出，检查速度集合。** 若在整个状态空间 $F(z,0)=f_a(z)$，且在共同域 $D$ 上逐点有

   $$
   \{F(z,u):u\in U\}=\{f_a(z)+g_a(z)u:u\in U\},
   $$

   则 [MDL-009](TheoremIndex.md#mdl-009) 把每个已有的真实输出证书迁移到模型。这里 $U$ 表示环境输入空间。第一项保证全空间参考链相同，从而可在域边界使用相同导数。第二项保证同一线性泛函在两组速度上的取值同时恒定或同时非恒定。两侧实现同一个速度的输入可以不同。
3. **真实系统也为仿射时，检查漂移和输入像。** 若两漂移函数相等，两个输入矩阵在共同域上逐点具有相同的像空间，则 [MDL-010](TheoremIndex.md#mdl-010) 给出同阶保证。此条件不要求矩阵相等，也不推出两套受限输入的效果相同。

**非仿射正例**　[真实加速度](../Examples/UnknownPlant.lean#L22)为 $u^3$，[三点取值证明](../Examples/UnknownPlant.lean#L25)排除任意仿射表示。模型加速度为 $u$。两者在零输入时速度场相同，实数立方映射满射，故[速度集合相等](../Examples/UnknownPlant.lean#L116)。已分别验证[速度一阶](../Examples/UnknownPlant.lean#L101)、[位置二阶](../Examples/UnknownPlant.lean#L104)，并对[任意已获证输出](../Examples/UnknownPlant.lean#L129)应用充分条件。

<a id="joint"></a>

## 式 (7.1) 与同一输入

对一组固定的模型参数，用既有 `ControlAffineSystem E U` 表示模型。其漂移和增益具有库要求的局部 Lipschitz 性，允许输入集为闭集。式 (7.1) 后的文字将漂移的值域写作 $\mathbb R$，但状态有 $n$ 个分量。按方程的向量加法，[`field`](../ILeanSafeAutonomyCBF/Dynamics/InputDegree.lean#L102) 取 $f_a:E\to E$ 和 $g_a:E\to(U\to_L E)$，其中每个 $g_a(z)$ 是连续线性映射。

$$
\dot x(t)=F(x(t),u(t)),\qquad
\dot{\bar x}(t)=f_a(\bar x(t))+g_a(\bar x(t))u(t).
$$

[`IsJointRunOn`](../ILeanSafeAutonomyCBF/Dynamics/ModelMatching.lean#L133) 的两条给定解共用同一个输入信号，允许集统一取模型记录的输入集。它不假设状态相同。给出两条解分别驻域及时间集合导数唯一的证据后，[MDL-011](TheoremIndex.md#mdl-011) 同时给出两条输出的第 $m$ 阶实际导数。

**独立下游**　取 $\dot p=v,\ \dot v=a u$，允许输入 $0\le u\le1$。真实侧 $a=1$，模型侧 $a=-2$。初态均为零并取 $u=1$，两条路径分别为 $(t^2/2,t)$ 和 $(-t^2,-2t)$。[共同执行](../integration/Downstream/IntegralDemo/ModelMatching.lean#L120)及[导数结论](../integration/Downstream/IntegralDemo/ModelMatching.lean#L125)覆盖 $t\ge0$。位置均为二阶，实际加速度却分别为 $1$ 和 $-2$。因此同阶不能用作误差界或轨迹相等的证明。

<a id="ocpu"></a>

## OCP-U 的核查范围

原书沿用式 (2.17) 的代价以及式 (2.18)–(2.19) 的安全和输入约束。可行性要在真实系统的实际轨迹上逐时检验。第 2 章的 [`OCP`](../ILeanSafeAutonomyCBF/OptimalControl/Problem.lean#L25) 固定了控制仿射系统。[可行性](../ILeanSafeAutonomyCBF/OptimalControl/Problem.lean#L61)和[最优性](../ILeanSafeAutonomyCBF/OptimalControl/Problem.lean#L68)分别要求真实过程满足约束，以及代价可积且不大于所有合格竞争过程。此处核对了问题陈述，未把仿射模型上的可行性或最优性转移给未知系统，也未将非仿射场直接代入该结构。

<a id="verification"></a>

## 如何单独复验第 7.1 节

在开发工作区的根目录依次运行以下命令。第一条构建反例及参数族的充要条件，第二条检查非仿射正例和沿解导数，第三条在独立 Lake 项目中只通过主库总入口调用本节结果。

```powershell
lake --no-cache build Tests.Counterexamples.CoordinateDegree
lake --no-cache build Tests.UnknownPlant
lake -d integration/Downstream --keep-toolchain --no-cache build IntegralDemo.ModelMatching
```

本次还在空白 Lake 项目中仅复制[下游算例](../integration/Downstream/IntegralDemo/ModelMatching.lean)，以本地路径引用开发工作区，重新生成依赖清单并完成构建与内核重放。正式标签 `v0.6.0` 不含本节接口。复核历史结果和全部反例时，按[全库验证步骤](../README.md#本地验证)运行。

<a id="update"></a>

## 后续维护

按[入库标准](TheoremAdmission.md#chapter-membership)把新增编号登记至第 7 章，逐项维护来源和回链。记录真实场的已知信息、模型参数的适用范围、域及量词，区分结构相对阶、共同执行和实际安全。原书路线按[验收项](BookMap.md#step-11)计数。
